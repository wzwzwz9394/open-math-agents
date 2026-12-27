import OMAStatements.S_arxiv_2606_11812
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
-- Critical global existence for the reduced inviscid micropolar system
-- arXiv 2606.11812, problem arxiv-2606.11812
-- Credit: @ywb10150011
/-
Proof guide. In Micro the two transported scalars are G = curl u + Y
and Y = (alpha/kappa) m. Both gain the same source b (G - Y),
with b = alpha^2/kappa, and only Y diffuses.

* system_scalar_iff eliminates pressure by spatial stream functions.
* Walk and Step give positive, conservative discrete operators. Their
  adjoints control translations. Band estimates in both directions
  yield the frequency window bound, linear in accumulated strain.
* Datum.compactness takes a global limit. The velocity is reconstructed
  by summing increments over annuli, with its initial low modes retained.
  Limit.system passes the smoothed equations to the required weak tests.
* critical_amp propagates summable tails by a localized commutator.
  endpoint identifies the constant mode by a low frequency limit.
  gain_y uses heat contraction on annuli and a product bootstrap.
* finish assembles the conclusion given EnergyAll. The final sections
  prove this remaining estimate. Testing the discrete adjoint against
  approximations to the initial velocity avoids assuming finite initial
  enstrophy. An elliptic estimate controls velocity truncations.
  Parabolic.bound applies both to the smoothed fields and their
  differences. Fatou's lemma then gives the gradient integral.
-/
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace
open OMA.S_arxiv_2606_11812
noncomputable section
namespace Micro
/-- Interaction weight at frequency separation n and accumulated Lipschitz cost V. -/
def window (V:ℝ) (n:ℕ): ℝ :=
  min 1 (Real.exp V*(1/2:ℝ)^n)

lemma window_nonneg (V:ℝ) (n:ℕ): 0≤window V n :=
  le_min zero_le_one (by positivity)

lemma window_summable (V:ℝ): Summable (window V) := by
  have g := summable_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
    (show (1:ℝ)/2<1 by norm_num)
  exact Summable.of_nonneg_of_le (window_nonneg V) (fun n => min_le_right _ _)
    (g.mul_left (Real.exp V))

lemma window_tail {V:ℝ} {N:ℕ} (h: V≤N*Real.log 2) (k:ℕ) :
    window V (k + N)≤(1/2:ℝ)^k := by
  apply le_trans (min_le_right _ _)
  have he: Real.exp V≤(2:ℝ)^N := by
    convert Real.exp_le_exp.mpr h using 1
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num: (0:ℝ)<2)]
  calc
    _≤(2:ℝ)^N*(1/2:ℝ)^(k+N) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [pow_add, mul_left_comm, ← mul_pow]; norm_num
lemma window_sum {V:ℝ} (hv: 0≤V) :
    ∑' n, window V n≤2*V + 3 := by
  let N := ⌈2*V⌉₊
  have hlo: 2*V≤N := Nat.le_ceil _
  have hhi: (N:ℝ)≤2*V + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hd: V≤(N:ℝ)*Real.log 2 := by
    have ht: (1:ℝ)/2≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N)]
  have hprefix: ∑ i ∈ Finset.range N, window V i≤N := by
    calc
      _ ≤ ∑ _i ∈ Finset.range N, (1:ℝ) := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp
  have htail: ∑' i:ℕ, window V (i + N)≤2 := by
    have g := summable_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num)
      (show (1:ℝ)/2<1 by norm_num)
    refine le_trans (Summable.tsum_le_tsum (window_tail hd)
      ((summable_nat_add_iff N).mpr (window_summable V)) g) ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [← (window_summable V).sum_add_tsum_nat_add N]
  linarith
lemma window_shift (V:ℝ) (j i:ℕ): window V (Nat.dist j (i + j)) = window V i := by
  rw [Nat.dist_eq_sub_of_le (by omega), Nat.add_sub_cancel]

lemma window_column (V:ℝ) (j:ℕ) :
    Summable (fun i => window V (Nat.dist j i)) := by
  rw [← summable_nat_add_iff j]
  simpa only [window_shift] using (window_summable V)

lemma window_column_le {V:ℝ} (hv: 0≤V) (j:ℕ) :
    ∑' i, window V (Nat.dist j i)≤4*V + 6 := by
  rw [← (window_column V j).sum_add_tsum_nat_add j]
  simp only [window_shift]
  have hpre: ∑ i ∈ Finset.range j, window V (Nat.dist j i) ≤ ∑' i, window V i := by
    have hi: Set.InjOn (Nat.dist j) ↑(Finset.range j) := by
      intro x hx y hy he
      simp only [Finset.mem_coe,Finset.mem_range] at hx hy
      rw [Nat.dist_eq_sub_of_le_right hx.le, Nat.dist_eq_sub_of_le_right hy.le] at he
      omega
    rw [← Finset.sum_image hi]
    exact (window_summable V).sum_le_tsum _ fun i _ => window_nonneg _ _
  linarith [window_sum hv]
lemma sum_by_columns {a b: ℕ → ℝ} {f: ℕ → ℕ → ℝ}
    (ha: Summable a) (hb: ∀ i, 0≤b i)
    (hf: ∀ j i, 0≤f j i)
    (hf': ∀ j, Summable (f j))
    (hcol: ∀ j, ∑' i, f j i≤a j)
    (hrow: ∀ i, b i ≤ ∑' j, f j i) :
    Summable b ∧ ∑' i, b i ≤ ∑' j, a j := by
  have hc := Summable.of_nonneg_of_le (fun j => tsum_nonneg (hf j)) hcol ha
  have hp: Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun z => hf z.1 z.2)).2 ⟨hf',hc⟩
  have hr: Summable (fun i => ∑' j, f j i) := hp.prod_symm.prod
  have hbs := Summable.of_nonneg_of_le hb hrow hr
  refine ⟨hbs, (hbs.tsum_le_tsum hrow hr).trans ?_⟩
  rw [hp.tsum_comm]
  exact hc.tsum_le_tsum hcol ha

/-- Summing a linear evolution from two bounds per pair of frequency bands. -/
lemma critical_bound {V K:ℝ} (hv: 0≤V) (hk: 0≤K)
    {a b: ℕ → ℝ} {f: ℕ → ℕ → ℝ}
    (ha: Summable a) (ha': ∀ j, 0≤a j) (hb: ∀ i, 0≤b i)
    (hf: ∀ j i, 0≤f j i)
    (flat: ∀ j i, f j i≤K*a j)
    (tail: ∀ j i, f j i≤K*a j*(Real.exp V*(1/2:ℝ)^(Nat.dist j i)))
    (recov: ∀ i, b i ≤ ∑' j, f j i) :
    Summable b ∧ ∑' i, b i≤(4*V + 6)*K * ∑' j, a j := by
  have major (j i:ℕ): f j i≤K*a j*window V (Nat.dist j i) := by
    rw [window, mul_min_of_nonneg _ _ (mul_nonneg hk (ha' j)), mul_one]
    exact le_min (flat j i) (tail j i)
  have sm (j:ℕ) := (window_column V j).mul_left (K*a j)
  have hs (j:ℕ) := Summable.of_nonneg_of_le (hf j) (major j) (sm j)
  rw [← tsum_mul_left]
  refine sum_by_columns (ha.mul_left ((4*V+6)*K)) hb hf hs (fun j => ?_) recov
  refine ((hs j).tsum_le_tsum (major j) (sm j)).trans ?_
  rw [tsum_mul_left, mul_assoc (4*V + 6), mul_comm (4*V + 6)]
  exact mul_le_mul_of_nonneg_left (window_column_le hv j) (mul_nonneg hk (ha' j))
abbrev Scalar := SpaceTime → ℝ
abbrev Vector := SpaceTime → Plane

def dir {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v:SpaceTime) (f: SpaceTime → E) (z:SpaceTime) := fderiv ℝ f z v

abbrev timeVec: SpaceTime := (1, 0)
abbrev sv (i:Fin 2): SpaceTime := (0, e i)
abbrev dx (i:Fin 2) (f:Scalar) := dir (sv i) f
abbrev dt (f:Scalar) := dir timeVec f

lemma dir_test {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f: SpaceTime → E} (hf: IsTestFunction f) (v:SpaceTime) :
    IsTestFunction (dir v f) := by
  have h: tsupport (dir v f) ⊆ tsupport f :=
    (tsupport_comp_subset (g := fun L: SpaceTime →L[ℝ] E => L v)
      (by simp) (fderiv ℝ f)).trans (tsupport_fderiv_subset ℝ)
  exact ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    (hf.2.1.fderiv ℝ).comp_left (g := fun L: SpaceTime →L[ℝ] E => L v) (by simp),
    h.trans hf.2.2⟩

lemma dir_eval {f:Scalar} (hf: IsTestFunction f) (u v z:SpaceTime) :
    dir u (dir v f) z = fderiv ℝ (fderiv ℝ f) z u v := by
  have d := (hf.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  unfold dir
  rw [fderiv_clm_apply d (differentiableAt_const v)]
  simp

lemma dir_comm {f:Scalar} (hf: IsTestFunction f) (u v z:SpaceTime) :
    dir u (dir v f) z = dir v (dir u f) z := by
  rw [dir_eval hf, dir_eval hf]
  exact ((contDiff_infty.1 hf.1 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq u v

lemma dir_supp {f:Scalar} (v:SpaceTime) :
    tsupport (dir v f) ⊆ tsupport f :=
  (tsupport_comp_subset (g := fun L: SpaceTime →L[ℝ] ℝ => L v)
    (by simp) (fderiv ℝ f)).trans (tsupport_fderiv_subset ℝ)
def rot (θ:Scalar): Vector := fun z => dx 0 θ z • e 1 - dx 1 θ z • e 0

lemma rot_test {θ:Scalar} (h: IsTestFunction θ): IsTestFunction (rot θ) := by
  have h₀ := dir_test h (sv 0)
  have h₁ := dir_test h (sv 1)
  refine ⟨(h₀.1.smul contDiff_const).sub (h₁.1.smul contDiff_const), ?_, ?_⟩
  · exact (h₀.2.1.smul_right (f' := fun _ => e 1)).sub
      (h₁.2.1.smul_right (f' := fun _ => e 0))
  · apply (tsupport_sub _ _).trans
    exact union_subset ((tsupport_smul_subset_left _ _).trans h₀.2.2)
      ((tsupport_smul_subset_left _ _).trans h₁.2.2)

lemma dir_rot {θ:Scalar} (h: IsTestFunction θ) (v z:SpaceTime) :
    dir v (rot θ) z = rot (dir v θ) z := by
  have h₀ := (dir_test h (sv 0)).1.differentiable (by simp) z
  have h₁ := (dir_test h (sv 1)).1.differentiable (by simp) z
  change fderiv ℝ (fun w => dx 0 θ w • e 1 - dx 1 θ w • e 0) z v = _
  rw [fderiv_fun_sub (h₀.smul_const (e 1)) (h₁.smul_const (e 0)),
      fderiv_smul_const h₀, fderiv_smul_const h₁]
  change dir v (dx 0 θ) z • e 1 - dir v (dx 1 θ) z • e 0 = _
  rw [dir_comm h v (sv 0), dir_comm h v (sv 1)]
  rfl

lemma rot_zero (θ:Scalar) (z:SpaceTime) :
    rot θ z 0 = - dx 1 θ z := by
  simp [rot,e]

lemma rot_one (θ:Scalar) (z:SpaceTime) :
    rot θ z 1 = dx 0 θ z := by
  simp [rot,e]

lemma rot_solenoidal {θ:Scalar} (h: IsTestFunction θ) (z:SpaceTime) :
    ∑ j:Fin 2, spatialDeriv (rot θ) j z j = 0 := by
  rw [Fin.sum_univ_two]
  change dir (sv 0) (rot θ) z 0 + dir (sv 1) (rot θ) z 1 = 0
  rw [dir_rot h,dir_rot h,rot_zero,rot_one,dx,dx,dir_comm h (sv 0) (sv 1)]
  exact neg_add_cancel _
abbrev Velocity := ℝ → Plane → Plane
abbrev Rotation := ℝ → Plane → ℝ

def momentum (α:ℝ) (u:Velocity) (m:Rotation) (φ:Vector) (z:SpaceTime): ℝ :=
  let v := u z.1 z.2
  ⟪v, dir timeVec φ z⟫_ℝ +
    (∑ j:Fin 2, v j * ⟪v, dir (sv j) φ z⟫_ℝ) +
    α*m z.1 z.2*(dir (sv 0) φ z 1 - dir (sv 1) φ z 0)

def microEq (α κ:ℝ) (u:Velocity) (m:Rotation) (θ:Scalar) (z:SpaceTime): ℝ :=
  m z.1 z.2*(dt θ z + ∑ j:Fin 2, u z.1 z.2 j*dx j θ z) +
    κ*m z.1 z.2*(∑ j:Fin 2, dx j (dx j θ) z) +
    α*(u z.1 z.2 0*dx 1 θ z - u z.1 z.2 1*dx 0 θ z)

def advTest (u:Velocity) (θ:Scalar) (z:SpaceTime): ℝ :=
  dt θ z + ∑ j:Fin 2, u z.1 z.2 j*dx j θ z

def lapTest (θ:Scalar) (z:SpaceTime): ℝ := ∑ j:Fin 2, dx j (dx j θ) z

def combinedEq (α κ:ℝ) (u:Velocity) (m:Rotation) (θ:Scalar)
    (z:SpaceTime): ℝ :=
  let v := u z.1 z.2
  (-⟪v, rot (dt θ) z⟫_ℝ) - (∑ j:Fin 2, v j * ⟪v, rot (dx j θ) z⟫_ℝ) +
    (α/κ)*m z.1 z.2*advTest u θ z -
    (α ^ 2/κ) * ⟪v, rot θ z⟫_ℝ

lemma inner_rot (θ:Scalar) (z:SpaceTime) (v:Plane) :
    ⟪v, rot θ z⟫_ℝ = dx 0 θ z*v 1 - dx 1 θ z*v 0 := by
  simp [rot,e,inner_sub_right,inner_smul_right,EuclideanSpace.inner_single_right]

lemma curl_rot {θ:Scalar} (h: IsTestFunction θ) (z:SpaceTime) :
    dir (sv 0) (rot θ) z 1 - dir (sv 1) (rot θ) z 0 = lapTest θ z := by
  rw [dir_rot h,dir_rot h,rot_one,rot_zero,sub_neg_eq_add,lapTest,Fin.sum_univ_two]

lemma micro_id (α κ:ℝ) (u:Velocity) (m:Rotation) (θ:Scalar) (z:SpaceTime) :
    microEq α κ u m θ z =
      m z.1 z.2*advTest u θ z + κ*m z.1 z.2*lapTest θ z -
      α * ⟪u z.1 z.2, rot θ z⟫_ℝ := by
  rw [inner_rot]
  unfold microEq advTest lapTest
  ring

lemma cancellation {α κ:ℝ} (hk: 0<κ) (u:Velocity) (m:Rotation)
    {θ:Scalar} (h: IsTestFunction θ) (z:SpaceTime) :
    combinedEq α κ u m θ z =
      α/κ*microEq α κ u m θ z - momentum α u m (rot θ) z := by
  rw [micro_id]
  simp only [combinedEq,momentum,curl_rot h]
  simp only [dir_rot h,dt,dx]
  field_simp
  ring
abbrev posTime := Ioi (0:ℝ) ×ˢ (univ: Set Plane)
abbrev joint {E:Type} (u: ℝ → Plane → E): SpaceTime → E := fun z => u z.1 z.2

lemma int_test {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ: SpaceTime → E} (h: IsTestFunction φ) {g:Scalar}
    (hc: ContinuousOn g posTime)
    (hz: ∀ z ∉ tsupport φ, g z = 0): Integrable g := by
  have hs: Function.support g ⊆ tsupport φ := by
    intro z hx
    exact by_contra fun hn => hx (hz z hn)
  have hcg: Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hmem: z ∈ tsupport φ
    · exact (hc z (h.2.2 hmem)).continuousAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds (h.2.2 hmem))
    · have hev: g =ᶠ[𝓝 z] fun _ => (0:ℝ) :=
        (isClosed_tsupport φ).isOpen_compl.eventually_mem hmem |>.mono fun w hw => hz w hw
      exact continuousAt_const.congr hev.symm
  exact hcg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact h.2.1 hs)

lemma dir_zero {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f: SpaceTime → E} {z:SpaceTime} (hz: z ∉ tsupport f) (v:SpaceTime) :
    dir v f z = 0 := by
  have h0 := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (fderiv ℝ f) from
    fun h => hz (tsupport_fderiv_subset ℝ h))
  simp [dir,h0]

lemma component_cont {u:Velocity} (hu: ContinuousOn (joint u) posTime) (j:Fin 2) :
    ContinuousOn (fun z: SpaceTime => u z.1 z.2 j) posTime :=
  (EuclideanSpace.proj j: Plane →L[ℝ] ℝ).continuous.comp_continuousOn hu
section
variable {u:Velocity} {m:Rotation} {α κ:ℝ}
lemma momentum_int (hu: ContinuousOn (joint u) posTime) (hm: ContinuousOn (joint m) posTime)
    {φ:Vector} (h: IsTestFunction φ) :
    Integrable (momentum α u m φ) := by
  refine int_test h ?_ ?_
  · have hc (v:SpaceTime): ContinuousOn (dir v φ) posTime :=
      (dir_test h v).1.continuous.continuousOn
    have hd (i j:Fin 2) := (EuclideanSpace.proj j: Plane →L[ℝ] ℝ).continuous.comp_continuousOn
      (hc (sv i))
    refine (ContinuousOn.add (hu.inner (hc timeVec)) ?_).add
      ((continuousOn_const.mul hm).mul ((hd 0 1).sub (hd 1 0)))
    exact continuousOn_finsetSum _ fun j _ =>
      (component_cont hu j).mul (hu.inner (hc (sv j)))
  · intro z hz
    simp [momentum,dir_zero hz]

lemma micro_int (hu: ContinuousOn (joint u) posTime) (hm: ContinuousOn (joint m) posTime)
    {θ:Scalar} (h: IsTestFunction θ) :
    Integrable (microEq α κ u m θ) := by
  refine int_test h ?_ ?_
  · have hc (j:Fin 2): ContinuousOn (dx j θ) posTime :=
      (dir_test h (sv j)).1.continuous.continuousOn
    have hd (j:Fin 2): ContinuousOn (dx j (dx j θ)) posTime :=
      (dir_test (dir_test h (sv j)) (sv j)).1.continuous.continuousOn
    have ht: ContinuousOn (dt θ) posTime := (dir_test h timeVec).1.continuous.continuousOn
    refine ((hm.mul (ht.add ?_)).add ((continuousOn_const.mul hm).mul ?_)).add
      (continuousOn_const.mul (((component_cont hu 0).mul (hc 1)).sub
        ((component_cont hu 1).mul (hc 0))))
    · exact continuousOn_finsetSum _ fun j _ => (component_cont hu j).mul (hc j)
    · exact continuousOn_finsetSum _ fun j _ => hd j
  · intro z hz
    have hzz (i:Fin 2): z ∉ tsupport (dx i θ) := fun hp => hz (dir_supp (sv i) hp)
    have hh (i:Fin 2): dx i (dx i θ) z = 0 := dir_zero (hzz i) _
    have hd (i:Fin 2): dx i θ z = 0 := dir_zero hz _
    have ht: dt θ z = 0 := dir_zero hz _
    simp [microEq,hh,hd,ht]
end
lemma weak_change {α κ:ℝ} (hk: 0<κ) {u:Velocity} {m:Rotation}
    (hu: ContinuousOn (joint u) posTime) (hm: ContinuousOn (joint m) posTime)
    {θ:Scalar} (h: IsTestFunction θ) :
    (∫ z, combinedEq α κ u m θ z) =
    α/κ*(∫ z, microEq α κ u m θ z) - ∫ z, momentum α u m (rot θ) z := by
  have e: combinedEq α κ u m θ =
      fun z => α/κ*microEq α κ u m θ z - momentum α u m (rot θ) z :=
    funext (cancellation hk u m h)
  rw [e, integral_sub ((micro_int hu hm h).const_mul _) (momentum_int hu hm (rot_test h)),
    integral_const_mul]

lemma weak_combined {α κ:ℝ} (hk: 0<κ) {u:Velocity} {m:Rotation}
    (hu: ContinuousOn (joint u) posTime) (hm: ContinuousOn (joint m) posTime)
    (sys: SatisfiesSystem α κ u m) {θ:Scalar} (h: IsTestFunction θ) :
    (∫ z, combinedEq α κ u m θ z) = 0 := by
  have a: (∫ z, microEq α κ u m θ z) = 0 := sys.2.2 θ h
  have b: (∫ z, momentum α u m (rot θ) z) = 0 :=
    sys.2.1 _ (rot_test h) (rot_solenoidal h)
  rw [weak_change hk hu hm h, a, b, mul_zero, sub_zero]

lemma weak_momentum_rot {α κ:ℝ} (hk: 0<κ) {u:Velocity} {m:Rotation}
    (hu: ContinuousOn (joint u) posTime) (hm: ContinuousOn (joint m) posTime)
    {θ:Scalar} (h: IsTestFunction θ)
    (hy: (∫ z, microEq α κ u m θ z) = 0)
    (hg: (∫ z, combinedEq α κ u m θ z) = 0) :
    (∫ z, momentum α u m (rot θ) z) = 0 := by
  rw [weak_change hk hu hm h, hy, mul_zero, zero_sub, neg_eq_zero] at hg
  exact hg
section
variable {H E:Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
def avg (f: H × ℝ → E) (x: H) := ∫ r in (0:ℝ)..1, f (x,r)

def xdiff (f: H × ℝ → E) (p: H × ℝ): H →L[ℝ] E :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ H ℝ)

lemma xdiff_smooth {f: H × ℝ → E} (hf: ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (xdiff f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

lemma avg_hasD [FiniteDimensional ℝ H] [CompleteSpace E] {f: H × ℝ → E} (hf: ContDiff ℝ ∞ f) (x: H) :
    HasFDerivAt (avg f) (avg (xdiff f) x) x := by
  have hfc := hf.continuous
  have hdc := (xdiff_smooth hf).continuous
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hdc.continuousOn
  have hc (y: H): Continuous (fun r => f (y, r)) :=
    hfc.comp (continuous_const.prodMk continuous_id)
  have hd (y: H): Continuous (fun r => xdiff f (y, r)) :=
    hdc.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y r => f (y,r)) (F' := fun y r => xdiff f (y,r))
    (bound := fun _ => B) (Metric.closedBall_mem_nhds x zero_lt_one)
    (.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _) (hd x).aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact fun y hy => hB (y,r) ⟨hy, uIoc_subset_uIcc hr⟩
  · refine .of_forall fun r y _ => ?_
    have h := ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const r y (𝕜 := ℝ)))
    exact (hf.differentiable (by simp) (y,r)).hasFDerivAt.comp y h
end
section
variable {H E:Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma avg_smooth {f: H × ℝ → E} (hf: ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (avg f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (avg f) from fun x => (avg_hasD hf x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (avg_hasD hf x).differentiableAt, fun hn => ?_, ?_⟩
    · simp at hn
    · rw [show fderiv ℝ (avg f) = avg (xdiff f) from
        funext fun x => (avg_hasD hf x).fderiv]
      exact ih (xdiff_smooth hf)

lemma avg_eval {f: H × ℝ → E} (hf: ContDiff ℝ ∞ f) (x v: H) :
    fderiv ℝ (avg f) x v =
      ∫ r in (0:ℝ)..1, fderiv ℝ (fun y => f (y, r)) x v := by
  have hd: Continuous (fun r => xdiff f (x, r)) :=
    (xdiff_smooth hf).continuous.comp (continuous_const.prodMk continuous_id)
  have he (r:ℝ): fderiv ℝ (fun y => f (y, r)) x = xdiff f (x,r) := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const r x (𝕜 := ℝ)))
    have dh: HasFDerivAt (fun y => f (y,r)) (xdiff f (x,r)) x :=
      (hf.differentiable (by simp) (x,r)).hasFDerivAt.comp x h
    exact dh.fderiv
  rw [(avg_hasD hf x).fderiv]
  simp only [he]
  exact ((ContinuousLinearMap.apply ℝ E v).intervalIntegral_comp_comm
    (hd.intervalIntegrable (0:ℝ) 1)).symm
end
def coord (i:Fin 2): SpaceTime →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

lemma coord_apply (i:Fin 2) (z:SpaceTime): coord i z = z.2 i := rfl

lemma coord_sv (i j:Fin 2): coord i (sv j) = if i = j then 1 else 0 := by
  simp [coord_apply,sv,e]

def reach (R:ℝ) (z:SpaceTime) := coord 0 z + R

def seg (R:ℝ) (z:SpaceTime) (r:ℝ): SpaceTime :=
  z - (r*reach R z) • sv 0

def segmentField (R:ℝ) (f:Scalar) (p: SpaceTime × ℝ): ℝ :=
  reach R p.1*f (seg R p.1 p.2)

def primitive (R:ℝ) (f:Scalar): Scalar := avg (segmentField R f)

lemma segmentField_smooth {f:Scalar} (h: ContDiff ℝ ∞ f) (R:ℝ) :
    ContDiff ℝ ∞ (segmentField R f) := by
  have hh: ContDiff ℝ ∞ (fun p: SpaceTime × ℝ => reach R p.1) :=
    ((coord 0).contDiff.comp contDiff_fst).add contDiff_const
  exact hh.mul (h.comp (contDiff_fst.sub ((contDiff_snd.mul hh).smul contDiff_const)))

lemma seg_deriv {f:Scalar} (hf: ContDiff ℝ ∞ f) (R:ℝ) (z:SpaceTime) (r:ℝ) :
    HasDerivAt (fun s => f (seg R z s)) (-(reach R z)*dx 0 f (seg R z r)) r := by
  have hl := (hasDerivAt_const r z).sub (((hasDerivAt_id' r).mul_const (reach R z)).smul_const (sv 0))
  have hg := (hf.differentiable (by simp) (seg R z r)).hasFDerivAt.comp_hasDerivAt r hl
  simp only [zero_sub, one_mul, map_neg, map_smul, smul_eq_mul] at hg
  rw [neg_mul]
  exact hg

lemma segmentField_diff {f:Scalar} (hf: ContDiff ℝ ∞ f) (R:ℝ)
    (z v:SpaceTime) (r:ℝ) :
    fderiv ℝ (fun w => segmentField R f (w,r)) z v =
      coord 0 v*f (seg R z r) + reach R z *
        dir (v - (r*coord 0 v) • sv 0) f (seg R z r) := by
  have hℓ: HasFDerivAt (reach R) (coord 0) z := (coord 0).hasFDerivAt.add_const R
  have hg := (hasFDerivAt_id z).sub ((hℓ.const_mul r).smul_const (sv 0))
  have hp := (hf.differentiable (by simp) (seg R z r)).hasFDerivAt.comp z hg
  have dh := hℓ.mul hp
  rw [add_comm, mul_comm (coord 0 v)]
  exact congrArg (fun L: SpaceTime →L[ℝ] ℝ => L v) dh.fderiv
lemma dx_primitive {f:Scalar} (hf: ContDiff ℝ ∞ f) (R:ℝ)
    (z:SpaceTime) (i:Fin 2) (F: ℝ → ℝ)
    (h: ∀ r:ℝ, HasDerivAt F
      (coord 0 (sv i)*f (seg R z r) + reach R z *
        dir (sv i - (r*coord 0 (sv i)) • sv 0) f (seg R z r)) r) :
    dx i (primitive R f) z = F 1 - F 0 := by
  have hs := segmentField_smooth hf R
  unfold dx dir primitive
  rw [avg_eval hs]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r _
    rw [segmentField_diff hf]
    exact h r
  · have hd: Continuous (fun r => xdiff (segmentField R f) (z,r)) :=
      (xdiff_smooth hs).continuous.comp (continuous_const.prodMk continuous_id)
    have hd' (r:ℝ): fderiv ℝ (fun y => segmentField R f (y,r)) z =
        xdiff (segmentField R f) (z,r) := by
      have hc := ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const r z (𝕜 := ℝ)))
      have dh: HasFDerivAt (fun y => segmentField R f (y,r)) (xdiff (segmentField R f) (z,r)) z :=
        HasFDerivAt.comp (g := segmentField R f) z (hs.differentiable (by simp) (z,r)).hasFDerivAt hc
      exact dh.fderiv
    simp only [hd']
    exact (hd.clm_apply continuous_const).intervalIntegrable _ _

lemma dx0_primitive {f:Scalar} (hf: ContDiff ℝ ∞ f) (R:ℝ) (z:SpaceTime) :
    dx 0 (primitive R f) z = f z := by
  let F := fun r => (r - 1)*f (seg R z r)
  have he: F 1 - F 0 = f z := by simp [F,show seg R z 0 = z by simp [seg]]
  refine (dx_primitive hf R z 0 F ?_).trans he
  intro r
  have h := ((hasDerivAt_id' r).sub_const 1).mul (seg_deriv hf R z r)
  convert h using 1 <;> try rfl
  all_goals simp only [coord_sv,↓reduceIte, mul_one,one_mul,dx,dir,map_sub,map_smul,smul_eq_mul]
  all_goals ring

lemma dx1_primitive {f g:Scalar} (hf: ContDiff ℝ ∞ f) (hg: ContDiff ℝ ∞ g)
    (hdiv: ∀ z, dx 0 g z + dx 1 f z = 0) (R:ℝ) (z:SpaceTime)
    (hz: g (seg R z 1) = 0) :
    dx 1 (primitive R f) z = -g z := by
  have he: g (seg R z 1) - g (seg R z 0) = -g z := by simp [hz, show seg R z 0 = z by simp [seg]]
  refine (dx_primitive hf R z 1 (fun r => g (seg R z r)) ?_).trans he
  intro r
  convert seg_deriv hg R z r using 1
  have ha := hdiv (seg R z r)
  simp only [coord_sv,show (0:Fin 2)≠1 by decide,↓reduceIte,zero_mul,mul_zero,zero_smul,sub_zero,zero_add]
  change reach R z*dx 1 f _ = _
  rw [show dx 1 f (seg R z r) = -dx 0 g (seg R z r) by linarith]
  ring
def compF (φ:Vector) (i:Fin 2): Scalar := fun z => φ z i

lemma comp_smooth {φ:Vector} (h: IsTestFunction φ) (i:Fin 2) :
    ContDiff ℝ ∞ (compF φ i) :=
  (EuclideanSpace.proj i: Plane →L[ℝ] ℝ).contDiff.comp h.1

lemma comp_dx {φ:Vector} (h: IsTestFunction φ) (i j:Fin 2) (z:SpaceTime) :
    dx i (compF φ j) z = spatialDeriv φ i z j := by
  have d := (EuclideanSpace.proj j: Plane →L[ℝ] ℝ).hasFDerivAt.comp z
    (h.1.differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun L: SpaceTime →L[ℝ] ℝ => L (sv i)) d.fderiv

lemma comp_div {φ:Vector} (h: IsTestFunction φ)
    (hd: ∀ z, ∑ i:Fin 2, spatialDeriv φ i z i = 0) (z:SpaceTime) :
    dx 0 (compF φ 0) z + dx 1 (compF φ 1) z = 0 := by
  simpa only [comp_dx h,Fin.sum_univ_two] using hd z

lemma seg_end (R:ℝ) (z:SpaceTime): coord 0 (seg R z 1) = -R := by
  simp only [seg,reach,map_sub,map_smul,coord_sv,↓reduceIte,smul_eq_mul]
  ring

lemma seg_one (R:ℝ) (z:SpaceTime) (r:ℝ) :
    coord 1 (seg R z r) = coord 1 z := by
  simp only [seg,map_sub,map_smul,coord_sv,show (1:Fin 2)≠0 by decide,↓reduceIte,smul_eq_mul,mul_zero,sub_zero]

lemma seg_time (R:ℝ) (z:SpaceTime) (r:ℝ) :
    (seg R z r).1 = z.1 := by simp [seg,sv]

lemma primitive_off {φ:Vector} {R:ℝ} {z:SpaceTime}
    (h: ∀ r, φ (seg R z r) = 0) :
    primitive R (compF φ 1) z = 0 := by
  unfold primitive avg
  simp only [segmentField,compF,h,PiLp.zero_apply,mul_zero,intervalIntegral.integral_zero]

lemma constant_along {f:Scalar} (hf: ContDiff ℝ ∞ f)
    (z v:SpaceTime) (hs: ∀ r:ℝ, dir v f (z + r • v) = 0) (a:ℝ) :
    f z = f (z + a • v) := by
  have hd (r:ℝ): HasDerivAt (fun t: ℝ => f (z + t • v)) 0 r := by
    have d := (hf.differentiable (by simp) (z + r • v)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).smul_const v |>.const_add z)
    rw [one_smul,show fderiv ℝ f (z + r • v) v = 0 from hs r] at d
    exact d
  simpa only [zero_smul,add_zero] using is_const_of_deriv_eq_zero
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) 0 a
def inBox (R:ℝ) (φ:Vector): Prop :=
  ∀ z:SpaceTime, φ z≠0 → ∀ i, |coord i z| < R

lemma box_zero {φ:Vector} {R:ℝ} (hb: inBox R φ)
    {z:SpaceTime} {i:Fin 2} (hz: R ≤ |coord i z|): φ z = 0 :=
  by_contra fun hn => (hb z hn i).not_ge hz

lemma box_end {φ:Vector} {R:ℝ} (hb: inBox R φ) (z:SpaceTime) :
    compF φ 0 (seg R z 1) = 0 := by
  have he: R ≤ |coord 0 (seg R z 1)| := by rw [seg_end,abs_neg]; exact le_abs_self _
  simp only [compF,box_zero hb he,PiLp.zero_apply]

lemma box_prim_one {φ:Vector} {R:ℝ} (hb: inBox R φ)
    {z:SpaceTime} (hz: R ≤ |coord 1 z|) :
    primitive R (compF φ 1) z = 0 :=
  primitive_off fun r => box_zero (i := 1) hb (by rw [seg_one]; exact hz)

lemma box_prim_zero {φ:Vector} {R:ℝ} (hb: inBox R φ)
    (h: IsTestFunction φ) (hd: ∀ z, ∑ i:Fin 2, spatialDeriv φ i z i = 0)
    {z:SpaceTime} (hz: R ≤ |coord 0 z|) :
    primitive R (compF φ 1) z = 0 := by
  have hf := comp_smooth h 1
  have hs (r:ℝ): dx 1 (primitive R (compF φ 1)) (z + r • sv 1) = 0 := by
    have he: R ≤ |coord 0 (z + r • sv 1)| := by
      simp only [map_add,map_smul,coord_sv,show (0:Fin 2)≠1 by decide,↓reduceIte,
        smul_zero, add_zero]
      exact hz
    rw [dx1_primitive hf (comp_smooth h 0) (comp_div h hd) R _ (box_end hb _)]
    simp only [compF,box_zero hb he,PiLp.zero_apply,neg_zero]
  refine (constant_along (avg_smooth (segmentField_smooth hf R)) z (sv 1) hs
      (R - coord 1 z)).trans (box_prim_one hb ?_)
  rw [map_add,map_smul,coord_sv,if_pos rfl,smul_eq_mul,mul_one,add_sub_cancel]
  exact le_abs_self _

lemma box_for_test {φ:Vector} (h: IsTestFunction φ) :
    ∃ R:ℝ, 0<R ∧ inBox R φ := by
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport φ) from h.2.1).exists_bound_of_continuousOn
    (continuous_snd.continuousOn)
  refine ⟨|C|+1, by positivity, fun z hz i => ?_⟩
  have ht: z ∈ tsupport φ := subset_closure (show z ∈ Function.support φ from hz)
  have hn := PiLp.norm_apply_le z.2 i
  rw [coord_apply,← Real.norm_eq_abs]
  exact hn.trans_lt ((hC z ht).trans_lt ((le_abs_self _).trans_lt (lt_add_one _)))
lemma box_test {φ:Vector} {R:ℝ} (hR: 0<R) (hb: inBox R φ)
    (h: IsTestFunction φ) (hd: ∀ z, ∑ i:Fin 2, spatialDeriv φ i z i = 0) :
    IsTestFunction (primitive R (compF φ 1)) := by
  let times := Prod.fst '' tsupport φ
  let K := times ×ˢ Metric.closedBall (0:Plane) (2*R)
  have hc: IsCompact K :=
    ((show IsCompact (tsupport φ) from h.2.1).image continuous_fst).prod
      (isCompact_closedBall _ _)
  have ht: Function.support (primitive R (compF φ 1)) ⊆ K := by
    intro z hz
    change primitive R (compF φ 1) z≠0 at hz
    constructor
    · by_contra hn
      apply hz
      apply primitive_off
      intro r
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hn ⟨seg R z r,hmem,seg_time R z r⟩
    · have a: |coord 0 z| < R := lt_of_not_ge (fun hn => hz (box_prim_zero hb h hd hn))
      have b: |coord 1 z| < R := lt_of_not_ge (fun hn => hz (box_prim_one hb hn))
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,Fin.sum_univ_two]
      apply Real.sqrt_le_iff.mpr
      simp only [Real.norm_eq_abs,← coord_apply]
      constructor
      · positivity
      · nlinarith [sq_le_sq₀ (abs_nonneg (coord 0 z)) hR.le |>.2 a.le,
          sq_le_sq₀ (abs_nonneg (coord 1 z)) hR.le |>.2 b.le]
  refine ⟨avg_smooth (segmentField_smooth (comp_smooth h 1) R),
    HasCompactSupport.of_support_subset_isCompact hc ht, ?_⟩
  apply (closure_minimal ht hc.isClosed).trans
  rintro z ⟨⟨w,hw,he⟩,_⟩
  exact ⟨he ▸ (h.2.2 hw).1, mem_univ _⟩

theorem stream_function {φ:Vector} (h: IsTestFunction φ)
    (hd: ∀ z, ∑ i:Fin 2, spatialDeriv φ i z i = 0) :
    ∃ θ:Scalar, IsTestFunction θ ∧ rot θ = φ := by
  obtain ⟨R,hR,hb⟩ := box_for_test h
  refine ⟨_,box_test hR hb h hd,?_⟩
  funext z
  ext i
  fin_cases i
  · change rot _ z 0 = φ z 0
    rw [rot_zero,dx1_primitive (comp_smooth h 1) (comp_smooth h 0)
      (comp_div h hd) R z (box_end hb z), neg_neg]
    rfl
  · change rot _ z 1 = φ z 1
    rw [rot_one,dx0_primitive (comp_smooth h 1)]
    rfl
/-- A pair of scalar identities is equivalent to the full weak system.
No time derivative of either unknown is assumed here. -/
theorem system_iff {α κ:ℝ} (hk: 0<κ) {u:Velocity} {m:Rotation}
    (hu: ContinuousOn (joint u) posTime) (hm: ContinuousOn (joint m) posTime) :
    SatisfiesSystem α κ u m ↔
      (∀ t≥0, IsDivergenceFree (u t)) ∧
      (∀ θ:Scalar, IsTestFunction θ → (∫ z, combinedEq α κ u m θ z) = 0) ∧
      (∀ θ:Scalar, IsTestFunction θ → (∫ z, microEq α κ u m θ z) = 0) := by
  constructor
  · intro sys
    exact ⟨sys.1,fun _ h => weak_combined hk hu hm sys h,sys.2.2⟩
  · rintro ⟨d,g,y⟩
    refine ⟨d,?_,y⟩
    intro φ h hd
    obtain ⟨θ,ht,rfl⟩ := stream_function h hd
    exact weak_momentum_rot hk hu hm ht (y θ ht) (g θ ht)
section
/-- Only spatial derivatives are used. Regularity is needed on positive times. -/
structure X1 (f:Scalar) (g: Fin 2 → Scalar): Prop where
  cont: ContinuousOn f posTime
  grad: ∀ j, ContinuousOn (g j) posTime
  deriv: ∀ j z, z ∈ posTime →
    HasDerivAt (fun r: ℝ => f (z + r • sv j)) (g j z) 0

variable {f g:Scalar} {p q: Fin 2 → Scalar}

lemma X1.mul (hf: X1 f p) (hg: X1 g q) :
    X1 (fun z => f z*g z) (fun i z => p i z*g z + f z*q i z) := by
  refine ⟨hf.cont.mul hg.cont,fun i => ((hf.grad i).mul hg.cont).add
    (hf.cont.mul (hg.grad i)), ?_⟩
  intro i z hz
  have d := (hf.deriv i z hz).mul (hg.deriv i z hz)
  simp only [zero_smul,add_zero] at d
  exact d

lemma test_mul_int {θ:Scalar} (ht: IsTestFunction θ) (hc: ContinuousOn f posTime) :
    Integrable (fun z => f z*θ z) :=
  int_test ht (hc.mul ht.1.continuous.continuousOn) fun _z hz =>
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hz)

lemma x1_ibp (hf: X1 f p) {θ:Scalar} (ht: IsTestFunction θ) (i:Fin 2) :
    (∫ z, f z*dx i θ z) = -(∫ z, p i z*θ z) := by
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume: Measure ℝ).prod (volume: Measure Plane))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := p i)
    (g := θ) (g' := dx i θ) (v := sv i)
    (test_mul_int ht (hf.grad i)) (test_mul_int (dir_test ht _) hf.cont)
    (test_mul_int ht hf.cont)
    (fun z hz => hf.deriv i z (ht.2.2 hz))
    (fun z _ => (ht.1.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _)
end
def uc (u:Velocity) (i:Fin 2): Scalar := fun z => u z.1 z.2 i
def du (u:Velocity) (i j:Fin 2): Scalar :=
  fun z => fderiv ℝ (u z.1) z.2 (e j) i
def vort (u:Velocity): Scalar := fun z => curl (u z.1) z.2

structure Regular (u:Velocity): Prop where
  cont: ContinuousOn (joint u) posTime
  grad: ∀ i j, ContinuousOn (du u i j) posTime
  diff: ∀ t>0, Differentiable ℝ (u t)

lemma reg_x1 {u:Velocity} (h: Regular u) (i:Fin 2) :
    X1 (uc u i) (du u i) := by
  refine ⟨component_cont h.cont i,h.grad i,?_⟩
  intro j z hz
  let P: Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have h1: HasDerivAt (fun r: ℝ => z.2 + r • e j) (e j) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (e j)).const_add z.2)
  have ht: 0<z.1 := hz.1
  have d := (h.diff z.1 ht z.2).hasFDerivAt
  have dh: HasFDerivAt (P ∘ u z.1) (P.comp (fderiv ℝ (u z.1) z.2))
      (z.2 + (0:ℝ) • e j) := by
    rw [zero_smul,add_zero]
    exact P.hasFDerivAt.comp z.2 d
  have hh := dh.comp_hasDerivAt 0 h1
  have he: (fun r: ℝ => uc u i (z + r • sv j)) =
      ((P ∘ u z.1) ∘ fun r: ℝ => z.2 + r • e j) := by
    funext r
    simp only [uc,sv,Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
    rfl
  rw [he]
  exact hh
section
structure SameIntegral (f g:Scalar): Prop where
  left: Integrable f
  right: Integrable g
  eq: (∫ z, f z) = ∫ z, g z

namespace SameIntegral

variable {f g p q:Scalar}

lemma same (h: Integrable f): SameIntegral f f := ⟨h,h,rfl⟩

lemma add (h: SameIntegral f g) (k: SameIntegral p q) :
    SameIntegral (fun x => f x + p x) (fun x => g x + q x) :=
  ⟨h.left.add k.left,h.right.add k.right,by
    rw [integral_add h.left k.left,integral_add h.right k.right,h.eq,k.eq]⟩

lemma sub (h: SameIntegral f g) (k: SameIntegral p q) :
    SameIntegral (fun x => f x - p x) (fun x => g x - q x) :=
  ⟨h.left.sub k.left,h.right.sub k.right,by
    rw [integral_sub h.left k.left,integral_sub h.right k.right,h.eq,k.eq]⟩

lemma scale (h: SameIntegral f g) (a:ℝ) :
    SameIntegral (fun x => a*f x) (fun x => a*g x) :=
  ⟨h.left.const_mul a,h.right.const_mul a,by
    rw [integral_const_mul,integral_const_mul,h.eq]⟩

lemma transform (h: SameIntegral f g) (l: ∀ x, p x = f x) (r: ∀ x, q x = g x) :
    SameIntegral p q := by rwa [funext l,funext r]

lemma shift (h: SameIntegral f g) (l: ∀ x, p x = f x) (r: ∀ x, q x = g x) :
    (∫ z, p z) = ∫ z, q z := (h.transform l r).eq

end SameIntegral

lemma ibp_pair {f:Scalar} {p: Fin 2 → Scalar} (hf: X1 f p)
    {θ:Scalar} (ht: IsTestFunction θ) (i:Fin 2) :
    SameIntegral (fun z => f z*dx i θ z) (fun z => -(p i z*θ z)) :=
  ⟨test_mul_int (dir_test ht _) hf.cont,(test_mul_int ht (hf.grad i)).neg,by
    rw [integral_neg,x1_ibp hf ht]⟩
end
def flux (u:Velocity) (i:Fin 2) (z:SpaceTime) :=
  uc u 1 z*du u i 0 z - uc u 0 z*du u i 1 z

def F (u:Velocity) (θ:Scalar) (z:SpaceTime): ℝ :=
  ⟪joint u z, rot θ z⟫_ℝ

def kinetic (u:Velocity) (z:SpaceTime) :=
  (uc u 0 z*uc u 0 z + uc u 1 z*uc u 1 z)/2

def dkinetic (u:Velocity) (j:Fin 2) (z:SpaceTime) :=
  uc u 0 z*du u 0 j z + uc u 1 z*du u 1 j z

lemma curl_ibp {u:Velocity} (hu: Regular u)
    {θ:Scalar} (ht: IsTestFunction θ) :
    SameIntegral (F u θ) (fun z => -(vort u z*θ z)) := by
  refine ((ibp_pair (reg_x1 hu 1) ht 0).sub
    (ibp_pair (reg_x1 hu 0) ht 1)).transform ?_ ?_
  · intro z
    rw [F,inner_rot]
    unfold uc joint
    ring
  · intro z
    unfold vort curl du
    ring

lemma convection_ibp {u:Velocity} (hu: Regular u) (i:Fin 2)
    {θ:Scalar} (ht: IsTestFunction θ) :
    SameIntegral (fun z => uc u i z*F u θ z)
      (fun z => -((uc u i z*vort u z + flux u i z)*θ z)) := by
  have h := reg_x1 hu i
  refine ((ibp_pair (h.mul (reg_x1 hu 1)) ht 0).sub
    (ibp_pair (h.mul (reg_x1 hu 0)) ht 1)).transform ?_ ?_
  · intro z
    rw [F,inner_rot]
    unfold uc joint
    ring
  · intro z
    unfold flux vort curl du uc
    ring

lemma kinetic_x1 {u:Velocity} (hu: Regular u) :
    X1 (kinetic u) (dkinetic u) := by
  have a := reg_x1 hu 0
  have b := reg_x1 hu 1
  refine ⟨((a.cont.mul a.cont).add (b.cont.mul b.cont)).div_const 2,fun i =>
    (a.cont.mul (a.grad i)).add (b.cont.mul (b.grad i)),?_⟩
  intro j z hz
  have h := (((a.mul a).deriv j z hz).add ((b.mul b).deriv j z hz)).div_const 2
  convert h using 1 <;> try rfl
  unfold dkinetic
  ring
lemma zero_kinetic {u:Velocity} (hu: Regular u)
    {θ:Scalar} (ht: IsTestFunction θ) :
    SameIntegral (fun z => dkinetic u 1 z*dx 0 θ z - dkinetic u 0 z*dx 1 θ z)
      (fun _ => 0) := by
  have h1 := ibp_pair (kinetic_x1 hu) (dir_test ht (sv 0)) 1
  have h0 := ibp_pair (kinetic_x1 hu) (dir_test ht (sv 1)) 0
  have e: SameIntegral (fun _ => 0)
      (fun z => dkinetic u 1 z*dx 0 θ z - dkinetic u 0 z*dx 1 θ z) := by
    refine (h0.sub h1).transform ?_ ?_
    · intro z
      simp only [dx,dir_comm ht (sv 0) (sv 1),sub_self]
    · intro z
      simp only [dx]
      ring
  exact ⟨e.right,e.left,e.eq.symm⟩

lemma convection_pair {u:Velocity} (hu: Regular u)
    (div: ∀ t≥0, IsDivergenceFree (u t))
    {θ:Scalar} (ht: IsTestFunction θ) :
    SameIntegral (fun z => ∑ i:Fin 2, uc u i z*F u (dx i θ) z)
      (fun z => -(vort u z * ∑ i:Fin 2, uc u i z*dx i θ z)) := by
  have h0 := convection_ibp hu 0 (dir_test ht (sv 0))
  have h1 := convection_ibp hu 1 (dir_test ht (sv 1))
  have hk := zero_kinetic hu ht
  have hh := (h0.add h1)
  have hh' := hh.sub (show SameIntegral (fun _ => 0)
      (fun z => dkinetic u 1 z*dx 0 θ z - dkinetic u 0 z*dx 1 θ z) from
    ⟨hk.right,hk.left,hk.eq.symm⟩)
  refine hh'.transform ?_ ?_
  · intro z
    rw [Fin.sum_univ_two,sub_zero]
  · intro z
    rw [Fin.sum_univ_two]
    by_cases hz: 0≤z.1
    · have hD := div z.1 hz z.2
      rw [Fin.sum_univ_two] at hD
      have he: du u 0 0 z = -du u 1 1 z := eq_neg_of_add_eq_zero_left hD
      unfold flux dkinetic dx
      rw [he]
      ring
    · have hn: z ∉ tsupport θ := fun hp => hz (ht.2.2 hp).1.le
      simp only [dx,dir_zero hn,mul_zero,add_zero,neg_zero,sub_zero]
def combinedScalar (α κ:ℝ) (u:Velocity) (m:Rotation) (θ:Scalar): Scalar :=
  fun z => (vort u z + α/κ*joint m z)*advTest u θ z +
    (α ^ 2/κ)*vort u z*θ z

def microScalar (α κ:ℝ) (u:Velocity) (m:Rotation) (θ:Scalar): Scalar :=
  fun z => joint m z*advTest u θ z + κ*joint m z*lapTest θ z +
    α*vort u z*θ z

lemma adv_int {u:Velocity} (hu: Regular u) {m:Rotation}
    (hm: ContinuousOn (joint m) posTime) {θ:Scalar} (h: IsTestFunction θ) :
    Integrable (fun z => joint m z*advTest u θ z) := by
  have hl (j:Fin 2) :=
    test_mul_int (dir_test h (sv j)) (hm.mul (component_cont hu.cont j))
  have hx := test_mul_int (dir_test h timeVec) hm
  simp only [advTest,Fin.sum_univ_two,dt,dx,mul_add,← mul_assoc]
  exact hx.add ((hl 0).add (hl 1))

lemma pair_combined {α κ:ℝ} {u:Velocity} {m:Rotation}
    (hu: Regular u) (hm: ContinuousOn (joint m) posTime)
    (div: ∀ t≥0, IsDivergenceFree (u t))
    {θ:Scalar} (h: IsTestFunction θ) :
    SameIntegral (combinedEq α κ u m θ) (combinedScalar α κ u m θ) := by
  have ht := curl_ibp hu (dir_test h timeVec)
  have ha := convection_pair hu div h
  have hv := curl_ibp hu h
  have hw := SameIntegral.same (adv_int hu hm h)
  refine (((hw.scale (α/κ)).sub (ht.add ha)).sub (hv.scale (α^2/κ))).transform ?_ ?_
  · intro z
    simp only [combinedEq, F, joint, dt, uc]
    ring
  · intro z
    simp only [combinedScalar, advTest, dt, uc]
    ring

lemma pair_micro {α κ:ℝ} {u:Velocity} {m:Rotation}
    (hu: Regular u) (hm: ContinuousOn (joint m) posTime)
    {θ:Scalar} (h: IsTestFunction θ) :
    SameIntegral (microEq α κ u m θ) (microScalar α κ u m θ) := by
  have hi (j:Fin 2) := test_mul_int (dir_test (dir_test h (sv j)) (sv j)) hm
  have hl: Integrable (fun z => joint m z*lapTest θ z) := by
    simp only [lapTest,Fin.sum_univ_two,mul_add,dx]
    exact (hi 0).add (hi 1)
  have ha := SameIntegral.same (adv_int hu hm h)
  refine ((ha.add ((SameIntegral.same hl).scale κ)).sub
    ((curl_ibp hu h).scale α)).transform ?_ ?_
  · intro z
    rw [micro_id]
    simp only [F,joint]
    ring
  · intro z
    unfold microScalar
    ring
/-- Eliminate pressure and the second derivative coupling at the level of
the official spacetime weak identities. -/
theorem system_scalar_iff {α κ:ℝ} (hk: 0<κ) {u:Velocity} {m:Rotation}
    (hu: Regular u) (hm: ContinuousOn (joint m) posTime) :
    SatisfiesSystem α κ u m ↔
      (∀ t≥0, IsDivergenceFree (u t)) ∧
      (∀ θ:Scalar, IsTestFunction θ → (∫ z, combinedScalar α κ u m θ z) = 0) ∧
      (∀ θ:Scalar, IsTestFunction θ → (∫ z, microScalar α κ u m θ z) = 0) := by
  rw [system_iff hk hu.cont hm]
  constructor
  · rintro ⟨d,hg,hy⟩
    refine ⟨d,fun θ h => ?_,fun θ h => ?_⟩
    · rw [← (pair_combined hu hm d h).eq,hg θ h]
    · rw [← (pair_micro hu hm h).eq,hy θ h]
  · rintro ⟨d,hg,hy⟩
    refine ⟨d,fun θ h => ?_,fun θ h => ?_⟩
    · rw [(pair_combined hu hm d h).eq,hg θ h]
    · rw [(pair_micro hu hm h).eq,hy θ h]
section
open FourierTransform SchwartzMap
abbrev SF := Plane → ℝ
abbrev Test := SchwartzMap Plane ℝ
abbrev CTest := SchwartzMap Plane ℂ

def liftR (a:SF): Plane → ℂ := fun x => (a x:ℂ)
def liftS (a:Test): CTest := a.postcompCLM Complex.ofRealCLM
def realS (a: CTest): Test := a.postcompCLM Complex.reCLM

def K (a:SF) (x:Plane): ℝ :=
  ∫ ξ, Real.cos (2*Real.pi * ⟪x, ξ⟫_ℝ)*a ξ

def KS (a:Test): Test := realS (𝓕⁻ (liftS a))

lemma kernel_eq (a:Test) (x:Plane): KS a x = K a x := by
  let F: Plane → ℂ := fun y => Real.fourierChar ⟪y, x⟫_ℝ • liftS a y
  have hi: Integrable F := by
    apply Integrable.mono' ((liftS a).integrable (μ := volume)).norm
    · have hc: Continuous F := by
        unfold F
        fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards with y
      simp [F]
  change (𝓕⁻ (liftS a) x).re = _
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
  change Complex.reCLM (∫ y, F y) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  change (Real.fourierChar ⟪y,x⟫_ℝ • (a y:ℂ)).re = _
  rw [Circle.smul_def, smul_eq_mul,Real.fourierChar_apply,Complex.mul_re,
    Complex.exp_ofReal_mul_I_re,real_inner_comm]
  simp
lemma inv_real {a:SF} (he: ∀ x, a (-x) = a x) (x:Plane) :
    (starRingEnd ℂ) (𝓕⁻ (liftR a) x) = 𝓕⁻ (liftR a) x := by
  rw [Real.fourierInv_eq,← integral_conj]
  refine Eq.trans ?_ (integral_neg_eq_self (fun v => Real.fourierChar ⟪v,x⟫_ℝ • liftR a v)
    volume)
  apply integral_congr_ae
  filter_upwards with y
  simp [Circle.smul_def,smul_eq_mul,liftR,he,inner_neg_left,Real.fourierChar_apply,
    ← Complex.exp_conj, map_ofNat]

lemma inv_as_K {a:Test} (he: ∀ x, a (-x) = a x) :
    𝓕⁻ (liftR a) = liftR (K a) := by
  funext x
  rw [liftR,K]
  have hk: (𝓕⁻ (liftR a) x).re = K a x := by
    rw [← kernel_eq]
    change _ = (𝓕⁻ (liftS a) x).re
    rw [SchwartzMap.fourierInv_coe]
    rfl
  have hr := congrArg Complex.im (inv_real he x)
  simp only [Complex.conj_im] at hr
  apply Complex.ext
  · exact hk
  · simp only [Complex.ofReal_im]
    linarith

lemma liftS_KS {a:Test} (he: ∀ x, a (-x) = a x) :
    liftS (KS a) = 𝓕⁻ (liftS a) := by
  ext1 x
  rw [SchwartzMap.fourierInv_coe]
  change (KS a x:ℂ) = 𝓕⁻ (liftR a) x
  rw [inv_as_K he,kernel_eq]
  rfl

lemma kernel_ft {a:Test} (he: ∀ x, a (-x) = a x) :
    𝓕 (liftR (K a)) = liftR a := by
  rw [← inv_as_K he]
  change 𝓕 (𝓕⁻ ((liftS a): Plane → ℂ)) = (liftS a: Plane → ℂ)
  rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
lemma kernel_schwartz (a:Test): K a = (KS a:SF) :=
  funext fun x => (kernel_eq a x).symm

lemma K_integrable (a:Test): Integrable (K a) := by
  rw [kernel_schwartz]
  exact (KS a).integrable

lemma K_memLp (a:Test) (p:ℝ≥0∞): MemLp (K a) p := by
  rw [kernel_schwartz]
  exact (KS a).memLp p

lemma K_mass (a:Test): (∫ x, K a x) = a 0 := by
  rw [kernel_schwartz]
  change (∫ x, Complex.reCLM (𝓕⁻ (liftS a) x)) = _
  rw [Complex.reCLM.integral_comp_comm (𝓕⁻ (liftS a)).integrable]
  have h := congrArg (fun g: CTest => g 0) (fourier_fourierInv_eq (F := CTest) (liftS a))
  change (𝓕 (𝓕⁻ (liftS a))) 0 = liftS a 0 at h
  rw [SchwartzMap.fourier_coe,Real.fourier_eq] at h
  simp at h
  rw [h]
  rfl

lemma K_even (a:SF) (x:Plane): K a (-x) = K a x := by
  simp [K,inner_neg_left,Real.cos_neg]

lemma apply_as_convolution {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a:SF) (f: Plane → E) (x:Plane) :
    applyMultiplier a f x = ∫ y, K a y • f (x-y) := by
  rw [← integral_sub_left_eq_self (fun y => K a y • f (x-y)) volume x]
  simp only [sub_sub_cancel]
  rfl
end
section
variable {χ:SF}
lemma cut_one (h: IsCutoff χ) {x:Plane} (hx: ‖x‖ ≤ 1): χ x = 1 := by
  obtain ⟨_, h₁, h₂⟩ := h.2.2.1
  exact h₂ x (hx.trans_lt h₁)
lemma cut_zero (h: IsCutoff χ) {x:Plane} (hx: 2 ≤ ‖x‖): χ x = 0 := by
  obtain ⟨_, h₁, h₂⟩ := h.2.2.2
  exact h₂ x (h₁.le.trans hx)
lemma cut_even (h: IsCutoff χ) (x:Plane): χ (-x) = χ x :=
  le_antisymm (h.2.1 _ _ (norm_neg x).ge) (h.2.1 _ _ (norm_neg x).le)
lemma cut_compact (h: IsCutoff χ): HasCompactSupport χ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h' => hx (cut_zero h h'.le)
def cutT (h: IsCutoff χ): Test := (cut_compact h).toSchwartzMap h.1
def dil (r:ℝ) (a:SF): SF := fun ξ => a (r⁻¹ • ξ)
def shell (χ:SF): SF := fun ξ => χ ξ - χ ((2:ℝ) • ξ)
def scale (j:ℕ): ℝ := 2 ^ j
lemma scale_pos (j:ℕ): 0<scale j := by unfold scale; positivity
def low (χ:SF) (j:ℕ) := dil (scale j) χ
def band (χ:SF) (j:ℕ) := dil (scale j) (shell χ)
lemma band_eq (χ:SF) (j:ℕ) (ξ:Plane) :
    band χ j ξ = χ (((2:ℝ) ^ j)⁻¹ • ξ) - χ ((2*((2:ℝ) ^ j)⁻¹) • ξ) := by
  simp only [band,dil,scale,shell,smul_smul]
lemma shell_small (h: IsCutoff χ) {x:Plane} (hx: ‖x‖ ≤ 1/2): shell χ x = 0 := by
  rw [shell,cut_one h (by linarith: ‖x‖ ≤ 1),
    cut_one h (x := (2:ℝ) • x),sub_self]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num: (0:ℝ)≤2)]
  linarith
lemma shell_large (h: IsCutoff χ) {x:Plane} (hx: 2 ≤ ‖x‖): shell χ x = 0 := by
  rw [shell,cut_zero h hx,cut_zero h (x := (2:ℝ) • x),sub_self]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num: (0:ℝ)≤2)]
  linarith
lemma shell_even (h: IsCutoff χ) (x:Plane): shell χ (-x) = shell χ x := by
  simp only [shell,smul_neg,cut_even h]
lemma shell_compact (h: IsCutoff χ): HasCompactSupport (shell χ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h' => hx (shell_large h h'.le)
def shellT (h: IsCutoff χ): Test :=
  (shell_compact h).toSchwartzMap (by
    have h2: ContDiff ℝ ∞ (fun x: Plane => (2:ℝ) • x) := by fun_prop
    exact h.1.sub (h.1.comp h2))
end
section
variable {χ:SF} {r:ℝ}
lemma dil_smooth {a:SF} (ha: ContDiff ℝ ∞ a) (r:ℝ) :
    ContDiff ℝ ∞ (dil r a) := by
  have h: ContDiff ℝ ∞ (fun x: Plane => r⁻¹ • x) := by fun_prop
  exact ha.comp h
lemma dil_compact {a:SF} (ha: HasCompactSupport a) (hr: 0<r) :
    HasCompactSupport (dil r a) :=
  ha.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
lemma dil_even {a:SF} (ha: ∀ x, a (-x) = a x) (r:ℝ) (x:Plane) :
    dil r a (-x) = dil r a x := by simp only [dil, smul_neg,ha]
def lowT (h: IsCutoff χ) (j:ℕ): Test :=
  (dil_compact (cut_compact h) (scale_pos j)).toSchwartzMap (dil_smooth h.1 _)
def bandT (h: IsCutoff χ) (j:ℕ): Test :=
  (dil_compact (shell_compact h) (scale_pos j)).toSchwartzMap
    (dil_smooth ((shellT h).smooth ⊤) _)
lemma K_dil (a:SF) (hr: 0<r) (x:Plane) :
    K (dil r a) x = r^2*K a (r • x) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun ξ: Plane => Real.cos (2*Real.pi * ⟪r • x, ξ⟫_ℝ)*a ξ) hr.le
  rw [show Module.finrank ℝ Plane = 2 by exact finrank_euclideanSpace_fin,smul_eq_mul] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [dil, real_inner_smul_left, real_inner_smul_right,
    inv_mul_cancel_left₀ hr.ne']
end
section
open FourierTransform SchwartzMap
lemma K_prod {a b c:Test} (ha: ∀ x, a (-x) = a x) (hb: ∀ x, b (-x) = b x)
    (hc: ∀ x, c (-x) = c x) (h: ∀ x, a x*b x = c x) (x:Plane) :
    (∫ y, K a y*K b (x - y)) = K c x := by
  let A := liftS (KS a)
  let B := liftS (KS b)
  let C := liftS (KS c)
  have ft {d:Test} (hd: ∀ y, d (-y) = d y) :
      𝓕 (liftS (KS d)) = liftS d := by rw [liftS_KS hd,fourier_fourierInv_eq]
  have hf: 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) A B) = 𝓕 C := by
    ext1 ξ
    rw [fourier_convolution_apply, Real.fourier_mul_convolution_eq A.integrable B.integrable,
      ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
    dsimp only [A,B,C]
    rw [ft ha, ft hb, ft hc]
    change (a ξ:ℂ)*(b ξ:ℂ) = (c ξ:ℂ)
    rw [← Complex.ofReal_mul, h]
  have hi := congrArg (fun d: CTest => 𝓕⁻ d) hf
  simp only [fourierInv_fourier_eq] at hi
  have hx := congrArg (fun d: CTest => d x) hi
  rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def] at hx
  rw [kernel_schwartz,kernel_schwartz,kernel_schwartz]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  exact hx
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
def cv (a:SF) (f: Plane → E) (x:Plane): E := ∫ y, a y • f (x - y)
lemma apply_cv (a:SF) (f: Plane → E): applyMultiplier a f = cv (K a) f :=
  funext (apply_as_convolution a f)
lemma cv_swap (a:SF) (f: Plane → E) (x:Plane) :
    cv a f x = ∫ y, a (x-y) • f y := by
  rw [cv,← integral_sub_left_eq_self (fun y => a y • f (x-y)) volume x]
  simp only [sub_sub_cancel]

variable {a:SF} {f: Plane → E}
lemma ci [q.HolderConjugate p] (ha: MemLp a q) (hf: MemLp f p) (x:Plane) :
    Integrable (fun y => a y • f (x-y)) := by
  apply memLp_one_iff_integrable.mp
  exact (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).smul ha
lemma ci' [q.HolderConjugate p] (ha: MemLp a q) (hf: MemLp f p) (x:Plane) :
    Integrable (fun y => a (x-y) • f y) := by
  apply memLp_one_iff_integrable.mp
  exact hf.smul (ha.comp_measurePreserving (Measure.measurePreserving_sub_left volume x))
lemma cv_bound [q.HolderConjugate p] (ha: MemLp a q) (hf: MemLp f p) (x:Plane) :
    ‖cv a f x‖ₑ≤eLpNorm a q*eLpNorm f p := by
  let t := fun y => x - y
  have ht := Measure.measurePreserving_sub_left volume x
  have h := eLpNorm_smul_le_mul_eLpNorm (r := 1) (p := q) (q := p)
    (hf.comp_measurePreserving ht).1 ha.1
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_comp_measurePreserving hf.1 ht] at h
  exact le_trans (enorm_integral_le_lintegral_enorm _) h
end
section
variable {a b:SF} {f: Plane → E}
lemma cv_meas (ha: AEStronglyMeasurable a volume) (hf: AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (cv a f) volume :=
  (ha.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf).integral_prod_right'
lemma cv_top [q.HolderConjugate p] (ha: MemLp a q) (hf: MemLp f p) :
    MemLp (cv a f) ⊤ :=
  ⟨cv_meas ha.1 hf.1, lt_of_le_of_lt
    (eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall (cv_bound ha hf)))
    (ENNReal.mul_lt_top ha.2 hf.2)⟩
lemma cv_assoc [CompleteSpace E] [q.HolderConjugate p] (ha: Integrable a)
    (hb: Integrable b) (hbq: MemLp b q) (hf: MemLp f p) :
    cv a (cv b f) = cv (cv a b) f := by
  funext x
  symm
  exact convolution_assoc (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (fun r s z => mul_smul r s z) (x₀ := x)
    ha.1 hb.1 hf.1 (ha.ae_convolution_exists _ hb)
    (Eventually.of_forall (ci hbq.norm hf.norm))
    (ci (memLp_one_iff_integrable.mpr ha.norm) (cv_top hbq.norm hf.norm) x)
lemma apply_nested [CompleteSpace E] (hp: 1≤p) (hf: MemLp f p)
    {A B C:Test} (ha: ∀ x, A (-x) = A x) (hb: ∀ x, B (-x) = B x)
    (hc: ∀ x, C (-x) = C x) (h: ∀ x, A x*B x = C x) :
    applyMultiplier A (applyMultiplier B f) = applyMultiplier C f := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  have hm: cv (K A) (K B) = K C := funext (K_prod ha hb hc h)
  rw [apply_cv,apply_cv,apply_cv,cv_assoc (K_integrable A) (K_integrable B)
    (K_memLp B p.conjExponent) hf,hm]
end
section
variable {χ:SF} {f: Plane → E}
lemma scale_succ (j:ℕ): scale (j+1) = 2*scale j := by
  simp [scale,pow_succ,mul_comm]
lemma band_succ (j:ℕ): band χ (j+1) = low χ (j+1) - low χ j := by
  ext ξ
  simp only [band, low, dil, shell, Pi.sub_apply, smul_smul,scale_succ]
  rw [mul_inv, mul_inv_cancel_left₀ (by norm_num: (2:ℝ)≠0)]
lemma K_sub (a b:Test): K (a - b:SF) = K a - K b := by
  funext x
  have hi (d:Test): Integrable (fun ξ => Real.cos (2*Real.pi * ⟪x, ξ⟫_ℝ)*d ξ) := by
    apply Integrable.mono' d.integrable.norm
    · exact (Continuous.mul (by fun_prop) d.continuous).aestronglyMeasurable
    · filter_upwards with ξ
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  simp only [K,Pi.sub_apply,mul_sub,integral_sub (hi a) (hi b)]
lemma apply_sub_symbol (hp: 1≤p) (hf: MemLp f p) (a b:Test) :
    applyMultiplier (a - b:SF) f = applyMultiplier a f - applyMultiplier b f := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  rw [apply_cv,apply_cv,apply_cv,K_sub]
  funext x
  simp only [cv,Pi.sub_apply,sub_smul,integral_sub (ci (K_memLp a p.conjExponent) hf x)
    (ci (K_memLp b p.conjExponent) hf x)]
lemma low_decomp (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (N:ℕ) :
    applyMultiplier χ f + (∑ j ∈ Finset.range N, applyMultiplier (band χ (j+1)) f)
    = applyMultiplier (low χ N) f := by
  induction N with
  | zero =>
    have hz: low χ 0 = χ := by ext; simp [low,scale,dil]
    simp [hz]
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc, ih, band_succ,
      show applyMultiplier (low χ (n+1) - low χ n) f = _ from
        apply_sub_symbol hp hf (lowT h (n+1)) (lowT h n)]
    exact add_sub_cancel _ _
section
lemma dil_norm (r:ℝ) (hr: 0<r) (x:Plane): ‖r⁻¹ • x‖ = ‖x‖ / r := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),div_eq_inv_mul]
lemma low_one (h: IsCutoff χ) (j:ℕ) {x:Plane} (hx: ‖x‖ ≤ scale j) :
    low χ j x = 1 := by
  apply cut_one h
  rw [dil_norm _ (scale_pos j)]
  exact (div_le_one (scale_pos j)).mpr hx
lemma low_large (h: IsCutoff χ) (j:ℕ) {x:Plane} (hx: scale (j+1) ≤ ‖x‖) :
    low χ j x = 0 := by
  apply cut_zero h
  rw [dil_norm _ (scale_pos j)]
  exact (le_div_iff₀ (scale_pos j)).mpr (by rwa [scale_succ] at hx)
lemma band_large (h: IsCutoff χ) (j:ℕ) {x:Plane} (hx: scale (j+1) ≤ ‖x‖) :
    band χ j x = 0 := by
  apply shell_large h
  rw [dil_norm _ (scale_pos j)]
  exact (le_div_iff₀ (scale_pos j)).mpr (by rwa [scale_succ] at hx)
variable [CompleteSpace E]
lemma repro_band (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (j:ℕ) :
    applyMultiplier (low χ (j+1)) (applyMultiplier (band χ j) f) =
      applyMultiplier (band χ j) f := by
  refine apply_nested hp hf (A := lowT h (j+1)) (B := bandT h j) (C := bandT h j)
    (dil_even (cut_even h) _) (dil_even (shell_even h) _) (dil_even (shell_even h) _) ?_
  intro x
  change low χ (j+1) x*band χ j x = band χ j x
  rcases le_total ‖x‖ (scale (j+1)) with hx|hx
  · rw [low_one h _ hx,one_mul]
  · rw [band_large h _ hx,mul_zero]
lemma repro_low (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (j:ℕ) :
    applyMultiplier (low χ (j+1)) (applyMultiplier (low χ j) f) =
      applyMultiplier (low χ j) f := by
  refine apply_nested hp hf (A := lowT h (j+1)) (B := lowT h j) (C := lowT h j)
    (dil_even (cut_even h) _) (dil_even (cut_even h) _) (dil_even (cut_even h) _) ?_
  intro x
  change low χ (j+1) x*low χ j x = low χ j x
  rcases le_total ‖x‖ (scale (j+1)) with hx|hx
  · rw [low_one h _ hx,one_mul]
  · rw [low_large h _ hx,mul_zero]
end
end
section
variable {f: Plane → E} {r:ℝ}
def zoom (r:ℝ) (x:Plane) (f: Plane → E) := fun y: Plane => f (x - r⁻¹ • y)
lemma zoom_cv (a:SF) (hr: 0<r) (f: Plane → E) (x:Plane) :
    applyMultiplier (dil r a) f x = ∫ y, K a y • zoom r x f y := by
  rw [apply_as_convolution]
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y: Plane => K a (r • y) • f (x-y)) hr.le
  rw [show Module.finrank ℝ Plane = 2 by exact finrank_euclideanSpace_fin,
    ← integral_smul] at h
  simpa only [K_dil a hr, zoom, smul_inv_smul₀ hr.ne',smul_smul] using h.symm
lemma zoom_mp (hr: 0<r): MeasurePreserving (fun y: Plane => r⁻¹ • y)
    volume (ENNReal.ofReal (r^2) • volume) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    show Module.finrank ℝ Plane = 2 by exact finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_nonneg (sq_nonneg _)]
omit [NormedSpace ℝ E] in
lemma zoom_mem (hr: 0<r) (hf: MemLp f p) (x:Plane): MemLp (zoom r x f) p :=
  ((hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).smul_measure
    ENNReal.ofReal_ne_top).comp_measurePreserving (zoom_mp hr)
def order (p:ℝ≥0∞): ℝ := 2*(p⁻¹).toReal
omit [NormedSpace ℝ E] in
lemma zoom_norm (hr: 0<r) (hf: MemLp f p) (x:Plane) :
    eLpNorm (zoom r x f) p = ENNReal.ofReal (r ^ order p)*eLpNorm f p := by
  have ht := Measure.measurePreserving_sub_left volume x
  have hs := (hf.comp_measurePreserving ht).smul_measure (c := ENNReal.ofReal (r^2))
    ENNReal.ofReal_ne_top
  have h := eLpNorm_comp_measurePreserving (p := p) hs.1 (zoom_mp hr)
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity), eLpNorm_comp_measurePreserving hf.1 ht,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) ENNReal.toReal_nonneg,one_div,
    ← Real.rpow_natCast_mul hr.le] at h
  simp only [Nat.cast_ofNat,smul_eq_mul] at h
  exact h
end
section
variable {χ:SF} {f: Plane → E}
lemma zoom_bound {r:ℝ} (a:Test) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p)
    (x:Plane): ‖applyMultiplier (dil r a) f x‖ₑ ≤
      eLpNorm (K a) p.conjExponent*(ENNReal.ofReal (r ^ order p)*eLpNorm f p) := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  rw [zoom_cv a hr,← zoom_norm hr hf x]
  exact le_trans (enorm_integral_le_lintegral_enorm _)
    (by rw [← eLpNorm_one_eq_lintegral_enorm]
        exact eLpNorm_smul_le_mul_eLpNorm (q := p) (p := p.conjExponent)
          (zoom_mem hr hf x).1 (K_memLp a p.conjExponent).1)
def weight (s:ℝ) (j:ℕ): ℝ≥0∞ := ENNReal.ofReal ((2:ℝ) ^ ((j:ℝ)*s))
lemma weight_eq (s:ℝ) (j:ℕ): weight s j = ENNReal.ofReal ((scale j)^s) := by
  unfold weight scale
  rw [Real.rpow_natCast_mul (by norm_num: (0:ℝ)≤2)]
lemma weight_add (s t:ℝ) (j:ℕ): weight (s+t) j = weight s j*weight t j := by
  simp only [weight_eq,Real.rpow_add (scale_pos _), ENNReal.ofReal_mul
    (Real.rpow_nonneg (scale_pos _).le _)]
lemma weight_succ (s:ℝ) (j:ℕ) :
    weight s (j+1) = ENNReal.ofReal ((2:ℝ)^s)*weight s j := by
  rw [weight_eq,scale_succ,Real.mul_rpow (by norm_num) (scale_pos _).le,
    ENNReal.ofReal_mul (by positivity), weight_eq]
def bernC (χ:SF) (p:ℝ≥0∞) :=
  eLpNorm (K χ) p.conjExponent*ENNReal.ofReal ((2:ℝ)^order p)
lemma bern_fin (h: IsCutoff χ) (p:ℝ≥0∞): bernC χ p ≠ ⊤ :=
  ENNReal.mul_ne_top (K_memLp (cutT h) p.conjExponent).2.ne ENNReal.ofReal_ne_top
lemma bern (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p)
    (j:ℕ) (he: applyMultiplier (low χ (j+1)) f = f) (x:Plane) :
    ‖f x‖ₑ≤bernC χ p*(weight (order p) j*eLpNorm f p) := by
  have hz := zoom_bound (cutT h) (scale_pos (j+1)) hp hf x
  rw [← weight_eq, weight_succ, mul_assoc, ← mul_assoc] at hz
  rw [← congrFun he x]
  exact hz
lemma cv_comm (a b:SF): cv a b = cv b a := by
  ext x
  rw [cv_swap,cv]
  simp only [smul_eq_mul,mul_comm]
lemma cv_inter [CompleteSpace E] (hp: 1≤p) (hf: MemLp f p)
    (a b:Test): cv a (cv b f) = cv b (cv a f) := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  rw [cv_assoc a.integrable b.integrable (b.memLp p.conjExponent) hf,
      cv_assoc b.integrable a.integrable (a.memLp p.conjExponent) hf,cv_comm]
lemma inv_scale_lim: Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num: (1:ℝ)<2))
lemma low_limit [CompleteSpace E] (h: IsCutoff χ) (hf: Continuous f) {C:ℝ} (hb: ∀ x, ‖f x‖ ≤ C)
    (x:Plane) :
    Tendsto (fun n => applyMultiplier (low χ n) f x) atTop (𝓝 (f x)) := by
  have hi: Integrable (K χ) := K_integrable (cutT h)
  have hc: Continuous (K χ) := by
    change Continuous (K (cutT h))
    rw [kernel_schwartz]; exact (KS (cutT h)).continuous
  have hm: (∫ y, K χ y • f x) = f x := by
    have hm': (∫ y, K χ y) = 1 := (K_mass (cutT h)).trans (cut_one h (by simp))
    rw [integral_smul_const,hm',one_smul]
  simp only [low,zoom_cv χ (scale_pos _)]
  conv_rhs => rw [← hm]
  apply tendsto_integral_of_dominated_convergence (fun y => ‖K χ y‖ * C)
  · intro n
    apply Continuous.aestronglyMeasurable
    exact hc.smul (hf.comp (by apply continuous_const.sub; fun_prop))
  · exact hi.norm.mul_const _
  · intro n
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · filter_upwards with y
    have ht: Tendsto (fun n => x - (scale n)⁻¹ • y) atTop (𝓝 x) := by
      simpa only [zero_smul, sub_zero] using
        tendsto_const_nhds (x := x) |>.sub (inv_scale_lim.smul (tendsto_const_nhds (x := y)))
    exact tendsto_const_nhds.smul ((hf.tendsto x).comp ht)
lemma cv_real_bound {a:SF} [q.HolderConjugate p] (ha: MemLp a q) (hf: MemLp f p)
    (x:Plane): ‖cv a f x‖ ≤ (eLpNorm a q).toReal*(eLpNorm f p).toReal := by
  simpa only [toReal_enorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ha.2.ne hf.2.ne) (cv_bound ha hf x)
lemma low_test [CompleteSpace E] (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p)
    (g:SF) (hg: ContDiff ℝ ∞ g) (hgc: HasCompactSupport g) :
    Tendsto (fun n => ∫ y, g y • applyMultiplier (low χ n) f y) atTop
      (𝓝 (∫ y, g y • f y)) := by
  let a: Plane → ℝ := fun y => g (-y)
  have hac: HasCompactSupport a := hgc.comp_homeomorph (Homeomorph.neg Plane)
  have had: ContDiff ℝ ∞ a := hg.comp contDiff_id.neg
  let A := hac.toSchwartzMap had
  have hcv: Continuous (cv a f) :=
    hac.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) had.continuous
      (hf.locallyIntegrable hp)
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  have hl := low_limit h hcv (cv_real_bound (had.continuous.memLp_of_hasCompactSupport (p := p.conjExponent) hac) hf) 0
  have swap (n:ℕ): applyMultiplier (low χ n) (cv a f) = cv a (applyMultiplier (low χ n) f) := by
    rw [apply_cv,apply_cv]
    change cv (K (lowT h n)) (cv A f) = cv A (cv (K (lowT h n)) f)
    rw [kernel_schwartz]
    exact cv_inter hp hf _ _
  have h0 (l: Plane → E): cv a l 0 = ∫ y, g y • l y := by
    rw [cv_swap]; simp only [a,zero_sub,neg_neg]
  simp_rw [swap,h0] at hl
  exact hl
end
section
open SchwartzMap
def decay3 (x:Plane) := ((1+‖x‖)^3)⁻¹
lemma decay3_lp (hp: 1≤p): MemLp decay3 p := by
  have hc: Continuous decay3 := by unfold decay3; fun_prop (disch := intro x; positivity)
  by_cases h: p = ⊤
  · subst p
    apply memLp_top_of_bound hc.aestronglyMeasurable 1
    filter_upwards with y
    rw [decay3,Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable (zero_lt_one.trans_le hp).ne' h]
  have hp' := ENNReal.toReal_mono h hp
  rw [ENNReal.toReal_one] at hp'
  have he (x:Plane): ‖decay3 x‖ ^ p.toReal = (1 + ‖x‖) ^ (-(3*p.toReal)) := by
    rw [decay3,Real.norm_of_nonneg (by positivity),Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity),show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast_mul (by positivity)]
  simp_rw [he]
  apply integrable_one_add_norm
  rw [show Module.finrank ℝ Plane = 2 by exact finrank_euclideanSpace_fin]
  push_cast
  linarith
lemma rapid (a: SchwartzMap Plane E) :
    ∃ C:ℝ, ∀ y:Plane, (1+‖y‖)^3 * ‖a y‖ ≤ C := by
  have h := fun x => one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (3,0))
    (k := 3) (n := 0) le_rfl le_rfl a x
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨_,h⟩
lemma rapid_loc (a: SchwartzMap Plane E) :
    ∃ C:ℝ, ∀ (x y z:Plane), z ∈ Metric.ball x 1 → ‖a (z-y)‖ ≤ C*decay3 (x-y) := by
  obtain ⟨C,h⟩ := rapid a
  refine ⟨2^3*C,fun x y z hz => ?_⟩
  rw [decay3,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have hd: ‖x-z‖ < 1 := by rw [← dist_eq_norm,dist_comm]; exact hz
  have hn: 1 + ‖x-y‖ ≤ 2*(1+‖z-y‖) := by
    have h': ‖x-y‖ ≤ ‖x-z‖ + ‖z-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [norm_nonneg (z-y)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 3)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)
section
variable {f: Plane → E}
def sd (a:Test) := fderivCLM ℝ Plane ℝ a
def cvD (a:Test) (f: Plane → E) (x y:Plane) :=
  (sd a (x-y)).smulRight (f y)
lemma cvD_i (a:Test) (hp: 1≤p) (hf: MemLp f p) (x:Plane) :
    Integrable (cvD a f x) := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  apply Integrable.mono' (ci' ((sd a).memLp p.conjExponent volume).norm hf.norm x)
  · exact (ContinuousLinearMap.smulRightL ℝ Plane E).aestronglyMeasurable_comp₂
      ((sd a).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable hf.1
  · filter_upwards with y
    exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
lemma cv_deriv [CompleteSpace E] (a:Test) (hp: 1≤p) (hf: MemLp f p) (x:Plane) :
    HasFDerivAt (cv a f) (∫ y, cvD a f x y) x := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  have hq := ENNReal.HolderConjugate.one_le p.conjExponent p
  obtain ⟨C,hC⟩ := rapid_loc (sd a)
  have hv: cv a f = fun z => ∫ y, a (z-y) • f y := funext (cv_swap _ _)
  rw [hv]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := cvD a f)
    (bound := fun y => (C*decay3 (x-y)) * ‖f y‖)
    (Metric.ball_mem_nhds x zero_lt_one) ?_ (ci' (a.memLp p.conjExponent volume) hf x)
    (cvD_i a hp hf x).1 ?_ ?_ ?_
  · exact Eventually.of_forall fun z => (ci' (a.memLp p.conjExponent volume) hf z).1
  · filter_upwards with y
    intro z hz
    rw [cvD, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hC _ _ _ hz) (norm_nonneg _)
  · exact ci' ((decay3_lp hq).const_mul C) hf.norm x
  · filter_upwards with y
    intro z _
    have h := (a.differentiable (z-y)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)
    simpa only [Function.comp_def, id, ContinuousLinearMap.comp_id,cvD,sd,
      fderivCLM_apply] using h.smul_const (f y)
end
end
section
variable [CompleteSpace E] {f: Plane → E}
def D (v:Plane) (a:Test): Test :=
  (sd a).postcompCLM (ContinuousLinearMap.apply ℝ ℝ v)
lemma cv_d (a:Test) (hp: 1≤p) (hf: MemLp f p) (v x:Plane) :
    fderiv ℝ (cv a f) x v = cv (D v a) f x := by
  rw [(cv_deriv a hp hf x).fderiv,ContinuousLinearMap.integral_apply (cvD_i a hp hf x),cv_swap]
  rfl
lemma cv_C1 (a:Test) (hp: 1≤p) (hf: MemLp f p) :
    ContDiff ℝ 1 (cv a f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (cv_deriv a hp hf x).differentiableAt, ?_⟩
  have hD: fderiv ℝ (cv a f) = fun x => ∫ y, cvD a f x y :=
    funext fun x => (cv_deriv a hp hf x).fderiv
  rw [hD,continuous_iff_continuousAt]
  intro x
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  have hq := ENNReal.HolderConjugate.one_le p.conjExponent p
  obtain ⟨C,hC⟩ := rapid_loc (sd a)
  refine continuousAt_of_dominated (F := cvD a f)
    (bound := fun y => (C*decay3 (x-y)) * ‖f y‖)
    (Eventually.of_forall fun z => (cvD_i a hp hf z).1) ?_
    (ci' ((decay3_lp hq).const_mul C) hf.norm x) ?_
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with z hz
    filter_upwards with y
    rw [cvD, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hC _ _ _ hz) (norm_nonneg _)
  · filter_upwards with y
    exact ((ContinuousLinearMap.smulRightL ℝ Plane E).continuous.comp
      ((sd a).continuous.comp (continuous_id.sub continuous_const))).clm_apply
        continuous_const |>.continuousAt
lemma apply_C1 (a:Test) (hp: 1≤p) (hf: MemLp f p) :
    ContDiff ℝ 1 (applyMultiplier a f) := by
  rw [apply_cv,kernel_schwartz]
  exact cv_C1 _ hp hf
end
section
variable {χ:SF} {f: Plane → E} {s:ℝ}
def symb (χ:SF): ℕ → SF
  | 0 => χ
  | j + 1 => band χ (j+1)
def block (χ:SF) (f: Plane → E) (j:ℕ) := applyMultiplier (symb χ j) f
def blkT (h: IsCutoff χ): ℕ → Test
  | 0 => cutT h
  | j+1 => bandT h (j+1)
lemma coe_blk (h: IsCutoff χ) (j:ℕ): (blkT h j:SF) = symb χ j := by cases j <;> rfl
lemma blk_C1 [CompleteSpace E] (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p)
    (j:ℕ): ContDiff ℝ 1 (block χ f j) := by
  rw [block,← coe_blk h]
  exact apply_C1 _ hp hf
lemma blk_repro [CompleteSpace E] (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p)
    (j:ℕ): applyMultiplier (low χ (j+1)) (block χ f j) = block χ f j := by
  cases j with
  | zero =>
    have hz: low χ 0 = χ := by ext; simp [low,scale,dil]
    have h' := repro_low h hp hf 0
    rw [hz] at h'
    exact h'
  | succ j => exact repro_band h hp hf (j+1)
lemma blk_partial (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (n:ℕ) :
    (∑ j ∈ Finset.range (n+1), block χ f j) = applyMultiplier (low χ n) f := by
  rw [Finset.sum_range_succ',add_comm]
  exact low_decomp h hp hf n

def blkTerm (χ:SF) (p:ℝ≥0∞) (s:ℝ) (f: Plane → E) (j:ℕ) :=
  weight s j*eLpNorm (block χ f j) p
lemma besov_eq (χ:SF) (p:ℝ≥0∞) (s:ℝ) (f: Plane → E) :
    besovNorm χ p s f = ENNReal.ofReal ((2:ℝ)^(-s))*eLpNorm (applyMultiplier χ f) p +
      ∑' j:ℕ, weight s j*eLpNorm (applyMultiplier (band χ j) f) p := by
  have h (j:ℕ): band χ j = _ := funext (band_eq χ j)
  simp only [besovNorm,weight,h]
lemma weight_pos (s:ℝ) (j:ℕ): 0<weight s j := ENNReal.ofReal_pos.mpr (by positivity)
lemma remove_weight {a b:ℝ≥0∞} (ha: 0<a) (h: a*b < ⊤): b < ⊤ := by
  rcases ENNReal.mul_lt_top_iff.mp h with ht|ht|ht
  · exact ht.2
  · exact (ha.ne' ht).elim
  · exact ht ▸ ENNReal.zero_lt_top
lemma blkTerm_fin (hf: MemBesov χ p s f): (∑' j, blkTerm χ p s f j) < ⊤ := by
  have h := hf.2
  rw [besov_eq, ENNReal.add_lt_top] at h
  rw [ENNReal.tsum_eq_add_tsum_ite 0, ENNReal.add_lt_top]
  constructor
  · simpa [blkTerm,weight,block,symb] using
      remove_weight (ENNReal.ofReal_pos.mpr (by positivity)) h.1
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) h.2
    intro j
    cases j <;> simp [blkTerm,block,symb]
lemma blk_lp [CompleteSpace E] (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p s f)
    (j:ℕ): MemLp (block χ f j) p :=
  ⟨(blk_C1 h hp hf.1 j).continuous.aestronglyMeasurable,
   remove_weight (weight_pos s j) ((ENNReal.le_tsum (f := blkTerm χ p s f) j).trans_lt
     (blkTerm_fin hf))⟩
end
section
variable {χ:SF} {f: Plane → E} {s t:ℝ}
section
lemma scale_ge (j:ℕ): 1≤scale j := one_le_pow₀ (by norm_num)
lemma weight_mono (hst: s≤t) (j:ℕ): weight s j≤weight t j := by
  rw [weight_eq,weight_eq]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (scale_ge j) hst)
lemma blkTerm_mono (χ:SF) (p:ℝ≥0∞) (hst: s≤t) (f: Plane → E) (j:ℕ) :
    blkTerm χ p s f j≤blkTerm χ p t f j :=
  mul_le_mul_left (weight_mono hst j) _
def major (χ:SF) (p:ℝ≥0∞) (f: Plane → E) (j:ℕ) :=
  (bernC χ p*blkTerm χ p (order p) f j).toReal
lemma major_nn (χ:SF) (p:ℝ≥0∞) (f: Plane → E) (j:ℕ): 0≤major χ p f j :=
  ENNReal.toReal_nonneg
lemma major_sum (h: IsCutoff χ) (hs: order p≤s) (hf: MemBesov χ p s f) :
    Summable (major χ p f) := by
  apply ENNReal.summable_toReal
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (bern_fin h p)
    ((ENNReal.tsum_le_tsum (blkTerm_mono χ p hs f)).trans_lt (blkTerm_fin hf)).ne
variable [CompleteSpace E]
lemma major_bound (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p s f)
    (j:ℕ) (x:Plane): ‖block χ f j x‖ ≤ major χ p f j := by
  have hj := blk_lp h hp hf j
  have hfin: bernC χ p*blkTerm χ p (order p) f j ≠ ⊤ :=
    ENNReal.mul_ne_top (bern_fin h p) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.2.ne)
  simpa only [toReal_enorm,major] using
    ENNReal.toReal_mono hfin (bern h hp hj j (blk_repro h hp hf.1 j) x)
omit [CompleteSpace E] in
def reconstruct (χ:SF) (f: Plane → E) (x:Plane) := ∑' j, block χ f j x
lemma recon_cont (h: IsCutoff χ) (hp: 1≤p) (hs: order p≤s) (hf: MemBesov χ p s f) :
    Continuous (reconstruct χ f) :=
  continuous_tsum (fun j => (blk_C1 h hp hf.1 j).continuous) (major_sum h hs hf)
    (major_bound h hp hf)
lemma low_recon (h: IsCutoff χ) (hp: 1≤p) (hs: order p≤s) (hf: MemBesov χ p s f)
    (x:Plane): Tendsto (fun n => applyMultiplier (low χ n) f x) atTop (𝓝 (reconstruct χ f x)) := by
  have hm: Summable (fun j => block χ f j x) :=
    .of_norm_bounded (major_sum h hs hf) (fun j => major_bound h hp hf j x)
  simp_rw [← blk_partial h hp hf.1,Finset.sum_apply]
  exact hm.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
lemma low_bound (h: IsCutoff χ) (hp: 1≤p) (hs: order p≤s) (hf: MemBesov χ p s f)
    (n:ℕ) (x:Plane): ‖applyMultiplier (low χ n) f x‖ ≤ ∑' j, major χ p f j := by
  rw [← blk_partial h hp hf.1,Finset.sum_apply]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => major_bound h hp hf j x).trans
    ((major_sum h hs hf).sum_le_tsum _ fun _ _ => ENNReal.toReal_nonneg))
end
end
section
variable {χ:SF} {f g: Plane → E} {s:ℝ}
section
lemma apply_ae (a:SF) (h: f =ᵐ[volume] g): applyMultiplier a f = applyMultiplier a g := by
  funext x
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]
lemma besov_ae (χ:SF) (p:ℝ≥0∞) (s:ℝ) (h: f =ᵐ[volume] g) :
    besovNorm χ p s f = besovNorm χ p s g := by
  simp only [besov_eq,apply_ae _ h]
lemma mem_ae (hf: MemBesov χ p s f) (h: f =ᵐ[volume] g): MemBesov χ p s g :=
  ⟨hf.1.ae_eq h,by rw [← besov_ae χ p s h]; exact hf.2⟩
variable [CompleteSpace E]
lemma recon_ae (h: IsCutoff χ) (hp: 1≤p) (hs: order p≤s) (hf: MemBesov χ p s f) :
    reconstruct χ f =ᵐ[volume] f := by
  refine ae_eq_of_integral_contDiff_smul_eq (recon_cont h hp hs hf).locallyIntegrable
    (hf.1.locallyIntegrable hp) ?_
  intro g hg gc
  refine tendsto_nhds_unique ?_ (low_test h hp hf.1 g hg gc)
  apply tendsto_integral_of_dominated_convergence (fun y => ‖g y‖ * ∑' j, major χ p f j)
  · intro n
    exact (hg.continuous.smul (apply_C1 (lowT h n) hp hf.1).continuous).aestronglyMeasurable
  · exact (hg.continuous.integrable_of_hasCompactSupport gc).norm.mul_const _
  · intro n
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (low_bound h hp hs hf n y) (norm_nonneg _)
  · filter_upwards with y
    exact tendsto_const_nhds.smul (low_recon h hp hs hf y)
lemma recon_eq (h: IsCutoff χ) (hp: 1≤p) (hs: order p≤s) (hf: MemBesov χ p s f)
    (hc: Continuous f): reconstruct χ f = f :=
  Measure.eq_of_ae_eq (recon_ae h hp hs hf) (recon_cont h hp hs hf) hc
lemma recon_bound (h: IsCutoff χ) (hp: 1≤p) (hs: order p≤s) (hf: MemBesov χ p s f)
    (x:Plane): ‖reconstruct χ f x‖ ≤ ∑' j, major χ p f j :=
  le_of_tendsto (low_recon h hp hs hf x).norm (Eventually.of_forall fun n => low_bound h hp hs hf n x)
lemma embed_top (h: IsCutoff χ) (hp: 1≤p) (hs: order p≤s) (hf: MemBesov χ p s f) :
    MemLp f ⊤ := by
  have hr: MemLp (reconstruct χ f) ⊤ :=
    memLp_top_of_bound (recon_cont h hp hs hf).aestronglyMeasurable _
      (Eventually.of_forall (recon_bound h hp hs hf))
  exact hr.ae_eq (recon_ae h hp hs hf)
end
end
section
variable {r:ℝ} {f: Plane → E}
section
def sk (r:ℝ) (a:SF): SF := fun y => r^2*a (r • y)
def op (r:ℝ) (a:SF) (f: Plane → E) := cv (sk r a) f
def shrink (r:ℝ) (f: Plane → E) := fun x: Plane => f (r⁻¹ • x)
lemma apply_op (hr: 0<r) (a:SF) (f: Plane → E) :
    applyMultiplier (dil r a) f = op r (K a) f := by
  rw [apply_cv, show K (dil r a) = sk r (K a) from funext (K_dil a hr),op]
lemma op_zoom (hr: 0<r) (a:SF) (f: Plane → E) (x:Plane) :
    op r a f x = ∫ y, a y • f (x - r⁻¹ • y) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y: Plane => a (r • y) • f (x-y)) hr.le
  rw [show Module.finrank ℝ Plane = 2 by exact finrank_euclideanSpace_fin,
    ← integral_smul] at h
  simpa only [op,cv,sk,smul_inv_smul₀ hr.ne',smul_smul] using h.symm
lemma op_cv (hr: 0<r) (a:SF) (f: Plane → E) :
    op r a f = fun x => cv a (shrink r f) (r • x) := by
  funext x
  rw [op_zoom hr]
  simp only [cv,shrink,smul_sub,inv_smul_smul₀ hr.ne']
omit [NormedSpace ℝ E] in
lemma shrink_mem (hr: 0<r) (hf: MemLp f p): MemLp (shrink r f) p :=
  (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (zoom_mp hr)
variable [CompleteSpace E]
lemma op_D (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p) (x:Plane) :
    HasFDerivAt (op r a f) (r • (∫ y, cvD a (shrink r f) (r • x) y)) x := by
  rw [op_cv hr]
  have h := (cv_deriv a hp (shrink_mem hr hf) (r • x)).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  exact h.congr_fderiv (by ext v; simp)
lemma op_d (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p) (v x:Plane) :
    fderiv ℝ (op r a f) x v = r • op r (D v a) f x := by
  rw [(op_D hr a hp hf x).fderiv,smul_apply,op_cv hr]
  dsimp only
  rw [← cv_d a hp (shrink_mem hr hf) v (r • x),(cv_deriv a hp (shrink_mem hr hf) _).fderiv]
end
end
section
variable [CompleteSpace E] {r:ℝ} {χ:SF} {f: Plane → E} {M:ℝ}
def dmass (a:Test) := ∫ x, ‖sd a x‖
lemma dmass_nn (a:Test): 0≤dmass a := integral_nonneg (fun _x => norm_nonneg _)
lemma op_grad_bound (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p)
    (hb: ∀ y, ‖f y‖ ≤ M) (x:Plane) :
    ‖fderiv ℝ (op r a f) x‖ ≤ r*(dmass a*M) := by
  rw [(op_D hr a hp hf x).fderiv,norm_smul,Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  have hi: Integrable (fun y: Plane => ‖sd a (r • x - y)‖ * M) :=
    (memLp_one_iff_integrable.mp (((sd a).memLp 1 volume).norm.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume (r • x)))).mul_const _
  have hb': ∀ᵐ y:Plane, ‖cvD a (shrink r f) (r • x) y‖ ≤ ‖sd a (r • x-y)‖ * M := by
    filter_upwards with y
    rw [cvD,ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  refine (norm_integral_le_of_norm_le hi hb').trans ?_
  rw [integral_mul_const,integral_sub_left_eq_self (fun y => ‖sd a y‖)]
  exact le_rfl
def slope (h: IsCutoff χ) (p:ℝ≥0∞) (f: Plane → E) (j:ℕ) :=
  scale (j+1)*(dmass (KS (cutT h))*major χ p f j)
lemma blk_grad_bound (h: IsCutoff χ) (hp: 1≤p) {s:ℝ} (hf: MemBesov χ p s f)
    (j:ℕ) (x:Plane): ‖fderiv ℝ (block χ f j) x‖ ≤ slope h p f j := by
  have he: op (scale (j+1)) (KS (cutT h)) (block χ f j) = block χ f j := by
    rw [← kernel_schwartz,← apply_op (scale_pos _)]
    exact blk_repro h hp hf.1 j
  have hb := op_grad_bound (scale_pos (j+1)) (KS (cutT h)) hp
    (blk_lp h hp hf j) (major_bound h hp hf j) x
  rw [he] at hb
  exact hb
end
section
variable {χ:SF} {f: Plane → E}
section
lemma slope_sum (h: IsCutoff χ) (hf: MemBesov χ p (1+order p) f) :
    Summable (slope h p f) := by
  have h' := (ENNReal.summable_toReal (blkTerm_fin hf).ne).mul_left
    (2*dmass (KS (cutT h))*(bernC χ p).toReal)
  refine h'.congr fun j => ?_
  simp only [slope,major,blkTerm,weight_add,scale_succ,ENNReal.toReal_mul,
    show weight 1 j = ENNReal.ofReal (scale j) by rw [weight_eq,Real.rpow_one],
    ENNReal.toReal_ofReal (scale_pos j).le]
  ring
variable [CompleteSpace E]
lemma recon_deriv (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p (1+order p) f)
    (x:Plane): HasFDerivAt (reconstruct χ f) (∑' j, fderiv ℝ (block χ f j) x) x := by
  apply hasFDerivAt_tsum (x₀ := x) (slope_sum h hf)
    (fun j y => ((blk_C1 h hp hf.1 j).differentiable one_ne_zero y).hasFDerivAt)
    (blk_grad_bound h hp hf)
  exact Summable.of_norm_bounded (major_sum h (by linarith: order p≤1 + order p) hf)
    fun j => major_bound h hp hf j x
lemma recon_C1 (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p (1+order p) f) :
    ContDiff ℝ 1 (reconstruct χ f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (recon_deriv h hp hf x).differentiableAt,?_⟩
  rw [show fderiv ℝ (reconstruct χ f) = _ from funext fun x => (recon_deriv h hp hf x).fderiv]
  exact continuous_tsum (fun j => (contDiff_one_iff_fderiv.mp (blk_C1 h hp hf.1 j)).2)
    (slope_sum h hf) (blk_grad_bound h hp hf)
lemma velocity_grad_bound (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p (1+order p) f)
    (hc: Continuous f) (x:Plane): ‖fderiv ℝ f x‖ ≤ ∑' j, slope h p f j := by
  have hd := (recon_deriv h hp hf x).fderiv
  rw [recon_eq h hp (by linarith) hf hc] at hd
  rw [hd]
  have hb := fun j => blk_grad_bound h hp hf j x
  have hs := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hb (slope_sum h hf)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb (slope_sum h hf))
end
end
section
variable {A:Type} [MeasurableSpace A] {μ: Measure A}
lemma lp_power {F:Type} [ENorm F] (hp: 1≤p) (ht: p ≠ ⊤) (f: A → F) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have h := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' ht,
      ← ENNReal.rpow_mul,one_div, inv_mul_cancel₀ h.ne',ENNReal.rpow_one]
lemma mean_pow (hp: 1≤p) (ht: p ≠ ⊤) {f: A → ℝ≥0∞}
    (hf: AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ p.toReal≤(∫⁻ x, f x ^ p.toReal ∂μ)*(μ univ) ^ (p.toReal - 1) := by
  have h := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have hb := ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
    hf.aestronglyMeasurable) h.le
  rw [eLpNorm_one_eq_lintegral_enorm,ENNReal.mul_rpow_of_nonneg _ _ h.le,lp_power hp ht,
    ← ENNReal.rpow_mul, ENNReal.toReal_one, one_div_one,sub_mul,one_mul,
    one_div,inv_mul_cancel₀ h.ne'] at hb
  simpa only [enorm_eq_self] using hb
lemma mean_weight (hp: 1≤p) (ht: p ≠ ⊤) {f w: A → ℝ≥0∞}
    (hf: AEMeasurable f μ) (hw: AEMeasurable w μ) :
    (∫⁻ x, w x*f x ∂μ) ^ p.toReal ≤
      (∫⁻ x, w x*(f x ^ p.toReal) ∂μ)*(∫⁻ x, w x ∂μ) ^ (p.toReal - 1) := by
  have hm := mean_pow hp ht (hf.mono_ac (withDensity_absolutelyContinuous μ w))
  have hf': AEMeasurable (fun x => f x ^ p.toReal) μ := hf.pow_const _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw hf,lintegral_withDensity_eq_lintegral_mul₀ hw hf',
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  exact hm
end
section
variable {A:Type} [MeasurableSpace A] {μ: Measure A} [SFinite μ]
omit [NormedSpace ℝ E] in
lemma mink_fin (hp: 1≤p) (ht: p ≠ ⊤)
    {f: Plane → A → ℝ≥0∞} {w: A → ℝ≥0∞} {g: Plane → E} {C:ℝ≥0∞}
    (hf: AEMeasurable (Function.uncurry f) (volume.prod μ)) (hw: AEMeasurable w μ)
    (hg: ∀ᵐ x, ‖g x‖ₑ ≤ ∫⁻ y, w y*f x y ∂μ)
    (hb: ∀ᵐ y ∂μ, eLpNorm (fun x => f x y) p≤C) :
    eLpNorm g p≤C * ∫⁻ y, w y ∂μ := by
  have h := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have h1: 1≤p.toReal := by simpa using ENNReal.toReal_mono ht hp
  let V := ∫⁻ y, w y ∂μ
  have hm: AEMeasurable (Function.uncurry fun x y => w y*(f x y ^ p.toReal))
      (volume.prod μ) := hw.comp_snd.mul (hf.pow_const _)
  rw [← ENNReal.rpow_le_rpow_iff h,lp_power hp ht,ENNReal.mul_rpow_of_nonneg _ _ h.le]
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, w y*(f x y ^ p.toReal) ∂μ)*V ^ (p.toReal - 1) := by
      apply lintegral_mono_ae
      filter_upwards [hg,hf.aestronglyMeasurable.prodMk_left] with x hx hm'
      exact (ENNReal.rpow_le_rpow hx h.le).trans (mean_weight hp ht hm'.aemeasurable hw)
    _ = (∫⁻ y, ∫⁻ x, w y*(f x y ^ p.toReal) ∂volume ∂μ)*V ^ (p.toReal - 1) := by
      erw [lintegral_mul_const'' _ hm.lintegral_prod_right',lintegral_lintegral_swap hm]
    _≤(V*C ^ p.toReal)*V ^ (p.toReal - 1) := by
      apply mul_le_mul_left
      rw [show V*C ^ p.toReal = _ from (lintegral_mul_const'' (C ^ p.toReal) hw).symm]
      apply lintegral_mono_ae
      filter_upwards [hb,hf.aestronglyMeasurable.prodMk_right] with y hy hm'
      erw [lintegral_const_mul'' _ (hm'.aemeasurable.pow_const p.toReal)]
      apply mul_le_mul_right
      have hy' := ENNReal.rpow_le_rpow hy h.le
      rw [lp_power hp ht] at hy'
      simpa only [enorm_eq_self,Function.uncurry] using hy'
    _ = _ := by
      have he := ENNReal.rpow_add_of_nonneg (x := V) 1 _ zero_le_one (sub_nonneg.mpr h1)
      rw [add_sub_cancel,ENNReal.rpow_one] at he
      rw [mul_comm V, mul_assoc, ← he]
lemma swap_bound {f: Plane → A → ℝ≥0∞} {C:ℝ≥0∞}
    (hf: AEMeasurable (Function.uncurry f) (volume.prod μ))
    (hb: ∀ᵐ y ∂μ, eLpNorm (fun x => f x y) ⊤ ≤ C) :
    ∀ᵐ x, ∀ᵐ y ∂μ, f x y≤C := by
  let F := hf.mk (Function.uncurry f)
  have hm: Measurable F := hf.measurable_mk
  have he: ∀ᵐ z ∂μ.prod (volume: Measure Plane), f z.2 z.1 = F (z.2,z.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf.ae_eq_mk
  have hb': ∀ᵐ x, ∀ᵐ y ∂μ, F (x,y)≤C := by
    rw [Measure.ae_ae_comm (p := fun x y => F (x,y)≤C) (measurableSet_le hm measurable_const)]
    filter_upwards [hb, Measure.ae_ae_of_ae_prod he] with y hy hy'
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => f x y) (μ := volume),hy'] with x hx hx'
    rw [← hx',← enorm_eq_self (f x y)]
    exact hx.trans hy
  filter_upwards [hb',Measure.ae_ae_eq_curry_of_prod hf.ae_eq_mk] with x hx he'
  filter_upwards [hx,he'] with y hy hy'
  exact le_trans (le_of_eq hy') hy
omit [NormedSpace ℝ E] in
lemma mink (hp: 1≤p)
    {f: Plane → A → ℝ≥0∞} {w: A → ℝ≥0∞} {g: Plane → E} {C:ℝ≥0∞}
    (hf: AEMeasurable (Function.uncurry f) (volume.prod μ)) (hw: AEMeasurable w μ)
    (hg: ∀ᵐ x, ‖g x‖ₑ ≤ ∫⁻ y, w y*f x y ∂μ)
    (hb: ∀ᵐ y ∂μ, eLpNorm (fun x => f x y) p≤C) :
    eLpNorm g p≤C * ∫⁻ y, w y ∂μ := by
  by_cases ht: p = ⊤
  · subst p
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hg,swap_bound hf hb] with x hx hx'
    rw [mul_comm C,← lintegral_mul_const'' C hw]
    exact hx.trans (lintegral_mono_ae (hx'.mono fun y hy => mul_le_mul_right hy _))
  exact mink_fin hp ht hf hw hg hb
end
section
variable {a:SF} {f: Plane → E}
lemma meas_sub (hf: AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun z: Plane × Plane => f (z.1-z.2)) (volume.prod volume) := by
  have h := (aestronglyMeasurable_const (μ := (volume: Measure Plane)) (b := (1:ℝ))).convolution_integrand
    (ContinuousLinearMap.lsmul ℝ ℝ) hf
  simpa using h
lemma young (hp: 1≤p) (ha: AEStronglyMeasurable a volume)
    (hf: AEStronglyMeasurable f volume) :
    eLpNorm (cv a f) p≤eLpNorm a 1*eLpNorm f p := by
  rw [mul_comm,eLpNorm_one_eq_lintegral_enorm]
  apply mink hp (f := fun x y => ‖f (x-y)‖ₑ) (meas_sub hf).enorm ha.enorm
  · filter_upwards with x
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun y => le_of_eq (enorm_smul _ _))
  · filter_upwards with y
    rw [eLpNorm_enorm (fun x => f (x-y))]
    exact le_of_eq (eLpNorm_comp_measurePreserving hf (measurePreserving_sub_right volume y))
lemma cv_lp (hp: 1≤p) (ha: Integrable a) (hf: MemLp f p): MemLp (cv a f) p :=
  ⟨cv_meas ha.1 hf.1, (young hp ha.1 hf.1).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr ha).2 hf.2)⟩
end
section
variable {r:ℝ} {a:SF} {f: Plane → E}
section
lemma sk_i (hr: 0<r) (ha: Integrable a): Integrable (sk r a) :=
  (ha.comp_smul hr.ne').const_mul _
lemma sk_l1 (hr: 0<r) (ha: Integrable a): eLpNorm (sk r a) 1 = eLpNorm a 1 := by
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (sk_i hr ha),
    ← ofReal_integral_norm_eq_lintegral_enorm ha]
  simp only [sk,norm_mul,Real.norm_of_nonneg (sq_nonneg r),integral_const_mul]
  have ht := Measure.integral_comp_smul_of_nonneg volume (fun y => ‖a y‖) r (hR := hr.le)
  rw [show Module.finrank ℝ Plane = 2 by exact finrank_euclideanSpace_fin,smul_eq_mul] at ht
  rw [ht,mul_inv_cancel_left₀ (by positivity)]
lemma op_lp (hr: 0<r) (ha: Integrable a) (hp: 1≤p) (hf: MemLp f p) :
    MemLp (op r a f) p := cv_lp hp (sk_i hr ha) hf
lemma young_op (hr: 0<r) (ha: Integrable a) (hp: 1≤p) (hf: MemLp f p) :
    eLpNorm (op r a f) p≤eLpNorm a 1*eLpNorm f p := by
  rw [← sk_l1 hr ha]
  exact young hp (sk_i hr ha).1 hf.1
variable [CompleteSpace E]
lemma op_d_bound (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p) (v:Plane) :
    eLpNorm (fun x => fderiv ℝ (op r a f) x v) p ≤
      ENNReal.ofReal r*(eLpNorm (D v a) 1*eLpNorm f p) := by
  rw [show (fun x => fderiv ℝ (op r a f) x v) = r • op r (D v a) f from
    funext (op_d hr a hp hf v),eLpNorm_const_smul, Real.enorm_of_nonneg hr.le]
  exact mul_le_mul_right (young_op hr (D v a).integrable hp hf) _
end
end
omit [NormedSpace ℝ E] in
lemma lp_lim {f: ℕ → Plane → E} {g: Plane → E} {C:ℝ≥0∞}
    (hf: ∀ n, AEStronglyMeasurable (f n) volume)
    (hl: ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hb: ∀ᶠ n in atTop, eLpNorm (f n) p≤C): eLpNorm g p≤C :=
  (Lp.eLpNorm_lim_le_liminf_eLpNorm hf _ hl).trans
    (liminf_le_of_frequently_le hb.frequently)
omit [NormedSpace ℝ E] in
lemma lp_series (hp: 1≤p) {f: ℕ → Plane → E} {g: Plane → E}
    (hf: ∀ n, AEStronglyMeasurable (f n) volume)
    (hl: ∀ x, HasSum (fun n => f n x) (g x)) :
    eLpNorm g p ≤ ∑' n, eLpNorm (f n) p := by
  apply lp_lim (f := fun m => ∑ j ∈ Finset.range m, f j)
  · intro n
    exact Finset.aestronglyMeasurable_sum _ fun i _ => hf i
  · filter_upwards with x
    simp only [Finset.sum_apply]
    exact (hl x).tendsto_sum_nat
  · filter_upwards with n
    exact (eLpNorm_sum_le (fun i _ => hf i) hp).trans (ENNReal.sum_le_tsum _)
omit [NormedSpace ℝ E] in
lemma lp_sum_finite (hp: 1≤p) {f: ℕ → Plane → E} {g: Plane → E}
    (hg: AEStronglyMeasurable g volume)
    (hf: ∀ n, AEStronglyMeasurable (f n) volume)
    (hl: ∀ x, HasSum (fun n => f n x) (g x)) {a: ℕ → ℝ≥0∞} {C:ℝ≥0∞}
    (hC: C ≠ ⊤) (ha: (∑' j, a j) < ⊤) (hb: ∀ n, eLpNorm (f n) p≤C*a n) :
    MemLp g p := by
  refine ⟨hg, (lp_series hp hf hl).trans_lt ((ENNReal.tsum_le_tsum hb).trans_lt ?_)⟩
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hC.lt_top ha
section
variable {χ:SF} {f: Plane → E} {s:ℝ}
section
def df (v:Plane) (f: Plane → E) := fun x => fderiv ℝ f x v
lemma df_cont (hc: ContDiff ℝ 1 f) (v:Plane): Continuous (df v f) :=
  (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
def dC (h: IsCutoff χ) (v:Plane) := ENNReal.ofReal 2*eLpNorm (D v (KS (cutT h))) 1
lemma dC_fin (h: IsCutoff χ) (v:Plane): dC h v ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((D v (KS (cutT h))).memLp 1 volume).2.ne
lemma weight_one (j:ℕ): weight 1 j = ENNReal.ofReal (scale j) := by
  rw [weight_eq,Real.rpow_one]
variable [CompleteSpace E]
lemma blk_dLp (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p s f)
    (v:Plane) (j:ℕ): eLpNorm (df v (block χ f j)) p≤dC h v*blkTerm χ p 1 f j := by
  have he: op (scale (j+1)) (KS (cutT h)) (block χ f j) = block χ f j := by
    rw [← kernel_schwartz,← apply_op (scale_pos _)]
    exact blk_repro h hp hf.1 j
  have hb := op_d_bound (scale_pos (j+1)) (KS (cutT h)) hp (blk_lp h hp hf j) v
  rw [he,scale_succ,ENNReal.ofReal_mul (by norm_num)] at hb
  refine hb.trans ?_
  rw [dC,blkTerm,weight_one]
  exact le_of_eq (by ac_rfl)
lemma df_hasSum (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p (1+order p) f)
    (hc: Continuous f) (v x:Plane): HasSum (fun j => df v (block χ f j) x) (df v f x) := by
  have hd := (recon_deriv h hp hf x).fderiv
  rw [recon_eq h hp (by linarith) hf hc] at hd
  have hs: Summable (fun j => fderiv ℝ (block χ f j) x) :=
    .of_norm_bounded (slope_sum h hf) fun j => blk_grad_bound h hp hf j x
  have h' := hs.hasSum
  rw [← hd] at h'
  exact h'.mapL (ContinuousLinearMap.apply ℝ E v)
lemma order_nn (p:ℝ≥0∞): 0≤order p := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
lemma df_lp (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p (1+order p) f)
    (hc: ContDiff ℝ 1 f) (v:Plane): MemLp (df v f) p := by
  apply lp_sum_finite hp (df_cont hc v).aestronglyMeasurable
    (fun j => (df_cont (blk_C1 h hp hf.1 j) v).aestronglyMeasurable)
    (df_hasSum h hp hf hc.continuous v) (dC_fin h v) _ (blk_dLp h hp hf v)
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum
    (blkTerm_mono χ p (le_add_of_nonneg_right (order_nn p)) f)) (blkTerm_fin hf)
end
end
section
variable {f: Plane → E} {a:SF} {M:ℝ}
lemma df_cv (ha: Integrable a) (hf: ContDiff ℝ 1 f) (hb: MemLp f ⊤)
    (hd: ∀ x, ‖fderiv ℝ f x‖ ≤ M) (v:Plane): df v (cv a f) = cv a (df v f) := by
  let L := fun x y => a y • fderiv ℝ f (x-y)
  have hi (x:Plane): Integrable (L x) := by
    refine Integrable.mono' (ha.norm.mul_const M)
      (ha.1.smul ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y
    change ‖a y • fderiv ℝ f (x-y)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)
  funext x
  have h': HasFDerivAt (cv a f) (∫ y, L x y) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => a y • f (x-y)) (F' := L) (bound := fun y => ‖a y‖ * M)
      univ_mem ?_ (ci (memLp_one_iff_integrable.mpr ha) hb x)
      (hi x).1 ?_ (ha.norm.mul_const M) ?_
    · exact Eventually.of_forall fun z => (ci (memLp_one_iff_integrable.mpr ha) hb z).1
    · filter_upwards with y
      intro z _
      rw [show L z y = _ from rfl, norm_smul]
      exact mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)
    · filter_upwards with y
      intro z _
      have h := (hf.differentiable one_ne_zero (z-y)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const y)
      simpa only [Function.comp_def,id,ContinuousLinearMap.comp_id,L, Pi.smul_def] using
        h.const_smul (a y)
  rw [df,h'.fderiv,ContinuousLinearMap.integral_apply (hi x)]
  rfl
end
section
variable {χ:SF} {f: Plane → E} {s:ℝ}
section
lemma apply_lp (a:Test) (hp: 1≤p) (hf: MemLp f p) :
    MemLp (applyMultiplier a f) p := by
  rw [apply_cv]
  exact cv_lp hp (K_integrable a) hf
lemma weight_fin (s:ℝ) (j:ℕ): weight s j ≠ ⊤ := ENNReal.ofReal_ne_top
lemma mem_from_blocks (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p)
    (hs: (∑' j, blkTerm χ p s f j) < ⊤): MemBesov χ p s f := by
  refine ⟨hf,?_⟩
  rw [besov_eq,ENNReal.add_lt_top,ENNReal.tsum_eq_add_tsum_ite 0,ENNReal.add_lt_top]
  refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (apply_lp (cutT h) hp hf).2,
    ENNReal.mul_lt_top (weight_fin s 0).lt_top (apply_lp (bandT h 0) hp hf).2,?_⟩
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) hs
  intro j
  cases j <;> simp [blkTerm,block,symb]
variable [CompleteSpace E]
lemma df_besov (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p (1+order p) f)
    (hc: ContDiff ℝ 1 f) (v:Plane): MemBesov χ p (order p) (df v f) := by
  apply mem_from_blocks h hp (df_lp h hp hf hc v)
  have hb: ∀ j, blkTerm χ p (order p) (df v f) j≤dC h v*blkTerm χ p (1+order p) f j := by
    intro j
    have hk: Integrable (K (symb χ j)) := by rw [← coe_blk h]; exact K_integrable _
    have he: block χ (df v f) j = df v (block χ f j) := by
      rw [block,block,apply_cv, apply_cv,df_cv hk hc
        (embed_top h hp (by linarith) hf) (velocity_grad_bound h hp hf hc.continuous)]
    rw [blkTerm,he]
    apply (mul_le_mul_right (blk_dLp h hp hf v j) _).trans
    simp only [blkTerm,weight_add]
    exact le_of_eq (by ac_rfl)
  refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (dC_fin h v).lt_top (blkTerm_fin hf)
end
end
section
variable {χ:SF} {f g: Plane → E} {s:ℝ}
section
lemma cv_sub {a:SF} [q.HolderConjugate p] (ha: MemLp a q) (hf: MemLp f p)
    (hg: MemLp g p): cv a (f-g) = cv a f - cv a g := by
  funext x
  simp only [cv, Pi.sub_apply,smul_sub, integral_sub (ci ha hf x) (ci ha hg x)]
lemma block_sub (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (hg: MemLp g p)
    (j:ℕ): block χ (f-g) j = block χ f j - block χ g j := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  simp only [block,apply_cv,← coe_blk h]
  exact cv_sub (K_memLp _ p.conjExponent) hf hg
lemma sub_besov (h: IsCutoff χ) (hp: 1≤p)
    (hf: MemBesov χ p s f) (hg: MemBesov χ p s g): MemBesov χ p s (f-g) := by
  apply mem_from_blocks h hp (hf.1.sub hg.1)
  have hs (j:ℕ): blkTerm χ p s (f-g) j≤blkTerm χ p s f j + blkTerm χ p s g j := by
    simp only [blkTerm, block_sub h hp hf.1 hg.1, ← mul_add]
    rw [block,block,← coe_blk h]
    exact mul_le_mul_right (eLpNorm_sub_le (apply_lp (blkT h j) hp hf.1).1
      (apply_lp (blkT h j) hp hg.1).1 hp) _
  refine (ENNReal.tsum_le_tsum hs).trans_lt ?_
  rw [ENNReal.tsum_add,ENNReal.add_lt_top]
  exact ⟨blkTerm_fin hf,blkTerm_fin hg⟩
variable [CompleteSpace E] {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
lemma cv_map {a:SF} [q.HolderConjugate p] (ha: MemLp a q) (hf: MemLp f p)
    (L: E →L[ℝ] F): cv a (L ∘ f) = L ∘ cv a f := by
  funext x
  rw [Function.comp_apply,cv,cv,← L.integral_comp_comm (ci ha hf x)]
  simp only [Function.comp_apply,map_smul]
lemma block_map (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (L: E →L[ℝ] F)
    (j:ℕ): block χ (L ∘ f) j = L ∘ block χ f j := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  simp only [block,apply_cv,← coe_blk h]
  exact cv_map (K_memLp _ p.conjExponent) hf L
lemma map_besov (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p s f)
    (L: E →L[ℝ] F): MemBesov χ p s (L ∘ f) := by
  apply mem_from_blocks h hp (L.comp_memLp' hf.1)
  have hb (j:ℕ): blkTerm χ p s (L ∘ f) j≤ENNReal.ofReal ‖L‖ * blkTerm χ p s f j := by
    simp only [blkTerm,block_map h hp hf.1]
    rw [mul_left_comm]
    exact mul_le_mul_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (Eventually.of_forall fun x => L.le_opNorm (block χ f j x)) p) _
  refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (blkTerm_fin hf)
lemma curl_besov (h: IsCutoff χ) (hp: 1≤p) {u: Plane → Plane}
    (hf: MemBesov χ p (1+order p) u) (hc: ContDiff ℝ 1 u) :
    MemBesov χ p (order p) (curl u) :=
  sub_besov h hp
    (map_besov h hp (df_besov h hp hf hc (e 0)) (EuclideanSpace.proj 1))
    (map_besov h hp (df_besov h hp hf hc (e 1)) (EuclideanSpace.proj 0))
end
end
end
section
variable {E:Type} [NormedAddCommGroup E] {p q:ℝ≥0∞} {M N:ℝ} {f g: Plane → E}
structure Bound (p:ℝ≥0∞) (f: Plane → E) (M:ℝ): Prop where
  mem: MemLp f p
  le: lpNorm f p volume≤M

lemma tight (hf: MemLp f p): Bound p f (lpNorm f p volume) := ⟨hf,le_rfl⟩
lemma Bound.nn (h: Bound p f M): 0≤M := lpNorm_nonneg.trans h.le
lemma Bound.en (h: Bound p f M): eLpNorm f p≤ENNReal.ofReal M :=
  (ofReal_lpNorm h.mem).symm.le.trans (ENNReal.ofReal_le_ofReal h.le)
lemma bound_of_en (hm: AEStronglyMeasurable f volume) (hM: 0≤M)
    (h: eLpNorm f p≤ENNReal.ofReal M): Bound p f M := by
  refine ⟨⟨hm,h.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [← toReal_eLpNorm hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hM).le
lemma Bound.mono (h: Bound p f M) (h': M≤N): Bound p f N := ⟨h.mem,h.le.trans h'⟩
lemma Bound.add (hf: Bound p f M) (hg: Bound p g N) (hp: 1≤p) :
    Bound p (f+g) (M+N) :=
  ⟨hf.mem.add hg.mem,(lpNorm_add_le hf.mem hp).trans (add_le_add hf.le hg.le)⟩
lemma Bound.sub (hf: Bound p f M) (hg: Bound p g N) (hp: 1≤p) :
    Bound p (f-g) (M+N) :=
  ⟨hf.mem.sub hg.mem,(lpNorm_sub_le hf.mem hp).trans (add_le_add hf.le hg.le)⟩
lemma Bound.smul [NormedSpace ℝ E] (hf: Bound p f M) (c:ℝ) :
    Bound p (c • f) (|c| * M) := by
  refine ⟨hf.mem.const_smul c,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hf.le (abs_nonneg _)
lemma Bound.sum {ι:Type} {a: ι → Plane → E} {b: ι → ℝ} {s: Finset ι}
    (hp: 1≤p) (h: ∀ i ∈ s, Bound p (a i) (b i)) :
    Bound p (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  have hm := fun i hi => (h i hi).mem
  exact ⟨memLp_finsetSum' s hm,(lpNorm_sum_le hm hp).trans
    (Finset.sum_le_sum fun i hi => (h i hi).le)⟩
lemma Bound.ae (hf: Bound ⊤ f M): ∀ᵐ x, ‖f x‖ ≤ M :=
  (ae_le_lpNorm_exponent_top hf.mem).mono fun _ h => h.trans hf.le
lemma Bound.at_of_cont (hf: Bound ⊤ f M) (hc: Continuous f) (x:Plane): ‖f x‖ ≤ M := by
  have he: (fun y => max ‖f y‖ M) = fun _ => M :=
    Measure.eq_of_ae_eq (hf.ae.mono fun _ h => max_eq_right h)
      (hc.norm.max continuous_const) continuous_const
  exact max_eq_right_iff.mp (congrFun he x)
lemma bound_top (hc: AEStronglyMeasurable f volume) (hm: 0≤M)
    (hb: ∀ᵐ x, ‖f x‖ ≤ M): Bound ⊤ f M := by
  refine bound_of_en hc hm (eLpNormEssSup_le_of_ae_enorm_bound ?_)
  filter_upwards [hb] with x hx
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx
def shift (z:Plane) (f: Plane → E) := fun x => f (x+z)
omit [NormedAddCommGroup E] in
lemma shift_sum (x y:Plane) (f: Plane → E): shift x (shift y f) = shift (x+y) f := by
  ext; simp [shift,add_assoc]
lemma shift_mem (hf: MemLp f p) (z:Plane): MemLp (shift z f) p :=
  hf.comp_measurePreserving (measurePreserving_add_right volume z)
lemma shift_en (hf: AEStronglyMeasurable f volume) (p:ℝ≥0∞) (z:Plane) :
    eLpNorm (shift z f) p = eLpNorm f p :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume z)
lemma Bound.shift (hf: Bound p f M) (z:Plane): Bound p (Micro.shift z f) M :=
  bound_of_en (shift_mem hf.mem z).1 hf.nn ((shift_en hf.mem.1 p z).le.trans hf.en)
lemma Bound.mul [NormedSpace ℝ E] {a:SF} (ha: Bound ⊤ a M) (hf: Bound p f N) :
    Bound p (a • f) (M*N) := by
  refine bound_of_en (hf.mem.smul (r := p) ha.mem).1 (mul_nonneg ha.nn hf.nn) ?_
  rw [ENNReal.ofReal_mul ha.nn]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := p) hf.mem.1 ha.mem.1).trans
    (mul_le_mul' ha.en hf.en)
def Modulus (p:ℝ≥0∞) (f: Plane → E) (L:ℝ) := ∀ z, Bound p (shift z f - f) (L * ‖z‖)
lemma Modulus.mono (hf: Modulus p f M) (h: M≤N): Modulus p f N :=
  fun z => (hf z).mono (mul_le_mul_of_nonneg_right h (norm_nonneg _))
lemma Modulus.add (hf: Modulus p f M) (hg: Modulus p g N) (hp: 1≤p) :
    Modulus p (f+g) (M+N) := by
  intro z
  rw [add_mul,show shift z (f+g) = shift z f + shift z g from rfl,add_sub_add_comm]
  exact (hf z).add (hg z) hp
lemma Modulus.sub (hf: Modulus p f M) (hg: Modulus p g N) (hp: 1≤p) :
    Modulus p (f-g) (M+N) := by
  intro z
  rw [add_mul,show shift z (f-g) = shift z f - shift z g from rfl,sub_sub_sub_comm]
  exact (hf z).sub (hg z) hp
lemma Modulus.smul [NormedSpace ℝ E] (hf: Modulus p f M) (c:ℝ) :
    Modulus p (c • f) (|c| * M) := by
  intro z
  rw [mul_assoc,show shift z (c • f) = c • shift z f from rfl,← smul_sub]
  exact (hf z).smul c
end
section
variable {ι:Type} [Fintype ι] {p q:ℝ≥0∞} {M N:ℝ} {f g:SF}
section
structure Walk (ι:Type) [Fintype ι] where
  d: ι → Plane
  w: ι → SF
  cont: ∀ i, Continuous (w i)
  nn: ∀ i x, 0≤w i x
  row: ∀ x, ∑ i, w i x = 1
  col: ∀ x, ∑ i, w i (x - d i) = 1

namespace Walk
variable (P: Walk ι)
def act (f:SF): SF := fun x => ∑ i, P.w i x*f (x + P.d i)
def rev: Walk ι where
  d i := - P.d i
  w i x := P.w i (x - P.d i)
  cont i := (P.cont i).comp (continuous_id.sub continuous_const)
  nn i _ := P.nn i _
  row := P.col
  col x := by simpa only [sub_neg_eq_add,add_sub_cancel_right] using P.row x
lemma wle (i: ι) (x:Plane): P.w i x≤1 :=
  (Finset.single_le_sum (fun j _ => P.nn j x) (Finset.mem_univ i)).trans (P.row x).le
lemma wb (i: ι): Bound ⊤ (P.w i) 1 := by
  apply bound_top (P.cont i).aestronglyMeasurable zero_le_one
  filter_upwards with x
  rw [Real.norm_of_nonneg (P.nn i x)]
  exact P.wle i x
lemma act_cont (hf: Continuous f): Continuous (P.act f) :=
  continuous_finsetSum _ fun i _ => (P.cont i).mul (hf.comp (continuous_id.add continuous_const))
lemma act_mem (hf: MemLp f p): MemLp (P.act f) p :=
  memLp_finsetSum _ (f := fun i x => P.w i x*f (x + P.d i))
    fun i _ => (shift_mem hf (P.d i)).mul' (P.wb i).mem
lemma act_i (hf: Integrable f): Integrable (P.act f) :=
  memLp_one_iff_integrable.mp (P.act_mem (memLp_one_iff_integrable.mpr hf))
lemma total (hf: Integrable f): (∫ x, P.act f x) = ∫ x, f x := by
  have hi: MemLp f 1 := memLp_one_iff_integrable.mpr hf
  calc
    _ = ∑ i, ∫ x, P.w i x*f (x + P.d i) :=
      integral_finsetSum _ fun i _ => memLp_one_iff_integrable.mp
        ((shift_mem hi (P.d i)).mul' (P.wb i).mem)
    _ = ∑ i, ∫ x, P.w i (x - P.d i)*f x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_sub_right_eq_self (fun x => P.w i x*f (x + P.d i)) (P.d i)]
      simp only [sub_add_cancel]
    _ = _ := by
      rw [← integral_finsetSum _ (f := fun i x => P.w i (x - P.d i)*f x)
        (fun i _ => memLp_one_iff_integrable.mp (hi.mul' (P.rev.wb i).mem))]
      simp only [← Finset.sum_mul, P.col, one_mul]
end Walk
end
section
namespace Walk
variable (P: Walk ι)
lemma act_abs (f:SF) (x:Plane) :
    ‖P.act f x‖ ≤ ∑ i, P.w i x * ‖f (x+P.d i)‖ := by
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => le_of_eq (by rw [norm_mul, Real.norm_of_nonneg (P.nn i x)])
lemma act_le (x:Plane) (hf: ∀ i, ‖f (x+P.d i)‖ ≤ M): ‖P.act f x‖ ≤ M := by
  apply (P.act_abs f x).trans
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (P.nn i x)).trans ?_
  rw [← Finset.sum_mul,P.row,one_mul]
lemma act_jensen (f:SF) {r:ℝ} (hr: 1≤r) (x:Plane) :
    ‖P.act f x‖ ^ r≤P.act (fun y => ‖f y‖ ^ r) x := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (P.act_abs f x) (zero_le_one.trans hr)).trans ?_
  exact (convexOn_rpow hr).map_sum_le (w := fun i => P.w i x)
    (p := fun i => ‖f (x+P.d i)‖) (fun i _ => P.nn i x) (P.row x)
    (fun i _ => norm_nonneg _)
lemma contract (hp: 1≤p) (hf: Bound p f M): Bound p (P.act f) M := by
  have hm := P.act_mem hf.mem
  by_cases ht: p = ⊤
  · subst p
    refine bound_top hm.1 hf.nn ?_
    have h: ∀ᵐ x, ∀ i, ‖f (x + P.d i)‖ ≤ M :=
      eventually_all.mpr fun i => (hf.shift (P.d i)).ae
    exact h.mono fun x hx => P.act_le x hx
  have h0 := (zero_lt_one.trans_le hp).ne'
  refine ⟨hm, le_trans ?_ hf.le⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal h0 ht hm.1,
    lpNorm_eq_integral_norm_rpow_toReal h0 ht hf.mem.1]
  apply Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hi := hf.mem.integrable_norm_rpow h0 ht
  rw [← P.total hi]
  exact integral_mono (hm.integrable_norm_rpow h0 ht) (P.act_i hi)
    (P.act_jensen f (by simpa using ENNReal.toReal_mono ht hp))
end Walk
end
section
namespace Walk
variable (P: Walk ι)
def Cost (A:ℝ): Prop := ∃ c: ι → ℝ, (∀ i, 0≤c i) ∧
  (∀ i x z, ‖P.w i (x+z) - P.w i x‖ ≤ c i * ‖z‖) ∧ (∑ i, c i * ‖P.d i‖)≤A
lemma Cost.rev {P: Walk ι} {A:ℝ} (ha: P.Cost A): P.rev.Cost A := by
  obtain ⟨c,hc,hw,h⟩ := ha
  refine ⟨c,hc,fun i x z => ?_,by simpa only [Walk.rev,norm_neg] using h⟩
  change ‖P.w i (x+z-P.d i) - P.w i (x-P.d i)‖ ≤ _
  rw [add_sub_right_comm]
  exact hw _ _ _
lemma diff (f:SF) (z:Plane) :
    shift z (P.act f) - P.act f =
      P.act (shift z f-f) +
      ∑ i, (shift z (P.w i) - P.w i) • shift z (shift (P.d i) f-f) := by
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,shift,act,Finset.sum_apply,smul_eq_mul,Pi.mul_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hz: (∑ i, (P.w i (x+z) - P.w i x)*f (x+z)) = 0 := by
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,P.row,P.row,sub_self,zero_mul]
  refine Eq.trans ?_ (add_zero _)
  rw [← hz,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_right_comm x (P.d i) z]
  ring
lemma mod_act {A:ℝ} (ha: P.Cost A) (hp: 1≤p) (hM: 0≤M) (hf: Modulus p f M) :
    Modulus p (P.act f) ((1+A)*M) := by
  obtain ⟨c,hc,hw,hs⟩ := ha
  intro z
  have hb (i: ι): Bound ⊤ (shift z (P.w i) - P.w i) (c i * ‖z‖) :=
    bound_top (((P.wb i).shift z).mem.sub (P.wb i).mem).1
      (mul_nonneg (hc i) (norm_nonneg _)) (Eventually.of_forall fun x => hw i x z)
  rw [P.diff]
  apply ((P.contract hp (hf z)).add (Bound.sum hp
    (fun i _ => (hb i).mul ((hf (P.d i)).shift z))) hp).mono
  have h: (∑ i, c i * ‖z‖ * (M * ‖P.d i‖)) = (∑ i, c i * ‖P.d i‖)*(M * ‖z‖) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  nlinarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hM (norm_nonneg z))]
end Walk
end
section
def pair (g f:SF) := ∫ x, g x*f x
namespace Walk
variable (P: Walk ι)
lemma dual [q.HolderConjugate p] (hg: MemLp g q) (hf: MemLp f p) :
    pair g (P.act f) = pair (P.rev.act g) f := by
  simp only [pair,act,Finset.mul_sum,Finset.sum_mul]
  have hl (i: ι): Integrable (fun x => g x*(P.w i x*f (x+P.d i))) :=
    hg.integrable_mul ((shift_mem hf (P.d i)).mul' (P.wb i).mem (r := p))
  have hr (i: ι): Integrable (fun x => P.rev.w i x*g (x+P.rev.d i)*f x) :=
    ((shift_mem hg (P.rev.d i)).mul' (P.rev.wb i).mem (r := q)).integrable_mul hf
  rw [integral_finsetSum _ (fun i _ => hl i),integral_finsetSum _ (fun i _ => hr i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_sub_right_eq_self (fun x => g x*(P.w i x*f (x+P.d i))) (P.d i)]
  simp only [rev,← sub_eq_add_neg,sub_add_cancel]
  apply integral_congr_ae
  filter_upwards with x
  ring
lemma act_sub (g f:SF): P.act (g-f) = P.act g - P.act f := by
  funext x
  simp only [act,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
end Walk
end
end
section
variable {E:Type} [NormedAddCommGroup E] {p q:ℝ≥0∞} {M N:ℝ} {f g: Plane → E}
section
abbrev unitLaw := (volume: Measure ℝ).restrict (Ioc 0 1)
lemma unit_real: unitLaw.real univ = 1 := by
  simp [unitLaw,Measure.real,Real.volume_Ioc]
lemma unit_int [NormedSpace ℝ E] [CompleteSpace E] (c:E) :
    (∫ _t, c ∂unitLaw) = c := by rw [integral_const,unit_real,one_smul]
lemma unit_swap {F: ℝ → ℝ → ℝ} (hc: Continuous (Function.uncurry F)) :
    (∫ s, ∫ t, F s t ∂unitLaw ∂unitLaw) = ∫ t, ∫ s, F s t ∂unitLaw ∂unitLaw := by
  apply integral_integral_swap
  unfold unitLaw
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
def slide (d:Plane) (t:ℝ) := (2*t-1) • d
lemma slide_cont (d:Plane): Continuous (slide d) := by unfold slide; fun_prop
lemma unit_bound [NormedSpace ℝ E] {g: ℝ → E}
    (h: ∀ t ∈ Ioc (0:ℝ) 1, ‖g t‖ ≤ M): ‖∫ t, g t ∂unitLaw‖ ≤ M := by
  have hh: ∀ᵐ t ∂unitLaw, ‖g t‖ ≤ M := (ae_restrict_mem measurableSet_Ioc).mono h
  exact (norm_integral_le_of_norm_le_const hh).trans (by rw [unit_real,mul_one])
lemma slide_le (d:Plane) {t:ℝ} (ht: t ∈ Ioc (0:ℝ) 1): ‖slide d t‖ ≤ ‖d‖ := by
  rw [slide,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
def face [NormedSpace ℝ E] (d:Plane) (f: Plane → E) (x:Plane) :=
  ∫ t, f (x + slide d t) ∂unitLaw
variable [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
lemma face_i (hc: Continuous f) (x d:Plane) :
    Integrable (fun t => f (x + slide d t)) unitLaw :=
  (hc.comp (continuous_const.add (slide_cont d))).integrableOn_Ioc
lemma face_bound (hb: ∀ x, ‖f x‖ ≤ M) (d x:Plane): ‖face d f x‖ ≤ M :=
  unit_bound (fun _ _ => hb _)
lemma face_diff (hc: Continuous f) (x y d:Plane) :
    face d f x - face d f y = ∫ t, f (x + slide d t) - f (y + slide d t) ∂unitLaw :=
  (integral_sub (face_i hc x d) (face_i hc y d)).symm
lemma face_cont (hc: Continuous f) (hb: ∀ x, ‖f x‖ ≤ M) (d:Plane) :
    Continuous (face d f) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact continuousAt_of_dominated (F := fun x t => f (x + slide d t))
    (Eventually.of_forall fun y => (face_i hc y d).1)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => hb _)
    (integrable_const M) (Eventually.of_forall fun _ =>
      (hc.comp (continuous_id.add continuous_const)).continuousAt)
end
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f: Plane → E}
lemma center_ftc [CompleteSpace E] (hc: ContDiff ℝ 1 f)
    (x v:Plane) (h:ℝ): f (x+h • v) - f (x-h • v) =
      (2*h) • face (h • v) (df v f) x := by
  have hd (t:ℝ): HasDerivAt (fun r => f (x + slide (h • v) r))
      ((2*h) • df v f (x + slide (h • v) t)) t := by
    have hr := (hasDerivAt_const t x).add
      ((((hasDerivAt_id' t).const_mul (2:ℝ)).sub_const 1).smul_const (h • v))
    have hv := (hc.differentiable one_ne_zero (x + slide (h • v) t)).hasFDerivAt.comp_hasDerivAt t hr
    simp only [zero_add,mul_one,map_smul] at hv
    rw [mul_smul]
    exact hv
  have hi := (df_cont hc v).comp (continuous_const (y := x) |>.add (slide_cont (h • v)))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) ((continuous_const.smul hi).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_smul] at ht
  simpa only [face,unitLaw,slide,mul_one,mul_zero,zero_sub,neg_smul,one_smul,← sub_eq_add_neg,
    show (2:ℝ)-1=1 by norm_num] using ht.symm
lemma face_ftc (hc: ContDiff ℝ 1 (f: Plane → E)) [CompleteSpace E]
    (x d v:Plane) (h:ℝ) :
    face d f (x+h • v) - face d f (x-h • v) =
      (2*h) • face d (face (h • v) (df v f)) x := by
  rw [face_diff hc.continuous]
  unfold face
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [add_right_comm,sub_add_eq_add_sub,center_ftc hc]
  rfl
lemma face_comm {g:SF} (hc: Continuous g) (x d e:Plane) :
    face d (face e g) x = face e (face d g) x := by
  unfold face
  rw [unit_swap]
  · apply integral_congr_ae
    filter_upwards with s
    apply integral_congr_ae
    filter_upwards with t
    rw [add_right_comm]
  · exact hc.comp ((continuous_const.add ((slide_cont d).comp continuous_fst)).add
      ((slide_cont e).comp continuous_snd))
end
end
abbrev VF := Plane → Plane
def component (u:VF) (i:Fin 2) (x:Plane) := u x i
lemma component_C1 {u:VF} (hc: ContDiff ℝ 1 u) (i:Fin 2) :
    ContDiff ℝ 1 (component u i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hc
lemma component_d {u:VF} (hc: ContDiff ℝ 1 u) (i:Fin 2) (v x:Plane) :
    df v (component u i) x = df v u x i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    (hc.differentiable one_ne_zero x).hasFDerivAt
  exact congrArg (fun L: Plane →L[ℝ] ℝ => L v) h.fderiv
lemma face_neg (d:Plane) (g:SF): face d (-g) = - face d g := by
  ext x
  simp only [face,Pi.neg_apply, integral_neg]
def offset (h:ℝ) (i:Fin 2) := h • e i
lemma offset_norm {h:ℝ} (hh: 0≤h) (i:Fin 2): ‖offset h i‖ = h := by
  simp [offset,e,norm_smul, Real.norm_of_nonneg hh]
def faceFlux (h:ℝ) (u:VF) (i:Fin 2) :=
  face (offset h (1-i)) (component u i)
def Solenoidal (h:ℝ) (V: Fin 2 → SF) :=
  ∀ x, (∑ i, (V i (x + offset h i) - V i (x - offset h i))) = 0
lemma faceFlux_sol {u:VF} (hc: ContDiff ℝ 1 u) (hd: IsDivergenceFree u) (h:ℝ) :
    Solenoidal h (faceFlux h u) := by
  have ht: df (e 1) (component u 1) = -df (e 0) (component u 0) := by
    funext y
    rw [Pi.neg_apply,component_d hc,component_d hc]
    have hy := hd y
    rw [Fin.sum_univ_two] at hy
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hy)
  intro x
  rw [Fin.sum_univ_two]
  change (face (h • e 1) (component u 0) (x + h • e 0) -
      face (h • e 1) (component u 0) (x - h • e 0)) +
    (face (h • e 0) (component u 1) (x + h • e 1) -
      face (h • e 0) (component u 1) (x - h • e 1)) = 0
  rw [face_ftc (component_C1 hc 0),face_ftc (component_C1 hc 1),ht,
    face_neg,face_neg,Pi.neg_apply,face_comm (df_cont (component_C1 hc 0) _),
    smul_neg,add_neg_cancel]
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {u:VF} {L h M:ℝ}
lemma lip_d {g: Plane → E} (hc: ContDiff ℝ 1 g)
    (hb: ∀ x, ‖fderiv ℝ g x‖ ≤ L) (x z:Plane): ‖g (x+z) - g x‖ ≤ L * ‖z‖ := by
  simpa only [add_sub_cancel_left] using
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hc.differentiable one_ne_zero x)
      (fun x _ => hb x) convex_univ (mem_univ x) (mem_univ (x+z))
lemma face_lip {g: Plane → E} (hc: Continuous g)
    (hl: ∀ x z, ‖g (x+z) - g x‖ ≤ L * ‖z‖) (d x z:Plane) :
    ‖face d g (x+z) - face d g x‖ ≤ L * ‖z‖ := by
  rw [face_diff hc]
  apply unit_bound
  intro t _
  rw [add_right_comm]
  exact hl _ _
lemma face_close [CompleteSpace E] {g: Plane → E} (hc: Continuous g) (hL: 0≤L)
    (hl: ∀ x z, ‖g (x+z) - g x‖ ≤ L * ‖z‖) (d x:Plane) :
    ‖face d g x - g x‖ ≤ L * ‖d‖ := by
  have he: face d g x - g x = ∫ t, g (x+slide d t) - g x ∂unitLaw := by
    rw [integral_sub (face_i hc x d) (integrable_const _),unit_int]; rfl
  rw [he]
  exact unit_bound fun t ht => (hl _ _).trans (mul_le_mul_of_nonneg_left (slide_le _ ht) hL)
lemma component_bound (hb: ∀ x, ‖u x‖ ≤ M) (i:Fin 2) (x:Plane) :
    ‖component u i x‖ ≤ M := (PiLp.norm_apply_le _ i).trans (hb x)
lemma component_lip (hc: ContDiff ℝ 1 u) (hb: ∀ x, ‖fderiv ℝ u x‖ ≤ L)
    (i:Fin 2) (x z:Plane): ‖component u i (x+z) - component u i x‖ ≤ L * ‖z‖ :=
  (PiLp.norm_apply_le (u (x+z)-u x) i).trans (lip_d hc hb x z)
structure Drift (h M L:ℝ) (V: Fin 2 → SF): Prop where
  cont: ∀ i, Continuous (V i)
  mag: ∀ i x, ‖V i x‖ ≤ M
  lip: ∀ i x z, ‖V i (x+z) - V i x‖ ≤ L * ‖z‖
  sol: Solenoidal h V
lemma faceDrift (hc: ContDiff ℝ 1 u) (hd: IsDivergenceFree u)
    (hb: ∀ x, ‖u x‖ ≤ M) (hl: ∀ x, ‖fderiv ℝ u x‖ ≤ L) (h:ℝ) :
    Drift h M L (faceFlux h u) :=
  ⟨fun i => face_cont (component_C1 hc i).continuous (component_bound hb i) _,
    fun i => face_bound (component_bound hb i) _,
    fun i => face_lip (component_C1 hc i).continuous (component_lip hc hl i) _,
    faceFlux_sol hc hd h⟩
lemma flux_close (hc: ContDiff ℝ 1 u) (hl: ∀ x, ‖fderiv ℝ u x‖ ≤ L)
    (hh: 0≤h) (i:Fin 2) (x:Plane): ‖faceFlux h u i x - u x i‖ ≤ L*h := by
  have h' := face_close (component_C1 hc i).continuous ((norm_nonneg _).trans (hl x))
    (component_lip hc hl i) (offset h (1-i)) x
  rw [offset_norm hh] at h'
  exact h'
end
end
section
variable {h τ M L:ℝ} {V: Fin 2 → SF}
abbrev Side := Fin 2 × Bool
def stepD (h:ℝ) (i: Side) := if i.2 then offset h i.1 else -offset h i.1
def stepW (h τ:ℝ) (V: Fin 2 → SF) (i: Side) (x:Plane) :=
  if i.2 then 1/4 + τ/(2*h)*V i.1 x else 1/4 - τ/(2*h)*V i.1 x
lemma stepD_norm (hh: 0≤h) (i: Side): ‖stepD h i‖ = h := by
  unfold stepD
  split <;> simp [offset_norm hh]
structure CFL (h τ M:ℝ): Prop where
  pos: 0<h
  time: 0≤τ
  cond: τ/(2*h)*M≤1/4
lemma CFL.ratio (hc: CFL h τ M): 0≤τ/(2*h) :=
  div_nonneg hc.time (mul_pos (by norm_num) hc.pos).le
def advection (hd: Drift h M L V) (hc: CFL h τ M): Walk Side where
  d := stepD h
  w := stepW h τ V
  cont i := by
    unfold stepW
    split
    · exact continuous_const.add (continuous_const.mul (hd.cont _))
    · exact continuous_const.sub (continuous_const.mul (hd.cont _))
  nn i x := by
    have ha: |τ/(2*h)*V i.1 x| ≤ 1/4 := by
      rw [abs_mul,abs_of_nonneg hc.ratio, ← Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hd.mag _ _) hc.ratio).trans hc.cond
    unfold stepW
    split <;> linarith [abs_le.mp ha]
  row x := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,stepW,
      if_true,Bool.false_eq_true,if_false]
    ring
  col x := by
    have hs := congrArg (fun s: ℝ => τ/(2*h)*s) (hd.sol x)
    simp only [Fin.sum_univ_two] at hs
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,stepW,stepD,
      if_true,Bool.false_eq_true,if_false,sub_neg_eq_add]
    linarith
def diffusion (d:ℝ): Walk Side where
  d := stepD d
  w _ _ := 1/4
  cont _ := continuous_const
  nn _ _ := by norm_num
  row _ := by norm_num [Side]
  col _ := by norm_num [Side]
lemma advection_cost (hd: Drift h M L V) (hc: CFL h τ M) (hL: 0≤L) :
    (advection hd hc).Cost (2*τ*L) := by
  refine ⟨fun _ => τ/(2*h)*L, fun _ => mul_nonneg hc.ratio hL, ?_, ?_⟩
  · intro i x z
    change ‖stepW h τ V i (x+z) - stepW h τ V i x‖ ≤ _
    have hb: ‖τ/(2*h)*(V i.1 (x+z) - V i.1 x)‖ ≤ τ/(2*h)*L * ‖z‖ := by
      rw [norm_mul,Real.norm_of_nonneg hc.ratio,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hd.lip _ _ _) hc.ratio
    unfold stepW
    split
    · rw [add_sub_add_left_eq_sub,← mul_sub]
      exact hb
    · rw [sub_sub_sub_cancel_left,← mul_sub,← neg_sub, mul_neg,norm_neg]
      exact hb
  · change (∑ i: Side, τ/(2*h)*L * ‖stepD h i‖)≤_
    simp only [stepD_norm hc.pos.le,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [show Fintype.card Side = 4 by decide]
    push_cast
    exact le_of_eq (by have := hc.pos; field_simp; ring)
lemma diffusion_cost (d:ℝ): (diffusion d).Cost 0 := by
  refine ⟨fun _ => 0,fun _ => le_rfl, ?_,by simp⟩
  intro i x z
  simp [diffusion]
lemma diff_formula (h:ℝ) (f:SF) (x:Plane) :
    (diffusion h).act f x - f x =
      (1/4) * ∑ i, (f (x+offset h i) + f (x-offset h i) - 2*f x) := by
  simp only [Walk.act,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,
    diffusion,stepD,if_true,Bool.false_eq_true,if_false,← sub_eq_add_neg]
  ring
end
section
variable {p q:ℝ≥0∞} [q.HolderConjugate p] {a b f g:SF}
lemma pair_comm (a f:SF): pair a f = pair f a := by simp only [pair,mul_comm]
lemma pair_add (ha: MemLp a q) (hf: MemLp f p) (hg: MemLp g p) :
    pair a (f+g) = pair a f + pair a g := by
  simp only [pair,Pi.add_apply,mul_add]
  exact integral_add (ha.integrable_mul hf) (ha.integrable_mul hg)
lemma pair_sub (ha: MemLp a q) (hf: MemLp f p) (hg: MemLp g p) :
    pair a (f-g) = pair a f - pair a g := by
  simp only [pair,Pi.sub_apply,mul_sub]
  exact integral_sub (ha.integrable_mul hf) (ha.integrable_mul hg)
lemma pair_mul (a f:SF) (c:ℝ): pair a (c • f) = c*pair a f := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
lemma pair_addL (ha: MemLp a q) (hb: MemLp b q) (hf: MemLp f p) :
    pair (a+b) f = pair a f + pair b f := by
  simp only [pair,Pi.add_apply,add_mul]
  exact integral_add (ha.integrable_mul hf) (hb.integrable_mul hf)
lemma pair_subL (ha: MemLp a q) (hb: MemLp b q) (hf: MemLp f p) :
    pair (a-b) f = pair a f - pair b f := by
  simp only [pair,Pi.sub_apply,sub_mul]
  exact integral_sub (ha.integrable_mul hf) (hb.integrable_mul hf)
lemma pair_mulL (a f:SF) (c:ℝ): pair (c • a) f = c*pair a f := by
  rw [pair_comm,pair_mul,pair_comm]
lemma pair_le {A B:ℝ} (ha: Bound q a A) (hf: Bound p f B): |pair a f| ≤ A*B := by
  have h: ‖pair a f‖ₑ≤ENNReal.ofReal (A*B) := by
    rw [ENNReal.ofReal_mul ha.nn]
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact (eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) hf.mem.1 ha.mem.1).trans
      (mul_le_mul' ha.en hf.en)
  simpa only [toReal_enorm,Real.norm_eq_abs,ENNReal.toReal_ofReal (mul_nonneg ha.nn hf.nn)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
end
section
variable {p q:ℝ≥0∞} {M L:ℝ}
section
abbrev Duo := SF × SF
def spin (z:Duo): SF := z.1 - z.2
def duality (a z:Duo) := pair a.1 z.1 + pair a.2 z.2
def DB (p:ℝ≥0∞) (z:Duo) (M:ℝ) := Bound p z.1 M ∧ Bound p z.2 M
def DM (p:ℝ≥0∞) (z:Duo) (M:ℝ) := Modulus p z.1 M ∧ Modulus p z.2 M
def decomp (z:Duo) (χ:SF) (j:ℕ) := (block χ z.1 j, block χ z.2 j)
lemma DB.nn {z:Duo} (hz: DB p z M): 0≤M := hz.1.nn
lemma DB.spin {z:Duo} (hz: DB p z M) (hp: 1≤p): Bound p (Micro.spin z) (2*M) :=
  (hz.1.sub hz.2 hp).mono (by linarith)
lemma DB.mono {z:Duo} (hz: DB p z M) (hm: M≤L): DB p z L :=
  ⟨hz.1.mono hm,hz.2.mono hm⟩
lemma DM.mono {z:Duo} (hz: DM p z M) (hm: M≤L): DM p z L :=
  ⟨hz.1.mono hm,hz.2.mono hm⟩
structure Step where
  P: Walk Side
  H: Walk Side
  rate:ℝ
  cost:ℝ
  rate_nn: 0≤rate
  cost_nn: 0≤cost
  move: P.Cost cost
  flat: H.Cost 0
namespace Step
variable (s:Step)
def push (z:Duo): Duo :=
  (s.P.act z.1 + s.rate • spin z, s.H.act (s.P.act z.2) + s.rate • spin z)
def pull (a:Duo): Duo :=
  (s.P.rev.act a.1 + s.rate • (a.1+a.2),
    s.P.rev.act (s.H.rev.act a.2) - s.rate • (a.1+a.2))
lemma spin_push (z:Duo) :
    spin (s.push z) = s.P.act (spin z) + (s.P.act z.2 - s.H.act (s.P.act z.2)) := by
  simp only [spin,push,add_sub_add_right_eq_sub,Walk.act_sub,sub_add_sub_cancel]
end Step
end
section
namespace Step
variable (s:Step) {z:Duo}
lemma push_bound (hp: 1≤p) (hz: DB p z M) :
    DB p (s.push z) ((1+2*s.rate)*M) := by
  have h := (hz.spin hp).smul s.rate
  rw [abs_of_nonneg s.rate_nn] at h
  have he: M+s.rate*(2*M) = (1+2*s.rate)*M := by ring
  rw [← he]
  exact ⟨(s.P.contract hp hz.1).add h hp,(s.H.contract hp (s.P.contract hp hz.2)).add h hp⟩
lemma pull_bound (hp: 1≤p) (hz: DB p z M) :
    DB p (s.pull z) ((1+2*s.rate)*M) := by
  have h := (hz.1.add hz.2 hp).smul s.rate
  rw [abs_of_nonneg s.rate_nn] at h
  have he: M+s.rate*(M+M) = (1+2*s.rate)*M := by ring
  rw [← he]
  exact ⟨(s.P.rev.contract hp hz.1).add h hp,
    (s.P.rev.contract hp (s.H.rev.contract hp hz.2)).sub h hp⟩
lemma push_mod (hp: 1≤p) (hM: 0≤M) (hz: DM p z M) :
    DM p (s.push z) ((1+2*s.rate+s.cost)*M) := by
  have h := (hz.1.sub hz.2 hp).smul s.rate
  rw [abs_of_nonneg s.rate_nn] at h
  have he: (1+s.cost)*M+s.rate*(M+M) = (1+2*s.rate+s.cost)*M := by ring
  rw [← he]
  have hi := s.P.mod_act s.move hp hM hz.2
  have h' := s.H.mod_act s.flat hp (mul_nonneg
    (add_nonneg zero_le_one s.cost_nn) hM) hi
  rw [add_zero,one_mul] at h'
  exact ⟨(s.P.mod_act s.move hp hM hz.1).add h hp,h'.add h hp⟩
lemma pull_mod (hp: 1≤p) (hM: 0≤M) (hz: DM p z M) :
    DM p (s.pull z) ((1+2*s.rate+s.cost)*M) := by
  have h := (hz.1.add hz.2 hp).smul s.rate
  rw [abs_of_nonneg s.rate_nn] at h
  have he: (1+s.cost)*M+s.rate*(M+M) = (1+2*s.rate+s.cost)*M := by ring
  rw [← he]
  have hi := s.H.rev.mod_act s.flat.rev hp hM hz.2
  rw [add_zero,one_mul] at hi
  exact ⟨(s.P.rev.mod_act s.move.rev hp hM hz.1).add h hp,
    (s.P.rev.mod_act s.move.rev hp hM hi).sub h hp⟩
end Step
end
namespace Step
lemma dual (s:Step) [q.HolderConjugate p] {a z:Duo}
    (ha: DB q a L) (hz: DB p z M) :
    duality a (s.push z) = duality (s.pull a) z := by
  have h0 := ha.1.mem
  have h1 := ha.2.mem
  have m0 := hz.1.mem
  have m1 := hz.2.mem
  have ma := (h0.add h1).const_smul s.rate
  have mz := (m0.sub m1).const_smul s.rate
  simp only [duality,push,pull,spin]
  rw [pair_add h0 (s.P.act_mem m0) mz, pair_add h1 (s.H.act_mem (s.P.act_mem m1)) mz,
    pair_addL (s.P.rev.act_mem h0) ma m0,
    pair_subL (s.P.rev.act_mem (s.H.rev.act_mem h1)) ma m1,
    s.P.dual h0 m0,s.H.dual h1 (s.P.act_mem m1),s.P.dual (s.H.rev.act_mem h1) m1,
    pair_mul,pair_mul,pair_mulL,pair_mulL,pair_sub h0 m0 m1,pair_sub h1 m0 m1,
    pair_addL h0 h1 m0,pair_addL h0 h1 m1]
  ring
end Step
abbrev Steps := ℕ → Step
def run (s:Steps): ℕ → Duo → Duo
  | 0 => id
  | n+1 => fun z => (s n).push (run s n z)
def back (s:Steps): ℕ → Duo → Duo
  | 0 => id
  | n+1 => fun a => back s n ((s n).pull a)
def reaction (s:Steps) (n:ℕ) := ∑ i ∈ Finset.range n, 2*(s i).rate
def strain (s:Steps) (n:ℕ) := ∑ i ∈ Finset.range n, (s i).cost
lemma strain_pos (s:Steps) (n:ℕ): 0≤strain s n :=
  Finset.sum_nonneg fun i _ => (s i).cost_nn
section
variable (s:Steps) {z a:Duo}
lemma reaction_succ (n:ℕ) :
    reaction s (n+1) = reaction s n + 2*(s n).rate := Finset.sum_range_succ _ n
lemma strain_succ (n:ℕ) :
    strain s (n+1) = strain s n + (s n).cost := Finset.sum_range_succ _ n
lemma exp_inc (x y M:ℝ) (hm: 0≤M) :
    (1+y)*(Real.exp x*M)≤Real.exp (x+y)*M := by
  rw [add_comm x y,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right ((add_comm _ _).le.trans (Real.add_one_le_exp _))
    (mul_nonneg (Real.exp_pos _).le hm)
lemma run_bound (hp: 1≤p) (hz: DB p z M) (n:ℕ) :
    DB p (run s n z) (Real.exp (reaction s n)*M) := by
  induction n with
  | zero => simpa [reaction,run]
  | succ n ih =>
    rw [reaction_succ]
    exact ((s n).push_bound hp ih).mono (exp_inc _ _ _ hz.nn)
lemma back_bound (hp: 1≤p) (n:ℕ) (hz: DB p z M) :
    DB p (back s n z) (Real.exp (reaction s n)*M) := by
  induction n generalizing z M with
  | zero => simpa [reaction,back]
  | succ n ih =>
    rw [reaction_succ]
    apply (ih ((s n).pull_bound hp hz)).mono
    rw [mul_left_comm]
    exact exp_inc _ _ _ hz.nn
lemma run_mod (hp: 1≤p) (hm: 0≤M) (hz: DM p z M) (n:ℕ) :
    DM p (run s n z) (Real.exp (reaction s n + strain s n)*M) := by
  induction n with
  | zero => simpa [reaction,strain,run]
  | succ n ih =>
    apply ((s n).push_mod hp (mul_nonneg (Real.exp_pos _).le hm) ih).mono
    rw [reaction_succ,strain_succ,add_add_add_comm (reaction s n), add_assoc 1]
    exact exp_inc _ _ _ hm
lemma back_mod (hp: 1≤p) (n:ℕ) (hm: 0≤M) (hz: DM p z M) :
    DM p (back s n z) (Real.exp (reaction s n + strain s n)*M) := by
  induction n generalizing z M with
  | zero => simpa [reaction,strain,back]
  | succ n ih =>
    have hn := mul_nonneg (add_nonneg (add_nonneg zero_le_one
      (mul_nonneg (by norm_num: (0:ℝ)≤2) (s n).rate_nn)) (s n).cost_nn) hm
    apply (ih hn ((s n).pull_mod hp hm hz)).mono
    rw [reaction_succ,strain_succ,add_add_add_comm (reaction s n),add_assoc 1,mul_left_comm]
    exact exp_inc _ _ _ hm
lemma run_dual [q.HolderConjugate p] (ha: DB q a L) (hz: DB p z M) (n:ℕ) :
    duality a (run s n z) = duality (back s n a) z := by
  have hp := ENNReal.HolderConjugate.one_le p q
  have hq := ENNReal.HolderConjugate.one_le q p
  induction n generalizing a L with
  | zero => rfl
  | succ n ih =>
    simp only [run,back]
    rw [(s n).dual ha (run_bound s hp hz n),ih ((s n).pull_bound hq ha)]
end
end
section
variable {E:Type} [NormedAddCommGroup E] {p q:ℝ≥0∞} {M N:ℝ} {f g: Plane → E}
section
variable [NormedSpace ℝ E]
lemma unit_mass: unitLaw univ = 1 := by simp [unitLaw,Real.volume_Ioc]
lemma face_bdd (hp: 1≤p) (hc: Continuous f) (hf: Bound p f M) (d:Plane) :
    Bound p (face d f) M := by
  have h: Continuous (fun z: Plane × ℝ => f (z.1+slide d z.2)) :=
    hc.comp (continuous_fst.add ((slide_cont d).comp continuous_snd))
  refine bound_of_en (h.aestronglyMeasurable.integral_prod_right'
    (ν := unitLaw)) hf.nn ?_
  have hm: eLpNorm (face d f) p≤ENNReal.ofReal M*(∫⁻ _t, (1:ℝ≥0∞) ∂unitLaw) := by
    apply mink hp (f := fun x t => ‖f (x+slide d t)‖ₑ) h.aestronglyMeasurable.enorm
      aemeasurable_const
    · filter_upwards with x
      simp only [one_mul]
      exact enorm_integral_le_lintegral_enorm _
    · filter_upwards with t
      rw [eLpNorm_enorm (fun x => f (x+slide d t))]
      exact (hf.shift _).en
  simpa only [lintegral_const,unit_mass,mul_one] using hm
lemma center_diff [CompleteSpace E] (hc: ContDiff ℝ 1 f) (v:Plane) :
    shift v f - f = shift ((1/2:ℝ) • v) (face ((1/2:ℝ) • v) (df v f)) := by
  funext x
  have h := center_ftc hc (x+(1/2:ℝ) • v) v (1/2)
  rw [add_sub_cancel_right,add_assoc,← add_smul,show (1:ℝ)/2+1/2=1 by norm_num,
    one_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at h
  exact h
lemma bound_df [CompleteSpace E] (hp: 1≤p) (hc: ContDiff ℝ 1 f)
    (hf: Bound p (fderiv ℝ f) M): Modulus p f M := by
  intro v
  rw [center_diff hc]
  have hi: Bound p (df v f) (M * ‖v‖) := by
    refine bound_of_en (df_cont hc v).aestronglyMeasurable (mul_nonneg hf.nn (norm_nonneg _)) ?_
    rw [mul_comm,ENNReal.ofReal_mul (norm_nonneg _)]
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ p) (mul_le_mul_right hf.en _)
    filter_upwards with x
    rw [mul_comm]
    exact ContinuousLinearMap.le_opNorm _ _
  exact (face_bdd hp (df_cont hc v) hi _).shift _
end
section
variable {a:SF} {r:ℝ}
section
def mass (a:SF) := ∫ y, ‖a y‖
lemma mass_nn (a:SF): 0≤mass a := integral_nonneg fun _ => norm_nonneg _
lemma b1 (ha: Integrable a): Bound 1 a (mass a) :=
  ⟨memLp_one_iff_integrable.mpr ha,(lpNorm_one_eq_integral_norm ha.1).le⟩
lemma Bound.sk (ha: Bound 1 a M) (hr: 0<r): Bound 1 (Micro.sk r a) M := by
  have hi := memLp_one_iff_integrable.mp ha.mem
  exact bound_of_en (sk_i hr hi).1 ha.nn ((sk_l1 hr hi).le.trans ha.en)
lemma sk_mod (a:Test) (hr: 0<r): Modulus 1 (sk r a) (r*dmass a) := by
  have bd: Bound 1 (fderiv ℝ a) (dmass a) := by
    have h: Integrable (fderiv ℝ a) := (sd a).integrable
    exact ⟨memLp_one_iff_integrable.mpr h,(lpNorm_one_eq_integral_norm h.1).le⟩
  intro z
  have h := (bound_df le_rfl (a.smooth 1) bd (r • z)).sk hr
  have he: shift z (sk r a) - sk r a = sk r (shift (r • z) a - a) := by
    ext x
    simp only [shift,sk,Pi.sub_apply,smul_add,mul_sub]
  rw [he]
  rw [norm_smul,Real.norm_of_nonneg hr.le,mul_left_comm,← mul_assoc] at h
  exact h
variable [NormedSpace ℝ E]
lemma Bound.cv (ha: Bound 1 a M) (hp: 1≤p) (hf: Bound p f N) :
    Bound p (Micro.cv a f) (M*N) := by
  refine bound_of_en (cv_meas ha.mem.1 hf.mem.1) (mul_nonneg ha.nn hf.nn) ?_
  rw [ENNReal.ofReal_mul ha.nn]
  exact (young hp ha.mem.1 hf.mem.1).trans (mul_le_mul' ha.en hf.en)
lemma Bound.op (ha: Bound 1 a M) (hr: 0<r) (hp: 1≤p) (hf: Bound p f N) :
    Bound p (Micro.op r a f) (M*N) := (ha.sk hr).cv hp hf
end
section
lemma sk_lp (hr: 0<r) (ha: MemLp a p): MemLp (sk r a) p := by
  have h := (shrink_mem (inv_pos.mpr hr) ha).const_mul (r^2)
  simp only [shrink,inv_inv] at h
  exact h
variable [NormedSpace ℝ E]
lemma diff_cv [q.HolderConjugate p] (ha: MemLp a q) (hf: MemLp f p) (z:Plane) :
    shift z (cv a f) - cv a f = cv (shift z a - a) f := by
  funext x
  have hi := ci' ha hf (x+z)
  simp only [add_sub_right_comm x z] at hi
  rw [Pi.sub_apply,shift,cv_swap,cv_swap,cv_swap]
  simp only [Pi.sub_apply,shift,sub_smul,add_sub_right_comm x z,
    integral_sub hi (ci' ha hf x)]
lemma op_mod (a:Test) (hr: 0<r) (hp: 1≤p) (hf: Bound p f N) :
    Modulus p (op r a f) (r*dmass a*N) := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  intro z
  rw [op,diff_cv (sk_lp hr (a.memLp p.conjExponent volume)) hf.mem, mul_right_comm]
  exact (sk_mod a hr z).cv hp hf
lemma shift_cv (a:SF) (f: Plane → E) (z:Plane) :
    shift z (cv a f) = cv a (shift z f) := by
  funext x
  simp only [cv,shift,add_sub_right_comm]
end
end
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f: Plane → E} {r L:ℝ}
def moment (a:SF) := ∫ y, ‖y‖ * ‖a y‖
lemma moment_nn (a:SF): 0≤moment a :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
lemma moment_eq (a:Test) :
    ENNReal.ofReal (moment a) = ∫⁻ y, ‖‖y‖ * a y‖ₑ := by
  have hi: Integrable (fun y => ‖y‖ * ‖a y‖) := by simpa using a.integrable_pow_mul volume 1
  unfold moment
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact lintegral_congr_ae (Eventually.of_forall fun y => by
    simp only [← ofReal_norm,norm_mul,norm_norm])
def slopeShift (r:ℝ) (f: Plane → E) (x y:Plane) :=
  ‖y‖⁻¹ • (f (x - r⁻¹ • y) - f x)
lemma slope_bound (hr: 0<r) (hL: 0≤L) (hf: Modulus p f L) (y:Plane) :
    Bound p (fun x => slopeShift r f x y) (L*r⁻¹) := by
  have he: (fun x => slopeShift r f x y) = ‖y‖⁻¹ • (shift (-(r⁻¹ • y)) f - f) := by
    ext x
    simp [slopeShift,shift,sub_eq_add_neg]
  rw [he]
  apply ((hf _).smul _).mono
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
  by_cases h: y = 0
  · simp [h]; positivity
  exact le_of_eq (by field_simp)
lemma cancel_op [CompleteSpace E] (hr: 0<r) (a:Test) (ha: (∫ y, a y) = 0)
    (hp: 1≤p) (hf: MemLp f p) (x:Plane) :
    op r a f x = ∫ y, (‖y‖ * a y) • slopeShift r f x y := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  have hi: Integrable (fun y => a y • f (x-r⁻¹ • y)) :=
    memLp_one_iff_integrable.mp ((zoom_mem hr hf x).smul (a.memLp p.conjExponent volume))
  have hj: Integrable (fun y => a y • f x) := a.integrable.smul_const _
  rw [op_zoom hr]
  have he: (∫ y, a y • f x) = 0 := by rw [integral_smul_const,ha,zero_smul]
  refine Eq.trans ?_ (integral_congr_ae
    (f := fun y => a y • f (x-r⁻¹ • y) - a y • f x) ?_)
  · rw [integral_sub hi hj,he,sub_zero]
  filter_upwards with y
  by_cases hy: y = 0
  · simp [hy]
  rw [← smul_sub,slopeShift,smul_smul,mul_comm ‖y‖,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),mul_one]
end
section
variable [CompleteSpace E] {f: Plane → E} {r L:ℝ}
lemma cancel_bound (hr: 0<r) (a:Test) (ha: (∫ y, a y) = 0)
    (hp: 1≤p) (hf: MemLp f p) (hc: Continuous f) (hL: 0≤L) (hm: Modulus p f L) :
    Bound p (op r a f) (L*r⁻¹*moment a) := by
  have hn := mul_nonneg hL (inv_nonneg.mpr hr.le)
  refine bound_of_en (op_lp hr a.integrable hp hf).1 (mul_nonneg hn (moment_nn _)) ?_
  rw [ENNReal.ofReal_mul hn,moment_eq a]
  have hm': StronglyMeasurable (fun z: Plane × Plane => slopeShift r f z.1 z.2) := by
    have hg: Continuous (fun z: Plane × Plane => f (z.1 - r⁻¹ • z.2) - f z.1) := by fun_prop
    exact (measurable_snd.norm.inv.stronglyMeasurable.smul hg.stronglyMeasurable)
  apply mink hp (f := fun x y => ‖slopeShift r f x y‖ₑ) hm'.aestronglyMeasurable.enorm
    (continuous_norm.mul a.continuous).aestronglyMeasurable.enorm
  · filter_upwards with x
    rw [cancel_op hr a ha hp hf]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun _ => le_of_eq (enorm_smul _ _))
  · filter_upwards with y
    rw [eLpNorm_enorm (fun x => slopeShift r f x y)]
    exact (slope_bound hr hL hm y).en
end
def reflF (f: Plane → E) := fun x => f (-x)
omit [NormedSpace ℝ E] in
lemma refl_mem {f: Plane → E} (hf: MemLp f p): MemLp (reflF f) p :=
  hf.comp_measurePreserving (Measure.measurePreserving_neg volume)
lemma reflect_cv (a:SF) (f: Plane → E): reflF (cv a f) = cv (reflF a) (reflF f) := by
  funext x
  rw [reflF,cv,cv,← integral_neg_eq_self (fun y => a y • f (-x-y)) volume]
  simp only [reflF,sub_neg_eq_add,neg_sub]
  simp only [sub_eq_add_neg,add_comm]
lemma pair_cv (a f:SF): pair a f = cv (reflF a) f 0 := by
  rw [cv_swap]
  simp only [reflF,zero_sub,neg_neg,smul_eq_mul,pair]
lemma cv_dual {a b f:SF} (ha: Integrable a) (hb: MemLp b 1) (hf: MemLp f ⊤) :
    pair b (cv a f) = pair (cv (reflF a) b) f := by
  have hi := memLp_one_iff_integrable.mp (refl_mem hb)
  have ha' := memLp_one_iff_integrable.mpr ha
  have he: reflF (reflF a) = a := by ext; simp [reflF]
  rw [pair_cv,pair_cv,cv_assoc hi ha ha' hf,reflect_cv,he,cv_comm (reflF b) a]
lemma app_dual (a:Test) {b f:SF} (hb: MemLp b 1) (hf: MemLp f ⊤) :
    pair b (applyMultiplier a f) = pair (applyMultiplier a b) f := by
  have he: reflF (K a) = K a := funext (K_even _)
  rw [apply_cv,apply_cv,cv_dual (K_integrable a) hb hf,he]
end
section
variable {p q:ℝ≥0∞} {M L:ℝ}
section
variable {χ:SF}
def ann (χ:SF) := dil 2 χ - dil (1/4) χ
lemma ann_comp (h: IsCutoff χ): HasCompactSupport (ann χ) :=
  (dil_compact (cut_compact h) (by norm_num: (0:ℝ)<2)).sub
    (dil_compact (cut_compact h) (by norm_num: (0:ℝ)<1/4))
lemma ann_smooth (h: IsCutoff χ): ContDiff ℝ ∞ (ann χ) :=
  (dil_smooth h.1 2).sub (dil_smooth h.1 _)
lemma ann_even (h: IsCutoff χ) (x:Plane): ann χ (-x) = ann χ x := by
  simp only [ann,Pi.sub_apply,dil_even (cut_even h)]
def annT (h: IsCutoff χ): Test := (ann_comp h).toSchwartzMap (ann_smooth h)
lemma ann_mass (h: IsCutoff χ): (∫ y, KS (annT h) y) = 0 := by
  rw [← kernel_schwartz, K_mass]
  change ann χ 0 = 0
  simp [ann,dil]
lemma ann_shell (h: IsCutoff χ) (x:Plane): ann χ x*shell χ x = shell χ x := by
  rcases le_total ‖x‖ (1/2) with hs|hs
  · rw [shell_small h hs,mul_zero]
  rcases le_total 2 ‖x‖ with hl|hl
  · rw [shell_large h hl,mul_zero]
  have he: ann χ x = 1 := by
    rw [ann,Pi.sub_apply,dil,dil,cut_one h,cut_zero h,sub_zero]
    · rw [dil_norm _ (by norm_num)]
      linarith
    · rw [dil_norm _ (by norm_num)]
      linarith
  rw [he,one_mul]
def ringT (h: IsCutoff χ) (j:ℕ): Test :=
  (dil_compact (ann_comp h) (scale_pos j)).toSchwartzMap (dil_smooth (ann_smooth h) _)
lemma repro_ann (h: IsCutoff χ) (hp: 1≤p) {f:SF} (hf: MemLp f p) (j:ℕ) :
    applyMultiplier (ringT h j) (applyMultiplier (band χ j) f) =
      applyMultiplier (band χ j) f := by
  exact apply_nested hp hf (A := ringT h j) (B := bandT h j) (C := bandT h j)
    (dil_even (ann_even h) _) (dil_even (shell_even h) _) (dil_even (shell_even h) _)
    (fun _ => ann_shell h _)
def atom (h: IsCutoff χ): ℕ → Test
  | 0 => KS (cutT h)
  | _+1 => KS (shellT h)
lemma atom_eq (h: IsCutoff χ) (j:ℕ): K (symb χ j) = sk (scale j) (atom h j) := by
  cases j with
  | zero =>
    change K (cutT h) = sk (scale 0) (KS (cutT h))
    rw [kernel_schwartz]
    ext x
    simp [sk,scale]
  | succ j =>
    change K (dil (scale (j+1)) (shellT h)) = sk (scale (j+1)) (KS (shellT h))
    rw [← kernel_schwartz]
    exact funext (K_dil _ (scale_pos _))
lemma block_op {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h: IsCutoff χ) (f: Plane → E) (j:ℕ): block χ f j = op (scale j) (atom h j) f := by
  rw [block,apply_cv,atom_eq h,op]
lemma atom_zero (h: IsCutoff χ) {j:ℕ} (hj: 0<j): (∫ y, atom h j y) = 0 := by
  cases j with
  | zero => omega
  | succ _ =>
    rw [atom,← kernel_schwartz,K_mass]
    exact shell_small h (by norm_num)
def probe (χ:SF) (j:ℕ) (x:Plane) := fun y => K (symb χ j) (x-y)
lemma probe_pair (χ:SF) (j:ℕ) (x:Plane) (f:SF) :
    pair (probe χ j x) f = block χ f j x := rfl
lemma probe_eq (h: IsCutoff χ) (j:ℕ) (x:Plane) :
    probe χ j x = shift (-x) (sk (scale j) (atom h j)) := by
  rw [← atom_eq h]
  funext y
  rw [probe, shift, ← K_even _ (x-y),neg_sub, sub_eq_add_neg]
lemma probe_cont (h: IsCutoff χ) (j:ℕ) (x:Plane): Continuous (probe χ j x) := by
  rw [probe_eq h]
  have hc: Continuous (atom h j:SF) := (atom h j).continuous
  unfold shift sk
  exact continuous_const.mul (hc.comp (by fun_prop))
lemma Modulus.shift {f:SF} (hf: Modulus p f M) (x:Plane) :
    Modulus p (Micro.shift x f) M := by
  intro z
  have h := (hf z).shift x
  have he: Micro.shift z (Micro.shift x f) = Micro.shift x (Micro.shift z f) := by
    rw [shift_sum,shift_sum,add_comm]
  rw [he]
  exact h
end
section
variable {χ:SF} {C:ℝ} {h: IsCutoff χ}
structure KernelBound (h: IsCutoff χ) (C:ℝ): Prop where
  big: 1≤C
  norm: ∀ i, mass (atom h i)≤C
  grad: ∀ i, dmass (atom h i)≤C
  mom: ∀ i, moment (atom h i)≤C
  ann: moment (KS (annT h))≤C
lemma kernel_bound (h: IsCutoff χ): ∃ C, KernelBound h C := by
  let a := KS (cutT h)
  let b := KS (shellT h)
  let c := KS (annT h)
  refine ⟨1 + mass a + mass b + dmass a + dmass b + moment a + moment b + moment c,?_⟩
  have hma := mass_nn a
  have hmb := mass_nn b
  have hda := dmass_nn a
  have hdb := dmass_nn b
  have hna := moment_nn a
  have hnb := moment_nn b
  have hnc := moment_nn c
  constructor
  · linarith
  · intro i; cases i <;> simp only [atom] <;> linarith
  · intro i; cases i <;> simp only [atom] <;> linarith
  · intro i; cases i <;> simp only [atom] <;> linarith
  · change moment c≤_
    linarith
lemma KernelBound.nn (H: KernelBound h C): 0≤C := zero_le_one.trans H.big
lemma KernelBound.probe_bdd (H: KernelBound h C) (i:ℕ) (x:Plane) :
    Bound 1 (Micro.probe χ i x) C := by
  rw [probe_eq h]
  exact (((b1 (atom h i).integrable).mono (H.norm i)).sk (scale_pos i)).shift _
lemma KernelBound.modProbe (H: KernelBound h C) (i:ℕ) (x:Plane) :
    Modulus 1 (Micro.probe χ i x) (scale i*C) := by
  rw [probe_eq h]
  exact ((sk_mod _ (scale_pos i)).shift _).mono
    (mul_le_mul_of_nonneg_left (H.grad i) (scale_pos i).le)
lemma KernelBound.block_bdd (H: KernelBound h C) {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp: 1≤p) {f: Plane → E} (hf: Bound p f M) (i:ℕ) :
    Bound p (Micro.block χ f i) (C*M) := by
  rw [block_op h]
  exact ((b1 (atom h i).integrable).mono (H.norm i)).op (scale_pos _) hp hf
lemma KernelBound.band_cancel (H: KernelBound h C) {f:SF}
    (hp: 1≤p) (hf: MemLp f p) (hc: Continuous f) (hM: 0≤M)
    (hm: Modulus p f M) {i:ℕ} (hi: 0 < i) :
    Bound p (block χ f i) (M*(scale i)⁻¹*C) := by
  rw [block_op h]
  exact (cancel_bound (scale_pos i) (atom h i) (atom_zero h hi) hp hf hc hM hm).mono
    (mul_le_mul_of_nonneg_left (H.mom i) (mul_nonneg hM (inv_nonneg.mpr (scale_pos i).le)))
lemma KernelBound.input_cancel (H: KernelBound h C) {a f:SF}
    (ha: MemLp a 1) (hc: Continuous a) (hM: 0≤M) (hm: Modulus 1 a M)
    {j:ℕ} (hj: 0<j) (hp: 1≤p) (hf: MemLp f p)
    (hb: Bound ⊤ (block χ f j) L) :
    |pair a (block χ f j)| ≤ M*(scale j)⁻¹*C*L := by
  have he: applyMultiplier (ringT h j) (block χ f j) = block χ f j := by
    cases j with
    | zero => omega
    | succ j => exact repro_ann h hp hf _
  have hv: applyMultiplier (ringT h j) a = op (scale j) (KS (annT h)) a := by
    rw [← kernel_schwartz, ← apply_op (scale_pos _)]
    rfl
  have hb' := cancel_bound (scale_pos j) (KS (annT h)) (ann_mass h) le_rfl ha hc hM hm
  rw [← he,app_dual _ ha hb.mem,hv]
  exact pair_le (hb'.mono (mul_le_mul_of_nonneg_left H.ann
    (mul_nonneg hM (inv_nonneg.mpr (scale_pos j).le)))) hb
lemma KernelBound.mod_in (H: KernelBound h C) {f:SF} (hp: 1≤p) (hf: MemLp f p)
    {j:ℕ} (hb: Bound ⊤ (block χ f j) M) :
    Modulus ⊤ (block χ f j) (scale (j+1)*C*M) := by
  have he: op (scale (j+1)) (atom h 0) (block χ f j) = block χ f j := by
    rw [atom,← kernel_schwartz,← apply_op (scale_pos _)]
    exact blk_repro h hp hf j
  have hm := op_mod (atom h 0) (scale_pos (j+1)) le_top hb
  rw [he] at hm
  exact hm.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (H.grad 0) (scale_pos _).le) hb.nn)
end
def DC (z:Duo) := Continuous z.1 ∧ Continuous z.2
def DL (p:ℝ≥0∞) (z:Duo) := MemLp z.1 p ∧ MemLp z.2 p
lemma DB.lp {z:Duo} (hz: DB p z M): DL p z := ⟨hz.1.mem,hz.2.mem⟩
lemma run_cont (s:Steps) {z:Duo} (hz: DC z) (n:ℕ): DC (run s n z) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    have h := continuous_const (y := (s n).rate) |>.smul (ih.1.sub ih.2)
    exact ⟨((s n).P.act_cont ih.1).add h,
      ((s n).H.act_cont ((s n).P.act_cont ih.2)).add h⟩
lemma back_cont (s:Steps) {z:Duo} (hz: DC z) (n:ℕ): DC (back s n z) := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih =>
    have h := continuous_const (y := (s n).rate) |>.smul (hz.1.add hz.2)
    exact ih (z := (s n).pull z)
      ⟨((s n).P.rev.act_cont hz.1).add h,
        ((s n).P.rev.act_cont ((s n).H.rev.act_cont hz.2)).sub h⟩
lemma decomp_cont {χ:SF} (h: IsCutoff χ) (hp: 1≤p) {z:Duo} (hz: DL p z) (j:ℕ) :
    DC (decomp z χ j) :=
  ⟨(blk_C1 h hp hz.1 j).continuous,(blk_C1 h hp hz.2 j).continuous⟩
lemma zero_bdd (p:ℝ≥0∞) (h: 0≤M): Bound p (0:SF) M :=
  ⟨MemLp.zero,by simpa using h⟩
lemma zero_mod (p:ℝ≥0∞) (h: 0≤M): Modulus p (0:SF) M := by
  intro z
  have he: shift z (0:SF) - 0 = 0 := sub_zero _
  rw [he]
  exact zero_bdd p (mul_nonneg h (norm_nonneg z))
lemma pair_zero (f:SF): pair 0 f = 0 := by simp [pair]
section
variable {χ:SF} {C:ℝ} {h: IsCutoff χ} {z:Duo} {i j:ℕ}
lemma from_dual (H: KernelBound h C) (hp: 1≤p) (hz: DL p z) (hj: 0<j)
    (hb: DB ⊤ (decomp z χ j) M) (s:Steps) (n:ℕ)
    {a:Duo} (ha: DB 1 a C) (had: DM 1 a (scale i*C)) (hac: DC a) :
    |duality a (run s n (decomp z χ j))| ≤
      2*(Real.exp (reaction s n + strain s n)*(scale i*C)*(scale j)⁻¹*C*M) := by
  have hm := mul_nonneg (scale_pos i).le H.nn
  have hc := back_cont s hac n
  have hd := back_mod s le_rfl n hm had
  have hn := mul_nonneg (Real.exp_pos (reaction s n+strain s n)).le hm
  have hi := back_bound s le_rfl n ha
  rw [run_dual s ha hb,duality,two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (H.input_cancel hi.1.mem hc.1 hn hd.1 hj hp hz.1 hb.1)
    (H.input_cancel hi.2.mem hc.2 hn hd.2 hj hp hz.2 hb.2))
lemma high_low (H: KernelBound h C) (hp: 1≤p) (hz: DL p z) (hj: 0<j)
    (hb: DB ⊤ (decomp z χ j) M) (s:Steps) (n i:ℕ) :
    DB ⊤ (decomp (run s n (decomp z χ j)) χ i)
      (2*(Real.exp (reaction s n + strain s n)*(scale i*C)*(scale j)⁻¹*C*M)) := by
  have hm := mul_nonneg (scale_pos i).le H.nn
  have hM := hb.nn
  have hC := H.nn
  have hi := scale_pos i
  have hj' := scale_pos j
  have hc := decomp_cont h (show (1:ℝ≥0∞) ≤ ⊤ from le_top) (run_bound s le_top hb n).lp i
  constructor
  · refine bound_top hc.1.aestronglyMeasurable (by positivity) ?_
    filter_upwards with x
    have hd := from_dual H hp hz hj hb s n (i := i) (a := (probe χ i x,0))
      ⟨H.probe_bdd i x,zero_bdd _ hC⟩ ⟨H.modProbe i x,zero_mod _ hm⟩
      ⟨probe_cont h i x,continuous_zero⟩
    simp only [duality,pair_zero,add_zero,probe_pair] at hd
    exact hd
  · refine bound_top hc.2.aestronglyMeasurable (by positivity) ?_
    filter_upwards with x
    have hd := from_dual H hp hz hj hb s n (i := i) (a := (0,probe χ i x))
      ⟨zero_bdd _ hC,H.probe_bdd i x⟩ ⟨zero_mod _ hm,H.modProbe i x⟩
      ⟨continuous_zero,probe_cont h i x⟩
    simp only [duality,pair_zero,zero_add,probe_pair] at hd
    exact hd
lemma low_high (H: KernelBound h C) (hp: 1≤p) (hz: DL p z) (hi: 0 < i)
    (hb: DB ⊤ (decomp z χ j) M) (s:Steps) (n:ℕ) :
    DB ⊤ (decomp (run s n (decomp z χ j)) χ i)
      (Real.exp (reaction s n + strain s n)*(scale (j+1)*C*M)*(scale i)⁻¹*C) := by
  have h₀ := mul_nonneg (mul_nonneg (scale_pos (j+1)).le H.nn) hb.nn
  have hc := run_cont s (decomp_cont h hp hz j) n
  have hd: DM ⊤ (decomp z χ j) (scale (j+1)*C*M) :=
    ⟨H.mod_in hp hz.1 hb.1, H.mod_in hp hz.2 hb.2⟩
  have hl := run_mod s le_top h₀ hd n
  have hn := mul_nonneg (Real.exp_pos (reaction s n+strain s n)).le h₀
  have he := run_bound s le_top hb n
  exact ⟨H.band_cancel le_top he.1.mem hc.1 hn hl.1 hi,
    H.band_cancel le_top he.2.mem hc.2 hn hl.2 hi⟩
lemma ratio_dist (hij: i≤j): (1/2:ℝ)^Nat.dist i j = scale i*(scale j)⁻¹ := by
  rw [Nat.dist_eq_sub_of_le hij,one_div,inv_pow,scale,scale,
    show (2:ℝ)^j = 2^i*2^(j-i) by rw [← pow_add,Nat.add_sub_of_le hij],mul_inv]
  rw [mul_inv_cancel_left₀ (by positivity)]
lemma off_diag (H: KernelBound h C) (hp: 1≤p) (hz: DL p z)
    (hb: DB ⊤ (decomp z χ j) M) (s:Steps) (n i:ℕ) :
    DB ⊤ (decomp (run s n (decomp z χ j)) χ i)
      ((2*C^2*Real.exp (reaction s n))*M*window (strain s n) (Nat.dist j i)) := by
  have hC := H.nn
  have hM := hb.nn
  have he := run_bound s le_top hb n
  have hflat: DB ⊤ (decomp (run s n (decomp z χ j)) χ i)
      (2*C^2*Real.exp (reaction s n)*M) := by
    have h': DB ⊤ (decomp (run s n (decomp z χ j)) χ i)
        (C*(Real.exp (reaction s n)*M)) :=
      ⟨H.block_bdd le_top he.1 i,H.block_bdd le_top he.2 i⟩
    apply h'.mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith [H.big]) (Real.exp_pos _).le) hM
  rw [window,mul_min_of_nonneg _ _ (by positivity),mul_one]
  rcases le_total 1 (Real.exp (strain s n)*(1/2:ℝ)^Nat.dist j i) with hw|hw
  · rw [min_eq_left (le_mul_of_one_le_right (by positivity) hw)]
    exact hflat
  rw [min_eq_right (mul_le_of_le_one_right (by positivity) hw)]
  rcases lt_trichotomy j i with hij|hij|hij
  · rw [ratio_dist hij.le]
    apply (low_high H hp hz (Nat.zero_le j |>.trans_lt hij) hb s n).mono
    rw [scale_succ,Real.exp_add]
    exact le_of_eq (by ring)
  · subst j
    rw [Nat.dist_self,pow_zero,mul_one]
    exact hflat.mono (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (strain_pos s n)))
  · rw [Nat.dist_comm,ratio_dist hij.le]
    apply (high_low H hp hz (Nat.zero_le i |>.trans_lt hij) hb s n i).mono
    rw [Real.exp_add]
    exact le_of_eq (by ring)
end
def DSeries (F: ℕ → Duo) (z:Duo) :=
  (∀ x, HasSum (fun j => (F j).1 x) (z.1 x)) ∧
  (∀ x, HasSum (fun j => (F j).2 x) (z.2 x))
lemma act_sum {ι:Type} [Fintype ι] (P: Walk ι) {f: ℕ → SF} {g:SF}
    (hf: ∀ x, HasSum (fun j => f j x) (g x)) (x:Plane) :
    HasSum (fun j => P.act (f j) x) (P.act g x) :=
  hasSum_sum (s := Finset.univ) fun i _ => (hf (x+P.d i)).mul_left (P.w i x)
lemma series_step (s:Step) {F: ℕ → Duo} {z:Duo} (h: DSeries F z) :
    DSeries (fun j => s.push (F j)) (s.push z) := by
  have hr := fun x => ((h.1 x).sub (h.2 x)).mul_left s.rate
  exact ⟨fun x => (act_sum s.P h.1 x).add (hr x),
    fun x => (act_sum s.H (act_sum s.P h.2) x).add (hr x)⟩
lemma series_run (s:Steps) {F: ℕ → Duo} {z:Duo} (h: DSeries F z) (n:ℕ) :
    DSeries (fun j => run s n (F j)) (run s n z) := by
  induction n with
  | zero => exact h
  | succ n ih => exact series_step (s n) ih
lemma block_series {χ:SF} (h: IsCutoff χ) (hp: 1≤p) {f:SF}
    (hf: MemBesov χ p (order p) f) (hc: Continuous f) (x:Plane) :
    HasSum (fun j => block χ f j x) (f x) := by
  have hm: Summable (fun j => block χ f j x) :=
    .of_norm_bounded (major_sum h le_rfl hf) (fun j => major_bound h hp hf j x)
  exact hm.hasSum_iff.mpr (congrFun (recon_eq h hp le_rfl hf hc) x)
lemma pair_series {a:SF} {f: ℕ → SF} {g:SF} {b: ℕ → ℝ}
    (ha: Bound 1 a L) (hf: ∀ j, Bound ⊤ (f j) (b j))
    (hb: Summable b) (hs: ∀ x, HasSum (fun j => f j x) (g x)) :
    HasSum (fun j => pair a (f j)) (pair a g) := by
  have hi: ∀ j, Integrable (fun x => a x*f j x) :=
    fun j => ha.mem.integrable_mul (hf j).mem
  have hsum: Summable (fun j => ∫ x, ‖a x*f j x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (hb.mul_left L)
    have hn := ((hf j).mul ha).le
    rw [mul_comm (b j),show (f j • a:SF) = (fun x => a x*f j x) by
      funext x; exact mul_comm _ _] at hn
    exact (lpNorm_one_eq_integral_norm (hi j).1).symm.le.trans hn
  have he (x:Plane) := ((hs x).mul_left (a x)).tsum_eq
  have ho := hasSum_integral_of_summable_integral_norm hi hsum
  simp_rw [he] at ho
  exact ho
section
variable {χ:SF} {C:ℝ} {h: IsCutoff χ} {z:Duo} {i j:ℕ}
structure Spectrum (χ:SF) (p:ℝ≥0∞) (z:Duo) (a: ℕ → ℝ): Prop where
  lp: DL p z
  sum: Summable a
  size: ∀ j, DB ⊤ (decomp z χ j) (a j)
  series: DSeries (decomp z χ) z
def amplitudes (χ:SF) (p:ℝ≥0∞) (z:Duo) (j:ℕ) :=
  major χ p z.1 j + major χ p z.2 j
lemma spectrum (h: IsCutoff χ) (hp: 1≤p) (hc: DC z)
    (hf: MemBesov χ p (order p) z.1) (hg: MemBesov χ p (order p) z.2) :
    Spectrum χ p z (amplitudes χ p z) := by
  refine ⟨⟨hf.1,hg.1⟩,(major_sum h le_rfl hf).add (major_sum h le_rfl hg), ?_,
    block_series h hp hf hc.1,block_series h hp hg hc.2⟩
  intro j
  have hn := add_nonneg (major_nn χ p z.1 j) (major_nn χ p z.2 j)
  have h1 := decomp_cont h hp (z := z) ⟨hf.1,hg.1⟩ j
  exact ⟨bound_top h1.1.aestronglyMeasurable hn (Eventually.of_forall fun x =>
    (major_bound h hp hf j x).trans (le_add_of_nonneg_right (major_nn _ _ _ _))),
    bound_top h1.2.aestronglyMeasurable hn (Eventually.of_forall fun x =>
    (major_bound h hp hg j x).trans (le_add_of_nonneg_left (major_nn _ _ _ _)))⟩
lemma bound_by_series {g:SF} {f: ℕ → SF} {a: ℕ → ℝ}
    (hg: Continuous g) (h: ∀ x, HasSum (fun j => f j x) (g x))
    (ha: Summable a) (hb: ∀ j, Bound ⊤ (f j) (a j)) :
    Bound ⊤ g (∑' j, a j) := by
  refine bound_top hg.aestronglyMeasurable (tsum_nonneg fun j => (hb j).nn) ?_
  filter_upwards [ae_all_iff.mpr (fun j => (hb j).ae)] with x hx
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hx ha
  rw [← (h x).tsum_eq]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hx ha)
lemma decomp_series (h: IsCutoff χ) {F: ℕ → Duo} (hs: DSeries F z) {b: ℕ → ℝ}
    (hb: Summable b) (hf: ∀ j, DB ⊤ (F j) (b j)) (i:ℕ) :
    DSeries (fun j => decomp (F j) χ i) (decomp z χ i) := by
  obtain ⟨_,H⟩ := kernel_bound h
  exact ⟨fun x => pair_series (H.probe_bdd i x) (fun j => (hf j).1) hb hs.1,
    fun x => pair_series (H.probe_bdd i x) (fun j => (hf j).2) hb hs.2⟩
section
variable {a: ℕ → ℝ} {R V:ℝ}
lemma Spectrum.nn (ha: Spectrum χ p z a) (j:ℕ): 0≤a j := (ha.size j).nn
lemma DL.bound (hz: DL p z) :
    DB p z (lpNorm z.1 p volume + lpNorm z.2 p volume) :=
  ⟨(tight hz.1).mono (le_add_of_nonneg_right lpNorm_nonneg),
    (tight hz.2).mono (le_add_of_nonneg_left lpNorm_nonneg)⟩
def envelope (C R V:ℝ) (a: ℕ → ℝ) (i:ℕ) :=
  ∑' j, (2*C^2*Real.exp R)*a j*window V (Nat.dist j i)
lemma envelope_sum (ha: Summable a) (hn: ∀ j, 0≤a j) (hv: 0≤V) (C R:ℝ) :
    Summable (envelope C R V a) ∧
    ∑' i, envelope C R V a i≤(4*V+6)*(2*C^2*Real.exp R)*(∑' j, a j) := by
  have h (j:ℕ): 0≤(2*C^2*Real.exp R)*a j := mul_nonneg (by positivity) (hn j)
  have h' (j i:ℕ) := mul_nonneg (h j) (window_nonneg V (Nat.dist j i))
  exact critical_bound hv (by positivity) ha hn (fun i => tsum_nonneg fun j => h' j i) h'
    (fun j i => mul_le_of_le_one_right (h j) (min_le_left _ _))
    (fun j i => mul_le_mul_of_nonneg_left (min_le_right _ _) (h j)) (fun _ => le_rfl)
lemma envelope_bdd (H: KernelBound h C) (hp: 1≤p) (ha: Spectrum χ p z a)
    (s:Steps) (n:ℕ) (hr: reaction s n≤R) (hv: strain s n≤V) (i:ℕ) :
    DB ⊤ (decomp (run s n z) χ i) (envelope C R V a i) := by
  have hu := decomp_series h (series_run s ha.series n)
    (ha.sum.mul_left (Real.exp (reaction s n)))
    (fun j => run_bound s le_top (ha.size j) n) i
  have hc := decomp_cont h hp (run_bound s hp ha.lp.bound n).lp i
  let b := fun j => (2*C^2*Real.exp R)*a j*window V (Nat.dist j i)
  have hn (j:ℕ): 0≤(2*C^2*Real.exp R)*a j := mul_nonneg (by positivity) (ha.nn j)
  have hs: Summable b := .of_nonneg_of_le
    (fun j => mul_nonneg (hn j) (window_nonneg _ _))
    (fun j => mul_le_of_le_one_right (hn j) (min_le_left _ _))
    (ha.sum.mul_left (2*C^2*Real.exp R))
  have he (j:ℕ): DB ⊤ (decomp (run s n (decomp z χ j)) χ i) (b j) := by
    apply (off_diag H hp ha.lp (ha.size j) s n i).mono
    have hw: window (strain s n) (Nat.dist j i)≤window V (Nat.dist j i) :=
      min_le_min_left _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by positivity))
    have hK := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (by positivity: 0≤2*C^2))
      (ha.nn j)
    exact mul_le_mul hK hw (window_nonneg _ _) (hn j)
  exact ⟨bound_by_series hc.1 hu.1 hs (fun j => (he j).1),
    bound_by_series hc.2 hu.2 hs (fun j => (he j).2)⟩
end
section
variable {a: ℕ → ℝ} {R τ A B:ℝ}
lemma discrete_growth {X: ℕ → ℝ} {N:ℕ} {b:ℝ} (hx: X 0 = 0)
    (hn: ∀ n, 0≤X n) (h: ∀ n<N, X (n+1)≤X n + b*(1+X n)) :
    1 + X N≤Real.exp (N*b) := by
  induction N with
  | zero => simp [hx]
  | succ n ih =>
    have hi := ih fun k hk => h k (by omega)
    rw [Nat.cast_succ,add_mul,one_mul]
    calc
      _≤(1+b)*(1+X n) := by linarith [h n (by omega)]
      _≤Real.exp b*Real.exp (n*b) :=
        mul_le_mul ((add_comm _ _).le.trans (Real.add_one_le_exp _)) hi
          (add_nonneg zero_le_one (hn n)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,add_comm b]
lemma strain_estimate (ha: Summable a) (han: ∀ j, 0≤a j)
    (hτ: 0≤τ) (hA: 0≤A) (hB: 0≤B) (s:Steps) (N:ℕ)
    (hc: ∀ n<N, (s n).cost≤τ*(A + B * ∑' i, envelope C R (strain s n) a i)) :
    1 + strain s N ≤
      Real.exp (N*(τ*(A + B*(6*(2*C^2*Real.exp R)*(∑' j, a j))))) := by
  refine discrete_growth (X := strain s) (by simp [strain]) (strain_pos s) ?_
  intro n hn
  rw [strain_succ,mul_assoc τ]
  apply add_le_add le_rfl
  refine (hc n hn).trans (mul_le_mul_of_nonneg_left ?_ hτ)
  have he := (envelope_sum ha han (strain_pos s n) C R).2
  have hs := strain_pos s n
  have hm: 0 ≤ ∑' j, a j := tsum_nonneg han
  have h1: (4*strain s n+6)*(2*C^2*Real.exp R)*(∑' j, a j) ≤
      6*(2*C^2*Real.exp R)*(∑' j, a j)*(1+strain s n) := by
    rw [mul_right_comm (6*_), mul_right_comm 6]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)) hm
  rw [add_mul A,mul_assoc B]
  exact add_le_add (le_mul_of_one_le_right hA (le_add_of_nonneg_right hs))
    (mul_le_mul_of_nonneg_left (he.trans h1) hB)
end
end
end
section
open FourierTransform SchwartzMap
lemma lift_D (v:Plane) (a:Test) :
    liftS (D v a) = LineDeriv.lineDerivOp v (liftS a) := by
  ext1 x
  rw [SchwartzMap.lineDerivOp_apply,
    ((liftS a).differentiable x).lineDeriv_eq_fderiv]
  have h: HasFDerivAt (liftS a: Plane → ℂ)
      (Complex.ofRealCLM.comp (fderiv ℝ a x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (a.differentiable x).hasFDerivAt
  rw [h.fderiv]
  rfl
lemma fourier_D (v:Plane) (a:Test) (ξ:Plane) :
    𝓕 (liftS (D v a)) ξ =
      (2*Real.pi*Complex.I)*(⟪ξ,v⟫_ℝ:ℂ)*𝓕 (liftS a) ξ := by
  have ht: Function.HasTemperateGrowth (fun x => ⟪x,v⟫_ℝ) :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [lift_D,SchwartzMap.fourier_lineDerivOp_eq]
  simp [ht,Complex.real_smul,mul_assoc]
def lapS (a:Test) := D (e 0) (D (e 0) a) + D (e 1) (D (e 1) a)
lemma lift_add (a b:Test): liftS (a+b) = liftS a + liftS b := by
  ext1 x
  exact Complex.ofReal_add _ _
lemma fourier_lapS (a:Test) (ξ:Plane) :
    𝓕 (liftS (lapS a)) ξ =
      ((-(2*Real.pi)^2 * ‖ξ‖^2:ℝ):ℂ)*𝓕 (liftS a) ξ := by
  rw [lapS,lift_add, FourierTransform.fourier_add]
  simp only [add_apply,fourier_D,e,EuclideanSpace.inner_single_right,
    one_mul,starRingEnd_apply,star_trivial,EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  push_cast
  linear_combination (4*(Real.pi:ℂ)^2*((ξ 0:ℂ)^2+(ξ 1:ℂ)^2)*𝓕 (liftS a) ξ) *
    Complex.I_sq
end
section
variable {χ:SF}
def negSq (x:Plane) := -(2*Real.pi)^2 * ‖x‖^2
def invSymbol (χ:SF) := ann χ/negSq
lemma ann_near (h: IsCutoff χ) {x:Plane} (hx: ‖x‖ ≤ 1/4): ann χ x = 0 := by
  rw [ann,Pi.sub_apply,dil,dil,cut_one h,cut_one h,sub_self]
  · rw [dil_norm _ (by norm_num)]; linarith
  · rw [dil_norm _ (by norm_num)]; linarith
lemma negSq_ne {x:Plane} (hx: x≠0): negSq x≠0 :=
  mul_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
lemma inv_smooth (h: IsCutoff χ): ContDiff ℝ ∞ (invSymbol χ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx: x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:Plane) (by norm_num: (0:ℝ)<1/4)] with y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    simp only [invSymbol,Pi.div_apply,ann_near h hy.le,zero_div]
  exact (ann_smooth h).contDiffAt.div
    (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt) (negSq_ne hx)
lemma inv_comp (h: IsCutoff χ): HasCompactSupport (invSymbol χ) := by
  rw [invSymbol,div_eq_mul_inv]
  exact (ann_comp h).mul_right
def invT (h: IsCutoff χ) := (inv_comp h).toSchwartzMap (inv_smooth h)
lemma inv_even (h: IsCutoff χ) (x:Plane): invT h (-x) = invT h x := by
  change invSymbol χ (-x) = invSymbol χ x
  simp only [invSymbol,Pi.div_apply,ann_even h,negSq,norm_neg]
lemma inv_mul (h: IsCutoff χ) (x:Plane): negSq x*invT h x = annT h x := by
  change negSq x*(ann χ x/negSq x) = ann χ x
  by_cases hx: x = 0
  · subst x; rw [ann_near h (by norm_num),zero_div,mul_zero]
  exact mul_div_cancel₀ _ (negSq_ne hx)
end
section
open FourierTransform SchwartzMap
section
lemma test_eq {a b:Test} (h: 𝓕 (liftS a) = 𝓕 (liftS b)): a = b := by
  have h' := congrArg (fun u: CTest => 𝓕⁻ u) h
  simp only [fourierInv_fourier_eq] at h'
  ext1 x
  exact Complex.ofReal_injective (congrArg (fun u: CTest => u x) h')
lemma D_comm (a:Test) (v w:Plane): D v (D w a) = D w (D v a) := by
  apply test_eq
  ext1 ξ
  simp only [fourier_D]
  ring
lemma f_KS {a:Test} (ha: ∀ x, a (-x) = a x): 𝓕 (liftS (KS a)) = liftS a := by
  rw [liftS_KS ha,fourier_fourierInv_eq]
variable {χ:SF}
def Q (h: IsCutoff χ) := KS (invT h)
lemma lap_Q (h: IsCutoff χ): lapS (Q h) = KS (annT h) := by
  apply test_eq
  ext1 ξ
  have ha: ∀ x, annT h (-x) = annT h x := ann_even h
  rw [fourier_lapS,Q,f_KS (inv_even h),f_KS ha]
  change (negSq ξ:ℂ)*(invT h ξ:ℂ) = (annT h ξ:ℂ)
  rw [← Complex.ofReal_mul, inv_mul]
end
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
def dilT {r:ℝ} (hr: 0<r) (a:Test) (ha: HasCompactSupport (a:SF)) :=
  (dil_compact ha hr).toSchwartzMap (dil_smooth (a.smooth ⊤) r)
def bandR (χ:SF) (r:ℝ) (f:SF) := applyMultiplier (dil r (shell χ)) f
def lowR (χ:SF) (r:ℝ) {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f: Plane → E) := applyMultiplier (dil r χ) f
lemma bandR_op (h: IsCutoff χ) (hr: 0<r) (f:SF) :
    bandR χ r f = op r (KS (shellT h)) f := by
  rw [← kernel_schwartz,← apply_op hr]; rfl
lemma lowR_op (h: IsCutoff χ) (hr: 0<r)
    {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f: Plane → E) :
    lowR χ r f = op r (KS (cutT h)) f := by
  rw [← kernel_schwartz,← apply_op hr]; rfl
lemma bandR_mem (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p) :
    MemLp (bandR χ r f) p := by
  rw [bandR_op h hr]
  exact op_lp hr (KS (shellT h)).integrable hp hf
lemma bandR_ann (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p) :
    op r (KS (annT h)) (bandR χ r f) = bandR χ r f := by
  rw [← kernel_schwartz,← apply_op hr]
  let A := dilT hr (annT h) (ann_comp h)
  let B := dilT hr (shellT h) (shell_compact h)
  exact apply_nested hp hf (A := A) (B := B) (C := B)
    (dil_even (ann_even h) _) (dil_even (shell_even h) _) (dil_even (shell_even h) _)
    (fun _ => ann_shell h _)
lemma bandR_diff (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p) :
    bandR χ r f = lowR χ r f - lowR χ (r/2) f := by
  have he: dil r (shell χ) = dil r χ - dil (r/2) χ := by
    ext ξ
    simp only [dil,shell,Pi.sub_apply,smul_smul]
    rw [inv_div,div_eq_mul_inv]
  rw [bandR,he]
  exact apply_sub_symbol hp hf (dilT hr (cutT h) (cut_compact h))
    (dilT (by positivity: 0<r/2) (cutT h) (cut_compact h))
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {r:ℝ} {f: Plane → E}
section
lemma op_add_sym (hr: 0<r) (a b:Test) (hp: 1≤p) (hf: MemLp f p) :
    op r (a+b:Test) f = op r a f + op r b f := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  funext x
  have hi (d:Test): Integrable (fun y => d y • f (x-r⁻¹ • y)) :=
    memLp_one_iff_integrable.mp ((zoom_mem hr hf x).smul (d.memLp p.conjExponent volume))
  simp only [op_zoom hr,add_apply,Pi.add_apply,add_smul,integral_add (hi a) (hi b)]
lemma op_sub (hr: 0<r) (a:Test) (hp: 1≤p) {g: Plane → E}
    (hf: MemLp f p) (hg: MemLp g p) :
    op r a (f-g) = op r a f - op r a g := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  exact cv_sub (sk_lp hr (a.memLp p.conjExponent volume)) hf hg
variable [CompleteSpace E]
lemma op_C1 (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p) :
    ContDiff ℝ 1 (op r a f) := by
  rw [op_cv hr]
  have hl: ContDiff ℝ 1 (fun x: Plane => r • x) := by fun_prop
  exact (cv_C1 a hp (shrink_mem hr hf)).comp hl
lemma op_d_fun (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p) (v:Plane) :
    df v (op r a f) = r • op r (D v a) f := funext (op_d hr a hp hf v)
omit [CompleteSpace E] in
lemma df_smul {v:Plane} (hc: ContDiff ℝ 1 f) (c:ℝ) :
    df v (c • f) = c • df v f := by
  ext x
  rw [df,fderiv_const_smul (hc.differentiable one_ne_zero x)]
  rfl
end
end
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
def vectorize (f g:SF): VF := fun x => f x • e 0 + g x • e 1
lemma vec_zero (f g:SF): component (vectorize f g) 0 = f := by
  ext; simp [component,vectorize,e]
lemma vec_one (f g:SF): component (vectorize f g) 1 = g := by
  ext; simp [component,vectorize,e]
lemma vec_C1 (hf: ContDiff ℝ 1 f) (hg: ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (vectorize f g) :=
  (hf.smul contDiff_const).add (hg.smul contDiff_const)
lemma div_iff {u:VF} (hc: ContDiff ℝ 1 u) :
    IsDivergenceFree u ↔ df (e 0) (component u 0) + df (e 1) (component u 1) = 0 := by
  rw [IsDivergenceFree,funext_iff]
  simp only [Pi.add_apply,component_d hc,Pi.zero_apply,Fin.sum_univ_two]
  rfl
lemma curl_eq {u:VF} (hc: ContDiff ℝ 1 u) :
    curl u = df (e 0) (component u 1) - df (e 1) (component u 0) := by
  funext x
  rw [Pi.sub_apply,component_d hc,component_d hc]
  rfl
def streamD (h: IsCutoff χ) (r:ℝ) (i:Fin 2) (g:SF) :=
  r⁻¹ • op r (D (e i) (Q h)) g
def bs (h: IsCutoff χ) (r:ℝ) (f:SF) :=
  let b := bandR χ r f
  vectorize (-(streamD h r 1 b)) (streamD h r 0 b)
lemma stream_C1 (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p) (i:Fin 2) :
    ContDiff ℝ 1 (streamD h r i f) :=
  contDiff_const.smul (op_C1 hr (D (e i) (Q h)) hp hf)
lemma bs_C1 (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p) :
    ContDiff ℝ 1 (bs h r f) :=
  vec_C1 (stream_C1 h hr hp (bandR_mem h hr hp hf) 1).neg
    (stream_C1 h hr hp (bandR_mem h hr hp hf) 0)
lemma df_stream (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p)
    (v:Plane) (i:Fin 2) :
    df v (streamD h r i f) = op r (D v (D (e i) (Q h))) f := by
  rw [streamD,df_smul (op_C1 hr _ hp hf),op_d_fun hr _ hp hf,inv_smul_smul₀ hr.ne']
lemma df_neg (v:Plane) (g:SF): df v (-g) = - df v g := by
  ext x
  simp only [df,fderiv_neg,neg_apply,Pi.neg_apply]
lemma bs_sol (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p) :
    IsDivergenceFree (bs h r f) := by
  have hm := bandR_mem h hr hp hf
  rw [div_iff (bs_C1 h hr hp hf)]
  simp only [bs,vec_zero,vec_one,df_neg,df_stream h hr hp hm]
  rw [D_comm,neg_add_cancel]
lemma bs_curl (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p) :
    curl (bs h r f) = bandR χ r f := by
  have hm := bandR_mem h hr hp hf
  rw [curl_eq (bs_C1 h hr hp hf)]
  simp only [bs,vec_zero,vec_one,df_neg,df_stream h hr hp hm,sub_neg_eq_add]
  rw [← op_add_sym hr _ _ hp hm]
  change op r (lapS (Q h)) (bandR χ r f) = _
  rw [lap_Q,bandR_ann h hr hp hf]
lemma bs_sub (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f p) (hg: MemLp g p) :
    bs h r (f-g) = bs h r f - bs h r g := by
  have hm := bandR_mem h hr hp hf
  have hn := bandR_mem h hr hp hg
  have he: bandR χ r (f-g) = bandR χ r f - bandR χ r g := by
    simp only [bandR_op h hr,op_sub hr _ hp hf hg]
  simp only [bs,he,streamD,op_sub hr _ hp hm hn,smul_sub]
  funext x
  simp only [vectorize,Pi.neg_apply,Pi.sub_apply,neg_sub,sub_smul,neg_smul]
  abel
section
variable {u:VF}
lemma df_bdd {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g: Plane → E}
    (hc: ContDiff ℝ 1 g) (hd: ∀ x, ‖fderiv ℝ g x‖ ≤ M) (v:Plane) :
    Bound ⊤ (df v g) (M*‖v‖) := by
  refine bound_top (df_cont hc v).aestronglyMeasurable
    (mul_nonneg ((norm_nonneg _).trans (hd 0)) (norm_nonneg _)) ?_
  filter_upwards with x
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
lemma lowR_C1 (h: IsCutoff χ) (hr: 0<r) (hu: MemLp u ⊤) :
    ContDiff ℝ 1 (lowR χ r u) := by
  rw [lowR_op h hr]
  exact op_C1 hr _ le_top hu
lemma part (h: IsCutoff χ) (hr: 0<r) (hu: MemLp u ⊤)
    (hc: ContDiff ℝ 1 u) (hd: ∀ x, ‖fderiv ℝ u x‖ ≤ M) (v:Plane) (i:Fin 2) :
    component (df v (lowR χ r u)) i = lowR χ r (component (df v u) i) := by
  have hi := sk_i hr ((KS (cutT h)).integrable (μ := volume))
  rw [lowR_op h hr,lowR_op h hr,op,op,df_cv hi hc hu hd]
  exact (cv_map (memLp_one_iff_integrable.mpr hi) (df_bdd hc hd v).mem (EuclideanSpace.proj i)).symm
lemma sol_low (h: IsCutoff χ) (hr: 0<r) (hu: MemLp u ⊤)
    (hc: ContDiff ℝ 1 u) (hd: ∀ x, ‖fderiv ℝ u x‖ ≤ M) (hs: IsDivergenceFree u) :
    IsDivergenceFree (lowR χ r u) := by
  intro x
  rw [Fin.sum_univ_two]
  change component (df (e 0) (lowR χ r u)) 0 x + component (df (e 1) (lowR χ r u)) 1 x = 0
  rw [part h hr hu hc hd,part h hr hu hc hd]
  have he: component (df (e 0) u) 0 = -component (df (e 1) u) 1 := by
    funext y
    have hs' := hs y
    rw [Fin.sum_univ_two] at hs'
    exact eq_neg_of_add_eq_zero_left hs'
  simp only [he,lowR,applyMultiplier,Pi.neg_apply,smul_neg,integral_neg,neg_add_cancel]
lemma curl_low (h: IsCutoff χ) (hr: 0<r) (hu: MemLp u ⊤)
    (hc: ContDiff ℝ 1 u) (hd: ∀ x, ‖fderiv ℝ u x‖ ≤ M) :
    curl (lowR χ r u) = lowR χ r (curl u) := by
  change component (df (e 0) (lowR χ r u)) 1 - component (df (e 1) (lowR χ r u)) 0 = _
  rw [part h hr hu hc hd,part h hr hu hc hd]
  have hm (v:Plane) (i:Fin 2): MemLp (component (df v u) i) ⊤ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (df_bdd hc hd v).mem
  simp only [lowR_op h hr]
  exact (op_sub hr _ le_top (hm (e 0) 1) (hm (e 1) 0)).symm
end
section
variable {u v:VF}
lemma sol_add (hu: ContDiff ℝ 1 u) (hv: ContDiff ℝ 1 v) (hs: IsDivergenceFree u)
    (ht: IsDivergenceFree v): IsDivergenceFree (u+v) := by
  intro x
  rw [fderiv_add (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)]
  simp only [add_apply,PiLp.add_apply,Finset.sum_add_distrib,hs x,ht x,zero_add]
lemma curl_add (hu: ContDiff ℝ 1 u) (hv: ContDiff ℝ 1 v) :
    curl (u+v) = curl u + curl v := by
  funext x
  simp only [curl,fderiv_add (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x),
    add_apply,PiLp.add_apply,Pi.add_apply]
  ring
def tiny (j:ℕ) := (scale j)⁻¹
lemma tiny_pos (j:ℕ): 0<tiny j := inv_pos.mpr (scale_pos j)
lemma tiny_succ (j:ℕ): tiny (j+1) = tiny j/2 := by
  simp only [tiny,scale_succ,mul_inv,div_eq_inv_mul]
lemma scale_half (j:ℕ): scale (j+1)/2 = scale j := by rw [scale_succ]; ring
def staticBS (h: IsCutoff χ) (N:ℕ) (f:SF) :=
  ∑ j ∈ Finset.range N, (bs h (tiny j) f + bs h (scale (j+1)) f)
lemma static_info (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (N:ℕ) :
    ContDiff ℝ 1 (staticBS h N f) ∧ IsDivergenceFree (staticBS h N f) ∧
    curl (staticBS h N f) = lowR χ (scale N) f - lowR χ (tiny N) f := by
  induction N with
  | zero =>
    have he: scale 0 = tiny 0 := by simp [scale,tiny]
    simp only [staticBS, Finset.range_zero, Finset.sum_empty,he,sub_self]
    refine ⟨contDiff_const,fun x => ?_,?_⟩
    · simp
    · funext x; simp [curl]
  | succ n ih =>
    have hl := bs_C1 h (tiny_pos n) hp hf
    have hh := bs_C1 h (scale_pos (n+1)) hp hf
    have hs := sol_add hl hh (bs_sol h (tiny_pos n) hp hf) (bs_sol h (scale_pos _) hp hf)
    have he: staticBS h (n+1) f =
        staticBS h n f + (bs h (tiny n) f + bs h (scale (n+1)) f) :=
      Finset.sum_range_succ _ _
    rw [he]
    refine ⟨ih.1.add (hl.add hh), sol_add ih.1 (hl.add hh) ih.2.1 hs, ?_⟩
    rw [curl_add (v := bs h (tiny n) f + bs h (scale (n+1)) f) ih.1 (hl.add hh),curl_add hl hh,ih.2.2,bs_curl h (tiny_pos n) hp hf,
      bs_curl h (scale_pos _) hp hf,bandR_diff h (tiny_pos n) hp hf,
      bandR_diff h (scale_pos _) hp hf,tiny_succ,scale_half]
    abel
end
def velocity (h: IsCutoff χ) (N:ℕ) (u₀:VF) (w:SF) :=
  lowR χ (scale N) u₀ + staticBS h N (w-curl u₀)
lemma velocity_info (h: IsCutoff χ) {u:VF} (hu: MemLp u ⊤) (hc: ContDiff ℝ 1 u)
    (hd: ∀ x, ‖fderiv ℝ u x‖ ≤ M) (hs: IsDivergenceFree u)
    (hw₀: MemLp (curl u) ⊤) (hw: MemLp f ⊤) (N:ℕ) :
    ContDiff ℝ 1 (velocity h N u f) ∧ IsDivergenceFree (velocity h N u f) ∧
    curl (velocity h N u f) =
      lowR χ (scale N) f - lowR χ (tiny N) (f-curl u) := by
  have ha := lowR_C1 h (scale_pos N) hu
  obtain ⟨hb,hb',he⟩ := static_info h le_top (hw.sub hw₀) N
  refine ⟨ha.add hb,sol_add ha hb (sol_low h (scale_pos N) hu hc hd hs) hb',?_⟩
  rw [velocity,curl_add ha hb,curl_low h (scale_pos N) hu hc hd,he]
  have ht: lowR χ (scale N) (f-curl u) = lowR χ (scale N) f - lowR χ (scale N) (curl u) := by
    simp only [lowR_op h (scale_pos N),op_sub (scale_pos N) _ le_top hw hw₀]
  rw [ht]
  abel
lemma basis_norm (i:Fin 2): ‖e i‖ = 1 := by simp [e]
lemma plane_expand (x:Plane): x 0 • e 0 + x 1 • e 1 = x := by
  ext i
  fin_cases i <;> simp [e]
lemma plane_norm (x:Plane): ‖x‖ ≤ ‖x 0‖ + ‖x 1‖ := by
  have h := norm_add_le (x 0 • e 0) (x 1 • e 1)
  rwa [plane_expand, norm_smul,norm_smul,basis_norm,basis_norm,mul_one,mul_one] at h
lemma plane_d_norm {u:VF} (hc: ContDiff ℝ 1 u) (x:Plane) :
    ‖fderiv ℝ u x‖ ≤ ‖fderiv ℝ (component u 0) x‖ + ‖fderiv ℝ (component u 1) x‖ := by
  apply (fderiv ℝ u x).opNorm_le_bound (by positivity)
  intro v
  rw [add_mul]
  apply (plane_norm _).trans
  have hb (i:Fin 2) :
      ‖fderiv ℝ u x v i‖ ≤ ‖fderiv ℝ (component u i) x‖ * ‖v‖ := by
    change ‖df v u x i‖ ≤ _
    rw [← component_d hc]
    exact ContinuousLinearMap.le_opNorm _ _
  exact add_le_add (hb 0) (hb 1)
lemma stream_grad (h: IsCutoff χ) (hr: 0<r) (hf: Bound ⊤ f M) (hc: Continuous f)
    (i:Fin 2) (x:Plane) :
    ‖fderiv ℝ (streamD h r i f) x‖ ≤ dmass (D (e i) (Q h))*M := by
  have hd := op_grad_bound hr (D (e i) (Q h)) le_top hf.mem (hf.at_of_cont hc) x
  rw [streamD,fderiv_const_smul ((op_C1 hr _ le_top hf.mem).differentiable one_ne_zero x),
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
  exact (inv_mul_le_iff₀ hr).mpr hd
section
variable {N:ℝ}
lemma Bound.axis (hf: Bound p f M) (i:Fin 2): Bound p (fun x => f x • e i) M := by
  refine bound_of_en (hf.mem.1.smul aestronglyMeasurable_const) hf.nn
    ((eLpNorm_mono_ae ?_).trans hf.en)
  filter_upwards with x
  simp only [norm_smul,basis_norm,mul_one,le_refl]
lemma Bound.vec (hf: Bound p f M) (hg: Bound p g N) (hp: 1≤p) :
    Bound p (vectorize f g) (M+N) :=
  (hf.axis 0).add (hg.axis 1) hp
lemma Bound.neg (hf: Bound p f M): Bound p (-f) M := by
  refine ⟨hf.mem.neg,?_⟩
  rw [lpNorm_neg]; exact hf.le
def bsMass (h: IsCutoff χ) := mass (D (e 1) (Q h)) + mass (D (e 0) (Q h))
def bsGrad (h: IsCutoff χ) := dmass (D (e 1) (Q h)) + dmass (D (e 0) (Q h))
lemma bsMass_nn (h: IsCutoff χ): 0≤bsMass h := add_nonneg (mass_nn _) (mass_nn _)
lemma bsGrad_nn (h: IsCutoff χ): 0≤bsGrad h := add_nonneg (dmass_nn _) (dmass_nn _)
lemma bs_lp (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hb: Bound p (bandR χ r f) M) :
    Bound p (bs h r f) (r⁻¹*(bsMass h*M)) := by
  have hi (i:Fin 2): Bound p (streamD h r i (bandR χ r f))
      (r⁻¹*(mass (D (e i) (Q h))*M)) := by
    have hi := ((b1 (D (e i) (Q h)).integrable).op hr hp hb).smul r⁻¹
    rw [abs_of_pos (inv_pos.mpr hr)] at hi
    exact hi
  rw [bsMass,add_mul,mul_add]
  exact (hi 1).neg.vec (hi 0) hp
lemma bs_grad (h: IsCutoff χ) (hr: 0<r) (hf: MemLp f ⊤)
    (hb: Bound ⊤ (bandR χ r f) M) (x:Plane) :
    ‖fderiv ℝ (bs h r f) x‖ ≤ bsGrad h*M := by
  have hc: Continuous (bandR χ r f) := by
    rw [bandR_op h hr]; exact (op_C1 hr _ le_top hf).continuous
  refine (plane_d_norm (bs_C1 h hr le_top hf) x).trans ?_
  simp only [bs,vec_zero,vec_one,fderiv_neg,norm_neg,bsGrad,add_mul]
  exact add_le_add (stream_grad h hr hb hc 1 x) (stream_grad h hr hb hc 0 x)
end
lemma op_point (hr: 0<r) (a:Test) (hp: 1≤p) (hf: Bound p f M) (x:Plane) :
    ‖op r a f x‖ ≤ lpNorm a p.conjExponent volume*(r ^ order p*M) := by
  have := ENNReal.HolderConjugate.conjExponent hp
  have := ENNReal.HolderConjugate.symm (p := p) (q := p.conjExponent)
  have hq := a.memLp p.conjExponent (volume: Measure Plane)
  have h: ‖op r a f x‖ₑ≤ENNReal.ofReal
      (lpNorm a p.conjExponent volume*(r ^ order p*M)) := by
    rw [op_zoom hr,ENNReal.ofReal_mul lpNorm_nonneg, ofReal_lpNorm hq,
      ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [← eLpNorm_one_eq_lintegral_enorm]
    apply (eLpNorm_smul_le_mul_eLpNorm (r := 1) (q := p) (p := p.conjExponent)
      (zoom_mem hr hf.mem x).1 hq.1).trans
    rw [zoom_norm hr hf.mem]
    exact mul_le_mul_right (mul_le_mul_right hf.en _) _
  have hn := mul_nonneg (lpNorm_nonneg (f := (a:SF)) (p := p.conjExponent) (μ := volume))
    (mul_nonneg (Real.rpow_nonneg hr.le (order p)) hf.nn)
  simpa only [toReal_enorm,ENNReal.toReal_ofReal hn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
def bandC (h: IsCutoff χ) (p:ℝ≥0∞) := lpNorm (KS (shellT h)) p.conjExponent volume
lemma band_bdd (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: Bound p f M) :
    Bound ⊤ (bandR χ r f) (bandC h p*(r ^ order p*M)) := by
  rw [bandR_op h hr]
  exact bound_top (op_C1 hr _ hp hf.mem).continuous.aestronglyMeasurable
    (mul_nonneg lpNorm_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) hf.nn))
    (Eventually.of_forall (op_point hr _ hp hf))
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma low_grad (h: IsCutoff χ) (hr: 0<r) {u: Plane → E} (hu: MemLp u ⊤)
    (hc: ContDiff ℝ 1 u) (hd: ∀ x, ‖fderiv ℝ u x‖ ≤ M) (x:Plane) :
    ‖fderiv ℝ (lowR χ r u) x‖ ≤ mass (KS (cutT h))*M := by
  rw [lowR_op h hr]
  have hi := sk_i hr ((KS (cutT h)).integrable (μ := volume))
  apply (fderiv ℝ _ x).opNorm_le_bound (mul_nonneg (mass_nn _) ((norm_nonneg _).trans (hd x)))
  intro v
  have hb := (b1 (KS (cutT h)).integrable).op hr le_top (df_bdd hc hd v)
  have he: df v (op r (KS (cutT h)) u) = op r (KS (cutT h)) (df v u) :=
    df_cv hi hc hu hd v
  rw [← he] at hb
  rw [mul_assoc]
  exact hb.at_of_cont (df_cont (op_C1 hr _ le_top hu) v) x
lemma order_pos (hp: 1≤p) (ht: p ≠ ⊤): 0<order p :=
  mul_pos (by norm_num) (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ht)
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne'))
lemma tiny_eq (j:ℕ): tiny j = (1/2:ℝ)^j := by simp [tiny,scale,inv_pow]
lemma tiny_sum: Summable tiny := by
  simp_rw [show tiny = fun j => (1/2:ℝ)^j from funext tiny_eq]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
lemma tiny_pow {s:ℝ} (hs: 0<s): Summable fun j => tiny j ^ s := by
  have he (j:ℕ): tiny j ^ s = ((1/2:ℝ)^s)^j := by
    rw [tiny_eq,← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  simp_rw [he]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hs)
end
def geom (p:ℝ≥0∞) := ∑' i, tiny i ^ order p
lemma geom_nn (p:ℝ≥0∞): 0≤geom p :=
  tsum_nonneg fun i => Real.rpow_nonneg (tiny_pos i).le _
def lowCoeff (h: IsCutoff χ) (p:ℝ≥0∞) := bsGrad h*(bandC h p*geom p)
lemma bandC_nn (h: IsCutoff χ) (p:ℝ≥0∞): 0≤bandC h p := lpNorm_nonneg
lemma lowCoeff_nn (h: IsCutoff χ) (p:ℝ≥0∞): 0≤lowCoeff h p :=
  mul_nonneg (bsGrad_nn h) (mul_nonneg (bandC_nn h p) (geom_nn p))
lemma static_grad (h: IsCutoff χ) (hp: 1≤p) (ht: p ≠ ⊤) (hf: Bound p f M)
    (htop: MemLp f ⊤) {a: ℕ → ℝ} (ha: Summable a)
    (hb: ∀ i, Bound ⊤ (block χ f i) (a i)) (N:ℕ) (x:Plane) :
    ‖fderiv ℝ (staticBS h N f) x‖ ≤ lowCoeff h p*M + bsGrad h * ∑' i, a i := by
  have hl := fun i => bs_C1 h (tiny_pos i) le_top htop
  have hh := fun i => bs_C1 h (scale_pos (i+1)) le_top htop
  have hn (i:ℕ) := (hb i).nn
  have hs (i:ℕ): 0≤tiny i ^ order p := Real.rpow_nonneg (tiny_pos _).le _
  rw [staticBS, fderiv_sum (A := fun i => bs h (tiny i) f + bs h (scale (i+1)) f) (fun i _ => ((hl i).add (hh i)).differentiable one_ne_zero x)]
  apply (norm_sum_le _ _).trans
  have hle (i:ℕ): ‖fderiv ℝ (bs h (tiny i) f + bs h (scale (i+1)) f) x‖ ≤
      (bsGrad h*bandC h p*M)*tiny i ^ order p + bsGrad h*a (i+1) := by
    rw [fderiv_add ((hl i).differentiable one_ne_zero x) ((hh i).differentiable one_ne_zero x)]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · refine (bs_grad h (tiny_pos i) htop (band_bdd h (tiny_pos i) hp hf) x).trans ?_
      exact le_of_eq (by ring)
    · exact bs_grad h (scale_pos (i+1)) htop (hb (i+1)) x
  refine (Finset.sum_le_sum fun i _ => hle i).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  apply add_le_add
  · have he: lowCoeff h p*M = bsGrad h*bandC h p*M*geom p := by
      unfold lowCoeff; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left ((tiny_pow (order_pos hp ht)).sum_le_tsum _
      (fun i _ => hs i)) (mul_nonneg (mul_nonneg (bsGrad_nn _) (bandC_nn _ _)) hf.nn)
  · apply mul_le_mul_of_nonneg_left _ (bsGrad_nn _)
    have ht' := (summable_nat_add_iff 1).mpr ha
    apply (ht'.sum_le_tsum _ fun i _ => hn (i+1)).trans
    conv_rhs => rw [ha.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (hn 0)
lemma half_ftc (hc: ContDiff ℝ 1 f) (x v:Plane) (h:ℝ) :
    f (x+h • v) - f x = h*face ((h/2) • v) (df v f) (x+(h/2) • v) := by
  have hh := center_ftc hc (x+(h/2) • v) v (h/2)
  rw [add_sub_cancel_right,add_assoc,← add_smul,add_halves,
    show 2*(h/2)=h by ring,smul_eq_mul] at hh
  exact hh
lemma central_second (hc: ContDiff ℝ 1 f) (x v:Plane) (h:ℝ)
    (hd: ContDiff ℝ 1 (df v f)) :
    f (x+h • v) + f (x-h • v) - 2*f x =
      h^2*face ((h/2) • v) (face ((h/2) • v) (df v (df v f))) x := by
  have h1 := half_ftc hc x v h
  have h2 := half_ftc hc (x-h • v) v h
  have h3 := face_ftc hd x ((h/2) • v) v (h/2)
  rw [sub_add_cancel, show x - h • v + (h/2) • v = x - (h/2) • v by
    rw [show h • v = (h/2) • v + (h/2) • v by rw [← add_smul,add_halves]]
    abel] at h2
  rw [smul_eq_mul,show 2*(h/2) = h by ring] at h3
  linear_combination h1 - h2 + h*h3
lemma central_le (hc: ContDiff ℝ 1 f) (x v:Plane) {h:ℝ} (hh: 0≤h)
    (hb: ∀ y, ‖df v f y‖ ≤ M) :
    ‖f (x+h • v) - f (x-h • v)‖ ≤ 2*h*M := by
  rw [center_ftc hc,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (face_bound hb _ _) (by positivity)
lemma central_second_le (hc: ContDiff ℝ 1 f) (x v:Plane) (h:ℝ)
    (hd: ContDiff ℝ 1 (df v f)) (hb: ∀ y, ‖df v (df v f) y‖ ≤ M) :
    ‖f (x+h • v) + f (x-h • v) - 2*f x‖ ≤ h^2*M := by
  rw [central_second hc x v h hd,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (face_bound (face_bound hb _) _ _) (sq_nonneg _)
lemma op_shift (r:ℝ) (a f:SF) (d:Plane) :
    op r a (shift d f) = shift d (op r a f) := (shift_cv _ _ _).symm
lemma op_smul (r:ℝ) (a f:SF) (c:ℝ): op r a (c • f) = c • op r a f := by
  ext x
  simp only [op,cv, Pi.smul_apply,smul_comm (sk r a _),integral_smul]
lemma op_add (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p) (hg: MemLp g p) :
    op r a (f+g) = op r a f + op r a g := by
  have he: f+g = f-(-1:ℝ) • g := by simp
  rw [he,op_sub hr _ hp hf (hg.const_smul _),op_smul]
  simp
def farDiff (d:Plane) (f:SF) := shift d f - shift (-d) f
def twoMean (d:Plane) (f:SF) := shift d f + shift (-d) f
lemma far_mem (d:Plane) (hf: MemLp f p): MemLp (farDiff d f) p :=
  (shift_mem hf _).sub (shift_mem hf _)
lemma two_mem (d:Plane) (hf: MemLp f p): MemLp (twoMean d f) p :=
  (shift_mem hf _).add (shift_mem hf _)
lemma diff_decomp (h:ℝ) (f:SF): (diffusion h).act f =
    (1/4:ℝ) • (twoMean (offset h 0) f + twoMean (offset h 1) f) := by
  ext x
  simp only [Walk.act,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,
    diffusion,stepD,if_true,Bool.false_eq_true,if_false,twoMean,Pi.add_apply,shift,Pi.smul_apply,smul_eq_mul]
  ring
lemma op_heat_comm (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p) (d:ℝ) :
    op r a ((diffusion d).act f) = (diffusion d).act (op r a f) := by
  rw [diff_decomp,diff_decomp,op_smul,op_add hr _ hp (two_mem _ hf) (two_mem _ hf)]
  simp only [twoMean,op_add hr a hp (shift_mem hf _) (shift_mem hf _),op_shift]
end
section
variable {h τ M L:ℝ} {V: Fin 2 → SF}
def advDiff (h:ℝ) (V: Fin 2 → SF) (f:SF) :=
  farDiff (offset h 0) (V 0*f) + farDiff (offset h 1) (V 1*f)
lemma adv_rev (hd: Drift h M L V) (hc: CFL h τ M) (f:SF) :
    (advection hd hc).rev.act f = (diffusion h).act f - (τ/(2*h)) • advDiff h V f := by
  ext x
  simp only [Walk.act,Walk.rev,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,
    advection,diffusion,stepW,stepD,if_true,Bool.false_eq_true,if_false,
    advDiff,farDiff,shift,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    sub_neg_eq_add,← sub_eq_add_neg]
  ring
lemma Drift.vm {p:ℝ≥0∞} {f:SF} (hd: Drift h M L V) (hf: Bound p f τ)
    (i:Fin 2): Bound p (V i*f) (M*τ) :=
  (bound_top (hd.cont i).aestronglyMeasurable ((norm_nonneg _).trans (hd.mag i 0))
    (Eventually.of_forall (hd.mag i))).mul hf
lemma adv_mem {p:ℝ≥0∞} {f:SF} (hd: Drift h M L V) (hf: MemLp f p) :
    MemLp (advDiff h V f) p :=
  (far_mem _ (hd.vm (tight hf) 0).mem).add (far_mem _ (hd.vm (tight hf) 1).mem)
lemma op_adv {r:ℝ} (hr: 0<r) (a:Test) {p:ℝ≥0∞} {f:SF} (hp: 1≤p)
    (hf: MemLp f p) (hd: Drift h M L V) (hc: CFL h τ M) :
    op r a ((advection hd hc).rev.act f) =
      (diffusion h).act (op r a f) - (τ/(2*h)) •
        (farDiff (offset h 0) (op r a (V 0*f)) + farDiff (offset h 1) (op r a (V 1*f))) := by
  rw [adv_rev hd hc,op_sub hr a hp ((diffusion h).act_mem hf)
    ((adv_mem hd hf).const_smul _),op_heat_comm hr a hp hf,op_smul,advDiff]
  have hm := fun i => (hd.vm (tight hf) i).mem
  rw [op_add hr a hp (far_mem _ (hm 0)) (far_mem _ (hm 1))]
  simp only [farDiff,op_sub hr a hp (shift_mem (hm _) _) (shift_mem (hm _) _),op_shift]
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
def coeff1 (a:Test) (p:ℝ≥0∞) (i:Fin 2) :=
  lpNorm (D (e i) a) p.conjExponent volume
def coeff2 (a:Test) (p:ℝ≥0∞) (i:Fin 2) :=
  lpNorm (D (e i) (D (e i) a)) p.conjExponent volume
def firstC (a:Test) (p:ℝ≥0∞) := coeff1 a p 0 + coeff1 a p 1
def secondC (a:Test) (p:ℝ≥0∞) := (coeff2 a p 0 + coeff2 a p 1)/4
lemma first_nn (a:Test) (p:ℝ≥0∞): 0≤firstC a p := add_nonneg lpNorm_nonneg lpNorm_nonneg
lemma second_nn (a:Test) (p:ℝ≥0∞): 0≤secondC a p :=
  div_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) (by norm_num)
lemma first_point (hr: 0<r) (a:Test) (hp: 1≤p) (hf: Bound p f M)
    (i:Fin 2) (x:Plane) :
    ‖df (e i) (op r a f) x‖ ≤ r*(coeff1 a p i*(r ^ order p*M)) := by
  rw [op_d_fun hr a hp hf.mem,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (op_point hr _ hp hf x) hr.le
lemma second_point (hr: 0<r) (a:Test) (hp: 1≤p) (hf: Bound p f M)
    (i:Fin 2) (x:Plane) :
    ‖df (e i) (df (e i) (op r a f)) x‖ ≤ r^2*(coeff2 a p i*(r ^ order p*M)) := by
  rw [op_d_fun hr a hp hf.mem,df_smul (op_C1 hr _ hp hf.mem),Pi.smul_apply,
    norm_smul,Real.norm_of_nonneg hr.le,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (first_point hr _ hp hf i x) hr.le
lemma op_df_C1 (hr: 0<r) (a:Test) (hp: 1≤p) (hf: MemLp f p) (v:Plane) :
    ContDiff ℝ 1 (df v (op r a f)) := by
  rw [op_d_fun hr a hp hf]
  exact contDiff_const.smul (op_C1 hr _ hp hf)
lemma heat_inc (hr: 0<r) (a:Test) (hp: 1≤p) (hf: Bound p f M)
    (d:ℝ) (x:Plane) :
    ‖op r a ((diffusion d).act f) x - op r a f x‖ ≤
      d^2*r^2*secondC a p*(r ^ order p*M) := by
  rw [op_heat_comm hr a hp hf.mem,diff_formula,Fin.sum_univ_two,norm_mul,
    Real.norm_of_nonneg (by norm_num: (0:ℝ)≤1/4)]
  have hb (i:Fin 2) := central_second_le (op_C1 hr a hp hf.mem) x (e i) d
    (op_df_C1 hr a hp hf.mem (e i)) (second_point hr a hp hf i)
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hb 0) (hb 1))) (by norm_num: (0:ℝ)≤1/4)).trans ?_
  rw [secondC]
  exact le_of_eq (by ring)
lemma far_le (hr: 0<r) (a:Test) (hp: 1≤p) (hf: Bound p f M)
    {h:ℝ} (hh: 0≤h) (i:Fin 2) (x:Plane) :
    ‖farDiff (offset h i) (op r a f) x‖ ≤
      2*h*(r*(coeff1 a p i*(r ^ order p*M))) := by
  simp only [farDiff,shift,Pi.sub_apply,offset,← sub_eq_add_neg]
  exact central_le (op_C1 hr a hp hf.mem) x (e i) hh (first_point hr _ hp hf i)
lemma drift_inc (hr: 0<r) (a:Test) (hp: 1≤p) (hf: Bound p f M)
    {h τ U L:ℝ} {V: Fin 2 → SF} (hd: Drift h U L V) (hc: CFL h τ U) (x:Plane) :
    ‖op r a ((advection hd hc).rev.act f) x - op r a f x‖ ≤
      (h^2*r^2*secondC a p + τ*U*r*firstC a p)*(r ^ order p*M) := by
  rw [op_adv hr a hp hf.mem hd hc,Pi.sub_apply,sub_right_comm,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← op_heat_comm hr a hp hf.mem h]; exact heat_inc hr a hp hf h x
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc.ratio,Pi.add_apply]
  have hb (i:Fin 2) := far_le hr a hp (hd.vm hf i) hc.pos.le i x
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hb 0) (hb 1))) hc.ratio).trans ?_
  rw [firstC]
  have := hc.pos
  exact le_of_eq (by field_simp)
end
section
structure Mesh where
  h:ℝ
  τ:ℝ
  κ:ℝ
  b:ℝ
  hpos: 0<h
  tpos: 0<τ
  visc: 0<κ
  react: 0≤b
  ratio: h^2≤τ

def speed (v:VF) := lpNorm v ⊤ volume
def lip (v:VF) := lpNorm (fderiv ℝ v) ⊤ volume
lemma speed_nn (v:VF): 0≤speed v := lpNorm_nonneg
lemma lip_nn (v:VF): 0≤lip v := lpNorm_nonneg
namespace Mesh
variable (g:Mesh)
def width := Real.sqrt (4*g.κ*g.τ)
lemma width_sq: g.width^2 = 4*g.κ*g.τ := Real.sq_sqrt
  (mul_nonneg (mul_nonneg (by norm_num) g.visc.le) g.tpos.le)
def usable (v:VF) := Drift g.h (speed v) (lip v) (faceFlux g.h v) ∧ CFL g.h g.τ (speed v)
open scoped Classical in
def field (v:VF): Fin 2 → SF := if g.usable v then faceFlux g.h v else 0
open scoped Classical in
def cap (v:VF) := if g.usable v then speed v else 0
lemma cap_le (v:VF): g.cap v≤speed v := by
  unfold cap; split; exact le_rfl; exact speed_nn _
lemma drift (v:VF): Drift g.h (g.cap v) (lip v) (g.field v) := by
  unfold cap field
  split
  · next h => exact h.1
  · exact ⟨fun _ => continuous_zero, fun _ _ => by simp,
      fun i x z => by simpa using mul_nonneg (lip_nn v) (norm_nonneg z),
      fun x => by simp⟩
lemma cfl (v:VF): CFL g.h g.τ (g.cap v) := by
  unfold cap
  split
  · next h => exact h.2
  · exact ⟨g.hpos,g.tpos.le,by norm_num⟩
def step (v:VF): Step where
  P := (advection (g.drift v) (g.cfl v)).rev
  H := diffusion g.width
  rate := g.τ*g.b
  cost := 2*g.τ*lip v
  rate_nn := mul_nonneg g.tpos.le g.react
  cost_nn := mul_nonneg (mul_nonneg (by norm_num) g.tpos.le) (lip_nn v)
  move := (advection_cost (g.drift v) (g.cfl v) (lip_nn v)).rev
  flat := diffusion_cost _
end Mesh
end
section
structure Datum where
  χ:SF
  cut: IsCutoff χ
  p:ℝ≥0∞
  q:ℝ≥0∞
  hp: 1<p
  hq: 1<q
  fin: q ≠ ⊤
  κ:ℝ
  b:ℝ
  hk: 0<κ
  hb: 0≤b
  u:VF
  z:Duo
  uc: ContDiff ℝ 1 u
  us: IsDivergenceFree u
  um: MemBesov χ p (1+order p) u
  zc: DC z
  zm: MemBesov χ p (order p) z.1 ∧ MemBesov χ p (order p) z.2
  zl: DL q z
  init: spin z = curl u
namespace Datum
variable (d:Datum)
def K₀ := (kernel_bound d.cut).choose
lemma kern: KernelBound d.cut d.K₀ := (kernel_bound d.cut).choose_spec
def amps := amplitudes d.χ d.p d.z
lemma spec: Spectrum d.χ d.p d.z d.amps := spectrum d.cut d.hp.le d.zc d.zm.1 d.zm.2
lemma ztop: DL ⊤ d.z := ⟨embed_top d.cut d.hp.le le_rfl d.zm.1,
  embed_top d.cut d.hp.le le_rfl d.zm.2⟩
lemma utop: MemLp d.u ⊤ := embed_top d.cut d.hp.le (by linarith) d.um
def grad₀ := ∑' j, slope d.cut d.p d.u j
lemma grad_bound (x:Plane): ‖fderiv ℝ d.u x‖ ≤ d.grad₀ :=
  velocity_grad_bound d.cut d.hp.le d.um d.uc.continuous x
lemma grad_nn: 0≤d.grad₀ := (norm_nonneg _).trans (d.grad_bound 0)
lemma curl_top: MemLp (curl d.u) ⊤ := by
  rw [← d.init]
  exact d.ztop.1.sub d.ztop.2
lemma curl_q: MemLp (curl d.u) d.q := by
  rw [← d.init]
  exact d.zl.1.sub d.zl.2
end Datum
def meshSize (N:ℕ) := ((N:ℝ)+1)⁻¹
lemma mesh_pos (N:ℕ): 0<meshSize N := by unfold meshSize; positivity
lemma mesh_le (N:ℕ): meshSize N≤1 := inv_le_one_of_one_le₀ (by simp)
lemma mesh_lim: Tendsto meshSize atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
def grid (N:ℕ): Mesh where
  h := meshSize N ^ 2
  τ := meshSize N ^ 3
  κ := d.κ
  b := d.b
  hpos := pow_pos (mesh_pos N) _
  tpos := pow_pos (mesh_pos N) _
  visc := d.hk
  react := d.hb
  ratio := by rw [← pow_mul]; exact pow_le_pow_of_le_one (mesh_pos N).le (mesh_le N) (by decide)
def time (N n:ℕ) := n*(d.grid N).τ
lemma time_mono (N:ℕ): Monotone (d.time N) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (d.grid N).tpos.le
def Z (N:ℕ): ℕ → Duo
  | 0 => d.z
  | n+1 => ((d.grid N).step (velocity d.cut N d.u (spin (Z N n)))).push (Z N n)
def W (N n:ℕ) := spin (d.Z N n)
def U (N n:ℕ) := velocity d.cut N d.u (d.W N n)
def path (N:ℕ): Steps := fun n => (d.grid N).step (d.U N n)
lemma z_succ (N n:ℕ): d.Z N (n+1) = (d.path N n).push (d.Z N n) := by rw [Z]; rfl
lemma z_run (N n:ℕ): d.Z N n = run (d.path N) n d.z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [d.z_succ,ih]; rfl
lemma rate_eq (N n:ℕ): reaction (d.path N) n = 2*d.b*d.time N n := by
  simp only [reaction,path, Mesh.step, grid,Finset.sum_const,Finset.card_range,nsmul_eq_mul,time]
  ring
def growth (T:ℝ) := Real.exp (2*d.b*T)
lemma z_bound (hp: 1≤p) (hz: DB p d.z M) (ht: d.time N n≤T) :
    DB p (d.Z N n) (d.growth T*M) := by
  rw [z_run]
  apply (run_bound _ hp hz n).mono
  rw [rate_eq]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) d.hb))) hz.nn
lemma z_lp (hp: 1≤p) (hz: DL p d.z) (N n:ℕ): DL p (d.Z N n) :=
  (d.z_bound hp hz.bound (N := N) (n := n) le_rfl).lp
lemma z_cont (N n:ℕ): DC (d.Z N n) := by
  rw [z_run]; exact run_cont _ d.zc n
lemma wlp (hp: 1≤p) (hz: DL p d.z) (N n:ℕ): MemLp (d.W N n) p :=
  ((d.z_lp hp hz N n).bound.spin hp).mem
lemma state_velocity (N n:ℕ) :
    ContDiff ℝ 1 (d.U N n) ∧ IsDivergenceFree (d.U N n) ∧
    curl (d.U N n) = lowR d.χ (scale N) (d.W N n) -
      lowR d.χ (tiny N) (d.W N n - curl d.u) :=
  velocity_info d.cut d.utop d.uc d.grad_bound d.us d.curl_top (d.wlp le_top d.ztop N n) N
def size (p:ℝ≥0∞) := lpNorm d.z.1 p volume + lpNorm d.z.2 p volume
def budget (p:ℝ≥0∞) (T:ℝ) := d.growth T*d.size p
lemma size_nn (p:ℝ≥0∞): 0≤d.size p := add_nonneg lpNorm_nonneg lpNorm_nonneg
lemma budget_nn (p:ℝ≥0∞) (T:ℝ): 0≤d.budget p T :=
  mul_nonneg (Real.exp_pos _).le (d.size_nn _)
lemma budget_Z (hp: 1≤p) (hz: DL p d.z) (ht: d.time N n≤T) :
    DB p (d.Z N n) (d.budget p T) := d.z_bound hp hz.bound ht
def wSize (p:ℝ≥0∞) (T:ℝ) := 2*d.budget p T + 2*d.size p
lemma w_bound (hp: 1≤p) (hz: DL p d.z) (ht: d.time N n≤T) :
    Bound p (d.W N n - curl d.u) (d.wSize p T) := by
  rw [← d.init]
  exact ((d.budget_Z hp hz ht).spin hp).sub (hz.bound.spin hp) hp
def env (T V:ℝ) := envelope d.K₀ (2*d.b*T) V d.amps
lemma env_sum {V:ℝ} (hV: 0≤V) (T:ℝ): Summable (d.env T V) :=
  (envelope_sum d.spec.sum d.spec.nn hV _ _).1
lemma env_bound (ht: d.time N n≤T) {V:ℝ} (hv: strain (d.path N) n≤V) (i:ℕ) :
    DB ⊤ (decomp (d.Z N n) d.χ i) (d.env T V i) := by
  rw [d.z_run]
  refine envelope_bdd d.kern d.hp.le d.spec (d.path N) n ?_ hv i
  rw [d.rate_eq]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) d.hb)
lemma env_diff (ht: d.time N n≤T) {V:ℝ} (hv: strain (d.path N) n≤V) (i:ℕ) :
    Bound ⊤ (block d.χ (d.W N n - curl d.u) i) (2*d.env T V i + 2*d.amps i) := by
  have hz := d.z_lp le_top d.ztop N n
  rw [block_sub d.cut le_top (d.wlp le_top d.ztop N n) d.curl_top,
    W,spin,block_sub d.cut le_top hz.1 hz.2,← d.init,spin,
    block_sub d.cut le_top d.ztop.1 d.ztop.2]
  exact ((d.env_bound ht hv i).spin le_top).sub ((d.spec.size i).spin le_top) le_top
def fixedGrad (T:ℝ) := mass (KS (cutT d.cut))*d.grad₀ +
  lowCoeff d.cut d.q*d.wSize d.q T + 2*bsGrad d.cut*(∑' j, d.amps j)
def movingGrad := 2*bsGrad d.cut
def gradEnv (T V:ℝ) := d.fixedGrad T + d.movingGrad*(∑' j, d.env T V j)
lemma fixed_nn (T:ℝ): 0≤d.fixedGrad T := by
  have hw: 0≤d.wSize d.q T := by
    unfold wSize
    have := d.budget_nn d.q T
    have := d.size_nn d.q
    positivity
  exact add_nonneg (add_nonneg (mul_nonneg (mass_nn _) d.grad_nn)
    (mul_nonneg (lowCoeff_nn _ _) hw))
    (mul_nonneg (mul_nonneg (by norm_num) (bsGrad_nn _)) (tsum_nonneg d.spec.nn))
lemma moving_nn: 0≤d.movingGrad := mul_nonneg (by norm_num) (bsGrad_nn _)
lemma U_grad (ht: d.time N n≤T) {V:ℝ} (hv: strain (d.path N) n≤V) (x:Plane) :
    ‖fderiv ℝ (d.U N n) x‖ ≤ d.gradEnv T V := by
  have htop := (d.w_bound le_top d.ztop ht).mem
  have hq := d.w_bound d.hq.le d.zl ht
  have he := d.env_sum ((strain_pos _ _).trans hv) T
  have he' := he.mul_left 2
  have ha := d.spec.sum.mul_left 2
  have hb := static_grad d.cut d.hq.le d.fin hq htop (he'.add ha) (d.env_diff ht hv) N x
  have hu := lowR_C1 d.cut (scale_pos N) d.utop
  have hs := (static_info d.cut le_top htop N).1
  rw [U,velocity,fderiv_add (hu.differentiable one_ne_zero x) (hs.differentiable one_ne_zero x)]
  refine (norm_add_le _ _).trans ((add_le_add
    (low_grad d.cut (scale_pos N) d.utop d.uc d.grad_bound x) hb).trans ?_)
  rw [he'.tsum_add ha,tsum_mul_left,tsum_mul_left]
  unfold gradEnv fixedGrad movingGrad
  exact le_of_eq (by ring)
lemma DU_bound (ht: d.time N n≤T) {V:ℝ} (hv: strain (d.path N) n≤V) :
    Bound ⊤ (fderiv ℝ (d.U N n)) (d.gradEnv T V) :=
  bound_top ((d.state_velocity N n).1.continuous_fderiv one_ne_zero).aestronglyMeasurable
    ((norm_nonneg _).trans (d.U_grad ht hv 0)) (Eventually.of_forall (d.U_grad ht hv))
def strainRate (T:ℝ) := 2*d.fixedGrad T +
  2*d.movingGrad*(6*(2*d.K₀^2*Real.exp (2*d.b*T))*(∑' j, d.amps j))
def strainCap (T:ℝ) := Real.exp (T*d.strainRate T)
lemma rate_nn (T:ℝ): 0≤d.strainRate T := by
  have h₁ := d.fixed_nn T
  have h₂ := d.moving_nn
  have h₃: 0 ≤ ∑' j, d.amps j := tsum_nonneg d.spec.nn
  unfold strainRate
  positivity
lemma strain_bound (ht: d.time N n≤T) :
    strain (d.path N) n≤d.strainCap T := by
  have h (k:ℕ) (hk: k<n): (d.path N k).cost≤(d.grid N).τ *
      (2*d.fixedGrad T + 2*d.movingGrad * ∑' i, d.env T (strain (d.path N) k) i) := by
    have hv: lip (d.U N k)≤d.gradEnv T (strain (d.path N) k) :=
      (d.DU_bound ((d.time_mono N hk.le).trans ht) le_rfl).le
    change 2*(d.grid N).τ*lip (d.U N k)≤_
    refine (mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) (d.grid N).tpos.le)).trans ?_
    unfold gradEnv
    exact le_of_eq (by ring)
  have hh := strain_estimate (C := d.K₀) (R := 2*d.b*T) d.spec.sum d.spec.nn
    (d.grid N).tpos.le (mul_nonneg (by norm_num) (d.fixed_nn T))
    (mul_nonneg (by norm_num) d.moving_nn) (d.path N) n h
  refine (le_add_of_nonneg_left zero_le_one).trans (hh.trans (Real.exp_le_exp.mpr ?_))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (d.rate_nn T)
def gradCap (T:ℝ) := d.gradEnv T (d.strainCap T)
def dominant (T:ℝ) := d.env T (d.strainCap T)
lemma dominant_sum (T:ℝ): Summable (d.dominant T) := d.env_sum (Real.exp_pos _).le _
lemma uniform_env (ht: d.time N n≤T) (i:ℕ) :
    DB ⊤ (decomp (d.Z N n) d.χ i) (d.dominant T i) :=
  d.env_bound ht (d.strain_bound ht) i
lemma uniform_grad (ht: d.time N n≤T) :
    Bound ⊤ (fderiv ℝ (d.U N n)) (d.gradCap T) := d.DU_bound ht (d.strain_bound ht)
lemma uniform_grad_pt (ht: d.time N n≤T) (x:Plane) :
    ‖fderiv ℝ (d.U N n) x‖ ≤ d.gradCap T := d.U_grad ht (d.strain_bound ht) x
end
end Datum
namespace Mesh
section
variable (g:Mesh) {r M:ℝ} {f:SF} {p:ℝ≥0∞} {z:Duo}
def jump (a:Test) (p:ℝ≥0∞) (r U:ℝ) :=
  (2+4*g.κ)*r^2*secondC a p + 2*U*r*firstC a p
lemma spin_inc (hr: 0<r) (a:Test) (hp: 1≤p) (hz: DB p z M) (v:VF) (x:Plane) :
    ‖op r a (spin ((g.step v).push z)) x - op r a (spin z) x‖ ≤
      g.τ*g.jump a p r (speed v)*(r ^ order p*M) := by
  have hP := (g.step v).P.contract hp hz.2
  have hW := hz.spin hp
  have h₁ := drift_inc hr a hp hW (g.drift v) (g.cfl v) x
  have h₂ := heat_inc hr a hp hP g.width x
  rw [width_sq] at h₂
  let s := g.step v
  have hi := s.P.act_mem hW.mem
  have hj := s.H.act_mem hP.mem
  rw [Step.spin_push,op_add hr a hp hi (hP.mem.sub hj),op_sub hr a hp hP.mem hj,
    Pi.add_apply,Pi.sub_apply,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  rw [norm_sub_rev (op r a ((g.step v).P.act z.2) x)]
  refine (add_le_add h₁ h₂).trans ?_
  have ht := g.tpos
  have hκ := g.visc
  have hm := hz.nn
  have ha := first_nn a p
  have hb := second_nn a p
  have e1: g.h^2*r^2*secondC a p + g.τ*g.cap v*r*firstC a p ≤
      g.τ*r^2*secondC a p + g.τ*speed v*r*firstC a p :=
    add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.ratio
      (sq_nonneg _)) hb) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (g.cap_le v) ht.le) hr.le) ha)
  refine (add_le_add_left (mul_le_mul_of_nonneg_right e1
    (by positivity: 0≤r ^ order p*(2*M))) _).trans ?_
  unfold jump
  exact le_of_eq (by ring)
end
end Mesh
section
variable {E:Type} [NormedAddCommGroup E] {M:ℝ} {u: Plane → E}
lemma bound_unif (hu: Continuous u) (h: ∀ x, ‖u x‖ ≤ M): Bound ⊤ u M :=
  bound_top hu.aestronglyMeasurable ((norm_nonneg _).trans (h 0)) (Eventually.of_forall h)
def diffCoeff (κ:ℝ) (a:Test) (p:ℝ≥0∞) :=
  (2+4*κ)*secondC a p + 2*firstC a p
lemma diffCoeff_nn {κ:ℝ} (hk: 0<κ) (a:Test) (p:ℝ≥0∞) :
    0≤diffCoeff κ a p :=
  add_nonneg (mul_nonneg (by positivity) (second_nn a p)) (mul_nonneg (by norm_num) (first_nn a p))
lemma Mesh.jump_low (g:Mesh) (a:Test) (p:ℝ≥0∞) {r:ℝ} (hr: 0<r) (hr': r≤1)
    (v:VF): g.jump a p r (speed v)≤r*(1+speed v)*diffCoeff g.κ a p := by
  have hn := speed_nn v
  have hk := g.visc
  have h₁: r^2≤r*(1+speed v) :=
    (show r^2≤r by nlinarith).trans (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right hn))
  have h₂: speed v*r≤r*(1+speed v) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le
  unfold Mesh.jump diffCoeff
  rw [mul_add (r*_)]
  apply add_le_add
  · rw [mul_comm (2+4*g.κ) (r^2),mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by positivity) (second_nn _ _))
  · nlinarith only [mul_le_mul_of_nonneg_right h₂ (first_nn a p)]
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
def jumpC (T:ℝ) := diffCoeff d.κ (KS (shellT d.cut)) d.q*d.budget d.q T
lemma jumpC_nn (T:ℝ): 0≤d.jumpC T :=
  mul_nonneg (diffCoeff_nn d.hk _ _) (d.budget_nn _ _)
lemma w_next (N n:ℕ) :
    d.W N (n+1) = spin (((d.grid N).step (d.U N n)).push (d.Z N n)) := by
  rw [W,z_succ]; rfl
lemma small_inc {r:ℝ} (hr: 0<r) (hr': r≤1) (ht: d.time N n≤T) :
    Bound ⊤ (bandR d.χ r (d.W N (n+1) - d.W N n))
      (r*((d.grid N).τ*d.jumpC T*(1+speed (d.U N n))*r ^ order d.q)) := by
  have hm := d.wlp d.hq.le d.zl N
  let a := KS (shellT d.cut)
  rw [bandR_op d.cut hr,op_sub hr a d.hq.le (hm (n+1)) (hm n)]
  apply bound_unif ((op_C1 hr a d.hq.le (hm (n+1))).continuous.sub
    (op_C1 hr a d.hq.le (hm n)).continuous)
  intro x
  rw [Pi.sub_apply,d.w_next]
  refine ((d.grid N).spin_inc hr a d.hq.le (d.budget_Z d.hq.le d.zl ht) (d.U N n) x).trans ?_
  have hv := (d.grid N).jump_low a d.q hr hr' (d.U N n)
  have hn := mul_nonneg (Real.rpow_nonneg hr.le (order d.q)) (d.budget_nn d.q T)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (d.grid N).tpos.le) hn).trans ?_
  change (d.grid N).τ*(r*(1+speed (d.U N n))*diffCoeff d.κ a d.q) *
    (r ^ order d.q*d.budget d.q T)≤_
  unfold jumpC a
  exact le_of_eq (by ring)
lemma bs_inc {r:ℝ} (hr: 0<r) (hr': r≤1) (ht: d.time N n≤T) :
    Bound ⊤ (bs d.cut r (d.W N (n+1)) - bs d.cut r (d.W N n))
      ((d.grid N).τ*(bsMass d.cut*d.jumpC T)*(1+speed (d.U N n))*r ^ order d.q) := by
  rw [← bs_sub d.cut hr d.hq.le (d.wlp d.hq.le d.zl N _) (d.wlp d.hq.le d.zl N _)]
  exact (bs_lp d.cut hr le_top (d.small_inc hr hr' ht)).mono (le_of_eq (by field_simp))
def slow (N n:ℕ) := ∑ i ∈ Finset.range N, bs d.cut (tiny i) (d.W N n - curl d.u)
def fast (N n:ℕ) := ∑ i ∈ Finset.range N, bs d.cut (scale (i+1)) (d.W N n - curl d.u)
lemma u_split (N n:ℕ): d.U N n =
    lowR d.χ (scale N) d.u + d.fast N n + d.slow N n := by
  rw [U,velocity,staticBS,Finset.sum_add_distrib,add_assoc,add_comm (d.fast N n)]
  rfl
lemma tiny_le (i:ℕ): tiny i≤1 := inv_le_one_of_one_le₀ (scale_ge i)
lemma slow_zero (N:ℕ): d.slow N 0 = 0 := by
  have hz: ∀ r, bs d.cut r 0 = 0 := by
    intro r
    funext x
    simp [bs,streamD,bandR,applyMultiplier,op,cv,vectorize]
  have he: d.W N 0 = curl d.u := d.init
  simp [slow,he,hz]
def slowC (T:ℝ) := bsMass d.cut*d.jumpC T*geom d.q
lemma slowC_nn (T:ℝ): 0≤d.slowC T :=
  mul_nonneg (mul_nonneg (bsMass_nn _) (d.jumpC_nn _)) (geom_nn _)
lemma slow_inc (ht: d.time N n≤T) :
    Bound ⊤ (d.slow N (n+1) - d.slow N n)
      ((d.grid N).τ*d.slowC T*(1+speed (d.U N n))) := by
  have he (i:ℕ) :
      bs d.cut (tiny i) (d.W N (n+1) - curl d.u) - bs d.cut (tiny i) (d.W N n - curl d.u) =
      bs d.cut (tiny i) (d.W N (n+1)) - bs d.cut (tiny i) (d.W N n) := by
    rw [bs_sub d.cut (tiny_pos i) d.hq.le (d.wlp d.hq.le d.zl N _) d.curl_q,
      bs_sub d.cut (tiny_pos i) d.hq.le (d.wlp d.hq.le d.zl N _) d.curl_q,
      sub_sub_sub_cancel_right]
  rw [slow,slow,← Finset.sum_sub_distrib]
  simp_rw [he]
  apply (Bound.sum le_top (fun i _ => d.bs_inc (tiny_pos i) (tiny_le i) ht)).mono
  rw [← Finset.mul_sum]
  have hg := (tiny_pow (order_pos d.hq.le d.fin)).sum_le_tsum (Finset.range N)
    fun i _ => Real.rpow_nonneg (tiny_pos i).le _
  have hn := mul_nonneg (mul_nonneg (d.grid N).tpos.le
    (mul_nonneg (bsMass_nn d.cut) (d.jumpC_nn T))) (add_nonneg zero_le_one (speed_nn (d.U N n)))
  refine (mul_le_mul_of_nonneg_left hg hn).trans ?_
  unfold slowC geom
  exact le_of_eq (by ring)
def fastC (T:ℝ) := bsMass d.cut*(mass (KS (shellT d.cut))*d.wSize ⊤ T)
def baseC (T:ℝ) := mass (KS (cutT d.cut))*speed d.u + (∑' i, tiny (i+1))*d.fastC T
lemma wSize_nn (p:ℝ≥0∞) (T:ℝ): 0≤d.wSize p T :=
  add_nonneg (mul_nonneg (by norm_num) (d.budget_nn _ _)) (mul_nonneg (by norm_num) (d.size_nn _))
lemma fastC_nn (T:ℝ): 0≤d.fastC T :=
  mul_nonneg (bsMass_nn d.cut) (mul_nonneg (mass_nn _) (d.wSize_nn _ _))
lemma base_nn (T:ℝ): 0≤d.baseC T :=
  add_nonneg (mul_nonneg (mass_nn _) (speed_nn _))
    (mul_nonneg (tsum_nonneg fun _ => (tiny_pos _).le) (d.fastC_nn _))
lemma fast_bound (ht: d.time N n≤T) :
    Bound ⊤ (d.fast N n) ((∑' i, tiny (i+1))*d.fastC T) := by
  have hi (i:ℕ): Bound ⊤ (bs d.cut (scale (i+1)) (d.W N n - curl d.u))
      (tiny (i+1)*d.fastC T) := by
    apply bs_lp d.cut (scale_pos _) le_top
    rw [bandR_op d.cut (scale_pos _)]
    exact (b1 (KS (shellT d.cut)).integrable).op (scale_pos _) le_top
      (d.w_bound le_top d.ztop ht)
  apply (Bound.sum le_top (fun i _ => hi i)).mono
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (((summable_nat_add_iff 1).mpr tiny_sum).sum_le_tsum _
    (fun i _ => (tiny_pos _).le)) (d.fastC_nn _)
lemma add_slow (ht: d.time N n≤T) (hb: Bound ⊤ (d.slow N n) M) :
    Bound ⊤ (d.U N n) (d.baseC T + M) := by
  rw [u_split,lowR_op d.cut (scale_pos N)]
  exact (((b1 (KS (cutT d.cut)).integrable).op (scale_pos _) le_top
    (tight d.utop)).add (d.fast_bound ht) le_top).add hb le_top
def slowCap (N n:ℕ) (T:ℝ) :=
  (1+d.baseC T)*(Real.exp (d.time N n*d.slowC T)-1)
def speedCap (T:ℝ) := (1+d.baseC T)*Real.exp (T*d.slowC T)
lemma time_succ (N n:ℕ): d.time N (n+1) = d.time N n + (d.grid N).τ := by
  simp [time,add_mul]
lemma slow_bound (ht: d.time N n≤T) :
    Bound ⊤ (d.slow N n) (d.slowCap N n T) := by
  induction n with
  | zero =>
    rw [slow_zero]
    refine ⟨MemLp.zero, ?_⟩
    simp [slowCap,time]
  | succ n ih =>
    have ht' := (d.time_mono N (Nat.le_succ n)).trans ht
    have hs := ih ht'
    have hb: speed (d.U N n)≤d.baseC T + d.slowCap N n T := (d.add_slow ht' hs).le
    have he := (d.slow_inc ht').add hs le_top
    rw [sub_add_cancel] at he
    apply he.mono
    have htau := mul_nonneg (d.grid N).tpos.le (d.slowC_nn T)
    refine (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hb 1) htau) _).trans ?_
    unfold slowCap
    rw [time_succ,add_mul (d.time N n),Real.exp_add]
    have hi := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp ((d.grid N).τ*d.slowC T))
      (mul_nonneg (add_nonneg zero_le_one (d.base_nn T)) (Real.exp_pos (d.time N n*d.slowC T)).le)
    linarith only [hi]
lemma uniform_speed (ht: d.time N n≤T): Bound ⊤ (d.U N n) (d.speedCap T) := by
  apply (d.add_slow ht (d.slow_bound ht)).mono
  have hi := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (d.slowC_nn T)))
    (add_nonneg zero_le_one (d.base_nn T))
  unfold speedCap slowCap
  linarith only [hi]
lemma uniform_speed_pt (ht: d.time N n≤T) (x:Plane) :
    ‖d.U N n x‖ ≤ d.speedCap T :=
  (d.uniform_speed ht).at_of_cont (d.state_velocity N n).1.continuous x
lemma speedCap_nn (T:ℝ): 0≤d.speedCap T :=
  mul_nonneg (add_nonneg zero_le_one (d.base_nn _)) (Real.exp_pos _).le
lemma grid_ratio (N:ℕ): (d.grid N).τ/(2*(d.grid N).h) = meshSize N/2 := by
  change meshSize N ^ 3/(2*meshSize N ^ 2) = _
  have := mesh_pos N
  field_simp
lemma usable_of_small (ht: d.time N n≤T)
    (hsmall: meshSize N/2*d.speedCap T≤1/4) :
    (d.grid N).usable (d.U N n) := by
  have hu := d.state_velocity N n
  have hb: ∀ x, ‖d.U N n x‖ ≤ speed (d.U N n) :=
    (tight (d.uniform_speed ht).mem).at_of_cont hu.1.continuous
  have hl: ∀ x, ‖fderiv ℝ (d.U N n) x‖ ≤ lip (d.U N n) :=
    (tight (d.uniform_grad ht).mem).at_of_cont (hu.1.continuous_fderiv one_ne_zero)
  refine ⟨faceDrift hu.1 hu.2.1 hb hl _, (d.grid N).hpos,(d.grid N).tpos.le,?_⟩
  rw [grid_ratio]
  exact (mul_le_mul_of_nonneg_left (d.uniform_speed ht).le
    (div_nonneg (mesh_pos N).le (by norm_num))).trans hsmall
theorem cfl_eventually (T:ℝ) :
    ∀ᶠ N in atTop, ∀ n, d.time N n≤T →
      (d.grid N).field (d.U N n) = faceFlux (d.grid N).h (d.U N n) := by
  have hlim: Tendsto (fun N => meshSize N/2*d.speedCap T) atTop (𝓝 0) := by
    simpa using (mesh_lim.div_const 2).mul_const (d.speedCap T)
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1/4))] with N hN
  intro n ht
  exact if_pos (d.usable_of_small ht (le_of_lt hN))
def stepC (T r:ℝ) (a:Test) :=
  ((1+4*d.κ)*r^2*secondC a ⊤ + d.speedCap T*r*firstC a ⊤ +
    2*d.b*lpNorm a (⊤:ℝ≥0∞).conjExponent volume)*(r ^ order ⊤ * d.budget ⊤ T)
lemma one_jump {r:ℝ} (hr: 0<r) (a:Test) (ht: d.time N n≤T) (x:Plane) :
    let F := fun k => (op r a (d.Z N k).1 x,op r a (d.Z N k).2 x)
    ‖F (n+1)-F n‖ ≤ (d.grid N).τ*d.stepC T r a := by
  let g := d.grid N
  let v := d.U N n
  let s := g.step v
  let z := d.Z N n
  let B := d.budget ⊤ T
  let R := r ^ order ⊤ * B
  have hz: DB ⊤ z B := d.budget_Z le_top d.ztop ht
  have hR: 0≤R := mul_nonneg (Real.rpow_nonneg hr.le _) hz.nn
  have hb: s.rate = g.τ*d.b := rfl
  have hreact: ‖op r a (s.rate • spin z) x‖ ≤
      g.τ*(2*d.b*lpNorm a (⊤:ℝ≥0∞).conjExponent volume)*R := by
    rw [op_smul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg s.rate_nn]
    refine (mul_le_mul_of_nonneg_left (op_point hr a le_top (hz.spin le_top) x) s.rate_nn).trans ?_
    rw [hb]
    unfold R
    exact le_of_eq (by ring)
  have hd {f:SF} (hf: Bound ⊤ f B) :
      ‖op r a (s.P.act f) x - op r a f x‖ ≤
      (g.τ*r^2*secondC a ⊤ + g.τ*d.speedCap T*r*firstC a ⊤)*R := by
    refine (drift_inc hr a le_top hf (g.drift v) (g.cfl v) x).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g.ratio (sq_nonneg _)) (second_nn _ _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((g.cap_le v).trans (d.uniform_speed ht).le) g.tpos.le) hr.le) (first_nn _ _))) hR
  have hh := heat_inc hr a le_top (s.P.contract le_top hz.2) g.width x
  rw [g.width_sq] at hh
  have ha := ((hz.spin le_top).smul s.rate).mem
  have hp := s.P.act_mem hz.2.mem
  have he: d.Z N (n+1) = s.push z := d.z_succ N n
  dsimp only
  rw [he,Prod.norm_def]
  change max ‖op r a (s.P.act z.1 + s.rate • spin z) x - op r a z.1 x‖
    ‖op r a (s.H.act (s.P.act z.2) + s.rate • spin z) x - op r a z.2 x‖ ≤ g.τ*_
  rw [op_add hr a le_top (s.P.act_mem hz.1.mem) ha,op_add hr a le_top (s.H.act_mem hp) ha,
    Pi.add_apply,Pi.add_apply,add_sub_right_comm,add_sub_right_comm (op r a (s.H.act _) x)]
  have hk: g.κ = d.κ := rfl
  apply max_le
  · refine ((norm_add_le _ _).trans (add_le_add (hd hz.1) hreact)).trans ?_
    have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num: (0:ℝ)≤4) d.hk.le) g.tpos.le) (sq_nonneg r)) (second_nn a ⊤)
    change _≤g.τ*(_*R)
    linarith only [mul_nonneg h hR]
  · refine ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le_norm_sub_add_norm_sub _ (op r a (s.P.act z.2) x) _).trans
      (add_le_add hh (hd hz.2))) hreact)).trans ?_
    rw [hk]
    unfold stepC R B
    exact le_of_eq (by ring)
def tick (N:ℕ) (t:ℝ) := ⌊t/(d.grid N).τ⌋₊
lemma tick_zero (N:ℕ): d.tick N 0 = 0 := by simp [tick]
lemma tick_le (N:ℕ) (t:ℝ): d.time N (d.tick N t)≤max t 0 := by
  have hp := (d.grid N).tpos
  rcases le_total 0 t with ht|ht
  · rw [max_eq_left ht]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht hp.le))
  rw [max_eq_right ht,tick,Nat.floor_eq_zero.mpr
    ((div_nonpos_of_nonpos_of_nonneg ht hp.le).trans_lt zero_lt_one)]
  simp [time]
lemma tick_lower (N:ℕ) (t:ℝ): t<d.time N (d.tick N t) + (d.grid N).τ := by
  have h := (div_lt_iff₀ (d.grid N).tpos).mp (Nat.lt_floor_add_one (t/(d.grid N).τ))
  rwa [add_mul,one_mul] at h
lemma time_nn (N n:ℕ): 0≤d.time N n :=
  mul_nonneg (Nat.cast_nonneg n) (d.grid N).tpos.le
lemma tick_bound (N:ℕ) {t:ℝ} (hT: 0≤T) (ht: t≤T) :
    d.time N (d.tick N t)≤T := (d.tick_le N t).trans (max_le ht hT)
lemma tick_diff (N:ℕ) {t s:ℝ} (ht: t≤s) :
    d.time N (d.tick N s) - d.time N (d.tick N t) ≤ |s-t| + (d.grid N).τ := by
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  rcases max_choice s 0 with h|h
  · linarith only [d.tick_le N s,h,d.tick_lower N t]
  · linarith only [ht, d.tick_le N s,h,d.time_nn N (d.tick N t),(d.grid N).tpos]
lemma tau_lim: Tendsto (fun N => (d.grid N).τ) atTop (𝓝 0) := by
  simpa [grid] using mesh_lim.pow 3
lemma h_lim: Tendsto (fun N => (d.grid N).h) atTop (𝓝 0) := by
  simpa [grid] using mesh_lim.pow 2
lemma time_sum {E:Type} [NormedAddCommGroup E] (F: ℕ → E) {m:ℕ} (hm: m≤n)
    (h: ∀ k≤n, ‖F (k+1) - F k‖ ≤ (d.grid N).τ*M) :
    ‖F n - F m‖ ≤ (d.time N n - d.time N m)*M := by
  rw [← dist_eq_norm,dist_comm]
  refine (dist_le_Ico_sum_dist F hm).trans ((Finset.sum_le_sum
    (g := fun _ => (d.grid N).τ*M) (fun i hi => ?_)).trans ?_)
  · rw [dist_comm, dist_eq_norm]; exact h i (Finset.mem_Ico.mp hi).2.le
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm]
  unfold time
  exact le_of_eq (by ring)
def sample (z:Duo) (x:Plane) := (z.1 x,z.2 x)
def frames (N:ℕ) (t:ℝ) := d.Z N (d.tick N t)
def snaps (N:ℕ) (z:SpaceTime) := sample (d.frames N z.1) z.2
def layer (N:ℕ) (i:ℕ) (z:SpaceTime) := sample (decomp (d.frames N z.1) d.χ i) z.2
def layerC (T:ℝ) (i:ℕ) := |d.stepC T (scale i) (atom d.cut i)|
lemma layer_time (N i:ℕ) (hT: 0≤T) {s t:ℝ} (hs: s≤T) (ht: t≤T) (x:Plane) :
    ‖d.layer N i (s,x) - d.layer N i (t,x)‖ ≤ (|s-t|+(d.grid N).τ)*d.layerC T i := by
  wlog h: t≤s generalizing s t
  · rw [norm_sub_rev,abs_sub_comm]; exact this ht hs (le_of_not_ge h)
  have hm: d.tick N t≤d.tick N s :=
    Nat.floor_mono (div_le_div_of_nonneg_right h (d.grid N).tpos.le)
  have he := d.tick_bound N hT hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.tick_diff N h) (abs_nonneg _))
  let F := fun k => (op (scale i) (atom d.cut i) (d.Z N k).1 x,
    op (scale i) (atom d.cut i) (d.Z N k).2 x)
  simp only [layer,sample,decomp,block_op d.cut,frames]
  refine d.time_sum F hm ?_
  intro k hk
  exact (d.one_jump (scale_pos i) (atom d.cut i) ((d.time_mono N hk).trans he) x).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (d.grid N).tpos.le)
lemma frames_cont (N:ℕ) (t:ℝ): DC (d.frames N t) := d.z_cont N _
lemma frames_bdd (N:ℕ) (hp: 1≤p) (hz: DL p d.z) (hT: 0≤T) {t:ℝ} (ht: t≤T) :
    DB p (d.frames N t) (d.budget p T) := d.budget_Z hp hz (d.tick_bound N hT ht)
lemma sample_bound {f:Duo} (hf: DC f) (hb: DB ⊤ f M) (x:Plane) :
    ‖sample f x‖ ≤ M := max_le (hb.1.at_of_cont hf.1 x) (hb.2.at_of_cont hf.2 x)
lemma snaps_bound (N:ℕ) (hT: 0≤T) {z:SpaceTime} (ht: z.1≤T) :
    ‖d.snaps N z‖ ≤ d.budget ⊤ T :=
  sample_bound (d.frames_cont N _) (d.frames_bdd N le_top d.ztop hT ht) _
lemma layer_bound (N i:ℕ) (hT: 0≤T) {z:SpaceTime} (ht: z.1≤T) :
    ‖d.layer N i z‖ ≤ d.dominant T i :=
  sample_bound (decomp_cont d.cut le_top (d.z_lp le_top d.ztop N _) i)
    (d.uniform_env (d.tick_bound N hT ht) i) _
lemma layer_sum (N:ℕ) (z:SpaceTime) :
    HasSum (fun i => d.layer N i z) (d.snaps N z) := by
  have hb := d.frames_bdd N le_top d.ztop (le_max_right z.1 0) (le_max_left _ _)
  have hc := d.frames_cont N z.1
  have h := (d.dominant_sum (max z.1 0)).of_norm_bounded (fun i =>
    d.layer_bound N i (le_max_right z.1 0) (z := z) (le_max_left _ _))
  have hl := (low_limit d.cut hc.1 (hb.1.at_of_cont hc.1) z.2).prodMk_nhds
    (low_limit d.cut hc.2 (hb.2.at_of_cont hc.2) z.2)
  have he: ∑' i, d.layer N i z = d.snaps N z := by
    apply tendsto_nhds_unique (h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    refine hl.congr (fun n => ?_)
    rw [← blk_partial d.cut le_top hb.1.mem, ← blk_partial d.cut le_top hb.2.mem]
    ext <;> simp [layer,sample,decomp,Prod.fst_sum,Prod.snd_sum]
  rw [← he]
  exact h.hasSum
def spaceC (T:ℝ) (i:ℕ) := scale i*(dmass (atom d.cut i)*d.budget ⊤ T)
lemma layer_space (N i:ℕ) (hT: 0≤T) {s:ℝ} (hs: s≤T) (x y:Plane) :
    ‖d.layer N i (s,y) - d.layer N i (s,x)‖ ≤ d.spaceC T i * ‖y-x‖ := by
  have h {f:SF} (hf: Continuous f) (hb: Bound ⊤ f (d.budget ⊤ T)) :
      ‖block d.χ f i y - block d.χ f i x‖ ≤ d.spaceC T i * ‖y-x‖ := by
    rw [block_op d.cut]
    exact (convex_univ: Convex ℝ (univ: Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (op_C1 (scale_pos i) (atom d.cut i) le_top hb.mem).differentiable
        one_ne_zero z)
      (fun z _ => op_grad_bound (scale_pos i) (atom d.cut i) le_top hb.mem (hb.at_of_cont hf) z)
      (mem_univ x) (mem_univ y)
  have hb := d.frames_bdd N le_top d.ztop hT hs
  have hc := d.frames_cont N s
  exact max_le (h hc.1 hb.1) (h hc.2 hb.2)
lemma layer_close (N i:ℕ) (hT: 0≤T) {w z:SpaceTime} (hw: w.1≤T) (hz: z.1≤T) :
    ‖d.layer N i w - d.layer N i z‖ ≤ d.spaceC T i * ‖w.2-z.2‖ +
      (|w.1-z.1|+(d.grid N).τ)*d.layerC T i :=
  (norm_sub_le_norm_sub_add_norm_sub _ (d.layer N i (w.1,z.2)) _).trans
    (add_le_add (d.layer_space N i hT hw z.2 w.2) (d.layer_time N i hT hw hz z.2))
lemma near_time {A:Type} {l: Filter A} {w: A → SpaceTime} {z:SpaceTime}
    (hw: Tendsto w l (𝓝 z)): ∀ᶠ j in l, (w j).1 ≤ |z.1|+1 :=
  hw.fst_nhds.eventually (ge_mem_nhds ((le_abs_self _).trans_lt (lt_add_one _)))
lemma snap_close {A:Type} {l: Filter A} {φ: A → ℕ} {w: A → SpaceTime} {z:SpaceTime}
    (hφ: Tendsto φ l atTop) (hw: Tendsto w l (𝓝 z)) :
    Tendsto (fun j => d.snaps (φ j) (w j) - d.snaps (φ j) z) l (𝓝 0) := by
  let T := |z.1|+1
  have ht: z.1≤T := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hT: 0≤T := by unfold T; positivity
  let F := fun j i => d.layer (φ j) i (w j) - d.layer (φ j) i z
  have h (i:ℕ): Tendsto (fun j => F j i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((near_time hw).mono fun j hj => d.layer_close (φ j) i hT hj ht)
    simpa using (((hw.snd_nhds.sub_const z.2).norm.const_mul (d.spaceC T i)).add
      ((((hw.fst_nhds.sub_const z.1).abs).add (d.tau_lim.comp hφ)).mul_const (d.layerC T i)))
  have hlim := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => (0: ℝ × ℝ))
    ((d.dominant_sum T).add (d.dominant_sum T)) h
    ((near_time hw).mono fun j hj i => (norm_sub_le _ _).trans
      (add_le_add (d.layer_bound _ _ hT hj) (d.layer_bound _ _ hT ht)))
  rw [tsum_zero] at hlim
  exact hlim.congr fun j => ((d.layer_sum _ (w j)).sub (d.layer_sum _ z)).tsum_eq
lemma near_snap {φ: ℕ → ℕ} (h: StrictMono φ) (z:SpaceTime) {ε:ℝ} (hε: 0<ε) :
    ∃ δ>0, ∃ k:ℕ, ∀ n≥k, ∀ w, dist w z<δ →
      dist (d.snaps (φ n) w) (d.snaps (φ n) z)<ε := by
  have ht: Tendsto (fun p: ℕ × SpaceTime => d.snaps (φ p.1) p.2 - d.snaps (φ p.1) z)
      (atTop ×ˢ 𝓝 z) (𝓝 0) := d.snap_close (h.tendsto_atTop.comp tendsto_fst) tendsto_snd
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp ht ε hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨k, hk⟩ := eventually_atTop.1 ha
  refine ⟨δ,hδ,k,fun n hn w hw => ?_⟩
  have hh: dist (d.snaps (φ n) w - d.snaps (φ n) z) 0<ε :=
    hab (a := (n,w)) ⟨hk n hn,hd hw⟩
  rwa [dist_zero_right, ← dist_eq_norm] at hh
structure Limit where
  φ: ℕ → ℕ
  strict: StrictMono φ
  val: SpaceTime → ℝ × ℝ
  cont: Continuous val
  conv: ∀ z, Tendsto (fun n => d.snaps (φ n) z) atTop (𝓝 (val z))
theorem compactness: Nonempty (Limit d) := by
  let a := TopologicalSpace.denseSeq SpaceTime
  let F := fun n i => d.snaps n (a i)
  have hc := isCompact_pi_infinite (fun i =>
    isCompact_closedBall (0: ℝ × ℝ) (d.budget ⊤ (max (a i).1 0)))
  obtain ⟨v,_,φ,hφ,hv⟩ := hc.tendsto_subseq (x := F)
    (fun n i => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact d.snaps_bound (z := a i) n (le_max_right _ _) (le_max_left _ _)))
  have hh (z:SpaceTime): CauchySeq (fun n => d.snaps (φ n) z) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have he': 0<ε/3 := by positivity
    obtain ⟨δ,hδ,k,hk⟩ := d.near_snap hφ z he'
    obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq SpaceTime).exists_dist_lt z hδ
    have ha: dist (a i) z<δ := (dist_comm _ _).trans_lt hi
    obtain ⟨l, hl⟩ := Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mp hv i).cauchySeq _ he'
    refine ⟨max k l, ?_⟩
    intro m hm n hn
    have hm' := max_le_iff.mp hm
    have hn' := max_le_iff.mp hn
    refine (dist_triangle4 _ (d.snaps (φ m) (a i)) (d.snaps (φ n) (a i)) _).trans_lt ?_
    have hmn: dist (d.snaps (φ m) (a i)) (d.snaps (φ n) (a i))<ε/3 := hl m hm'.2 n hn'.2
    rw [dist_comm (d.snaps (φ m) z)]
    linarith only [hmn,hk m hm'.1 _ ha,hk n hn'.1 _ ha]
  choose f hf using fun z => cauchySeq_tendsto_of_complete (hh z)
  refine ⟨φ,hφ,f,Metric.continuous_iff.mpr ?_,hf⟩
  intro z ε he
  obtain ⟨δ,hδ,k,hk⟩ := d.near_snap hφ z (half_pos he)
  exact ⟨δ,hδ, fun w hw => lt_of_le_of_lt (le_of_tendsto ((hf w).dist (hf z))
    ((eventually_ge_atTop k).mono fun n hn => (hk n hn w hw).le)) (half_lt_self he)⟩
end
end Datum
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
omit [NormedSpace ℝ E] in
lemma bound_limit {f: ℕ → Plane → E} {g: Plane → E} {B:ℝ}
    (h: ∀ n, Bound p (f n) B) (hg: Continuous g)
    (ht: ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Bound p g B :=
  bound_of_en hg.aestronglyMeasurable (h 0).nn
    (lp_lim (f := f) (fun n => (h n).mem.1)
      (Eventually.of_forall ht) (Eventually.of_forall fun n => (h n).en))
lemma op_limit {r B:ℝ} (hr: 0<r) (a:Test) {A:Type} {l: Filter A}
    [l.IsCountablyGenerated] {F: A → Plane → E} {f: Plane → E} {y: A → Plane} {x:Plane}
    (hc: ∀ i, Continuous (F i)) (hb: ∀ᶠ i in l, Bound ⊤ (F i) B)
    (ht: ∀ z, Tendsto (fun i => F i (y i-z)) l (𝓝 (f (x-z)))) :
    Tendsto (fun i => op r a (F i) (y i)) l (𝓝 (op r a f x)) := by
  have hi := sk_i hr a.integrable
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖sk r a z‖*B)
    (Eventually.of_forall fun i => hi.1.smul
      (((hc i).comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (hb.mono fun i h => Eventually.of_forall fun z => ?_)
    (hi.norm.mul_const B) (Eventually.of_forall fun z => tendsto_const_nhds.smul (ht z))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h.at_of_cont (hc i) _) (norm_nonneg _)
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
def z (t:ℝ): Duo := (fun x => (l.val (t,x)).1, fun x => (l.val (t,x)).2)
def w (t:ℝ) := spin (l.z t)
def delta (t:ℝ) := l.w t - curl d.u
lemma joint_w: Continuous (fun a: SpaceTime => l.w a.1 a.2) := l.cont.fst.sub l.cont.snd
lemma joint_delta: Continuous (fun a: SpaceTime => l.delta a.1 a.2) := by
  unfold delta
  rw [← d.init]
  exact l.joint_w.sub ((d.zc.1.sub d.zc.2).comp continuous_snd)
lemma c_z (t:ℝ): DC (l.z t) :=
  ⟨l.cont.fst.comp (continuous_const.prodMk continuous_id),
    l.cont.snd.comp (continuous_const.prodMk continuous_id)⟩
lemma c_delta (t:ℝ): Continuous (l.delta t) :=
  l.joint_delta.comp (continuous_const.prodMk continuous_id)
lemma z_zero: l.z 0 = d.z := by
  have h (x:Plane): l.val (0,x) = sample d.z x := by
    apply tendsto_nhds_unique (l.conv (0,x))
    simp [snaps,frames,tick_zero,Z]
  exact Prod.ext (funext fun x => congrArg Prod.fst (h x))
    (funext fun x => congrArg Prod.snd (h x))
lemma delta_zero: l.delta 0 = 0 := by rw [delta,w,l.z_zero,d.init,sub_self]
lemma bound_z (hp: 1≤p) (hz: DL p d.z) (hT: 0≤T) (ht: t≤T) :
    DB p (l.z t) (d.budget p T) :=
  ⟨bound_limit (f := fun n => (d.frames (l.φ n) t).1)
      (fun _ => (d.frames_bdd _ hp hz hT ht).1) (l.c_z t).1
      (fun x => (l.conv (t,x)).fst_nhds),
   bound_limit (f := fun n => (d.frames (l.φ n) t).2)
      (fun _ => (d.frames_bdd _ hp hz hT ht).2) (l.c_z t).2
      (fun x => (l.conv (t,x)).snd_nhds)⟩
lemma z_mem (hp: 1≤p) (hz: DL p d.z) (t:ℝ): DL p (l.z t) :=
  (l.bound_z hp hz (le_max_right _ _) (le_max_left t _)).lp
lemma delta_bound (hp: 1≤p) (hz: DL p d.z) (hT: 0≤T) (ht: t≤T) :
    Bound p (l.delta t) (d.wSize p T) := by
  rw [delta,← d.init]
  exact ((l.bound_z hp hz hT ht).spin hp).sub (hz.bound.spin hp) hp
lemma delta_top (t:ℝ): MemLp (l.delta t) ⊤ :=
  (l.delta_bound le_top d.ztop (le_max_right _ _) (le_max_left t _)).mem
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
def TimeBound (f: ℝ → Plane → E) := ∀ T:ℝ, 0≤T → ∃ B, ∀ t≤T, Bound ⊤ (f t) B
variable {f: ℝ → Plane → E} {r:ℝ}
omit [NormedSpace ℝ E] in
lemma TimeBound.top (hf: TimeBound f) (t:ℝ): MemLp (f t) ⊤ := by
  obtain ⟨_,h⟩ := hf _ (le_max_right t 0)
  exact (h t (le_max_left _ _)).mem
omit [NormedSpace ℝ E] in
lemma joint_slice (hf: Continuous (joint f)) (t:ℝ): Continuous (f t) :=
  hf.comp (continuous_const.prodMk continuous_id)
lemma TimeBound.op (hf: TimeBound f) (hr: 0<r) (a:Test) :
    TimeBound (fun t => Micro.op r a (f t)) := by
  intro T hT
  obtain ⟨B,hB⟩ := hf _ hT
  exact ⟨mass a*B, fun t ht => (b1 a.integrable).op hr le_top (hB t ht)⟩
lemma op_joint (hf: Continuous (joint f)) (hb: TimeBound f) (hr: 0<r) (a:Test) :
    Continuous (joint (fun t => op r a (f t))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨B,hB⟩ := hb (|z.1|+1) (by positivity)
  refine op_limit hr a (F := fun w: SpaceTime => f w.1) (y := Prod.snd)
    (f := f z.1) (x := z.2) (fun w => joint_slice hf _)
    ((Datum.near_time (show Tendsto id (𝓝 z) (𝓝 z) from tendsto_id)).mono fun w hw => hB _ hw) ?_
  intro y
  exact (hf.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).tendsto z
lemma op_seq {x:Plane} {g: Plane → E} {F: ℕ → Plane → E} {B:ℝ} (hr: 0<r)
    (a:Test) (hc: ∀ i, Continuous (F i)) (hb: ∀ i, Bound ⊤ (F i) B)
    (ht: ∀ z, Tendsto (fun i => F i z) atTop (𝓝 (g z))) :
    Tendsto (fun i => op r a (F i) x) atTop (𝓝 (op r a g x)) :=
  op_limit hr a (y := fun _ => x) hc (Eventually.of_forall hb) (fun z => ht (x-z))
end
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
section
variable {A: ℝ → SF}
lemma band_joint (h: IsCutoff χ) (hr: 0<r) (hc: Continuous (joint A)) (hb: TimeBound A) :
    Continuous (joint (fun t => bandR χ r (A t))) := by
  simp_rw [bandR_op h hr]
  exact op_joint hc hb hr _
lemma band_time (h: IsCutoff χ) (hr: 0<r) (hb: TimeBound A) :
    TimeBound (fun t => bandR χ r (A t)) := by
  simp_rw [bandR_op h hr]
  exact hb.op hr _
lemma bs_joint (h: IsCutoff χ) (hr: 0<r) (hc: Continuous (joint A)) (hb: TimeBound A) :
    Continuous (joint (fun t => bs h r (A t))) := by
  have hs (i): Continuous (joint (fun t => streamD h r i (bandR χ r (A t)))) :=
    continuous_const.smul (op_joint (band_joint h hr hc hb) (band_time h hr hb) hr _)
  exact ((hs 1).neg.smul continuous_const).add ((hs 0).smul continuous_const)
lemma du_bs (h: IsCutoff χ) (hr: 0<r) (hc: Continuous (joint A))
    (hb: TimeBound A) (i j:Fin 2) :
    Continuous (du (fun t => bs h r (A t)) i j) := by
  have hd (t:ℝ) := bs_C1 h hr le_top (hb.top t)
  have hq (t:ℝ) := (band_time h hr hb).top t
  have hs (k) := op_joint (band_joint h hr hc hb) (band_time h hr hb)
    hr (D (e j) (D (e k) (Q h)))
  have he: du (fun t => bs h r (A t)) i j =
      joint (fun t => df (e j) (component (bs h r (A t)) i)) := by
    funext z
    exact (component_d (hd z.1) _ _ _).symm
  rw [he]
  fin_cases i
  · simp only [Fin.isValue,Fin.zero_eta,bs,vec_zero,df_neg,df_stream h hr le_top (hq _)]
    exact (hs 1).neg
  · change Continuous (joint (fun t => df (e j) (component (bs h r (A t)) 1)))
    simp only [bs,vec_one,df_stream h hr le_top (hq _)]
    exact hs 0
end
lemma bs_seq (h: IsCutoff χ) (hr: 0<r) {F: ℕ → SF}
    (hc: ∀ i, Continuous (F i)) (hb: ∀ i, Bound ⊤ (F i) M)
    (ht: ∀ z, Tendsto (fun i => F i z) atTop (𝓝 (f z))) (x:Plane) :
    Tendsto (fun i => bs h r (F i) x) atTop (𝓝 (bs h r f x)) := by
  let a := KS (shellT h)
  have h1 i := (op_C1 hr a le_top (hb i).mem).continuous
  have h2 i := (b1 a.integrable).op hr le_top (hb i)
  have h3 z := op_seq (x := z) hr a hc hb ht
  have hs (k): Tendsto (fun i => streamD h r k (bandR χ r (F i)) x)
      atTop (𝓝 (streamD h r k (bandR χ r f) x)) := by
    simp_rw [bandR_op h hr,streamD,Pi.smul_apply]
    exact tendsto_const_nhds.smul (op_seq hr _ h1 h2 h3)
  exact ((hs 1).neg.smul_const (e 0)).add ((hs 0).smul_const (e 1))
def bsPair (h: IsCutoff χ) (i:ℕ) (f:SF) :=
  bs h (tiny i) f + bs h (scale (i+1)) f
lemma pairC1 (h: IsCutoff χ) (i:ℕ) (hf: MemLp f ⊤) :
    ContDiff ℝ 1 (bsPair h i f) :=
  (bs_C1 h (tiny_pos i) le_top hf).add (bs_C1 h (scale_pos _) le_top hf)
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
def lowMajor (T:ℝ) := T*(bsMass d.cut*d.jumpC T*(1+d.speedCap T))
def major (T:ℝ) (i:ℕ) := d.lowMajor T*tiny i ^ order d.q + tiny (i+1)*d.fastC T
lemma major_sum (T:ℝ): Summable (d.major T) :=
  ((tiny_pow (order_pos d.hq.le d.fin)).mul_left _).add
    (((summable_nat_add_iff 1).mpr tiny_sum).mul_right _)
lemma slow_tail (ht: d.time N n≤T) (i:ℕ) (x:Plane) :
    ‖bs d.cut (tiny i) (d.W N n - curl d.u) x‖ ≤ d.lowMajor T*tiny i ^ order d.q := by
  let F := fun k => bs d.cut (tiny i) (d.W N k) x
  let A := bsMass d.cut*d.jumpC T
  have hA: 0≤A := mul_nonneg (bsMass_nn _) (d.jumpC_nn _)
  have hs: 0≤1+d.speedCap T := add_nonneg zero_le_one (d.speedCap_nn _)
  let R := tiny i ^ order d.q
  have hr: 0≤R := Real.rpow_nonneg (tiny_pos i).le _
  have hc (k:ℕ) := (bs_C1 d.cut (tiny_pos i) le_top (d.wlp le_top d.ztop N k)).continuous
  have hb (k:ℕ) (hk: k≤n) :
      ‖F (k+1) - F k‖ ≤ (d.grid N).τ*(A*(1+d.speedCap T)*R) := by
    have he := (d.time_mono N hk).trans ht
    have h := d.bs_inc (tiny_pos i) (tiny_le i) he
    refine (h.at_of_cont ((hc (k+1)).sub (hc k)) x).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (d.uniform_speed he).le 1) (mul_nonneg (d.grid N).tpos.le hA)) hr).trans ?_
    unfold A R
    exact le_of_eq (by ring)
  have he: d.W N 0 = curl d.u := d.init
  rw [bs_sub d.cut (tiny_pos i) le_top (d.wlp le_top d.ztop N _) d.curl_top,← he,Pi.sub_apply]
  refine (d.time_sum F (Nat.zero_le n) hb).trans ?_
  rw [show d.time N 0 = 0 by simp [time], sub_zero]
  refine (mul_le_mul_of_nonneg_right ht (mul_nonneg (mul_nonneg hA hs) hr)).trans ?_
  unfold lowMajor A R
  exact le_of_eq (by ring)
def shiftW (N:ℕ) (t:ℝ) := d.W N (d.tick N t) - curl d.u
lemma shiftC (N:ℕ) (t:ℝ): Continuous (d.shiftW N t) := by
  have h := d.frames_cont N t
  rw [shiftW,← d.init]
  exact (h.1.sub h.2).sub (d.zc.1.sub d.zc.2)
lemma shiftB (N:ℕ) (hT: 0≤T) {t:ℝ} (ht: t≤T) :
    Bound ⊤ (d.shiftW N t) (d.wSize ⊤ T) := d.w_bound le_top d.ztop (d.tick_bound N hT ht)
lemma pair_tail (N:ℕ) (hT: 0≤T) {t:ℝ} (ht: t≤T) (i:ℕ) (x:Plane) :
    ‖bsPair d.cut i (d.shiftW N t) x‖ ≤ d.major T i := by
  have hb := d.shiftB N hT ht
  refine (norm_add_le _ _).trans (add_le_add (d.slow_tail (d.tick_bound N hT ht) i x) ?_)
  have hi: Bound ⊤ (bs d.cut (scale (i+1)) (d.shiftW N t)) (tiny (i+1)*d.fastC T) := by
    apply bs_lp d.cut (scale_pos _) le_top
    rw [bandR_op d.cut (scale_pos _)]
    exact (b1 (KS (shellT d.cut)).integrable).op (scale_pos _) le_top hb
  exact hi.at_of_cont (bs_C1 d.cut (scale_pos _) le_top hb.mem).continuous x
end
end Datum
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma delta_time: TimeBound l.delta :=
  fun _ hT => ⟨_,fun _ ht => l.delta_bound le_top d.ztop hT ht⟩
lemma shift_lim (t:ℝ) (x:Plane) :
    Tendsto (fun n => d.shiftW (l.φ n) t x) atTop (𝓝 (l.delta t x)) :=
  ((l.conv (t,x)).fst_nhds.sub (l.conv (t,x)).snd_nhds).sub_const _
lemma block_delta (hT: 0≤T) (ht: t≤T) (i:ℕ) :
    Bound ⊤ (block d.χ (l.delta t) i) (2*d.dominant T i + 2*d.amps i) := by
  apply bound_limit (f := fun n => block d.χ (d.shiftW (l.φ n) t) i)
  · exact fun n => d.env_diff (d.tick_bound (l.φ n) hT ht)
      (d.strain_bound (d.tick_bound (l.φ n) hT ht)) _
  · exact (blk_C1 d.cut le_top (l.delta_top t) i).continuous
  intro x
  simp_rw [block_op d.cut]
  exact op_seq (scale_pos i) _ (fun _ => d.shiftC _ t)
    (fun _ => d.shiftB _ hT ht) (l.shift_lim t)
lemma pair_seq (t:ℝ) (i:ℕ) (x:Plane) :
    Tendsto (fun n => bsPair d.cut i (d.shiftW (l.φ n) t) x) atTop
      (𝓝 (bsPair d.cut i (l.delta t) x)) := by
  have h {r:ℝ} (hr: 0<r) := bs_seq d.cut hr (fun n => d.shiftC (l.φ n) t)
    (fun _ => d.shiftB _ (le_max_right _ _) (le_max_left t _)) (l.shift_lim t) x
  exact (h (tiny_pos _)).add (h (scale_pos _))
lemma pair_bound (hT: 0≤T) (ht: t≤T) (i:ℕ) (x:Plane) :
    ‖bsPair d.cut i (l.delta t) x‖ ≤ d.major T i :=
  le_of_tendsto (l.pair_seq t i x).norm (Eventually.of_forall fun _ => d.pair_tail _ hT ht i x)
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [CompleteSpace E]
lemma triangular {φ: ℕ → ℕ} (hφ: Tendsto φ atTop atTop) {F: ℕ → ℕ → E} {f: ℕ → E}
    {a: ℕ → ℝ} (ha: Summable a) (hb: ∀ n i, ‖F n i‖ ≤ a i)
    (h: ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i))) :
    Tendsto (fun n => ∑ i ∈ Finset.range (φ n), F n i) atTop (𝓝 (∑' i, f i)) := by
  let G := fun n i => if i<φ n then F n i else 0
  have he (i:ℕ): Tendsto (fun n => G n i) atTop (𝓝 (f i)) :=
    (h i).congr' ((hφ.eventually (eventually_gt_atTop i)).mono fun _ hn => (if_pos hn).symm)
  have hb' (n i:ℕ): ‖G n i‖ ≤ a i := by
    unfold G
    split
    · exact hb n i
    · rw [norm_zero]; exact (norm_nonneg _).trans (hb n i)
  apply (tendsto_tsum_of_dominated_convergence (f := G) ha he (Eventually.of_forall hb')).congr
  intro n
  rw [tsum_eq_sum (s := Finset.range (φ n)) (fun i hi => if_neg (mt Finset.mem_range.mpr hi))]
  exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
lemma joint_series {F: ℕ → SpaceTime → E} {a: ℝ → ℕ → ℝ} (ha: ∀ T, Summable (a T))
    (hc: ∀ i, Continuous (F i)) (hb: ∀ T, 0≤T → ∀ i z, z.1≤T → ‖F i z‖ ≤ a T i) :
    Continuous (fun z => ∑' i, F i z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hn := Datum.near_time (show Tendsto id (𝓝 z) (𝓝 z) from tendsto_id)
  exact (continuousOn_tsum (s := {w: SpaceTime | w.1 ≤ |z.1|+1})
    (fun i => (hc i).continuousOn) (ha _) (hb _ (by positivity))).continuousAt hn
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
def correction (t:ℝ): VF := fun x => ∑' i, bsPair d.cut i (l.delta t) x
def u (t:ℝ) := d.u + l.correction t
lemma correction_cont: Continuous (joint l.correction) := by
  have h {r:ℝ} (hr: 0<r) := bs_joint d.cut hr l.joint_delta l.delta_time
  exact joint_series (F := fun i z => bsPair d.cut i (l.delta z.1) z.2)
    d.major_sum (fun i => (h (tiny_pos i)).add (h (scale_pos _)))
    (fun _ hT i _ ht => l.pair_bound hT ht i _)
lemma joint_u: Continuous (joint l.u) :=
  (d.uc.continuous.comp continuous_snd).add l.correction_cont
lemma u_zero: l.u 0 = d.u := by
  funext x
  simp [u,correction,l.delta_zero,bsPair,bs,streamD,bandR,applyMultiplier,op,cv,vectorize]
lemma v_seq (t:ℝ) (x:Plane) :
    Tendsto (fun n => d.U (l.φ n) (d.tick (l.φ n) t) x) atTop (𝓝 (l.u t x)) := by
  have h0 := (low_limit d.cut d.uc.continuous
    ((tight d.utop).at_of_cont d.uc.continuous) x).comp l.strict.tendsto_atTop
  have h1 := triangular l.strict.tendsto_atTop (F := fun n i =>
    bsPair d.cut i (d.shiftW (l.φ n) t) x)
    (d.major_sum (max t 0)) (fun _ i => d.pair_tail _ (le_max_right _ _) (le_max_left _ _) i x)
    (fun i => l.pair_seq t i x)
  refine (h0.add h1).congr (fun n => ?_)
  simp only [U,velocity,staticBS,Pi.add_apply,Finset.sum_apply,bsPair]
  rfl
lemma u_bound (hT: 0≤T) (ht: t≤T) (x:Plane): ‖l.u t x‖ ≤ d.speedCap T :=
  le_of_tendsto (l.v_seq t x).norm
    (Eventually.of_forall fun _ => d.uniform_speed_pt (d.tick_bound _ hT ht) x)
lemma u_time: TimeBound l.u :=
  fun _ hT => ⟨_,fun t ht => bound_unif (joint_slice l.joint_u t) (l.u_bound hT ht)⟩
def gradMajor (d:Datum) (T:ℝ) (i:ℕ) :=
  bsGrad d.cut*(bandC d.cut d.q*(tiny i ^ order d.q*d.wSize d.q T)) +
  bsGrad d.cut*(2*d.dominant T (i+1) + 2*d.amps (i+1))
lemma gradMajor_sum (d:Datum) (T:ℝ): Summable (gradMajor d T) :=
  (((tiny_pow (order_pos d.hq.le d.fin)).mul_right _).mul_left _ |>.mul_left _).add
    ((((summable_nat_add_iff 1).mpr (d.dominant_sum T)).mul_left 2).add
      (((summable_nat_add_iff 1).mpr d.spec.sum).mul_left 2) |>.mul_left _)
lemma grad_pair (hT: 0≤T) (ht: t≤T) (i:ℕ) (x:Plane) :
    ‖fderiv ℝ (bsPair d.cut i (l.delta t)) x‖ ≤ gradMajor d T i := by
  have hm := l.delta_top t
  rw [bsPair, fderiv_add ((bs_C1 d.cut (tiny_pos i) le_top hm).differentiable one_ne_zero x)
    ((bs_C1 d.cut (scale_pos _) le_top hm).differentiable one_ne_zero x)]
  exact (norm_add_le _ _).trans (add_le_add
    (bs_grad d.cut (tiny_pos i) hm
      (band_bdd d.cut (tiny_pos i) d.hq.le (l.delta_bound d.hq.le d.zl hT ht)) x)
    (bs_grad d.cut (scale_pos _) hm (l.block_delta hT ht (i+1)) x))
lemma d_corr (t:ℝ) (x:Plane) :
    HasFDerivAt (l.correction t) (∑' i, fderiv ℝ (bsPair d.cut i (l.delta t)) x) x := by
  have h := le_max_left t (0:ℝ)
  have hT := le_max_right t (0:ℝ)
  exact hasFDerivAt_tsum (gradMajor_sum d (max t 0))
    (fun i y => ((pairC1 d.cut i (l.delta_top t)).differentiable one_ne_zero y).hasFDerivAt)
    (l.grad_pair hT h)
    ((d.major_sum _).of_norm_bounded (fun i => l.pair_bound hT h i x)) x
lemma c1_corr (t:ℝ): ContDiff ℝ 1 (l.correction t) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (l.d_corr t x).differentiableAt,?_⟩
  rw [funext fun x => (l.d_corr t x).fderiv]
  exact continuous_tsum (fun i => (pairC1 d.cut i (l.delta_top t)).continuous_fderiv one_ne_zero)
    (gradMajor_sum d (max t 0)) (l.grad_pair (le_max_right _ _) (le_max_left _ _))
lemma u_C1 (t:ℝ): ContDiff ℝ 1 (l.u t) := d.uc.add (l.c1_corr t)
lemma summable_grad (t:ℝ) (x:Plane) :
    Summable (fun i => fderiv ℝ (bsPair d.cut i (l.delta t)) x) :=
  (gradMajor_sum d (max t 0)).of_norm_bounded fun i =>
    l.grad_pair (le_max_right _ _) (le_max_left _ _) i x
lemma grad_seq (t:ℝ) (x:Plane) :
    Tendsto (fun N => fderiv ℝ (staticBS d.cut N (l.delta t)) x) atTop
      (𝓝 (fderiv ℝ (l.correction t) x)) := by
  rw [(l.d_corr t x).fderiv]
  refine (l.summable_grad t x).tendsto_sum_tsum_nat.congr (fun n => ?_)
  exact (fderiv_sum (A := fun i => bsPair d.cut i (l.delta t))
    (u := Finset.range n) (fun i _ =>
      (pairC1 d.cut i (l.delta_top t)).differentiable one_ne_zero x)).symm
def evalD (i j:Fin 2): (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Plane (e j))
lemma point_seq (t:ℝ) (x:Plane) (i j:Fin 2) :
    Tendsto (fun N => fderiv ℝ (staticBS d.cut N (l.delta t)) x (e j) i) atTop
      (𝓝 (fderiv ℝ (l.correction t) x (e j) i)) :=
  ((evalD i j).continuous.tendsto _).comp (l.grad_seq t x)
lemma u_sol (t:ℝ): IsDivergenceFree (l.u t) := by
  apply sol_add d.uc (l.c1_corr t) d.us
  intro x
  rw [Fin.sum_univ_two]
  apply tendsto_nhds_unique ((l.point_seq t x 0 0).add (l.point_seq t x 1 1))
  refine tendsto_const_nhds.congr fun n => ?_
  have h := (static_info d.cut le_top (l.delta_top t) n).2.1 x
  rw [Fin.sum_univ_two] at h
  exact h.symm
end
end Datum.Limit
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
lemma low_decay (h: IsCutoff χ) (hp: 1≤p) (ht: p ≠ ⊤) (hf: MemLp f p)
    (x:Plane): Tendsto (fun N => lowR χ (tiny N) f x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [lowR_op h (tiny_pos _)]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun N => op_point (tiny_pos N) (KS (cutT h)) hp (tight hf) x)
  simpa using (((tiny_pow (order_pos hp ht)).tendsto_atTop_zero.mul_const
    (lpNorm f p volume)).const_mul (lpNorm (KS (cutT h)) p.conjExponent volume))
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma curl_corr (t:ℝ): curl (l.correction t) = l.delta t := by
  funext x
  have hf := l.delta_top t
  have h := low_limit d.cut (l.c_delta t) ((tight hf).at_of_cont (l.c_delta t)) x
  have hq := (l.delta_bound d.hq.le d.zl (le_max_right t 0) (le_max_left _ _)).mem
  have ha := h.sub (low_decay d.cut d.hq.le d.fin hq x)
  rw [sub_zero] at ha
  apply tendsto_nhds_unique ((l.point_seq t x 1 0).sub (l.point_seq t x 0 1))
  exact ha.congr fun n => (congrFun (static_info d.cut le_top hf n).2.2 x).symm
lemma u_curl (t:ℝ): curl (l.u t) = l.w t := by
  rw [u,curl_add d.uc (l.c1_corr t),l.curl_corr,delta,add_sub_cancel]
lemma joint_du (i j:Fin 2): Continuous (du l.u i j) := by
  have hc (k:ℕ) :
      Continuous (du (fun t => bsPair d.cut k (l.delta t)) i j) := by
    have h {r:ℝ} (hr: 0<r) := du_bs d.cut hr l.joint_delta l.delta_time i j
    refine ((h (tiny_pos k)).add (h (scale_pos (k+1)))).congr (fun z => ?_)
    simp only [Pi.add_apply,du,bsPair, fderiv_add ((bs_C1 d.cut (tiny_pos k) le_top
      (l.delta_top z.1)).differentiable one_ne_zero z.2) ((bs_C1 d.cut (scale_pos (k+1))
      le_top (l.delta_top z.1)).differentiable one_ne_zero z.2), add_apply,
      PiLp.add_apply]
  have hg := joint_series (a := fun T k => ‖evalD i j‖*gradMajor d T k)
    (fun T => (gradMajor_sum d T).mul_left _) hc (fun T hT k z ht =>
      ((evalD i j).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (l.grad_pair hT ht k z.2) (norm_nonneg _)))
  have h0 := (evalD i j).continuous.comp ((d.uc.continuous_fderiv one_ne_zero).comp
    (continuous_snd (X := ℝ)))
  refine (h0.add hg).congr (fun z => ?_)
  rw [du,u,fderiv_add (d.uc.differentiable one_ne_zero z.2)
    ((l.c1_corr z.1).differentiable one_ne_zero z.2), (l.d_corr z.1 z.2).fderiv]
  change _ = evalD i j (_ + _)
  rw [map_add,(evalD i j).map_tsum (l.summable_grad _ _)]
  rfl
lemma regular: Regular l.u :=
  ⟨l.joint_u.continuousOn,fun i j => (l.joint_du i j).continuousOn,
    fun t _ => (l.u_C1 t).differentiable one_ne_zero⟩
end
end Datum.Limit
section
variable {F G: ℕ → SF} {f g:SF} {r:ℝ}
def Near (F: ℕ → SF) (f:SF) :=
  ∀ {x:Plane} {y: ℕ → Plane}, Tendsto y atTop (𝓝 x) →
    Tendsto (fun n => F n (y n)) atTop (𝓝 (f x))
structure Approx (F: ℕ → SF) (f:SF): Prop where
  c: ∀ n, Continuous (F n)
  b: ∃ B, ∀ n, Bound ⊤ (F n) B
  lim: ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))
  cont: Continuous f
lemma Approx.mem (h: Approx F f) (n:ℕ): MemLp (F n) ⊤ := (h.b.choose_spec n).mem
lemma Approx.top (h: Approx F f): MemLp f ⊤ :=
  (bound_limit h.b.choose_spec h.cont h.lim).mem
lemma Approx.mul (h: Approx F f) (k: Approx G g) :
    Approx (fun n => F n*G n) (f*g) :=
  ⟨fun n => (h.c n).mul (k.c n),⟨_,fun n => (h.b.choose_spec n).mul (k.b.choose_spec n)⟩,
    fun x => (h.lim x).mul (k.lim x),h.cont.mul k.cont⟩
lemma Approx.sub (h: Approx F f) (k: Approx G g) :
    Approx (fun n => F n - G n) (f-g) :=
  ⟨fun n => (h.c n).sub (k.c n),⟨_,fun n => (h.b.choose_spec n).sub (k.b.choose_spec n) le_top⟩,
    fun x => (h.lim x).sub (k.lim x),h.cont.sub k.cont⟩
lemma Near.act (h: Near F f) {ι:Type} [Fintype ι] (P: ℕ → Walk ι)
    (hd: ∀ i, Tendsto (fun n => (P n).d i) atTop (𝓝 0)) (x:Plane) :
    Tendsto (fun n => (P n).act (F n) x) atTop (𝓝 (f x)) := by
  have he (n:ℕ): (P n).act (F n) x - f x =
      ∑ i, (P n).w i x*(F n (x + (P n).d i) - f x) := by
    simp only [mul_sub, Finset.sum_sub_distrib,← Finset.sum_mul, Walk.row, one_mul]
    rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [he]
  have hlim (i: ι): Tendsto (fun n => ‖F n (x + (P n).d i) - f x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (h (by simpa using (hd i).const_add x))
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using
    (tendsto_finsetSum Finset.univ fun i _ => hlim i))
  intro n
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul, Real.norm_of_nonneg ((P n).nn i x)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((P n).wle i x)
structure Loc (F: ℕ → SF) (f:SF): Prop where
  c: ∀ n, Continuous (F n)
  b: ∃ B, ∀ n x, ‖F n x‖ ≤ B
  near: Near F f
lemma Loc.point (h: Loc F f) (x:Plane): Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
  h.near tendsto_const_nhds
lemma Loc.smul (h: Loc F f) (c:ℝ): Loc (fun n => c • F n) (c • f) := by
  obtain ⟨B,hB⟩ := h.b
  refine ⟨fun n => continuous_const.smul (h.c n),⟨‖c‖*B,fun n x => ?_⟩,
    fun {_ _} hy => (h.near hy).const_smul c⟩
  rw [Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (hB n x) (norm_nonneg _)
lemma Loc.face_lim (h: Loc F f) {d: ℕ → Plane} (hd: Tendsto d atTop (𝓝 0)) :
    Loc (fun n => face (d n) (F n)) f := by
  obtain ⟨B,hB⟩ := h.b
  refine ⟨fun n => face_cont (h.c n) (hB n) _,⟨B,fun n => face_bound (hB n) _⟩,?_⟩
  intro x y hy
  conv_rhs => rw [← unit_int (f x)]
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (face_i (h.c n) _ _).1) (integrable_const B)
    (fun n => Eventually.of_forall fun _ => hB n _) (Eventually.of_forall fun t => h.near ?_)
  simpa [slide] using hy.add (tendsto_const_nhds (x := 2*t-1) |>.smul hd)
lemma Approx.op_loc (h: Approx F f) (hr: 0<r) (a:Test) :
    Loc (fun n => op r a (F n)) (op r a f) := by
  obtain ⟨B,hB⟩ := h.b
  have hc n := op_C1 hr a le_top (h.mem n)
  refine ⟨fun n => (hc n).continuous, ⟨_, fun n => op_point hr a le_top (hB n)⟩, ?_⟩
  intro x y hy
  have hh n := (convex_univ: Convex ℝ (univ: Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hc n).differentiable one_ne_zero z)
    (fun z _ => op_grad_bound hr a le_top (h.mem n) ((hB n).at_of_cont (h.c n)) z)
    (mem_univ x) (mem_univ (y n))
  have hd := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hh
    (by simpa using (hy.sub_const x).norm.const_mul (r*(dmass a*B))))
  simpa using hd.add (op_seq (x := x) hr a h.c hB h.lim)
lemma Approx.df_loc (h: Approx F f) (hr: 0<r) (a:Test) (v:Plane) :
    Loc (fun n => df v (op r a (F n))) (df v (op r a f)) := by
  simp_rw [op_d_fun hr a le_top (h.mem _),op_d_fun hr a le_top h.top]
  exact (h.op_loc hr _).smul _
lemma Approx.dd_loc (h: Approx F f) (hr: 0<r) (a:Test) (v:Plane) :
    Loc (fun n => df v (df v (op r a (F n)))) (df v (df v (op r a f))) := by
  simp_rw [op_d_fun hr a le_top (h.mem _),op_d_fun hr a le_top h.top,
    df_smul (op_C1 hr _ le_top (h.mem _)),df_smul (op_C1 hr _ le_top h.top)]
  exact (h.df_loc hr _ v).smul _
def lap (f:SF): SF := fun x => ∑ i, df (e i) (df (e i) f) x
def heatMean (d:ℝ) (f:SF) (x:Plane) :=
  ∑ i, face ((d/2) • e i) (face ((d/2) • e i) (df (e i) (df (e i) f))) x
lemma heat_mean (hr: 0<r) (a:Test) (hf: MemLp f ⊤) (w τ:ℝ) (x:Plane) :
    (op r a ((diffusion w).act f) x - op r a f x)/τ =
      w^2/(4*τ)*heatMean w (op r a f) x := by
  rw [op_heat_comm hr a le_top hf,diff_formula,heatMean,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [offset,central_second (op_C1 hr a le_top hf) x (e _) w
    (op_df_C1 hr a le_top hf _)]
  ring
lemma Approx.heat_lim (h: Approx F f) (hr: 0<r) (a:Test) {w τ: ℕ → ℝ}
    (hw: Tendsto w atTop (𝓝 0)) {c:ℝ}
    (hk: Tendsto (fun n => w n ^ 2/(4*τ n)) atTop (𝓝 c)) (x:Plane) :
    Tendsto (fun n => (op r a ((diffusion (w n)).act (F n)) x - op r a (F n) x)/τ n)
      atTop (𝓝 (c*lap (op r a f) x)) := by
  have hd (i:Fin 2): Tendsto (fun n => (w n/2) • e i) atTop (𝓝 0) := by
    simpa using (hw.div_const 2).smul_const (e i)
  simp_rw [heat_mean hr a (h.mem _)]
  exact hk.mul (tendsto_finsetSum Finset.univ fun i _ =>
    (((h.dd_loc hr a (e i)).face_lim (hd i)).face_lim (hd i)).point x)
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
def move (N:ℕ) (t:ℝ) := d.path N (d.tick N t)
def vel (N:ℕ) (t:ℝ) := d.U N (d.tick N t)
def flux (N:ℕ) (t:ℝ) := (d.grid N).field (d.vel N t)
lemma width_lim: Tendsto (fun N => (d.grid N).width) atTop (𝓝 0) := by
  simpa [Mesh.width,grid] using (d.tau_lim.const_mul (4*d.κ)).sqrt
lemma path_ratio: Tendsto (fun N => (d.grid N).h^2/(4*(d.grid N).τ)) atTop (𝓝 0) := by
  have he (N:ℕ): (d.grid N).h^2/(4*(d.grid N).τ) = meshSize N/4 := by
    have := mesh_pos N
    simp only [grid]
    field_simp
  simp_rw [he]
  simpa using mesh_lim.div_const 4
lemma heat_ratio: Tendsto (fun N => (d.grid N).width^2/(4*(d.grid N).τ)) atTop (𝓝 d.κ) := by
  apply tendsto_const_nhds.congr
  intro N
  rw [Mesh.width_sq]
  have := (d.grid N).tpos
  change d.κ = 4*d.κ*(d.grid N).τ/_
  field_simp
lemma step_lim (t:ℝ) (i: Side) :
    Tendsto (fun N => (d.move N t).P.d i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact d.h_lim.congr fun n => by
    change (d.grid n).h = ‖-stepD (d.grid n).h i‖
    rw [norm_neg,stepD_norm (d.grid n).hpos.le]
end
end Datum
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma flux_lim (t:ℝ) (i:Fin 2) :
    Approx (fun n => d.flux (l.φ n) t i) (component (l.u t) i) := by
  let T := max t 0
  have ht (N:ℕ): d.time N (d.tick N t)≤T := d.tick_le _ _
  have hd (N:ℕ) := (d.grid N).drift (d.vel N t)
  refine ⟨fun _ => (hd _).cont _,⟨d.speedCap T,fun n => bound_unif ((hd _).cont i) ?_⟩,
    fun x => ?_, ((EuclideanSpace.proj i: Plane →L[ℝ] ℝ).continuous.comp
      (joint_slice l.joint_u t))⟩
  · intro x
    exact ((hd _).mag i x).trans (((d.grid _).cap_le _).trans (d.uniform_speed (ht _)).le)
  have h: Tendsto (fun N => d.flux N t i x - d.vel N t x i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun N => d.gradCap T*(d.grid N).h) ?_ (by simpa using d.h_lim.const_mul (d.gradCap T))
    filter_upwards [d.cfl_eventually T] with N hN
    unfold flux vel
    rw [hN _ (ht N)]
    exact flux_close (d.state_velocity _ _).1 (d.uniform_grad_pt (ht N)) (d.grid N).hpos.le i x
  have hm := ((EuclideanSpace.proj i: Plane →L[ℝ] ℝ).continuous.tendsto _).comp (l.v_seq t x)
  have h' := (h.comp l.strict.tendsto_atTop).add hm
  rw [zero_add] at h'
  exact h'.congr fun n => sub_add_cancel _ _
lemma snap_lim {x:Plane} {y: ℕ → Plane} (t:ℝ) (hy: Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => d.snaps (l.φ n) (t,y n)) atTop (𝓝 (l.val (t,x))) := by
  have h := d.snap_close l.strict.tendsto_atTop (tendsto_const_nhds (x := t) |>.prodMk_nhds hy)
  simpa using h.add (l.conv (t,x))
lemma fst_lim (t:ℝ) :
    Approx (fun n => (d.frames (l.φ n) t).1) (l.z t).1 :=
  ⟨fun _ => (d.frames_cont _ _).1,
    ⟨_,fun _ => (d.frames_bdd _ le_top d.ztop (le_max_right _ _) (le_max_left t _)).1⟩,
    fun x => (l.conv (t,x)).fst_nhds,(l.c_z t).1⟩
lemma snd_lim (t:ℝ) :
    Approx (fun n => (d.frames (l.φ n) t).2) (l.z t).2 :=
  ⟨fun _ => (d.frames_cont _ _).2,
    ⟨_,fun _ => (d.frames_bdd _ le_top d.ztop (le_max_right _ _) (le_max_left t _)).2⟩,
    fun x => (l.conv (t,x)).snd_nhds,(l.c_z t).2⟩
lemma adv_snd (t:ℝ) :
    Approx (fun n => (d.move (l.φ n) t).P.act (d.frames (l.φ n) t).2) (l.z t).2 := by
  have h := l.snd_lim t
  have hn: Near (fun n => (d.frames (l.φ n) t).2) (l.z t).2 :=
    fun {_ _} hy => (l.snap_lim t hy).snd_nhds
  exact ⟨fun n => Walk.act_cont _ (h.c n),
    ⟨_,fun n => Walk.contract _ le_top (h.b.choose_spec n)⟩,
    hn.act _ (fun i => (d.step_lim t i).comp l.strict.tendsto_atTop), h.cont⟩
end
end Datum.Limit
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
def fluxMean (N:ℕ) (t r:ℝ) (a:Test) (f:SF) (x:Plane) :=
  ∑ i, face (offset (d.grid N).h i) (df (e i) (op r a (d.flux N t i*f))) x
lemma drift_mean {r:ℝ} (hr: 0<r) (t:ℝ) (a:Test) {f:SF} (hf: MemLp f ⊤)
    (N:ℕ) (x:Plane) :
    (op r a ((d.move N t).P.act f) x - op r a f x)/(d.grid N).τ =
      (op r a ((diffusion (d.grid N).h).act f) x - op r a f x)/(d.grid N).τ -
        d.fluxMean N t r a f x := by
  let g := d.grid N
  let v := d.vel N t
  let V := d.flux N t
  have hd: Drift g.h (g.cap v) (lip v) V := g.drift v
  have hc := g.cfl v
  have he (i:Fin 2) :
      farDiff (offset g.h i) (op r a (V i*f)) x =
      (2*g.h)*face (offset g.h i) (df (e i) (op r a (V i*f))) x :=
    by
      simp only [farDiff,shift,Pi.sub_apply,← sub_eq_add_neg]
      exact center_ftc (op_C1 hr a le_top (hd.vm (tight hf) i).mem) x (e i) g.h
  change (op r a ((advection hd hc).rev.act f) x - op r a f x)/g.τ = _
  rw [op_adv hr a le_top hf hd hc,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    he 0,he 1,op_heat_comm hr a le_top hf,fluxMean,Fin.sum_univ_two]
  have := g.hpos
  have := g.tpos
  change _ = ((diffusion g.h).act (op r a f) x - op r a f x)/g.τ -
      (face (offset g.h 0) (df (e 0) (op r a (V 0*f))) x +
        face (offset g.h 1) (df (e 1) (op r a (V 1*f))) x)
  field_simp
  ring
end
end Datum
section
variable {F G: ℕ → SF} {f g:SF} {r:ℝ}
section
def convDiv (r:ℝ) (a:Test) (u:VF) (f:SF) (x:Plane) :=
  ∑ i, df (e i) (op r a (component u i*f)) x
def rhs (r:ℝ) (a:Test) (u:VF) (c b:ℝ) (f w:SF) (x:Plane) :=
  c*lap (op r a f) x - convDiv r a u f x + b*op r a w x
namespace Datum.Limit
variable {d:Datum} (l: Limit d)
lemma drift_lim (t:ℝ) (hf: Approx F f) (hr: 0<r) (a:Test) (x:Plane) :
    Tendsto (fun n =>
      (op r a ((d.move (l.φ n) t).P.act (F n)) x - op r a (F n) x)/(d.grid (l.φ n)).τ)
        atTop (𝓝 (-convDiv r a (l.u t) f x)) := by
  have h0 := hf.heat_lim hr a (d.h_lim.comp l.strict.tendsto_atTop)
    (d.path_ratio.comp l.strict.tendsto_atTop) x
  have hi (i:Fin 2): Tendsto (fun n => offset (d.grid (l.φ n)).h i) atTop (𝓝 0) := by
    simpa [offset] using (d.h_lim.comp l.strict.tendsto_atTop).smul_const (e i)
  have h1: Tendsto (fun n => d.fluxMean (l.φ n) t r a (F n) x) atTop
      (𝓝 (convDiv r a (l.u t) f x)) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      ((((l.flux_lim t i).mul hf).df_loc hr a (e i)).face_lim (hi i)).point x
  simp_rw [d.drift_mean hr t a (hf.mem _)]
  simpa only [zero_mul,zero_sub,Function.comp_apply] using h0.sub h1
lemma heated_lim (t:ℝ) (hr: 0<r) (a:Test) (x:Plane) :
    Tendsto (fun n =>
      let N := l.φ n
      let f := (d.frames N t).2
      let s := d.move N t
      (op r a (s.H.act (s.P.act f)) x - op r a f x)/(d.grid N).τ)
      atTop (𝓝 (d.κ*lap (op r a (l.z t).2) x - convDiv r a (l.u t) (l.z t).2 x)) := by
  have h0 := (l.adv_snd t).heat_lim hr a (d.width_lim.comp l.strict.tendsto_atTop)
    (d.heat_ratio.comp l.strict.tendsto_atTop) x
  have h := h0.add (l.drift_lim t (l.snd_lim t) hr a x)
  rw [← sub_eq_add_neg] at h
  exact h.congr fun n => by
    simp only [Function.comp_apply,← add_div,sub_add_sub_cancel]
    rfl
end Datum.Limit
end
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
def changeRate (N:ℕ) (f: ℕ → ℝ) (s:ℝ) :=
  let j := d.tick N s
  (f (j+1)-f j)/(d.grid N).τ
lemma tick_on {s:ℝ} (hs: s ∈ Ico (d.time N n) (d.time N (n+1))) :
    d.tick N s = n := by
  have hp := (d.grid N).tpos
  exact (Nat.floor_eq_iff (div_nonneg ((d.time_nn N n).trans hs.1) hp.le)).mpr
    ⟨(le_div_iff₀ hp).mpr hs.1,(div_lt_iff₀ hp).mpr (by simpa [time] using hs.2)⟩
lemma rate_integral (N:ℕ) (f: ℕ → ℝ) (n:ℕ) :
    IntegrableOn (d.changeRate N f) (Ico 0 (d.time N n)) ∧
    (∫ s in Ico 0 (d.time N n), d.changeRate N f s) = f n - f 0 := by
  induction n with
  | zero => simp [time]
  | succ n ih =>
    let S := Ico (d.time N n) (d.time N (n+1))
    let c := (f (n+1)-f n)/(d.grid N).τ
    have he: EqOn (fun _ => c) (d.changeRate N f) S := by
      intro s hs
      simp only [changeRate,d.tick_on hs,c]
    have hi: IntegrableOn (d.changeRate N f) S :=
      (integrableOn_const (C := c) (s := S) (by unfold S; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).congr_fun he measurableSet_Ico
    have hp := (d.grid N).tpos
    have hm := d.time_mono N (Nat.le_succ n)
    rw [← Ico_union_Ico_eq_Ico (d.time_nn N n) hm]
    refine ⟨ih.1.union hi,?_⟩
    rw [setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico ih.1 hi, ih.2,
      setIntegral_congr_fun measurableSet_Ico he.symm, setIntegral_const,Real.volume_real_Ico_of_le hm,
      time_succ,add_sub_cancel_left,smul_eq_mul]
    unfold c
    field_simp
    ring
lemma change_int {φ: ℕ → ℕ} (hφ: StrictMono φ) {f: ℕ → ℕ → ℝ} {g R: ℝ → ℝ}
    (h0: ∀ s, Tendsto (fun n => f n (d.tick (φ n) s)) atTop (𝓝 (g s)))
    (h1: ∀ s, Tendsto (fun n => d.changeRate (φ n) (f n) s) atTop (𝓝 (R s)))
    (hT: 0≤T) (hM: 0≤M)
    (hb: ∀ n s, s≤T → ‖d.changeRate (φ n) (f n) s‖ ≤ M) :
    g T - g 0 = ∫ s in (0:ℝ)..T, R s := by
  let k n := d.tick (φ n) T
  let t n := d.time (φ n) (k n)
  let S n := Ico 0 (t n)
  let F n := (S n).indicator (d.changeRate (φ n) (f n))
  have hs (n): S n ⊆ Ico 0 T := Ico_subset_Ico_right (d.tick_bound _ hT le_rfl)
  have hi n: Integrable (F n) :=
    (integrable_indicator_iff (show MeasurableSet (S n) from measurableSet_Ico)).mpr
      (d.rate_integral _ _ (k n)).1
  have he n: (∫ s in Ico 0 T, F n s) = f n (k n) - f n 0 := by
    unfold F; rw [setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr (hs n)]
    exact (d.rate_integral _ _ _).2
  have ha := ae_restrict_mem (μ := (volume: Measure ℝ)) (measurableSet_Ico (a := 0) (b := T))
  have hlim: Tendsto (fun n => ∫ s in Ico 0 T, F n s) atTop (𝓝 (∫ s in Ico 0 T, R s)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hi n).1.restrict) (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      (fun n => ha.mono fun s hs' => ?_) (ha.mono fun s hs' => ?_)
    · by_cases h: s ∈ S n
      · unfold F; rw [indicator_of_mem h]; exact hb n s hs'.2.le
      · unfold F; rw [indicator_of_notMem h,norm_zero]; exact hM
    · refine (h1 s).congr' ?_
      filter_upwards [(d.tau_lim.comp hφ.tendsto_atTop).eventually
        (gt_mem_nhds (sub_pos.mpr hs'.2))] with n hn
      have h: s ∈ S n := ⟨hs'.1, by
        change (d.grid (φ n)).τ<T-s at hn
        unfold t k
        linarith only [hn,d.tick_lower (φ n) T]⟩
      exact (indicator_of_mem h _).symm
  rw [intervalIntegral.integral_of_le hT,← integral_Ico_eq_integral_Ioc]
  simp_rw [he] at hlim
  have hh := (h0 T).sub (h0 0)
  simp_rw [d.tick_zero] at hh
  exact tendsto_nhds_unique hh hlim
def rateG (N:ℕ) (r:ℝ) (a:Test) (x:Plane) :=
  d.changeRate N (fun k => op r a (d.Z N k).1 x)
def rateY (N:ℕ) (r:ℝ) (a:Test) (x:Plane) :=
  d.changeRate N (fun k => op r a (d.Z N k).2 x)
lemma rate_bounds (N:ℕ) {r:ℝ} (hr: 0<r) (a:Test) (x:Plane) (hT: 0≤T)
    {s:ℝ} (hs: s≤T) :
    ‖d.rateG N r a x s‖ ≤ |d.stepC T r a| ∧ ‖d.rateY N r a x s‖ ≤ |d.stepC T r a| := by
  have h := d.one_jump hr a (d.tick_bound N hT hs) x
  dsimp only [Prod.norm_def,Prod.fst_sub, Prod.snd_sub] at h
  have hp := (d.grid N).tpos
  unfold rateG rateY changeRate
  dsimp only
  simp only [norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  rw [mul_comm]
  exact max_le_iff.mp (h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le))
lemma src_rate {r:ℝ} (hr: 0<r) (a:Test) (x:Plane)
    (N:ℕ) (s:ℝ) (f g:SF) (hf: MemLp f ⊤) :
    (op r a (f + (d.move N s).rate • spin (d.frames N s)) x - op r a g x)/(d.grid N).τ =
      (op r a f x - op r a g x)/(d.grid N).τ + d.b*op r a (spin (d.frames N s)) x := by
  have hh: MemLp (spin (d.frames N s)) ⊤ := d.wlp le_top d.ztop N _
  rw [op_add hr a le_top hf (hh.const_smul _),Pi.add_apply,op_smul,Pi.smul_apply,smul_eq_mul,
    show (d.move N s).rate = (d.grid N).τ*d.b from rfl]
  have := (d.grid N).tpos
  field_simp
  ring
end
end Datum
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma spin_seq (t:ℝ) (hr: 0<r) (a:Test) (x:Plane) :
    Tendsto (fun n => d.b*op r a (spin (d.frames (l.φ n) t)) x) atTop
      (𝓝 (d.b*op r a (l.w t) x)) :=
  ((((l.fst_lim t).sub (l.snd_lim t)).op_loc hr a).point x).const_mul _
lemma rateG_lim (t:ℝ) (hr: 0<r) (a:Test) (x:Plane) :
    Tendsto (fun n => d.rateG (l.φ n) r a x t) atTop
      (𝓝 (rhs r a (l.u t) 0 d.b (l.z t).1 (l.w t) x)) := by
  rw [rhs,zero_mul,zero_sub]
  apply ((l.drift_lim t (l.fst_lim t) hr a x).add (l.spin_seq t hr a x)).congr
  intro n
  let hs := d.move (l.φ n) t
  have h := d.src_rate hr a x (l.φ n) t _ (d.frames (l.φ n) t).1
    (hs.P.act_mem ((l.fst_lim t).mem n))
  unfold rateG changeRate
  dsimp only
  rw [d.z_succ]
  exact h.symm
lemma rateY_lim (t:ℝ) (hr: 0<r) (a:Test) (x:Plane) :
    Tendsto (fun n => d.rateY (l.φ n) r a x t) atTop
      (𝓝 (rhs r a (l.u t) d.κ d.b (l.z t).2 (l.w t) x)) := by
  apply ((l.heated_lim t hr a x).add (l.spin_seq t hr a x)).congr
  intro n
  let hs := d.move (l.φ n) t
  have h := d.src_rate hr a x (l.φ n) t _ (d.frames (l.φ n) t).2
    (hs.H.act_mem (hs.P.act_mem ((l.snd_lim t).mem n)))
  unfold rateY changeRate
  dsimp only
  rw [d.z_succ]
  exact h.symm
end
end Datum.Limit
section
structure Evolution (u:Velocity) (c b:ℝ) (f w:Rotation): Prop where
  cont: Continuous (joint f)
  bound: TimeBound f
  law: ∀ {r:ℝ}, 0<r → ∀ (a:Test) (x:Plane) (t:ℝ), 0≤t →
    op r a (f t) x - op r a (f 0) x = ∫ s in (0:ℝ)..t, rhs r a (u s) c b (f s) (w s) x
namespace Datum.Limit
variable {d:Datum} (l: Limit d)
def G (t:ℝ) := (l.z t).1
def Y (t:ℝ) := (l.z t).2
lemma evolveG: Evolution l.u 0 d.b l.G l.w := by
  refine ⟨l.cont.fst,fun _ hT =>
    ⟨_,fun _ ht => (l.bound_z le_top d.ztop hT ht).1⟩,?_⟩
  intro r hr a x t ht
  exact d.change_int l.strict (f := fun n k => op r a (d.Z (l.φ n) k).1 x)
    (g := fun t => op r a (l.G t) x)
    (fun s => ((l.fst_lim s).op_loc hr a).point x) (fun s => l.rateG_lim s hr a x)
    ht (abs_nonneg (d.stepC t r a)) (fun _ _ hs => (d.rate_bounds _ hr a x ht hs).1)
lemma evolveY: Evolution l.u d.κ d.b l.Y l.w := by
  refine ⟨l.cont.snd,fun _ hT =>
    ⟨_,fun _ ht => (l.bound_z le_top d.ztop hT ht).2⟩,?_⟩
  intro r hr a x t ht
  exact d.change_int l.strict (f := fun n k => op r a (d.Z (l.φ n) k).2 x)
    (g := fun t => op r a (l.Y t) x)
    (fun s => ((l.snd_lim s).op_loc hr a).point x) (fun s => l.rateY_lim s hr a x)
    ht (abs_nonneg (d.stepC t r a)) (fun _ _ hs => (d.rate_bounds _ hr a x ht hs).2)
lemma time_w: TimeBound l.w :=
  fun _ hT => ⟨_,fun _ ht => ((l.bound_z le_top d.ztop hT ht).spin le_top)⟩
end Datum.Limit
end
section
variable {u:Velocity} {f g w:Rotation} {c b r:ℝ}
structure FieldOK {E:Type} [NormedAddCommGroup E] (f: ℝ → Plane → E): Prop where
  cont: Continuous (joint f)
  bound: TimeBound f
lemma FieldOK.mul (hf: FieldOK f) (hg: FieldOK g): FieldOK (fun t => f t*g t) := by
  refine ⟨hf.cont.mul hg.cont, fun T hT => ?_⟩
  obtain ⟨_,ha⟩ := hf.bound T hT
  obtain ⟨_,hb⟩ := hg.bound T hT
  exact ⟨_,fun t ht => (ha t ht).mul (hb t ht)⟩
lemma FieldOK.comp (hu: FieldOK u) (i:Fin 2) :
    FieldOK (fun t => component (u t) i) := by
  have hc := (EuclideanSpace.proj i: Plane →L[ℝ] ℝ).continuous.comp hu.cont
  refine ⟨hc,fun T hT => ?_⟩
  obtain ⟨B,hB⟩ := hu.bound T hT
  exact ⟨B,fun t ht => bound_unif ((EuclideanSpace.proj i: Plane →L[ℝ] ℝ).continuous.comp
    (joint_slice hu.cont t)) (fun x => (PiLp.norm_apply_le _ _).trans
      ((hB t ht).at_of_cont (joint_slice hu.cont t) x))⟩
lemma FieldOK.smul (hf: FieldOK f) (r:ℝ): FieldOK (fun t => r • f t) := by
  refine ⟨continuous_const.smul hf.cont,fun T hT => ?_⟩
  obtain ⟨_,h⟩ := hf.bound _ hT
  exact ⟨_,fun t ht => (h t ht).smul r⟩
lemma FieldOK.conv (hf: FieldOK f) (hr: 0<r) (a:Test) :
    FieldOK (fun t => op r a (f t)) := ⟨op_joint hf.cont hf.bound hr a,hf.bound.op hr a⟩
lemma FieldOK.dconv (hf: FieldOK f) (hr: 0<r) (a:Test) (v:Plane) :
    FieldOK (fun t => df v (op r a (f t))) := by
  simp_rw [op_d_fun hr a le_top (hf.bound.top _)]
  exact (hf.conv hr _).smul _
lemma FieldOK.ddconv (hf: FieldOK f) (hr: 0<r) (a:Test) (v v':Plane) :
    FieldOK (fun t => df v' (df v (op r a (f t)))) := by
  simp_rw [op_d_fun hr a le_top (hf.bound.top _),df_smul (op_C1 hr _ le_top (hf.bound.top _))]
  exact (hf.dconv hr _ _).smul _
lemma Evolution.field (h: Evolution u c b f w): FieldOK f := ⟨h.cont,h.bound⟩
lemma Evolution.rhs_cont (h: Evolution u c b f w) (hu: FieldOK u) (hw: FieldOK w)
    (hr: 0<r) (a:Test) :
    Continuous (joint (fun t => rhs r a (u t) c b (f t) (w t))) := by
  have hl (i:Fin 2) := (h.field.ddconv hr a (e i) (e i)).cont
  have hv (i:Fin 2) := (((hu.comp i).mul h.field).dconv hr a (e i)).cont
  change Continuous (fun z: SpaceTime => rhs r a (u z.1) c b (f z.1) (w z.1) z.2)
  simp only [rhs,lap,convDiv,Fin.sum_univ_two]
  exact ((continuous_const.mul ((hl 0).add (hl 1))).sub ((hv 0).add (hv 1))).add
    (continuous_const.mul (hw.conv hr a).cont)
lemma joint_time {E:Type} [TopologicalSpace E] {m: ℝ → Plane → E}
    (hm: Continuous (joint m)) (x:Plane): Continuous (fun s => m s x) :=
  hm.comp (continuous_id.prodMk (continuous_const (y := x)))
lemma Evolution.time_deriv (h: Evolution u c b f w) (hu: FieldOK u) (hw: FieldOK w)
    (hr: 0<r) (a:Test) (x:Plane) {t:ℝ} (ht: 0<t) :
    HasDerivAt (fun s => op r a (f s) x) (rhs r a (u t) c b (f t) (w t) x) t := by
  have hc: Continuous (fun s => rhs r a (u s) c b (f s) (w s) x) :=
    joint_time (h.rhs_cont hu hw hr a) x
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  apply (hd.add_const (op r a (f 0) x)).congr_of_eventuallyEq
  filter_upwards [le_mem_nhds ht] with s hs
  exact sub_eq_iff_eq_add.mp (h.law hr a x s hs)
lemma X1_of_df (hf: Continuous (joint f)) (hd: ∀ t, ContDiff ℝ 1 (f t))
    (hg: ∀ i, Continuous (joint (fun t => df (e i) (f t)))) :
    X1 (joint f) (fun i => joint (fun t => df (e i) (f t))) := by
  refine ⟨hf.continuousOn, fun i => (hg i).continuousOn,?_⟩
  intro j z _
  have h1: HasDerivAt (fun r: ℝ => z.2 + r • e j) (e j) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (e j)).const_add z.2)
  have dh: HasFDerivAt (f z.1) (fderiv ℝ (f z.1) z.2) (z.2 + (0:ℝ) • e j) := by
    rw [zero_smul,add_zero]
    exact ((hd z.1).differentiable one_ne_zero _).hasFDerivAt
  simp only [joint,sv,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
  exact dh.comp_hasDerivAt 0 h1
lemma FieldOK.xop (hf: FieldOK f) (hr: 0<r) (a:Test) :
    X1 (joint (fun t => op r a (f t))) (fun i => joint (fun t => df (e i) (op r a (f t)))) :=
  X1_of_df (hf.conv hr a).cont (fun t => op_C1 hr a le_top (hf.bound.top t))
    (fun i => (hf.dconv hr a (e i)).cont)
lemma FieldOK.xdop (hf: FieldOK f) (hr: 0<r) (a:Test) (v:Plane) :
    X1 (joint (fun t => df v (op r a (f t))))
      (fun i => joint (fun t => df (e i) (df v (op r a (f t))))) :=
  X1_of_df (hf.dconv hr a v).cont (fun t => op_df_C1 hr a le_top (hf.bound.top t) _)
    (fun i => (hf.ddconv hr a v (e i)).cont)
lemma Evolution.tibp (h: Evolution u c b f w) (hu: FieldOK u) (hw: FieldOK w)
    (hr: 0<r) (a:Test) {θ:Scalar} (ht: IsTestFunction θ) :
    SameIntegral (fun z => op r a (f z.1) z.2*dt θ z)
      (fun z => -(rhs r a (u z.1) c b (f z.1) (w z.1) z.2*θ z)) := by
  have hc := (h.field.conv hr a).cont.continuousOn (s := posTime)
  have hi := test_mul_int ht (h.rhs_cont hu hw hr a).continuousOn
  have hj := test_mul_int (dir_test ht timeVec) hc
  refine ⟨hj,hi.neg,?_⟩
  rw [integral_neg]
  refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume: Measure ℝ).prod (volume: Measure Plane))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := joint (fun t => op r a (f t)))
    (f' := joint (fun t => rhs r a (u t) c b (f t) (w t))) (g := θ) (g' := dt θ) (v := timeVec)
    hi hj (test_mul_int ht hc) ?_
    (fun z _ => (ht.1.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _)
  intro z hz
  have hd := h.time_deriv hu hw hr a z.2 (show 0<z.1 from (ht.2.2 hz).1)
  change HasDerivAt (fun q: ℝ => joint (fun t => op r a (f t)) (z + q • timeVec)) _ _
  simp only [joint,timeVec,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,
    add_zero,smul_eq_mul,mul_one]
  exact HasDerivAt.comp_const_add (f := fun s => op r a (f s) z.2) z.1 0 (by rwa [add_zero])
lemma FieldOK.ibp2 (hf: FieldOK f) (hr: 0<r) (a:Test)
    {θ:Scalar} (ht: IsTestFunction θ) (i:Fin 2) :
    SameIntegral (fun z => op r a (f z.1) z.2*dx i (dx i θ) z)
      (fun z => df (e i) (df (e i) (op r a (f z.1))) z.2*θ z) := by
  have h := hf.xop hr a
  have k := hf.xdop hr a (e i)
  refine ⟨test_mul_int (dir_test (dir_test ht _) _) h.cont,
    test_mul_int ht (k.grad i),?_⟩
  have hh := x1_ibp h (dir_test ht (sv i)) i
  change _ = - (∫ z, df (e i) (op r a (f z.1)) z.2*dx i θ z) at hh
  exact hh.trans ((congrArg Neg.neg (x1_ibp k ht i)).trans (neg_neg _))
def smoothed (r:ℝ) (a:Test) (f:Rotation): Rotation := fun t => op r a (f t)
def byVel (u:Velocity) (f:Rotation) (i:Fin 2): Rotation :=
  fun t => component (u t) i*f t
def testExpr (f w:Rotation) (v: Fin 2 → Rotation) (c b:ℝ) (θ:Scalar): Scalar :=
  fun z => joint f z*dt θ z + (joint (v 0) z*dx 0 θ z + joint (v 1) z*dx 1 θ z) +
    c*(joint f z*dx 0 (dx 0 θ) z + joint f z*dx 1 (dx 1 θ) z) + b*(joint w z*θ z)
lemma Evolution.weak_sm (h: Evolution u c b f w) (hu: FieldOK u) (hw: FieldOK w)
    (hr: 0<r) (a:Test) {θ:Scalar} (ht: IsTestFunction θ) :
    (∫ z, testExpr (smoothed r a f) (smoothed r a w)
      (fun i => smoothed r a (byVel u f i)) c b θ z) = 0 := by
  have h1 (i) := ibp_pair (((hu.comp i).mul h.field).xop hr a) ht i
  have h2 (i) := h.field.ibp2 hr a ht i
  have h3 := SameIntegral.same (test_mul_int ht (hw.conv hr a).cont.continuousOn)
  have he := (((h.tibp hu hw hr a ht).add ((h1 0).add (h1 1))).add
    (((h2 0).add (h2 1)).scale c)).add (h3.scale b)
  refine (he.shift (q := fun _ => 0) (fun _ => rfl) ?_).trans (integral_zero _ _)
  intro z
  simp only [rhs,convDiv,lap,Fin.sum_univ_two,joint]
  ring
structure IntLimit (F: ℕ → Scalar) (g:Scalar): Prop where
  terms: ∀ n, Integrable (F n)
  last: Integrable g
  conv: Tendsto (fun n => ∫ z, F n z) atTop (𝓝 (∫ z, g z))
lemma IntLimit.add {F G: ℕ → Scalar} {p q:Scalar} (hf: IntLimit F p) (hg: IntLimit G q) :
    IntLimit (fun n z => F n z + G n z) (fun z => p z + q z) := by
  refine ⟨fun n => (hf.terms n).add (hg.terms n),hf.last.add hg.last,?_⟩
  simp_rw [integral_add (hf.terms _) (hg.terms _),integral_add hf.last hg.last]
  exact hf.conv.add hg.conv
lemma IntLimit.scale {F: ℕ → Scalar} {p:Scalar} (hf: IntLimit F p) (c:ℝ) :
    IntLimit (fun n z => c*F n z) (fun z => c*p z) := by
  refine ⟨fun n => (hf.terms n).const_mul _,hf.last.const_mul _,?_⟩
  simp_rw [integral_const_mul]
  exact hf.conv.const_mul _
lemma FieldOK.test_limit {χ:SF} (h: IsCutoff χ) (hf: FieldOK f)
    {θ:Scalar} (ht: IsTestFunction θ) :
    IntLimit (fun n z => op (scale n) (KS (cutT h)) (f z.1) z.2*θ z)
      (fun z => joint f z*θ z) := by
  let a := KS (cutT h)
  have hi (n:ℕ) := test_mul_int ht (hf.conv (scale_pos n) a).cont.continuousOn
  obtain ⟨T,hT⟩ := ht.2.1.isCompact.exists_bound_of_continuousOn
    (f := (Prod.fst: SpaceTime → ℝ)) continuous_fst.continuousOn
  obtain ⟨B,hB⟩ := hf.bound _ (le_max_right T 0)
  refine ⟨hi,test_mul_int ht hf.cont.continuousOn,?_⟩
  refine tendsto_integral_of_dominated_convergence (fun z => mass a*B * ‖θ z‖)
    (fun n => (hi n).1)
    ((ht.1.continuous.integrable_of_hasCompactSupport ht.2.1).norm.const_mul _)
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · by_cases hz: z ∈ tsupport θ
    · have he := (le_abs_self z.1).trans ((hT z hz).trans (le_max_left T 0))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (((b1 a.integrable).op (scale_pos n) le_top
        (hB _ he)).at_of_cont (joint_slice (hf.conv (scale_pos n) a).cont _) z.2) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · have hc := joint_slice hf.cont z.1
    have hh := low_limit h hc ((tight (hf.bound.top _)).at_of_cont hc) z.2
    exact (hh.mul_const (θ z)).congr fun n =>
      congrArg (fun g: SF => g z.2*θ z) (lowR_op h (scale_pos n) (f z.1))
def weakExpr (u:Velocity) (c b:ℝ) (f w:Rotation) (θ:Scalar): Scalar :=
  fun z => joint f z*advTest u θ z + c*joint f z*lapTest θ z + b*joint w z*θ z
lemma Evolution.weak {χ:SF} (hk: IsCutoff χ) (h: Evolution u c b f w)
    (hu: FieldOK u) (hw: FieldOK w) {θ:Scalar} (ht: IsTestFunction θ) :
    (∫ z, weakExpr u c b f w θ z) = 0 := by
  have hl (i:Fin 2) := FieldOK.test_limit hk h.field (dir_test (dir_test ht (sv i)) (sv i))
  have ha (i:Fin 2) := FieldOK.test_limit hk ((hu.comp i).mul h.field) (dir_test ht (sv i))
  have he := ((((FieldOK.test_limit hk h.field (dir_test ht timeVec)).add
    ((ha 0).add (ha 1))).add (((hl 0).add (hl 1)).scale c)).add
    ((FieldOK.test_limit hk hw ht).scale b)).conv
  have hh: weakExpr u c b f w θ = testExpr f w (byVel u f) c b θ := by
    funext z
    simp only [weakExpr,advTest,lapTest,testExpr,joint,byVel,component,Pi.mul_apply,Fin.sum_univ_two]
    ring
  rw [hh]
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr
    fun n => (h.weak_sm hu hw (scale_pos n) (KS (cutT hk)) ht).symm)
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
def m (α t:ℝ) := (d.κ/α) • l.Y t
lemma field_u: FieldOK l.u := ⟨l.joint_u,l.u_time⟩
lemma field_w: FieldOK l.w := ⟨l.joint_w,l.time_w⟩
lemma field_m (α:ℝ): FieldOK (l.m α) := l.evolveY.field.smul _
lemma m_zero (α:ℝ): l.m α 0 = (d.κ/α) • d.z.2 := by rw [m,Y,z_zero]
lemma vort_eq (z:SpaceTime): vort l.u z = joint l.w z := congrFun (l.u_curl _) _
theorem system {α:ℝ} (ha: 0<α) (hb: d.b = α^2/d.κ) :
    SatisfiesSystem α d.κ l.u (l.m α) := by
  have hk := d.hk
  rw [system_scalar_iff hk l.regular (l.field_m α).cont.continuousOn]
  refine ⟨fun t _ => l.u_sol t,fun θ ht => ?_,fun θ ht => ?_⟩
  · have he: combinedScalar α d.κ l.u (l.m α) θ = weakExpr l.u 0 d.b l.G l.w θ := by
      funext z
      simp only [combinedScalar,l.vort_eq,weakExpr,m,joint,Pi.smul_apply,smul_eq_mul,hb,w,spin,
        Pi.sub_apply,G,Y]
      field_simp
      ring
    rw [he]
    exact l.evolveG.weak d.cut l.field_u l.field_w ht
  · have he: microScalar α d.κ l.u (l.m α) θ =
        fun z => d.κ/α*weakExpr l.u d.κ d.b l.Y l.w θ z := by
      funext z
      simp only [microScalar,l.vort_eq,weakExpr,m,joint,Pi.smul_apply,smul_eq_mul,hb]
      field_simp
    rw [he,integral_const_mul,l.evolveY.weak d.cut l.field_u l.field_w ht,mul_zero]
end
end Datum.Limit
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
lemma smul_besov {s:ℝ} (h: IsCutoff χ) (hp: 1≤p)
    (hf: MemBesov χ p s f) (c:ℝ): MemBesov χ p s (c • f) :=
  map_besov h hp hf (c • ContinuousLinearMap.id ℝ ℝ)
lemma add_besov {s:ℝ} (h: IsCutoff χ) (hp: 1≤p)
    (hf: MemBesov χ p s f) (hg: MemBesov χ p s g): MemBesov χ p s (f+g) := by
  simpa using sub_besov h hp hf (smul_besov h hp hg (-1))
lemma init_q (h: IsCutoff χ) (hp: 1<p) {u:VF} (hu: ContDiff ℝ 1 u)
    (hu': MemBesov χ p (1+order p) u) (hm: MemBesov χ p (order p) f)
    (he: p = ⊤ → ∃ q, 1<q ∧ q<2 ∧ MemLp (curl u) q ∧ MemLp f q) :
    ∃ q, 1<q ∧ q ≠ ⊤ ∧ MemLp (curl u) q ∧ MemLp f q := by
  by_cases hfin: p = ⊤
  · obtain ⟨q,hq,hq',hdata⟩ := he hfin
    exact ⟨q,hq, (hq'.trans_le le_top).ne,hdata⟩
  exact ⟨p,hp,hfin,(curl_besov h hp.le hu' hu).1,hm.1⟩
lemma continuous_curl {u:VF} (hu: ContDiff ℝ 1 u): Continuous (curl u) := by
  rw [curl_eq hu]
  exact (df_cont (component_C1 hu _) _).sub (df_cont (component_C1 hu _) _)
section
variable {α κ:ℝ} {u:VF}
def initial (α κ:ℝ) (χ:SF) (u:VF) (f:SF): Duo :=
  let y := (α/κ) • reconstruct χ f
  (curl u + y, y)
lemma initial_lp (h: IsCutoff χ) (hp: 1<p) (hm: MemBesov χ p (order p) f)
    (huq: MemLp (curl u) q) (hmq: MemLp f q) (α κ:ℝ) :
    DL q (initial α κ χ u f) := by
  have he := (hmq.ae_eq (recon_ae h hp.le le_rfl hm).symm).const_smul (α/κ)
  exact ⟨huq.add he,he⟩
def prepare (α:ℝ) (hk: 0<κ) (h: IsCutoff χ) (hp: 1<p)
    (hu: ContDiff ℝ 1 u) (hs: IsDivergenceFree u)
    (hu': MemBesov χ p (1+order p) u) (hm: MemBesov χ p (order p) f)
    (hq: 1<q) (hfin: q ≠ ⊤) (huq: MemLp (curl u) q) (hmq: MemLp f q): Datum where
  χ := χ
  cut := h
  p := p
  q := q
  hp := hp
  hq := hq
  fin := hfin
  κ := κ
  hk := hk
  b := α^2/κ
  hb := by positivity
  u := u
  z := initial α κ χ u f
  uc := hu
  us := hs
  um := hu'
  zc := by
    have he: Continuous ((α/κ) • reconstruct χ f) :=
      continuous_const.smul (recon_cont h hp.le le_rfl hm)
    exact ⟨(continuous_curl hu).add he,he⟩
  zm := by
    have hy := smul_besov h hp.le (mem_ae hm (recon_ae h hp.le le_rfl hm).symm) (α/κ)
    exact ⟨add_besov h hp.le (curl_besov h hp.le hu' hu) hy,hy⟩
  zl := initial_lp h hp hm huq hmq α κ
  init := add_sub_cancel_right _ _
lemma initial_rec (ha: 0<α) (hk: 0<κ) (h: IsCutoff χ) (hp: 1<p)
    (hm: MemBesov χ p (order p) f) (u:VF) :
    (κ/α) • (initial α κ χ u f).2 =ᵐ[volume] f := by
  have he: κ/α*(α/κ)=1 := by field_simp
  simp only [initial,smul_smul,he,one_smul]
  exact recon_ae h hp.le le_rfl hm
end
end
section
open FourierTransform
section
variable {χ f g:SF} {j:ℕ}
abbrev CF := Plane → ℂ
def S (χ:SF) (j:ℕ) {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f: Plane → E) :=
  applyMultiplier (low χ j) f
lemma S_op (h: IsCutoff χ) (j:ℕ) {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f: Plane → E): S χ j f = op (scale j) (KS (cutT h)) f :=
  lowR_op h (scale_pos j) f
lemma cont_hat {f: CF} (hf: Integrable f): Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
lemma low_hat (h: IsCutoff χ) (j:ℕ) (hf: Integrable f) (x:Plane) :
    𝓕 (liftR (S χ j f)) x = (low χ j x:ℂ)*𝓕 (liftR f) x := by
  have he: liftR (S χ j f) = MeasureTheory.convolution (liftR (K (lowT h j)))
      (liftR f) (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext y
    rw [MeasureTheory.convolution_def,S,apply_cv]
    simp only [liftR,cv,smul_eq_mul,← integral_complex_ofReal,Complex.ofReal_mul]
    rfl
  have ha: Integrable (liftR (K (lowT h j))) := (K_integrable _).ofReal
  have hb: Integrable (liftR f) := hf.ofReal
  rw [he,Real.fourier_mul_convolution_eq ha hb,kernel_ft (a := lowT h j) (dil_even (cut_even h) _)]
  rfl
lemma int_S (h: IsCutoff χ) (j:ℕ) (hf: Integrable f): Integrable (S χ j f) := by
  rw [S_op h]
  exact memLp_one_iff_integrable.mp
    (op_lp (scale_pos _) (KS (cutT h)).integrable le_rfl (memLp_one_iff_integrable.mpr hf))
lemma S_hat_small (h: IsCutoff χ) (j:ℕ) (hf: Integrable f)
    (x:Plane) (hx: scale (j+1) ≤ ‖x‖): 𝓕 (liftR (S χ j f)) x = 0 := by
  rw [low_hat h j hf,low_large h j hx,Complex.ofReal_zero,zero_mul]
def Freq (r:ℝ) (a: CF) := ∀ x, r ≤ ‖x‖ → a x = 0
lemma Freq.compact {a: CF} {r:ℝ} (h: Freq r a): HasCompactSupport a :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx =>
    h x (le_of_not_ge (by simpa using hx))
lemma Freq.prod {a b: CF} {r:ℝ} (ha: Freq r a) (hb: Freq r b) :
    Freq (2*r) (MeasureTheory.convolution a b (ContinuousLinearMap.mul ℂ ℂ) volume) := by
  intro x hx
  rw [MeasureTheory.convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change a y*b (x-y) = 0
  by_cases hy: r ≤ ‖y‖
  · rw [ha _ hy,zero_mul]
  · have hz := norm_add_le (x-y) y
    rw [sub_add_cancel] at hz
    rw [hb _ (by linarith),mul_zero]
lemma freq_prod {a b: CF} {r:ℝ} (ha: Freq r (𝓕 a)) (hb: Freq r (𝓕 b))
    (hca: Continuous a) (hcb: Continuous b) (hia: Integrable a) (hib: Integrable b)
    (hi: Integrable (a*b)): Freq (2*r) (𝓕 (a*b)) := by
  let C := MeasureTheory.convolution (𝓕 a) (𝓕 b) (ContinuousLinearMap.mul ℂ ℂ) volume
  have ha' := (cont_hat hia).integrable_of_hasCompactSupport (μ := volume) ha.compact
  have hb' := (cont_hat hib).integrable_of_hasCompactSupport (μ := volume) hb.compact
  have hc: Continuous C :=
    hb.compact.continuous_convolution_right _ ha'.locallyIntegrable (cont_hat hib)
  have he: 𝓕⁻ C = a*b := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_mul_convolution_eq ha' hb',
      ← Real.fourierInv_eq_fourier_neg,← Real.fourierInv_eq_fourier_neg,
      hca.fourierInv_fourier_eq hia ha',hcb.fourierInv_fourier_eq hib hb']
    rfl
  have hi': Integrable (𝓕 C) := by
    have hh: 𝓕 C = fun x => (a*b) (-x) := by
      funext x
      rw [← he,Real.fourierInv_eq_fourier_neg,neg_neg]
    rw [hh]; exact hi.comp_neg
  rw [← he,hc.fourier_fourierInv_eq (hc.integrable_of_hasCompactSupport (ha.prod hb).compact) hi']
  exact ha.prod hb
lemma S_cont (h: IsCutoff χ) (j:ℕ) (hf: MemLp f ⊤): Continuous (S χ j f) := by
  rw [S_op h]
  exact (op_C1 (scale_pos j) _ le_top hf).continuous
lemma S_bdd (h: IsCutoff χ) (j:ℕ) {p:ℝ≥0∞} (hp: 1≤p)
    {M:ℝ} (hf: Bound p f M): Bound p (S χ j f) (mass (KS (cutT h))*M) := by
  rw [S_op h]
  exact (b1 (KS (cutT h)).integrable).op (scale_pos _) hp hf
lemma S_eq_of_freq (h: IsCutoff χ) (hc: Continuous f) (hi: Integrable f)
    (ht: MemLp f ⊤) (hh: Freq (scale j) (𝓕 (liftR f))): S χ j f = f := by
  have h1: Integrable (liftR f) := hi.ofReal
  have h2 := (cont_hat h1).integrable_of_hasCompactSupport (μ := volume) hh.compact
  have he: 𝓕 (liftR (S χ j f)) = 𝓕 (liftR f) := by
    funext x
    rw [low_hat h j hi]
    rcases le_total ‖x‖ (scale j) with hx|hx
    · rw [low_one h j hx, Complex.ofReal_one,one_mul]
    · rw [hh x hx,mul_zero]
  have h3: Continuous (liftR f) := Complex.continuous_ofReal.comp hc
  have h4: Continuous (liftR (S χ j f)) := Complex.continuous_ofReal.comp (S_cont h j ht)
  have h5: Integrable (liftR (S χ j f)) := (int_S h j hi).ofReal
  have e := congrArg (fun A: CF => 𝓕⁻ A) he
  rw [h3.fourierInv_fourier_eq h1 h2, h4.fourierInv_fourier_eq h5 (he.symm ▸ h2)] at e
  exact funext fun x => Complex.ofReal_injective (congrFun e x)
lemma low_product_i (h: IsCutoff χ) (j:ℕ) (hf: MemLp f ⊤) (hg: MemLp g ⊤)
    (hfi: Integrable f) (hgi: Integrable g) :
    S χ (j+2) (S χ j f*S χ j g) = S χ j f*S χ j g := by
  have htf := (S_bdd h j le_top (tight hf)).mem
  have htg := (S_bdd h j le_top (tight hg)).mem
  have h1 := S_cont h j hf
  have h2 := S_cont h j hg
  have h3 := int_S h j hfi
  have h4 := int_S h j hgi
  have hi: Integrable (S χ j f*S χ j g) := htf.integrable_mul (memLp_one_iff_integrable.mpr h4)
  have ht: MemLp (S χ j f*S χ j g) ⊤ := ((tight htf).mul (tight htg)).mem
  apply S_eq_of_freq h (h1.mul h2) hi ht
  have he: liftR (S χ j f*S χ j g) = liftR (S χ j f)*liftR (S χ j g) := by
    ext1 x
    simp [liftR]
  rw [he,show scale (j+2) = 2*scale (j+1) from scale_succ (j+1)]
  exact freq_prod (S_hat_small h j hfi) (S_hat_small h j hgi)
    (Complex.continuous_ofReal.comp h1) (Complex.continuous_ofReal.comp h2) h3.ofReal h4.ofReal
    (he ▸ (show Integrable (liftR (S χ j f*S χ j g)) from hi.ofReal))
lemma int_approx (h: IsCutoff χ) (hf: MemLp f ⊤) (hc: Continuous f) :
    ∃ F: ℕ → SF, Approx F f ∧ ∀ n, Integrable (F n) := by
  let F n := low χ n*f
  have hc' n: Continuous (F n) := (lowT h n).continuous.mul hc
  obtain ⟨M,hM⟩ := (cut_compact h).exists_bound_of_continuous h.1.continuous
  refine ⟨F,⟨hc',⟨_,fun n =>
    (bound_unif (u := low χ n) (lowT h n).continuous (fun _ => hM _)).mul (tight hf)⟩,
    fun x => ?_,hc⟩,fun n => (hc' n).integrable_of_hasCompactSupport
      (dil_compact (cut_compact h) (scale_pos n)).mul_right⟩
  apply tendsto_const_nhds.congr'
  have ht: Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num: 1<(2:ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ‖x‖)] with n hn
  simp only [F,Pi.mul_apply,low_one h n hn,one_mul]
lemma Approx.low {F: ℕ → SF} (hf: Approx F f) (h: IsCutoff χ) (j:ℕ) :
    Approx (fun n => S χ j (F n)) (S χ j f) := by
  refine ⟨fun n => S_cont h _ (hf.mem n),
    ⟨_, fun n => S_bdd h _ le_top (hf.b.choose_spec n)⟩,?_,S_cont h _ hf.top⟩
  simp_rw [S_op h]
  exact (hf.op_loc (scale_pos _) _).point
theorem low_product (h: IsCutoff χ) (j:ℕ) (hf: MemLp f ⊤) (hg: MemLp g ⊤)
    (hfc: Continuous f) (hgc: Continuous g) :
    S χ (j+2) (S χ j f*S χ j g) = S χ j f*S χ j g := by
  obtain ⟨F,hF,hFi⟩ := int_approx h hf hfc
  obtain ⟨G,hG,hGi⟩ := int_approx h hg hgc
  have hp := (hF.low h j).mul (hG.low h j)
  funext x
  exact tendsto_nhds_unique ((hp.low h (j+2)).lim x) ((hp.lim x).congr fun n =>
    (congrFun (low_product_i h j (hF.mem n) (hG.mem n) (hFi n) (hGi n)) x).symm)
end
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
def coordK (a:Test) (i:Fin 2): Test :=
  SchwartzMap.smulLeftCLM ℝ (EuclideanSpace.proj i: Plane →L[ℝ] ℝ) a
lemma coordK_eq (a:Test) (i:Fin 2) (x:Plane): coordK a i x = x i*a x := by
  rw [coordK,SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  rfl
lemma mod_far (hm: Modulus p f M) (hp: 1≤p) (z:Plane) :
    Bound p (farDiff z f) (2*M*‖z‖) := by
  have h := (hm z).sub (hm (-z)) hp
  rw [sub_sub_sub_cancel_right,norm_neg,← two_mul,← mul_assoc] at h
  exact h
def coordWeight (a:Test) (i:Fin 2) := 2*dmass (coordK a i) + 2*mass a
lemma coord_far (hr: 0<r) (a:Test) (d:Plane) (i:Fin 2) :
    Bound 1 (fun x: Plane => x i*farDiff d (sk r a) x) (coordWeight a i*‖d‖) := by
  have he: (fun x: Plane => x i*farDiff d (sk r a) x) =
      r⁻¹ • farDiff d (sk r (coordK a i)) - d i • twoMean d (sk r a) := by
    funext x
    simp only [sk,farDiff,twoMean,shift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,coordK_eq,
      PiLp.smul_apply,PiLp.add_apply,PiLp.neg_apply,smul_eq_mul]
    field_simp
    ring
  have hl := (b1 a.integrable).sk hr
  have hh := mod_far (sk_mod (coordK a i) hr) le_rfl d
  rw [he]
  apply ((hh.smul r⁻¹).sub (((hl.shift d).add (hl.shift (-d)) le_rfl).smul (d i)) le_rfl).mono
  rw [abs_of_pos (inv_pos.mpr hr),coordWeight,add_mul]
  apply add_le_add
  · exact le_of_eq (by field_simp)
  · rw [← two_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le d i)
      (mul_nonneg (by norm_num) (mass_nn _))
end
section
variable {E:Type} [NormedAddCommGroup E] {p q:ℝ≥0∞} {M N:ℝ} {f g: Plane → E}
lemma Bound.norm (h: Bound p f M): Bound p (fun x => ‖f x‖) M := by
  refine bound_of_en h.mem.1.norm h.nn ?_
  rw [eLpNorm_norm]
  exact h.en
lemma Bound.dom {F:Type} [NormedAddCommGroup F] (h: Bound p f M)
    {v: Plane → F} (hv: AEStronglyMeasurable v volume) (hb: ∀ x, ‖v x‖ ≤ ‖f x‖) :
    Bound p v M := bound_of_en hv h.nn ((eLpNorm_mono hb).trans h.en)
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
def weighted (a:SF) := fun y => ‖y‖*‖a y‖
def farConst (a:Test) := coordWeight a 0 + coordWeight a 1
lemma far_weight (hr: 0<r) (a:Test) (d:Plane) :
    Bound 1 (weighted (farDiff d (sk r a))) (farConst a*‖d‖) := by
  rw [farConst,add_mul]
  apply (((coord_far hr a d 0).norm).add (coord_far hr a d 1).norm le_rfl).dom
  · have hi := (b1 a.integrable).sk hr
    exact aestronglyMeasurable_id.norm.mul
      (((hi.shift d).sub (hi.shift (-d)) le_rfl).mem.1.norm)
  intro y
  simp only [weighted,Pi.add_apply,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))), ← add_mul]
  exact mul_le_mul_of_nonneg_right (plane_norm y) (norm_nonneg _)
lemma far_const_nn (a:Test): 0≤farConst a :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (dmass_nn _)) (mul_nonneg (by norm_num) (mass_nn _)))
    (add_nonneg (mul_nonneg (by norm_num) (dmass_nn _)) (mul_nonneg (by norm_num) (mass_nn _)))
lemma far_conv {a:SF} (ha: MemLp a 1) (hf: MemLp f ⊤) (d:Plane) :
    farDiff d (cv a f) = cv (farDiff d a) f := by
  have he := diff_cv ha hf d
  have hh := diff_cv ha hf (-d)
  rw [farDiff,show shift d (cv a f) - shift (-d) (cv a f) =
    (shift d (cv a f) - cv a f) - (shift (-d) (cv a f) - cv a f)
      from (sub_sub_sub_cancel_right _ _ _).symm,he,hh]
  ext x
  rw [Pi.sub_apply,cv,cv,cv,← integral_sub (ci ((shift_mem ha d).sub ha) hf x)
    (ci ((shift_mem ha (-d)).sub ha) hf x)]
  simp only [Pi.sub_apply,farDiff,← sub_smul,sub_sub_sub_cancel_right]
lemma cv_commutator {a v:SF} {L A:ℝ} (ha: MemLp a 1) (hw: Bound 1 (weighted a) A)
    (hp: 1≤p) (hf: Bound p f M) (ht: MemLp f ⊤) (hv: MemLp v ⊤)
    (hl: ∀ x z, ‖v (x+z) - v x‖ ≤ L * ‖z‖) (hL: 0≤L) :
    Bound p (cv a (v*f) - v*cv a f) (L*(A*M)) := by
  have hm: MemLp (v*f) ⊤ := ((tight hv).mul (tight ht)).mem
  have hb := (hw.cv hp hf.norm).smul L
  rw [abs_of_nonneg hL] at hb
  refine hb.dom ((cv_meas ha.1 hm.1).sub (hv.1.mul (cv_meas ha.1 ht.1))) ?_
  intro x
  rw [Pi.sub_apply,Pi.mul_apply,cv,cv,← integral_const_mul,
    ← integral_sub (ci ha hm x) ((ci ha ht x).const_mul _)]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (le_abs_self _))
  rw [Pi.smul_apply,smul_eq_mul,cv,← integral_const_mul]
  have hi := (ci ha hm x).sub ((ci ha ht x).const_mul (v x))
  refine integral_mono hi.norm ((ci hw.mem ht.norm x).const_mul L) ?_
  intro y
  have he := hl x (-y)
  rw [norm_neg,← sub_eq_add_neg] at he
  simp only [Pi.mul_apply,weighted,smul_eq_mul]
  rw [show a y*(v (x-y)*f (x-y)) - v x*(a y*f (x-y)) =
    (v (x-y)-v x)*(a y*f (x-y)) by ring,norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_right he
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans (le_of_eq (by ring))
lemma far_product {v:SF} {L:ℝ} (hp: 1≤p) (hf: Bound p f M)
    (hv: Continuous v) (hl: ∀ x z, ‖v (x+z) - v x‖ ≤ L * ‖z‖) (d:Plane) :
    Bound p (v*farDiff d f - farDiff d (v*f)) (2*L*‖d‖*M) := by
  have hn (z:Plane): Bound ⊤ (v-shift z v) (L*‖z‖) := bound_unif (hv.sub (hv.comp (continuous_id.add (continuous_const (y := z)))))
    (fun x => by rw [Pi.sub_apply,norm_sub_rev]; exact hl x z)
  have he: v*farDiff d f - farDiff d (v*f) =
      (v-shift d v)*(shift d f) - (v-shift (-d) v)*(shift (-d) f) := by
    funext x
    simp only [farDiff,Pi.sub_apply,Pi.mul_apply,shift]
    ring
  rw [he]
  apply (((hn d).mul (hf.shift d)).sub ((hn (-d)).mul (hf.shift (-d))) hp).mono
  rw [norm_neg]
  exact le_of_eq (by ring)
lemma far_comm {v:SF} {L:ℝ} (hr: 0<r) (a:Test)
    (hp: 1≤p) (hf: Bound p f M) (ht: MemLp f ⊤) (hv: MemLp v ⊤)
    (hc: Continuous v) (hl: ∀ x z, ‖v (x+z) - v x‖ ≤ L * ‖z‖) (hL: 0≤L)
    (d:Plane) :
    Bound p (op r a (farDiff d (v*f)) - farDiff d (v*op r a f))
      (‖d‖ * (farConst a + 2*mass a)*L*M) := by
  have ha := (b1 a.integrable).sk hr
  have hm: MemLp (v*f) ⊤ := ((tight hv).mul (tight ht)).mem
  have he: op r a (farDiff d (v*f)) = cv (farDiff d (sk r a)) (v*f) := by
    rw [farDiff,op_sub hr a le_top (shift_mem hm _) (shift_mem hm _),op_shift,op_shift,
      ← far_conv ha.mem hm]
    rfl
  rw [he]
  have hh := (cv_commutator (far_mem d ha.mem) (far_weight hr a d) hp hf ht hv hl hL).add
    (far_product hp (ha.cv hp hf) hc hl d) hp
  rw [far_conv ha.mem ht,sub_add_sub_cancel] at hh
  exact hh.mono (le_of_eq (by ring))
end
section
variable {χ f g:SF} {p:ℝ≥0∞} {h τ M L A B:ℝ} {V W: Fin 2 → SF}
lemma Drift.top (hd: Drift h M L V) (i:Fin 2): MemLp (V i) ⊤ :=
  (bound_unif (hd.cont i) (hd.mag i)).mem
def commC (hc: IsCutoff χ) := farConst (KS (cutT hc)) + 2*mass (KS (cutT hc))
lemma commC_nn (hc: IsCutoff χ): 0≤commC hc :=
  add_nonneg (far_const_nn _) (mul_nonneg (by norm_num) (mass_nn _))
def commutator (χ:SF) (j:ℕ) (h:ℝ) (V: Fin 2 → SF) (f:SF) :=
  S χ j (advDiff h V f) - advDiff h V (S χ j f)
lemma adv_high (hc: IsCutoff χ) (hd: Drift h M L V) (hh: 0≤h) (hl: 0≤L)
    (hp: 1≤p) (hf: Bound p f A) (ht: MemLp f ⊤) (j:ℕ) :
    Bound p (commutator χ j h V f) (2*h*(commC hc*L*A)) := by
  let a := KS (cutT hc)
  have hm (i) := far_mem (offset h i) (hd.vm (tight ht) i).mem
  have h1 (i) := far_comm (scale_pos j) a hp hf ht (hd.top i) (hd.cont i) (hd.lip i) hl (offset h i)
  rw [commutator,S_op hc,S_op hc,advDiff,advDiff,op_add (scale_pos _) a le_top (hm 0) (hm 1),
    add_sub_add_comm]
  refine ((h1 0).add (h1 1) hp).mono ?_
  rw [offset_norm hh,offset_norm hh]
  exact le_of_eq (by unfold commC a; ring)
lemma S_far (hc: IsCutoff χ) (ht: MemLp f ⊤) (d:Plane) (j:ℕ) :
    S χ j (farDiff d f) = farDiff d (S χ j f) := by
  rw [S_op hc, S_op hc, farDiff,farDiff,op_sub (scale_pos _) _ le_top
    (shift_mem ht _) (shift_mem ht _),op_shift,op_shift]
lemma S_sum (hc: IsCutoff χ) (hf: MemLp f ⊤) (hg: MemLp g ⊤) (j:ℕ) :
    S χ j (f+g) = S χ j f + S χ j g := by
  simp_rw [S_op hc,op_add (scale_pos _) _ le_top hf hg]
lemma S_sub (hc: IsCutoff χ) (hf: MemLp f ⊤) (hg: MemLp g ⊤) (j:ℕ) :
    S χ j (f-g) = S χ j f - S χ j g := by
  simp_rw [S_op hc,op_sub (scale_pos _) _ le_top hf hg]
def remainder (χ:SF) (j:ℕ) {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f: Plane → E) :=
  f - S χ j f
def smoothV (χ:SF) (j:ℕ) (V: Fin 2 → SF) := fun i => S χ j (V i)
lemma top_S (hc: IsCutoff χ) (hf: MemLp f ⊤) (j:ℕ) :
    MemLp (S χ j f) ⊤ := (S_bdd hc _ le_top (tight hf)).mem
lemma rem_top (hc: IsCutoff χ) (hf: MemLp f ⊤) (j:ℕ) :
    MemLp (remainder χ j f) ⊤ := hf.sub (top_S hc hf j)
lemma S_repro (hc: IsCutoff χ) (hf: MemLp f ⊤) {j k:ℕ} (hjk: j<k) :
    S χ k (S χ j f) = S χ j f := by
  refine apply_nested le_top hf (A := lowT hc k) (B := lowT hc j) (C := lowT hc j)
    (dil_even (cut_even hc) _) (dil_even (cut_even hc) _) (dil_even (cut_even hc) _) ?_
  intro x
  change low χ k x*low χ j x = low χ j x
  rcases le_total ‖x‖ (scale (j+1)) with hx|hx
  · have he: scale (j+1)≤scale k := pow_le_pow_right₀ (by norm_num) hjk
    rw [low_one hc k (hx.trans he),one_mul]
  · rw [low_large hc j hx,mul_zero]
lemma adv_low (hc: IsCutoff χ) (hd: Drift h M L V) (hf: MemLp f ⊤)
    (hfc: Continuous f) (j:ℕ) :
    commutator χ (j+2) h (smoothV χ j V) (S χ j f) = 0 := by
  have hh (i:Fin 2): MemLp (smoothV χ j V i*S χ j f) ⊤ :=
    ((tight (top_S hc (hd.top i) j)).mul (tight (top_S hc hf j))).mem
  have he (i:Fin 2): S χ (j+2) (smoothV χ j V i*S χ j f) = smoothV χ j V i*S χ j f :=
    low_product hc j (hd.top i) hf (hd.cont i) hfc
  rw [commutator,S_repro hc hf (by omega: j<j+2), advDiff,
    S_sum hc (far_mem _ (hh 0)) (far_mem _ (hh 1)),S_far hc (hh 0),S_far hc (hh 1),
    he 0,he 1,sub_self]
lemma smooth_sol (hc: IsCutoff χ) (hd: Drift h M L V) (j:ℕ) :
    Solenoidal h (smoothV χ j V) := by
  have hz: farDiff (offset h 0) (V 0) + farDiff (offset h 1) (V 1) = 0 := by
    ext x
    simpa only [Fin.sum_univ_two,farDiff,shift,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,
      ← sub_eq_add_neg] using hd.sol x
  have hh := congrArg (S χ j) hz
  rw [S_sum hc (far_mem _ (hd.top 0)) (far_mem _ (hd.top 1)),
    S_far hc (hd.top 0), S_far hc (hd.top 1),show S χ j (0:SF) = 0 by
      ext; simp [S,applyMultiplier]] at hh
  intro x
  simpa only [Fin.sum_univ_two,smoothV,farDiff,shift,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,
    ← sub_eq_add_neg] using congrFun hh x
lemma advDiff_tail (hv: Solenoidal h V) (hh: 0≤h) (hp: 1≤p)
    (hf: Modulus ⊤ f L) (hb: ∀ i, Bound p (V i) B) :
    Bound p (advDiff h V f) (4*h*L*B) := by
  let Q := fun (i:Fin 2) (z:Plane) => (shift z f - f)*shift z (V i)
  let A := fun i => Q i (offset h i) - Q i (-offset h i)
  have he: advDiff h V f = A 0 + A 1 := by
    funext x
    have hs := hv x
    rw [Fin.sum_univ_two] at hs
    simp only [advDiff,farDiff,shift,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Q,A,← sub_eq_add_neg]
    linear_combination f x*hs
  have ha (i:Fin 2): Bound p (A i) (L*h*B + L*h*B) := by
    have ht (z): Bound p (Q i z) (L*‖z‖*B) := (hf z).mul ((hb i).shift z)
    have h' := (ht (offset h i)).sub (ht (-offset h i)) hp
    rw [norm_neg,offset_norm hh] at h'
    exact h'
  rw [he]
  exact ((ha 0).add (ha 1) hp).mono (le_of_eq (by ring))
lemma advDiff_subV (h:ℝ) (V W: Fin 2 → SF) (f:SF) :
    advDiff h (V-W) f = advDiff h V f - advDiff h W f := by
  funext x
  simp only [advDiff,farDiff,shift,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  ring
lemma advDiff_sub (h:ℝ) (V: Fin 2 → SF) (f g:SF) :
    advDiff h V (f-g) = advDiff h V f - advDiff h V g := by
  funext x
  simp only [advDiff,farDiff,shift,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  ring
lemma advDiff_top (h:ℝ) (hv: ∀ i, MemLp (V i) ⊤) (hf: MemLp f ⊤) :
    MemLp (advDiff h V f) ⊤ :=
  (far_mem _ ((tight (hv 0)).mul (tight hf)).mem).add
    (far_mem _ ((tight (hv 1)).mul (tight hf)).mem)
lemma adv_split (hc: IsCutoff χ) (hd: Drift h M L V) (hf: MemLp f ⊤)
    (hfc: Continuous f) (j:ℕ) :
    commutator χ (j+2) h V f =
      commutator χ (j+2) h V (remainder χ j f) -
      remainder χ (j+2) (advDiff h (V - smoothV χ j V) (S χ j f)) := by
  have hm := top_S hc hf j
  have hs: ∀ i, MemLp (smoothV χ j V i) ⊤ := fun _ => top_S hc (hd.top _) j
  have he := adv_low hc hd hf hfc j
  rw [commutator,S_repro hc hf (by omega: j<j+2)] at he
  rw [commutator,commutator,remainder,remainder,advDiff_sub, S_sub hc (advDiff_top h hd.top hf)
    (advDiff_top h hd.top hm), S_sub hc hf hm, advDiff_sub, S_repro hc hf (by omega: j<j+2),
    advDiff_subV,S_sub hc (advDiff_top h hd.top hm) (advDiff_top h hs hm), sub_eq_zero.mp he]
  abel
def freqMass (hc: IsCutoff χ) := mass (KS (cutT hc))
lemma freqMass_nn (hc: IsCutoff χ): 0≤freqMass hc := mass_nn _
def remC (hc: IsCutoff χ) := 1 + freqMass hc
lemma remC_nn (hc: IsCutoff χ): 0≤remC hc := add_nonneg zero_le_one (freqMass_nn hc)
lemma rem_bdd (hc: IsCutoff χ) (hp: 1≤p) (hf: Bound p f A) (j:ℕ) :
    Bound p (remainder χ j f) (remC hc*A) := by
  rw [remC,add_mul,one_mul]
  exact hf.sub (S_bdd hc j hp hf) hp
def transportC (hc: IsCutoff χ) := 2*remC hc*dmass (KS (cutT hc))
lemma transport_nn (hc: IsCutoff χ): 0≤transportC hc :=
  mul_nonneg (mul_nonneg (by norm_num) (remC_nn hc)) (dmass_nn _)
lemma adv_comm (hc: IsCutoff χ) (hd: Drift h M L V) (hh: 0≤h) (hl: 0≤L)
    (hp: 1≤p) (ht: Bound ⊤ f τ) (hfc: Continuous f) (j:ℕ)
    (hf: Bound p (remainder χ j f) A) (hv: ∀ i, Bound p (remainder χ j (V i)) B) :
    Bound p (commutator χ (j+2) h V f)
      (2*h*(commC hc*L*A + transportC hc*τ*(scale j*B))) := by
  have hs: Solenoidal h (V - smoothV χ j V) := by
    intro x
    simp only [Pi.sub_apply, sub_sub_sub_comm (V _ _) (smoothV _ _ _ _ _),
      Finset.sum_sub_distrib,hd.sol x, smooth_sol hc hd j x,sub_self]
  have hm: Modulus ⊤ (S χ j f) (scale j*dmass (KS (cutT hc))*τ) := by
    rw [S_op hc]
    exact op_mod _ (scale_pos _) le_top ht
  rw [adv_split hc hd ht.mem hfc j]
  apply ((adv_high hc hd hh hl hp hf (rem_top hc ht.mem j) _).sub
    (rem_bdd hc hp (advDiff_tail hs hh hp hm hv) _) hp).mono
  unfold transportC
  exact le_of_eq (by ring)
lemma drift_tail (hc: IsCutoff χ) (hd: Drift h M L V) (hw: CFL h τ M)
    (hl: 0≤L) (hp: 1≤p) {D R:ℝ} (ht: Bound ⊤ f D) (hfc: Continuous f) (j:ℕ)
    (hf: Bound p (remainder χ j f) A) (hv: ∀ i, Bound p (remainder χ j (V i)) B)
    (hr: Bound p (remainder χ (j+2) f) R) :
    Bound p (remainder χ (j+2) ((advection hd hw).rev.act f))
      (R + τ*(commC hc*L*A + transportC hc*D*(scale j*B))) := by
  let P := (advection hd hw).rev
  have he: remainder χ (j+2) (P.act f) = P.act (remainder χ (j+2) f) +
      (τ/(2*h)) • commutator χ (j+2) h V f := by
    have h1 := (diffusion h).act_mem ht.mem
    have h2 := advDiff_top h hd.top ht.mem
    unfold P commutator remainder
    rw [Walk.act_sub,adv_rev hd hw, adv_rev hd hw (S χ _ f), S_sub hc h1 (h2.const_smul _)]
    rw [S_op hc (j+2) ((diffusion h).act f),op_heat_comm (scale_pos _) _ le_top ht.mem,
      S_op hc (j+2) ((τ/(2*h)) • _),op_smul, ← S_op hc,← S_op hc,smul_sub]
    abel
  rw [he]
  have hh := (adv_comm hc hd hw.pos.le hl hp ht hfc j hf hv).smul (τ/(2*h))
  rw [abs_of_nonneg hw.ratio,← mul_assoc,div_mul_cancel₀ _ (by have := hw.pos; positivity)] at hh
  exact (P.contract hp hr).add hh hp
lemma heat_tail (hc: IsCutoff χ) (ht: MemLp f ⊤) (hp: 1≤p) {j:ℕ}
    (hf: Bound p (remainder χ j f) A) (r:ℝ) :
    Bound p (remainder χ j ((diffusion r).act f)) A := by
  have h := (diffusion r).contract hp hf
  rw [remainder, Walk.act_sub,S_op hc,← op_heat_comm (scale_pos j) _ le_top ht] at h
  rw [remainder,S_op hc]
  exact h
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
lemma stream_band (h: IsCutoff χ) (hr: 0<r) (hf: MemLp f ⊤)
    (hc: ContDiff ℝ 1 f) (hd: ∀ x, ‖fderiv ℝ f x‖ ≤ M) (i j:Fin 2) :
    streamD h r i (bandR χ r (df (e j) f)) =
      op r (D (e j) (D (e i) (Q h))) (bandR χ r f) := by
  have hb := bandR_mem h hr le_top hf
  rw [← df_stream h hr le_top hb,streamD,streamD,
    df_smul (op_C1 hr _ le_top hb)]
  have he: df (e j) (bandR χ r f) = bandR χ r (df (e j) f) := by
    rw [bandR_op h hr,bandR_op h hr]
    exact df_cv (sk_i hr (KS (shellT h)).integrable) hc hf hd _
  rw [← he]
  have hc': ContDiff ℝ 1 (bandR χ r f) := by
    rw [bandR_op h hr]; exact op_C1 hr _ le_top hf
  have h': ∃ C, ∀ x, ‖fderiv ℝ (bandR χ r f) x‖ ≤ C := by
    rw [bandR_op h hr]
    exact ⟨_,op_grad_bound hr _ le_top hf ((tight hf).at_of_cont hc.continuous)⟩
  obtain ⟨_,h''⟩ := h'
  rw [op,op,df_cv (sk_i hr (D (e i) (Q h)).integrable) hc' hb h'']
lemma stream_band_sub (h: IsCutoff χ) (hr: 0<r) (hf: MemLp f ⊤)
    (hg: MemLp g ⊤) (i:Fin 2) :
    streamD h r i (bandR χ r (f-g)) =
      streamD h r i (bandR χ r f) - streamD h r i (bandR χ r g) := by
  have he: bandR χ r (f-g) = bandR χ r f - bandR χ r g := by
    simp_rw [bandR_op h hr, op_sub hr _ le_top hf hg]
  simp only [he,streamD,op_sub hr _ le_top (bandR_mem h hr le_top hf)
    (bandR_mem h hr le_top hg),smul_sub]
lemma stream_diag (h: IsCutoff χ) (hr: 0<r) (hf: MemLp f ⊤)
    (hc: ContDiff ℝ 1 f) (hd: ∀ x, ‖fderiv ℝ f x‖ ≤ M) :
    streamD h r 0 (bandR χ r (df (e 0) f)) + streamD h r 1 (bandR χ r (df (e 1) f)) =
      bandR χ r f := by
  simp_rw [stream_band h hr hf hc hd]
  rw [← op_add_sym hr _ _ le_top (bandR_mem h hr le_top hf)]
  change op r (lapS (Q h)) (bandR χ r f) = _
  rw [lap_Q,bandR_ann h hr le_top hf]
section
variable {u:VF}
lemma component_grad (hc: ContDiff ℝ 1 u) (hd: ∀ x, ‖fderiv ℝ u x‖ ≤ M)
    (i:Fin 2) (x:Plane): ‖fderiv ℝ (component u i) x‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hd x))
  intro v
  change ‖df v (component u i) x‖ ≤ _
  rw [component_d hc]
  exact (PiLp.norm_apply_le _ _).trans (((fderiv ℝ u x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg v)))
lemma component_mem (hu: MemLp u p) (i:Fin 2) :
    MemLp (component u i) p := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hu
lemma inverse_band (h: IsCutoff χ) (hr: 0<r) (hu: MemLp u ⊤)
    (hc: ContDiff ℝ 1 u) (hd: ∀ x, ‖fderiv ℝ u x‖ ≤ M) (hs: IsDivergenceFree u) :
    bs h r (curl u) = applyMultiplier (dil r (shell χ)) u := by
  let T := fun i f => streamD h r i (bandR χ r f)
  let W := fun i j => df (e j) (component u i)
  have he (i:Fin 2): T 0 (W i 1) = T 1 (W i 0) := by
    simp only [T,W,stream_band h hr (component_mem hu i) (component_C1 hc i) (component_grad hc hd i)]
    rw [D_comm]
  have hn (i:Fin 2): T i (W 0 0) = -T i (W 1 1) := by
    have hz: W 0 0 = -W 1 1 := eq_neg_of_add_eq_zero_left ((div_iff hc).mp hs)
    funext x
    simp only [hz,T,Pi.smul_apply,bandR,applyMultiplier,Pi.neg_apply,smul_neg,integral_neg,streamD,op,cv]
  have ha (i): T i (curl u) = T i (W 1 0) - T i (W 0 1) := by
    rw [curl_eq hc]
    exact stream_band_sub h hr
      (df_bdd (component_C1 hc _) (component_grad hc hd _) _).mem
      (df_bdd (component_C1 hc _) (component_grad hc hd _) _).mem _
  have hh (i): T 0 (W i 0) + T 1 (W i 1) =
      component (applyMultiplier (dil r (shell χ)) u) i := by
    rw [show T 0 (W i 0)+T 1 (W i 1) = bandR χ r (component u i) from
      stream_diag h hr (component_mem hu i) (component_C1 hc i) (component_grad hc hd i)]
    rw [bandR,apply_cv,apply_cv]
    exact cv_map (K_memLp (dilT hr (shellT h) (shell_compact h)) 1) hu (EuclideanSpace.proj i)
  have h0: -T 1 (curl u) = component (applyMultiplier (dil r (shell χ)) u) 0 := by
    rw [ha 1, ← he 1, ← hh,hn 0]
    abel
  have h1: T 0 (curl u) = component (applyMultiplier (dil r (shell χ)) u) 1 := by
    rw [ha 0, he 0, ← hh,hn 1]
    abel
  change vectorize (-(T 1 (curl u))) (T 0 (curl u)) = _
  rw [h0,h1]
  exact funext fun x => plane_expand _
end
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {χ:SF} {f: Plane → E}
section
omit [NormedSpace ℝ E] in
lemma Bound.series {F: ℕ → Plane → E} {a: ℕ → ℝ} (hp: 1≤p) (ha: Summable a)
    (hf: ∀ i, Bound p (F i) (a i)) (hc: Continuous f)
    (hl: ∀ x, Tendsto (fun n => ∑ i ∈ Finset.range n, F i x) atTop (𝓝 (f x))) :
    Bound p f (∑' i, a i) := by
  refine bound_limit (f := fun n => ∑ i ∈ Finset.range n, F i)
    (fun n => (Bound.sum hp (fun i _ => hf i)).mono
      (ha.sum_le_tsum _ fun i _ => (hf i).nn)) hc ?_
  intro x
  simpa only [Finset.sum_apply] using hl x
lemma block_step (h: IsCutoff χ) (ht: MemLp f ⊤) (j:ℕ) :
    block χ f (j+1) = S χ (j+1) f - S χ j f := by
  change applyMultiplier (band χ (j+1)) f = _
  rw [band_succ]
  exact apply_sub_symbol le_top ht (lowT h (j+1)) (lowT h j)
variable [CompleteSpace E]
lemma rem_series (h: IsCutoff χ) (ht: MemLp f ⊤) (hc: Continuous f) (j:ℕ)
    (x:Plane): Tendsto (fun n => ∑ i ∈ Finset.range n, block χ f (j+i+1) x)
      atTop (𝓝 (remainder χ j f x)) := by
  have hs (n:ℕ): (∑ i ∈ Finset.range n, block χ f (j+i+1) x) =
      S χ (j+n) f x - S χ j f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,block_step h ht,Pi.sub_apply,← add_assoc]
      abel
  simp_rw [hs]
  exact ((low_limit h hc ((tight ht).at_of_cont hc) x).comp (tendsto_add_atTop_nat j)).sub_const _
    |>.congr (fun n => by simp only [Function.comp_apply,Nat.add_comm n j];rfl)
lemma rem_series_bdd (h: IsCutoff χ) (ht: MemLp f ⊤) (hc: Continuous f)
    (hp: 1≤p) (j:ℕ) {a: ℕ → ℝ} (ha: Summable a)
    (hb: ∀ i, Bound p (block χ f (j+i+1)) (a i)) :
    Bound p (remainder χ j f) (∑' i, a i) := by
  have hS: Continuous (S χ j f) := by
    rw [S_op h]; exact (op_C1 (scale_pos j) _ le_top ht).continuous
  exact Bound.series hp ha hb (hc.sub hS) (rem_series h ht hc j)
end
end
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
lemma block_rem (h: IsCutoff χ) (ht: MemLp f ⊤) {j k:ℕ} (hk: j<k) :
    block χ (remainder χ j f) (k+1) = block χ f (k+1) := by
  rw [remainder,block_sub h le_top ht (top_S h ht _),block_step h (top_S h ht _),
    S_repro h ht (hk.trans (Nat.lt_succ_self _)),S_repro h ht hk,sub_self,sub_zero]
def shellMass (h: IsCutoff χ) := mass (KS (shellT h))
lemma shell_nn (h: IsCutoff χ): 0≤shellMass h := mass_nn _
lemma block_high (h: IsCutoff χ) (ht: MemLp f ⊤) {j k:ℕ} (hk: j<k)
    (hp: 1≤p) (hf: Bound p (remainder χ j f) M) :
    Bound p (block χ f (k+1)) (shellMass h*M) := by
  rw [← block_rem h ht hk]
  change Bound p (bandR χ (scale (k+1)) (remainder χ j f)) _
  rw [bandR_op h (scale_pos _)]
  exact (b1 (KS (shellT h)).integrable).op (scale_pos _) hp hf
lemma tiny_add (i j:ℕ): tiny (i+j) = tiny i*tiny j := by
  simp [tiny,scale,pow_add,mul_comm]
def velC (h: IsCutoff χ) :=
  (∑' i, tiny (i+1))*(bsMass h*shellMass h)
lemma velC_nn (h: IsCutoff χ): 0≤velC h :=
  mul_nonneg (tsum_nonneg fun i => (tiny_pos (i+1)).le) (mul_nonneg (bsMass_nn h) (shell_nn h))
lemma velocity_tail (h: IsCutoff χ) {u:VF} (hu: MemLp u ⊤)
    (hc: ContDiff ℝ 1 u) (hd: ∀ x, ‖fderiv ℝ u x‖ ≤ r) (hs: IsDivergenceFree u)
    (hw: MemLp (curl u) ⊤) (hp: 1≤p) {j:ℕ}
    (ha: Bound p (remainder χ j (curl u)) M) :
    Bound p (remainder χ (j+1) u) (tiny (j+1)*(velC h*M)) := by
  have hb (i:ℕ): Bound p (block χ u (j+1+i+1))
      (tiny (i+1)*(tiny (j+1)*(bsMass h*(shellMass h*M)))) := by
    have hi := bs_lp h (scale_pos (j+1+i+1)) hp (block_high h hw (by omega: j<j+1+i) hp ha)
    rw [inverse_band h (scale_pos _) hu hc hd hs] at hi
    apply hi.mono
    change tiny (j+1+i+1)*_≤_
    rw [Nat.add_assoc (j+1),tiny_add]
    exact le_of_eq (by ring)
  have hh := rem_series_bdd h hu hc.continuous hp (j+1)
    (((summable_nat_add_iff 1).mpr tiny_sum).mul_right _) hb
  rw [tsum_mul_right] at hh
  exact hh.mono (le_of_eq (by unfold velC; ring))
lemma face_S (h: IsCutoff χ) (ht: MemLp f ⊤) (hc: Continuous f)
    (d:Plane) (j:ℕ): S χ j (face d f) = face d (S χ j f) := by
  let a := K (lowT h j)
  have ha: Continuous a := by unfold a;rw [kernel_schwartz];exact SchwartzMap.continuous _
  have hi: Integrable a := K_integrable _
  funext x
  have he: Integrable (Function.uncurry (fun y t => a y • f (x-y+slide d t)))
      (volume.prod unitLaw) := by
    refine Integrable.mono' ((hi.norm.mul_const (lpNorm f ⊤ volume)).comp_fst unitLaw) ?_ ?_
    · exact (ha.comp continuous_fst).smul ((hc.comp
        ((continuous_const.sub continuous_fst).add ((slide_cont d).comp continuous_snd))))
        |>.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry,norm_smul]
      exact mul_le_mul_of_nonneg_left ((tight ht).at_of_cont hc _) (norm_nonneg _)
  simp only [S,apply_as_convolution,face,← integral_smul,add_sub_right_comm x (slide _ _)]
  exact integral_integral_swap he
lemma rem_component (h: IsCutoff χ) {u:VF} (hu: MemLp u ⊤) (j:ℕ) (i:Fin 2) :
    remainder χ j (component u i) = component (remainder χ j u) i := by
  have he: S χ j (component u i) = component (S χ j u) i := by
    rw [S,S,apply_cv,apply_cv]
    exact cv_map (K_memLp (lowT h j) 1) hu (EuclideanSpace.proj i)
  rw [remainder,he];rfl
lemma face_tail (h: IsCutoff χ) {u:VF} (hu: MemLp u ⊤) (hc: ContDiff ℝ 1 u)
    (hp: 1≤p) {j:ℕ} (hb: Bound p (remainder χ j u) M) (r:ℝ) (i:Fin 2) :
    Bound p (remainder χ j (faceFlux r u i)) M := by
  have hc' := (component_C1 hc i).continuous
  have hu' := component_mem hu i
  have hS := S_cont h j hu'
  have hm: Bound p (remainder χ j (component u i)) M := by
    rw [rem_component h hu]
    exact hb.dom (component_mem hb.mem i).1 (fun x => PiLp.norm_apply_le _ _)
  have he: remainder χ j (faceFlux r u i) =
      face (offset r (1-i)) (remainder χ j (component u i)) := by
    rw [remainder,faceFlux,face_S h hu' hc',remainder]
    funext x
    simp only [face,Pi.sub_apply,integral_sub (face_i hc' x _) (face_i hS x _)]
  rw [he]
  exact face_bdd hp (hc'.sub hS) hm _
lemma S_tiny (h: IsCutoff χ) (ht: MemLp f ⊤) {j:ℕ} (hj: 0<j) (N:ℕ) :
    S χ j (lowR χ (tiny N) f) = lowR χ (tiny N) f := by
  let A := dilT (tiny_pos N) (cutT h) (cut_compact h)
  refine apply_nested le_top ht (A := lowT h j) (B := A) (C := A)
    (dil_even (cut_even h) _) (dil_even (cut_even h) _) (dil_even (cut_even h) _) ?_
  intro x
  change low χ j x*dil (tiny N) χ x = dil (tiny N) χ x
  rcases le_total ‖x‖ (scale j) with hx|hx
  · rw [low_one h j hx,one_mul]
  have hh: 2≤scale j := by
    simpa [scale] using pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hj
  have he: dil (tiny N) χ x = 0 := by
    apply cut_zero h
    rw [dil_norm _ (tiny_pos _),le_div_iff₀ (tiny_pos _)]
    exact (mul_le_of_le_one_right (by norm_num) (Datum.tiny_le _)).trans (hh.trans hx)
  rw [he,mul_zero]
lemma S_comm (h: IsCutoff χ) (ht: MemLp f ⊤) (j k:ℕ) :
    S χ j (S χ k f) = S χ k (S χ j f) := by
  change applyMultiplier (lowT h j) (applyMultiplier (lowT h k) f) =
    applyMultiplier (lowT h k) (applyMultiplier (lowT h j) f)
  simp_rw [apply_cv,kernel_schwartz]
  exact cv_inter le_top ht _ _
end
section
variable {χ f g:SF} {p:ℝ≥0∞} {h τ M L A B:ℝ} {V W: Fin 2 → SF}
def highPair (χ:SF) (j:ℕ) (z:Duo): Duo :=
  (remainder χ j z.1,remainder χ j z.2)
lemma rem_spin (hc: IsCutoff χ) {z:Duo} (ht: DL ⊤ z) (j:ℕ) :
    remainder χ j (spin z) = spin (highPair χ j z) := by
  simp only [spin,highPair,remainder,S_sub hc ht.1 ht.2]
  abel
lemma rem_add (hc: IsCutoff χ) (hf: MemLp f ⊤) (hg: MemLp g ⊤) (j:ℕ) :
    remainder χ j (f+g) = remainder χ j f + remainder χ j g := by
  rw [remainder,S_sum hc hf hg,remainder,remainder]
  abel
lemma rem_sub (hc: IsCutoff χ) (hf: MemLp f ⊤) (hg: MemLp g ⊤) (j:ℕ) :
    remainder χ j (f-g) = remainder χ j f - remainder χ j g := by
  rw [remainder,S_sub hc hf hg,remainder,remainder]
  abel
lemma rem_smul (hc: IsCutoff χ) (c:ℝ) (j:ℕ) (f:SF) :
    remainder χ j (c • f) = c • remainder χ j f := by
  rw [remainder,remainder,S_op hc,S_op hc,op_smul,smul_sub]
lemma rem_next (hc: IsCutoff χ) (ht: MemLp f ⊤) (hp: 1≤p)
    {j:ℕ} (ha: Bound p (remainder χ j f) A) :
    Bound p (remainder χ (j+1) f) (remC hc*A) := by
  have h := rem_bdd hc hp ha (j+1)
  rw [show remainder χ j f = f-S χ j f by rfl,rem_sub hc ht (top_S hc ht j),show remainder χ (j+1) (S χ j f) = 0 by
    rw [remainder,S_repro hc ht (Nat.lt_succ_self _),sub_self],sub_zero] at h
  exact h
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
def driftC := velC d.cut*(freqMass d.cut*2)
lemma drift_nn: 0≤d.driftC :=
  mul_nonneg (velC_nn _) (mul_nonneg (freqMass_nn _) (by norm_num))
lemma curl_remainder {j:ℕ} (hj: 0<j) (N n:ℕ) :
    remainder d.χ j (curl (d.U N n)) = S d.χ N (remainder d.χ j (d.W N n)) := by
  have hw := d.wlp le_top d.ztop N n
  have hv := hw.sub d.curl_top
  have hk: MemLp (lowR d.χ (tiny N) (d.W N n - curl d.u)) ⊤ := by
    rw [lowR_op d.cut (tiny_pos _)]
    exact op_lp (tiny_pos _) (KS (cutT d.cut)).integrable le_top hv
  rw [(d.state_velocity N n).2.2]
  change remainder d.χ j (S d.χ N (d.W N n) - _) = _
  rw [rem_sub d.cut (top_S d.cut hw _) hk,remainder,remainder,S_tiny d.cut hv hj,
    sub_self,sub_zero,S_comm d.cut hw,remainder,S_sub d.cut hw (top_S d.cut hw j)]
lemma high_velocity (hp: 1≤p) (ht: d.time N n≤T) {j:ℕ} (hj: 0<j)
    (hz: DB p (highPair d.χ j (d.Z N n)) M) :
    Bound p (remainder d.χ (j+1) (d.U N n)) (tiny (j+1)*(d.driftC*M)) := by
  have hu := d.state_velocity N n
  have hm: MemLp (curl (d.U N n)) ⊤ := by
    rw [curl_eq hu.1]
    have hi i v := (df_bdd (component_C1 hu.1 i) (component_grad hu.1 (d.uniform_grad_pt ht) i) v).mem
    exact (hi _ _).sub (hi _ _)
  rw [driftC,mul_assoc (velC _) _ M]
  apply velocity_tail d.cut (d.uniform_speed ht).mem hu.1 (d.uniform_grad_pt ht) hu.2.1 hm hp
  rw [d.curl_remainder hj,W, rem_spin d.cut (d.z_lp le_top d.ztop N n)]
  exact (S_bdd d.cut _ hp (hz.spin hp)).mono (le_of_eq (by unfold freqMass; ring))
lemma high_field (hp: 1≤p) (ht: d.time N n≤T) {j:ℕ} (hj: 0<j)
    (hz: DB p (highPair d.χ j (d.Z N n)) M) (i:Fin 2) :
    Bound p (remainder d.χ (j+1) ((d.grid N).field (d.U N n) i)) (tiny (j+1)*(d.driftC*M)) := by
  have he := d.high_velocity hp ht hj hz
  unfold Mesh.field
  split
  · exact face_tail d.cut (d.uniform_speed ht).mem (d.state_velocity _ _).1 hp he _ i
  · have hh: remainder d.χ (j+1) ((0: Fin 2 → SF) i) = 0 := by
      funext x
      simp [remainder,S,applyMultiplier]
    rw [hh]
    exact zero_bdd _ he.nn
def transfer (T:ℝ) := commC d.cut*d.gradCap T*remC d.cut +
  transportC d.cut*d.budget ⊤ T*d.driftC
lemma transfer_nn (T:ℝ): 0≤d.transfer T := by
  have h: 0≤d.gradCap T := by
    unfold gradCap gradEnv
    have hi := d.fixed_nn T
    have hj := d.moving_nn
    have hh: 0 ≤ ∑' i, d.dominant T i :=
      tsum_nonneg (fun i => by
        unfold dominant env envelope
        exact tsum_nonneg fun j => by
          have hr := d.spec.nn j
          have hw := window_nonneg (d.strainCap T) (j.dist i)
          positivity)
    exact add_nonneg hi (mul_nonneg hj hh)
  exact add_nonneg (mul_nonneg (mul_nonneg (commC_nn _) h) (remC_nn _))
    (mul_nonneg (mul_nonneg (transport_nn _) (d.budget_nn _ _)) d.drift_nn)
lemma move_tail (hp: 1≤p) (ht: d.time N n≤T) {j:ℕ} (hj: 0<j)
    (hz: DB p (highPair d.χ j (d.Z N n)) M) {f:SF} (hf: Bound ⊤ f (d.budget ⊤ T))
    (hc: Continuous f) (hb: Bound p (remainder d.χ j f) M)
    {R:ℝ} (hr: Bound p (remainder d.χ (j+3) f) R) :
    Bound p (remainder d.χ (j+3) ((d.path N n).P.act f))
      (R + (d.grid N).τ*(d.transfer T*M)) := by
  let g := d.grid N
  let v := d.U N n
  have hh := drift_tail d.cut (g.drift v) (g.cfl v) (lip_nn v) hp hf hc (j+1)
    (rem_next d.cut hf.mem hp hb) (d.high_field hp ht hj hz) hr
  apply hh.mono
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ g.tpos.le
  refine (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (d.uniform_grad ht).le (commC_nn d.cut)) (mul_nonneg (remC_nn _) hz.nn)) _).trans ?_
  rw [tiny,← mul_assoc (scale _) _ (d.driftC*M),mul_inv_cancel₀ (scale_pos _).ne']
  unfold transfer
  exact le_of_eq (by ring)
lemma high_step (hp: 1≤p) (ht: d.time N n≤T) {j:ℕ} (hj: 0<j)
    (hz: DB p (highPair d.χ j (d.Z N n)) M)
    {R:ℝ} (hr: DB p (highPair d.χ (j+3) (d.Z N n)) R) :
    DB p (highPair d.χ (j+3) (d.Z N (n+1)))
      (R + (d.grid N).τ*(d.transfer T*M+2*d.b*R)) := by
  let s := d.path N n
  let z := d.Z N n
  have hb := d.budget_Z le_top d.ztop ht
  have hm := hb.lp
  have hc := d.z_cont N n
  have h0 := d.move_tail hp ht hj hz hb.1 hc.1 hz.1 hr.1
  have h1 := d.move_tail hp ht hj hz hb.2 hc.2 hz.2 hr.2
  have h2 := heat_tail d.cut (s.P.act_mem hm.2) hp h1 (d.grid N).width
  have he: Bound p (remainder d.χ (j+3) (s.rate • spin z)) (s.rate*(2*R)) := by
    rw [rem_smul d.cut,rem_spin d.cut hm]
    exact ((hr.spin hp).smul s.rate).mono (by rw [abs_of_nonneg s.rate_nn])
  have hi: MemLp (s.rate • spin z) ⊤ := (hm.1.sub hm.2).const_smul _
  have hj': R + (d.grid N).τ*(d.transfer T*M+2*d.b*R) =
      R + (d.grid N).τ*(d.transfer T*M) + s.rate*(2*R) := by
    rw [show s.rate = (d.grid N).τ*d.b from rfl]
    ring
  rw [d.z_succ, hj']
  change DB p (highPair d.χ (j+3) (s.push z)) _
  rw [highPair,Step.push]
  dsimp only
  rw [rem_add d.cut (s.P.act_mem hm.1) hi,
    rem_add d.cut (s.H.act_mem (s.P.act_mem hm.2)) hi]
  exact ⟨h0.add he hp,h2.add he hp⟩
end
end Datum
section
variable {a b: ℕ → ℝ} {s t B:ℝ}
def WSum (s:ℝ) (a: ℕ → ℝ) := Summable (fun i => scale i ^ s*a i)
lemma scale_add (i j:ℕ): scale (i+j) = scale i*scale j := pow_add _ _ _
lemma WSum.summable (h: WSum s a) (hs: 0≤s) (ha: ∀ i, 0≤a i): Summable a :=
  .of_nonneg_of_le ha (fun i => le_mul_of_one_le_left (ha _) (Real.one_le_rpow (scale_ge i) hs)) h
lemma WSum.add (h: WSum s a) (k: WSum s b): WSum s (fun i => a i+b i) := by
  simp only [WSum,mul_add]
  exact Summable.add h k
lemma WSum.smul (h: WSum s a) (B:ℝ): WSum s (fun i => B*a i) := by
  simp only [WSum,mul_left_comm _ B]
  exact Summable.mul_left B h
lemma WSum.mono (h: WSum s a) (hb: ∀ i, 0≤b i) (hba: ∀ i, b i≤a i): WSum s b :=
  .of_nonneg_of_le (fun i => mul_nonneg (Real.rpow_nonneg (scale_pos i).le _) (hb i))
    (fun i => mul_le_mul_of_nonneg_left (hba i) (Real.rpow_nonneg (scale_pos i).le _)) h
lemma WSum.offset_iff (s:ℝ) (a: ℕ → ℝ) (k:ℕ) :
    WSum s (fun i => a (i+k)) ↔ WSum s a := by
  have he (i): scale (i+k) ^ s*a (i+k) =
      (scale k ^ s)*(scale i ^ s*a (i+k)) := by
    rw [scale_add,Real.mul_rpow (scale_pos _).le (scale_pos _).le];ring
  unfold WSum
  conv_rhs => rw [← summable_nat_add_iff k]
  simp_rw [he]
  exact (summable_mul_left_iff (Real.rpow_pos_of_pos (scale_pos k) s).ne').symm
lemma WSum.offset (h: WSum s a) (k:ℕ): WSum s (fun i => a (i+k)) :=
  (WSum.offset_iff s a k).mpr h
lemma WSum.tiny (h: WSum s a): WSum (s+1) (fun i => Micro.tiny i*a i) := by
  have he (i:ℕ): scale i ^ (s+1)*(Micro.tiny i*a i) = scale i ^ s*a i := by
    rw [Real.rpow_add (scale_pos i),Real.rpow_one,Micro.tiny]
    have := scale_pos i
    field_simp
  simp_rw [WSum,he]
  exact h
lemma order_le {p:ℝ≥0∞} (hp: 1≤p): order p≤2 := by
  have h: p⁻¹≤(1:ℝ≥0∞) := by simpa using ENNReal.inv_le_inv.mpr hp
  exact mul_le_of_le_one_right (by norm_num) (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h)
lemma sum_tri (ha: Summable a) (hb: Summable b)
    (hna: ∀ i, 0≤a i) (hnb: ∀ i, 0≤b i) :
    Summable (fun v: ℕ × ℕ => a v.1*b (v.2+(v.1+1))) := by
  let F := fun v: ℕ × ℕ => a v.1*b (v.2+(v.1+1))
  have h i := (summable_nat_add_iff (i+1)).mpr hb
  have hi i: Summable (fun j => F (i,j)) := (h i).mul_left (a i)
  have hn: 0≤F := fun v => mul_nonneg (hna v.1) (hnb (v.2+(v.1+1)))
  refine (summable_prod_of_nonneg hn).mpr ⟨hi, Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun j => hn (i,j)) ?_ (ha.mul_right (∑' j, b j))⟩
  intro i
  dsimp only [F]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (Summable.tsum_le_tsum_of_inj (f := fun j => b (j+(i+1))) (g := b)
      (fun j => j+(i+1)) (fun _ _ e => Nat.add_right_cancel e)
      (fun _ _ => hnb _) (fun _ => le_rfl) (h i) hb) (hna i)
def tails (a: ℕ → ℝ) (j:ℕ) := ∑' i, a (j+i+1)
lemma tails_nn (ha: ∀ i, 0≤a i) (j:ℕ): 0≤tails a j :=
  tsum_nonneg fun _ => ha _
lemma WSum.tails (h: WSum s a) (ha: ∀ i, 0≤a i) (hs: 0<s) :
    WSum s (Micro.tails a) := by
  let b := fun i => scale i ^ s*a i
  let F := fun v: ℕ × ℕ => Micro.tiny (v.1+1) ^ s*b (v.2+(v.1+1))
  have hb i: 0≤b i := mul_nonneg (Real.rpow_nonneg (scale_pos _).le _) (ha i)
  have ht i: 0≤Micro.tiny (i+1) ^ s := Real.rpow_nonneg (tiny_pos _).le _
  have hF: Summable F := sum_tri ((summable_nat_add_iff 1).mpr (tiny_pow hs)) (show Summable b from h) ht hb
  have he (j i:ℕ): F (i,j) = scale j ^ s*a (j+i+1) := by
    dsimp only [F, b, Micro.tiny]
    rw [scale_add j (i+1),Real.mul_rpow (scale_pos _).le (scale_pos _).le,
      Real.inv_rpow (scale_pos _).le,← Nat.add_assoc]
    have := Real.rpow_pos_of_pos (scale_pos (i+1)) s
    field_simp
  unfold WSum
  refine hF.prod_symm.prod.congr ?_
  intro j
  simp only [Prod.swap_prod_mk,he,Micro.tails,tsum_mul_left]
def pad (B:ℝ) (a: ℕ → ℝ): ℕ → ℝ
  | 0 => 512*B+a 0
  | n+1 => a (n+1)+pad B a n/8
lemma pad_nn (hB: 0≤B) (ha: ∀ i, 0≤a i) (j:ℕ): 0≤pad B a j := by
  induction j with
  | zero => rw [pad]; linarith only [hB,ha 0]
  | succ j ih => rw [pad]; linarith only [ih,ha (j+1)]
lemma le_pad (hB: 0≤B) (ha: ∀ i, 0≤a i) (j:ℕ): a j≤pad B a j := by
  cases j with
  | zero => rw [pad]; linarith
  | succ j => rw [pad]; exact le_add_of_nonneg_right (div_nonneg (pad_nn hB ha _) (by norm_num))
lemma pad_three (ha: ∀ i, 0≤a i) (j:ℕ): pad B a j≤512*pad B a (j+3) := by
  simp only [show j+3 = j+1+1+1 from rfl,pad]
  linarith only [ha (j+1),ha (j+2),ha (j+3)]
lemma base_pad (hB: 0≤B) (ha: ∀ i, 0≤a i) {j:ℕ} (hj: j≤3) :
    B≤pad B a j := by
  have h: ∀ k<4, B≤pad B a k := by
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    have h3 := ha 3
    intro k hk
    interval_cases k <;> norm_num [pad] <;> linarith
  exact h j (by omega)
lemma pad_lim (hB: 0≤B) (ha: ∀ i, 0≤a i) (h: Tendsto a atTop (𝓝 0)) :
    Tendsto (pad B a) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (half_pos he)))
  have hn (i:ℕ): pad B a (i+k)≤ε/2*8/7+(1/8:ℝ)^i*pad B a k := by
    induction i with
    | zero => simp;positivity
    | succ i ih =>
      rw [Nat.succ_add,pad,pow_succ]
      linarith only [ih,hk (i+k+1) (by omega)]
  have hh: Tendsto (fun i: ℕ => ε/2*8/7+(1/8:ℝ)^i*pad B a k) atTop (𝓝 (ε/2*8/7)) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num: (0:ℝ)≤1/8)
      (by norm_num)).mul_const (pad B a k)).const_add (ε/2*8/7))
  obtain ⟨l,hl⟩ := eventually_atTop.mp (hh.eventually (gt_mem_nhds (by linarith: ε/2*8/7<ε)))
  filter_upwards [eventually_ge_atTop (l+k)] with n hn'
  rw [dist_zero_right,Real.norm_of_nonneg (pad_nn hB ha n)]
  exact (show pad B a n = pad B a (n-k+k) by rw [Nat.sub_add_cancel (by omega)]).trans_lt
    ((hn _).trans_lt (hl (n-k) (by omega)))
lemma WSum.pad (ha: ∀ i, 0≤a i) (hB: 0≤B) (h: WSum s a) (hs: s≤2) :
    WSum s (Micro.pad B a) := by
  let b := fun j => scale j ^ s*Micro.pad B a j
  let c := fun j => scale j ^ s*a j
  have hc: Summable c := h
  have hn (j): 0≤c j := mul_nonneg (Real.rpow_nonneg (scale_pos _).le _) (ha j)
  have hb (j): 0≤b j := mul_nonneg (Real.rpow_nonneg (scale_pos _).le _) (pad_nn hB ha j)
  have hk (j:ℕ): b (j+1)≤c (j+1) + b j/2 := by
    have hf: (2:ℝ)^s≤4 := by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num: (1:ℝ)≤2) hs).trans (by norm_num)
    have hbp := mul_le_mul_of_nonneg_right hf (hb j)
    unfold b c at *
    rw [Micro.pad,mul_add,scale_succ,Real.mul_rpow (by norm_num) (scale_pos j).le]
    linarith only [hbp]
  apply summable_of_sum_range_le hb (c := 2*(b 0 + ∑' j, c (j+1)))
  intro n
  have h1 := Finset.sum_le_sum (s := Finset.range n) fun i _ => hk i
  rw [Finset.sum_add_distrib,← Finset.sum_div] at h1
  have hh := ((summable_nat_add_iff 1).mpr hc).sum_le_tsum (Finset.range n) fun i _ => hn _
  have he := Finset.sum_range_succ' b n
  rw [Finset.sum_range_succ] at he
  linarith only [hh,h1,he,hb n]
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
def highRate (T:ℝ) := 512*d.transfer T + 2*d.b
lemma highRate_nn (T:ℝ): 0≤d.highRate T :=
  add_nonneg (mul_nonneg (by norm_num) (d.transfer_nn _)) (mul_nonneg (by norm_num) d.hb)
def highBase (p:ℝ≥0∞) (T:ℝ) := remC d.cut*d.budget p T
lemma highBase_nn (p:ℝ≥0∞) (T:ℝ): 0≤d.highBase p T := mul_nonneg (remC_nn _) (d.budget_nn _ _)
def highEnv (p:ℝ≥0∞) (T:ℝ) (a: ℕ → ℝ) (j:ℕ) :=
  Real.exp (T*d.highRate T)*pad (d.highBase p T) a j
lemma high_induct (hp: 1≤p) (hz: DL p d.z) {a: ℕ → ℝ}
    (ha: ∀ j, DB p (highPair d.χ j d.z) (a j)) (ht: d.time N n≤T) (j:ℕ) :
    DB p (highPair d.χ j (d.Z N n)) (Real.exp (d.time N n*d.highRate T)*pad (d.highBase p T) a j) := by
  have hn (j) := (ha j).nn
  have hb := d.highBase_nn p T
  induction n generalizing j with
  | zero =>
    rw [show d.time N 0 = 0 by simp [time], zero_mul,Real.exp_zero,one_mul,Z]
    exact (ha j).mono (le_pad hb hn j)
  | succ n ih =>
    by_cases hj: j≤3
    · have h := d.budget_Z hp hz ht
      have h1 := (base_pad hb hn hj).trans
        (le_mul_of_one_le_left (pad_nn hb hn _) (Real.one_le_exp
          (mul_nonneg (d.time_nn N (n+1)) (d.highRate_nn T))))
      exact ⟨(rem_bdd d.cut hp h.1 j).mono h1,(rem_bdd d.cut hp h.2 j).mono h1⟩
    obtain ⟨i,hi,rfl⟩ : ∃ i, 0 < i ∧ j = i+3 := ⟨j-3,by omega,by omega⟩
    have ht' := (d.time_mono N (Nat.le_succ n)).trans ht
    have h := d.high_step hp ht' hi (ih ht' i) (ih ht' (i+3))
    apply h.mono
    rw [time_succ,add_mul]
    refine le_trans ?_ (exp_inc _ _ _ (pad_nn hb hn (i+3)))
    have hv := mul_le_mul_of_nonneg_left (pad_three (B := d.highBase p T) hn i)
      (mul_nonneg (mul_nonneg (d.grid N).tpos.le (d.transfer_nn T))
        (Real.exp_pos (d.time N n*d.highRate T)).le)
    simp only [highRate] at *
    linarith only [hv]
end
end Datum
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma tail_bound (hp: 1≤p) (hz: DL p d.z) {a: ℕ → ℝ}
    (ha: ∀ j, DB p (highPair d.χ j d.z) (a j)) (hT: 0≤T) (ht: t≤T) (j:ℕ) :
    DB p (highPair d.χ j (l.z t)) (d.highEnv p T a j) := by
  have hb (n): DB p (highPair d.χ j (d.frames (l.φ n) t)) (d.highEnv p T a j) := by
    have hh := d.tick_bound (l.φ n) hT ht
    apply (d.high_induct hp hz ha hh j).mono
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hh (d.highRate_nn _)))
      (pad_nn (d.highBase_nn _ _) (fun i => (ha i).nn) _)
  have h1 := (l.fst_lim t).sub ((l.fst_lim t).low d.cut j)
  have h2 := (l.snd_lim t).sub ((l.snd_lim t).low d.cut j)
  exact ⟨bound_limit (f := fun n => (highPair d.χ j (d.frames (l.φ n) t)).1)
      (fun n => (hb n).1) h1.cont h1.lim,
    bound_limit (f := fun n => (highPair d.χ j (d.frames (l.φ n) t)).2)
      (fun n => (hb n).2) h2.cont h2.lim⟩
lemma tail_sum (hp: 1≤p) (hz: DL p d.z) {a: ℕ → ℝ}
    (ha: ∀ j, DB p (highPair d.χ j d.z) (a j)) {s:ℝ} (hs: s≤2)
    (hw: WSum s a) (T:ℝ) (hT: 0≤T) :
    ∃ e, WSum s e ∧ ∀ t≤T, ∀ j, DB p (highPair d.χ j (l.z t)) (e j) :=
  ⟨d.highEnv p T a,(hw.pad (fun i => (ha i).nn) (d.highBase_nn p T) hs).smul _,
    fun _ ht => l.tail_bound hp hz ha hT ht⟩
lemma tail_zero (hp: 1≤p) (hz: DL p d.z) {a: ℕ → ℝ}
    (ha: ∀ j, DB p (highPair d.χ j d.z) (a j))
    (hw: Tendsto a atTop (𝓝 0)) (T:ℝ) (hT: 0≤T) :
    ∃ e, Tendsto e atTop (𝓝 0) ∧ ∀ t≤T, ∀ j, DB p (highPair d.χ j (l.z t)) (e j) :=
  ⟨d.highEnv p T a,by unfold highEnv; simpa using
    (pad_lim (d.highBase_nn p T) (fun i => (ha i).nn) hw).const_mul (Real.exp (T*d.highRate T)),
    fun _ ht => l.tail_bound hp hz ha hT ht⟩
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {χ:SF} {s:ℝ} {f: Plane → E}
def amplitude (χ:SF) (p:ℝ≥0∞) (f: Plane → E) (j:ℕ) :=
  lpNorm (block χ f j) p volume
lemma amp_nn (χ:SF) (p:ℝ≥0∞) (f: Plane → E) (j:ℕ) :
    0≤amplitude χ p f j := lpNorm_nonneg
lemma amp_sum [CompleteSpace E] (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p s f) :
    WSum s (amplitude χ p f) := by
  apply (ENNReal.summable_toReal (blkTerm_fin hf).ne).congr
  intro j
  rw [blkTerm,weight_eq,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (Real.rpow_nonneg (scale_pos _).le _),toReal_eLpNorm (blk_lp h hp hf _).1]
  rfl
lemma besov_of_amp (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p)
    {a: ℕ → ℝ} (ha: WSum s a) (hb: ∀ j, Bound p (block χ f j) (a j)) :
    MemBesov χ p s f := by
  apply mem_from_blocks h hp hf
  have hi := ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (Real.rpow_nonneg (scale_pos i).le s) (hb i).nn) ha
  apply lt_of_le_of_lt _ (hi.ge.trans_lt ENNReal.ofReal_lt_top)
  apply ENNReal.tsum_le_tsum
  intro i
  rw [blkTerm,weight_eq,ENNReal.ofReal_mul (Real.rpow_nonneg (scale_pos _).le _)]
  exact mul_le_mul_right (hb i).en _
lemma tail_init [CompleteSpace E] (h: IsCutoff χ) (hp: 1≤p)
    (hf: MemBesov χ p (order p) f) (hc: Continuous f) (j:ℕ) :
    Bound p (remainder χ j f) (tails (amplitude χ p f) j) := by
  have hh := (amp_sum h hp hf).summable (order_nn _) (amp_nn _ _ _)
  refine rem_series_bdd h (embed_top h hp le_rfl hf) hc hp j
    (a := fun i => amplitude χ p f (j+i+1)) ?_ (fun i => tight (blk_lp h hp hf _))
  simpa only [Nat.add_comm j, Nat.add_assoc] using (summable_nat_add_iff (j+1)).mpr hh
end
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma finite_tail (hfin: d.p ≠ ⊤) (hT: 0≤T) :
    ∃ a, WSum (order d.p) a ∧ ∀ t≤T, ∀ j, DB d.p (highPair d.χ j (l.z t)) (a j) := by
  have hs := order_pos d.hp.le hfin
  have h1 := (amp_sum d.cut d.hp.le d.zm.1).tails (amp_nn _ _ _) hs
  have h2 := (amp_sum d.cut d.hp.le d.zm.2).tails (amp_nn _ _ _) hs
  refine l.tail_sum d.hp.le d.spec.lp ?_ (order_le d.hp.le) (h1.add h2) _ hT
  intro j
  have h := tail_init d.cut d.hp.le d.zm.1 d.zc.1 j
  have k := tail_init d.cut d.hp.le d.zm.2 d.zc.2 j
  exact ⟨h.mono (le_add_of_nonneg_right k.nn), k.mono (le_add_of_nonneg_left h.nn)⟩
lemma endpoint_env (hT: 0≤T) (ht: t≤T) (i:ℕ) :
    DB ⊤ (decomp (l.z t) d.χ i) (d.dominant T i) := by
  have hb n := d.uniform_env (d.tick_bound (l.φ n) hT ht) i
  have hc := decomp_cont d.cut le_top (l.z_mem le_top d.ztop t) i
  have he (F: ℕ → SF) (f:SF) (hF: Approx F f) (x:Plane) :
      Tendsto (fun n => block d.χ (F n) i x) atTop (𝓝 (block d.χ f i x)) := by
    simp_rw [block_op d.cut]
    exact (hF.op_loc (scale_pos i) _).point x
  exact ⟨bound_limit (f := fun n => block d.χ (d.frames (l.φ n) t).1 i)
      (fun n => (hb n).1) hc.1 (he _ _ (l.fst_lim t)),
    bound_limit (f := fun n => block d.χ (d.frames (l.φ n) t).2 i)
      (fun n => (hb n).2) hc.2 (he _ _ (l.snd_lim t))⟩
theorem critical_amp (hT: 0≤T) :
    ∃ a, WSum (order d.p) a ∧ ∀ t≤T, ∀ j, DB d.p (decomp (l.z t) d.χ j) (a j) := by
  by_cases ht: d.p = ⊤
  · rw [ht]
    exact ⟨d.dominant T,by simpa [WSum,order] using d.dominant_sum T,
      fun _ hs => l.endpoint_env hT hs⟩
  obtain ⟨a,ha,hb⟩ := l.finite_tail ht hT
  let A := fun j => if j<2 then mass (atom d.cut j)*d.budget d.p T else shellMass d.cut*a (j-2)
  refine ⟨A, (WSum.offset_iff _ _ 2).mp ?_,?_⟩
  · simpa [A] using ha.smul (shellMass d.cut)
  intro t hs j
  have h := l.bound_z d.hp.le d.spec.lp hT hs
  by_cases hj: j<2
  · have he {f:SF} (hf: Bound d.p f (d.budget d.p T)) :
        Bound d.p (block d.χ f j) (A j) := by
      rw [block_op d.cut,show A j = _ from if_pos hj]
      exact (b1 (atom d.cut j).integrable).op (scale_pos _) d.hp.le hf
    exact ⟨he h.1,he h.2⟩
  obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
  have hu := l.z_mem le_top d.ztop t
  rw [show A (i+2) = shellMass d.cut*a i by simp [A]]
  exact ⟨block_high d.cut hu.1 (Nat.lt_succ_self i) d.hp.le (hb t hs i).1,
    block_high d.cut hu.2 (Nat.lt_succ_self i) d.hp.le (hb t hs i).2⟩
theorem critical_z (t:ℝ) :
    MemBesov d.χ d.p (order d.p) (l.G t) ∧ MemBesov d.χ d.p (order d.p) (l.Y t) := by
  obtain ⟨_,ha,hb⟩ := l.critical_amp (le_max_right t 0)
  have h := l.z_mem d.hp.le d.spec.lp t
  exact ⟨besov_of_amp d.cut d.hp.le h.1 ha (fun j => (hb t (le_max_left _ _) j).1),
    besov_of_amp d.cut d.hp.le h.2 ha (fun j => (hb t (le_max_left _ _) j).2)⟩
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
def UniformLp {X:Type} [NormedAddCommGroup X] (p:ℝ≥0∞) (f: ℝ → Plane → X) :=
  ∀ T, 0≤T → ∃ B, ∀ t ∈ Icc (0:ℝ) T, Bound p (f t) B
def Strong {X:Type} [NormedAddCommGroup X] (p:ℝ≥0∞) (f: ℝ → Plane → X) :=
  ContinuousInNorm (fun v => eLpNorm v p volume) f
def LipTime {X:Type} [NormedAddCommGroup X] (p:ℝ≥0∞) (f: ℝ → Plane → X) :=
  ∀ T, 0≤T → ∃ B, ∀ t ∈ Icc (0:ℝ) T, ∀ s ∈ Icc (0:ℝ) T,
    Bound p (f t - f s) (B * |t-s|)
omit [NormedSpace ℝ E] in
lemma TimeBound.unif (h: TimeBound f): UniformLp ⊤ f := by
  intro T hT
  obtain ⟨_,he⟩ := h _ hT
  exact ⟨_,fun _ ht => he _ ht.2⟩
omit [NormedSpace ℝ E] in
lemma UniformLp.mem (h: UniformLp p f) {t:ℝ} (ht: 0≤t): MemLp (f t) p :=
  ((h t ht).choose_spec t ⟨ht,le_rfl⟩).mem
lemma soon_le {t T:ℝ} (h: t<T) :
    ∀ᶠ s in 𝓝[Ici 0] t, s ∈ Icc 0 T :=
  Eventually.and (p := fun s => s ∈ Ici 0) (q := fun s => s≤T) self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h))
omit [NormedSpace ℝ E] in
lemma LipTime.strong (h: LipTime p f): Strong p f := by
  intro t ht
  obtain ⟨B,hB⟩ := h (t+1) (by linarith)
  have hl: Tendsto (fun s => ENNReal.ofReal (B*|s-t|)) (𝓝[Ici 0] t) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (((tendsto_nhdsWithin_of_tendsto_nhds (s := Ici 0)
        (show Tendsto id (𝓝 t) (𝓝 t) from tendsto_id)).sub_const t).abs.const_mul B)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) ((soon_le (lt_add_one t)).mono
      fun s hs => (hB s hs t ⟨ht,(lt_add_one t).le⟩).en)
lemma integral_bound (hp: 1≤p) (hc: Continuous (joint f)) {a b:ℝ}
    (hab: a≤b) (hb: ∀ t ∈ Icc a b, Bound p (f t) M) :
    Bound p (fun x => ∫ t in a..b, f t x) (M*(b-a)) := by
  have hM := (hb a ⟨le_rfl,hab⟩).nn
  simp_rw [intervalIntegral.integral_of_le hab]
  let μ := (volume: Measure ℝ).restrict (Ioc a b)
  have hi: AEStronglyMeasurable (fun z: Plane × ℝ => f z.2 z.1) (volume.prod μ) :=
    (hc.comp continuous_swap).aestronglyMeasurable
  refine bound_of_en hi.integral_prod_right' (mul_nonneg hM (sub_nonneg.mpr hab)) ?_
  have hh := mink hp (g := fun x => ∫ s, f s x ∂μ)
    (f := fun x t => ‖f t x‖ₑ) (w := fun _ => 1) (C := ENNReal.ofReal M)
    hi.enorm aemeasurable_const (Eventually.of_forall fun x => by
      simp only [one_mul]
      exact enorm_integral_le_lintegral_enorm _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [eLpNorm_enorm (f t)]
        exact (hb _ (Ioc_subset_Icc_self ht)).en)
  simpa [μ,Real.volume_Ioc,ENNReal.ofReal_mul hM] using hh
lemma lip_of_law (hp: 1≤p) (hc: Continuous (joint g)) (hb: UniformLp p g)
    (hl: ∀ x t, 0≤t → f t x - f 0 x = ∫ s in (0:ℝ)..t, g s x): LipTime p f := by
  intro T hT
  obtain ⟨B,hB⟩ := hb T hT
  refine ⟨B,?_⟩
  intro t ht s hs
  wlog h: s≤t generalizing t s
  · have hh := (this s hs t ht (le_of_not_ge h)).smul (-1)
    simpa only [neg_one_smul,neg_sub,abs_neg,abs_one,one_mul,abs_sub_comm s t] using hh
  have he: f t - f s = fun x => ∫ a in s..t, g a x := by
    funext x
    have hi := joint_time hc x
    rw [Pi.sub_apply,← sub_sub_sub_cancel_right (f t x) (f s x) (f 0 x),
      hl x _ ht.1,hl x _ hs.1,intervalIntegral.integral_interval_sub_left
        (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  rw [he,abs_of_nonneg (sub_nonneg.mpr h)]
  exact integral_bound hp hc h (fun a ha => hB a ⟨hs.1.trans ha.1,ha.2.trans ht.2⟩)
omit [NormedSpace ℝ E] in
lemma UniformLp.add (hf: UniformLp p f) (hg: UniformLp p g) (hp: 1≤p) :
    UniformLp p (fun t => f t+g t) := by
  intro T hT
  obtain ⟨_,h⟩ := hf T hT
  obtain ⟨_,k⟩ := hg T hT
  exact ⟨_,fun _ ht => (h _ ht).add (k _ ht) hp⟩
omit [NormedSpace ℝ E] in
lemma UniformLp.sub (hf: UniformLp p f) (hg: UniformLp p g) (hp: 1≤p) :
    UniformLp p (fun t => f t-g t) := by
  intro T hT
  obtain ⟨_,h⟩ := hf T hT
  obtain ⟨_,k⟩ := hg T hT
  exact ⟨_,fun _ ht => (h _ ht).sub (k _ ht) hp⟩
lemma UniformLp.smul (hf: UniformLp p f) (c:ℝ) :
    UniformLp p (fun t => c • f t) := by
  intro T hT
  obtain ⟨_,h⟩ := hf T hT
  exact ⟨_,fun _ ht => (h _ ht).smul c⟩
lemma UniformLp.mul {a:Rotation} (ha: UniformLp ⊤ a) (hf: UniformLp p f) :
    UniformLp p (fun t => a t • f t) := by
  intro T hT
  obtain ⟨_,h⟩ := ha T hT
  obtain ⟨_,k⟩ := hf T hT
  exact ⟨_,fun _ ht => (h _ ht).mul (k _ ht)⟩
lemma UniformLp.conv (hf: UniformLp p f) {r:ℝ} (hr: 0<r) (a:Test) (hp: 1≤p) :
    UniformLp p (fun t => op r a (f t)) := by
  intro T hT
  obtain ⟨_,h⟩ := hf T hT
  exact ⟨_,fun _ ht => (b1 a.integrable).op hr hp (h _ ht)⟩
lemma UniformLp.dconv [CompleteSpace E] (hf: UniformLp p f) {r:ℝ} (hr: 0<r)
    (a:Test) (hp: 1≤p) (v:Plane): UniformLp p (fun t => df v (op r a (f t))) := by
  intro T hT
  obtain ⟨B,h⟩ := ((hf.conv hr (D v a) hp).smul r) T hT
  refine ⟨B,fun t ht => ?_⟩
  dsimp only
  rw [op_d_fun hr a hp (hf.mem ht.1)]
  exact h t ht
lemma UniformLp.ddconv [CompleteSpace E] (hf: UniformLp p f) {r:ℝ} (hr: 0<r)
    (a:Test) (hp: 1≤p) (v z:Plane) :
    UniformLp p (fun t => df z (df v (op r a (f t)))) := by
  intro T hT
  obtain ⟨B,h⟩ := ((hf.dconv hr (D v a) hp z).smul r) T hT
  refine ⟨B,fun t ht => ?_⟩
  dsimp only
  rw [op_d_fun hr a hp (hf.mem ht.1),df_smul (op_C1 hr _ hp (hf.mem ht.1))]
  exact h t ht
end
end
section
variable {u:Velocity} {f g w:Rotation} {c b r:ℝ}
section
variable {p:ℝ≥0∞}
section
lemma Evolution.lip (h: Evolution u c b f w) (hu: FieldOK u) (hw: FieldOK w)
    (hp: 1≤p) (hf': UniformLp p f) (hw': UniformLp p w) (hr: 0<r) (a:Test) :
    LipTime p (smoothed r a f) := by
  have hl (i:Fin 2) := hf'.ddconv hr a hp (e i) (e i)
  have hv (i:Fin 2) := ((hu.comp i).bound.unif.mul hf').dconv hr a hp (e i)
  apply lip_of_law hp (h.rhs_cont hu hw hr a) _ (fun x t => h.law hr a x t)
  have he: (fun t => rhs r a (u t) c b (f t) (w t)) =
      fun t => c • (df (e 0) (df (e 0) (op r a (f t))) +
        df (e 1) (df (e 1) (op r a (f t)))) -
        (df (e 0) (op r a (component (u t) 0*f t)) +
          df (e 1) (op r a (component (u t) 1*f t))) + b • op r a (w t) := by
    ext t x
    simp only [rhs,convDiv,lap,Fin.sum_univ_two,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  rw [he]
  exact ((((hl 0).add (hl 1) hp).smul c).sub ((hv 0).add (hv 1) hp) hp).add
    ((hw'.conv hr a hp).smul b) hp
namespace Datum.Limit
variable {d:Datum} (l: Limit d)
lemma unif_z (hp: 1≤p) (hz: DL p d.z) :
    UniformLp p l.G ∧ UniformLp p l.Y ∧ UniformLp p l.w := by
  have h: UniformLp p l.G :=
    fun _ hT => ⟨_,fun _ ht => (l.bound_z hp hz hT ht.2).1⟩
  have k: UniformLp p l.Y :=
    fun _ hT => ⟨_,fun _ ht => (l.bound_z hp hz hT ht.2).2⟩
  exact ⟨h,k,h.sub k hp⟩
lemma smooth_strong (hp: 1≤p) (hz: DL p d.z) (hr: 0<r) (a:Test) :
    Strong p (smoothed r a l.G) ∧ Strong p (smoothed r a l.Y) := by
  obtain ⟨hf,hg,hw⟩ := l.unif_z hp hz
  exact ⟨(l.evolveG.lip l.field_u l.field_w hp hf hw hr a).strong,
    (l.evolveY.lip l.field_u l.field_w hp hg hw hr a).strong⟩
end Datum.Limit
end
end
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
omit [NormedSpace ℝ E] in
lemma Strong.approx (hp: 1≤p) {F: ℕ → ℝ → Plane → E}
    (hc: ∀ j t, AEStronglyMeasurable (F j t) volume)
    (hk: ∀ j, Strong p (F j))
    (hb: ∀ T, 0≤T → ∃ a: ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 T, ∀ j, Bound p (f t-F j t) (a j)): Strong p f := by
  intro t ht
  rw [ENNReal.tendsto_nhds_zero]
  intro ε he
  obtain ⟨r,_,hr,hε⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have hr': 0<r/3 := div_pos (ENNReal.ofReal_pos.mp hr) (by norm_num)
  obtain ⟨a,ha,h⟩ := hb (t+1) (by linarith)
  obtain ⟨j,hj⟩ := (ha.eventually (gt_mem_nhds hr')).exists
  filter_upwards [soon_le (lt_add_one t),
    ENNReal.tendsto_nhds_zero.mp (hk j t ht) _ (ENNReal.ofReal_pos.mpr hr')] with s hs hst
  have he' := bound_of_en ((hc j s).sub (hc j t)) hr'.le hst
  have hh := (((h s hs j).add he' hp).sub (h t ⟨ht,(lt_add_one t).le⟩ j) hp)
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hh
  exact hh.en.trans ((ENNReal.ofReal_le_ofReal (show a j+r/3+a j≤r by linarith)).trans hε.le)
omit [NormedSpace ℝ E] in
lemma Strong.sub (hf: Strong p f) (hg: Strong p g) (hp: 1≤p)
    (hm: ∀ t≥0, MemLp (f t) p) (hn: ∀ t≥0, MemLp (g t) p) :
    Strong p (fun t => f t - g t) := by
  intro t ht
  have h := (hf t ht).add (hg t ht)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [sub_sub_sub_comm]
  exact eLpNorm_sub_le ((hm s hs).sub (hm _ ht)).1 ((hn s hs).sub (hn _ ht)).1 hp
lemma Strong.smul (hf: Strong p f) (c:ℝ): Strong p (fun t => c • f t) := by
  intro t ht
  simp only [← smul_sub,eLpNorm_const_smul]
  simpa using ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) (hf t ht) (Or.inr enorm_ne_top)
end
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
lemma tail_lim (a: ℕ → ℝ): Tendsto (tails a) atTop (𝓝 0) := by
  refine ((tendsto_sum_nat_add a).comp (tendsto_add_atTop_nat 1)).congr (fun j => ?_)
  simp only [Function.comp_apply,tails,Nat.add_comm j,Nat.add_assoc]
lemma rem_test (h: IsCutoff χ) (hp: 1≤p) (a:Test) :
    Tendsto (fun j => lpNorm (remainder χ j a) p volume) atTop (𝓝 0) := by
  let L := lpNorm (sd a) p volume
  let b := fun i => L*tiny i*moment (KS (shellT h))
  have hb: Summable b := (tiny_sum.mul_left L).mul_right _
  have hm: Modulus p a L := bound_df hp (a.smooth 1) (tight ((sd a).memLp p volume))
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun j => ?_) (tail_lim b)
  refine (rem_series_bdd h (a.memLp ⊤ volume) a.continuous hp j
    (a := fun i => b (j+i+1)) ?_ (fun i => ?_)).le
  · simpa only [Nat.add_comm j, Nat.add_assoc] using (summable_nat_add_iff (j+1)).mpr hb
  · rw [block_op h]
    exact cancel_bound (scale_pos _) _ (atom_zero h (Nat.succ_pos _)) hp (a.memLp p volume)
      a.continuous lpNorm_nonneg hm
lemma approx_lp (hp: 1≤p) (ht: p ≠ ⊤) (hf: MemLp f p)
    {ε:ℝ} (he: 0<ε): ∃ a:Test, Bound p (f - (a:SF)) ε := by
  let: Fact (1≤p) := ⟨hp⟩
  obtain ⟨a,ha⟩ := (SchwartzMap.denseRange_toLpCLM (E := Plane) (F := ℝ) ht
    (μ := (volume: Measure Plane))).exists_dist_lt (hf.toLp f) he
  have hm := a.memLp p (volume: Measure Plane)
  rw [dist_eq_norm] at ha
  change ‖hf.toLp f - hm.toLp a‖ < ε at ha
  rw [← hf.toLp_sub hm, Lp.norm_toLp,toReal_eLpNorm (hf.sub hm).1] at ha
  exact ⟨a,hf.sub hm,ha.le⟩
lemma rem_lp_lim (h: IsCutoff χ) (hp: 1≤p) (ht: p ≠ ⊤) (hf: MemLp f p)
    (hb: MemLp f ⊤): Tendsto (fun j => lpNorm (remainder χ j f) p volume) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hr: 0<remC h := add_pos_of_pos_of_nonneg zero_lt_one (freqMass_nn _)
  obtain ⟨a,ha⟩ := approx_lp hp ht hf (div_pos (half_pos he) hr)
  filter_upwards [(rem_test h hp a).eventually (gt_mem_nhds (half_pos he))] with j hj
  have hh := rem_bdd h hp ha j
  rw [rem_sub h hb (a.memLp ⊤ volume), mul_div_cancel₀ _ hr.ne'] at hh
  have hn := hh.add (tight (rem_bdd h hp (tight (a.memLp p volume)) j).mem) hp
  rw [sub_add_cancel] at hn
  rw [dist_zero_right, Real.norm_of_nonneg lpNorm_nonneg]
  exact hn.le.trans_lt (by linarith)
lemma initial_tails {d:Datum} (hp: 1≤p) (hz: DL p d.z) :
    ∃ a: ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ j, DB p (highPair d.χ j d.z) (a j) := by
  have hm {f:SF} (hc: Continuous f) (hm: MemBesov d.χ d.p (order d.p) f) (hf: MemLp f p) :
      Tendsto (fun j => lpNorm (remainder d.χ j f) p volume) atTop (𝓝 0) := by
    by_cases ht: p = ⊤
    · subst p
      have he := embed_top d.cut d.hp.le le_rfl hm
      apply squeeze_zero (fun _ => lpNorm_nonneg) _ (tail_lim (major d.χ d.p f))
      intro j
      have hs := major_sum d.cut le_rfl hm
      refine (rem_series_bdd d.cut he hc le_top j (a := fun i => major d.χ d.p f (j+i+1))
        ?_ (fun i => bound_unif (blk_C1 d.cut le_top he _).continuous
          (major_bound d.cut d.hp.le hm _))).le
      simpa only [Nat.add_comm j, Nat.add_assoc] using (summable_nat_add_iff (j+1)).mpr hs
    exact rem_lp_lim d.cut hp ht hf (embed_top d.cut d.hp.le le_rfl hm)
  have hh := (hm d.zc.1 d.zm.1 hz.1).add (hm d.zc.2 d.zm.2 hz.2)
  rw [zero_add] at hh
  refine ⟨_,hh,fun j => ?_⟩
  exact ⟨(tight (rem_bdd d.cut hp (tight hz.1) j).mem).mono
    (le_add_of_nonneg_right lpNorm_nonneg),
    (tight (rem_bdd d.cut hp (tight hz.2) j).mem).mono (le_add_of_nonneg_left lpNorm_nonneg)⟩
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma strong_z (hp: 1≤p) (hz: DL p d.z) :
    Strong p l.G ∧ Strong p l.Y ∧ Strong p l.w := by
  let F := fun (j:ℕ) (t:ℝ) => S d.χ j (l.G t)
  let H := fun (j:ℕ) (t:ℝ) => S d.χ j (l.Y t)
  have hc j: Strong p (F j) ∧ Strong p (H j) := by
    have h := l.smooth_strong hp hz (scale_pos j) (KS (cutT d.cut))
    simp only [F,H,S_op d.cut]
    exact h
  have ht (s:ℝ) := l.z_mem le_top d.ztop s
  obtain ⟨a,ha,hb⟩ := initial_tails hp hz
  have h1: Strong p l.G := by
    refine Strong.approx hp (F := F)
      (fun _ t => (top_S d.cut (ht t).1 _).1) (fun j => (hc j).1) ?_
    intro T hT
    obtain ⟨_,he,h⟩ := l.tail_zero hp hz hb ha T hT
    exact ⟨_,he, fun _ hs j => (h _ hs.2 j).1⟩
  have h2: Strong p l.Y := by
    refine Strong.approx hp (F := H)
      (fun _ t => (top_S d.cut (ht t).2 _).1) (fun j => (hc j).2) ?_
    intro T hT
    obtain ⟨_,he,h⟩ := l.tail_zero hp hz hb ha T hT
    exact ⟨_,he, fun _ hs j => (h _ hs.2 j).2⟩
  have hu := l.unif_z hp hz
  exact ⟨h1,h2,h1.sub h2 hp (fun _ ht => hu.1.mem ht) (fun _ ht => hu.2.1.mem ht)⟩
theorem vorticity (hp: 1≤p) (hz: DL p d.z) (α:ℝ) :
    HasVorticityRegularity p l.u (l.m α) := by
  have hh := l.unif_z hp hz
  have hs := l.strong_z hp hz
  refine ⟨fun t ht => ?_,?_,hs.2.1.smul (d.κ/α)⟩
  · rw [l.u_curl]
    exact ⟨hh.2.2.mem ht, (hh.2.1.mem ht).const_smul _⟩
  · simp_rw [l.u_curl]
    exact hs.2.2
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
section
def BesovAmp {X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (χ:SF)
    (p:ℝ≥0∞) (s:ℝ) (f: ℝ → Plane → X) :=
  ∀ T, 0≤T → ∃ a, WSum s a ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ j, Bound p (block χ (f t) j) (a j)
variable {χ:SF} {s:ℝ}
lemma BesovAmp.slices (ha: BesovAmp χ p s f) (h: IsCutoff χ) (hp: 1≤p)
    (hf: UniformLp p f) {t:ℝ} (ht: 0≤t): MemBesov χ p s (f t) := by
  obtain ⟨a,hs,hb⟩ := ha _ ht
  exact besov_of_amp h hp (hf.mem ht) hs (hb t ⟨ht,le_rfl⟩)
lemma lim_zero_mul {a:ℝ≥0∞} {m: ℝ → ℝ≥0∞} {l: Filter ℝ}
    (hm: Tendsto m l (𝓝 0)) (ha: a ≠ ⊤): Tendsto (fun i => a*m i) l (𝓝 0) := by
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := a) hm (Or.inr ha)
lemma strong_mult {a:Test} (hs: Strong p f) (hf: UniformLp p f) (hp: 1≤p)
    {t:ℝ} (ht: 0≤t) (w:ℝ≥0∞) (hw: w ≠ ⊤) :
    Tendsto (fun y => w*eLpNorm (applyMultiplier a (f y-f t)) p)
      (𝓝[Ici 0] t) (𝓝 0) := by
  have hi := K_integrable a
  have hm: MemLp (K a) 1 := memLp_one_iff_integrable.mpr hi
  have h0 := lim_zero_mul (hs t ht) hm.2.ne
  have h1 := lim_zero_mul h0 hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [apply_cv]
  exact mul_le_mul_right (young hp hi.1 ((hf.mem (show 0≤y from hy)).sub (hf.mem ht)).1) _
lemma besov_split (χ:SF) (p:ℝ≥0∞) (s:ℝ) (v: Plane → E) :
    besovNorm χ p s v = ENNReal.ofReal ((2:ℝ)^(-s))*eLpNorm (applyMultiplier χ v) p +
      (weight s 0*eLpNorm (applyMultiplier (band χ 0) v) p + ∑' i, if i = 0 then 0 else blkTerm χ p s v i) := by
  rw [besov_eq, ENNReal.tsum_eq_add_tsum_ite 0]
  congr 2
  refine tsum_congr fun i => ?_
  cases i <;> simp [blkTerm,block,symb]
end
section
variable {χ:SF} {s:ℝ}
lemma BesovAmp.strong (ha: BesovAmp χ p s f) (h: IsCutoff χ) (hp: 1≤p)
    (hf: UniformLp p f) (hs: Strong p f): ContinuousInNorm (besovNorm χ p s) f := by
  intro t ht
  obtain ⟨a,hsum,hb⟩ := ha (t+1) (by linarith)
  have ht': t ∈ Icc (0:ℝ) (t+1) := ⟨ht,(lt_add_one t).le⟩
  let H := fun i => ENNReal.ofReal (scale i ^ s*(a i + a i))
  let F := fun y i => if i = 0 then 0 else blkTerm χ p s (f y-f t) i
  have hbound: ∀ᶠ y in 𝓝[Ici 0] t, ∀ᵐ i ∂Measure.count, F y i≤H i := by
    filter_upwards [soon_le (lt_add_one t)] with y hy
    filter_upwards with i
    unfold F
    split
    · exact bot_le
    unfold H
    rw [blkTerm,block_sub h hp (hf.mem hy.1) (hf.mem ht) i, weight_eq,
      ENNReal.ofReal_mul (Real.rpow_nonneg (scale_pos _).le _)]
    exact mul_le_mul_right ((hb y hy i).sub (hb _ ht' i) hp).en _
  have hfin: ∫⁻ i, H i ∂Measure.count ≠ ⊤ := by
    rw [lintegral_count]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (Real.rpow_nonneg (scale_pos i).le s)
        (add_nonneg (hb t ht' i).nn (hb t ht' i).nn)) (hsum.add hsum)).symm.trans_ne ENNReal.ofReal_ne_top
  have hlim: ∀ᵐ i ∂Measure.count, Tendsto (fun y => F y i) (𝓝[Ici 0] t) (𝓝 0) := by
    filter_upwards with i
    cases i with
    | zero => exact tendsto_const_nhds
    | succ i =>
      simp only [F,Nat.succ_ne_zero,if_false]
      exact strong_mult (a := bandT h (i+1)) hs hf hp ht _ (weight_fin _ _)
  have hh := tendsto_lintegral_filter_of_dominated_convergence (f := fun _ => 0) H
    (Eventually.of_forall fun _ => measurable_of_countable _) hbound hfin hlim
  rw [lintegral_zero] at hh
  simp_rw [lintegral_count] at hh
  have hz := strong_mult (a := cutT h) hs hf hp ht (ENNReal.ofReal ((2:ℝ)^(-s))) ENNReal.ofReal_ne_top
  have hi := strong_mult (a := bandT h 0) hs hf hp ht _ (weight_fin s 0)
  have hk := hz.add (hi.add hh)
  rw [zero_add,zero_add] at hk
  simp_rw [besov_split]
  exact hk
end
end
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma amp_y: BesovAmp d.χ d.p (order d.p) l.Y := by
  intro T hT
  obtain ⟨_,ha,hb⟩ := l.critical_amp hT
  exact ⟨_,ha,fun _ ht j => (hb _ ht.2 j).2⟩
lemma amp_w: BesovAmp d.χ d.p (order d.p) l.w := by
  intro T hT
  obtain ⟨_,ha,hb⟩ := l.critical_amp hT
  refine ⟨_,ha.smul 2,fun t ht j => ?_⟩
  have h := l.z_mem d.hp.le d.spec.lp t
  change Bound _ (block _ ((l.z t).1-(l.z t).2) _) _
  rw [block_sub d.cut d.hp.le h.1 h.2]
  exact (hb _ ht.2 j).spin d.hp.le
lemma amp_m (α:ℝ): BesovAmp d.χ d.p (order d.p) (l.m α) := by
  intro T hT
  obtain ⟨_,ha,hb⟩ := l.amp_y T hT
  refine ⟨_,ha.smul |d.κ/α|,fun t ht j => ?_⟩
  let L := (d.κ/α) • ContinuousLinearMap.id ℝ ℝ
  change Bound _ (block _ (L ∘ (l.z t).2) _) _
  rw [block_map d.cut d.hp.le (l.z_mem d.hp.le d.spec.lp t).2]
  exact (hb t ht j).smul _
lemma m_strong (α:ℝ): ContinuousInNorm (besovNorm d.χ d.p (order d.p)) (l.m α) :=
  (l.amp_m α).strong d.cut d.hp.le ((l.unif_z d.hp.le d.spec.lp).2.1.smul _)
    ((l.strong_z d.hp.le d.spec.lp).2.1.smul _)
lemma grad_u (hT: 0≤T) (ht: t≤T) (x:Plane) :
    ‖fderiv ℝ (l.u t) x‖ ≤ d.grad₀ + ∑' i, gradMajor d T i := by
  rw [u,fderiv_add (d.uc.differentiable one_ne_zero x) (l.d_corr t x).differentiableAt,
    (l.d_corr t x).fderiv]
  exact (norm_add_le _ _).trans (add_le_add (d.grad_bound x)
    ((norm_tsum_le_tsum_norm (l.summable_grad t x).norm).trans
      ((l.summable_grad t x).norm.tsum_le_tsum (fun i => l.grad_pair hT ht i x) (gradMajor_sum d T))))
lemma amp_u (hu: UniformLp d.p l.u): BesovAmp d.χ d.p (1+order d.p) l.u := by
  intro T hT
  obtain ⟨a,ha,hb⟩ := l.amp_w T hT
  obtain ⟨B,hB⟩ := hu T hT
  let A := fun i => if i = 0 then mass (atom d.cut i)*B else tiny i*(bsMass d.cut*a i)
  refine ⟨A, (WSum.offset_iff _ _ 1).mp ?_,?_⟩
  · simpa [A,add_comm (order d.p) 1] using ((ha.smul (bsMass d.cut)).tiny.offset 1)
  intro t ht j
  cases j with
  | zero =>
    rw [block_op d.cut]
    exact (b1 (atom d.cut 0).integrable).op (scale_pos _) d.hp.le (hB _ ht)
  | succ i =>
    change Bound _ (applyMultiplier (dil (scale (i+1)) (shell d.χ)) (l.u t)) _
    rw [← inverse_band d.cut (scale_pos _) (l.u_time.unif.mem ht.1) (l.u_C1 t)
      (l.grad_u hT ht.2) (l.u_sol t),l.u_curl]
    exact bs_lp d.cut (scale_pos _) d.hp.le (hb t ht (i+1))
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] {p q:ℝ≥0∞} {M N:ℝ} {f g: Plane → E}
lemma Bound.raise (hf: Bound p f M) (ht: Bound ⊤ f M) (hp: 1≤p) (hq: p≤q) :
    Bound q f M := by
  by_cases hqt: q = ⊤
  · exact hqt.symm ▸ ht
  have hpt := ne_top_of_le_ne_top hqt hq
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hq0 := (zero_lt_one.trans_le (hp.trans hq)).ne'
  have h1 := ENNReal.toReal_pos hp0 hpt
  have h2 := ENNReal.toReal_pos hq0 hqt
  have hd := sub_nonneg.mpr (ENNReal.toReal_mono hqt hq)
  apply bound_of_en hf.mem.1 hf.nn
  rw [← ENNReal.rpow_le_rpow_iff h2,eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt,
    one_div, ENNReal.rpow_inv_rpow h2.ne']
  have h := ENNReal.rpow_le_rpow hf.en h1.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,one_div,ENNReal.rpow_inv_rpow h1.ne'] at h
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal M ^ (q.toReal-p.toReal) * ‖f x‖ₑ ^ p.toReal := by
      apply lintegral_mono_ae
      filter_upwards [ht.ae] with x hx
      conv_lhs => rw [← sub_add_cancel q.toReal p.toReal,ENNReal.rpow_add_of_nonneg _ _ hd h1.le]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (by simpa using ENNReal.ofReal_le_ofReal hx) hd) _
    _≤_ := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.ofReal_ne_top)]
      apply (mul_le_mul_right h _).trans
      rw [← ENNReal.rpow_add_of_nonneg _ _ hd h1.le,sub_add_cancel]
lemma Bound.up (hf: Bound p f M) (ht: Bound ⊤ f N) (hp: 1≤p) (hq: p≤q) :
    Bound q f (max M N) := (hf.mono (le_max_left _ _)).raise (ht.mono (le_max_right _ _)) hp hq
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
def crossMass (a:Test) (p:ℝ≥0∞) := max (mass a) (lpNorm a p.conjExponent volume)
lemma op_raise (hr: 0<r) (a:Test) (hp: 1≤p) (hq: p≤q) (hf: Bound p f M) :
    Bound q (op r a f) (r^(order p-order q)*(crossMass a p*M)) := by
  have hu := (b1 a.integrable).op hr hp hf
  have hv := bound_unif (op_C1 hr a hp hf.mem).continuous (op_point hr a hp hf)
  have hc := (hu.up hv hp hq).mem
  have hm: 0≤crossMass a p*M := mul_nonneg (le_max_of_le_left (mass_nn a)) hf.nn
  apply bound_of_en hc.1 (mul_nonneg (Real.rpow_nonneg hr.le _) hm)
  have hq' := Real.rpow_pos_of_pos hr (order q)
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hq').ne' ENNReal.ofReal_ne_top,
    ← zoom_norm hr hc 0, ← ENNReal.ofReal_mul hq'.le, ← mul_assoc,
    ← Real.rpow_add hr,add_sub_cancel]
  have hrp := Real.rpow_nonneg hr.le (order p)
  have hl: Bound p (zoom r 0 (op r a f)) (r^order p*(crossMass a p*M)) := by
    refine bound_of_en (zoom_mem hr hu.mem 0).1 (mul_nonneg hrp hm) ?_
    rw [zoom_norm hr hu.mem, ENNReal.ofReal_mul hrp]
    exact mul_le_mul_right (hu.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.nn)).en _
  have ht: Bound ⊤ (zoom r 0 (op r a f)) (r^order p*(crossMass a p*M)) := by
    apply bound_unif (by unfold zoom; exact (op_C1 hr a hp hf.mem).continuous.comp (by fun_prop))
    intro x
    apply (op_point hr a hp hf _).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hf.nn) hrp
  exact (hl.raise ht hp hq).en
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
def swirl (r:ℝ) (a:Test) (t:ℝ) :=
  rhs r a (l.u t) 0 d.b (l.G t) (l.w t) - rhs r a (l.u t) d.κ d.b (l.Y t) (l.w t)
lemma swirl_cont (hr: 0<r) (a:Test): Continuous (joint (l.swirl r a)) :=
  (l.evolveG.rhs_cont l.field_u l.field_w hr a).sub
    (l.evolveY.rhs_cont l.field_u l.field_w hr a)
lemma swirl_law (hr: 0<r) (a:Test) (ht: 0≤t) :
    op r a (l.delta t) = fun x => ∫ s in (0:ℝ)..t, l.swirl r a s x := by
  have he (s:ℝ): op r a (l.w s) = op r a (l.G s) - op r a (l.Y s) :=
    op_sub hr a le_top (l.evolveG.bound.top s) (l.evolveY.bound.top s)
  have hw: l.w 0 = curl d.u := sub_eq_zero.mp l.delta_zero
  rw [delta,← hw,op_sub hr a le_top (l.time_w.top _) (l.time_w.top _),he,he,sub_sub_sub_comm]
  funext x
  have hg := joint_time (l.evolveG.rhs_cont l.field_u l.field_w hr a) x
  have hy := joint_time (l.evolveY.rhs_cont l.field_u l.field_w hr a) x
  simp only [Pi.sub_apply,l.evolveG.law hr a x t ht,l.evolveY.law hr a x t ht]
  exact (intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hy.intervalIntegrable _ _)).symm
lemma swirl_eq (hr: 0<r) (a:Test) (t:ℝ) :
    l.swirl r a t = -d.κ • lap (op r a (l.Y t)) - convDiv r a (l.u t) (l.w t) := by
  have he (i:Fin 2): df (e i) (op r a (component (l.u t) i*l.w t)) =
      df (e i) (op r a (component (l.u t) i*l.G t)) -
      df (e i) (op r a (component (l.u t) i*l.Y t)) := by
    have hg := ((l.field_u.comp i).mul l.evolveG.field).bound.top t
    have hy := ((l.field_u.comp i).mul l.evolveY.field).bound.top t
    change df (e i) (op r a (component (l.u t) i*(l.G t - l.Y t))) = _
    rw [mul_sub, op_d_fun hr a le_top (hg.sub hy), op_sub hr _ le_top hg hy, smul_sub,
      op_d_fun hr a le_top hg,op_d_fun hr a le_top hy]
  funext x
  simp only [swirl,rhs,convDiv,he,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib]
  ring
section
variable {q:ℝ≥0∞}
lemma swirl_bound (a:Test) (hp: 1≤p) (hq: p≤q) (hy: UniformLp q l.Y)
    (hu: ∀ i, UniformLp p (fun t => component (l.u t) i*l.w t)) (hT: 0≤T) :
    ∃ A B, ∀ r:ℝ, 0<r → ∀ t ∈ Icc 0 T,
      Bound q (l.swirl r a t) (r*(r*A + r^(order p-order q)*B)) := by
  have hq' := hp.trans hq
  obtain ⟨Y,hY⟩ := hy T hT
  let A := fun i => mass (D (e i) (D (e i) a))*Y
  have hd (i:Fin 2) {r:ℝ} (hr: 0<r) {t:ℝ} (ht: t ∈ Icc 0 T) :
      Bound q (df (e i) (df (e i) (op r a (l.Y t)))) (r*(r*A i)) := by
    have hm := (hY _ ht).mem
    rw [op_d_fun hr a hq' hm,df_smul (op_C1 hr _ hq' hm),op_d_fun hr _ hq' hm]
    have hb := (((b1 (D (e i) (D (e i) a)).integrable).op hr hq' (hY t ht)).smul r).smul r
    rwa [abs_of_pos hr] at hb
  choose C hC using fun i => hu i T hT
  let B := fun i => crossMass (D (e i) a) p*C i
  have hf (i:Fin 2) {r:ℝ} (hr: 0<r) {t:ℝ} (ht: t ∈ Icc 0 T) :
      Bound q (df (e i) (op r a (component (l.u t) i*l.w t)))
        (r*(r^(order p-order q)*B i)) := by
    rw [op_d_fun hr a hp (hC i t ht).mem]
    have hb := (op_raise hr (D (e i) a) hp hq (hC i t ht)).smul r
    rwa [abs_of_pos hr] at hb
  refine ⟨|-d.κ| *(A 0+A 1),B 0+B 1,fun r hr t ht => ?_⟩
  rw [l.swirl_eq hr]
  have h := ((((hd 0 hr ht).add (hd 1 hr ht) hq').smul (-d.κ))).sub
    ((hf 0 hr ht).add (hf 1 hr ht) hq') hq'
  have h1: lap (op r a (l.Y t)) = _ := funext fun x => Fin.sum_univ_two
    (fun i => df (e i) (df (e i) (op r a (l.Y t))) x)
  have h2: convDiv r a (l.u t) (l.w t) = _ := funext fun x => Fin.sum_univ_two
    (fun i => df (e i) (op r a (component (l.u t) i*l.w t)) x)
  rw [h1,h2]
  exact h.mono (by apply le_of_eq;ring)
lemma vel_major (hp: 1≤p) (hq: p<q) (hz: DL q d.z)
    (hu: ∀ i, UniformLp p (fun t => component (l.u t) i*l.w t)) (hT: 0≤T) :
    ∃ a, Summable a ∧ ∀ t ∈ Icc 0 T, ∀ i:ℕ, Bound q (bsPair d.cut i (l.delta t)) (a i) := by
  have hq' := hp.trans hq.le
  have hs: 0<order p - order q := by
    refine sub_pos.mpr (mul_lt_mul_of_pos_left (?_) (by norm_num: (0:ℝ)<2))
    exact (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq').ne')
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne')).mpr (ENNReal.inv_lt_inv.mpr hq)
  let a := KS (shellT d.cut)
  obtain ⟨A,B,he⟩ := l.swirl_bound a hp hq.le (l.unif_z hq' hz).2.1 hu hT
  have h1 := (((tiny_sum.mul_right A).add ((tiny_pow hs).mul_right B)).mul_left
    (bsMass d.cut)).mul_right T
  have h2 := ((summable_nat_add_iff 1).mpr tiny_sum).mul_right
    (bsMass d.cut*(mass a*d.wSize q T))
  refine ⟨_,h1.add h2,fun t ht i => ?_⟩
  have hl: Bound q (bandR d.χ (tiny i) (l.delta t))
      (tiny i*(tiny i*A+tiny i^(order p-order q)*B)*T) := by
    rw [bandR_op d.cut (tiny_pos i),l.swirl_law (tiny_pos i) a ht.1]
    have h := integral_bound hq' (l.swirl_cont (tiny_pos i) a) ht.1
      (fun s hs => he _ (tiny_pos i) s ⟨hs.1,hs.2.trans ht.2⟩)
    rw [sub_zero] at h
    exact h.mono (mul_le_mul_of_nonneg_left ht.2 (he _ (tiny_pos i) 0 ⟨le_rfl,hT⟩).nn)
  have hh := (b1 a.integrable).op (scale_pos (i+1)) hq' (l.delta_bound hq' hz hT ht.2)
  change Bound q (op _ (KS (shellT d.cut)) _) _ at hh
  rw [← bandR_op d.cut (scale_pos _)] at hh
  refine ((bs_lp d.cut (tiny_pos i) hq' hl).add (bs_lp d.cut (scale_pos _) hq' hh) hq').mono ?_
  exact add_le_add (le_of_eq (by have := tiny_pos i; field_simp)) le_rfl
end
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
omit [NormedSpace ℝ E] in
lemma uniform_series (hp: 1≤p) {F: ℕ → ℝ → Plane → E} (hf: Continuous (joint f))
    (hs: ∀ t x, HasSum (fun i => F i t x) (f t x))
    (hk: ∀ i, Strong p (F i))
    (hb: ∀ T, 0≤T → ∃ a, Summable a ∧ ∀ t ∈ Icc 0 T, ∀ i, Bound p (F i t) (a i)) :
    UniformLp p f ∧ Strong p f := by
  constructor
  · intro T hT
    obtain ⟨_,ha,h⟩ := hb T hT
    exact ⟨_,fun t ht => Bound.series hp ha (h _ ht) (joint_slice hf t)
      (fun x => (hs t x).tendsto_sum_nat)⟩
  intro t ht
  obtain ⟨a,ha,h⟩ := hb (t+1) (by linarith)
  have ht': t ∈ Icc (0:ℝ) (t+1) := ⟨ht,(lt_add_one t).le⟩
  let H := fun i => ENNReal.ofReal (a i+a i)
  let G := fun s i => eLpNorm (F i s - F i t) p
  have hbound: ∀ᶠ s in 𝓝[Ici 0] t, ∀ᵐ i ∂Measure.count, G s i≤H i := by
    filter_upwards [soon_le (lt_add_one t)] with s hs'
    exact Eventually.of_forall fun i => ((h _ hs' i).sub (h _ ht' i) hp).en
  have hfin: ∫⁻ i, H i ∂Measure.count ≠ ⊤ := by
    rw [lintegral_count]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun i => add_nonneg (h t ht' i).nn (h t ht' i).nn) (ha.add ha)).symm.trans_ne ENNReal.ofReal_ne_top
  have hh := tendsto_lintegral_filter_of_dominated_convergence (f := fun _ => 0) H
    (Eventually.of_forall fun _ => measurable_of_countable _) hbound hfin
    (Eventually.of_forall fun i => hk i t ht)
  rw [lintegral_zero] at hh
  simp_rw [lintegral_count] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [soon_le (lt_add_one t)] with s hs'
  exact lp_series hp (f := fun i => F i s - F i t)
    (fun i => (h _ hs' i).mem.1.sub (h _ ht' i).mem.1) (fun x => (hs s x).sub (hs t x))
end
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
def bsC (h: IsCutoff χ) (r:ℝ) := r⁻¹*(bsMass h*shellMass h)
lemma bs_bound' (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: Bound p f M) :
    Bound p (bs h r f) (bsC h r*M) := by
  rw [bsC,mul_assoc,mul_assoc]
  apply bs_lp h hr hp
  rw [bandR_op h hr]
  exact (b1 (KS (shellT h)).integrable).op hr hp hf
lemma pair_en (h: IsCutoff χ) (i:ℕ) (hp: 1≤p) (hf: MemLp f p) (hg: MemLp g p) :
    eLpNorm (bsPair h i f - bsPair h i g) p ≤
      ENNReal.ofReal (bsC h (tiny i) + bsC h (scale (i+1)))*eLpNorm (f-g) p := by
  rw [bsPair,bsPair,add_sub_add_comm,← bs_sub h (tiny_pos i) hp hf hg,
    ← bs_sub h (scale_pos _) hp hf hg,← ofReal_lpNorm (hf.sub hg),
    ← ENNReal.ofReal_mul' lpNorm_nonneg,add_mul]
  exact ((bs_bound' h (tiny_pos i) hp (tight (hf.sub hg))).add
    (bs_bound' h (scale_pos _) hp (tight (hf.sub hg))) hp).en
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
section
variable {q:ℝ≥0∞}
lemma pair_strong (hq: 1≤q) (hz: DL q d.z) (i:ℕ) :
    Strong q (fun t => bsPair d.cut i (l.delta t)) := by
  intro t ht
  have h := (l.strong_z hq hz).2.2 t ht
  have h1 := lim_zero_mul h (ENNReal.ofReal_ne_top (r :=
    bsC d.cut (tiny i) + bsC d.cut (scale (i+1))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [soon_le (lt_add_one t)] with s hs
  have he := pair_en d.cut i hq (l.delta_bound hq hz (show 0≤t+1 by linarith) hs.2).mem
    (l.delta_bound hq hz ht le_rfl).mem
  rwa [delta,delta,sub_sub_sub_cancel_right] at he
lemma correction_lp (hp: 1≤p) (hq: p<q) (hz: DL q d.z)
    (hu: ∀ i, UniformLp p (fun t => component (l.u t) i*l.w t)) :
    UniformLp q l.correction ∧ Strong q l.correction := by
  have hq' := hp.trans hq.le
  refine uniform_series hq' l.correction_cont ?_ (l.pair_strong hq' hz) (fun _ =>
    l.vel_major hp hq hz hu)
  intro t x
  exact ((d.major_sum (max t 0)).of_norm_bounded
    fun i => l.pair_bound (le_max_right _ _) (le_max_left _ _) i x).hasSum
lemma u_lp (hp: 1≤p) (hq: p<q) (hz: DL q d.z) (hi: MemLp d.u q)
    (hu: ∀ i, UniformLp p (fun t => component (l.u t) i*l.w t)) :
    UniformLp q l.u ∧ Strong q l.u := by
  have h := l.correction_lp hp hq hz hu
  have hb: UniformLp q (fun _ => d.u) := fun _ _ => ⟨_,fun _ _ => tight hi⟩
  refine ⟨hb.add h.1 (hp.trans hq.le),fun t ht => ?_⟩
  simpa only [u,add_sub_add_left_eq_sub] using h.2 t ht
end
end
end Datum.Limit
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
lemma Mem_up {E:Type} [NormedAddCommGroup E] {v: Plane → E}
    (h: MemLp v p) (h': MemLp v ⊤) (hp: 1≤p) (hq: p≤q): MemLp v q :=
  ((tight h).up (tight h') hp hq).mem
lemma DL.up {z:Duo} (h: DL p z) (h': DL ⊤ z) (hp: 1≤p) (hq: p≤q): DL q z :=
  ⟨Mem_up h.1 h'.1 hp hq,Mem_up h.2 h'.2 hp hq⟩
lemma raise_indices (hp: 1<p) (h: p ≠ ⊤) :
    ∃ q r, p<q ∧ 1≤r ∧ r<p ∧ q.HolderTriple p r := by
  have ht: p⁻¹<1 := by simpa using ENNReal.inv_lt_inv.mpr hp
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min (ENNReal.inv_pos.mpr h)
    (tsub_pos_of_lt ht))
  have h1 := (lt_min_iff.mp hx').1
  have h2 := (lt_min_iff.mp hx').2
  refine ⟨x⁻¹,(x+p⁻¹)⁻¹,?_,?_,?_,⟨by rw [inv_inv,inv_inv]⟩⟩
  · rw [← ENNReal.inv_lt_inv,inv_inv]
    exact h1
  · rw [← ENNReal.inv_le_inv,inv_inv,inv_one]
    exact (add_le_add_left h2.le _).trans (tsub_add_cancel_of_le ht.le).le
  rw [← ENNReal.inv_lt_inv,inv_inv,add_comm]
  exact ENNReal.lt_add_right (ht.trans_le le_top).ne hx.ne'
lemma space_product {a b:Rotation} {r:ℝ≥0∞} (ha: UniformLp p a)
    (hb: UniformLp q b) [p.HolderTriple q r]: UniformLp r (fun t => a t*b t) := by
  intro T hT
  obtain ⟨A,hA⟩ := ha T hT
  obtain ⟨B,hB⟩ := hb T hT
  refine ⟨A*B,fun t ht => ?_⟩
  have hu := hA t ht
  have hv := hB t ht
  refine bound_of_en (hu.mem.1.mul hv.mem.1) (mul_nonneg hu.nn hv.nn) ?_
  rw [ENNReal.ofReal_mul hu.nn]
  exact (eLpNorm_smul_le_mul_eLpNorm hv.mem.1 hu.mem.1).trans (mul_le_mul' hu.en hv.en)
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma flux_p (hp: 1≤p) (hz: DL p d.z) (i:Fin 2) :
    UniformLp p (fun t => component (l.u t) i*l.w t) :=
  (l.field_u.comp i).bound.unif.mul (l.unif_z hp hz).2.2
lemma u_component (h: UniformLp p l.u) (i:Fin 2) :
    UniformLp p (fun t => component (l.u t) i) := by
  intro T hT
  obtain ⟨B,hB⟩ := h T hT
  exact ⟨B,fun _ ht => (hB _ ht).dom (component_mem (hB _ ht).mem i).1
    (fun _ => PiLp.norm_apply_le _ _)⟩
lemma u_unif: UniformLp d.p l.u ∧ Strong d.p l.u := by
  by_cases ht: d.p = ⊤
  · rw [ht]
    exact l.u_lp d.hq.le (lt_top_iff_ne_top.mpr d.fin) d.ztop d.utop (l.flux_p d.hq.le d.zl)
  obtain ⟨q,r,hq,hr,hr',h⟩ := raise_indices d.hp ht
  have hv := l.u_lp d.hp.le hq (d.spec.lp.up d.ztop d.hp.le hq.le)
    (Mem_up d.um.1 d.utop d.hp.le hq.le) (l.flux_p d.hp.le d.spec.lp)
  exact l.u_lp hr hr' d.spec.lp d.um.1 (fun i =>
    space_product (l.u_component hv.1 i) (l.unif_z d.hp.le d.spec.lp).2.2)
theorem u_critical: BesovAmp d.χ d.p (1+order d.p) l.u := l.amp_u l.u_unif.1
theorem u_strong: ContinuousInNorm (besovNorm d.χ d.p (1+order d.p)) l.u :=
  l.u_critical.strong d.cut d.hp.le l.u_unif.1 l.u_unif.2
theorem mem_besov (α:ℝ) (ht: 0≤t) :
    MemBesov d.χ d.p (1+order d.p) (l.u t) ∧ MemBesov d.χ d.p (order d.p) (l.m α t) :=
  ⟨l.u_critical.slices d.cut d.hp.le l.u_unif.1 ht,smul_besov d.cut d.hp.le (l.critical_z t).2 _⟩
end
end Datum.Limit
section
variable {x y q s D R P:ℝ} {p Q:ℝ≥0∞} {f:SF}
lemma layer_age (hR: 0<R) (hr: R<1) (hx: 0<x) (hD: x≤D) :
    ∃ n:ℕ, D*R^n<x ∧ x≤(D/R)*R^n := by
  have h: ∃ n:ℕ, D*R^n<x :=
    ((show Tendsto (fun n: ℕ => D*R^n) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hr).const_mul D).eventually
        (gt_mem_nhds hx)).exists
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h≠0 by
    intro hz
    have hh := Nat.find_spec h
    rw [hz,pow_zero,mul_one] at hh
    exact (not_lt.mpr hD) hh)
  have he := le_of_not_gt (Nat.find_min h (show n<Nat.find h by omega))
  rwa [hn,pow_succ,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hR.ne']
lemma pow_switch (hR: 0≤R) (i:ℕ) (s:ℝ): (R^i)^s = (R^s)^i := by
  rw [← Real.rpow_natCast_mul hR,← Real.rpow_mul_natCast hR,mul_comm]
lemma layer_sum (hR: 0<R) (hr: R<1) (hs: 0<s) (hx: 0≤x) :
    (∑' i:ℕ, if R^i<x then (R^s)^i*x else 0)≤(1-R^s)⁻¹*x^(s+1) := by
  by_cases hz: x = 0
  · simp [hz,Real.zero_rpow (show s+1≠0 by linarith)]
  have h: ∃ i:ℕ, R^i<x := ((tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hr).eventually
    (gt_mem_nhds (hx.lt_of_ne' hz))).exists
  let n := Nat.find h
  have he: R^n<x := Nat.find_spec h
  have hk := summable_geometric_of_lt_one (Real.rpow_nonneg hR.le s) (Real.rpow_lt_one hR.le hr hs)
  let F := fun i: ℕ => if R^i<x then (R^s)^i*x else 0
  have hF: Summable F := Summable.of_nonneg_of_le (fun i => by unfold F;split <;> positivity)
    (fun i => by unfold F;split;exact le_rfl;positivity) (hk.mul_right x)
  have hh: ∑ i ∈ Finset.range n, F i = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (Nat.find_min h (Finset.mem_range.mp hi))
  rw [← hF.sum_add_tsum_nat_add n, hh, zero_add]
  apply le_trans ((summable_nat_add_iff n).mpr hF |>.tsum_le_tsum (g := fun i => (R^s)^(i+n)*x)
    (fun i => by unfold F;split;exact le_rfl;positivity) ((summable_nat_add_iff n).mpr (hk.mul_right x)))
  simp_rw [pow_add, mul_assoc,tsum_mul_right]
  rw [tsum_geometric_of_lt_one (Real.rpow_nonneg hR.le s) (Real.rpow_lt_one hR.le hr hs),
    ← pow_switch hR.le, Real.rpow_add_one hz]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) he.le hs.le) hx)
      (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one hR.le hr hs).le))
def clip (R:ℝ) (i:ℕ) (f:SF): SF := {x | R^i < ‖f x‖}.indicator f
lemma clip_top (hf: MemLp f ⊤) (hc: Continuous f) (R:ℝ) (i:ℕ) :
    MemLp (clip R i f) ⊤ := hf.indicator (measurableSet_lt measurable_const hc.norm.measurable)
lemma rest_top (hf: MemLp f ⊤) (hc: Continuous f) (hR: 0<R) (i:ℕ) :
    Bound ⊤ (f - clip R i f) (R^i) := by
  refine bound_top (hf.sub (clip_top hf hc R i)).1 (by positivity) ?_
  filter_upwards with x
  simp only [Pi.sub_apply,clip,indicator,mem_ofPred_eq]
  split
  · simp only [sub_self,norm_zero];positivity
  · simpa using le_of_not_gt (by assumption: ¬ R^i < ‖f x‖)
lemma clip_sum (hR: 0<R) (hr: R<1) (hs: 0<s) (f:SF) (x:Plane) :
    (∑' i:ℕ, ENNReal.ofReal ((R^s)^i) * ‖clip R i f x‖ₑ) ≤
      ENNReal.ofReal ((1-R^s)⁻¹) * ‖f x‖ₑ ^ (s+1) := by
  let G := fun i: ℕ => if R^i < ‖f x‖ then (R^s)^i * ‖f x‖ else 0
  have hk := summable_geometric_of_lt_one (Real.rpow_nonneg hR.le s) (Real.rpow_lt_one hR.le hr hs)
  have hG: Summable G := Summable.of_nonneg_of_le (fun i => by unfold G;split <;> positivity)
    (fun i => by unfold G;split;exact le_rfl;positivity) (hk.mul_right ‖f x‖)
  have h := ENNReal.ofReal_le_ofReal (layer_sum hR hr hs (norm_nonneg (f x)))
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one hR.le hr hs).le)),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ofReal_norm,
    ENNReal.ofReal_tsum_of_nonneg (fun i => by unfold G;split <;> positivity) hG] at h
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) h
  simp only [G,clip,indicator,mem_ofPred_eq]
  split <;> simp only [ENNReal.ofReal_mul (show 0≤(R^s)^i by positivity),ofReal_norm,
    enorm_zero,mul_zero,ENNReal.ofReal_zero,le_refl]
lemma lin_tsum_norm {E:Type} [NormedAddCommGroup E] {g: ℕ → Plane → E}
    (hg: ∀ i, AEStronglyMeasurable (g i) volume) (a: ℕ → ℝ) :
    (∫⁻ x, ∑' i, ENNReal.ofReal (a i) * ‖g i x‖ₑ) =
      ∑' i, ENNReal.ofReal (a i)*eLpNorm (g i) 1 := by
  rw [lintegral_tsum (f := fun i x => ENNReal.ofReal (a i) * ‖g i x‖ₑ) (fun i => aemeasurable_const.mul (hg i).enorm)]
  exact tsum_congr fun i => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,eLpNorm_one_eq_lintegral_enorm]
lemma clip_fin (hf: MemLp f p) (hc: Continuous f) (hp: 1<p.toReal)
    (hR: 0<R) (hr: R<1) :
    (∑' i:ℕ, ENNReal.ofReal ((R^(p.toReal-1))^i)*eLpNorm (clip R i f) 1) < ⊤ := by
  have h := ENNReal.toReal_pos_iff.mp (zero_lt_one.trans hp)
  have hm := hf.integrable_enorm_rpow h.1.ne' h.2.ne
  have he (i:ℕ): AEStronglyMeasurable (clip R i f) volume :=
    hf.1.indicator (measurableSet_lt measurable_const hc.norm.measurable)
  rw [← lin_tsum_norm he]
  apply lt_of_le_of_lt (lintegral_mono (clip_sum hR hr (sub_pos.mpr hp) f))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,sub_add_cancel]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa [HasFiniteIntegral] using hm.2)
lemma factor_fin {a b: ℕ → ℝ≥0∞} (h: (∑' i, a i*b i) < ⊤) (i:ℕ) (hi: 0<a i) :
    b i < ⊤ := remove_weight hi ((ENNReal.le_tsum (f := fun j => a j*b j) i).trans_lt h)
lemma clip_one (hf: MemLp f p) (hc: Continuous f) (hp: 1<p.toReal)
    (hR: 0<R) (hr: R<1) (i:ℕ): MemLp (clip R i f) 1 :=
  ⟨hf.1.indicator (measurableSet_lt measurable_const hc.norm.measurable),
    factor_fin (clip_fin hf hc hp hR hr) i (ENNReal.ofReal_pos.mpr (by positivity))⟩
section
variable {F:VF} {V: ℕ → VF}
lemma layer_point (hR: 0<R) (hr: R<1) (hD: 0<D) (hP: 1<P) (x:Plane)
    (hF: ‖F x‖ ≤ D) (hV: ∀ i, ‖F x‖ ≤ (D/2)*R^i + ‖V i x‖) :
    ‖F x‖ₑ ^ P≤ENNReal.ofReal (2*(D/R)^(P-1)) *
      ∑' i:ℕ, ENNReal.ofReal ((R^(P-1))^i) * ‖V i x‖ₑ := by
  by_cases h: F x = 0
  · rw [h,enorm_zero,ENNReal.zero_rpow_of_pos (zero_lt_one.trans hP)]
    exact bot_le
  obtain ⟨i,hi,he⟩ := layer_age hR hr (norm_pos_iff.mpr h) hF
  have hu: ‖F x‖ ≤ 2*‖V i x‖ := by linarith [hV i]
  have hp := Real.rpow_le_rpow (norm_nonneg _) he (sub_nonneg.mpr hP.le)
  rw [Real.mul_rpow (by positivity) (by positivity),pow_switch hR.le] at hp
  have hh := mul_le_mul hp hu (norm_nonneg _) (by positivity)
  rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr h), sub_add_cancel] at hh
  apply le_trans _ (mul_le_mul_right (ENNReal.le_tsum (f := fun j: ℕ =>
    ENNReal.ofReal ((R^(P-1))^j) * ‖V j x‖ₑ) i) _)
  rw [← ofReal_norm,← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg
    (norm_nonneg _) (by linarith),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hh.trans (le_of_eq (by ring)))
lemma layer_recover (hR: 0<R) (hr: R<1) (hD: 0<D) (hP: 1<P)
    (hc: Continuous F) (hm: ∀ i, MemLp (V i) 1)
    (hF: ∀ x, ‖F x‖ ≤ D) (hV: ∀ x i, ‖F x‖ ≤ (D/2)*R^i + ‖V i x‖)
    (hs: (∑' i:ℕ, ENNReal.ofReal ((R^(P-1))^i)*eLpNorm (V i) 1) < ⊤) :
    MemLp F (ENNReal.ofReal P) := by
  have hp := zero_lt_one.trans hP
  refine ⟨hc.aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  apply ne_of_lt
  apply lt_of_le_of_lt (lintegral_mono (fun x => layer_point hR hr hD hP x (hF x) (hV x)))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lin_tsum_norm (fun i => (hm i).1)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs
end
end
section
variable {χ:SF} {r:ℝ} {p q:ℝ≥0∞} {f g:SF} {M:ℝ}
def bC (h: IsCutoff χ) := bsMass h*shellMass h
lemma bC_nn (h: IsCutoff χ): 0≤bC h := mul_nonneg (bsMass_nn h) (mass_nn _)
def partBS (h: IsCutoff χ) (N:ℕ) (f:SF) := ∑ i ∈ Finset.range N, bs h (tiny i) f
def loBS (h: IsCutoff χ) (f:SF): VF := fun x => ∑' i, bs h (tiny i) f x
lemma partBS_bdd (h: IsCutoff χ) (N:ℕ) (hp: 1≤p) (hf: Bound p f M) :
    Bound p (partBS h N f) (scale N*(bC h*M)) := by
  have hh: ∑ i ∈ Finset.range N, scale i = scale N - 1 := by
    induction N with
    | zero => simp [scale]
    | succ n ih => rw [Finset.sum_range_succ,ih,scale_succ];ring
  apply (Bound.sum (s := Finset.range N) hp
    (fun i _ => bs_bound' h (tiny_pos i) hp hf)).mono
  simp only [bsC,tiny,inv_inv,mul_assoc,← Finset.sum_mul,hh,bC]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (mul_nonneg (bsMass_nn h) (mul_nonneg (mass_nn _) hf.nn))
lemma partBS_cont (h: IsCutoff χ) (N:ℕ) (hf: MemLp f ⊤): Continuous (partBS h N f) :=
  by
    simp only [partBS,show (∑ i ∈ Finset.range N, bs h (tiny i) f) = (fun x => ∑ i ∈ Finset.range N, bs h (tiny i) f x) by ext x; simp [Finset.sum_apply]]
    exact continuous_finsetSum _ fun i _ => (bs_C1 h (tiny_pos i) le_top hf).continuous
lemma partBS_sub (h: IsCutoff χ) (N:ℕ) (hf: MemLp f ⊤) (hg: MemLp g ⊤) :
    partBS h N (f-g) = partBS h N f - partBS h N g := by
  simp only [partBS,bs_sub h (tiny_pos _) le_top hf hg,Finset.sum_sub_distrib]
def ratio (p:ℝ≥0∞) := (1/2:ℝ)^(order p-1)
lemma ratio_pos (p:ℝ≥0∞): 0<ratio p := by unfold ratio;positivity
lemma lo_decay (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (i:ℕ) (x:Plane) :
    ‖bs h (tiny i) f x‖ ≤ bsMass h*(bandC h p*lpNorm f p volume)*(ratio p)^i := by
  have hu := (bs_lp h (tiny_pos i) le_top (band_bdd h (tiny_pos i) hp (tight hf))).at_of_cont
    (bs_C1 h (tiny_pos i) hp hf).continuous x
  refine hu.trans (le_of_eq ?_)
  rw [ratio,← pow_switch (by norm_num: (0:ℝ)≤1/2),← tiny_eq,
    Real.rpow_sub_one (tiny_pos i).ne']
  ring
lemma lo_control (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (hr: ratio p<1) :
    Continuous (loBS h f) ∧
      (∀ x, Summable (fun i => bs h (tiny i) f x)) ∧
      ∃ A, 0≤A ∧ ∀ x N, ‖loBS h f x - partBS h N f x‖ ≤ A*(ratio p)^N := by
  let C := bsMass h*(bandC h p*lpNorm f p volume)
  have hk := summable_geometric_of_lt_one (ratio_pos p).le hr
  have hs (x) := (hk.mul_left C).of_norm_bounded (fun i => lo_decay h hp hf i x)
  refine ⟨continuous_tsum (fun i => (bs_C1 h (tiny_pos i) hp hf).continuous)
    (hk.mul_left C) (lo_decay h hp hf),hs,C*(1-ratio p)⁻¹,?_,?_⟩
  · exact mul_nonneg (mul_nonneg (bsMass_nn h) (mul_nonneg lpNorm_nonneg lpNorm_nonneg))
      (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
  intro x N
  have ha := (summable_nat_add_iff N).mpr (hs x).norm
  have hb := (summable_nat_add_iff N).mpr (hk.mul_left C)
  simp only [loBS,← (hs x).sum_add_tsum_nat_add N,partBS,Finset.sum_apply,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm ha).trans ((ha.tsum_le_tsum
    (fun i => lo_decay h hp hf (i+N) x) hb).trans ?_)
  simp_rw [pow_add,← mul_assoc,tsum_mul_right,tsum_mul_left,
    tsum_geometric_of_lt_one (ratio_pos p).le hr]
  simp only [C,mul_assoc,le_refl]
lemma lo_clip (h: IsCutoff χ) (hp: 1≤p) (hf: MemLp f p) (ht: MemLp f ⊤)
    (hc: Continuous f) (hr: ratio p<1) :
    ∃ D, 0<D ∧ (∀ x, ‖loBS h f x‖ ≤ D) ∧
      ∀ x i, ‖loBS h f x‖ ≤ (D/2)*(ratio p)^i + ‖partBS h i (clip (ratio p/2) i f) x‖ := by
  obtain ⟨A,hA,ha⟩ := (lo_control h hp hf hr).2.2
  have hC := bC_nn h
  refine ⟨2*(A+bC h+1),by positivity,fun x => ?_,fun x i => ?_⟩
  · have hx := ha x 0
    simp [partBS] at hx
    linarith
  have he := (partBS_bdd h i le_top (rest_top ht hc (half_pos (ratio_pos p)) i)).at_of_cont
    (partBS_cont h i (ht.sub (clip_top ht hc _ _))) x
  rw [partBS_sub h i ht (clip_top ht hc _ _),Pi.sub_apply] at he
  have hm: scale i*(bC h*(ratio p/2) ^ i) = bC h*ratio p ^ i := by
    rw [scale,div_pow]
    field_simp
  rw [hm] at he
  have hr' := pow_nonneg (ratio_pos p).le i
  linarith [norm_le_norm_sub_add (loBS h f x) (partBS h i f x),
    norm_le_norm_sub_add (partBS h i f x) (partBS h i (clip (ratio p/2) i f) x),ha x i]
def star (p:ℝ≥0∞) := 2*p.toReal/(2-p.toReal)
lemma star_info (hp: 1<p) (ht: p<2) :
    1<p.toReal ∧ p<ENNReal.ofReal (star p) ∧ 1<star p ∧ ratio p<1 ∧
      ratio p ^ (star p - 1)*2 = (ratio p/2)^(p.toReal - 1) := by
  have hf: p ≠ ⊤ := (ht.trans_le le_top).ne
  have h1: 1<p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hf).mpr hp
  have h2: p.toReal<2 := by
    simpa using (ENNReal.toReal_lt_toReal hf (by norm_num: (2:ℝ≥0∞) ≠ ⊤)).mpr ht
  have ht': p.toReal<star p := by
    rw [star,lt_div_iff₀ (by linarith)]
    nlinarith
  have he: order p = 2/p.toReal := by rw [order,ENNReal.toReal_inv,div_eq_mul_inv]
  have hh: 1<order p := by rw [he,lt_div_iff₀ (by linarith)];linarith
  refine ⟨h1,(ENNReal.lt_ofReal_iff_toReal_lt hf).mpr ht',h1.trans ht',
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hh),?_⟩
  have h3: 0<p.toReal := by linarith
  have h4: 0<2-p.toReal := by linarith
  have hu: (order p-1)*(star p-1) - 1 = order p*(p.toReal-1) := by
    rw [he,star]
    field_simp
    ring
  have hv: ratio p/2 = (1/2:ℝ)^order p := by
    rw [ratio,Real.rpow_sub_one (by norm_num)];ring
  rw [hv,ratio,← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),← hu,
    Real.rpow_sub_one (by norm_num)]
  ring
theorem loBS_mem (h: IsCutoff χ) (hp: 1<p) (ht: p<2) (hf: MemLp f p)
    (hu: MemLp f ⊤) (hc: Continuous f): MemLp (loBS h f) (ENNReal.ofReal (star p)) := by
  obtain ⟨h1,_,hP,hr,he⟩ := star_info hp ht
  obtain ⟨D,hD,hF,hV⟩ := lo_clip h hp.le hf hu hc hr
  have hr' := half_pos (ratio_pos p)
  have hr'': ratio p/2<1 := by linarith
  have hk := clip_one hf hc h1 hr' hr''
  have hm i := partBS_bdd h i le_rfl (tight (hk i))
  refine layer_recover (ratio_pos p) hr hD hP (lo_control h hp.le hf hr).1
    (fun i => (hm i).mem) hF hV ?_
  have hg := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := bC h)) (clip_fin hf hc h1 hr' hr'')
  rw [← ENNReal.tsum_mul_left] at hg
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hg
  apply le_trans (mul_le_mul_right (hm i).en _)
  rw [← he,mul_pow,ENNReal.ofReal_mul (scale_pos _).le,
    ENNReal.ofReal_mul (bC_nn h),ofReal_lpNorm (hk i), ENNReal.ofReal_mul
      (pow_nonneg (Real.rpow_nonneg (ratio_pos p).le _) i)]
  unfold scale
  apply le_of_eq
  ac_rfl
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
lemma part_init (N:ℕ) :
    partBS d.cut N (curl d.u) = S d.χ 0 d.u - lowR d.χ (tiny N) d.u := by
  induction N with
  | zero =>
    have h: tiny 0 = scale 0 := by simp [tiny,scale]
    simp only [partBS,Finset.range_zero,Finset.sum_empty,h]
    exact (sub_self _).symm
  | succ N ih =>
    rw [partBS,Finset.sum_range_succ, ← partBS,ih,
      inverse_band d.cut (tiny_pos N) d.utop d.uc d.grad_bound d.us,tiny_succ]
    have he: dil (tiny N) (shell d.χ) =
        dil (tiny N) d.χ - dil (tiny N/2) d.χ := by
      ext ξ
      simp only [dil,shell,Pi.sub_apply,smul_smul]
      rw [inv_div,div_eq_mul_inv]
    have hh := apply_sub_symbol le_top d.utop (dilT (tiny_pos N) (cutT d.cut) (cut_compact d.cut))
      (dilT (half_pos (tiny_pos N)) (cutT d.cut) (cut_compact d.cut))
    rw [he]
    change _ + applyMultiplier (dil (tiny N) d.χ - dil (tiny N/2) d.χ) d.u = _
    exact (congrArg (_ + ·) hh).trans (sub_add_sub_cancel _ _ _)
lemma low_const (hp: 1<p) (ht: p<2) (hf: MemLp (curl d.u) p) :
    ∃ c:Plane, ∀ x, S d.χ 0 d.u x - loBS d.cut (curl d.u) x = c := by
  have hs := (lo_control d.cut hp.le hf (star_info hp ht).2.2.2.1).2.1
  have hh (x:Plane): Tendsto (fun n => lowR d.χ (tiny n) d.u x) atTop
      (𝓝 (S d.χ 0 d.u x - loBS d.cut (curl d.u) x)) := by
    refine (tendsto_const_nhds.sub (hs x).tendsto_sum_tsum_nat).congr fun n => ?_
    have h := congrFun (d.part_init n) x
    simp only [Pi.sub_apply,partBS,Finset.sum_apply] at h
    simp only [h,sub_sub_cancel]
  refine ⟨_,fun x => sub_eq_zero.mp (tendsto_nhds_unique ((hh x).sub (hh 0)) ?_)⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb := (tight d.utop).at_of_cont d.uc.continuous
  let k := KS (cutT d.cut)
  have hu (n): ‖lowR d.χ (tiny n) d.u x - lowR d.χ (tiny n) d.u 0‖ ≤
      tiny n*(dmass k*lpNorm d.u ⊤ volume) * ‖x‖ := by
    rw [lowR_op d.cut (tiny_pos _)]
    simpa only [zero_add] using lip_d (op_C1 (tiny_pos n) k le_top d.utop)
      (op_grad_bound (tiny_pos n) k le_top d.utop hb) 0 x
  exact squeeze_zero (fun _ => norm_nonneg _) hu
    (by simpa using ((tiny_sum.tendsto_atTop_zero.mul_const
      (dmass k*lpNorm d.u ⊤ volume)).mul_const ‖x‖))
lemma high_init (hp: 1≤p) (hf: MemLp (curl d.u) p) :
    MemLp (remainder d.χ 0 d.u) p := by
  have hs := (((summable_nat_add_iff 1).mpr tiny_sum).mul_right
    (bsMass d.cut*shellMass d.cut)).mul_right (lpNorm (curl d.u) p volume)
  refine (rem_series_bdd d.cut d.utop d.uc.continuous hp 0 hs (fun i => ?_)).mem
  rw [zero_add]
  change Bound p (applyMultiplier (dil (scale (i+1)) (shell d.χ)) d.u) _
  rw [← inverse_band d.cut (scale_pos _) d.utop d.uc d.grad_bound d.us]
  exact bs_bound' d.cut (scale_pos _) hp (tight hf)
lemma init_star (hp: 1<p) (ht: p<2) (hf: MemLp (curl d.u) p) :
    ∃ c:Plane, MemLp (fun x => d.u x - c) (ENNReal.ofReal (star p)) := by
  obtain ⟨c,hc⟩ := d.low_const hp ht hf
  have hq := (star_info hp ht).2.1.le
  have hk := d.high_init (hp.le.trans hq) (Mem_up hf d.curl_top hp.le hq)
  have hl := loBS_mem d.cut hp ht hf d.curl_top (continuous_curl d.uc)
  have he: (fun x => d.u x-c) = remainder d.χ 0 d.u + loBS d.cut (curl d.u) := by
    funext x
    rw [← hc x,remainder,Pi.add_apply,Pi.sub_apply]
    abel
  exact ⟨c,he.symm ▸ hk.add hl⟩
end
end Datum
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
theorem endpoint (hp: 1<p) (ht: p<2) (hz: DL p d.z): HasEndpointVelocity p l.u := by
  obtain ⟨c,hc⟩ := d.init_star hp ht (by rw [← d.init];exact hz.1.sub hz.2)
  have hq := (star_info hp ht).2.1
  have he := l.correction_lp hp.le hq (hz.up d.ztop hp.le hq.le) (l.flux_p hp.le hz)
  refine ⟨c,fun t h => ?_,fun t h => ?_⟩
  · have hl: (fun x => l.u t x - c) = (fun x => d.u x-c) + l.correction t := by
      funext x
      simp only [u,Pi.add_apply]
      abel
    rw [hl]
    exact hc.add (he.1.mem h)
  · have hl (s): (fun x => l.u s x-c) - (fun x => l.u t x-c) = l.correction s - l.correction t := by
      funext x
      simp only [u,Pi.add_apply,Pi.sub_apply,sub_sub_sub_cancel_right,add_sub_add_left_eq_sub]
    simp_rw [hl]
    exact he.2 t h
end
end Datum.Limit
section
variable {k r ρ b t s T M:ℝ} {p:ℝ≥0∞} {f g:SF} {χ:SF}
def bell (b:ℝ) (x:Plane) := Real.exp (-b*‖x‖^2)
lemma bell_i (hb: 0<b): Integrable (bell b) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (b:ℂ)) (by simpa) 0 (0:Plane)
  unfold bell
  simpa [Complex.norm_exp,← Complex.ofReal_pow] using h.norm
lemma bell_moment (hb: 0<b): Integrable (fun x => bell b x * ‖x‖) := by
  refine Integrable.mono' ((bell_i (half_pos hb)).const_mul (1+2/b)) (by unfold bell;fun_prop) ?_
  filter_upwards with x
  have he: ‖x‖ ≤ (1+2/b)*Real.exp (b/2*‖x‖^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    have h: 2/b*(b/2*‖x‖^2) = ‖x‖^2 := by field_simp
    nlinarith [mul_nonneg hb.le (sq_nonneg ‖x‖),show 0<2/b by positivity,
      sq_nonneg (‖x‖-1)]
  unfold bell
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring
def temp (k:ℝ) := (4*k)⁻¹
def Zg (k:ℝ) := ∫ y, bell (temp k) y
def gaussian (k:ℝ) (x:Plane) := (Zg k)⁻¹*bell (temp k) x
lemma temp_pos (hk: 0<k): 0<temp k := by unfold temp;positivity
lemma Zg_pos (hk: 0<k): 0<Zg k := integral_pos_of_integrable_nonneg_nonzero
  (by unfold bell; fun_prop) (bell_i (temp_pos hk)) (fun _ => (Real.exp_pos _).le)
  (show bell (temp k) 0≠0 from (Real.exp_pos _).ne')
lemma gauss_pos (hk: 0<k) (x:Plane): 0<gaussian k x :=
  mul_pos (inv_pos.mpr (Zg_pos hk)) (Real.exp_pos _)
lemma gauss_i (hk: 0<k): Integrable (gaussian k) := (bell_i (temp_pos hk)).const_mul _
lemma gauss_mom (hk: 0<k): Integrable (fun x => gaussian k x * ‖x‖) := by
  simp only [gaussian,mul_assoc]
  exact (bell_moment (temp_pos hk)).const_mul _
lemma gauss_one (hk: 0<k): (∫ y, gaussian k y) = 1 := by
  unfold gaussian
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (Zg_pos hk).ne'
lemma gauss_C (k:ℝ): ContDiff ℝ 1 (gaussian k) := by
  unfold gaussian bell
  simp_rw [← real_inner_self_eq_norm_sq]
  exact contDiff_const.mul (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).exp
lemma gauss_d (k:ℝ) (x v:Plane) :
    fderiv ℝ (gaussian k) x v = (-2*temp k)*gaussian k x * ⟪x,v⟫_ℝ := by
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_mul (-temp k)).exp).const_mul (Zg k)⁻¹
  change fderiv ℝ (fun y: Plane => (Zg k)⁻¹*Real.exp (-temp k*‖id y‖^2)) x v = _
  rw [h.fderiv]
  simp [gaussian,bell,innerSL_apply_apply]
  ring
lemma gauss_id (hk: 0<k) (x:Plane) (i:Fin 2) :
    (-2*k)*df (e i) (gaussian k) x = gaussian k x*x i := by
  rw [df,gauss_d,real_inner_comm,e,EuclideanSpace.inner_single_left,temp]
  simp
  field_simp
  ring
lemma gauss_di (hk: 0<k): Integrable (fderiv ℝ (gaussian k)) := by
  refine Integrable.mono' ((gauss_mom hk).const_mul |(-2:ℝ)*temp k|)
    ((gauss_C k).continuous_fderiv one_ne_zero).aestronglyMeasurable ?_
  filter_upwards with x
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _)
    (mul_nonneg (gauss_pos hk _).le (norm_nonneg _)))
  intro v
  rw [gauss_d, norm_mul,norm_mul,Real.norm_of_nonneg (gauss_pos hk _).le,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm x v)
    (mul_nonneg (abs_nonneg _) (gauss_pos hk _).le)).trans
  exact le_of_eq (by ring)
def heatGrad (k:ℝ) := ∫ y, ‖fderiv ℝ (gaussian k) y‖
lemma heatGrad_nn (k:ℝ): 0≤heatGrad k := integral_nonneg fun _ => norm_nonneg _
lemma gauss_mass (hk: 0<k): Bound 1 (gaussian k) 1 := by
  have h := b1 (gauss_i hk)
  simpa only [mass,Real.norm_of_nonneg (gauss_pos hk _).le,gauss_one hk] using h
def heat (k ρ:ℝ) (f:SF) (x:Plane) := ∫ y, gaussian k y*f (x-ρ • y)
lemma heat_op (hρ: 0<ρ) (k:ℝ) (f:SF) :
    heat k ρ f = op ρ⁻¹ (gaussian k) f := by
  funext x
  rw [op_zoom (inv_pos.mpr hρ),inv_inv]
  rfl
lemma heat_zero (hk: 0<k) (f:SF): heat k 0 f = f := by
  ext x
  simp only [heat,zero_smul,sub_zero,integral_mul_const,gauss_one hk,one_mul]
lemma heat_bdd (hk: 0<k) (hρ: 0≤ρ) (hp: 1≤p) (hf: Bound p f M) :
    Bound p (heat k ρ f) M := by
  rcases hρ.eq_or_lt with h|h
  · rwa [← h,heat_zero hk]
  rw [heat_op h]
  simpa only [one_mul] using (gauss_mass hk).op (inv_pos.mpr h) hp hf
lemma gauss_mod (hk: 0<k) (hr: 0<r) :
    Modulus 1 (sk r (gaussian k)) (r*heatGrad k) := by
  have bd: Bound 1 (fderiv ℝ (gaussian k)) (heatGrad k) :=
    ⟨memLp_one_iff_integrable.mpr (gauss_di hk),
      (lpNorm_one_eq_integral_norm (gauss_di hk).1).le⟩
  intro z
  have h := (bound_df le_rfl (gauss_C k) bd (r • z)).sk hr
  have he: shift z (sk r (gaussian k)) - sk r (gaussian k) =
      sk r (shift (r • z) (gaussian k) - gaussian k) := by
    ext x
    simp only [shift,sk,Pi.sub_apply,smul_add,mul_sub]
  rw [he]
  rwa [norm_smul,Real.norm_of_nonneg hr.le,mul_left_comm,← mul_assoc] at h
def heatLen (h: IsCutoff χ) (k:ℝ) := 2*heatGrad k*moment (KS (annT h)) + 1
lemma heatLen_pos (h: IsCutoff χ) (k:ℝ): 0<heatLen h k :=
  add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (heatGrad_nn _))
    (moment_nn _)) zero_lt_one
lemma heat_contract (h: IsCutoff χ) (hk: 0<k) (hr: 0<r) (hp: 1≤p)
    (hf: Bound p f M) (ht: MemLp f ⊤) (he: op r (KS (annT h)) f = f) :
    Bound p (heat k (heatLen h k/r) f) (M/2) := by
  let a := KS (annT h)
  let d := (heatLen h k/r)⁻¹
  have hd := inv_pos.mpr (div_pos (heatLen_pos h k) hr)
  have hc: Continuous (sk d (gaussian k)) :=
    continuous_const.mul ((gauss_C k).continuous.comp (by fun_prop))
  have hi := sk_i hd (gauss_i hk)
  have hj := sk_i hr (a.integrable (μ := volume))
  have hb := cancel_bound hr a (ann_mass h) le_rfl (memLp_one_iff_integrable.mpr hi) hc
    (mul_nonneg hd.le (heatGrad_nn _)) (gauss_mod hk hd)
  have hx: heat k (heatLen h k/r) f = cv (op r a (sk d (gaussian k))) f := by
    rw [heat_op (div_pos (heatLen_pos h k) hr)]
    change cv (sk d (gaussian k)) f = _
    conv_lhs => rw [← he]
    rw [op,cv_assoc hi hj (memLp_one_iff_integrable.mpr hj) ht]
    congr 1
    ext x
    rw [cv_swap,op,cv]
    simp only [smul_eq_mul,mul_comm,d]
  rw [hx]
  refine (hb.cv hp hf).mono ?_
  apply le_trans (b := 1/2*M) _ (le_of_eq (by ring))
  apply mul_le_mul_of_nonneg_right _ hf.nn
  have hl := heatLen_pos h k
  change (heatLen h k/r)⁻¹*heatGrad k*r⁻¹*moment (KS (annT h))≤(1:ℝ)/2
  field_simp
  unfold heatLen
  linarith
end
section
variable {F G H:Rotation} {k r ρ b t s T M:ℝ} {p:ℝ≥0∞} {χ:SF}
lemma FieldOK.add (h: FieldOK F) (g: FieldOK G): FieldOK (fun t => F t+G t) := by
  refine ⟨h.cont.add g.cont,fun T hT => ?_⟩
  obtain ⟨_,hh⟩ := h.bound _ hT
  obtain ⟨_,hg⟩ := g.bound _ hT
  exact ⟨_,fun _ ht => (hh _ ht).add (hg _ ht) le_top⟩
lemma FieldOK.sub (h: FieldOK F) (g: FieldOK G): FieldOK (fun t => F t-G t) := by
  refine ⟨h.cont.sub g.cont,fun T hT => ?_⟩
  obtain ⟨_,hh⟩ := h.bound _ hT
  obtain ⟨_,hg⟩ := g.bound _ hT
  exact ⟨_,fun _ ht => (hh _ ht).sub (hg _ ht) le_top⟩
lemma FieldOK.unif (h: FieldOK F) (hT: 0≤T) :
    ∃ A, 0≤A ∧ ∀ t≤T, ∀ x, ‖F t x‖ ≤ A := by
  obtain ⟨_,hh⟩ := h.bound _ hT
  exact ⟨_,(hh _ le_rfl).nn,fun _ ht => (hh _ ht).at_of_cont (joint_slice h.cont _)⟩
structure HeatFlow (k:ℝ) (F G:Rotation): Prop where
  pos: 0<k
  field: FieldOK F
  source: FieldOK G
  space: ∀ t, ContDiff ℝ 1 (F t)
  grad: ∀ v, FieldOK (fun t => df v (F t))
  hess: ∀ t i, ContDiff ℝ 1 (df (e i) (F t))
  diag: ∀ i, FieldOK (fun t => df (e i) (df (e i) (F t)))
  dt: ∀ t, 0<t → ∀ x, HasDerivAt (fun s => F s x) (k*lap (F t) x + G t x) t
def heating (u:Velocity) (b r:ℝ) (a:Test) (F G:Rotation) (t:ℝ) :=
  b • op r a (G t) - convDiv r a (u t) (F t)
lemma flow_of_evo {u:Velocity} (ev: Evolution u k b F G) (hk: 0<k)
    (hu: FieldOK u) (hg: FieldOK G) (hr: 0<r) (a:Test) :
    HeatFlow k (smoothed r a F) (heating u b r a F G) := by
  refine ⟨hk,ev.field.conv hr a,?_,fun t => op_C1 hr a le_top (ev.bound.top t),
    ev.field.dconv hr a,?_,fun i => ev.field.ddconv hr a _ _,?_⟩
  · have hi i := ((hu.comp i).mul ev.field).dconv hr a (e i)
    have he t: convDiv r a (u t) (F t) =
        df (e 0) (op r a (component (u t) 0*F t)) +
        df (e 1) (op r a (component (u t) 1*F t)) := by
      ext; simp only [convDiv,Fin.sum_univ_two,Pi.add_apply]
    unfold heating
    simp only [he]
    exact ((hg.conv hr a).smul _).sub ((hi 0).add (hi 1))
  · intro t i
    rw [smoothed,op_d_fun hr a le_top (ev.bound.top t)]
    exact contDiff_const.smul (op_C1 hr _ le_top (ev.bound.top t))
  intro t ht x
  convert ev.time_deriv hu hg hr a x ht using 1 <;> first | rfl | skip
  simp only [heating,smoothed,rhs,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring
def hotRate (k:ℝ) (F G:Rotation) (t:ℝ) := k • lap (F t) + G t
lemma HeatFlow.rate (h: HeatFlow k F G): FieldOK (hotRate k F G) := by
  have he (t:ℝ): lap (F t) = df (e 0) (df (e 0) (F t)) + df (e 1) (df (e 1) (F t)) := by
    ext; simp only [lap,Pi.add_apply,Fin.sum_univ_two]
  unfold hotRate
  simp_rw [he]
  exact (((h.diag 0).add (h.diag 1)).smul _).add h.source
lemma df_coords (f:SF) (x y:Plane) :
    df y f x = y 0*df (e 0) f x + y 1*df (e 1) f x := by
  change fderiv ℝ f x y = _
  conv_lhs => rw [← plane_expand y]
  rw [map_add,map_smul,map_smul]
  rfl
lemma HeatFlow.dpath (h: HeatFlow k F G) {x y:Plane} (ht: 0<t-ρ^2) :
    HasDerivAt (fun s => F (t-s^2) (x-s • y))
      ((-2*ρ)*hotRate k F G (t-ρ^2) (x-ρ • y) - df y (F (t-ρ^2)) (x-ρ • y)) ρ := by
  let A := fun u (s:ℝ) => F u (x-s • y)
  let B := fun u (s:ℝ) => hotRate k F G u (x-s • y)
  let C := fun u (s:ℝ) => -df y (F u) (x-s • y)
  have hm: Continuous (fun z: ℝ × ℝ => (z.1,x-z.2 • y)) := by fun_prop
  let z := (t-ρ^2,ρ)
  let L := ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ)
  have hb: Continuous (Function.uncurry B) := h.rate.cont.comp hm
  have hc: Continuous (Function.uncurry C) := ((h.grad y).cont.comp hm).neg
  have hh := hasStrictFDerivAt_uncurry_coprod (u := z) (f := A)
    (f₁ := fun u s => ContinuousLinearMap.toSpanSingleton ℝ (B u s))
    (f₂ := fun u s => ContinuousLinearMap.toSpanSingleton ℝ (C u s))
  have he (s:ℝ): ContinuousLinearMap.toSpanSingleton ℝ s = s • L := by
    ext; simp [L,mul_comm]
  have hu := hh (by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds ht)] with v hv
    exact (h.dt v.1 hv _).hasFDerivAt) (by
    filter_upwards with v
    have hs := (((hasDerivAt_id' v.2).smul_const y).const_sub x)
    have hx := ((h.space v.1).differentiable one_ne_zero (x-v.2 • y)).hasFDerivAt.comp_hasDerivAt v.2 hs
    rw [one_smul,map_neg] at hx
    exact hx.hasFDerivAt)
    (by simp_rw [he];exact (hb.smul continuous_const).continuousAt)
    (by simp_rw [he];exact (hc.smul continuous_const).continuousAt)
  have hv: HasDerivAt (fun s => (t-s^2,s)) (-2*ρ,1) ρ := by
    simpa using (((hasDerivAt_id' ρ).pow 2).const_sub t).prodMk (hasDerivAt_id' ρ)
  have hj := hu.hasFDerivAt.comp_hasDerivAt (f := fun s => (t-s^2,s)) ρ hv
  change HasDerivAt _ ((-2*ρ)*B z.1 z.2 + 1*C z.1 z.2) _ at hj
  rw [one_mul] at hj
  rw [sub_eq_add_neg]
  exact hj
end
section
variable {k r ρ b t s T M:ℝ} {p:ℝ≥0∞} {f g:SF} {χ:SF}
lemma affine_i (ha: Integrable g) (hc: Continuous f) (hf: MemLp f ⊤) (x:Plane) (ρ:ℝ) :
    Integrable (fun y => g y*f (x-ρ • y)) := by
  apply ha.mul_bdd (hc.comp (by fun_prop: Continuous (fun y => x-ρ • y))).aestronglyMeasurable
  exact Eventually.of_forall fun _ => (tight hf).at_of_cont hc _
lemma gauss_dir (hk: 0<k) (v:Plane): Integrable (df v (gaussian k)) := by
  refine Integrable.mono' ((gauss_di hk).norm.mul_const ‖v‖)
    (df_cont (gauss_C k) v).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => (fderiv ℝ (gaussian k) x).le_opNorm v
lemma heat_ibp (hk: 0<k) (hc: ContDiff ℝ 1 f) (hf: MemLp f ⊤)
    (i:Fin 2) (hd: MemLp (df (e i) f) ⊤) (x:Plane) (ρ:ℝ) :
    Integrable (fun y => gaussian k y*(y i*f (x-ρ • y))) ∧
    (∫ y, gaussian k y*(y i*f (x-ρ • y))) =
      (-2*k*ρ)*heat k ρ (df (e i) f) x := by
  let H := fun y => f (x-ρ • y)
  have he: (fun y => gaussian k y*(y i*f (x-ρ • y))) =
      fun y => (-2*k)*(df (e i) (gaussian k) y*H y) := by
    funext y
    rw [← mul_assoc,← gauss_id hk y i,mul_assoc]
  have hi := affine_i (gauss_dir hk (e i)) hc.continuous hf x ρ
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  have hH (y:Plane) := (hc.differentiable one_ne_zero (x-ρ • y)).hasFDerivAt.comp y
    (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul ρ).const_sub x)
  have hd' (y:Plane): fderiv ℝ H y (e i) = -ρ*df (e i) f (x-ρ • y) := by
    rw [show fderiv ℝ H y = _ from (hH y).fderiv]
    simp [df]
  have hh: (fun y => gaussian k y*fderiv ℝ H y (e i)) =
      fun y => -ρ*(gaussian k y*df (e i) f (x-ρ • y)) := by
    ext y;rw [hd'];ring
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := gaussian k) (g := H) (v := e i) hi (by
      rw [hh];exact (affine_i (gauss_i hk) (df_cont hc _) hd x ρ).const_mul _)
    (affine_i (gauss_i hk) hc.continuous hf x ρ)
    (fun y _ => (gauss_C k).differentiable one_ne_zero y) (fun y _ => (hH y).differentiableAt)
  rw [hh,integral_const_mul] at hb
  rw [integral_const_mul,heat]
  unfold df at *
  rw [neg_mul,neg_inj] at hb
  rw [← hb]
  ring
end
section
variable {F G H:Rotation} {k r ρ b t s T M:ℝ} {p:ℝ≥0∞} {χ:SF}
def pathRate (k:ℝ) (F G:Rotation) (s ρ:ℝ) (x y:Plane) :=
  gaussian k y*((-2*ρ)*hotRate k F G s (x-ρ • y) - df y (F s) (x-ρ • y))
lemma HeatFlow.path_cancel (h: HeatFlow k F G) (s ρ:ℝ) (x:Plane) :
    (∫ y, pathRate k F G s ρ x y) = -2*ρ*heat k ρ (G s) x := by
  have hi (i) := heat_ibp h.pos (h.hess s i) ((h.grad (e i)).bound.top s) i
    ((h.diag i).bound.top s) x ρ
  let W := fun i => df (e i) (df (e i) (F s))
  let L := fun i y => gaussian k y*W i (x-ρ • y)
  let A := fun y => gaussian k y*G s (x-ρ • y)
  let B := fun (i:Fin 2) (y:Plane) => gaussian k y*(y i*df (e i) (F s) (x-ρ • y))
  have hL (i): Integrable (L i) := affine_i (gauss_i h.pos)
    (joint_slice (h.diag i).cont s) ((h.diag i).bound.top s) x ρ
  have hA: Integrable A := affine_i (gauss_i h.pos)
    (joint_slice h.source.cont s) (h.source.bound.top s) x ρ
  have he: pathRate k F G s ρ x =
      fun y => -2*ρ*(k*(L 0 y+L 1 y) + A y) - (B 0 y+B 1 y) := by
    ext y
    rw [pathRate,df_coords]
    simp only [hotRate,lap,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,L,A,B,W]
    ring
  rw [he]
  erw [integral_sub ((((hL 0).add (hL 1)).const_mul k |>.add hA).const_mul _)
    ((hi 0).1.add (hi 1).1),integral_const_mul,integral_add
      (((hL 0).add (hL 1)).const_mul _) hA,integral_const_mul,
    integral_add (hL 0) (hL 1),integral_add (hi 0).1 (hi 1).1]
  have hj (i): (∫ y, B i y) = (-2*k*ρ)*(∫ y, L i y) := (hi i).2
  erw [hj,hj,show heat k ρ (G s) x = ∫ y, A y from rfl]
  ring
lemma HeatFlow.path_bound (h: HeatFlow k F G) (hT: 0≤T) :
    ∃ A:SF, Integrable A ∧ ∀ ρ:ℝ, |ρ| ≤ T → ∀ s≤T, ∀ x y, ‖pathRate k F G s ρ x y‖ ≤ A y := by
  obtain ⟨C,hC,hc⟩ := h.rate.unif hT
  obtain ⟨B,hB,hb⟩ := (h.grad (e 0)).unif hT
  obtain ⟨D,hD,hd⟩ := (h.grad (e 1)).unif hT
  refine ⟨_,((gauss_i h.pos).mul_const (2*T*C)).add ((gauss_mom h.pos).mul_const (B+D)),?_⟩
  intro ρ hρ s hs x y
  have hu (z:Plane): ‖df y (F s) z‖ ≤ ‖y‖*(B+D) := by
    rw [df_coords,mul_add]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (PiLp.norm_apply_le _ _) (hb s hs z) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (PiLp.norm_apply_le _ _) (hd s hs z) (norm_nonneg _) (norm_nonneg _))
  have hw (z:Plane): ‖(-2*ρ)*hotRate k F G s z‖ ≤ 2*T*C := by
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    norm_num
    exact mul_le_mul (by linarith) (hc s hs z) (abs_nonneg _) (by positivity)
  rw [pathRate,norm_mul,Real.norm_of_nonneg (gauss_pos h.pos y).le,Pi.add_apply,mul_assoc (gaussian k y),
    ← mul_add]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hw _) (hu _)))
    (gauss_pos h.pos y).le
lemma HeatFlow.path_cont (h: HeatFlow k F G) (s ρ:ℝ) (x:Plane) :
    Continuous (pathRate k F G s ρ x) := by
  have ha := joint_slice h.rate.cont s
  have hb (i) := joint_slice (h.grad (e i)).cont s
  unfold pathRate
  conv => enter [1,y];rw [df_coords]
  have hj: Continuous (fun y: Plane => x-ρ • y) := by fun_prop
  exact (gauss_C k).continuous.mul ((continuous_const.mul (ha.comp hj)).sub
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul ((hb 0).comp hj)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.mul ((hb 1).comp hj))))
lemma heat_cont {E:Type} [TopologicalSpace E] [FirstCountableTopology E] (hk: 0<k)
    (h: FieldOK F) {u v: E → ℝ} {X: E → Plane}
    (hu: Continuous u) (hv: Continuous v) (hx: Continuous X) :
    Continuous (fun z => heat k (u z) (F (v z)) (X z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨B,_,hB⟩ := h.unif (show 0 ≤ |v z|+1 by positivity)
  refine continuousAt_of_dominated (F := fun w y => gaussian k y*F (v w) (X w-u w • y))
    (Eventually.of_forall fun w => (affine_i (gauss_i hk) (joint_slice h.cont _) (h.bound.top _) _ _).1)
    ?_ ((gauss_i hk).mul_const B) ?_
  · filter_upwards [hv.continuousAt.preimage_mem_nhds (ge_mem_nhds
      ((le_abs_self (v z)).trans_lt (lt_add_one _)))] with w hw
    filter_upwards with y
    rw [norm_mul,Real.norm_of_nonneg (gauss_pos hk y).le]
    exact mul_le_mul_of_nonneg_left (hB (v w) hw _) (gauss_pos hk y).le
  · filter_upwards with y
    exact (continuous_const.mul (h.cont.comp (hv.prodMk (hx.sub (hu.smul continuous_const))))).continuousAt
lemma HeatFlow.heat_path (h: HeatFlow k F G) (ht: 0<t-ρ^2) (x:Plane) :
    HasDerivAt (fun s => heat k s (F (t-s^2)) x)
      (-2*ρ*heat k ρ (G (t-ρ^2)) x) ρ := by
  let T := max (|ρ| + 1) t
  let U := {s: ℝ | |s| < T ∧ 0<t-s^2}
  have hu: U ∈ 𝓝 ρ := by
    have he: |ρ| < T := (lt_add_one _).trans_le (le_max_left _ _)
    have hs: Continuous (fun s: ℝ => t-s^2) := by fun_prop
    exact inter_mem (continuous_abs.continuousAt.preimage_mem_nhds (gt_mem_nhds he))
      (hs.continuousAt.preimage_mem_nhds (lt_mem_nhds ht))
  obtain ⟨A,hA,hb⟩ := h.path_bound (show 0≤T from le_max_of_le_left (by positivity))
  have hi (s) := affine_i (gauss_i h.pos) (joint_slice h.field.cont (t-s^2))
    (h.field.bound.top _) x s
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => gaussian k y*F (t-s^2) (x-s • y))
    (F' := fun s => pathRate k F G (t-s^2) s x) hu
    (Eventually.of_forall fun s => (hi s).1) (hi ρ) (h.path_cont _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun y s hs => hb s hs.1.le _ ((sub_le_self t (sq_nonneg s)).trans
      (le_max_right _ _)) _ _) hA
    (Eventually.of_forall fun y s hs => (h.dpath (x := x) (y := y) hs.2).const_mul _)
  rw [← h.path_cancel]
  exact hd.2
def warm (k t:ℝ) (F:Rotation) (s:ℝ) := heat k (Real.sqrt (t-s)) (F s)
lemma warm_cont (hk: 0<k) (h: FieldOK F) (t:ℝ): Continuous (joint (warm k t F)) :=
  heat_cont hk h (continuous_const.sub continuous_fst).sqrt continuous_fst continuous_snd
theorem HeatFlow.duhamel (h: HeatFlow k F G) (hs: 0≤s) (ht: s≤t) :
    F t = warm k t F s + fun x => ∫ a in s..t, warm k t G a x := by
  let R := Real.sqrt (t-s)
  have hR: 0≤R := Real.sqrt_nonneg _
  have hq: R^2 = t-s := Real.sq_sqrt (sub_nonneg.mpr ht)
  have hz: t-R^2 = s := by linarith
  funext x
  let A := fun r => heat k r (F (t-r^2)) x
  let B := fun a => warm k t G a x
  have ha: Continuous A := heat_cont h.pos h.field continuous_id'
    (by fun_prop) continuous_const
  have hb: Continuous B := joint_time (warm_cont h.pos h.source t) x
  have he: (∫ r in (0:ℝ)..R, (B ∘ fun u => t-u^2) r*(-2*r)) = A R - A 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR ha.continuousOn
    · intro r hr
      have he: 0<t-r^2 := by nlinarith [hr.1,hr.2]
      dsimp only [Function.comp_apply,B,warm]
      rw [sub_sub_cancel,Real.sqrt_sq hr.1.le,mul_comm]
      exact h.heat_path he _
    exact ((hb.comp (by fun_prop: Continuous (fun u: ℝ => t-u^2))).mul
      (by fun_prop: Continuous (fun u: ℝ => -2*u))).intervalIntegrable _ _
  rw [intervalIntegral.integral_comp_mul_deriv
    (f := fun u: ℝ => t-u^2) (f' := fun u => -2*u) (fun u _ => by
      simpa using ((hasDerivAt_id' u).pow 2).const_sub t) (by fun_prop) hb] at he
  simp only [A,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
    heat_zero h.pos] at he
  rw [Pi.add_apply,intervalIntegral.integral_symm]
  change F t x = heat k R (F s) x + -(∫ a in t..s, B a)
  rw [he];ring
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
section
variable {s t:ℝ} {a: ℝ → ℝ}
lemma integral_lp (hp: 1≤p) (hc: Continuous (joint f)) (hst: s≤t)
    (ha: IntervalIntegrable a volume s t) (hb: ∀ y ∈ Icc s t, Bound p (f y) (a y)) :
    Bound p (fun x => ∫ y in s..t, f y x) (∫ y in s..t, a y) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  let μ := (volume: Measure ℝ).restrict (Ioc s t)
  have hi: AEStronglyMeasurable (fun z: Plane × ℝ => f z.2 z.1) (volume.prod μ) :=
    (hc.comp continuous_swap).aestronglyMeasurable
  have hu: Integrable a μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp ha
  have hn: 0 ≤ᵐ[μ] a :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => (hb _ (Ioc_subset_Icc_self h)).nn
  refine bound_of_en hi.integral_prod_right' (integral_nonneg_of_ae hn) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hu hn,← one_mul (∫⁻ y, ENNReal.ofReal (a y) ∂μ)]
  refine mink hp (f := fun x y => ‖(a y)⁻¹ • f y x‖ₑ)
    (hu.1.aemeasurable.comp_snd.inv.aestronglyMeasurable.smul hi).enorm
    hu.1.aemeasurable.ennreal_ofReal ?_ ?_
  · filter_upwards with x
    apply (enorm_integral_le_lintegral_enorm _).trans
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have h := hb y (Ioc_subset_Icc_self hy)
    by_cases he: a y = 0
    · have he': f y = 0 := Measure.eq_of_ae_eq
        ((lpNorm_eq_zero h.mem (zero_lt_one.trans_le hp).ne').mp
          ((h.le.trans he.le).antisymm lpNorm_nonneg))
        (joint_slice hc _) continuous_zero
      simp [he']
    rw [← Real.norm_of_nonneg h.nn,ofReal_norm,← enorm_smul,Real.norm_of_nonneg h.nn,smul_inv_smul₀ he]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have h := hb y (Ioc_subset_Icc_self hy)
    rw [eLpNorm_enorm (fun x => (a y)⁻¹ • f y x)]
    have hh := (h.smul (a y)⁻¹).en
    rw [abs_inv,abs_of_nonneg h.nn] at hh
    exact hh.trans (by simpa using ENNReal.ofReal_le_ofReal (show (a y)⁻¹*a y≤1 by by_cases e: a y = 0 <;> simp [e]))
end
omit [NormedSpace ℝ E] in
lemma norm_gap {u v: Plane → E} (hp: 1≤p) (hu: MemLp u p) (hv: MemLp v p) :
    |lpNorm u p volume - lpNorm v p volume| ≤ (eLpNorm (u-v) p).toReal := by
  rw [toReal_eLpNorm (hu.sub hv).1,abs_sub_le_iff]
  constructor
  · have h := lpNorm_add_le (g := v) (hu.sub hv) hp
    rw [sub_add_cancel] at h
    exact sub_le_iff_le_add.mpr h
  have h := lpNorm_add_le (g := u) (hv.sub hu) hp
  rw [sub_add_cancel,lpNorm_sub_comm] at h
  exact sub_le_iff_le_add.mpr h
def sizeAt {X:Type} [NormedAddCommGroup X] (p:ℝ≥0∞) (f: ℝ → Plane → X) (t:ℝ) :=
  lpNorm (f t) p volume
def cost {X:Type} [NormedAddCommGroup X] (p:ℝ≥0∞) (f: ℝ → Plane → X) (T:ℝ) :=
  ∫ t in (0:ℝ)..T, sizeAt p f t
omit [NormedSpace ℝ E] in
lemma Strong.size (h: Strong p f) (hp: 1≤p) (hf: UniformLp p f) :
    ContinuousOn (sizeAt p f) (Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h t ht)
  rw [ENNReal.toReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact norm_gap hp (hf.mem (show 0≤s from hs)) (hf.mem ht)
omit [NormedSpace ℝ E] in
lemma cost_nn (p:ℝ≥0∞) (f: ℝ → Plane → E) (hT: 0≤T): 0≤cost p f T :=
  intervalIntegral.integral_nonneg hT fun _ _ => lpNorm_nonneg
lemma int_seg {a: ℝ → ℝ} (ha: ContinuousOn a (Ici 0)) {s t:ℝ}
    (hs: 0≤s) (ht: 0≤t): IntervalIntegrable a volume s t :=
  (ha.mono (fun _ hx => (le_min hs ht).trans hx.1)).intervalIntegrable
end
end
section
variable {F G H:Rotation} {k r ρ b t s T M:ℝ} {p:ℝ≥0∞} {χ:SF}
section
variable {a c: ℝ → ℝ}
lemma int_max (hs: s≤t) (hi: IntervalIntegrable a volume s t)
    (h: ∀ u ∈ Icc s t, a u≤M): (∫ u in s..t, a u)≤(t-s)*M := by
  have hh := intervalIntegral.integral_mono_on hs hi (g := fun _ => M)
    intervalIntegrable_const h
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hh
lemma shift_int (ha: ContinuousOn a (Icc 0 T)) (hr: 0≤r) (hT: r≤T) :
    IntervalIntegrable (fun t => a (t-r)) volume r T := by
  have hh: IntervalIntegrable a volume 0 (T-r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (sub_nonneg.mpr hT)]
    exact ha.mono (Icc_subset_Icc_right (sub_le_self _ hr))
  simpa using hh.comp_sub_right r
lemma past_int (ha: ContinuousOn a (Icc 0 T)) (hr: 0≤r) (hT: r≤T)
    (hb: ∀ t ∈ Icc 0 T, 0≤a t ∧ a t≤M) :
    (∫ t in r..T, (a t-a (t-r)))≤r*M := by
  have hh := hr.trans hT
  have hi {x y} (hx: 0≤x) (hy: x≤y) (hz: y≤T) :
      IntervalIntegrable a volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    exact ha.mono (Icc_subset_Icc hx hz)
  have ht := sub_nonneg.mpr hT
  have he := sub_le_self T hr
  rw [intervalIntegral.integral_sub (hi hr hT le_rfl) (shift_int ha hr hT),
    intervalIntegral.integral_comp_sub_right,sub_self]
  have hm := int_max he (hi ht he le_rfl)
    (fun t hu => (hb t ⟨ht.trans hu.1,hu.2⟩).2)
  rw [sub_sub_cancel] at hm
  linarith [intervalIntegral.integral_add_adjacent_intervals
      (hi le_rfl hr hT) (hi hr hT le_rfl),
    intervalIntegral.integral_add_adjacent_intervals
      (hi le_rfl ht he) (hi ht he le_rfl),
    intervalIntegral.integral_nonneg (μ := volume) (f := a) hr (fun t hu => (hb t ⟨hu.1,hu.2.trans hT⟩).1)]
lemma delay_sum (hT: 0≤T) (hr: 0≤r) (ha: ContinuousOn a (Ici 0))
    (hc: ContinuousOn c (Ici 0)) (hna: ∀ t, 0≤a t) (hnc: ∀ t, 0≤c t)
    (h0: ∀ t≥0, a t≤a 0 + ∫ u in (0:ℝ)..t, c u)
    (h1: ∀ t≥r, a t≤a (t-r)/2 + ∫ u in t-r..t, c u) :
    (∫ t in (0:ℝ)..T, a t)≤4*r*(a 0 + ∫ t in (0:ℝ)..T, c t) := by
  let H := fun t => ∫ u in (0:ℝ)..t, c u
  have hH: ContinuousOn H (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (int_seg hc (le_refl 0) hT) (a := 0) left_mem_uIcc
    rwa [uIcc_of_le hT] at h
  have hm (t) (ht: t ∈ Icc (0:ℝ) T): 0≤H t ∧ H t≤H T :=
    ⟨intervalIntegral.integral_nonneg ht.1 (fun _ _ => hnc _),
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall hnc) (int_seg hc le_rfl hT)⟩
  have hh := (hm T ⟨hT,le_rfl⟩).1
  have hn := hna 0
  change _≤4*r*(a 0+H T)
  have hb {s} (hs: 0≤s) (ht: s≤T) :
      (∫ u in (0:ℝ)..s, a u)≤s*(a 0+H T) := by
    simpa using int_max hs (int_seg ha (le_refl 0) hs)
      (fun t h => (h0 t h.1).trans (add_le_add_right (hm t ⟨h.1,h.2.trans ht⟩).2 _))
  rcases le_total T r with h|h
  · exact (hb hT le_rfl).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hi: IntervalIntegrable H volume r T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h]
    exact hH.mono (Icc_subset_Icc_left hr)
  have hj := shift_int (ha.mono Icc_subset_Ici_self) hr h
  have hk := hi.sub (shift_int hH hr h)
  have hi' := hj.div_const 2
  have he := intervalIntegral.integral_mono_on h (int_seg ha hr hT) (hi'.add hk)
    (fun t ht => by
      simp only [H]
      rw [intervalIntegral.integral_interval_sub_left (int_seg hc le_rfl (hr.trans ht.1))
        (int_seg hc le_rfl (sub_nonneg.mpr ht.1))]
      exact h1 _ ht.1)
  rw [intervalIntegral.integral_add hi' hk,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right,sub_self] at he
  have hg := intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr h)
    (sub_le_self T hr) (Eventually.of_forall hna) (int_seg ha (le_refl 0) hT)
  linarith [past_int hH hr h hm, hb hr h, mul_nonneg hr hn,
    intervalIntegral.integral_add_adjacent_intervals (int_seg ha le_rfl hr) (int_seg ha hr hT)]
end
lemma HeatFlow.control (h: HeatFlow k F G) (hs: 0≤s) (ht: s≤t)
    (hp: 1≤p) (hg: UniformLp p G) (hc: ContinuousOn (sizeAt p G) (Ici 0))
    (hb: Bound p (warm k t F s) M) :
    sizeAt p F t≤M + ∫ a in s..t, sizeAt p G a := by
  have hi := integral_lp hp (warm_cont h.pos h.source t) ht (int_seg hc hs (hs.trans ht))
    (fun _ ha => heat_bdd h.pos (Real.sqrt_nonneg _) hp (tight (hg.mem (hs.trans ha.1))))
  rw [sizeAt,h.duhamel hs ht]
  exact (hb.add hi hp).le
theorem HeatFlow.gain (h: HeatFlow k F G) (hc: IsCutoff χ) (hr: 0<r)
    (hp: 1≤p) (hf: UniformLp p F) (hg: UniformLp p G)
    (ha: ContinuousOn (sizeAt p F) (Ici 0)) (hb: ContinuousOn (sizeAt p G) (Ici 0))
    (he: ∀ t, op r (KS (annT hc)) (F t) = F t) (hT: 0≤T) :
    cost p F T≤4*(heatLen hc k/r)^2*(sizeAt p F 0 + cost p G T) := by
  let δ := (heatLen hc k/r)^2
  refine delay_sum hT (sq_nonneg _) ha hb (fun _ => lpNorm_nonneg)
    (fun _ => lpNorm_nonneg) (fun t ht => ?_) (fun t ht => ?_)
  · exact h.control le_rfl ht hp hg hb
      (heat_bdd h.pos (Real.sqrt_nonneg _) hp (tight (hf.mem le_rfl)))
  apply h.control (sub_nonneg.mpr ht) (sub_le_self t (sq_nonneg _)) hp hg hb
  rw [warm,sub_sub_cancel,Real.sqrt_sq (div_pos (heatLen_pos hc k) hr).le]
  exact heat_contract hc h.pos hr hp (tight (hf.mem (sub_nonneg.mpr ht)))
    (h.field.bound.top _) (he _)
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
omit [NormedSpace ℝ E] in
lemma Strong.add (h: Strong p f) (k: Strong p g) (hp: 1≤p)
    (hf: UniformLp p f) (hg: UniformLp p g): Strong p (fun t => f t + g t) := by
  intro t ht
  have hh := (h t ht).add (k t ht)
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [soon_le (lt_add_one t)] with s hs
  rw [add_sub_add_comm]
  exact eLpNorm_add_le ((hf.mem hs.1).sub (hf.mem ht)).1 ((hg.mem hs.1).sub (hg.mem ht)).1 hp
lemma Strong.conv (h: Strong p f) (hp: 1≤p) (hf: UniformLp p f) {r:ℝ}
    (hr: 0<r) (a:Test): Strong p (fun t => op r a (f t)) := by
  intro t ht
  have hi := (b1 a.integrable).sk hr
  have hh := lim_zero_mul (h t ht) hi.mem.2.ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [soon_le (lt_add_one t)] with s hs
  rw [← op_sub hr a hp (hf.mem hs.1) (hf.mem ht)]
  exact young hp hi.mem.1 ((hf.mem hs.1).sub (hf.mem ht)).1
lemma Strong.dconv [CompleteSpace E] (h: Strong p f) (hp: 1≤p) (hf: UniformLp p f)
    (ht: TimeBound f) {r:ℝ} (hr: 0<r) (a:Test) (v:Plane) :
    Strong p (fun t => df v (op r a (f t))) := by
  simp_rw [op_d_fun hr a le_top (ht.top _)]
  exact (h.conv hp hf hr _).smul _
end
end
section
variable {F G H:Rotation} {k r ρ b t s T M:ℝ} {p:ℝ≥0∞} {χ:SF}
lemma Strong.mul (hf: Strong p F) (hg: Strong ⊤ G) (hp: 1≤p)
    (hu: UniformLp p F) (hv: UniformLp ⊤ G) :
    Strong p (fun t => G t*F t) := by
  intro t ht
  obtain ⟨A,hA⟩ := hv (t+1) (by linarith)
  have hF := tight (hu.mem ht)
  have h1 := lim_zero_mul (hf t ht) (ENNReal.ofReal_ne_top (r := A))
  have h2 := lim_zero_mul (hg t ht) hF.mem.2.ne
  have hh := h1.add h2
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [soon_le (lt_add_one t)] with s hs
  have hu' := tight ((hu.mem hs.1).sub hF.mem)
  have hv' := tight ((hv.mem hs.1).sub (hv.mem ht))
  have ha := eLpNorm_smul_le_mul_eLpNorm (r := p) (q := p) (p := ⊤) hu'.mem.1 (hA s hs).mem.1
  have hb := eLpNorm_smul_le_mul_eLpNorm (r := p) (q := p) (p := ⊤) hF.mem.1 hv'.mem.1
  have he: G s*F s - G t*F t = G s • (F s - F t) + (G s - G t) • F t := by
    ext x; simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul];ring
  rw [he]
  refine (eLpNorm_add_le ((hA _ hs).mul hu').mem.1 (hv'.mul hF).mem.1 hp).trans ?_
  exact add_le_add (ha.trans (mul_le_mul_left (hA s hs).en _)) (hb.trans (mul_comm _ _).le)
lemma strong_component {u:Velocity} (h: Strong ⊤ u) (i:Fin 2) :
    Strong ⊤ (fun t => component (u t) i) := by
  intro t ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h t ht)
    (Eventually.of_forall fun _ => bot_le) ?_
  exact Eventually.of_forall fun s => eLpNorm_mono (fun x => PiLp.norm_apply_le (u s x - u t x) i)
end
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
section
variable {χ:SF}
structure Nice {X:Type} [NormedAddCommGroup X] (p:ℝ≥0∞) (f: ℝ → Plane → X): Prop where
  u: UniformLp p f
  c: Strong p f
omit [NormedSpace ℝ E] in
lemma Nice.size (hf: Nice p f) (hp: 1≤p): ContinuousOn (sizeAt p f) (Ici 0) :=
  hf.c.size hp hf.u
omit [NormedSpace ℝ E] in
lemma Nice.int (hf: Nice p f) (hp: 1≤p) (hT: 0≤T) :
    IntervalIntegrable (sizeAt p f) volume 0 T := int_seg (hf.size hp) le_rfl hT
omit [NormedSpace ℝ E] in
lemma Nice.add (hf: Nice p f) (hg: Nice p g) (hp: 1≤p): Nice p (fun t => f t+g t) :=
  ⟨hf.u.add hg.u hp,hf.c.add hg.c hp hf.u hg.u⟩
omit [NormedSpace ℝ E] in
lemma Nice.sub (hf: Nice p f) (hg: Nice p g) (hp: 1≤p): Nice p (fun t => f t-g t) :=
  ⟨hf.u.sub hg.u hp,hf.c.sub hg.c hp (fun _ ht => hf.u.mem ht) (fun _ ht => hg.u.mem ht)⟩
lemma Nice.smul (hf: Nice p f) (b:ℝ): Nice p (fun t => b • f t) :=
  ⟨hf.u.smul b,hf.c.smul b⟩
lemma Nice.conv (hf: Nice p f) (hp: 1≤p) {r:ℝ} (hr: 0<r) (a:Test) :
    Nice p (fun t => op r a (f t)) := ⟨hf.u.conv hr a hp,hf.c.conv hp hf.u hr a⟩
lemma Nice.dconv [CompleteSpace E] (hf: Nice p f) (hp: 1≤p) (ht: TimeBound f)
    {r:ℝ} (hr: 0<r) (a:Test) (v:Plane): Nice p (fun t => df v (op r a (f t))) :=
  ⟨hf.u.dconv hr a hp v,hf.c.dconv hp hf.u ht hr a v⟩
lemma Nice.block (hf: Nice p f) (hp: 1≤p) (h: IsCutoff χ) (j:ℕ) :
    Nice p (fun t => Micro.block χ (f t) j) := by
  simp_rw [block_op h]
  exact hf.conv hp (scale_pos _) _
lemma Nice.rem (hf: Nice p f) (hp: 1≤p) (h: IsCutoff χ) (j:ℕ) :
    Nice p (fun t => remainder χ j (f t)) := by
  simp_rw [remainder,S_op h]
  exact hf.sub (hf.conv hp (scale_pos _) _) hp
def blockCost {X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (χ:SF) (p:ℝ≥0∞)
    (f: ℝ → Plane → X) (T:ℝ) (j:ℕ) := cost p (fun t => block χ (f t) j) T
def remCost {X:Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (χ:SF) (p:ℝ≥0∞)
    (f: ℝ → Plane → X) (T:ℝ) (j:ℕ) := cost p (fun t => remainder χ j (f t)) T
end
section
variable {χ:SF} {s:ℝ}
lemma BesovAmp.costs (hf: BesovAmp χ p s f) (h: IsCutoff χ) (hp: 1≤p) (hn: Nice p f)
    (hT: 0≤T): WSum s (blockCost χ p f T) := by
  obtain ⟨a,ha,hb⟩ := hf _ hT
  refine (ha.smul T).mono (fun _ => cost_nn p _ hT) (fun j => ?_)
  simpa only [sub_zero,blockCost,cost] using int_max hT ((hn.block hp h j).int hp hT)
    (fun _ ht => (hb _ ht j).le)
lemma BesovAmp.start (hf: BesovAmp χ p s f): WSum s (amplitude χ p (f 0)) := by
  obtain ⟨a,ha,hb⟩ := hf 0 le_rfl
  exact ha.mono (amp_nn χ p _) fun j => (hb 0 ⟨le_rfl,le_rfl⟩ j).le
omit [NormedSpace ℝ E] in
lemma lin_cost (hf: Nice p f) (hp: 1≤p) (hT: 0≤T) :
    (∫⁻ t in Ioc 0 T, eLpNorm (f t) p) = ENNReal.ofReal (cost p f T) := by
  rw [cost,intervalIntegral.integral_of_le hT,ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hf.int hp hT))
      (Eventually.of_forall fun _ => lpNorm_nonneg)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (ofReal_lpNorm (hf.u.mem ht.1.le)).symm
omit [NormedSpace ℝ E] in
lemma Nice.meas (hf: Nice p f) (hp: 1≤p) (T:ℝ) :
    AEMeasurable (fun t => eLpNorm (f t) p) (volume.restrict (Ioc 0 T)) := by
  have hm := ((hf.size hp).mono (show Ioc (0:ℝ) T ⊆ Ici 0 from
    fun _ ht => ht.1.le)).aestronglyMeasurable (μ := volume) measurableSet_Ioc
  refine hm.aemeasurable.ennreal_ofReal.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ofReal_lpNorm (hf.u.mem ht.1.le)
lemma cost_rem [CompleteSpace E] (hf: BesovAmp χ p s f) (hs: 0≤s)
    (h: IsCutoff χ) (hp: 1≤p) (hc: FieldOK f) (hn: Nice p f)
    (hT: 0≤T) (j:ℕ): remCost χ p f T j≤tails (blockCost χ p f T) j := by
  have hi i := hn.block hp h (j+i+1)
  have hm (i): 0≤blockCost χ p f T i := cost_nn _ _ hT
  have hu := (hf.costs h hp hn hT).summable hs hm
  have hu': Summable (fun i => blockCost χ p f T (j+i+1)) := by
    simpa only [Nat.add_comm j,Nat.add_assoc] using (summable_nat_add_iff (j+1)).mpr hu
  rw [← ENNReal.ofReal_le_ofReal_iff (tails_nn hm _),remCost,← lin_cost (hn.rem hp h j) hp hT,
    tails,ENNReal.ofReal_tsum_of_nonneg (fun _ => hm _) hu']
  simp_rw [blockCost,← lin_cost (hi _) hp hT]
  rw [← lintegral_tsum (fun i => (hi i).meas hp T)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hu (i:ℕ): AEStronglyMeasurable (block χ (f t) (j+i+1)) volume :=
    ((hi i).u.mem ht.1.le).1
  refine lp_lim (f := fun n => ∑ i ∈ Finset.range n, block χ (f t) (j+i+1))
    (fun n => Finset.aestronglyMeasurable_sum _ (fun i _ => hu i)) ?_ ?_
  · filter_upwards with x
    simp only [Finset.sum_apply]
    exact rem_series h (hc.bound.top t) (joint_slice hc.cont t) j x
  · filter_upwards with n
    exact (eLpNorm_sum_le (s := Finset.range n) (fun i _ => hu i) hp).trans (ENNReal.sum_le_tsum _)
end
end
end
section
variable {a b: ℕ → ℝ} {s t B:ℝ}
lemma WSum.lower (h: WSum s a) (ha: ∀ i, 0≤a i) (ht: t≤s): WSum t a :=
  .of_nonneg_of_le (fun i => mul_nonneg (Real.rpow_nonneg (scale_pos i).le _) (ha i))
    (fun i => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (scale_ge i) ht) (ha i)) h
lemma WSum.tails_half (h: WSum s a) (ha: ∀ i, 0≤a i) (hs: 0≤s) :
    WSum (s-1/2) (Micro.tails a) := by
  rcases hs.eq_or_lt with hz|hz
  · subst s
    have hu := h.summable le_rfl ha
    have he (i:ℕ): Micro.tails a i ≤ ∑' k, a k := by
      rw [← hu.sum_add_tsum_nat_add (i+1)]
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => ha _) ?_
      simp only [Micro.tails,Nat.add_comm i,Nat.add_assoc]
      exact le_rfl
    have hv := (tiny_pow (show (0:ℝ)<1/2 by norm_num)).mul_right (∑' k, a k)
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.rpow_nonneg (scale_pos i).le _)
      (tails_nn ha _)) (fun i => ?_) hv
    rw [zero_sub,Real.rpow_neg (scale_pos i).le,Micro.tiny,Real.inv_rpow (scale_pos i).le]
    exact mul_le_mul_of_nonneg_left (he i) (inv_nonneg.mpr (Real.rpow_nonneg (scale_pos i).le _))
  exact (h.tails ha hz).lower (tails_nn ha) (by linarith)
lemma WSum.times_scale (h: WSum s a): WSum (s-1) (fun i => scale i*a i) := by
  unfold WSum
  simp_rw [← mul_assoc,← Real.rpow_add_one (scale_pos _).ne',sub_add_cancel]
  exact h
end
section
variable {k r ρ b t s T M:ℝ} {p:ℝ≥0∞} {f g:SF} {χ:SF}
section
variable {A B L:ℝ} {j:ℕ}
lemma hi_prod (h: IsCutoff χ) (hp: 1≤p)
    (hf: Bound ⊤ f A) (hg: Bound ⊤ g B) (cf: Continuous f) (cg: Continuous g)
    (hm: Bound p (remainder χ j f) M) (hn: Bound p (remainder χ j g) L) :
    Bound p (block χ (f*g) (j+4)) (shellMass h*(A*L+freqMass h*B*M)) := by
  let z := S χ j f*S χ j g
  have hz := low_product h j hf.mem hg.mem cf cg
  have ht: MemLp z ⊤ := (top_S h hg.mem _).mul (top_S h hf.mem _)
  have he: block χ z (j+4) = 0 := by
    rw [block_step h ht]
    change S χ (j+4) z - S χ (j+3) z = _
    rw [show z = S χ (j+2) z from hz.symm,S_repro h ht (by omega: j+2<j+4),
      S_repro h ht (by omega: j+2<j+3),sub_self]
  have hu: Bound p (f*g-z) (A*L+freqMass h*B*M) := by
    have hi: f*g-z = f • remainder χ j g + S χ j g • remainder χ j f := by
      ext x
      simp only [z,remainder,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
      ring
    rw [hi]
    exact (hf.mul hn).add ((S_bdd h j le_top hg).mul hm) hp
  have hv: block χ (f*g-z) (j+4) = block χ (f*g) (j+4) := by
    rw [block_sub h le_top (hg.mem.mul hf.mem) ht,he,sub_zero]
  rw [← hv]
  change Bound p (bandR χ (scale (j+4)) _) _
  rw [bandR_op h (scale_pos _)]
  exact (b1 (KS (shellT h)).integrable).op (scale_pos _) hp hu
def ringGrad (h: IsCutoff χ) (i:Fin 2) := mass (D (e i) (KS (annT h)))
lemma band_der_bound (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (hf: MemLp f ⊤)
    (hb: Bound p (bandR χ r f) M) (i:Fin 2) :
    Bound p (df (e i) (op r (KS (shellT h)) f)) (r*(ringGrad h i*M)) := by
  rw [← bandR_op h hr]
  have he := op_d_fun hr (KS (annT h)) hp hb.mem (e i)
  rw [bandR_ann h hr le_top hf] at he
  rw [he]
  have hv := ((b1 (D (e i) (KS (annT h))).integrable).op hr hp hb).smul r
  rwa [abs_of_pos hr] at hv
end
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma nice_y: Nice d.p l.Y :=
  ⟨(l.unif_z d.hp.le d.spec.lp).2.1,(l.strong_z d.hp.le d.spec.lp).2.1⟩
lemma nice_w: Nice d.p l.w :=
  ⟨(l.unif_z d.hp.le d.spec.lp).2.2,(l.strong_z d.hp.le d.spec.lp).2.2⟩
lemma nice_u: Nice d.p l.u := ⟨l.u_unif.1,l.u_unif.2⟩
lemma strong_u_top: Strong ⊤ l.u :=
  (l.u_lp d.hq.le (lt_top_iff_ne_top.mpr d.fin) d.ztop d.utop (l.flux_p d.hq.le d.zl)).2
def power (j:ℕ) := heating l.u d.b (scale j) (KS (shellT d.cut)) l.Y l.w
lemma nice_power (j:ℕ): Nice d.p (l.power j) := by
  have hn (i:Fin 2): Nice d.p (fun t => component (l.u t) i*l.Y t) :=
    ⟨(l.field_u.comp i).bound.unif.mul l.nice_y.u,
      l.nice_y.c.mul (strong_component l.strong_u_top i) d.hp.le l.nice_y.u
        (l.field_u.comp i).bound.unif⟩
  have hi (i) := (hn i).dconv d.hp.le ((l.field_u.comp i).mul l.evolveY.field).bound
    (scale_pos j) (KS (shellT d.cut)) (e i)
  have he (t): convDiv (scale j) (KS (shellT d.cut)) (l.u t) (l.Y t) = _ := funext fun x =>
    Fin.sum_univ_two fun i => df (e i) (op (scale j) (KS (shellT d.cut))
      (component (l.u t) i*l.Y t)) x
  unfold power heating
  simp_rw [he]
  exact ((l.nice_w.conv d.hp.le (scale_pos j) _).smul _).sub ((hi 0).add (hi 1) d.hp.le) d.hp.le
lemma block_gain (j:ℕ) (hT: 0≤T) :
    blockCost d.χ d.p l.Y T (j+1)≤4*(heatLen d.cut d.κ*tiny (j+1))^2 *
      (amplitude d.χ d.p (l.Y 0) (j+1) + cost d.p (l.power (j+1)) T) := by
  have h := flow_of_evo l.evolveY d.hk l.field_u l.field_w (scale_pos (j+1)) (KS (shellT d.cut))
  have hh := l.nice_y.conv d.hp.le (scale_pos (j+1)) (KS (shellT d.cut))
  have he (t): block d.χ (l.Y t) (j+1) = op (scale (j+1)) (KS (shellT d.cut)) (l.Y t) :=
    bandR_op d.cut (scale_pos _) _
  simp only [blockCost,amplitude,he,tiny,← div_eq_mul_inv]
  refine h.gain d.cut (scale_pos _) d.hp.le hh.u (l.nice_power _).u (hh.size d.hp.le)
    ((l.nice_power _).size d.hp.le) (fun t => ?_) hT
  simp only [smoothed,← bandR_op d.cut (scale_pos _)]
  exact bandR_ann d.cut (scale_pos _) le_top (l.evolveY.bound.top _)
def shellD (d:Datum) :=
  scale 4*((ringGrad d.cut 0 + ringGrad d.cut 1)*shellMass d.cut)
lemma power_point (hT: 0≤T) (ht: t ∈ Icc 0 T) (j:ℕ) :
    sizeAt d.p (l.power (j+4)) t ≤
      |d.b| * sizeAt d.p (fun s => block d.χ (l.w s) (j+4)) t +
      scale j*(shellD d*(d.speedCap T*sizeAt d.p (fun s => remainder d.χ j (l.Y s)) t +
        freqMass d.cut*d.budget ⊤ T*sizeAt d.p (fun s => remainder d.χ j (l.u s)) t)) := by
  have hy := tight ((l.nice_y.rem d.hp.le d.cut j).u.mem ht.1)
  have hu := tight ((l.nice_u.rem d.hp.le d.cut j).u.mem ht.1)
  have hw := tight ((l.nice_w.block d.hp.le d.cut (j+4)).u.mem ht.1)
  have hb (i:Fin 2): Bound ⊤ (component (l.u t) i) (d.speedCap T) :=
    bound_unif (component_C1 (l.u_C1 t) i).continuous (component_bound (l.u_bound hT ht.2) i)
  have hh (i:Fin 2): Bound d.p (remainder d.χ j (component (l.u t) i))
      (lpNorm (remainder d.χ j (l.u t)) d.p volume) := by
    rw [rem_component d.cut (l.u_time.top _) j i]
    exact hu.dom (component_mem hu.mem i).1 fun _ => PiLp.norm_apply_le _ _
  have hs (i) := hi_prod d.cut d.hp.le (hb i) (l.bound_z le_top d.ztop hT ht.2).2
    (component_C1 (l.u_C1 t) i).continuous (joint_slice l.evolveY.cont t) (hh i) hy
  have hd (i) := band_der_bound d.cut (scale_pos (j+4)) d.hp.le
    (((l.field_u.comp i).mul l.evolveY.field).bound.top t) (hs i) i
  have he: block d.χ (l.w t) (j+4) = op (scale (j+4)) (KS (shellT d.cut)) (l.w t) :=
    bandR_op d.cut (scale_pos _) _
  have hw' := hw
  rw [he] at hw'
  have hv := (hw'.smul d.b).sub ((hd 0).add (hd 1) d.hp.le) d.hp.le
  have hx: convDiv (scale (j+4)) (KS (shellT d.cut)) (l.u t) (l.Y t) = _ := funext fun x =>
    Fin.sum_univ_two fun i => df (e i) (op (scale (j+4)) (KS (shellT d.cut))
      (component (l.u t) i*l.Y t)) x
  rw [sizeAt,power,heating,hx]
  refine hv.le.trans (le_of_eq ?_)
  simp only [sizeAt,he,shellD,scale_add]
  ring
lemma power_cost (hT: 0≤T) (j:ℕ) :
    cost d.p (l.power (j+4)) T ≤
      |d.b| * blockCost d.χ d.p l.w T (j+4) + scale j*(shellD d *
        (d.speedCap T*remCost d.χ d.p l.Y T j + freqMass d.cut*d.budget ⊤ T *
          remCost d.χ d.p l.u T j)) := by
  have hy := (l.nice_y.rem d.hp.le d.cut j).int d.hp.le hT
  have hu := (l.nice_u.rem d.hp.le d.cut j).int d.hp.le hT
  have hw := (l.nice_w.block d.hp.le d.cut (j+4)).int d.hp.le hT
  have hv := (l.nice_power (j+4)).int d.hp.le hT
  have hh := ((hy.const_mul (d.speedCap T)).add
    (hu.const_mul (freqMass d.cut*d.budget ⊤ T))).const_mul (shellD d)
  have he := intervalIntegral.integral_mono_on hT hv ((hw.const_mul |d.b|).add
    (hh.const_mul (scale j))) (fun _ ht => l.power_point hT ht j)
  rw [intervalIntegral.integral_add (hw.const_mul _) (hh.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hy.const_mul _) (hu.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  exact he
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
section
variable {χ:SF} {s r:ℝ} [CompleteSpace E]
lemma rem_half (hf: BesovAmp χ p s f) (hs: 0≤s) (h: IsCutoff χ) (hp: 1≤p)
    (hc: FieldOK f) (hn: Nice p f) (hT: 0≤T) (hr: 0≤r)
    (hw: WSum r (blockCost χ p f T)): WSum (r-1/2) (remCost χ p f T) :=
  (hw.tails_half (fun _ => cost_nn _ _ hT) hr).mono
    (fun _ => cost_nn _ _ hT) (cost_rem hf hs h hp hc hn hT)
lemma rem_full (hf: BesovAmp χ p s f) (hs: 0<s) (h: IsCutoff χ) (hp: 1≤p)
    (hc: FieldOK f) (hn: Nice p f) (hT: 0≤T): WSum s (remCost χ p f T) :=
  ((hf.costs h hp hn hT).tails (fun _ => cost_nn _ _ hT) hs).mono
    (fun _ => cost_nn _ _ hT) (cost_rem hf hs.le h hp hc hn hT)
end
end
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma power_sum (hT: 0≤T) (hr: 0≤r) (hr': r≤order d.p + 3/2)
    (hw: WSum r (blockCost d.χ d.p l.Y T)) :
    WSum (r-1/2-1) (fun j => cost d.p (l.power j) T) := by
  have hw' := (l.amp_w.costs d.cut d.hp.le l.nice_w hT).lower
    (t := r-1/2-1) (fun _ => cost_nn _ _ hT) (by linarith)
  have hy := rem_half l.amp_y (order_nn _) d.cut d.hp.le l.evolveY.field l.nice_y hT hr hw
  have hu := (rem_full l.u_critical (by linarith [order_nn d.p]) d.cut d.hp.le
    l.field_u l.nice_u hT).lower (t := r-1/2) (fun _ => cost_nn _ _ hT) (by linarith)
  apply (WSum.offset_iff _ _ 4).mp
  exact (((hw'.offset 4).smul |d.b|).add (((hy.smul (d.speedCap T)).add
    (hu.smul (freqMass d.cut*d.budget ⊤ T))).smul (shellD d)).times_scale).mono
      (fun _ => cost_nn _ _ hT) (l.power_cost hT)
lemma heat_half (hT: 0≤T) (hr: 0≤r) (hr': r≤order d.p + 3/2)
    (hw: WSum r (blockCost d.χ d.p l.Y T)) :
    WSum (r+1/2) (blockCost d.χ d.p l.Y T) := by
  have hi := l.amp_y.start.lower (t := r-1/2-1) (amp_nn _ _ _) (by linarith)
  have he := ((hi.add (l.power_sum hT hr hr' hw)).tiny.tiny.smul (4*heatLen d.cut d.κ ^2)).offset 1
  rw [show r-1/2-1+1+1 = r+1/2 by ring] at he
  apply (WSum.offset_iff _ _ 1).mp
  exact he.mono (fun _ => cost_nn _ _ hT) fun j => (l.block_gain j hT).trans (le_of_eq (by ring))
theorem gain_y (hT: 0≤T) :
    WSum (order d.p + 2) (blockCost d.χ d.p l.Y T) := by
  have hn := order_nn d.p
  have h1 := l.heat_half hT hn (by linarith) (l.amp_y.costs d.cut d.hp.le l.nice_y hT)
  have h2 := l.heat_half hT (by linarith: 0≤order d.p + 1/2) (by linarith) h1
  have h3 := l.heat_half hT (by linarith: 0≤order d.p + 1/2 + 1/2) (by linarith) h2
  have h4 := l.heat_half hT (by linarith: 0≤order d.p + 1/2 + 1/2 + 1/2) (by linarith) h3
  rwa [show order d.p + 1/2 + 1/2 + 1/2 + 1/2 = order d.p + 2 by ring] at h4
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
section
def FinInt (T:ℝ) (N: ℝ → ℝ≥0∞) := AEMeasurable N (volume.restrict (Ioc 0 T)) ∧
  (∫⁻ t in Ioc 0 T, N t) < ⊤
lemma FinInt.add {N H} (hn: FinInt T N) (hh: FinInt T H) :
    FinInt T (fun t => N t + H t) :=
  ⟨hn.1.add hh.1, by rw [lintegral_add_left' hn.1];exact ENNReal.add_lt_top.mpr ⟨hn.2,hh.2⟩⟩
lemma FinInt.mul {N} (hn: FinInt T N) {b:ℝ≥0∞} (hb: b ≠ ⊤) :
    FinInt T (fun t => b*N t) :=
  ⟨aemeasurable_const.mul hn.1,by rw [lintegral_const_mul' _ _ hb];exact ENNReal.mul_lt_top hb.lt_top hn.2⟩
lemma time_finite {N} (h: ∀ T, 0≤T → FinInt T N): LocallyIntegrableInTime N := by
  intro T ht
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact h T ht.le
omit [NormedSpace ℝ E] in
lemma Nice.fin (hf: Nice p f) (hp: 1≤p) (hT: 0≤T) :
    FinInt T (fun t => eLpNorm (f t) p) :=
  ⟨hf.meas hp T,by rw [lin_cost hf hp hT];exact ENNReal.ofReal_lt_top⟩
variable {χ:SF} {s:ℝ}
lemma blocks_fin (hf: Nice p f) (h: IsCutoff χ) (hp: 1≤p) (hT: 0≤T)
    (hw: WSum s (blockCost χ p f T)) :
    FinInt T (fun t => ∑' j:ℕ, if j = 0 then 0 else blkTerm χ p s (f t) j) := by
  have hb (j) := hf.block hp h j
  have hm (j): AEMeasurable (fun t => blkTerm χ p s (f t) j) (volume.restrict (Ioc 0 T)) :=
    aemeasurable_const.mul ((hb j).meas hp T)
  refine ⟨AEMeasurable.tsum (fun j => ?_),?_⟩
  · by_cases hj: j = 0
    · simp only [hj,if_true]; exact aemeasurable_const
    · simp only [hj,if_false];exact hm _
  apply lt_of_le_of_lt (b := ∫⁻ t in Ioc 0 T, ∑' j, blkTerm χ p s (f t) j)
  · exact lintegral_mono fun _ => ENNReal.tsum_le_tsum fun _ => by split;exact bot_le;exact le_rfl
  rw [lintegral_tsum hm]
  have hh := ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg
    (Real.rpow_nonneg (scale_pos i).le s) (cost_nn p (fun t => block χ (f t) i) hT)) hw
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (hh.ge.trans_lt ENNReal.ofReal_lt_top)
  simp only [blkTerm,weight_eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lin_cost (hb _) hp hT,
    ENNReal.ofReal_mul (Real.rpow_nonneg (scale_pos _).le _)]
end
end
end
section
variable {F G H:Rotation} {k r ρ b t s T M:ℝ} {p:ℝ≥0∞} {χ:SF}
section
lemma full_gain (hf: Nice p F) (h: IsCutoff χ) (hp: 1≤p) (hT: 0≤T)
    (hw: WSum s (blockCost χ p F T)): FinInt T (fun t => besovNorm χ p s (F t)) := by
  simp_rw [besov_split]
  have he: Nice p (fun t => applyMultiplier (band χ 0) (F t)) := by
    have hh (t): applyMultiplier (band χ 0) (F t) = op (scale 0) (KS (shellT h)) (F t) :=
      bandR_op h (scale_pos _) _
    simp_rw [hh]
    exact hf.conv hp (scale_pos 0) _
  exact (((hf.block hp h 0).fin hp hT).mul ENNReal.ofReal_ne_top).add
    (((he.fin hp hT).mul (weight_fin s 0)).add (blocks_fin hf h hp hT hw))
namespace Datum.Limit
variable {d:Datum} (l: Limit d)
theorem microrotation_gain (α:ℝ) :
    LocallyIntegrableInTime (fun t => besovNorm d.χ d.p (order d.p+2) (l.m α t)) := by
  apply time_finite
  intro T hT
  apply full_gain (l.nice_y.smul _) d.cut d.hp.le hT
  have he (j): blockCost d.χ d.p (l.m α) T j = |d.κ/α| * blockCost d.χ d.p l.Y T j := by
    simp only [blockCost,cost,sizeAt,m,block_op d.cut,op_smul,lpNorm_const_smul,
      coe_nnnorm,Real.norm_eq_abs,intervalIntegral.integral_const_mul]
  change WSum _ (blockCost d.χ d.p (l.m α) T)
  rw [funext he]
  exact (l.gain_y hT).smul _
end Datum.Limit
end
end
def EnergyAll := ∀ {d:Datum} (l: d.Limit), MemLp d.u 2 → MemLp d.z.2 2 →
  ∀ α, HasEnergyRegularity l.u (l.m α)
theorem finish (energy: EnergyAll): type_of% @OMA.S_arxiv_2606_11812.main := by
  intro α κ ha hk χ h p hp u₀ m₀ s energyData vorticityData hu hs hu' hm he
  have hχ: s - 1 = order p := by change (1+order p)-1 = order p;ring
  rw [hχ] at hm
  have ht: p = ⊤ → ∃ q, vorticityData q := by
    intro hp'
    rcases he with (h1|h1)|h1
    · exact absurd (hp' ▸ h1: (⊤:ℝ≥0∞)≤2) (by norm_num)
    · exact absurd hp' h1.2.1.ne
    exact h1.2
  obtain ⟨q,hq,hfin,hq1,hq2⟩ := init_q h hp hu hu' hm ht
  let d := prepare α hk h hp hu hs hu' hm hq hfin hq1 hq2
  obtain ⟨l⟩ := d.compactness
  have hg: s+1 = order p+2 := by change 1+order p+1 = order p+2;ring
  rw [hχ,hg]
  refine ⟨l.u,l.m α,l.u_zero,?_,fun t ht' =>
    ⟨l.u_C1 t,joint_slice (l.field_m α).cont t,l.mem_besov α ht'⟩,
    l.u_strong,l.m_strong α,l.microrotation_gain α,l.system ha rfl,?_,?_,?_⟩
  · rw [l.m_zero]
    exact initial_rec ha hk h hp hm u₀
  · intro hE
    rcases hE with hE|⟨_,_,hu2,hm2⟩
    · exact energy l (Mem_up d.um.1 d.utop d.hp.le hE)
        (Mem_up d.zm.2.1 d.ztop.2 d.hp.le hE) α
    exact energy l hu2 ((hm2.ae_eq (recon_ae h hp.le le_rfl hm).symm).const_smul (α/κ)) α
  · rintro _ a ⟨ha',_,h1,h2⟩
    exact l.vorticity ha'.le (initial_lp h hp hm h1 h2 α κ) α
  rintro _ a ⟨ha',ha'',h1,h2⟩
  exact l.endpoint ha' ha'' (initial_lp h hp hm h1 h2 α κ)
section
variable {χ f g a b:SF} {L M N A B C ε r t T:ℝ} {p:ℝ≥0∞}
lemma pair_shift (z:Plane) (a f:SF): pair a (shift z f) = pair (shift (-z) a) f := by
  rw [pair,← integral_sub_right_eq_self _ z]
  simp only [shift,sub_eq_add_neg,pair,neg_add_cancel_right]
lemma pair_df_control (hf: MemLp f ⊤) (hc: ContDiff ℝ 1 f)
    (hd: ∀ x, ‖fderiv ℝ f x‖ ≤ L) (he: Bound 2 f ε) (i:Fin 2)
    (ha: MemLp a 1) (hm: Modulus 2 a M) :
    |pair a (df (e i) f)| ≤ M*ε := by
  let D := fun n => (meshSize n)⁻¹ • (shift (meshSize n • e i) f - f)
  have hi: Tendsto (fun n => pair a (D n)) atTop (𝓝 (pair a (df (e i) f))) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n x => a x*D n x)
      (fun x => ‖a x‖*L) (fun n => (ha.integrable_mul
        (((shift_mem hf _).sub hf).const_smul _)).1)
      ((memLp_one_iff_integrable.mp ha).norm.mul_const _) ?_ ?_
    · intro n
      filter_upwards with x
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      unfold D
      rw [Pi.smul_apply,norm_smul,Pi.sub_apply,shift,
        Real.norm_of_nonneg (inv_pos.mpr (mesh_pos n)).le]
      refine (mul_le_mul_of_nonneg_left (lip_d hc hd _ _) (inv_pos.mpr (mesh_pos n)).le).trans ?_
      rw [norm_smul,basis_norm,mul_one,Real.norm_of_nonneg (mesh_pos n).le,mul_comm L,inv_mul_cancel_left₀
        (mesh_pos n).ne']
    · filter_upwards with x
      apply Tendsto.const_mul
      have hh: HasDerivAt (fun s: ℝ => f (x+s • e i)) (df (e i) f x) 0 := by
        have hu := ((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add x
        have hv := (hc.differentiable one_ne_zero (x+(0:ℝ) • e i)).hasFDerivAt.comp_hasDerivAt
          (f := fun s: ℝ => x+s • e i) 0 hu
        simpa only [zero_smul,one_smul,add_zero,Function.comp_def] using! hv
      have hz: Tendsto meshSize atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨mesh_lim,Eventually.of_forall fun n => (mesh_pos n).ne'⟩
      simpa only [Function.comp_def,zero_add,zero_smul,add_zero] using!
        (hasDerivAt_iff_tendsto_slope_zero.mp hh).comp hz
  refine le_of_tendsto hi.abs (Eventually.of_forall fun n => ?_)
  have hh := hm (-(meshSize n • e i))
  rw [norm_neg,norm_smul,basis_norm,mul_one,Real.norm_of_nonneg (mesh_pos n).le] at hh
  have hb := pair_le hh he
  unfold D
  rw [pair_mul,pair_sub ha (shift_mem hf _) hf,pair_shift,
    ← pair_subL (shift_mem ha _) ha hf,abs_mul,abs_of_pos (inv_pos.mpr (mesh_pos n))]
  exact (inv_mul_le_iff₀ (mesh_pos n)).mpr (hb.trans (le_of_eq (by ring)))
lemma weak_df (hf: MemLp f ⊤) (hc: ContDiff ℝ 1 f)
    (hd: ∀ x, ‖fderiv ℝ f x‖ ≤ L) (he: MemLp f 2) (i:Fin 2) (hε: 0<ε) :
    ∃ C, 0≤C ∧ ∀ {a:SF} {M N}, MemLp a 1 → Bound 2 a N → Modulus 2 a M →
      |pair a (df (e i) f)| ≤ C*N + ε*M := by
  obtain ⟨b,hb⟩ := approx_lp (by norm_num: 1≤(2:ℝ≥0∞)) (by norm_num) he hε
  have h2: MemLp (df (e i) b) 2 := (D (e i) b).memLp 2 volume
  refine ⟨lpNorm (df (e i) b) 2 volume,lpNorm_nonneg,?_⟩
  intro a M N ha hn hm
  have hh := (tight ((sd b).memLp ⊤ volume)).at_of_cont (sd b).continuous
  have hd' (x:Plane): ‖fderiv ℝ (f-(b:SF)) x‖ ≤ L + lpNorm (sd b) ⊤ volume := by
    rw [fderiv_sub (hc.differentiable one_ne_zero x) ((b.smooth 1).differentiable one_ne_zero x)]
    exact (norm_sub_le _ _).trans (add_le_add (hd _) (hh _))
  have hu := pair_df_control (hf.sub (b.memLp ⊤ volume)) (hc.sub (b.smooth 1)) hd' hb i ha hm
  have hv: df (e i) (f-(b:SF)) = df (e i) f - df (e i) b := by
    ext x
    simp only [df,Pi.sub_apply,fderiv_sub (hc.differentiable one_ne_zero x)
      ((b.smooth 1).differentiable one_ne_zero x),sub_apply]
  rw [hv,pair_sub ha (df_bdd hc hd _).mem (show MemLp (df (e i) b) ⊤ volume from (D (e i) b).memLp ⊤ volume)] at hu
  linarith [(abs_sub_abs_le_abs_sub _ _).trans hu, pair_le hn (tight h2)]
end
namespace Datum
section
variable (d:Datum) {N n:ℕ} {T M:ℝ} {p:ℝ≥0∞}
section
structure Energy: Prop where
  vel: MemLp d.u 2
  ang: MemLp d.z.2 2
variable {ε A B:ℝ}
lemma weak_init (hd: d.Energy) (hε: 0<ε) :
    ∃ C, 0≤C ∧ ∀ {z:Duo} {A B:ℝ},
      DL 1 z → DB 2 z A → DM 2 z B → |duality z d.z| ≤ C*A + ε*B := by
  have he (i j:Fin 2) := weak_df (component_mem d.utop j) (component_C1 d.uc _)
    (component_grad d.uc d.grad_bound _) (component_mem hd.vel _) i (half_pos hε)
  obtain ⟨C,hC,hc⟩ := he 0 1
  obtain ⟨D,hD,hd'⟩ := he 1 0
  refine ⟨C+D+2*lpNorm d.z.2 2 volume,add_nonneg (add_nonneg hC hD) (mul_nonneg (by norm_num) lpNorm_nonneg),?_⟩
  intro z A B hl ha hb
  have hw: d.z.1 = curl d.u + d.z.2 := sub_eq_iff_eq_add.mp d.init
  have hh (i j) := (df_bdd (component_C1 d.uc j)
    (component_grad d.uc d.grad_bound j) (e i)).mem
  rw [duality,hw,pair_add hl.1 d.curl_top d.ztop.2,curl_eq d.uc,
    pair_sub hl.1 (hh 0 1) (hh 1 0)]
  have h1 := hc hl.1 ha.1 hb.1
  have h2 := hd' hl.1 ha.1 hb.1
  have h3 := pair_le ha.1 (tight hd.ang)
  have h4 := pair_le ha.2 (tight hd.ang)
  rw [abs_le] at *
  constructor <;> linarith
end
end
end Datum
section
variable {χ f g a b:SF} {L M N A B C ε r t T:ℝ} {p:ℝ≥0∞}
lemma Approx.pair_lim {F: ℕ → SF} (hf: Approx F f) (ha: MemLp a 1) :
    Tendsto (fun i => pair a (F i)) atTop (𝓝 (pair a f)) := by
  obtain ⟨B,h⟩ := hf.b
  refine tendsto_integral_of_dominated_convergence (F := fun n x => a x*F n x)
    (fun x => ‖a x‖*B) (fun n => (ha.integrable_mul (hf.mem n)).1)
    ((memLp_one_iff_integrable.mp ha).norm.mul_const _) ?_ ?_
  · intro n
    filter_upwards [(h n).ae] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  exact Eventually.of_forall fun x => (hf.lim x).const_mul _
def Weak2 (f:SF) (C ε:ℝ) :=
  ∀ {a:SF} {A B:ℝ}, MemLp a 1 → Bound 2 a A → 0≤B → Modulus 2 a B →
    |pair a f| ≤ C*A + ε*B
lemma zero_bnd (p:ℝ≥0∞) (h: 0≤M): Bound p (0:SF) M :=
  ⟨MemLp.zero, by simpa⟩
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma weak_z (hd: d.Energy) (hT: 0≤T) {ε:ℝ} (hε: 0<ε) :
    ∃ C, 0≤C ∧ ∀ t≤T, ∀ {a:Duo} {A B}, DL 1 a → DB 2 a A → 0≤B → DM 2 a B →
      |duality a (l.z t)| ≤ C*A + ε*B := by
  let E := Real.exp (2*d.b*T + d.strainCap T)
  have hE: 0<E := Real.exp_pos _
  obtain ⟨C,hC,hc⟩ := d.weak_init hd (div_pos hε hE)
  refine ⟨C*E,by positivity,?_⟩
  intro t ht a A B ha hA hB hm
  have hs := ((l.fst_lim t).pair_lim ha.1).add ((l.snd_lim t).pair_lim ha.2)
  refine le_of_tendsto hs.abs (Eventually.of_forall fun i => ?_)
  let N := l.φ i
  let n := d.tick N t
  have h := d.tick_bound N hT ht
  have hr: reaction (d.path N) n + strain (d.path N) n≤2*d.b*T+d.strainCap T := by
    rw [d.rate_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) d.hb)) (d.strain_bound h)
  have hi := back_bound (d.path N) le_rfl n ha.bound
  have hb := (back_bound (d.path N) (by norm_num) n hA).mono
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_right (strain_pos _ _)).trans hr)) hA.nn)
  have hj := (back_mod (d.path N) (by norm_num) n hB hm).mono
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) hB)
  change |duality a (d.Z N n)| ≤ _
  rw [d.z_run,run_dual _ ha.bound d.ztop.bound]
  refine (hc ⟨hi.1.mem,hi.2.mem⟩ hb hj).trans (le_of_eq ?_)
  change C*(E*A) + ε/E*(E*B) = _
  field_simp
lemma weak_pair (hd: d.Energy) (hT: 0≤T) {ε:ℝ} (hε: 0<ε) :
    ∃ C, 0≤C ∧ ∀ t≤T, Weak2 (l.w t) C ε ∧ Weak2 (l.Y t) C ε := by
  obtain ⟨C,hC,h⟩ := l.weak_z hd hT hε
  refine ⟨C,hC,fun t ht => ⟨?_,?_⟩⟩
  · intro a A B ha hA hB hm
    have hm': Modulus 2 (-a) B := by
      simpa using hm.smul (-1)
    have hv := h t ht (a := (a,-a)) ⟨ha,ha.neg⟩ ⟨hA,hA.neg⟩ hB ⟨hm,hm'⟩
    have hu := l.z_mem le_top d.ztop t
    change |pair a ((l.z t).1 - (l.z t).2)| ≤ _
    rw [pair_sub ha hu.1 hu.2]
    simpa [duality,pair,neg_mul,integral_neg,sub_eq_add_neg] using hv
  intro a A B ha hA hB hm
  have hv := h t ht (a := (0,a)) ⟨MemLp.zero,ha⟩ ⟨zero_bnd _ hA.nn,hA⟩ hB ⟨zero_mod _ hB,hm⟩
  simpa only [duality,pair_zero,zero_add,Y] using hv
end
end Datum.Limit
section
variable {χ f g a b:SF} {L M N A B C ε r t T:ℝ} {p:ℝ≥0∞}
lemma square_pair (hf: MemLp f 2): pair f f = lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1]
  have h: 0 ≤ ∫ x, ‖f x‖ ^ (2:ℝ≥0∞).toReal :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul_natCast h]
  norm_num [pair,sq]
lemma bound_two (hf: MemLp f ⊤) (hc: Continuous f) (hC: 0≤C)
    (h: ∀ a:SF, MemLp a 1 → MemLp a 2 → |pair a f| ≤ C*lpNorm a 2 volume) :
    Bound 2 f C := by
  let K := fun n: ℕ => Metric.closedBall (0:Plane) (n:ℝ)
  let F := fun n => (K n).indicator f
  have hm (n:ℕ) (p:ℝ≥0∞): MemLp (F n) p := by
    apply (hf.indicator measurableSet_closedBall).mono_exponent_of_measure_support_ne_top
      (s := K n) (fun _ hx => indicator_of_notMem hx _) _ le_top
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  refine bound_limit (f := F) (fun n => ?_) hc (fun x => ?_)
  · have he: pair (F n) f = pair (F n) (F n) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx: x ∈ K n <;> simp [F,hx]
    have hh := h (F n) (hm n 1) (hm n 2)
    rw [he,square_pair (hm n 2),abs_of_nonneg (sq_nonneg _)] at hh
    exact ⟨hm n _,by nlinarith⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x 0))] with n hn
    exact (indicator_of_mem (show x ∈ K n from hn) f).symm
lemma Bound.flip (hf: Bound p f M): Bound p (reflF f) M := by
  exact bound_of_en (refl_mem hf.mem).1 hf.nn
    ((eLpNorm_comp_measurePreserving hf.mem.1 (Measure.measurePreserving_neg volume)).le.trans hf.en)
lemma Modulus.flip (hf: Modulus p f M): Modulus p (reflF f) M := by
  intro z
  have he: Micro.shift z (reflF f) - reflF f = reflF (Micro.shift (-z) f - f) := by
    ext; simp [Micro.shift,reflF,add_comm]
  rw [he,← norm_neg z]
  exact (hf (-z)).flip
lemma flip_twice (f:SF): reflF (reflF f) = f := by ext; simp [reflF]
lemma op_dual (hr: 0<r) (w:Test) (ha: MemLp a 1) (hf: MemLp f ⊤) :
    pair a (op r w f) = pair (reflF (op r w (reflF a))) f := by
  rw [op,op,cv_dual (sk_i hr w.integrable) ha hf,reflect_cv,flip_twice]
lemma Weak2.op (hw: Weak2 f C ε) (hC: 0≤C) (he: 0≤ε) (hf: MemLp f ⊤)
    (hr: 0<r) (w:Test) :
    Bound 2 (Micro.op r w f) (C*mass w + ε*(r*dmass w)) := by
  apply bound_two (op_lp hr w.integrable le_top hf) (op_C1 hr _ le_top hf).continuous
    (add_nonneg (mul_nonneg hC (mass_nn _)) (mul_nonneg he (mul_nonneg hr.le (dmass_nn _))))
  intro a h1 h2
  rw [op_dual hr w h1 hf]
  have h := (tight h2).flip
  have h' := ((b1 w.integrable).op hr (by norm_num) h).flip
  exact (hw (refl_mem (op_lp hr w.integrable le_rfl (refl_mem h1))) h'
    (mul_nonneg (mul_nonneg hr.le (dmass_nn _)) lpNorm_nonneg)
    (op_mod w hr (by norm_num) h).flip).trans (le_of_eq (by ring))
lemma Weak2.mul (hw: Weak2 f C ε) (hg: Bound ⊤ g M) (hc: ContDiff ℝ 1 g)
    (hd: ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    Weak2 (g*f) (C*M+ε*L) (ε*M) := by
  intro a A B ha hA hB hm
  have hl := (norm_nonneg _).trans (hd 0)
  have he: Modulus 2 (g*a) (M*B+L*A) := by
    intro z
    have hh: Bound ⊤ (shift z g - g) (L*‖z‖) :=
      bound_unif ((hc.continuous.comp (continuous_id.add continuous_const)).sub hc.continuous)
        (fun x => lip_d hc hd x z)
    have h := ((hg.shift z).mul (hm z)).add (hh.mul hA) (by norm_num)
    have hs: shift z (g*a) - g*a =
        shift z g • (shift z a-a) + (shift z g - g) • a := by
      ext; simp only [shift,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul];ring
    rw [hs]
    exact h.mono (le_of_eq (by ring))
  have hi := hw (ha.mul hg.mem) (hg.mul hA)
    (add_nonneg (mul_nonneg hg.nn hB) (mul_nonneg hl hA.nn)) he
  rw [show pair a (g*f) = pair (g*a) f from integral_congr_ae
    (Eventually.of_forall fun x => show a x*(g x*f x) = g x*a x*f x by ring)]
  exact hi.trans (le_of_eq (by ring))
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
section
variable (hd: d.Energy)
section
include hd
lemma y_smooth2 (hr: 0<r) (a:Test) :
    UniformLp 2 (fun t => op r a (l.Y t)) := by
  intro T hT
  obtain ⟨_,hC,h⟩ := l.weak_pair hd hT zero_lt_one
  exact ⟨_,fun t ht => Weak2.op (h _ ht.2).2 hC zero_le_one (l.evolveY.bound.top t) hr a⟩
lemma w_smooth2 (hr: 0<r) (a:Test) :
    UniformLp 2 (fun t => op r a (l.w t)) := by
  intro T hT
  obtain ⟨_,hC,h⟩ := l.weak_pair hd hT zero_lt_one
  exact ⟨_,fun t ht => Weak2.op (h _ ht.2).1 hC zero_le_one (l.time_w.top t) hr a⟩
lemma flux_smooth2 (hr: 0<r) (a:Test) (i:Fin 2) :
    UniformLp 2 (fun t => op r a (component (l.u t) i*l.w t)) := by
  intro T hT
  obtain ⟨_,hC,h⟩ := l.weak_pair hd hT zero_lt_one
  have hb (t:ℝ) (ht: t≤T): Bound ⊤ (component (l.u t) i) (d.speedCap T) :=
    bound_unif (component_C1 (l.u_C1 t) i).continuous (component_bound (l.u_bound hT ht) i)
  have hn := (norm_nonneg _).trans (l.grad_u hT hT 0)
  have hh := d.speedCap_nn T
  exact ⟨_,fun t ht => Weak2.op (Weak2.mul (h _ ht.2).1 (hb t ht.2) (component_C1 (l.u_C1 _) _)
    (component_grad (l.u_C1 _) (l.grad_u hT ht.2) i)) (by positivity)
      (by positivity) (((l.field_u.comp i).mul l.field_w).bound.top _) hr a⟩
end
end
end
end Datum.Limit
section
variable {χ f g a b:SF} {L M N A B C ε r t T:ℝ} {p:ℝ≥0∞}
lemma pair_ibp {v:Plane} (hf: ContDiff ℝ 1 f) (hg: ContDiff ℝ 1 g)
    (hf2: MemLp f 2) (hg2: MemLp g 2) (hd: MemLp (df v f) 2)
    (he: MemLp (df v g) 2): pair f (df v g) = -pair (df v f) g :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f) (g := g) (v := v)
    (hd.integrable_mul hg2) (hf2.integrable_mul he) (hf2.integrable_mul hg2)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
lemma df_plus (hf: ContDiff ℝ 1 f) (hg: ContDiff ℝ 1 g) (v:Plane) :
    df v (f+g) = df v f + df v g := by
  ext x;rw [df,fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  rfl
lemma df_minus (hf: ContDiff ℝ 1 f) (hg: ContDiff ℝ 1 g) (v:Plane) :
    df v (f-g) = df v f - df v g := by
  rw [sub_eq_add_neg,df_plus (g := -g) hf hg.neg,df_neg,sub_eq_add_neg]
structure Sob (f:SF): Prop where
  c: ContDiff ℝ 1 f
  m: MemLp f 2
  d: ∀ j, MemLp (df (e j) f) 2
lemma Sob.add (hf: Sob f) (hg: Sob g): Sob (f+g) := by
  refine ⟨hf.c.add hg.c,hf.m.add hg.m,fun j => ?_⟩
  rw [df_plus hf.c hg.c]
  exact (hf.d _).add (hg.d _)
lemma Sob.sub (hf: Sob f) (hg: Sob g): Sob (f-g) := by
  refine ⟨hf.c.sub hg.c,hf.m.sub hg.m,fun j => ?_⟩
  rw [df_minus hf.c hg.c]
  exact (hf.d _).sub (hg.d _)
lemma sob_op (hf: MemLp f 2) (hr: 0<r) (a:Test): Sob (op r a f) := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  refine ⟨op_C1 hr _ hp hf,op_lp hr a.integrable hp hf,fun j => ?_⟩
  rw [op_d_fun hr a hp hf]
  exact (op_lp hr (D _ a).integrable hp hf).const_smul _
lemma df_nil (v:Plane): df v (0:SF) = 0 := by ext; simp [df]
lemma sob_zero: Sob 0 :=
  ⟨contDiff_const,MemLp.zero,fun _ => by rw [df_nil];exact MemLp.zero⟩
section
structure Ell (i:Fin 2) (f g:SF): Prop where
  u: Sob f
  s: Sob g
  d: ∀ j, Sob (df (e j) f)
  eq: lap f = df (e i) g
lemma lap_eq (f:SF): lap f = df (e 0) (df (e 0) f) + df (e 1) (df (e 1) f) := by
  ext; simp [lap,Fin.sum_univ_two]
variable {i:Fin 2}
lemma Ell.add (h: Ell i f g) (h': Ell i a b): Ell i (f+a) (g+b) := by
  refine ⟨h.u.add h'.u,h.s.add h'.s,fun j => ?_,?_⟩
  · rw [df_plus h.u.c h'.u.c]
    exact (h.d j).add (h'.d j)
  rw [df_plus h.s.c h'.s.c,←h.eq,←h'.eq]
  simp only [lap_eq,df_plus h.u.c h'.u.c,df_plus (h.d _).c (h'.d _).c]
  abel
lemma ell_zero (i:Fin 2): Ell i 0 0 :=
  ⟨sob_zero,sob_zero,by simp [df_nil,sob_zero],by simp [lap_eq,df_nil]⟩
def pole (h: IsCutoff χ) (r:ℝ) (i:Fin 2) (a:SF) :=
  streamD h r i (bandR χ r a)
lemma pole_ell (h: IsCutoff χ) (hr: 0<r) (ha: MemLp a 2) (i:Fin 2) :
    Ell i (pole h r i a) (bandR χ r a) := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  have hm := bandR_mem h hr hp ha
  refine ⟨⟨stream_C1 h hr hp hm i, (op_lp hr (D (e i) (Q h)).integrable hp hm).const_smul _,
    fun j => ?_⟩,?_,fun j => ?_,?_⟩
  · rw [pole,df_stream h hr hp hm]
    exact op_lp hr (D _ _).integrable hp hm
  · rw [bandR_op h hr]
    exact sob_op ha hr _
  · unfold pole
    rw [df_stream h hr hp hm]
    exact sob_op hm hr _
  have step (j:Fin 2): df (e j) (df (e j) (pole h r i a)) =
      df (e i) (op r (D (e j) (D (e j) (Q h))) (bandR χ r a)) := by
    rw [pole,df_stream h hr hp hm,op_d_fun hr _ hp hm,op_d_fun hr _ hp hm,
      D_comm (Q h) (e j) (e i),D_comm (D (e j) (Q h)) (e j) (e i)]
  rw [lap_eq,step,step,← df_plus (op_C1 hr _ hp hm) (op_C1 hr _ hp hm),
    ← op_add_sym hr _ _ hp hm]
  change df _ (op r (lapS (Q h)) (bandR χ r a)) = _
  rw [lap_Q,bandR_ann h hr hp ha]
end
section
variable {i:Fin 2}
lemma Ell.grad (h: Ell i f g) (hg: Bound 2 g M) (j:Fin 2): Bound 2 (df (e j) f) M := by
  have h1 (k:Fin 2) := pair_ibp h.u.c (h.d k).c h.u.m (h.u.d k) (h.u.d k) ((h.d k).d k)
  have he := congrArg (pair f) h.eq
  rw [lap_eq,pair_add h.u.m ((h.d 0).d 0) ((h.d 1).d 1),h1,h1,
    square_pair (h.u.d _),square_pair (h.u.d _),
    pair_ibp h.u.c h.s.c h.u.m h.s.m (h.u.d i) (h.s.d i)] at he
  have hb := (le_abs_self _).trans (pair_le (tight (h.u.d i)) hg)
  refine ⟨h.u.d j,?_⟩
  have hm := hg.nn
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] at * <;>
    nlinarith [sq_nonneg (lpNorm (df (e 0) f) 2 volume - M),
      sq_nonneg (lpNorm (df (e 1) f) 2 volume - M)]
lemma grad_two (hp: 1≤p) (hf: ContDiff ℝ 1 f) (h: ∀ j, Bound p (df (e j) f) M) :
    Bound p (fderiv ℝ f) (2*M) := by
  rw [two_mul]
  apply ((h 0).norm.add (h 1).norm hp).dom (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable
  intro x
  rw [Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  change ‖df y f x‖ ≤ _
  rw [df_coords,mul_comm _ ‖y‖,mul_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le _ _) (norm_nonneg _))
lemma Ell.mod (h: Ell i f g) (hg: Bound 2 g M): Modulus 2 f (2*M) :=
  bound_df (by norm_num) h.u.c (grad_two (by norm_num) h.u.c (h.grad hg))
end
lemma op_exchange (hr: 0<r) (F G:Test) (ha: MemLp a 1) :
    op r F (op r G a) = op r G (op r F a) := by
  have hi (w:Test) := sk_i hr w.integrable
  have ht (w:Test) := sk_lp hr (w.memLp ⊤ volume)
  rw [op,op,op,op,cv_assoc (hi F) (hi G) (ht G) ha,cv_comm _ (sk r ⇑G),
    ← cv_assoc (hi G) (hi F) (ht F) ha]
lemma pole_mem (h: IsCutoff χ) (hr: 0<r) (hp: 1≤p) (ha: MemLp a p) (i:Fin 2) :
    MemLp (pole h r i a) p :=
  (op_lp hr (D (e i) (Q h)).integrable hp (bandR_mem h hr hp ha)).const_smul _
lemma pole_dual (h: IsCutoff χ) (hr: 0<r) (i:Fin 2) (ha: MemLp a 1) (hf: MemLp f ⊤) :
    pair a (pole h r i f) = pair (reflF (pole h r i (reflF a))) f := by
  have hm := bandR_mem h hr le_top hf
  have hn := op_lp hr (D (e i) (Q h)).integrable le_rfl (refl_mem ha)
  rw [pole,streamD,pair_mul,op_dual hr _ ha hm,bandR_op h hr,
    op_dual hr _ (refl_mem hn) hf,flip_twice,op_exchange hr _ _ (refl_mem ha),←bandR_op h hr]
  change r⁻¹*pair (reflF (op r (D (e i) (Q h)) (bandR χ r (reflF a)))) f = _
  rw [←pair_mulL]; rfl
section
variable {σ: ℕ → ℝ} (h: IsCutoff χ) (hs: ∀ k, 0<σ k) (n:ℕ) (i:Fin 2)
def pool (h: IsCutoff χ) (σ: ℕ → ℝ) (n:ℕ) (i:Fin 2) (f:SF) :=
  ∑ k ∈ Finset.range n, pole h (σ k) i f
def comb (χ:SF) (σ: ℕ → ℝ) (n:ℕ) (f:SF) :=
  ∑ k ∈ Finset.range n, bandR χ (σ k) f
include hs in
lemma pool_ell (ha: MemLp a 2): Ell i (pool h σ n i a) (comb χ σ n a) := by
  induction n with
  | zero => simpa [pool,comb] using ell_zero i
  | succ k ih =>
    unfold pool comb
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ih.add (pole_ell h (hs k) ha i)
include hs in
lemma pool_mem (hp: 1≤p) (hf: MemLp f p): MemLp (pool h σ n i f) p := by
  induction n with
  | zero => simp [pool,MemLp.zero]
  | succ k ih =>
    unfold pool
    rw [Finset.sum_range_succ]
    exact ih.add (pole_mem h (hs k) hp hf i)
include hs in
lemma pool_cont (hf: MemLp f ⊤): Continuous (pool h σ n i f) :=
  by
  change Continuous (fun x => pool h σ n i f x)
  simp only [pool,Finset.sum_apply]
  exact continuous_finsetSum _ fun k _ =>
    (stream_C1 h (hs k) le_top (bandR_mem h (hs k) le_top hf) i).continuous
include hs in
lemma pool_dual (ha: MemLp a 1) (hf: MemLp f ⊤) :
    pair a (pool h σ n i f) = pair (reflF (pool h σ n i (reflF a))) f := by
  induction n with
  | zero => simp [pool,reflF,pair]
  | succ k ih =>
    have step (g:SF): pool h σ (k+1) i g = pool h σ k i g + pole h (σ k) i g := by
      rw [pool,Finset.sum_range_succ];rfl
    rw [step,step,pair_add ha (pool_mem h hs k i le_top hf) (pole_mem h (hs k) le_top hf i),
      ih,pole_dual h (hs k) i ha hf]
    exact (pair_addL (refl_mem (pool_mem h hs k i le_rfl (refl_mem ha)))
      (refl_mem (pole_mem h (hs k) le_rfl (refl_mem ha) i)) hf).symm
lemma pool_vec (σ: ℕ → ℝ) (f:SF) :
    ∑ k ∈ Finset.range n, bs h (σ k) f =
      vectorize (-(pool h σ n 1 f)) (pool h σ n 0 f) := by
  ext x
  simp only [bs,vectorize,pool,pole,Finset.sum_apply,Pi.neg_apply,neg_smul,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_smul]
def high (j k:ℕ) := scale (j+k+1)
lemma high_pos (j k:ℕ): 0<high j k := scale_pos _
include h in
lemma comb_high (j:ℕ) (hp: 1≤p) (ha: MemLp a p) :
    comb χ (high j) n a = lowR χ (scale (j+n)) a - lowR χ (scale j) a := by
  induction n with
  | zero => simp [comb]
  | succ k ih =>
    unfold comb at *
    rw [Finset.sum_range_succ,ih,bandR_diff h (high_pos j k) hp ha,high,scale_half]
    abel
include h in
lemma comb_low (hp: 1≤p) (ha: MemLp a p) :
    comb χ tiny n a = lowR χ (tiny 0) a - lowR χ (tiny n) a := by
  induction n with
  | zero => simp [comb]
  | succ k ih =>
    unfold comb at *
    rw [Finset.sum_range_succ,ih,bandR_diff h (tiny_pos k) hp ha,tiny_succ]
    abel
lemma diff_low_bound {s:ℝ} (hr: 0<r) (ht: 0<s) (ha: Bound 2 a M) :
    Bound 2 (lowR χ r a - lowR χ s a) (2*freqMass h*M) := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  rw [lowR_op h hr,lowR_op h ht,mul_assoc,two_mul]
  exact ((b1 (KS (cutT h)).integrable).op hr hp ha).sub
    ((b1 (KS (cutT h)).integrable).op ht hp ha) hp
lemma high_pole (j:ℕ) (ha: Bound 2 a M) :
    Bound 2 (pool h (high j) n i a) (tiny j*(bC h*M)) := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  have step (k:ℕ): Bound 2 (pole h (high j k) i a) (tiny (j+k+1)*(bC h*M)) := by
    have hh := high_pos j k
    have hb := (b1 (KS (shellT h)).integrable).op hh hp ha
    rw [←bandR_op h hh] at hb
    have hd := ((b1 (D (e i) (Q h)).integrable).op hh hp hb).smul (high j k)⁻¹
    rw [abs_of_pos (inv_pos.mpr hh)] at hd
    apply hd.mono
    rw [bC,mul_assoc (bsMass h)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hh).le
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (shell_nn h) ha.nn)
    unfold bsMass
    fin_cases i
    · exact le_add_of_nonneg_left (mass_nn _)
    · exact le_add_of_nonneg_right (mass_nn _)
  apply (Bound.sum (s := Finset.range n) hp (fun k _ => step k)).mono
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (bC_nn h) ha.nn)
  suffices ∑ k ∈ Finset.range n, tiny (j+k+1) = tiny j - tiny (j+n) from
    this.le.trans (sub_le_self _ (tiny_pos _).le)
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,←Nat.add_assoc,tiny_succ]
    ring
end
def highCost (h: IsCutoff χ) (j:ℕ) (C ε:ℝ) := C*(tiny j*bC h) + ε*(4*freqMass h)
lemma high_dual (h: IsCutoff χ) (j n:ℕ) (i:Fin 2) (hf: MemLp f ⊤)
    (hw: Weak2 f C ε) (hC: 0≤C) (he: 0≤ε) :
    Bound 2 (pool h (high j) n i f) (highCost h j C ε) := by
  have hb := bC_nn h
  have hm := freqMass_nn h
  have ht := tiny_pos j
  apply bound_two (pool_mem h (high_pos j) n i le_top hf)
    (pool_cont h (high_pos j) n i hf) (by unfold highCost;positivity)
  intro a h1 h2
  rw [pool_dual h (high_pos j) n i h1 hf]
  have hh := (tight h2).flip
  have hg := diff_low_bound h (scale_pos (j+n)) (scale_pos j) hh
  rw [←comb_high h n j (by norm_num) hh.mem] at hg
  exact (hw (refl_mem (pool_mem h (high_pos j) n i le_rfl (refl_mem h1)))
    (high_pole h n i j hh).flip (mul_nonneg (by norm_num) hg.nn)
    ((pool_ell h (high_pos j) n i hh.mem).mod hg).flip).trans (le_of_eq (by unfold highCost;ring))
lemma high_vec (h: IsCutoff χ) (j n:ℕ) (hf: MemLp f ⊤)
    (hw: Weak2 f C ε) (hC: 0≤C) (he: 0≤ε) :
    Bound 2 (∑ k ∈ Finset.range n, bs h (high j k) f) (2*highCost h j C ε) := by
  rw [pool_vec h n,two_mul]
  exact (high_dual h j n 1 hf hw hC he).neg.vec (high_dual h j n 0 hf hw hC he) (by norm_num)
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma high_u (t:ℝ) (j n:ℕ) :
    ∑ k ∈ Finset.range n, bs d.cut (high j k) (l.w t) =
      S d.χ (j+n) (l.u t) - S d.χ j (l.u t) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hm := l.field_u.bound.top t
    rw [Finset.sum_range_succ,ih,← l.u_curl t,
      inverse_band d.cut (high_pos j k) hm (l.u_C1 t)
        (l.grad_u (le_max_left 0 t) (le_max_right 0 t)) (l.u_sol t)]
    change _ + block d.χ (l.u t) (j+k+1) = _
    rw [block_step d.cut hm]
    abel
lemma high_u_bound {ε C:ℝ} (hC: 0≤C) (he: 0≤ε)
    (hw: Weak2 (l.w t) C ε) (j:ℕ) :
    Bound 2 (remainder d.χ j (l.u t)) (2*highCost d.cut j C ε) := by
  have hu := l.field_u.bound.top t
  have hc := (l.u_C1 t).continuous
  have h (n:ℕ) := high_vec d.cut j n (l.field_w.bound.top t) hw hC he
  simp_rw [l.high_u] at h
  have hs: Continuous (S d.χ j (l.u t)) := by
    rw [S_op d.cut];exact (op_C1 (scale_pos _) _ le_top hu).continuous
  apply bound_limit h (hc.sub hs)
  intro x
  simp_rw [Nat.add_comm j, Pi.sub_apply]
  exact ((low_limit d.cut hc ((tight hu).at_of_cont hc) x).comp
    (tendsto_add_atTop_nat j)).sub tendsto_const_nhds
lemma tail_two (hd: d.Energy) (hT: 0≤T) {ε:ℝ} (he: 0<ε) :
    ∃ j, ∀ t ∈ Icc 0 T, Bound 2 (remainder d.χ j (l.u t)) ε := by
  have hm := freqMass_nn d.cut
  let δ := ε/(2*(4*freqMass d.cut+1))
  have hδ: 0<δ := by unfold δ;positivity
  obtain ⟨C,hC,h⟩ := l.weak_pair hd hT hδ
  obtain ⟨j,hj⟩ := (((tiny_sum.tendsto_atTop_zero.mul_const (bC d.cut)).const_mul C).eventually
    (gt_mem_nhds (show C*(0*bC d.cut)<δ by simpa using hδ))).exists
  refine ⟨j,fun t ht => (l.high_u_bound hC hδ.le (h t ht.2).1 j).mono ?_⟩
  have heq: δ*(2*(4*freqMass d.cut+1)) = ε := div_mul_cancel₀ ε (by positivity)
  unfold highCost
  change C*(tiny j*bC d.cut)<δ at hj
  linarith
end
end Datum.Limit
section
variable {χ f g a b:SF} {L M N A B C ε r t T:ℝ} {p:ℝ≥0∞}
section
variable {F G:Rotation} {s:ℝ}
lemma product_int (hf: Continuous (joint F)) (hg: Continuous (joint G))
    (hF: UniformLp 2 F) (hG: UniformLp 2 G) (hs: 0≤s) (ht: 0≤t) :
    Integrable (Function.uncurry (fun v x => F v x*G v x))
      ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨A,ha⟩ := hF t ht
  obtain ⟨B,hb⟩ := hG t ht
  have h: Continuous (Function.uncurry (fun v x => F v x*G v x)) := hf.mul hg
  rw [integrable_prod_iff h.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv' := hs.trans hv.1.le
    exact (hF.mem hv').integrable_mul (hG.mem hv')
  · refine (integrableOn_const (s := Ioc s t) (C := A*B) (by simp)).mono'
      h.norm.aestronglyMeasurable.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv': v ∈ Icc 0 t := ⟨hs.trans hv.1.le,hv.2⟩
    simp only [Function.uncurry_apply_pair,norm_mul,Real.norm_eq_abs]
    exact pair_le (ha v hv').norm (hb v hv').norm
lemma pair_swap (hf: Continuous (joint F)) (hg: Continuous (joint G))
    (hF: UniformLp 2 F) (hG: UniformLp 2 G) (hs: 0≤s) (hst: s≤t) :
    ∫ x, ∫ v in s..t, F v x*G v x = ∫ v in s..t, pair (F v) (G v) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  exact (integral_integral_swap (product_int hf hg hF hG hs (hs.trans hst))).symm
end
lemma flip_df (hf: ContDiff ℝ 1 f) (v:Plane) :
    df v (reflF f) = -(reflF (df v f)) := by
  ext x
  have h := ((hf.differentiable one_ne_zero (-x)).hasFDerivAt.comp x
    (hasFDerivAt_id x).neg)
  change fderiv ℝ (fun y => f (-y)) x v = - fderiv ℝ f (-x) v
  rw [show (fun y => f (-y)) = f ∘ Neg.neg from rfl,h.fderiv]
  simp
lemma Sob.flip (hf: Sob f): Sob (reflF f) := by
  refine ⟨hf.c.comp contDiff_id.neg,refl_mem hf.m,fun j => ?_⟩
  rw [flip_df hf.c]
  exact (refl_mem (hf.d j)).neg
lemma Sob.ibp (hf: Sob f) (hg: Sob g) (j:Fin 2) :
    pair f (df (e j) g) = -pair (df (e j) f) g :=
  pair_ibp hf.c hg.c hf.m hg.m (hf.d _) (hg.d _)
lemma Sob.smul (hf: Sob f) (c:ℝ): Sob (c • f) := by
  refine ⟨contDiff_const.smul hf.c,hf.m.const_smul c,fun j => ?_⟩
  rw [df_smul hf.c]
  exact (hf.d j).const_smul c
section
variable {F:Rotation}
def SmoothTwo (F:Rotation) :=
  ∀ r:ℝ, 0<r → ∀ a:Test, UniformLp 2 (fun t => op r a (F t))
lemma SmoothTwo.dx (h: SmoothTwo F) (hb: TimeBound F) (hr: 0<r) (a:Test) (v:Plane) :
    UniformLp 2 (fun t => df v (op r a (F t))) := by
  simp_rw [op_d_fun hr a le_top (hb.top _)]
  exact (h _ hr _).smul _
lemma SmoothTwo.ddx (h: SmoothTwo F) (hb: TimeBound F) (hr: 0<r) (a:Test) (v z:Plane) :
    UniformLp 2 (fun t => df z (df v (op r a (F t)))) := by
  simp_rw [op_d_fun hr a le_top (hb.top _),df_smul (op_C1 hr _ le_top (hb.top _))]
  exact (h.dx hb hr _ _).smul _
lemma SmoothTwo.sob (h: SmoothTwo F) (hb: TimeBound F) (hr: 0<r) (a:Test) (ht: 0≤t) :
    Sob (op r a (F t)) :=
  ⟨op_C1 hr _ le_top (hb.top t), (h _ hr a).mem ht,fun _ => (h.dx hb hr a _).mem ht⟩
lemma SmoothTwo.dsob (h: SmoothTwo F) (hb: TimeBound F) (hr: 0<r) (a:Test)
    (ht: 0≤t) (v:Plane): Sob (df v (op r a (F t))) := by
  rw [op_d_fun hr a le_top (hb.top t)]
  exact (h.sob hb hr _ ht).smul r
lemma SmoothTwo.lapl (h: SmoothTwo F) (hb: TimeBound F) (hr: 0<r) (a:Test) :
    UniformLp 2 (fun t => lap (op r a (F t))) := by
  simp_rw [lap_eq]
  exact (h.ddx hb hr _ _ _).add (h.ddx hb hr _ _ _) (by norm_num)
end
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma smooth_y (hd: d.Energy): SmoothTwo l.Y := fun _ => l.y_smooth2 hd
lemma smooth_flux (hd: d.Energy) (i:Fin 2) :
    SmoothTwo (fun t => component (l.u t) i*l.w t) :=
  fun _ hr a => l.flux_smooth2 hd hr a i
def drift (r:ℝ) (a:Test) (i:Fin 2) (t:ℝ) :=
  d.κ • df (e i) (op r a (l.Y t)) + op r a (component (l.u t) i*l.w t)
lemma drift_sob (hd: d.Energy) (hr: 0<r) (a:Test) (ht: 0≤t) (i:Fin 2) :
    Sob (l.drift r a i t) :=
  (((l.smooth_y hd).dsob l.evolveY.bound hr a ht _).smul d.κ).add
    ((l.smooth_flux hd i).sob ((l.field_u.comp i).mul l.field_w).bound hr a ht)
lemma drift_lp (hd: d.Energy) (hr: 0<r) (a:Test) (i:Fin 2) :
    UniformLp 2 (l.drift r a i) :=
  (((l.smooth_y hd).dx l.evolveY.bound hr a _).smul d.κ).add
    (l.flux_smooth2 hd hr a i) (by norm_num)
lemma drift_eq (hd: d.Energy) (hr: 0<r) (a:Test) (ht: 0≤t) :
    l.swirl r a t = -(df (e 0) (l.drift r a 0 t) + df (e 1) (l.drift r a 1 t)) := by
  have he (i): df (e i) (l.drift r a i t) =
      d.κ • df (e i) (df (e i) (op r a (l.Y t))) +
      df (e i) (op r a (component (l.u t) i*l.w t)) := by
    have hc := ((l.smooth_y hd).dsob l.evolveY.bound hr a ht (e i)).c
    rw [drift,df_plus ((Sob.smul ((l.smooth_y hd).dsob l.evolveY.bound hr a ht (e i)) d.κ).c)
      (op_C1 hr _ le_top (((l.field_u.comp i).mul l.field_w).bound.top t)),df_smul hc]
  rw [l.swirl_eq hr,lap_eq,he,he,neg_smul,smul_add]
  funext x
  simp only [convDiv,Fin.sum_univ_two,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
  abel
lemma swirl_two (hd: d.Energy) (hr: 0<r) (a:Test) :
    UniformLp 2 (l.swirl r a) := by
  have hm (i) := (l.smooth_flux hd i).dx ((l.field_u.comp i).mul l.field_w).bound hr a (e i)
  have h: ∀ t, convDiv r a (l.u t) (l.w t) =
      df (e 0) (op r a (component (l.u t) 0*l.w t)) +
      df (e 1) (op r a (component (l.u t) 1*l.w t)) :=
    fun t => funext fun x => Fin.sum_univ_two _
  change UniformLp 2 (fun t => l.swirl r a t)
  simp_rw [l.swirl_eq hr,h]
  exact (((l.smooth_y hd).lapl l.evolveY.bound hr a).smul _).sub
    ((hm 0).add (hm 1) (by norm_num)) (by norm_num)
lemma drift_pair (hd: d.Energy) (hr: 0<r) (a:Test) (ht: 0≤t)
    {f:SF} (hf: Sob f) :
    pair f (l.swirl r a t) = pair (df (e 0) f) (l.drift r a 0 t) +
      pair (df (e 1) f) (l.drift r a 1 t) := by
  have hm := l.drift_sob hd hr a ht
  rw [l.drift_eq hd hr a ht,←neg_one_smul ℝ,pair_mul,pair_add hf.m ((hm 0).d 0) ((hm 1).d 1),
    hf.ibp (hm 0),hf.ibp (hm 1)]
  ring
lemma swirl_int (hd: d.Energy) (hr: 0<r) (a:Test) {s:ℝ} (hs: 0≤s)
    (hst: s≤t) {f:SF} (hf: Sob f) :
    pair f (op r a (l.w t - l.w s)) = ∫ v in s..t, pair f (l.swirl r a v) := by
  have he: op r a (l.w t - l.w s) = fun x => ∫ v in s..t, l.swirl r a v x := by
    rw [←sub_sub_sub_cancel_right (l.w t) (l.w s) (curl d.u)]
    change op r a (l.delta t - l.delta s) = _
    rw [op_sub hr _ le_top (l.delta_top _) (l.delta_top _),
      l.swirl_law hr a (hs.trans hst),l.swirl_law hr a hs]
    funext x
    have hi := joint_time (l.swirl_cont hr a) x
    exact intervalIntegral.integral_interval_sub_left
      (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)
  have hF: UniformLp 2 (fun _ => f) := fun _ _ => ⟨_,fun _ _ => tight hf.m⟩
  rw [he,pair]
  simp_rw [←intervalIntegral.integral_const_mul]
  exact pair_swap (hf.c.continuous.comp continuous_snd) (l.swirl_cont hr a)
    hF (l.swirl_two hd hr a) hs hst
lemma swirl_est (hd: d.Energy) (hr: 0<r) (a:Test) (hT: 0≤T) :
    ∃ B, 0≤B ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, s≤t → ∀ {f:SF} {M:ℝ},
      Sob f → (∀ i, Bound 2 (df (e i) f) M) →
      |pair f (op r a (l.w t - l.w s))| ≤ M*B * |t-s| := by
  obtain ⟨A,ha⟩ := l.drift_lp hd hr a 0 T hT
  obtain ⟨B,hb⟩ := l.drift_lp hd hr a 1 T hT
  refine ⟨A+B,add_nonneg (ha T ⟨hT,le_rfl⟩).nn (hb T ⟨hT,le_rfl⟩).nn,
    fun t ht s hs hst f M hf hm => ?_⟩
  rw [l.swirl_int hd hr a hs.1 hst hf,←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [uIoc_of_le hst] at hv
  have h: v ∈ Icc 0 T := ⟨hs.1.trans hv.1.le,hv.2.trans ht.2⟩
  rw [Real.norm_eq_abs,l.drift_pair hd hr a h.1 hf,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (pair_le (hm 0) (ha v h)) (pair_le (hm 1) (hb v h)))
end
end Datum.Limit
section
variable {χ f g a b:SF} {L M N A B C ε r t T:ℝ} {p:ℝ≥0∞}
lemma pool_fix (h: IsCutoff χ) (hf: MemLp f ⊤) (n:ℕ) (i:Fin 2) :
    pool h tiny n i (S χ 1 f) = pool h tiny n i f := by
  have he (k:ℕ): lowR χ (tiny k) (S χ 1 f) = lowR χ (tiny k) f := by
    rw [←S_tiny h hf (by decide: 0<1) k]
    let a := dilT (tiny_pos k) (cutT h) (cut_compact h)
    change applyMultiplier a (applyMultiplier (lowT h 1) f) =
      applyMultiplier (lowT h 1) (applyMultiplier a f)
    simp_rw [apply_cv,kernel_schwartz]
    exact cv_inter le_top hf _ _
  have hb (k:ℕ): bandR χ (tiny k) (S χ 1 f) = bandR χ (tiny k) f := by
    rw [bandR_diff h (tiny_pos _) le_top (top_S h hf _),bandR_diff h (tiny_pos _) le_top hf,
      ←tiny_succ,he,he]
  simp only [pool,pole,hb]
lemma low_vanish {u:VF} (h: IsCutoff χ) (hu: MemLp u ⊤) (hp: 1≤p)
    (ht: p ≠ ⊤) (hf: MemLp u p) (x:Plane) :
    Tendsto (fun n => lowR χ (tiny n) u x) atTop (𝓝 0) := by
  have he (i:Fin 2) (n:ℕ) :
      lowR χ (tiny n) (component u i) = component (lowR χ (tiny n) u) i := by
    simp only [lowR,apply_cv]
    exact cv_map (K_memLp (dilT (tiny_pos n) (cutT h) (cut_compact h)) 1) hu (EuclideanSpace.proj i)
  have hm (i) := low_decay h hp ht (component_mem hf i) x
  simp_rw [he] at hm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun _ => plane_norm _)
  simpa [component] using (hm 0).norm.add (hm 1).norm
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma part_cost (hd: d.Energy) (hT: 0≤T) :
    ∃ B, 0≤B ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, s≤t → ∀ n,
      Bound 2 (partBS d.cut n (l.w t - l.w s)) (B*|t-s|) := by
  obtain ⟨B,hB,h⟩ := l.swirl_est hd (scale_pos 1) (KS (cutT d.cut)) hT
  have hm := freqMass_nn d.cut
  let C := 2*freqMass d.cut*B
  refine ⟨C+C,by unfold C;positivity,fun t ht s hs hst n => ?_⟩
  have hw := (l.time_w.top t).sub (l.time_w.top s)
  have hx (i:Fin 2): Bound 2 (pool d.cut tiny n i (l.w t-l.w s)) (C*|t-s|) := by
    apply bound_two (pool_mem d.cut tiny_pos n i le_top hw) (pool_cont d.cut tiny_pos n i hw)
      (by unfold C;positivity)
    intro a h1 h2
    rw [← pool_fix d.cut hw,pool_dual d.cut tiny_pos n i h1 (top_S d.cut hw _),S_op d.cut]
    have ht' := (tight h2).flip
    have hg := diff_low_bound d.cut (tiny_pos 0) (tiny_pos n) ht'
    rw [←comb_low d.cut n (by norm_num) ht'.mem] at hg
    have hh := pool_ell d.cut tiny_pos n i ht'.mem
    have hb (j): Bound 2 (df (e j) (reflF (pool d.cut tiny n i (reflF a))))
        (2*freqMass d.cut*lpNorm a 2 volume) := by
      rw [flip_df hh.u.c]
      exact (hh.grad hg j).flip.neg
    exact (h _ ht _ hs hst hh.u.flip hb).trans (le_of_eq (by unfold C;ring))
  rw [partBS,pool_vec,add_mul]
  exact (hx 1).neg.vec (hx 0) (by norm_num)
lemma u_decay (hd: d.Energy) (ht: 0≤t) (x:Plane) :
    Tendsto (fun n => lowR d.χ (tiny n) (l.u t) x) atTop (𝓝 0) := by
  have hn: d.q<d.q + 2 := ENNReal.lt_add_right d.fin (by norm_num)
  have he: 2≤d.q + 2 := le_add_self
  have h := l.u_lp d.hq.le hn (d.zl.up d.ztop d.hq.le hn.le)
    (Mem_up hd.vel d.utop (by norm_num) he) (l.flux_p d.hq.le d.zl)
  exact low_vanish d.cut (l.u_time.top t) (d.hq.le.trans hn.le)
    (ENNReal.add_ne_top.mpr ⟨d.fin,by norm_num⟩) (h.1.mem ht) x
lemma part_eq (t:ℝ) (N:ℕ) :
    partBS d.cut N (l.w t) = S d.χ 0 (l.u t) - lowR d.χ (tiny N) (l.u t) := by
  induction N with
  | zero =>
    have h: tiny 0 = scale 0 := by simp [tiny,scale]
    simp only [partBS,Finset.range_zero,Finset.sum_empty,h]
    exact (sub_self _).symm
  | succ N ih =>
    rw [partBS,Finset.sum_range_succ, ← partBS,ih,←l.u_curl t,
      inverse_band d.cut (tiny_pos N) (l.u_time.top t) (l.u_C1 t) (l.grad_u (le_max_left 0 t) (le_max_right 0 t)) (l.u_sol t),tiny_succ]
    have he: dil (tiny N) (shell d.χ) =
        dil (tiny N) d.χ - dil (tiny N/2) d.χ := by
      ext ξ
      simp only [dil,shell,Pi.sub_apply,smul_smul]
      rw [inv_div,div_eq_mul_inv]
    have hh := apply_sub_symbol le_top (l.u_time.top t) (dilT (tiny_pos N) (cutT d.cut) (cut_compact d.cut))
      (dilT (half_pos (tiny_pos N)) (cutT d.cut) (cut_compact d.cut))
    rw [he]
    change _ + applyMultiplier (dil (tiny N) d.χ - dil (tiny N/2) d.χ) (l.u t) = _
    exact (congrArg (_ + ·) hh).trans (sub_add_sub_cancel _ _ _)

lemma base_lip (hd: d.Energy): LipTime 2 (fun t => S d.χ 0 (l.u t)) := by
  intro T hT
  obtain ⟨B,_,hb⟩ := l.part_cost hd hT
  refine ⟨B,fun t ht s hs => ?_⟩
  wlog h: s≤t generalizing t s
  · have hh := (this s hs t ht (le_of_not_ge h)).smul (-1)
    simpa only [neg_one_smul,neg_sub,abs_neg,abs_one,one_mul,abs_sub_comm s t] using hh
  have hc (t): Continuous (S d.χ 0 (l.u t)) :=
    (lowR_C1 d.cut (scale_pos _) (l.u_time.top t)).continuous
  apply bound_limit (hb _ ht _ hs h) ((hc t).sub (hc s))
  intro x
  simp_rw [partBS_sub d.cut _ (l.time_w.top t) (l.time_w.top s),l.part_eq,Pi.sub_apply]
  simpa only [sub_zero] using ((l.u_decay hd ht.1 x).const_sub (S d.χ 0 (l.u t) x)).sub
    ((l.u_decay hd hs.1 x).const_sub (S d.χ 0 (l.u s) x))
lemma band_lip (hd: d.Energy) (hr: 0<r) :
    LipTime 2 (fun t => bandR d.χ r (l.w t)) := by
  apply lip_of_law (by norm_num) (l.swirl_cont hr (KS (shellT d.cut)))
    (l.swirl_two hd hr _)
  intro x t ht
  have he := congrFun (l.swirl_law hr (KS (shellT d.cut)) ht) x
  have hw: l.w 0 = curl d.u := sub_eq_zero.mp l.delta_zero
  rw [delta,op_sub hr _ le_top (l.time_w.top _) d.curl_top] at he
  rw [bandR_op d.cut hr,bandR_op d.cut hr,hw]
  exact he
lemma bs_lip (hd: d.Energy) (hr: 0<r) :
    LipTime 2 (fun t => bs d.cut r (l.w t)) := by
  intro T hT
  obtain ⟨B,hb⟩ := l.band_lip hd hr T hT
  refine ⟨r⁻¹*(bsMass d.cut*B),fun t ht s hs => ?_⟩
  rw [←bs_sub d.cut hr le_top (l.time_w.top t) (l.time_w.top s),mul_assoc,mul_assoc]
  apply bs_lp d.cut hr (by norm_num)
  have h := hb t ht s hs
  simp only [bandR_op d.cut hr,op_sub hr _ le_top (l.time_w.top t) (l.time_w.top s)] at h ⊢
  exact h
lemma low_lip (hd: d.Energy) (j:ℕ): LipTime 2 (fun t => S d.χ j (l.u t)) := by
  induction j with
  | zero => exact l.base_lip hd
  | succ j ih =>
    have h (t): S d.χ (j+1) (l.u t) = S d.χ j (l.u t) + bs d.cut (scale (j+1)) (l.w t) := by
      have he := l.high_u t j 1
      rw [Finset.sum_range_one] at he
      rw [show bs d.cut (scale (j+1)) (l.w t) = _ from he,add_sub_cancel]
    intro T hT
    obtain ⟨A,ha⟩ := ih T hT
    obtain ⟨B,hb⟩ := l.bs_lip hd (scale_pos (j+1)) T hT
    refine ⟨A+B,fun t ht s hs => ?_⟩
    dsimp only
    rw [h,h,add_sub_add_comm,add_mul]
    exact (ha t ht s hs).add (hb t ht s hs) (by norm_num)
end
end Datum.Limit
section
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q:ℝ≥0∞}
section
variable {f g: ℝ → Plane → E} {T M A B:ℝ}
omit [NormedSpace ℝ E] in
lemma nice_lip (hl: LipTime 2 f) (hf: MemLp (f 0) 2): Nice 2 f := by
  refine ⟨fun T hT => ?_,hl.strong⟩
  obtain ⟨B,h⟩ := hl T hT
  refine ⟨|B| * T + lpNorm (f 0) 2 volume,fun t ht => ?_⟩
  have hh := ((h t ht 0 ⟨le_rfl,hT⟩).add (tight hf) (by norm_num))
  rw [sub_add_cancel,sub_zero,abs_of_nonneg ht.1] at hh
  exact hh.mono (add_le_add_left (mul_le_mul (le_abs_self B) ht.2 ht.1 (abs_nonneg B)) _)
omit [NormedSpace ℝ E] in
lemma nice_approx {F: ℕ → ℝ → Plane → E} (h: ∀ j, Nice 2 (F j))
    (ha: ∀ T, 0≤T → ∀ ε:ℝ, 0<ε → ∃ j, ∀ t ∈ Icc 0 T, Bound 2 (f t - F j t) ε) :
    Nice 2 f := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  constructor
  · intro T hT
    obtain ⟨j,hj⟩ := ha T hT 1 zero_lt_one
    obtain ⟨B,hb⟩ := (h j).u T hT
    refine ⟨1+B,fun t ht => ?_⟩
    simpa only [sub_add_cancel] using (hj t ht).add (hb t ht) hp
  intro t ht
  rw [ENNReal.tendsto_nhds_zero]
  intro ε he
  obtain ⟨r,_,hr,hε⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  have hr': 0<r/3 := div_pos (ENNReal.ofReal_pos.mp hr) (by norm_num)
  obtain ⟨j,hj⟩ := ha (t+1) (by linarith) _ hr'
  filter_upwards [soon_le (lt_add_one t),
    ENNReal.tendsto_nhds_zero.mp ((h j).c t ht) _ (ENNReal.ofReal_pos.mpr hr')] with s hs hst
  have he' := bound_of_en (((h j).u.mem hs.1).sub ((h j).u.mem ht)).1 hr'.le hst
  have hh := (((hj s hs).add he' hp).sub (hj t ⟨ht,(lt_add_one t).le⟩) hp)
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hh
  exact hh.en.trans ((ENNReal.ofReal_le_ofReal (show r/3+r/3+r/3≤r by linarith)).trans hε.le)
end
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
theorem velocity_two (hd: d.Energy): Nice 2 l.u := by
  refine nice_approx (F := fun j t => S d.χ j (l.u t))
    (fun j => nice_lip (l.low_lip hd j) ?_) (fun _ hT _ he => l.tail_two hd hT he)
  rw [l.u_zero,S_op d.cut]
  exact op_lp (scale_pos _) (KS (cutT d.cut)).integrable (by norm_num) hd.vel
end
end Datum.Limit
section
variable {F G R V:Rotation} {H K': Fin 2 → Rotation} {k t s T M:ℝ} {χ:SF}
def gdir (F:Rotation) (i:Fin 2): Rotation := fun t => df (e i) (F t)
def divergence (H: Fin 2 → Rotation) (t:ℝ) := df (e 0) (H 0 t) + df (e 1) (H 1 t)
def sq (f:SF) := lpNorm f 2 volume ^ 2
def action (F:Rotation) (t:ℝ) := ∫ s in (0:ℝ)..t, sq (F s)
lemma sq_nn (f:SF): 0≤sq f := sq_nonneg _
lemma action_nn (F:Rotation) (ht: 0≤t): 0≤action F t :=
  intervalIntegral.integral_nonneg ht (fun _ _ => sq_nn _)
lemma Nice.sq_int (h: Nice 2 F) (ht: 0≤t) :
    IntervalIntegrable (fun s => sq (F s)) volume 0 t :=
  int_seg ((h.size (by norm_num)).pow 2) le_rfl ht
structure Parabolic (k:ℝ) (F R:Rotation) (H: Fin 2 → Rotation): Prop where
  cf: Continuous (joint F)
  cr: Continuous (joint R)
  m: UniformLp 2 F
  u: UniformLp 2 R
  gr: ∀ i, Nice 2 (gdir F i)
  flux: ∀ i, Nice 2 (H i)
  sb: ∀ t≥0, Sob (F t)
  sd: ∀ t≥0, ∀ i, Sob (gdir F i t)
  sh: ∀ t≥0, ∀ i, Sob (H i t)
  law: ∀ x t, 0<t → HasDerivAt (fun s => F s x) (R t x) t
  eq: ∀ t≥0, R t = k • lap (F t) - divergence H t
lemma Parabolic.sub (h: Parabolic k F R H) (g: Parabolic k G V K') :
    Parabolic k (fun t => F t-G t) (fun t => R t-V t) (fun i t => H i t-K' i t) := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  have hs (i:Fin 2) (t:ℝ) (ht: 0≤t): df (e i) (F t-G t) = gdir F i t - gdir G i t :=
    df_minus (h.sb t ht).c (g.sb t ht).c _
  refine ⟨h.cf.sub g.cf,h.cr.sub g.cr,h.m.sub g.m hp,h.u.sub g.u hp,?_,
    fun i => (h.flux i).sub (g.flux i) hp,fun t ht => (h.sb t ht).sub (g.sb t ht),?_,
    fun t ht i => (h.sh t ht i).sub (g.sh t ht i),
    fun x t ht => (h.law x t ht).sub (g.law x t ht),?_⟩
  · intro i
    have hh := (h.gr i).sub (g.gr i) hp
    refine ⟨fun T hT => ?_,fun t ht => ?_⟩
    · obtain ⟨B,hB⟩ := hh.u T hT
      exact ⟨B,fun t ht => by unfold gdir;rw [hs i t ht.1];exact hB t ht⟩
    refine (hh.c t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    simp only [gdir,hs i s hs',hs i t ht]
  · intro t ht i
    unfold gdir
    rw [hs i t ht]
    exact (h.sd t ht i).sub (g.sd t ht i)
  intro t ht
  have he (i) := df_minus (h.sd t ht i).c (g.sd t ht i).c (e i)
  have hf (i) := df_minus (h.sh t ht i).c (g.sh t ht i).c (e i)
  simp only [h.eq t ht,g.eq t ht,lap_eq,divergence,hs _ t ht,he,hf,smul_add,smul_sub]
  unfold gdir
  abel
lemma Parabolic.ftc (h: Parabolic k F R H) (ht: 0≤t) :
    sq (F t) - sq (F 0) = 2 * ∫ s in (0:ℝ)..t, pair (F s) (R s) := by
  have he (x:Plane) :
      F t x*F t x - F 0 x*F 0 x = 2 * ∫ s in (0:ℝ)..t, F s x*R s x := by
    have hf := joint_time h.cf x
    have hr := joint_time h.cr x
    rw [← intervalIntegral.integral_const_mul]
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hf.mul hf).continuousOn ?_
      ((continuous_const.mul (hf.mul hr)).intervalIntegrable _ _)
    intro s hs
    have hd := h.law x s hs.1
    have Hs := hd.mul hd
    rw [show 2*(F s x*R s x) = R s x*F s x + F s x*R s x by ring]
    exact Hs
  rw [←pair_swap h.cf h.cr h.m h.u le_rfl ht,←integral_const_mul]
  simp_rw [←he]
  have ht' := h.m.mem ht
  have h0 := h.m.mem (le_refl 0)
  change _ = ∫ a, (F t*F t) a - (F 0*F 0) a
  rw [integral_sub (ht'.integrable_mul ht') (h0.integrable_mul h0)]
  exact (congrArg₂ (· - ·) (square_pair ht') (square_pair h0)).symm
lemma Parabolic.ibp (h: Parabolic k F R H) (ht: 0≤t) :
    pair (F t) (R t) = -k*(sq (gdir F 0 t) + sq (gdir F 1 t)) +
      (pair (gdir F 0 t) (H 0 t) + pair (gdir F 1 t) (H 1 t)) := by
  have hf := h.sb t ht
  have h0 := h.sd t ht 0
  have h1 := h.sd t ht 1
  have hu := h.sh t ht 0
  have hv := h.sh t ht 1
  rw [h.eq t ht,lap_eq,divergence]
  change pair (F t) (k • (df (e 0) (gdir F 0 t) + df (e 1) (gdir F 1 t)) - _) = _
  rw [pair_sub hf.m (((h0.d 0).add (h1.d 1)).const_smul k) ((hu.d 0).add (hv.d 1)),
    pair_mul,pair_add hf.m (h0.d 0) (h1.d 1),pair_add hf.m (hu.d 0) (hv.d 1),
    hf.ibp h0,hf.ibp h1,hf.ibp hu,hf.ibp hv]
  unfold gdir sq
  rw [square_pair (hf.d 0),square_pair (hf.d 1)]
  ring
lemma young_pair {f g:SF} (hf: MemLp f 2) (hg: MemLp g 2) (hk: 0<k) :
    2*k*pair f g≤k^2*sq f + sq g := by
  have he := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (pair_le (tight hf) (tight hg))) hk.le
  unfold sq
  nlinarith [sq_nonneg (k*lpNorm f 2 volume - lpNorm g 2 volume)]
lemma Parabolic.bound (h: Parabolic k F R H) (hk: 0<k) (ht: 0≤t) :
    k*sq (F t) + k^2*(action (gdir F 0) t + action (gdir F 1) t) ≤
    k*sq (F 0) + (action (H 0) t + action (H 1) t) := by
  have hi: IntervalIntegrable (fun s => pair (F s) (R s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (product_int h.cf h.cr h.m h.u le_rfl ht).integral_prod_left
  have hd := ((h.gr 0).sq_int ht).add ((h.gr 1).sq_int ht)
  have hh := ((h.flux 0).sq_int ht).add ((h.flux 1).sq_int ht)
  have hb := intervalIntegral.integral_mono_on ht ((hi.const_mul (2*k)).add (hd.const_mul (k^2)))
    hh (by
      intro v hv
      simp only [h.ibp hv.1]
      have he (i) := young_pair (h.sd v hv.1 i).m (h.sh v hv.1 i).m hk
      linarith [he 0,he 1])
  rw [intervalIntegral.integral_add (hi.const_mul _) (hd.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((h.gr 0).sq_int ht) ((h.gr 1).sq_int ht),
    intervalIntegral.integral_add ((h.flux 0).sq_int ht) ((h.flux 1).sq_int ht)] at hb
  unfold action
  linarith [congrArg (k * ·) (h.ftc ht)]
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
def carry (i:Fin 2) (t:ℝ) := component (l.u t) i*l.Y t
def forceY (i:Fin 2) (t:ℝ) := l.carry i t -
  (if i = 0 then d.b else -d.b) • component (l.u t) (1-i)
lemma carry_top (i:Fin 2) (t:ℝ): MemLp (l.carry i t) ⊤ :=
  ((l.field_u.comp i).mul l.evolveY.field).bound.top t
lemma force_top (i:Fin 2) (t:ℝ): MemLp (l.forceY i t) ⊤ :=
  (l.carry_top i t).sub (((l.field_u.comp _).bound.top t).const_smul _)
lemma component_two (hd: d.Energy) (i:Fin 2) :
    Nice 2 (fun t => component (l.u t) i) := by
  refine ⟨l.u_component (l.velocity_two hd).u i,fun t ht => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((l.velocity_two hd).c t ht) (Eventually.of_forall fun _ => bot_le) ?_
  exact Eventually.of_forall fun s => eLpNorm_mono (fun x => PiLp.norm_apply_le (l.u s x - l.u t x) i)
lemma carry_two (hd: d.Energy) (i:Fin 2): Nice 2 (l.carry i) := by
  have hu := l.component_two hd i
  have hy := l.evolveY.bound.unif
  have he: l.carry i = fun t => l.Y t*component (l.u t) i := by
    ext t;rw [carry,mul_comm]
  rw [he]
  exact ⟨hy.mul hu.u,hu.c.mul (l.strong_z le_top d.ztop).2.1 (by norm_num) hu.u hy⟩
lemma force_two (hd: d.Energy) (i:Fin 2): Nice 2 (l.forceY i) :=
  (l.carry_two hd i).sub ((l.component_two hd _).smul _) (by norm_num)
def yrhs (r:ℝ) (a:Test) (t:ℝ) := rhs r a (l.u t) d.κ d.b (l.Y t) (l.w t)
lemma yrhs_two (hd: d.Energy) (hr: 0<r) (a:Test) :
    UniformLp 2 (l.yrhs r a) := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  have ha (i) := (l.carry_two hd i).u.dconv hr a hp (e i)
  have he: l.yrhs r a = fun t =>
      d.κ • lap (op r a (l.Y t)) - (df (e 0) (op r a (l.carry 0 t)) +
        df (e 1) (op r a (l.carry 1 t))) + d.b • op r a (l.w t) := by
    ext t x
    simp [yrhs,carry,rhs,convDiv,Fin.sum_univ_two]
  rw [he]
  exact ((((l.smooth_y hd).lapl l.evolveY.bound hr a).smul d.κ).sub
    ((ha 0).add (ha 1) hp) hp).add ((l.w_smooth2 hd hr a).smul _) hp
lemma yop_nice (hd: d.Energy) (hr: 0<r) (a:Test) :
    Nice 2 (fun t => op r a (l.Y t)) :=
  ⟨l.y_smooth2 hd hr a,(lip_of_law (by norm_num) (l.evolveY.rhs_cont l.field_u l.field_w hr a)
    (l.yrhs_two hd hr a) (l.evolveY.law hr a)).strong⟩
lemma low_spin (t:ℝ) (j:ℕ) :
    S d.χ j (l.w t) =
      df (e 0) (S d.χ j (component (l.u t) 1)) - df (e 1) (S d.χ j (component (l.u t) 0)) := by
  have hu := l.u_time.top t
  have he (i): S d.χ j (component (l.u t) i) = component (S d.χ j (l.u t)) i := by
    rw [S,S,apply_cv,apply_cv]
    exact cv_map (K_memLp (lowT d.cut j) 1) hu (EuclideanSpace.proj i)
  rw [he,he,←l.u_curl t]
  exact ((curl_low d.cut (scale_pos j) hu (l.u_C1 t)
    (l.grad_u (le_max_left 0 t) (le_max_right 0 t))).symm.trans
      (curl_eq (lowR_C1 d.cut (scale_pos j) hu)))
lemma force_deriv (t:ℝ) (j:ℕ) (i:Fin 2) :
    df (e i) (S d.χ j (l.forceY i t)) = df (e i) (S d.χ j (l.carry i t)) -
      (if i = 0 then d.b else -d.b) • df (e i) (S d.χ j (component (l.u t) (1-i))) := by
  have hm := (l.field_u.comp (1-i)).bound.top t
  have hc := op_C1 (scale_pos j) (KS (cutT d.cut)) le_top hm
  simp only [S_op d.cut,forceY]
  rw [op_sub (scale_pos _) _ le_top (l.carry_top i t) (hm.const_smul _),op_smul,
    df_minus (g := (if i = 0 then d.b else -d.b) • op (scale j) (KS (cutT d.cut)) (component (l.u t) (1-i))) (op_C1 (scale_pos _) _ le_top (l.carry_top i t)) (contDiff_const.smul hc),
    df_smul hc]
lemma y_form (t:ℝ) (j:ℕ) :
    l.yrhs (scale j) (KS (cutT d.cut)) t =
    d.κ • lap (S d.χ j (l.Y t)) - divergence (fun i t => S d.χ j (l.forceY i t)) t := by
  have he := l.low_spin t j
  simp only [S_op d.cut] at he
  rw [divergence,l.force_deriv,l.force_deriv]
  ext x
  simp only [yrhs,rhs,convDiv,Fin.sum_univ_two,S_op d.cut,he,carry,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,Pi.add_apply,if_true,if_false,one_ne_zero]
  ring_nf
  rfl
lemma parabolic (hd: d.Energy) (j:ℕ) :
    Parabolic d.κ (fun t => S d.χ j (l.Y t)) (l.yrhs (scale j) (KS (cutT d.cut)))
      (fun i t => S d.χ j (l.forceY i t)) := by
  have he := l.y_form
  simp only [S_op d.cut] at he ⊢
  have hr := scale_pos j
  refine ⟨(l.evolveY.field.conv hr _).cont,l.evolveY.rhs_cont l.field_u l.field_w hr _,
    l.y_smooth2 hd hr _,l.yrhs_two hd hr _,fun i => ?_,
    fun i => (l.force_two hd i).conv (by norm_num) hr _,
    fun _ ht => (l.smooth_y hd).sob l.evolveY.bound hr _ ht,
    fun _ ht i => (l.smooth_y hd).dsob l.evolveY.bound hr _ ht _,
    fun _ ht i => sob_op ((l.force_two hd i).u.mem ht) hr _,
    fun x _ ht => l.evolveY.time_deriv l.field_u l.field_w hr _ x ht,fun t _ => he t j⟩
  unfold gdir
  simp_rw [op_d_fun hr _ le_top (l.evolveY.bound.top _)]
  exact (l.yop_nice hd hr _).smul _
end
end Datum.Limit
section
variable {F G R V:Rotation} {H K': Fin 2 → Rotation} {k t s T M:ℝ} {χ:SF}
def trim (χ:SF) (j:ℕ) (F:Rotation): Rotation := fun t => S χ j (F t)
def rest (χ:SF) (j:ℕ) (F:Rotation): Rotation := fun t => remainder χ j (F t)
lemma Nice.trim (hf: Nice 2 F) (h: IsCutoff χ) (j:ℕ): Nice 2 (Micro.trim χ j F) := by
  unfold Micro.trim
  simp_rw [S_op h]
  exact hf.conv (by norm_num) (scale_pos _) _
lemma action_lim (h: IsCutoff χ) (hf: Nice 2 F) (hu: ∀ t, MemLp (F t) ⊤) (hT: 0≤T) :
    Tendsto (fun j => action (rest χ j F) T) atTop (𝓝 0) := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  obtain ⟨B,hB⟩ := hf.u T hT
  simp_rw [action,intervalIntegral.integral_of_le hT]
  have hi (n:ℕ) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    ((hf.rem hp h n).sq_int hT)
  conv_rhs => rw [← integral_zero (α := ℝ) (G := ℝ) (μ := volume.restrict (Ioc 0 T))]
  refine tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) (fun _ => (remC h*B)^2)
    (fun n => (hi n).aestronglyMeasurable) (integrableOn_const (by simp)) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nn _)]
    exact pow_le_pow_left₀ lpNorm_nonneg (rem_bdd h hp (hB _ (Ioc_subset_Icc_self ht)) n).le _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa only [sq,rest,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
    (rem_lp_lim h hp (by norm_num) (hf.u.mem ht.1.le) (hu t)).pow 2
lemma trim_sq (h: IsCutoff χ) {f:SF} (hf: MemLp f 2) (n:ℕ) :
    sq (S χ n f)≤freqMass h^2*sq f := by
  rw [S_op h,sq,sq,←mul_pow]
  exact pow_le_pow_left₀ lpNorm_nonneg
    (((b1 (KS (cutT h)).integrable).op (scale_pos n) (by norm_num) (tight hf)).le) _
lemma trim_action (h: IsCutoff χ) (hf: Nice 2 F) (ht: 0≤t) (ht': t≤T) (n:ℕ) :
    action (trim χ n F) t≤freqMass h^2*action F T := by
  have hT := ht.trans ht'
  apply le_trans (b := freqMass h^2*action F t)
  · unfold action
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht ((hf.trim h n).sq_int ht)
      ((hf.sq_int ht).const_mul _) (fun s hs => trim_sq h (hf.u.mem hs.1) n)
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht ht'
    (Eventually.of_forall fun _ => sq_nn _) (hf.sq_int hT)) (sq_nonneg _)
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
def budget (T:ℝ) := freqMass d.cut ^ 2 *
  (d.κ*sq (l.Y 0) + (action (l.forceY 0) T + action (l.forceY 1) T))
def restBudget (T:ℝ) (j:ℕ) := freqMass d.cut ^ 2 *
  (d.κ*sq (remainder d.χ j (l.Y 0)) +
    (action (rest d.χ j (l.forceY 0)) T + action (rest d.χ j (l.forceY 1)) T))
lemma y_init_two (hd: d.Energy): MemLp (l.Y 0) 2 := by
  change MemLp (l.z 0).2 2
  rw [l.z_zero];exact hd.ang
lemma gradient_action (hd: d.Energy) (hT: 0≤T) (i:Fin 2) (n:ℕ) :
    action (gdir (trim d.χ n l.Y) i) T≤l.budget T/d.κ^2 := by
  have hk := d.hk
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hf (i:Fin 2) := trim_action d.cut (l.force_two hd i) hT le_rfl n
  have hb := (l.parabolic hd n).bound hk hT
  have he := add_le_add (mul_le_mul_of_nonneg_left (trim_sq d.cut (l.y_init_two hd) n) hk.le)
    (add_le_add (hf 0) (hf 1))
  have hs: action (gdir (trim d.χ n l.Y) i) T ≤
      action (gdir (trim d.χ n l.Y) 0) T + action (gdir (trim d.χ n l.Y) 1) T := by
    fin_cases i
    · exact le_add_of_nonneg_right (action_nn _ hT)
    · exact le_add_of_nonneg_left (action_nn _ hT)
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
    ((le_add_of_nonneg_left (mul_nonneg hk.le (sq_nn (S d.χ n (l.Y T))))).trans
      (hb.trans (he.trans (by unfold budget;apply le_of_eq;ring))))
lemma budget_lim (hd: d.Energy) (hT: 0≤T) :
    Tendsto (l.restBudget T) atTop (𝓝 0) := by
  have hh (i) := action_lim d.cut (l.force_two hd i) (l.force_top i) hT
  have he := rem_lp_lim d.cut (by norm_num) (by norm_num) (l.y_init_two hd) (l.evolveY.bound.top 0)
  unfold restBudget sq
  simpa using
    ((((he.pow 2).const_mul d.κ).add ((hh 0).add (hh 1))).const_mul (freqMass d.cut ^ 2))
lemma y_tail_sq (hd: d.Energy) (ht: t ∈ Icc 0 T) {j n:ℕ} (hn: j<n) :
    d.κ*sq (S d.χ n (l.Y t) - S d.χ j (l.Y t))≤l.restBudget T j := by
  have hp: 1≤(2:ℝ≥0∞) := by norm_num
  have he (f:SF) (hf: MemLp f ⊤) :
      S d.χ n (remainder d.χ j f) = S d.χ n f - S d.χ j f := by
    rw [remainder,S_sub d.cut hf (top_S d.cut hf _),S_repro d.cut hf hn]
  have h0 := trim_sq d.cut (rem_bdd d.cut hp (tight (l.y_init_two hd)) j).mem n
  rw [he _ (l.evolveY.bound.top _)] at h0
  have hf (i:Fin 2) :
      action (fun s => S d.χ n (l.forceY i s) - S d.χ j (l.forceY i s)) t ≤
      freqMass d.cut ^ 2*action (rest d.χ j (l.forceY i)) T := by
    have hh := trim_action d.cut ((l.force_two hd i).rem hp d.cut j) ht.1 ht.2 n
    unfold trim at hh
    simp_rw [he _ (l.force_top i _)] at hh
    exact hh
  have hb := ((l.parabolic hd n).sub (l.parabolic hd j)).bound d.hk ht.1
  have hh := add_le_add (mul_le_mul_of_nonneg_left h0 d.hk.le) (add_le_add (hf 0) (hf 1))
  apply le_trans _ (hb.trans (hh.trans (by unfold restBudget;apply le_of_eq;ring)))
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (add_nonneg (action_nn _ ht.1) (action_nn _ ht.1)))
theorem angular_two (hd: d.Energy): Nice 2 l.Y := by
  have nice (j): Nice 2 (trim d.χ j l.Y) := by
    unfold trim
    simp_rw [S_op d.cut]
    exact l.yop_nice hd (scale_pos _) _
  apply nice_approx nice
  intro T hT ε he
  have hk := d.hk
  obtain ⟨j,hj⟩ := ((l.budget_lim hd hT).eventually
    (gt_mem_nhds (show 0<d.κ*ε^2 by positivity))).exists
  refine ⟨j,fun t ht => ?_⟩
  have hh (m:ℕ): Bound 2 (S d.χ (m+(j+1)) (l.Y t) - S d.χ j (l.Y t)) ε := by
    have hn: j<m+(j+1) := by omega
    have hsq := lt_of_le_of_lt (l.y_tail_sq hd ht hn) hj
    have hle := lt_of_mul_lt_mul_left hsq hk.le
    unfold sq at hle
    exact ⟨((nice _).u.mem ht.1).sub ((nice _).u.mem ht.1),by nlinarith⟩
  have hc := joint_slice l.evolveY.field.cont t
  have htop := l.evolveY.bound.top t
  apply bound_limit hh (hc.sub (S_cont d.cut j htop))
  intro x
  simp_rw [Pi.sub_apply]
  exact ((low_limit d.cut hc ((tight htop).at_of_cont hc) x).comp
    (tendsto_add_atTop_nat (j+1))).sub tendsto_const_nhds
end
end Datum.Limit
section
variable {F G R V:Rotation} {H K': Fin 2 → Rotation} {k t s T M:ℝ} {χ:SF}
lemma e2_sq (f:SF): (eLpNorm f 2 volume)^2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume)
    (by norm_num: (2: NNReal)≠0)
lemma gradient_meas (hf: Continuous (joint F)) (i:Fin 2) :
    Measurable (fun t => (eLpNorm (gdir F i t) 2 volume)^2) := by
  simp_rw [e2_sq]
  have h: Measurable (joint (gdir F i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.measurable.comp
      (measurable_fderiv_with_param ℝ (f := F) hf)
  exact (h.enorm.pow_const (2:ℕ)).lintegral_prod_right'
lemma lin_action (hf: Nice 2 F) (ht: 0≤t) :
    (∫⁻ s in Ioc 0 t, (eLpNorm (F s) 2 volume)^2) = ENNReal.ofReal (action F t) := by
  rw [action,intervalIntegral.integral_of_le ht,ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hf.sq_int ht))
      (Eventually.of_forall fun _ => sq_nn _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [sq,ENNReal.ofReal_pow lpNorm_nonneg,ofReal_lpNorm (hf.u.mem hs.1.le)]
lemma Nice.square_fin (hf: Nice 2 F) (ht: 0≤t) :
    FinInt t (fun s => (eLpNorm (F s) 2 volume)^2) :=
  ⟨(hf.meas (by norm_num) t).pow_const (2:ℕ),by rw [lin_action hf ht];exact ENNReal.ofReal_lt_top⟩
lemma square_fatou {f:SF} {b: ℕ → SF} (hm: ∀ n, MemLp (b n) 2)
    (h: ∀ x, Tendsto (fun n => b n x) atTop (𝓝 (f x))) :
    (eLpNorm f 2 volume)^2≤liminf (fun n => (eLpNorm (b n) 2 volume)^2) atTop := by
  simp_rw [e2_sq]
  apply le_trans _ (lintegral_liminf_le' (f := fun n x => ‖b n x‖ₑ^2)
    (fun n => (hm n).1.enorm.pow_const (2:ℕ)))
  exact lintegral_mono (fun x => (ENNReal.Tendsto.pow (n := 2) (h x).enorm).liminf_eq.ge)
lemma square_time {U: ℕ → Rotation} (hT: 0≤T)
    (hm: AEMeasurable (fun t => (eLpNorm (F t) 2 volume)^2) (volume.restrict (Ioc 0 T)))
    (hn: ∀ n, Nice 2 (U n)) (hb: ∀ n, action (U n) T≤M)
    (hl: ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x, Tendsto (fun n => U n t x) atTop (𝓝 (F t x))) :
    FinInt T (fun t => (eLpNorm (F t) 2 volume)^2) := by
  have hh := lintegral_liminf_le' (u := atTop)
    (fun n => ((hn n).square_fin hT).1)
  refine ⟨hm,lt_of_le_of_lt (le_trans ?_ (hh.trans ?_)) (ENNReal.ofReal_lt_top (r := M))⟩
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hl] with t ht he
    exact square_fatou (fun n => (hn n).u.mem ht.1.le) he
  exact liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n =>
    (lin_action (hn n) hT).le.trans (ENNReal.ofReal_le_ofReal (hb n))))
end
section
variable {χ f g a b:SF} {L M N A B C ε r t T:ℝ} {p:ℝ≥0∞}
lemma grad_low_lim (h: IsCutoff χ) (hp: 1≤p) (hf: MemBesov χ p (1+order p) f)
    (hc: Continuous f) (ht: MemLp f ⊤) (v x:Plane) :
    Tendsto (fun n => df v (S χ n f) x) atTop (𝓝 (df v f x)) := by
  have hd := velocity_grad_bound h hp hf hc
  have he := recon_C1 h hp hf
  rw [recon_eq h hp (by linarith) hf hc] at he
  have hh (n:ℕ): df v (S χ n f) = S χ n (df v f) := by
    rw [S,S,apply_cv,apply_cv]
    exact df_cv (memLp_one_iff_integrable.mp (K_memLp (lowT h n) 1)) he ht hd v
  simp_rw [hh]
  exact low_limit h (df_cont he v) ((df_bdd he hd v).at_of_cont (df_cont he v)) x
end
namespace Datum.Limit
section
variable {d:Datum} (l: Limit d) {t T r:ℝ} {p:ℝ≥0∞}
lemma gradient_fin (hd: d.Energy) (hT: 0≤T) (i:Fin 2) :
    FinInt T (fun t => (eLpNorm (gdir l.Y i t) 2 volume)^2) := by
  apply square_time (U := fun n => gdir (trim d.χ n l.Y) i) hT
    (gradient_meas l.evolveY.field.cont i).aemeasurable
    (fun n => (l.parabolic hd n).gr i) (l.gradient_action hd hT i)
  have hw: WSum (1+order d.p) (blockCost d.χ d.p l.Y T) :=
    (l.gain_y hT).lower (fun _ => cost_nn _ _ hT) (by linarith)
  have hh := full_gain l.nice_y d.cut d.hp.le hT hw
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_lt_top' hh.1 hh.2.ne] with t ht h
  exact grad_low_lim d.cut d.hp.le ⟨l.nice_y.u.mem ht.1.le,h⟩
    (joint_slice l.evolveY.field.cont t) (l.evolveY.bound.top t) (e i)
lemma energy (hd: d.Energy) (α:ℝ): HasEnergyRegularity l.u (l.m α) := by
  have hu := l.velocity_two hd
  have hm := (l.angular_two hd).smul (d.κ/α)
  refine ⟨fun t ht => ⟨hu.u.mem ht,hm.u.mem ht⟩,hu.c,hm.c,time_finite fun T hT => ?_⟩
  have hg (i:Fin 2): FinInt T (fun t => (eLpNorm (gdir (l.m α) i t) 2 volume)^2) := by
    have he (t:ℝ): gdir (l.m α) i t = (d.κ/α) • gdir l.Y i t := by
      ext x
      change fderiv ℝ ((d.κ/α) • l.Y t) x (e i) = _
      rw [fderiv_const_smul_field]
      rfl
    simp_rw [he,eLpNorm_const_smul,mul_pow]
    exact (l.gradient_fin hd hT i).mul (ENNReal.pow_ne_top enorm_ne_top)
  simp_rw [Fin.sum_univ_two]
  exact (hm.square_fin hT).add ((hg 0).add (hg 1))
end
end Datum.Limit
end Micro
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_11812.main := by
  exact Micro.finish (fun l hu hy => l.energy ⟨hu,hy⟩)
end
