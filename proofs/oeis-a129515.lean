import OMAStatements.S_oeis_a129515
/-
A129515. Liam Price 的构造，由 Will Blair 形式化。
改编自 https://github.com/williamjblair/lean-proofs/tree/03729c9cbb0b602f5a828bb850c85e84c5a6d460/ErdosProblems/Erdos730
合并依赖，删去无关引理，缩短局部名称，并将好参数的无穷性转成题设的无界性。
MIT License

Copyright (c) 2026 Will Blair

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


等差数列素数定理移植自 Left to Solve 的 proofs/Erdos467.erdos_467.R1.H1.lean
（沿用 Marcus Buffett 对 Erdős #727 的工作。Apache-2.0，见仓库 LICENSE），保留所需引理并调整名称与格式。
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The proof of θ(x) ~ x (and of the weak prime number theorem it rests on, via the Wiener-Ikehara
tauberian theorem) is ported from the PrimeNumberTheoremAnd project,
  https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
Files used, in this order (each in its own section below):
  PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
  PrimeNumberTheoremAnd/Sobolev.lean
  PrimeNumberTheoremAnd/Fourier.lean
  PrimeNumberTheoremAnd/SmoothExistence.lean
  PrimeNumberTheoremAnd/Wiener.lean (up to and including theorem WeakPNT)
  PrimeNumberTheoremAnd/Consequences.lean (only add_isLittleO'', WeakPNT', WeakPNT'',
    isLittleO_sqrt_mul_log and chebyshev_asymptotic)
Modifications: imports merged into the single import above; blueprint annotations and all
attributes (blueprint, ext, continuity, fun_prop, gcongr, norm_cast) and option settings removed,
with the call sites that relied on them adjusted (an explicit CS.ext lemma, explicit continuity
facts handed to fun_prop, an explicit monotonicity step in place of gcongr); the proofs of
second_fourier and limiting_cor_aux were rewritten so that they compile without the
backward.isDefEq.respectTransparency option; four unproved and unused lemmas of Wiener.lean
(prelim_decay_2, prelim_decay_3, decay_alt and the definition AbsolutelyContinuous) were deleted.
The progression argument also adapts the arithmetic-progression consequence from the same project.
-/

-- Wiener–Ikehara 定理和固定模数的等差数列素数定理
section PNTX_Base
namespace Function
variable {α:Type*} [Zero α]
end Function
open Filter Topology
namespace Asymptotics
variable {α:Type*} {β:Type*} {E:Type*} {F:Type*} {G:Type*} {E':Type*}
  {F':Type*} {G':Type*} {E'':Type*} {F'':Type*} {G'':Type*} {R:Type*}
  {R':Type*} {𝕜:Type*} {𝕜':Type*}
variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']
lemma _root_.Filter.Eventually.natCast {f:ℝ → Prop} (hf:∀ᶠ x in atTop,f x) :
    ∀ᶠ n:ℕ in atTop,f n :=
  tendsto_natCast_atTop_atTop.eventually hf
lemma IsBigO.natCast {f g:ℝ → E} (h:f =O[atTop] g) :
    (fun n:ℕ => f n) =O[atTop] fun n:ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop
end Asymptotics
open Filter Real
lemma Real.tendsto_pow_log_div_pow_atTop (a:ℝ) (b:ℝ) (ha:0 < a) :
    Filter.Tendsto (fun x ↦ log x^b/x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith
end PNTX_Base
section PNTX_Sobolev
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n:ℕ}
structure CS (n:ℕ) (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun:ℝ → E
  h1:ContDiff ℝ n toFun
  h2:HasCompactSupport toFun
lemma CS.ext {n:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:CS n E}
    (h:f.toFun = g.toFun):f = g := by
  cases f; cases g; cases h; rfl
structure trunc extends (CS 2 ℝ) where
  h3:(Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4:toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1
structure W1 (n:ℕ) (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun:ℝ → E
  smooth:ContDiff ℝ n toFun
  integrable:∀ ⦃k⦄,k ≤ n → Integrable (iteratedDeriv k toFun)
abbrev W21 := W1 2 ℂ
section lemmas
noncomputable def funscale {E:Type*} (g:ℝ → E) (R x:ℝ):E := g (R⁻¹ • x)
lemma contDiff_ofReal:ContDiff ℝ ∞ ofReal := by
  have key x:HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key':deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt,?_⟩
  simpa [key'] using contDiff_const
omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f:ℝ → E} (hf:ContinuousAt f 0) (x:ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)
end lemmas
namespace CS
variable {f:CS n E} {R x v:ℝ}
instance:CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun
instance:Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1,f.h2.comp_left (g := ofReal) rfl⟩
def neg (f:CS n E):CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport,tsupport] using f.h2
instance:Neg (CS n E) where neg := neg
@[simp] lemma neg_apply {x:ℝ}:(-f) x =-(f x) := rfl
def smul (R:ℝ) (f:CS n E):CS n E := ⟨R • f,f.h1.const_smul R,f.h2.smul_left⟩
instance:HSMul ℝ (CS n E) (CS n E) where hSMul := smul
@[simp] lemma smul_apply:(R • f) x = R • f x := rfl
lemma continuous (f:CS n E):Continuous f := f.h1.continuous
noncomputable def deriv (f:CS (n+1) E):CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv
lemma hasDerivAt (f:CS (n+1) E) (x:ℝ):HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt
lemma deriv_smul {f:CS (n+1) E}:(R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv
noncomputable def scale (g:CS n E) (R:ℝ):CS n E := by
  by_cases h:R = 0
  · exact ⟨0,contDiff_const,by simp [HasCompactSupport,tsupport]⟩
  · refine ⟨fun x => funscale g R x,?_,?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)
lemma deriv_scale {f:CS (n+1) E}:(f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR:R = 0
  · simp [hR,scale,deriv]
  · simp only [scale,hR,↓reduceDIte,smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv
lemma deriv_scale' {f:CS (n+1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale,smul_apply]
  by_cases hR:R = 0 <;> simp [hR,scale,funscale]
lemma hasDerivAt_scale (f:CS (n+1) E) (R x:ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl
lemma tendsto_scale (f:CS n E) (x:ℝ):Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale,hR]
lemma bounded:∃ C,∀ v,‖f v‖ ≤ C := by
  obtain ⟨x,hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_,hx⟩
end CS
namespace trunc
instance:CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun
instance:Coe trunc (CS 2 ℝ) where coe := trunc.toCS
lemma nonneg (g:trunc) (x:ℝ):0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)
lemma le_one (g:trunc) (x:ℝ):g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x
lemma zero (g:trunc):g =ᶠ[𝓝 0] 1 := by
  have:Set.Icc (-1) 1 ∈ 𝓝 (0:ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))
@[simp] lemma zero_at {g:trunc}:g 0 = 1 := g.zero.eq_of_nhds
end trunc
namespace W1
instance:CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun
lemma continuous (f:W1 n E):Continuous f := f.smooth.continuous
lemma differentiable (f:W1 (n+1) E):Differentiable ℝ f :=
  f.smooth.differentiable (by simp)
lemma iteratedDeriv_sub {f g:ℝ → E} (hf:ContDiff ℝ n f) (hg:ContDiff ℝ n g) :
    iteratedDeriv n (f-g) = iteratedDeriv n f-iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf':ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg':ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg:deriv (f-g) = deriv f-deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ',← ih hf' hg',hfg]
noncomputable def deriv (f:W1 (n+1) E):W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)
lemma hasDerivAt (f:W1 (n+1) E) (x:ℝ):HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt
def sub (f g:W1 n E):W1 n E where
  toFun := f-g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf:ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg:ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)
instance:Sub (W1 n E) where sub := sub
lemma integrable_iteratedDeriv_Schwarz {f:𝓢(ℝ,ℂ)}:Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)
noncomputable def of_Schwartz (f:𝓢(ℝ,ℂ)):W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz
end W1
namespace W21
variable {f:W21}
noncomputable def norm (f:ℝ → ℂ):ℝ :=
    (∫ v,‖f v‖)+(4*π^2)⁻¹*(∫ v,‖deriv (deriv f) v‖)
lemma norm_nonneg {f:ℝ → ℂ}:0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))
noncomputable instance:Norm W21 where norm := norm ∘ W1.toFun
noncomputable instance:Coe 𝓢(ℝ,ℂ) W21 where coe := W1.of_Schwartz
def ofCS2 (f:CS 2 ℂ):W21 := by
  refine ⟨f,f.h1,fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv
instance:Coe (CS 2 ℂ) W21 where coe := ofCS2
instance:HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g*f,g.h1.mul f.smooth,g.h2.mul_right⟩
instance:HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g:CS 2 ℂ)*f
lemma hf (f:W21):Integrable f := f.integrable zero_le_two
lemma hf' (f:W21):Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two
lemma hf'' (f:W21):Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl
end W21
lemma W21_approximation (f:W21) (g:trunc) :
    Tendsto (fun R => ‖f-(g.scale R*f:W21)‖) atTop (𝓝 0) := by
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g:CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1-g.scale R v
  let h' R :=-(g.scale R).deriv
  let h'' R :=-(g.scale R).deriv.deriv
  have ch {R}:Continuous (fun v => (h R v:ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R}:Continuous (fun v => (h' R v:ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R}:Continuous (fun v => (h'' R v:ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v:HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g:CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h',CS.deriv_scale',show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v:HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v: |h R v| ≤ 1 := by
    by_cases hR:R = 0 <;>
      simp only [CS.scale,funscale,smul_eq_mul,hR,↓reduceDIte,Pi.zero_apply,sub_zero,
        abs_one,le_refl,h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹*v),g.nonneg (R⁻¹*v)]
  have vR v:Tendsto (fun R:ℝ => v*R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v
  convert_to Tendsto (fun R => W21.norm (fun v => h R v*f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h,sub_mul] ; rfl
  rw [show (0:ℝ) = 0+((4*π^2)⁻¹:ℝ)*0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)
  · let F R v := ‖h R v*f v‖
    have eh v:∀ᶠ R in atTop,h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero,eventually_ne_atTop 0] with R hR hR'
      simp [h,hR,CS.scale,hR',funscale,mul_comm R⁻¹]
    have e1:∀ᶠ (n:ℝ) in atTop,AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2:∀ᶠ (n:ℝ) in atTop,∀ᵐ (a:ℝ),‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4:∀ᵐ (a:ℝ),Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F,hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4
  · let F R v := ‖h'' R v*f v+2*h' R v*f' v+h R v*f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v:ℝ),F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v*f v)) v =
          h'' R v*f v+2*h' R v*f' v+h R v*f'' v := by
        have df v:HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v:HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v:HasDerivAt (fun v => h R v*f v) (h' R v*f v+h R v*f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5:HasDerivAt (fun v => h' R v*f v) (h'' R v*f v+h' R v*f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7:HasDerivAt (fun v => h R v*f' v) (h' R v*f' v+h R v*f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1:deriv (fun v => h R v*f v) = fun v => h' R v*f v+h R v*f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this,F]
    obtain ⟨c1,mg'⟩ := g'.bounded
    obtain ⟨c2,mg''⟩ := g''.bounded
    let bound v := c2*‖f v‖+2*c1*‖f' v‖+‖f'' v‖
    have e1:∀ᶠ (n:ℝ) in atTop,AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2:∀ᶠ R in atTop,∀ᵐ (a:ℝ),‖F R a‖ ≤ bound a := by
      have hc1:∀ᶠ R in atTop,∀ v,|h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR':R ≠ 0 := by linarith
        have:0 ≤ R := by linarith
        simp only [CS.deriv_scale,CS.neg_apply,CS.smul_apply,smul_eq_mul,abs_neg,abs_mul,
          abs_inv,abs_eq_self.mpr this,ge_iff_le,h']
        simp only [CS.scale,hR',↓reduceDIte,funscale,smul_eq_mul]
        convert_to _ ≤ c1*1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2:∀ᶠ R in atTop,∀ v,|h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1:0 ≤ R := by linarith
        have e2:R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3:R ≠ 0 := by linarith
        simp only [CS.deriv_scale,CS.deriv_smul,CS.neg_apply,CS.smul_apply,smul_eq_mul,abs_neg,
          abs_mul,abs_inv,abs_eq_self.mpr e1,ge_iff_le,h'']
        convert_to _ ≤ 1*(1*c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale,e3,↓reduceDIte,funscale,smul_eq_mul] ; apply mg''
      filter_upwards [hc1,hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F,bound,norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat,norm_real,norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3:Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4:∀ᵐ (a:ℝ),Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg':g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'':g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v:∀ᶠ R in atTop,h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'',eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale,CS.deriv_smul,CS.neg_apply,CS.smul_apply,smul_eq_mul,
            neg_eq_zero,mul_eq_zero,inv_eq_zero,hR',false_or,h'']
          simp only [CS.scale,hR',↓reduceDIte,funscale,smul_eq_mul,mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v:∀ᶠ R in atTop,h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h',CS.deriv_scale',mul_comm R⁻¹,hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4
end PNTX_Sobolev
section PNTX_Fourier
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators
local instance {E:Type*}:Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
section lemmas
@[simp]
lemma nnnorm_eq_of_mem_circle (z:Circle):‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])
@[simp]
lemma nnnorm_circle_smul (z:Circle) (s:ℂ):‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val*s from rfl]
noncomputable def e (u:ℝ):ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v*u)
  map_bounded' :=
    ⟨2,fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe,one_add_one_eq_two])⟩
@[simp] lemma e_apply (u:ℝ) (v:ℝ):e u v = 𝐞 (-v*u) := rfl
@[simp] lemma F_neg {f:ℝ → ℂ} {u:ℝ}:𝓕 (fun x => -f x) u =-𝓕 f u := by
  simp [fourier_eq,integral_neg]
@[simp] lemma F_add {f g:ℝ → ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ) :
    𝓕 (fun x => f x+g x) x = 𝓕 f x+𝓕 g x := by
  have:Continuous fun p:ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x
@[simp] lemma F_sub {f g:ℝ → ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ) :
    𝓕 (fun x => f x-g x) x = 𝓕 f x-𝓕 g x := by
  simpa [sub_eq_add_neg,Pi.neg_def] using F_add hf hg.neg x
@[simp] lemma F_mul {f:ℝ → ℂ} {c:ℂ} {u:ℝ} :
    𝓕 (fun x => c*f x) u = c*𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u
end lemmas
lemma fourierIntegral_self_add_deriv_deriv (f:W21) (u:ℝ) :
    (1+u^2)*𝓕 (f:ℝ → ℂ) u =
      𝓕 (fun u:ℝ => (f u-(1/(4*π^2))*deriv^[2] f u:ℂ)) u := by
  have l1:Integrable (fun x => (((π:ℂ)^2)⁻¹*4⁻¹)*deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4:Differentiable ℝ f := f.differentiable
  have l5:Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf,l1,add_mul,Real.fourier_deriv f.hf' l5 f.hf'',Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp
@[simp] lemma deriv_ofReal:deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv
end PNTX_Fourier
section PNTX_Smooth
open MeasureTheory Set Real
open scoped ContDiff
lemma smooth_urysohn_support_Ioo {a b c d:ℝ} (h1:a < b) (h3:c < d) :
    ∃ Ψ:ℝ → ℝ,(ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left,Set.disjoint_iff,Set.subset_def,
        Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc,Set.mem_empty_iff_false,
        and_imp,imp_false,not_le,Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ,hΨSmooth,hΨrange,hΨ0,hΨ1⟩ := this
  simp only [Set.mem_union,Set.mem_Iic,Set.mem_Ici,Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff,mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth,?_,?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff,ne_eq,mem_Icc,← hΨ0,not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp,Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and,mem_Ioo,not_and_or,not_lt] using hx
  · ext x
    simp only [Function.mem_support,ne_eq,mem_Ioo,← hΨ0,not_or,not_le]
end PNTX_Smooth
section PNTX_Wiener
open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate
variable {n:ℕ} {A a b c d u x y t σ':ℝ} {ψ Ψ:ℝ → ℂ} {F G:ℂ → ℂ} {f:ℕ → ℂ} {𝕜:Type}
  [RCLike 𝕜]
noncomputable
def nterm (f:ℕ → ℂ) (σ':ℝ) (n:ℕ):ℝ := if n = 0 then 0 else ‖f n‖/n^σ'
lemma nterm_eq_norm_term {f:ℕ → ℂ}:nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h:n = 0 <;> simp [nterm,term,h]
lemma norm_term_eq_nterm_re (s:ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm,term,apply_ite (‖·‖),norm_zero,norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s
lemma hf_coe1 (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ')) (hσ:1 < σ') :
    ∑' i,(‖term f σ' i‖₊:ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe,← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]
instance instMeasurableSpace:MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace:BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0:ℂ) 1)
lemma first_fourier_aux1 (hψ:AEMeasurable ψ) {x:ℝ} (n:ℕ):AEMeasurable fun (u:ℝ) ↦
    (‖fourierChar (-(u*((1:ℝ)/((2:ℝ)*π)*(n/x).log))) • ψ u‖ₑ:ENNReal) := by
  fun_prop
lemma first_fourier_aux2a :
    (2:ℂ)*π * -(y*(1/(2*π)*Real.log ((n)/x))) = -(y*((n)/x).log) := by
  calc
    _ = -(y*(((2:ℂ)*π)/(2*π)*Real.log ((n)/x))) := by ring
    _ = _ := by rw [div_self (by norm_num),one_mul]
lemma first_fourier_aux2 (hx:0 < x) (n:ℕ) :
    term f σ' n*𝐞 (-(y*(1/(2*π)*Real.log (n/x)))) • ψ y =
    term f (σ'+y*I) n • (ψ y*x^(y*I)) := by
  by_cases hn:n = 0
  · simp [term,hn]
  simp only [term,hn,↓reduceIte]
  calc
    _ = (f n*(cexp ((2*π * -(y*(1/(2*π)*Real.log (n/x))))*I) /
        ↑((n:ℝ)^σ'))) • ψ y := by
      rw [Circle.smul_def,fourierChar_apply,ofReal_cpow (by norm_num)]
      simp only [one_div,mul_inv_rev,mul_neg,ofReal_neg,ofReal_mul,ofReal_ofNat,ofReal_inv,
        neg_mul,smul_eq_mul,ofReal_natCast]
      ring
    _ = (f n*(x^(y*I)/n^(σ'+y*I))) • ψ y := by
      congr 2
      have l1:0 < (n:ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2:(x:ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3:(n:ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1,Complex.cpow_def_of_ne_zero l2,Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a,Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group
lemma first_fourier (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ'))
    (hsupp:Integrable ψ) (hx:0 < x) (hσ:1 < σ') :
    ∑' n:ℕ,term f σ' n*(𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x))) =
    ∫ t:ℝ,LSeries f (σ'+t*I)*ψ t*x^(t*I) := by
  calc
    _ = ∑' n,term f σ' n*∫ (v:ℝ),𝐞 (-(v*((1:ℝ) /
        ((2:ℝ)*π)*Real.log (n/x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div,mul_inv_rev,RCLike.inner_apply',conj_trivial]
    _ = ∑' n,∫ (v:ℝ),term f σ' n*𝐞 (-(v*((1:ℝ) /
        ((2:ℝ)*π)*Real.log (n/x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v:ℝ),∑' n,term f σ' n*𝐞 (-(v*((1:ℝ) /
        ((2:ℝ)*π)*Real.log (n/x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i:ℕ),‖term f σ' i‖ₑ)*∫⁻ (a:ℝ),‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right,enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _),← smul_eq_mul (a := (LSeries _ _)),LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp
lemma second_fourier_integrable_aux1a (hσ:1 < σ') :
    IntegrableOn (fun (x:ℝ) ↦ cexp (-((x:ℂ)*((σ':ℂ)-1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x:ℝ) ↦ (rexp (-(x*(σ'-1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x:ℝ) ↦ (by ring : -(x*a) = -a*x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith
lemma second_fourier_integrable_aux1 (hcont:Measurable ψ) (hsupp:Integrable ψ) (hσ:1 < σ') :
    let ν:Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u:ℝ) (a:ℝ) ↦ ((rexp (-u*(σ'-1))):ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a*(u/(2*π))))):ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    change Measurable (Function.uncurry fun (u:ℝ) (a:ℝ) ↦ ((rexp (-u*(σ'-1))):ℂ) •
      (𝐞 (-(a*(u/(2*π)))):ℂ) • ψ a)
    simp only [neg_mul,ofReal_exp,ofReal_neg,ofReal_mul,ofReal_sub,ofReal_one,smul_eq_mul]
    fun_prop
  · let f1:ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1*(↑σ'-1)))‖ₑ
    let f2:ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a:ℝ × ℝ),f1 a.1*f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm,enorm_eq_nnnorm,Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2
lemma second_fourier_integrable_aux2 (hσ:1 < σ') :
    IntegrableOn (fun (u:ℝ) ↦ cexp ((1-↑σ'-↑t*I)*↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ'-1)*a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith
lemma second_fourier_aux (hx:0 < x) :
    -(cexp (-((1-↑σ'-↑t*I)*↑(Real.log x)))/(1-↑σ'-↑t*I)) =
    ↑(x^(σ'-1))*(↑σ'+↑t*I-1)⁻¹*↑x^(↑t*I) := by
  calc
    _ = cexp (↑(Real.log x)*((↑σ'-1)+↑t*I))*(↑σ'+↑t*I-1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x^((↑σ'-1)+↑t*I))*(↑σ'+↑t*I-1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)),Complex.ofReal_log hx.le]
    _ = (x^((σ':ℂ)-1))*(x^(↑t*I))*(↑σ'+↑t*I-1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring
lemma second_fourier (hcont:Measurable ψ) (hsupp:Integrable ψ)
    {x σ':ℝ} (hx:0 < x) (hσ:1 < σ') :
    ∫ u in Ici (-log x),Real.exp (-u*(σ'-1))*𝓕 (ψ:ℝ → ℂ) (u/(2*π)) =
    (x^(σ'-1):ℝ)*∫ t,(1/(σ'+t*I-1))*ψ t*x^(t*I) ∂ volume := by
  conv in ↑(rexp _)*_ => { rw [Real.fourier_real_eq,← smul_eq_mul,← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul]
  rw [fun (a b d:ℂ) ↦ show a*(b*(ψ t)*d) = (a*b*d)*ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u:ℝ) :
      -↑u*(↑σ'-1)+2*↑π * -(↑t*(↑u/(2*↑π)))*I = (1-σ'-t*I)*u := calc
    _ = -↑u*(↑σ'-1)+(2*↑π)/(2*↑π) * -(↑t*↑u)*I := by ring
    _ = -↑u*(↑σ'-1)+1 * -(↑t*↑u)*I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c:ℂ := (1-↑σ'-↑t*I)
  have:c ≠ 0 := by simp [Complex.ext_iff,c,sub_ne_zero.mpr hσ.ne]
  let f' (u:ℝ) := cexp (c*u)
  let f := fun (u:ℝ) ↦ (f' u)/c
  have hderiv:∀ u ∈ Ici (-Real.log x),HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c*u)*(c*1)/c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf:Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x:ℝ) ↦ ‖cexp (c*↑x)‖/‖c‖) atTop (𝓝 (0/‖c‖)) by
      simpa [f,f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (·*(1-σ')) atTop atBot by simpa [Complex.norm_exp,mul_comm (1-σ'),c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f,f'] using second_fourier_aux hx
lemma one_add_sq_pos (u:ℝ):0 < 1+u^2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)
lemma decay_bounds_key (f:W21) (u:ℝ):‖𝓕 (f:ℝ → ℂ) u‖ ≤ ‖f‖*(1+u^2)⁻¹ := by
  have l1:0 < 1+u^2 := one_add_sq_pos _
  have l2:1+u^2 = ‖(1:ℂ)+u^2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs,abs_eq_self.2 l1.le]
  have l3:‖1/((4:ℂ)*↑π^2)‖ ≤ (4*π^2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1,Function.iterate_one,Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1/(4*↑π^2)))] at key
  rw [← div_eq_mul_inv,le_div_iff₀ l1,mul_comm,l2,← norm_mul,key,sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg,F_mul,norm_mul,W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm
lemma decay_bounds_cor (ψ:W21) :
    ∃ C:ℝ,∀ u,‖𝓕 (ψ:ℝ → ℂ) u‖ ≤ C/(1+u^2) := by
  simpa only [div_eq_mul_inv] using ⟨_,decay_bounds_key ψ⟩
lemma continuous_FourierIntegral (ψ:W21):Continuous (𝓕 (ψ:ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply,RCLike.inner_apply',conj_trivial,continuous_mul])
    ψ.hf
lemma W21.integrable_fourier (ψ:W21) (hc:c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ:ℝ → ℂ) (u/c) := by
  have l1 (C):Integrable (fun u ↦ C/(1+(u/c)^2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2:AEStronglyMeasurable (fun u ↦ 𝓕 (ψ:ℝ → ℂ) (u/c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C,h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C/(1+(u/c)^2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)
lemma continuous_LSeries_aux (hf:Summable (nterm f σ')) :
    Continuous fun x:ℝ => LSeries f (σ'+x*I) := by
  have l1 i:Continuous fun x:ℝ ↦ term f (σ'+x*I) i := by
    by_cases h:i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x:ℝ):‖term f (σ'+x*I) n‖ = nterm f σ' n := by
    by_cases h:n = 0
    · simp [h,nterm]
    · simp [h,nterm,cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))
lemma limiting_fourier_aux (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re})
    (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ')) (ψ:CS 2 ℂ) (hx:1 ≤ x) (σ':ℝ)
    (hσ':1 < σ') :
    ∑' n,term f σ' n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x)) -
    A*(x^(1-σ'):ℝ)*∫ u in Ici (- log x),rexp (-u*(σ'-1))*𝓕 (ψ:ℝ → ℂ)
      (u/(2*π)) = ∫ t:ℝ,G (σ'+t*I)*ψ t*x^(t*I) := by
  have hint:Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3:0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ':1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ':1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8:Continuous fun t:ℝ ↦ (x:ℂ)^(t*I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6:Continuous fun t:ℝ ↦ LSeries f (↑σ'+↑t*I)*ψ t*↑x^(↑t*I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4:Integrable fun t:ℝ ↦ LSeries f (↑σ'+↑t*I)*ψ t*↑x^(↑t*I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u:ℝ):σ'+u*I-1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7:Continuous fun a ↦ A*↑(x^(1-σ'))*(↑(x^(σ'-1)) *
      (1/(σ'+a*I-1)*ψ a*x^(a*I))) := by
    simp only [one_div,← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5:Integrable fun a ↦ A*↑(x^(1-σ'))*(↑(x^(σ'-1)) *
      (1/(σ'+a*I-1)*ψ a*x^(a*I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left
  simp_rw [l1 σ' hσ',l2 σ' hσ',← integral_const_mul,← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1:1 < ((σ':ℂ)+(u:ℂ)*I).re := by simp [hσ']
  simp_rw [hG' e1,sub_mul,← mul_assoc]
  simp only [one_div,sub_right_inj,mul_eq_mul_right_iff,cpow_eq_zero_iff,ofReal_eq_zero,ne_eq,
    mul_eq_zero,I_ne_zero,or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc,← rpow_add l3]
section nabla
variable {α E:Type*} [OfNat α 1] [Add α] [Sub α] {u:α → ℂ}
def cumsum [AddCommMonoid E] (u:ℕ → E) (n:ℕ):E := ∑ i ∈ Finset.range n,u i
def nabla [Sub E] (u:α → E) (n:α):E := u (n+1)-u n
def nnabla [Sub E] (u:α → E) (n:α):E := u n-u (n+1)
def shift (u:α → E) (n:α):E := u (n+1)
@[simp] lemma cumsum_zero [AddCommMonoid E] {u:ℕ → E}:cumsum u 0 = 0 := by simp [cumsum]
lemma cumsum_succ [AddCommMonoid E] {u:ℕ → E} (n:ℕ) :
    cumsum u (n+1) = cumsum u n+u n := by
  simp [cumsum,Finset.sum_range_succ]
@[simp] lemma nabla_cumsum [AddCommGroup E] {u:ℕ → E}:nabla (cumsum u) = u := by
  ext n ; simp [nabla,cumsum,Finset.range_add_one]
lemma neg_cumsum [AddCommGroup E] {u:ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])
lemma cumsum_nonneg {u:ℕ → ℝ} (hu:0 ≤ u):0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)
omit [Sub α] in
lemma neg_nabla [Ring E] {u:α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla,nnabla]
omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u:α → E} {c:E}:nabla (fun n => c*u n) = c • nabla u := by
  ext n ; simp [nabla,mul_sub]
omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u:α → E} {c:E} :
    nnabla (fun n => c*u n) = c • nnabla u := by
  ext n ; simp [nnabla,mul_sub]
end nabla
lemma Finset.sum_shift_front {E:Type*} [Ring E] {u:ℕ → E} {n:ℕ} :
    cumsum u (n+1) = u 0+cumsum (shift u) n := by
  simp_rw [add_comm n,cumsum,sum_range_add,sum_range_one,add_comm 1] ; rfl
lemma Finset.sum_shift_back {E:Type*} [Ring E] {u:ℕ → E} {n:ℕ} :
    cumsum u (n+1) = cumsum u n+u n := by
  simp [cumsum,Finset.range_add_one,add_comm]
lemma summation_by_parts {E:Type*} [Ring E] {a A b:ℕ → E} (ha:a = nabla A) {n:ℕ} :
    cumsum (a*b) (n+1) = A (n+1)*b n-A 0*b 0 -
    cumsum (shift A*fun i => (b (i+1)-b i)) n := by
  have l1:∑ x ∈ Finset.range (n+1),A (x+1)*b x = ∑ x ∈ Finset.range n,
      A (x+1)*b x+A (n+1)*b n :=
    Finset.sum_shift_back
  have l2:∑ x ∈ Finset.range (n+1),A x*b x = A 0*b 0+∑ x ∈ Finset.range n,
      A (x+1)*b (x+1) :=
    Finset.sum_shift_front
  simp only [cumsum,ha,Pi.mul_apply,nabla,sub_mul,Finset.sum_sub_distrib,l1,l2,shift,
    mul_sub]
  abel
lemma summation_by_parts' {E:Type*} [Ring E] {a b:ℕ → E} {n:ℕ} :
    cumsum (a*b) (n+1) = cumsum a (n+1)*b n-cumsum (shift (cumsum a)*nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)
lemma summation_by_parts'' {E:Type*} [Ring E] {a b:ℕ → E} :
    shift (cumsum (a*b)) = shift (cumsum a)*b-cumsum (shift (cumsum a)*nabla b) := by
  ext n ; apply summation_by_parts'
lemma summable_iff_bounded {u:ℕ → ℝ} (hu:0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1:(cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n:‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter,l1,l2]
  constructor <;> intro ⟨C,h1⟩
  · exact ⟨C,fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1
lemma Filter.EventuallyEq.summable {u v:ℕ → ℝ} (h:u =ᶠ[atTop] v) (hu:Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO
lemma summable_congr_ae {u v:ℕ → ℝ} (huv:u =ᶠ[atTop] v):Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable,huv.symm.summable,h]
lemma BoundedAtFilter.add_const {u:ℕ → ℝ} {c:ℝ} :
    BoundedAtFilter atTop (fun n => u n+c) ↔ BoundedAtFilter atTop u := by
  have:u = fun n => (u n+c)+(-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }
lemma BoundedAtFilter.comp_add {u:ℕ → ℝ} {N:ℕ} :
    BoundedAtFilter atTop (fun n => u (n+N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter,isBigO_iff,norm_eq_abs,Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C,n₀,h⟩ <;> use C
  · refine ⟨n₀+N,fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀,fun n hn => h _ (by grind)⟩
lemma summable_iff_bounded' {u:ℕ → ℝ} (hu:∀ᶠ n in atTop,0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N,hu⟩ := eventually_atTop.mp hu
  have e2:cumsum (fun i ↦ u (i+N)) = fun n => cumsum u (n+N)-cumsum u N := by
    ext n ; simp_rw [cumsum,add_comm _ N,Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N,summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n),e2]
  simp_rw [sub_eq_add_neg,BoundedAtFilter.add_const,BoundedAtFilter.comp_add]
lemma bounded_of_shift {u:ℕ → ℝ} (h:BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter,isBigO_iff,eventually_atTop] at h ⊢
  obtain ⟨C,N,hC⟩ := h
  refine ⟨C,N+1,fun n hn => ?_⟩
  simp only [shift] at hC
  have r1:n-1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2:n-1+1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n-1) r1
lemma dirichlet_test' {a b:ℕ → ℝ} (ha:0 ≤ a) (hb:0 ≤ b)
    (hAb:BoundedAtFilter atTop (shift (cumsum a)*b)) (hbb:∀ᶠ n in atTop,b (n+1) ≤ b n)
    (h:Summable (shift (cumsum a)*nnabla b)):Summable (a*b) := by
  have l1:∀ᶠ n in atTop,0 ≤ (shift (cumsum a)*nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'',sub_eq_add_neg,neg_cumsum,← mul_neg,neg_nabla]
    using hAb.add h
lemma exists_antitone_of_eventually {u:ℕ → ℝ} (hu:∀ᶠ n in atTop,u (n+1) ≤ u n) :
    ∃ v:ℕ → ℝ,range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  let v (n:ℕ) := u (if n < N then N else n)
  refine ⟨v,?_,?_,?_⟩
  · exact fun x ⟨n,hn⟩ => ⟨if n < N then N else n,hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h:n < N
    · by_cases h':n+1 < N <;> simp [v,h,h']
      have:n+1 = N := by linarith
      simp [this]
    · have:¬(n+1 < N) := by linarith
      simp only [this,↓reduceIte,h,ge_iff_le,v] ; apply hN ; linarith
  · have:∀ᶠ n in atTop,¬(n < N) := by simpa using ⟨N,fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v,hn]
lemma summable_inv_mul_log_sq:Summable (fun n:ℕ => (n*(Real.log n)^2)⁻¹) := by
  let u (n:ℕ) := (n*(Real.log n)^2)⁻¹
  have l7:∀ᶠ n:ℕ in atTop,1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8:∀ᶠ n:ℕ in atTop,1 ≤ n := eventually_ge_atTop 1
  have l9:∀ᶠ n in atTop,u (n+1) ≤ u n := by
    filter_upwards [l7,l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v,l1,l2,l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n:ℕ):0 ≤ v n := by obtain ⟨k,hk⟩ := l1 ⟨n,rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this:∀ᶠ k:ℕ in atTop,2^k*v (2^k) = ((k:ℝ)^2)⁻¹*((Real.log 2)^2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5:∀ᶠ k in atTop,v (2^k) = u (2^k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5,l8] with k l5 l8
  simp only [l5,mul_inv_rev,Nat.cast_pow,Nat.cast_ofNat,log_pow,u]
  field_simp
lemma tendsto_mul_add_atTop {a:ℝ} (ha:0 < a) (b:ℝ) :
    Tendsto (fun x => a*x+b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)
lemma isLittleO_const_of_tendsto_atTop {α:Type*} [Preorder α] (a:ℝ) {f:α → ℝ}
    (hf:Tendsto f atTop atTop):(fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]
lemma isLittleO_mul_add_sq (a b:ℝ):(fun x => a*x+b) =o[atTop] (fun x => x^2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)
lemma log_mul_add_isBigO_log {a:ℝ} (ha:0 < a) (b:ℝ) :
    (fun x => Real.log (a*x+b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2:ℕ)
  have l2:∀ᶠ x:ℝ in atTop,0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3:∀ᶠ x:ℝ in atTop,0 ≤ log (a*x+b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5:∀ᶠ x:ℝ in atTop,1 ≤ a*x+b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1:∀ᶠ x:ℝ in atTop,a*x+b ≤ x^2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE,l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1,l2,l3,l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2,abs_eq_self.mpr l3,Real.log_pow] using
    Real.log_le_log (by linarith) l1
lemma isBigO_log_mul_add {a:ℝ} (ha:0 < a) (b:ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a*x+b)) := by
  convert! (log_mul_add_isBigO_log (b := -b/a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp
lemma log_isbigo_log_div {d:ℝ} (hb:0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n/d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp
lemma Asymptotics.IsBigO.add_isLittleO_right {f g:ℝ → ℝ} (h:g =o[atTop] f) :
    f =O[atTop] (f+g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹,by norm_num,?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs,Pi.add_apply] at h ⊢
  calc _ = |f x|-2⁻¹*|f x| := by ring
       _ ≤ |f x|-|g x| := by linarith
       _ ≤ |(|f x|-|g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add,← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)
lemma Asymptotics.IsBigO.sq {α:Type*} [Preorder α] {f g:α → ℝ} (h:f =O[atTop] g) :
    (fun n ↦ f n^2) =O[atTop] (fun n => g n^2) := by
  simpa [pow_two] using h.mul h
lemma log_sq_isbigo_mul {a b:ℝ} (hb:0 < b) :
    (fun x ↦ Real.log x^2) =O[atTop] (fun x ↦ a+Real.log (x/b)^2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb
lemma log_add_div_isBigO_log (a:ℝ) {b:ℝ} (hb:0 < b) :
    (fun x ↦ Real.log ((x+a)/b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a/b) using 3 ; ring
lemma log_add_one_sub_log_le {x:ℝ} (hx:0 < x):nabla Real.log x ≤ x⁻¹ := by
  have l1:ContinuousOn Real.log (Icc x (x+1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1,_⟩ ; simp ; linarith
  have l2 t (ht:t ∈ Ioo x (x+1)):HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t,⟨ht1,_⟩,htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left,div_one] at htx
  rw [nabla,← htx,inv_le_inv₀ (by linarith) hx]
  exact ht1.le
lemma nabla_log_main:nabla Real.log =O[atTop] fun x ↦ 1/x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2:log x ≤ log (x+1) := log_le_log l1 (by linarith)
  simpa [nabla,abs_eq_self.mpr l1.le,abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1
lemma nabla_log {b:ℝ} (hb:0 < b) :
    nabla (fun x => Real.log (x/b)) =O[atTop] (fun x => 1/x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla,log_div (by linarith) (by linarith),log_div l2.ne.symm (by linarith),nabla] ; ring
lemma nnabla_mul_log_sq (a:ℝ) {b:ℝ} (hb:0 < b) :
    nabla (fun x => x*(a+Real.log (x/b)^2)) =O[atTop] (fun x => Real.log x^2) := by
  have l1:nabla (fun n => n*(a+Real.log (n/b)^2)) = fun n =>
      a+Real.log ((n+1)/b)^2 +
        (n*(Real.log ((n+1)/b)^2-Real.log (n/b)^2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4:(fun x => Real.log ((x+1)/b)+Real.log (x/b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2:(fun x:ℝ => x*(Real.log x*(1/x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5:(fun n ↦ n*(Real.log n*(1/n))) =O[atTop] (fun n ↦ (Real.log n)^2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)
  simp_rw [l1,_root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))
lemma nnabla_bound_aux1 (a:ℝ) {b:ℝ} (hb:0 < b) :
    Tendsto (fun x => x*(a+Real.log (x/b)^2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb
lemma nnabla_bound_aux2 (a:ℝ) {b:ℝ} (hb:0 < b) :
    ∀ᶠ x in atTop,0 < x*(a+Real.log (x/b)^2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)
lemma Real.log_eventually_gt_atTop (a:ℝ) :
    ∀ᶠ x in atTop,a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)
lemma norm_lt_norm_of_nonneg (x y:ℝ) (hx:0 ≤ x) (hxy:x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith
lemma nnabla_bound_aux {x:ℝ} (hx:0 < x) :
    nnabla (fun n ↦ 1/(n*((2*π)^2+Real.log (n/x)^2))) =O[atTop]
    (fun n ↦ 1/(Real.log n^2*n^2)) := by
  let d n:ℝ := n*((2*π)^2+Real.log (n/x)^2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1/d n) x_1) =O[atTop] _
  have l2:∀ᶠ n in atTop,0 < d n := (nnabla_bound_aux2 ((2*π)^2) hx)
  have l3:∀ᶠ n in atTop,0 < d (n+1) :=
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id).eventually l2
  have l1:∀ᶠ n:ℝ in atTop,
      nnabla (fun n ↦ 1/d n) n = (d (n+1)-d n)*(d n)⁻¹*(d (n+1))⁻¹ := by
    filter_upwards [l2,l3] with n l2 l3
    rw [nnabla,one_div,one_div,inv_sub_inv l2.ne.symm l3.ne.symm,div_eq_mul_inv,mul_inv,
      mul_assoc]
  have l4:(fun n => (d n)⁻¹) =O[atTop] (fun n => (n*(Real.log n)^2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0,eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5:(fun n => (d (n+1))⁻¹) =O[atTop] (fun n => (n*(Real.log n)^2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3:∀ᶠ n in atTop,d n ≤ d (n+1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2:1 ≤ n/x := (one_le_div hx).mpr hn
      have:0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2,l3,e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)
  have l6:(fun n => d (n+1)-d n) =O[atTop] (fun n => (Real.log n)^2) := by
    simpa [d,nabla] using! (nnabla_mul_log_sq ((2*π)^2) hx)
  apply EventuallyEq.trans_isBigO l1
  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2,Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp
lemma nnabla_bound (C:ℝ) {x:ℝ} (hx:0 < x) :
    nnabla (fun n => C/(1+(Real.log (n/x)/(2*π))^2)/n) =O[atTop]
    (fun n => (n^2*(Real.log n)^2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv,mul_inv,nnabla_mul,one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv,mul_pow,mul_comm] using nnabla_bound_aux hx
def chebyWith (C:ℝ) (f:ℕ → ℂ):Prop := ∀ n,cumsum (‖f ·‖) n ≤ C*n
def cheby (f:ℕ → ℂ):Prop := ∃ C,chebyWith C f
lemma cheby.bigO (h:cheby f):cumsum (‖f ·‖) =O[atTop] ((↑):ℕ → ℝ) := by
  have l1:0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C,hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs,abs_eq_self.mpr (l1 n)]
  simpa using hC n
lemma limiting_fourier_lim1_aux (hcheby:cheby f) (hx:0 < x) (C:ℝ) (hC:0 ≤ C) :
    Summable fun n ↦ ‖f n‖/↑n*(C/(1+(1/(2*π)*Real.log (↑n/x))^2)) := by
  let a (n:ℕ) := (C/(1+(Real.log (↑n/x)/(2*π))^2)/↑n)
  replace hcheby := hcheby.bigO
  have l1:shift (cumsum (‖f ·‖)) =O[atTop] (fun n:ℕ => (↑(n+1):ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2:shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n:ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1,by simpa using ⟨1,by tauto⟩⟩)
  have l5:BoundedAtFilter atTop (fun n:ℕ => C/(1+(Real.log (↑n/x)/(2*π))^2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have:0 ≤ 2^2*π^2+Real.log (n/x)^2 := by positivity
    simp only [norm_div,norm_mul,norm_eq_abs,abs_eq_self.mpr hC,norm_pow,
      abs_eq_self.mpr pi_nonneg,abs_eq_self.mpr this,Pi.one_apply,one_mem,
      CStarRing.norm_of_mem_unitary,mul_one,ge_iff_le,Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add,← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3:a =O[atTop] (fun n => 1/(n:ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n:ℕ => 1/(n:ℝ)) _)
  have l4:nnabla a =O[atTop] (fun n:ℕ => (n^2*(Real.log n)^2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla,a]
  simp_rw [div_mul_eq_mul_div,mul_div_assoc,one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx:1 ≤ x)
    have:x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have:∀ᶠ n:ℕ in atTop,x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1:0 < (n:ℝ) := by linarith
    have e2:1 ≤ n/x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx:2 ≤ x)
    have:(x:ℝ) ≠ 0 := by simp ; linarith
    have:Real.log x ≠ 0 := by
      have ll:2 ≤ (x:ℝ) := by simp [hx]
      simp
      grind
    field_simp
lemma limiting_fourier_lim1 (hcheby:cheby f) (ψ:W21) (hx:0 < x) :
    Tendsto (fun σ':ℝ ↦
        ∑' n,term f σ' n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*Real.log (n/x))) (𝓝[>] 1)
      (𝓝 (∑' n,f n/n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*Real.log (n/x)))) := by
  obtain ⟨C,hC⟩ := decay_bounds_cor ψ
  have:0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h:n = 0 <;> simp only [term,h,↓reduceIte,CharP.cast_eq_zero,div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ':1 < σ') n
    rw [norm_mul,← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h:n = 0 <;> simp only [nterm,h,↓reduceIte,CharP.cast_eq_zero,div_zero,le_refl]
    have:1 ≤ (n:ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le
lemma limiting_fourier_lim2_aux (x:ℝ) (C:ℝ) :
    Integrable (fun t ↦ max |x| 1*(C/(1+(t/(2*π))^2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict
lemma limiting_fourier_lim2 (A:ℝ) (ψ:W21) (hx:1 ≤ x) :
    Tendsto (fun σ' ↦ A*↑(x^(1-σ')) *
        ∫ u in Ici (-Real.log x),rexp (-u*(σ'-1))*𝓕 (ψ:ℝ → ℂ) (u/(2*π)))
      (𝓝[>] 1) (𝓝 (A*∫ u in Ici (-Real.log x),𝓕 (ψ:ℝ → ℂ) (u/(2*π)))) := by
  obtain ⟨C,hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h:Tendsto (fun σ':ℝ ↦ ofReal (x^(1-σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h:Tendsto (fun σ':ℝ ↦ x^(1-σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have:Tendsto (fun σ':ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have:Tendsto (fun σ':ℝ ↦ 1-σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1,h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : -Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg:0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul,ofReal_exp,ofReal_neg,ofReal_mul,ofReal_sub,ofReal_one,norm_exp,
          neg_re,mul_re,ofReal_re,sub_re,one_re,ofReal_im,sub_im,one_im,sub_self,mul_zero,
          sub_zero]
        have : -Real.log x*(σ'-1) ≤ t*(σ'-1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t*(σ'-1)) ≤ Real.log x*(σ'-1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1:σ'-1 ≤ 1 := by linarith
        have:0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs: |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x*1) = |x| := by
            simpa [mul_one,hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h:Tendsto (fun n ↦ ((rexp (-x*(n-1))):ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h:Continuous (fun n ↦ ((rexp (-x*(n-1))):ℂ)) by simpa using h.tendsto 1
      continuity
lemma limiting_fourier_lim3 (hG:ContinuousOn G {s | 1 ≤ s.re}) (ψ:CS 2 ℂ) (hx:1 ≤ x) :
    Tendsto (fun σ':ℝ ↦ ∫ t:ℝ,G (σ'+t*I)*ψ t*x^(t*I)) (𝓝[>] 1)
      (𝓝 (∫ t:ℝ,G (1+t*I)*ψ t*x^(t*I))) := by
  by_cases hh:tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀,ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh
  let wiSum:Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1:IsCompact wiSum := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_,?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2:wiSum ⊆ {s:ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3:ContinuousOn (‖G ·‖) wiSum := (hG.mono l2).norm
  have l4:wiSum.Nonempty := ⟨1+a₀*I,by simp [wiSum,mem_reProdIm,ha₀]⟩
  obtain ⟨z,-,hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a:ℝ):ℝ := MG*‖ψ a‖
  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h:v ∈ tsupport ψ
    · have r1:u+v*I ∈ wiSum := by simp [wiSum,mem_reProdIm,hu.1,hu.2,h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4:(x:ℂ) ≠ 0 := by simp ; linarith
      have r5:arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3:‖(x:ℂ)^(v*I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4,r5]
      simp_rw [norm_mul,r3,mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have:v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this,bound]
  · suffices h:Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1+t*I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx:1 < x) => by simp [hx.le])
lemma limiting_fourier (hcheby:cheby f)
    (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re})
    (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ')) (ψ:CS 2 ℂ) (hx:1 ≤ x) :
    ∑' n,f n/n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x)) -
      A*∫ u in Set.Ici (-log x),𝓕 (ψ:ℝ → ℂ) (u/(2*π)) =
      ∫ (t:ℝ),(G (1+t*I))*(ψ t)*x^(t*I) := by
  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)
lemma limiting_cor_aux {f:ℝ → ℂ}:Tendsto (fun x:ℝ ↦ ∫ t,f t*x^(t*I)) atTop (𝓝 0) := by
  have l1:∀ᶠ x:ℝ in atTop,∀ t:ℝ,x^(t*I) = exp (log x*t*I) := by
    filter_upwards [eventually_ne_atTop 0,eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx),ofReal_log hx'] ; ring_nf
  have l2:∀ᶠ x:ℝ in atTop,∫ t,f t*x^(t*I) = ∫ t,f t*exp (log x*t*I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))
  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x/(2*π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul,mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)
lemma limiting_cor (ψ:CS 2 ℂ) (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ')) (hcheby:cheby f)
    (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re}) :
    Tendsto (fun x:ℝ ↦ ∑' n,f n/n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x)) -
      A*∫ u in Set.Ici (-log x),𝓕 (ψ:ℝ → ℂ) (u/(2*π))) atTop (𝓝 0) := by
  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm
lemma smooth_urysohn (a b c d:ℝ) (h1:a < b) (h3:c < d):∃ Ψ:ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by
  obtain ⟨ψ,l1,l2,l3,l4,-⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ,l1,l2,l3,l4⟩
noncomputable def exists_trunc:trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ,h1.of_le (by norm_cast),h2⟩,h3,h4⟩
noncomputable def pp (a x:ℝ):ℝ := a^2*(x+1)^2+(1-a)*(1+a)
lemma pp_pos {a:ℝ} (ha:a ∈ Ioo (-1) 1) (x:ℝ):0 < pp a x := by
  simp only [pp]
  have:0 < 1-a := by linarith [ha.2]
  have:0 < 1+a := by linarith [ha.1]
  positivity
noncomputable def hh (a t:ℝ):ℝ := (t*(1+(a*log t)^2))⁻¹
noncomputable def hh' (a t:ℝ):ℝ :=-pp a (log t)*hh a t^2
lemma hh_nonneg (a:ℝ) {t:ℝ} (ht:0 ≤ t):0 ≤ hh a t := by dsimp only [hh] ; positivity
lemma hh_deriv (a:ℝ) {t:ℝ} (ht:t ≠ 0):HasDerivAt (hh a) (hh' a t) t := by
  have e1:t*(1+(a*log t)^2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5:HasDerivAt (fun t:ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4:HasDerivAt (fun t:ℝ => a*log t) (a*t⁻¹) t := l5.const_mul _
  have l3:HasDerivAt (fun t:ℝ => (a*log t)^2) (2*a^2*t⁻¹*log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2:HasDerivAt (fun t:ℝ => 1+(a*log t)^2) (2*a^2*t⁻¹*log t) t :=
    l3.const_add _
  have l1:HasDerivAt (fun t:ℝ => t*(1+(a*log t)^2))
      (1+2*a^2*log t+a^2*log t^2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh',pp,hh]; field_simp; ring
lemma hh_continuous (a:ℝ):ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht:0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt
lemma hh'_nonpos {a x:ℝ} (ha:a ∈ Ioo (-1) 1):hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh',neg_mul,Left.neg_nonpos_iff,ge_iff_le]
  positivity
lemma hh_antitone {a:ℝ} (ha:a ∈ Ioo (-1) 1):AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx:x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have:x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)
noncomputable def gg (x i:ℝ):ℝ := 1/i*(1+(1/(2*π)*log (i/x))^2)⁻¹
lemma gg_of_hh {x:ℝ} (hx:x ≠ 0) (i:ℝ):gg x i = x⁻¹*hh (1/(2*π)) (i/x) := by
  simp only [gg,hh]
  field_simp
lemma gg_le_one (i:ℕ):gg x i ≤ 1 := by
  by_cases hi:i = 0 <;> simp only [gg,hi,CharP.cast_eq_zero,div_zero,one_div,mul_inv_rev,
    zero_div,Real.log_zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    add_zero,inv_one,mul_one,zero_le_one]
  have l1:1 ≤ (i:ℝ) := by simp ; omega
  have l2:1 ≤ 1+(π⁻¹*2⁻¹*Real.log (↑i/x))^2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)
lemma one_div_two_pi_mem_Ioo:1/(2*π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1*1 < 2*π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi
lemma cancel_aux {C:ℝ} {f g:ℕ → ℝ} (hf:0 ≤ f) (hg:0 ≤ g)
    (hf':∀ n,cumsum f n ≤ C*n) (hg':Antitone g) (n:ℕ) :
    ∑ i ∈ Finset.range n,f i*g i ≤ g (n-1)*(C*n)+(C*(↑(n-1-1)+1)*g 0
      - C*(↑(n-1-1)+1)*g (n-1) -
    ((n-1-1) • (C*g 0)-∑ x ∈ Finset.range (n-1-1),C*g (x+1))) := by
  have l1 (n:ℕ) :
      (g n-g (n+1))*∑ i ∈ Finset.range (n+1),f i ≤ (g n-g (n+1))*(C*(n+1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n+1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x:ℕ):C*(↑(x+1)+1)-C*(↑x+1) = C := by simp ; ring
  have l3 (n:ℕ):0 ≤ cumsum f n := Finset.sum_nonneg' hf
  convert_to ∑ i ∈ Finset.range n,(g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts,sub_eq_add_neg,← Finset.sum_neg_distrib]
  simp_rw [← neg_smul,neg_sub,smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n-1),(C*(↑i+1)) • (g i-g (i+1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub',l2,smul_sub,smul_eq_mul,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_range]
    apply le_of_eq ; ring_nf
lemma sum_range_succ (a:ℕ → ℝ) (n:ℕ) :
    ∑ i ∈ Finset.range n,a (i+1) = (∑ i ∈ Finset.range (n+1),a i)-a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib,sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ,this] ; ring
lemma cancel_aux' {C:ℝ} {f g:ℕ → ℝ} (hf:0 ≤ f) (hg:0 ≤ g)
    (hf':∀ n,cumsum f n ≤ C*n) (hg':Antitone g) (n:ℕ) :
    ∑ i ∈ Finset.range n,f i*g i ≤
        C*n*g (n-1)
      + C*cumsum g (n-1-1+1)
      - C*(↑(n-1-1)+1)*g (n-1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul,← Finset.mul_sum,sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring
lemma cancel_main' {C:ℝ} {f g:ℕ → ℝ} (hf:0 ≤ f) (hf0:f 0 = 0) (hg:0 ≤ g)
    (hf':∀ n,cumsum f n ≤ C*n) (hg':Antitone g) (n:ℕ) :
    cumsum (f*g) n ≤ C*cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum,Finset.range_one,
    Finset.sum_singleton,hf0,Nat.cast_one,mul_one,Pi.zero_apply,Pi.mul_apply,zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n+2 => convert! cancel_aux' hf hg hf' hg' (n+2) using 1 ; simp [cumsum_succ] ; ring
lemma sum_le_integral {x₀:ℝ} {f:ℝ → ℝ} {n:ℕ} (hf:AntitoneOn f (Ioc x₀ (x₀+n)))
    (hfi:IntegrableOn f (Icc x₀ (x₀+n))) :
    (∑ i ∈ Finset.range n,f (x₀+↑(i+1))) ≤ ∫ x in x₀..x₀+n,f x := by
  cases n with simp only [Nat.cast_add,Nat.cast_one,CharP.cast_eq_zero,add_zero,
      lt_self_iff_false,not_false_eq_true,
    Ioc_eq_empty,Finset.range_zero,Nat.cast_add,Nat.cast_one,Finset.sum_empty,
    intervalIntegral.integral_same,le_refl] at hf ⊢
  | succ n =>
  have:Finset.range (n+1) = {0} ∪ Finset.Ico 1 (n+1) := by
    ext i ; by_cases hi:i = 0 <;> simp [hi] ; omega
  simp only [this,Finset.singleton_union,Finset.mem_Ico,nonpos_iff_eq_zero,one_ne_zero,
    lt_add_iff_pos_left,add_pos_iff,zero_lt_one,or_true,and_true,not_false_eq_true,
    Finset.sum_insert,CharP.cast_eq_zero,zero_add,ge_iff_le]
  have l4:IntervalIntegrable f volume x₀ (x₀+1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right,zero_le_one,uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx:x ∈ Ioc x₀ (x₀+1)):(fun x ↦ f (x₀+1)) x ≤ f x := by
    rcases hx with ⟨hx1,hx2⟩
    refine hf ⟨hx1,by linarith⟩ ⟨by linarith,by linarith⟩ hx2
  have l6:∫ x in x₀..x₀+1,f (x₀+1) = f (x₀+1) := by simp
  have l1:f (x₀+1) ≤ ∫ x in x₀..x₀+1,f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have:(Ioc x₀ (x₀+1))ᶜ ∩ Icc x₀ (x₀+1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff,Measure.restrict_apply measurableSet_Ioc.compl,this]
    simp
  have l2:AntitoneOn (fun x ↦ f (x₀+x)) (Icc 1 ↑(n+1)) := by
    intro u ⟨hu1,_⟩ v ⟨_,hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_,?_⟩ ⟨?_,?_⟩ ?_ <;> linarith
  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n+1) (fun x => f (x₀+x)) (by simp)
    (by simpa using l2)
  simp only [Nat.cast_add,Nat.cast_one,intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3
  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n+1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left,le_add_iff_nonneg_left,Nat.cast_nonneg,uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp
lemma hh_integrable_aux (ha:0 < a) (hb:0 < b) (hc:0 < c) :
    (IntegrableOn (fun t ↦ a*hh b (t/c)) (Ici 0)) ∧
    (∫ (t:ℝ) in Ioi 0,a*hh b (t/c) = a*c/b*π) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]
  let g (x:ℝ) := (a*c/b)*Real.arctan (b*log (x/c))
  let g₀ (x:ℝ) := if x = 0 then ((a*c/b)*(- (π/2))) else g x
  let g' (x:ℝ) := a*(x/c*(1+(b*Real.log (x/c))^2))⁻¹
  have l3 (x) (hx:0 < x):HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x):HasDerivAt (fun t => t/c) (1/c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx:0 < x):HasDerivAt (fun t => log (t/c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t/c) _ _ _  (l3 (x/c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx:0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx:0 < x) := (l5 x hx).arctan
  have l6 (x) (hx:0 < x):HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a*c/b) using 1
    simp only [g']
    field_simp
  have key (x) (hx:0 < x):HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy:0 < y)
    simp [g₀,hy.ne.symm]
  have k1:Tendsto g₀ atTop (𝓝 ((a*c/b)*(π/2))) := by
    have:g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy:0 < y)
      simp [g₀,hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id
  have k2:Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have:g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx:0 < x) ; simp [g₀,hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c*ε,by positivity,fun x hx1 hx2 => ⟨?_,?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right,norm_eq_abs,norm_div,abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc,mul_comm]
  have k3:ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx:0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀,hx.symm,hε]
  have k4:∀ x ∈ Ioi 0,0 ≤ g' x := by
    intro x (hx:0 < x) ; simp only [mul_inv_rev,inv_div,g'] ; positivity
  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev,inv_div,mul_neg,↓reduceIte,sub_neg_eq_add,g',g₀] at this ⊢
    convert this using 1 ; field_simp ; ring
lemma hh_integrable (ha:0 < a) (hb:0 < b) (hc:0 < c) :
    IntegrableOn (fun t ↦ a*hh b (t/c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1
lemma hh_integral (ha:0 < a) (hb:0 < b) (hc:0 < c) :
    ∫ (t:ℝ) in Ioi 0,a*hh b (t/c) = a*c/b*π :=
  hh_integrable_aux ha hb hc |>.2
lemma hh_integral':∫ t in Ioi 0,hh (1/(2*π)) t = 2*π^2 := by
  have := hh_integral (a := 1) (b := 1/(2*π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring
lemma bound_sum_log {C:ℝ} (hf0:f 0 = 0) (hf:chebyWith C f) {x:ℝ} (hx:1 ≤ x) :
    ∑' i,‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹ ≤
      C*(1+∫ t in Ioi 0,hh (1/(2*π)) t) := by
  let ggg (i:ℕ):ℝ := if i = 0 then 1 else gg x i
  have l0:x ≠ 0 := by linarith
  have l1 i:0 ≤ ggg i := by by_cases hi:i = 0 <;> simp only [gg,one_div,mul_inv_rev,hi,
    ↓reduceIte,zero_le_one,ggg] ; positivity
  have l2:Antitone ggg := by
    intro i j hij ; by_cases hi:i = 0 <;> by_cases hj:j = 0 <;> simp only [hj,↓reduceIte,hi,
      le_refl,ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3:0 ≤ C := by simpa [cumsum,hf0] using hf 1
  have l4:0 ≤ ∫ (t:ℝ) in Ioi 0,hh (π⁻¹*2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))
  have l5 {n:ℕ}:AntitoneOn (fun t ↦ x⁻¹*hh (1/(2*π)) (t/x)) (Ioc 0 n) := by
    intro u ⟨hu1,_⟩ v ⟨hv1,_⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv
  have l6 {n:ℕ}:IntegrableOn (fun t ↦ x⁻¹*hh (π⁻¹*2⁻¹) (t/x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n,‖f i‖*ggg i ≤ _
  · congr ; ext i
    by_cases hi:i = 0
    · simp [hi,hf0]
    · simp only [gg,hi,↓reduceIte,ggg]
      field_simp
  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum,gg_of_hh l0,one_div,mul_inv_rev,ggg]
  by_cases hn:n = 0
  · simp only [hn,Finset.range_zero,Finset.sum_empty] ; positivity
  replace hn:0 < n := by omega
  have:Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi:i = 0 <;> simp [hi,hn] ; omega
  simp only [this,Finset.singleton_union,Finset.mem_Ico,nonpos_iff_eq_zero,one_ne_zero,
    false_and,not_false_eq_true,Finset.sum_insert,↓reduceIte,add_le_add_iff_left,ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n,x⁻¹*hh (π⁻¹*2⁻¹) (↑x_1/x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have:i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range,add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹*hh (π⁻¹*2⁻¹) (t/x)) (n-1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n-1) x (fun t => x⁻¹*hh (π⁻¹*2⁻¹) (t)) l0]
  simp only [zero_div,intervalIntegral.integral_const_mul,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ l0,one_mul]
  have:(0:ℝ) ≤ ↑(n-1)/x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this,↓reduceIte,uIoc_of_le,smul_eq_mul,one_mul,ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx:0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1/(2*π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self
lemma bound_sum_log0 {C:ℝ} (hf:chebyWith C f) {x:ℝ} (hx:1 ≤ x) :
    ∑' i,‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹ ≤
      C*(1+∫ t in Ioi 0,hh (1/(2*π)) t) := by
  let f0 i := if i = 0 then 0 else f i
  have l1:chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi:i = 0 <;> simp [hi,f0]
  have l2 i:‖f i‖/i = ‖f0 i‖/i := by by_cases hi:i = 0 <;> simp [hi,f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx
lemma bound_sum_log' {C:ℝ} (hf:chebyWith C f) {x:ℝ} (hx:1 ≤ x) :
    ∑' i,‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹ ≤ C*(1+2*π^2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx
variable (f x) in
lemma summable_fourier_aux (ψ:W21) (i:ℕ) :
    ‖f i/i*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*Real.log (i/x))‖ ≤
      W21.norm ψ*(‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1/(2*π)*log (i/x)))
    (norm_nonneg (f i/i)) using 1
  · simp
  · change _ = _*(W21.norm ψ*_)
    simp only [W21.norm,mul_inv_rev,one_div,Complex.norm_div,RCLike.norm_natCast]
    ring
lemma summable_fourier (x:ℝ) (hx:0 < x) (ψ:W21) (hcheby:cheby f) :
    Summable fun i ↦ ‖f i/↑i*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*Real.log (↑i/x))‖ := by
  have l5:Summable fun i ↦ ‖f i‖/↑i*((1+(1/(2*↑π)*↑(Real.log (↑i/x)))^2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))
lemma bound_I1 (x:ℝ) (hx:0 < x) (ψ:W21) (hcheby:cheby f) :
    ‖∑' n,f n/n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x))‖ ≤
    W21.norm ψ • ∑' i,‖f i‖/i*(1+(1/(2*π)*log (i/x))^2)⁻¹ := by
  have l5:Summable fun i ↦ ‖f i‖/↑i*((1+(1/(2*↑π)*↑(Real.log (↑i/x)))^2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1:Summable fun i ↦ ‖f i/↑i*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*Real.log (↑i/x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6
lemma bound_I1' {C:ℝ} (x:ℝ) (hx:1 ≤ x) (ψ:W21) (hcheby:chebyWith C f) :
    ‖∑' n,f n/n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x))‖ ≤
      W21.norm ψ*C*(1+2*π^2) := by
  apply bound_I1 x (by linarith) ψ ⟨_,hcheby⟩ |>.trans
  rw [smul_eq_mul,mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)
lemma bound_I2 (x:ℝ) (ψ:W21) :
    ‖∫ u in Set.Ici (-log x),𝓕 (ψ:ℝ → ℂ) (u/(2*π))‖ ≤ W21.norm ψ*(2*π^2) := by
  have key a:‖𝓕 (ψ:ℝ → ℂ) (a/(2*π))‖ ≤ W21.norm ψ*(1+(a/(2*π))^2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi:0 ≤ 2*π := by simp [pi_nonneg]
  have l3:Integrable (fun a ↦ (1+(a/(2*π))^2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2:IntegrableOn (fun i ↦ W21.norm ψ*(1+(i/(2*π))^2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1:IntegrableOn (fun i ↦ ‖𝓕 (ψ:ℝ → ℂ) (i/(2*π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm,key] ; simp
  have l5:0 ≤ᵐ[volume] fun a ↦ (1+(a/(2*π))^2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1+x^2)⁻¹) (2*π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl
lemma bound_main {C:ℝ} (A:ℂ) (x:ℝ) (hx:1 ≤ x) (ψ:W21)
    (hcheby:chebyWith C f) :
    ‖∑' n,f n/n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x)) -
      A*∫ u in Set.Ici (-log x),𝓕 (ψ:ℝ → ℂ) (u/(2*π))‖ ≤
      W21.norm ψ*(C*(1+2*π^2)+‖A‖*(2*π^2)) := by
  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring
lemma limiting_cor_W21 (ψ:W21) (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ'))
    (hcheby:cheby f) (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re}) :
    Tendsto (fun x:ℝ ↦ ∑' n,f n/n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x)) -
      A*∫ u in Set.Ici (-log x),𝓕 (ψ:ℝ → ℂ) (u/(2*π))) atTop (𝓝 0) := by
  let S1 x (ψ:ℝ → ℂ) := ∑' (n:ℕ),f n/↑n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*Real.log (↑n/x))
  let S2 x (ψ:ℝ → ℂ) := ↑A*∫ (u:ℝ) in Ici (-Real.log x),𝓕 (ψ:ℝ → ℂ) (u/(2*π))
  let wiSum x ψ := S1 x ψ-S2 x ψ ; change Tendsto (fun x ↦ wiSum x ψ) atTop (𝓝 0)
  obtain g := exists_trunc
  let Ψ R := g.scale R*ψ
  have key R:Tendsto (fun x ↦ wiSum x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'
  obtain ⟨C,hcheby⟩ := hcheby
  have hC:0 ≤ C := by
    have:‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have:0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2:Tendsto (fun R ↦ W21.norm (ψ-Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C*(1+2*π^2)+‖(A:ℂ)‖*(2*π^2)
  obtain ⟨R,hRψ⟩ := (key2 ((ε/2)/(1+M)) (by positivity)).exists
  simp only [dist_zero_right,Real.norm_eq_abs,abs_eq_self.mpr W21.norm_nonneg] at hRψ key
  filter_upwards [eventually_ge_atTop 1,key R (ε/2) (by positivity)] with x hx key
  have key3:‖wiSum x (ψ-Ψ R)‖ < ε/2 := by
    have:‖wiSum x _‖ ≤ _*M := @bound_main f C A x hx (ψ-Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1+M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have:0 < 1+M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp
  have S1_sub_1 x:𝓕 (⇑ψ-⇑(Ψ R)) x = 𝓕 (ψ:ℝ → ℂ) x-𝓕 ⇑(Ψ R) x := by
    have l1:AEStronglyMeasurable (fun x_1:ℝ ↦ cexp (-(2*↑π*(↑x_1*↑x)*I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq',neg_mul,RCLike.inner_apply',conj_trivial,ofReal_neg,
      ofReal_mul,ofReal_ofNat,Pi.sub_apply,smul_eq_mul,mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R:W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]
  have S1_sub:S1 x (ψ-Ψ R) = S1 x ψ-S1 x (Ψ R) := by
    simp only [one_div,mul_inv_rev,S1_sub_1,mul_sub,S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_,hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_,hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this
  have S2_sub:S2 x (ψ-Ψ R) = S2 x ψ-S2 x (Ψ R) := by
    simp only [S1_sub_1,S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R:W21).integrable_fourier (by positivity) |>.restrict
  have S_sub:wiSum x (ψ-Ψ R) = wiSum x ψ-wiSum x (Ψ R) := by simp [wiSum,S1_sub,S2_sub] ; ring
  simpa [S_sub,Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)
lemma limiting_cor_schwartz (ψ:𝓢(ℝ,ℂ)) (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ'))
    (hcheby:cheby f) (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re}) :
    Tendsto (fun x:ℝ ↦ ∑' n,f n/n*𝓕 (ψ:ℝ → ℂ) (1/(2*π)*log (n/x)) -
      A*∫ u in Set.Ici (-log x),𝓕 (ψ:ℝ → ℂ) (u/(2*π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'
lemma fourier_surjection_on_schwartz (f:𝓢(ℝ,ℂ)):∃ g:𝓢(ℝ,ℂ),𝓕 g = f := by
  refine ⟨𝓕⁻ f,?_⟩
  exact FourierTransform.fourier_fourierInv_eq f
noncomputable def toSchwartz (f:ℝ → ℂ) (h1:ContDiff ℝ ∞ f)
    (h2:HasCompactSupport f):𝓢(ℝ,ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1:Continuous (fun x => ‖x‖^k*‖iteratedFDeriv ℝ n f x‖) := by
      have:ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2:HasCompactSupport (fun x ↦ ‖x‖^k*‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2
@[simp] lemma toSchwartz_apply (f:ℝ → ℂ) {h1 h2 x}:SchwartzMap.mk f h1 h2 x = f x := rfl
lemma comp_exp_support0 {Ψ:ℝ → ℂ} (hplus:closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0,Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))
lemma comp_exp_support1 {Ψ:ℝ → ℂ} (hplus:closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot,Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus
lemma comp_exp_support2 {Ψ:ℝ → ℂ} (hsupp:HasCompactSupport Ψ) :
    ∀ᶠ (x:ℝ) in atTop,(Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2
lemma comp_exp_support {Ψ:ℝ → ℂ} (hsupp:HasCompactSupport Ψ)
    (hplus:closure (Function.support Ψ) ⊆ Ioi 0):HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus,comp_exp_support2 hsupp⟩
lemma wiener_ikehara_smooth_aux (l0:Continuous Ψ) (hsupp:HasCompactSupport Ψ)
    (hplus:closure (Function.support Ψ) ⊆ Ioi 0) (x:ℝ) (hx:0 < x) :
    ∫ (u:ℝ) in Ioi (-Real.log x),↑(rexp u)*Ψ (rexp u) = ∫ (y:ℝ) in Ioi (1/x),Ψ y := by
  have l1:ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2:Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_:t ∈ Ioi (-log x)):HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4:ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5:IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6:IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg,Real.exp_log hx] using this
lemma wiener_ikehara_smooth_sub (h1:Integrable Ψ)
    (hplus:closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A*∫ (y:ℝ) in Ioi x⁻¹,Ψ y)-↑A*∫ (y:ℝ) in Ioi 0,Ψ y)
      atTop (𝓝 0) := by
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε
  have l1:Integrable (indicator (Ioi x⁻¹) (fun x:ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2:Integrable (indicator (Ioi 0) (fun x:ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi,← mul_sub,← integral_sub l1 l2]
  simp only [mul_eq_zero,ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]
  have hε':0 < ε⁻¹ := by positivity
  have hx:0 < x := by linarith
  have hx':0 < x⁻¹ := by positivity
  have hεx:x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε
  have l3:Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi,mem_union,mem_Ioc] ; constructor <;> intro h
    · simp [h,le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4:Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3,l5]
  simp only
  rw [add_comm,sub_add_cancel_left]
  by_cases ht:t ∈ Ioc 0 x⁻¹
  · simp only [ht,indicator_of_mem,neg_eq_zero]
    apply hh ; simp only [mem_Ioc,dist_zero_right,norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]
lemma wiener_ikehara_smooth (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ')) (hcheby:cheby f)
    (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re})
    (hsmooth:ContDiff ℝ ∞ Ψ) (hsupp:HasCompactSupport Ψ)
    (hplus:closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x:ℝ ↦ (∑' n,f n*Ψ (n/x))/x-A*∫ y in Set.Ioi 0,Ψ y)
      atTop (𝓝 0) := by
  let h (x:ℝ):ℂ := rexp (2*π*x)*Ψ (exp (2*π*x))
  have h1:ContDiff ℝ ∞ h := by
    have:ContDiff ℝ ∞ (fun x:ℝ => (rexp (2*π*x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2:HasCompactSupport h := by
    have:2*π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g,hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)
  have l1 {y} (hy:0 < y):y*Ψ y = 𝓕 g (1/(2*π)*Real.log y) := by
    simp only [one_div,mul_inv_rev,hg,toSchwartz,ofReal_exp,ofReal_mul,ofReal_ofNat,
      toSchwartz_apply,ofReal_inv,h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]
  have key := limiting_cor_schwartz g hf hcheby hG hG'
  have l2:∀ᶠ x in atTop,∑' (n:ℕ),f n/↑n*𝓕 g (1/(2*π)*Real.log (↑n/x)) =
      ∑' (n:ℕ),f n*Ψ (↑n/x)/x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn:n = 0
    · simp [hn,(comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have:(n:ℂ) ≠ 0 := by simpa using hn
    have:(x:ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div,ofReal_natCast]
    field_simp
  have l3:∀ᶠ x in atTop,↑A*∫ (u:ℝ) in Ici (-Real.log x),𝓕 g (u/(2*π)) =
      ↑A*∫ (y:ℝ) in Ioi x⁻¹,Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg,toSchwartz,ofReal_exp,ofReal_mul,ofReal_ofNat,toSchwartz_apply,
      ofReal_div,h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx
  have l4:Tendsto (fun x => (↑A*∫ (y:ℝ) in Ioi x⁻¹,Ψ y)-↑A*∫ (y:ℝ) in Ioi 0,Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus
  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4
lemma wiener_ikehara_smooth' (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ')) (hcheby:cheby f)
    (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re})
    (hsmooth:ContDiff ℝ ∞ Ψ) (hsupp:HasCompactSupport Ψ)
    (hplus:closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x:ℝ ↦ (∑' n,f n*Ψ (n/x))/x) atTop (nhds (A*∫ y in Set.Ioi 0,Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus
local instance {E:Type*}:Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩
lemma wiener_ikehara_smooth_real {f:ℕ → ℝ} {Ψ:ℝ → ℝ}
    (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ'))
    (hcheby:cheby f) (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re})
    (hsmooth:ContDiff ℝ ∞ Ψ) (hsupp:HasCompactSupport Ψ)
    (hplus:closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x:ℝ ↦ (∑' n,f n*Ψ (n/x))/x) atTop (nhds (A*∫ y in Set.Ioi 0,Ψ y)) := by
  let Ψ' := ofReal ∘ Ψ
  have l1:ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2:HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3:closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key
lemma interval_approx_inf (ha:0 < a) (hab:a < b) :
    ∀ᶠ ε in 𝓝[>] 0,∃ ψ:ℝ → ℝ,ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b-a-ε ≤ ∫ y in Ioi 0,ψ y := by
  have l1:Iio ((b-a)/3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin,l1] with ε (hε:0 < ε) (hε':ε < (b-a)/3)
  have l2:a < a+ε/2 := by simp [hε]
  have l3:b-ε/2 < b := by simp [hε]
  obtain ⟨ψ,h1,h2,h3,h4,h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ,h1,h2,?_,?_,?_⟩
  · simp [h5,hab.ne,Icc_subset_Ioi_iff hab.le,ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4:0 ≤ b-a-ε := by linarith
    have l5:Icc (a+ε/2) (b-ε/2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc,mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6:Icc (a+ε/2) (b-ε/2) ∩ Ioi 0 = Icc (a+ε/2) (b-ε/2) :=
      inter_eq_left.mpr l5
    have l7:∫ y in Ioi 0,indicator (Icc (a+ε/2) (b-ε/2)) 1 y = b-a-ε := by
      simp only [measurableSet_Icc,integral_indicator_one,measureReal_restrict_apply,l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8:IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp
lemma interval_approx_sup (ha:0 < a) (hab:a < b) :
    ∀ᶠ ε in 𝓝[>] 0,∃ ψ:ℝ → ℝ,ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0,ψ y ≤ b-a+ε := by
  have l1:Iio (a/2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin,l1] with ε (hε:0 < ε) (hε':ε < a/2)
  have l2:a-ε/2 < a := by linarith
  have l3:b < b+ε/2 := by linarith
  obtain ⟨ψ,h1,h2,h3,h4,h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ,h1,h2,?_,?_,?_⟩
  · have l4:a-ε/2 < b+ε/2 := by linarith
    have l5:ε/2 < a := by linarith
    simp [h5,l4.ne,Icc_subset_Ioi_iff l4.le,l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4:0 ≤ b-a+ε := by linarith
    have l5:Ioo (a-ε/2) (b+ε/2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6:Ioo (a-ε/2) (b+ε/2) ∩ Ioi 0 = Ioo (a-ε/2) (b+ε/2) := inter_eq_left.mpr l5
    have l7:∫ y in Ioi 0,indicator (Ioo (a-ε/2) (b+ε/2)) 1 y = b-a+ε := by
      simp only [measurableSet_Ioo,integral_indicator_one,measureReal_restrict_apply,l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8:IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp
lemma WI_summable {f:ℕ → ℝ} {g:ℝ → ℝ} (hg:HasCompactSupport g) (hx:0 < x) :
    Summable (fun n => f n*g (n/x)) := by
  obtain ⟨M,hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M*x),fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩
lemma WI_sum_le {f:ℕ → ℝ} {g₁ g₂:ℝ → ℝ} (hf:0 ≤ f) (hg:g₁ ≤ g₂) (hx:0 < x)
    (hg₁:HasCompactSupport g₁) (hg₂:HasCompactSupport g₂) :
    (∑' n,f n*g₁ (n/x))/x ≤ (∑' n,f n*g₂ (n/x))/x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)
lemma WI_sum_Iab_le {f:ℕ → ℝ} (hpos:0 ≤ f) {C:ℝ} (hcheby:chebyWith C f) (hb:0 < b) (hxb:2/b < x) :
    (∑' n,f n*indicator (Ico a b) 1 (n/x))/x ≤ C*2*b := by
  have hb':0 < 2/b := by positivity
  have hx:0 < x := by linarith
  have hxb':2 < x*b := (div_lt_iff₀ hb).mp hxb
  have l1 (i:ℕ) (hi:i ∉ Finset.range ⌈b*x⌉₊):f i*indicator (Ico a b) 1 (i/x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i:ℕ) (_:i ∈ Finset.range ⌈b*x⌉₊):f i*indicator (Ico a b) 1 (i/x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i*1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi:(i/x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1,div_le_iff₀ hx,mul_assoc,mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b*x⌉₊ ; simp only [norm_real,norm_eq_abs] at this ; apply this.trans
  have:0 ≤ C := by have := hcheby 1 ; simp only [cumsum,Finset.range_one,norm_real,
    Finset.sum_singleton,Nat.cast_one,mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith
lemma WI_sum_Iab_le' {f:ℕ → ℝ} (hpos:0 ≤ f) {C:ℝ} (hcheby:chebyWith C f) (hb:0 < b) :
    ∀ᶠ x:ℝ in atTop,(∑' n,f n*indicator (Ico a b) 1 (n/x))/x ≤ C*2*b := by
  filter_upwards [eventually_gt_atTop (2/b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx
lemma le_of_eventually_nhdsWithin {a b:ℝ} (h:∀ᶠ c in 𝓝[>] b,a ≤ c):a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key:∀ᶠ c in 𝓝[>] b,c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d,isOpen_Iio,hd,inter_subset_left⟩
  obtain ⟨x,h1,h2⟩ := (h.and key).exists
  linarith
lemma ge_of_eventually_nhdsWithin {a b:ℝ} (h:∀ᶠ c in 𝓝[<] b,c ≤ a):b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key:∀ᶠ c in 𝓝[<] b,c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d,isOpen_Ioi,hd,inter_subset_left⟩
  obtain ⟨x,h1,h2⟩ := (h.and key).exists
  linarith
lemma WI_tendsto_aux (a b:ℝ) {A:ℝ} (hA:0 < A) :
    Tendsto (fun c => c/A-(b-a)) (𝓝[>] (A*(b-a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A*ε,by positivity,?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq,dist_zero_right,Real.norm_eq_abs] at hx2 ⊢
    have: |x/A-(b-a)| = |x-A*(b-a)|/A := by
      rw [← abs_eq_self.mpr hA.le,← abs_div,abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this,div_lt_iff₀' hA]
lemma WI_tendsto_aux' (a b:ℝ) {A:ℝ} (hA:0 < A) :
    Tendsto (fun c => (b-a)-c/A) (𝓝[<] (A*(b-a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A*ε,by positivity,?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq,dist_zero_right,norm_eq_abs] at hx2 ⊢
    have: |(b-a)-x/A| = |A*(b-a)-x|/A := by
      rw [← abs_eq_self.mpr hA.le,← abs_div,abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this,div_lt_iff₀' hA,← neg_sub,abs_neg]
lemma residue_nonneg {f:ℕ → ℝ} (hpos:0 ≤ f)
    (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby:cheby fun n ↦ ↑(f n))
    (hG:ContinuousOn G {s | 1 ≤ s.re}) (hG':EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s-↑A/(s-1)) {s | 1 < s.re}):0 ≤ A := by
  let wiSum (g:ℝ → ℝ) (x:ℝ) := (∑' n,f n*g (n/x))/x
  have hSnonneg {g:ℝ → ℝ} (hg:0 ≤ g):∀ᶠ x:ℝ in atTop,0 ≤ wiSum g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε,ψ,h1,h2,h3,h4,-⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2:0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1:∀ᶠ x in atTop,0 ≤ wiSum ψ x := hSnonneg l2
  have l3:0 ≤ A*∫ (y:ℝ) in Ioi 0,ψ y := ge_of_tendsto key l1
  have l4:0 < ∫ (y:ℝ) in Ioi 0,ψ y := by
    have r1:0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2:IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3:Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4:Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff,r3,true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5:1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this
lemma WienerIkeharaInterval {f:ℕ → ℝ} (hpos:0 ≤ f) (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ'))
    (hcheby:cheby f) (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re}) (ha:0 < a) (hb:a ≤ b) :
    Tendsto (fun x:ℝ ↦ (∑' n,f n*(indicator (Ico a b) 1 (n/x)))/x) atTop (nhds (A*(b-a))) := by
  by_cases hab:a = b
  · simp [hab]
  replace hb:a < b := lt_of_le_of_ne hb hab ; clear hab
  let wiSum (g:ℝ → ℝ) (x:ℝ) :=  (∑' n,f n*g (n/x))/x
  have hSnonneg {g:ℝ → ℝ} (hg:0 ≤ g):∀ᶠ x:ℝ in atTop,0 ≤ wiSum g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA:0 ≤ A := residue_nonneg hpos hf hcheby hG hG'
  let Iab:ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (wiSum Iab) atTop (𝓝 (A*(b-a)))
  have hIab:HasCompactSupport Iab := by simpa [Iab,HasCompactSupport,tsupport,hb.ne] using isCompact_Icc
  have Iab_nonneg:∀ᶠ x:ℝ in atTop,0 ≤ wiSum Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2:IsBoundedUnder (· ≤ ·) atTop (wiSum Iab) := by
    obtain ⟨C,hC⟩ := hcheby ; exact ⟨C*2*b,WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3:IsBoundedUnder (· ≥ ·) atTop (wiSum Iab) := ⟨0,Iab_nonneg⟩
  have Iab0:IsCoboundedUnder (· ≥ ·) atTop (wiSum Iab) := Iab2.isCoboundedUnder_ge
  have Iab1:IsCoboundedUnder (· ≤ ·) atTop (wiSum Iab) := Iab3.isCoboundedUnder_le
  have sup_le:limsup (wiSum Iab) atTop ≤ A*(b-a) := by
    have l_sup:∀ᶠ ε in 𝓝[>] 0,limsup (wiSum Iab) atTop ≤ A*(b-a+ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ,h1,h2,h3,h4,h6⟩
      have l1:Tendsto (wiSum ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6:wiSum Iab ≤ᶠ[atTop] wiSum ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5:IsBoundedUnder (· ≤ ·) atTop (wiSum ψ) := l1.isBoundedUnder_le
      have l3:limsup (wiSum Iab) atTop ≤ limsup (wiSum ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key:0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx
  have le_inf:A*(b-a) ≤ liminf (wiSum Iab) atTop := by
    have l_inf:∀ᶠ ε in 𝓝[>] 0,A*(b-a-ε) ≤ liminf (wiSum Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ,h1,h2,h3,h5,h6⟩
      have l1:Tendsto (wiSum ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2:wiSum ψ ≤ᶠ[atTop] wiSum Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4:IsBoundedUnder (· ≥ ·) atTop (wiSum ψ) := l1.isBoundedUnder_ge
      have l3:liminf (wiSum ψ) atTop ≤ liminf (wiSum Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key:0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx
  have:liminf (wiSum Iab) atTop ≤ limsup (wiSum Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith
lemma lt_ceil_mul_iff (hx:0 < x):n < ⌈b*x⌉₊ ↔ n/x < b := by
  rw [div_lt_iff₀ hx,Nat.lt_ceil]
lemma ceil_mul_le_iff (hx:0 < x):⌈a*x⌉₊ ≤ n ↔ a ≤ n/x := by
  rw [le_div_iff₀ hx,Nat.ceil_le]
lemma mem_Ico_iff_div (hx:0 < x):n ∈ Finset.Ico ⌈a*x⌉₊ ⌈b*x⌉₊ ↔ n/x ∈ Ico a b := by
  rw [Finset.mem_Ico,mem_Ico,ceil_mul_le_iff hx,lt_ceil_mul_iff hx]
lemma tsum_indicator {f:ℕ → ℝ} (hx:0 < x) :
    ∑' n,f n*(indicator (Ico a b) 1 (n/x)) = ∑ n ∈ Finset.Ico ⌈a*x⌉₊ ⌈b*x⌉₊,f n := by
  have l1:∀ n ∉ Finset.Ico ⌈a*x⌉₊ ⌈b*x⌉₊,f n*indicator (Ico a b) 1 (↑n/x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]
lemma WienerIkeharaInterval_discrete {f:ℕ → ℝ} (hpos:0 ≤ f) (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ'))
    (hcheby:cheby f) (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re}) (ha:0 < a) (hb:a ≤ b) :
    Tendsto (fun x:ℝ ↦ (∑ n ∈ Finset.Ico ⌈a*x⌉₊ ⌈b*x⌉₊,f n)/x) atTop (nhds (A*(b-a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]
lemma WienerIkeharaInterval_discrete' {f:ℕ → ℝ} (hpos:0 ≤ f) (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ'))
    (hcheby:cheby f) (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re}) (ha:0 < a) (hb:a ≤ b) :
    Tendsto (fun N:ℕ ↦ (∑ n ∈ Finset.Ico ⌈a*N⌉₊ ⌈b*N⌉₊,f n)/N) atTop (nhds (A*(b-a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop
lemma tendsto_mul_ceil_div :
    Tendsto (fun (p:ℝ × ℕ) => ⌈p.1*p.2⌉₊/(p.2:ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1:∀ᶠ ε:ℝ in 𝓝[>] 0,ε ∈ Ioo 0 (δ/2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2:∀ᶠ N:ℕ in atTop,1 ≤ δ/2*N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε,N) ⟨⟨hε,h1⟩,h2⟩ ; dsimp only at *
  have l3:0 < (N:ℝ) := by
    simp only [Nat.cast_pos,Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5:0 ≤ ε*↑N := by positivity
  have l6:ε*N ≤ δ/2*N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right,norm_div,RCLike.norm_natCast,div_lt_iff₀ l3,gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring
noncomputable def wiSum (f:ℕ → 𝕜) (ε:ℝ) (N:ℕ):𝕜 := (∑ n ∈ Finset.Ico ⌈ε*N⌉₊ N,f n)/N
lemma S_sub_S {f:ℕ → 𝕜} {ε:ℝ} {N:ℕ} (hε:ε ≤ 1):wiSum f 0 N-wiSum f ε N = cumsum f ⌈ε*N⌉₊/N := by
  have hceilN:⌈ε*N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1:Finset.range N = Finset.range ⌈ε*N⌉₊ ∪ Finset.Ico ⌈ε*N⌉₊ N := by
    ext n
    simp only [Finset.mem_range,Finset.mem_union,Finset.mem_Ico]
    omega
  have r2:Disjoint (Finset.range ⌈ε*N⌉₊) (Finset.Ico ⌈ε*N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [wiSum,r1,Finset.sum_union r2,cumsum,add_div]
lemma tendsto_S_S_zero {f:ℕ → ℝ} (hpos:0 ≤ f) (hcheby:cheby f) :
    TendstoUniformlyOnFilter (wiSum f) (wiSum f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C,hC⟩ := hcheby
  have l1:∀ᶠ (p:ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop,C*⌈p.1*p.2⌉₊/p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc',mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have:Ioc 0 1 ∈ 𝓝[>] (0:ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1,Eventually.prod_inl this _] with (ε,N) h1 h2
  have l2:‖cumsum f ⌈ε*↑N⌉₊/↑N‖ ≤ C*⌈ε*N⌉₊/N := by
    have r1 := hC ⌈ε*N⌉₊
    have r2:0 ≤ cumsum f ⌈ε*N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real,norm_of_nonneg (hpos _),norm_div,
      norm_of_nonneg r2,Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1
lemma WienerIkeharaTheorem' {f:ℕ → ℝ} (hpos:0 ≤ f)
    (hf:∀ (σ':ℝ),1 < σ' → Summable (nterm f σ'))
    (hcheby:cheby f) (hG:ContinuousOn G {s | 1 ≤ s.re})
    (hG':Set.EqOn G (fun s ↦ LSeries f s-A/(s-1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N/N) atTop (𝓝 A) := by
  convert_to Tendsto (wiSum f 0) atTop (𝓝 A) ; · ext N ; simp [wiSum,cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0:Ioc 0 1 ∈ 𝓝[>] (0:ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have:Tendsto (fun ε:ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A
lemma vonMangoldt_cheby:cheby Λ := by
  use Real.log 4+4
  intro N
  by_cases! h:N = 0
  · simp [h,cumsum]
  simp only [cumsum,norm_real,norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h,(by simp:N-1 = ⌊(N:ℝ)-1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith
end PNTX_Wiener
section PNTX_Conseq
section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev
lemma Asymptotics.IsEquivalent.add_isLittleO'' {α:Type*} {β:Type*} [NormedAddCommGroup β]
    {u:α → β} {v:α → β} {w:α → β} {l:Filter α}
    (huv:Asymptotics.IsEquivalent l u v) (hwu:(u-w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu
lemma isLittleO_sqrt_mul_log:(fun x:ℝ ↦ x.sqrt*x.log) =o[atTop] _root_.id := by
  have:(fun x:ℝ ↦ x.sqrt*x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1/2) using 2 with x
      rw [div_sqrt,sqrt_eq_rpow]
  exact this
end PNTConseq
end PNTX_Conseq
namespace Fact727AP
open Filter Real
open ArithmeticFunction hiding log
open scoped Topology
private lemma WeakPNT_AP {q a:ℕ} (hq:q ≥ 1) (ha:a.Coprime q) (ha':a < q) :
    Tendsto (fun N ↦ cumsum (fun n ↦ if n % q = a then vonMangoldt n else 0) N/N)
      atTop (𝓝 (1/q.totient)) := by
  have:NeZero q := ⟨by omega⟩
  let F := vonMangoldt.residueClass (a:ZMod q)
  have hpos:0 ≤ F := fun n => vonMangoldt.residueClass_nonneg _ _
  have hle (n:ℕ):F n ≤ vonMangoldt n := vonMangoldt.residueClass_le _ _
  have habs (n:ℕ):‖(F n:ℂ)‖ ≤ ‖(vonMangoldt n:ℂ)‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpos _),
      abs_of_nonneg vonMangoldt_nonneg] using hle n
  have hcheb:cheby (fun n => (F n:ℂ)) := by
    obtain ⟨C,hC⟩ := vonMangoldt_cheby
    exact ⟨C,fun N => (Finset.sum_le_sum fun n _ => habs n).trans (hC N)⟩
  have hsum (σ:ℝ) (hσ:1 < σ):Summable (nterm (fun n => (F n:ℂ)) σ) := by
    have hbase:Summable (nterm (fun n => (vonMangoldt n:ℂ)) σ) := by
      simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ hσ).norm
    apply Summable.of_nonneg_of_le _ _ hbase
    · intro n; simp only [nterm]; split <;> positivity
    · intro n; simp only [nterm]; split <;> first | exact le_rfl | exact div_le_div_of_nonneg_right (habs n) (by positivity)
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hres:Set.EqOn (vonMangoldt.LFunctionResidueClassAux (a:ZMod q))
      (fun s:ℂ => LSeries (fun n => (F n:ℂ)) s-((1/(q.totient:ℝ):ℝ):ℂ)/(s-1))
      {s | 1 < s.re} := by
    simpa [F,one_div] using vonMangoldt.eqOn_LFunctionResidueClassAux hu
  have ht := WienerIkeharaTheorem' hpos hsum hcheb
    (vonMangoldt.continuousOn_LFunctionResidueClassAux (a:ZMod q)) hres
  have he (n:ℕ):F n = (if n % q = a then vonMangoldt n else 0) := by
    simp [F,vonMangoldt.residueClass,Set.indicator_apply,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha']
  simpa only [cumsum,he] using ht
open ArithmeticFunction hiding log
open _root_.Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev
lemma tendsto_floor_add_one_div_self:Tendsto (fun x:ℝ ↦ (⌊x⌋₊+1:ℝ)/x) atTop (nhds 1) := by
  have h := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have h':IsEquivalent atTop (fun x:ℝ ↦ (⌊x⌋₊:ℝ)+1) _root_.id :=
    h.add_isLittleO (isLittleO_const_id_atTop 1)
  rwa [isEquivalent_iff_tendsto_one
    (by filter_upwards [eventually_gt_atTop 0] with x hx a; simp only [_root_.id] at a; linarith)] at h'
lemma isTheta_self_div_const {c:ℝ} (hc:c ≠ 0):(fun x:ℝ ↦ x) =Θ[atTop] fun x ↦ x/c := by
  have:(fun x:ℝ ↦ x/c) = fun x ↦ c⁻¹*x := by ext x; ring
  exact this ▸ (isTheta_const_mul_left (inv_ne_zero hc)).mpr (isTheta_refl ..) |>.symm
lemma filter_prime_Iic_eq_Icc (n:ℕ):filter Prime (Iic n) = filter Prime (Icc 1 n) := by
  ext p; simp only [mem_filter,mem_Iic,mem_Icc,and_congr_left_iff]
  exact fun hp ↦ ⟨fun h ↦ ⟨hp.one_lt.le,h⟩,fun ⟨_,h⟩ ↦ h⟩
lemma Icc_zero_eq_insert (n:ℕ):Icc 0 n = insert 0 (Icc 1 n) := by
  ext m; simp [mem_Icc]; omega
set_option maxHeartbeats 750000 in
lemma chebyshev_asymptotic_pnt
    {q:ℕ} {a:ℕ} (hq:q ≥ 1) (ha:a.Coprime q) (ha':a < q) :
    (fun x ↦ ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊),if p % q = a then log p else 0) ~[atTop]
      fun x ↦ x/q.totient := by
  let ψ_aq:ℝ → ℝ := fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,if n % q = a then Λ n else 0
  have htot_pos:(0:ℝ) < q.totient := cast_pos.mpr (totient_pos.mpr hq)
  have hψ_equiv:ψ_aq ~[atTop] fun x ↦ x/q.totient := by
    have hW := WeakPNT_AP hq ha ha'
    simp only [cumsum,← Iio_eq_range] at hW
    have hψ_eq x:ψ_aq x = ∑ n ∈ Iio (⌊x⌋₊+1),if n % q = a then Λ n else 0 := by
      simp only [ψ_aq,show Icc 1 ⌊x⌋₊ = (Iio (⌊x⌋₊+1)).filter (1 ≤ ·) by
        ext n; simp [mem_Icc,mem_filter]; tauto,sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      by_cases hn:1 ≤ n <;> simp only [hn,↓reduceIte]
      push Not at hn; interval_cases n; simp
    refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 1] with x hx; exact div_ne_zero (by linarith) htot_pos.ne'
    have hlim1:Tendsto (fun x:ℝ ↦ (∑ n ∈ Iio (⌊x⌋₊+1),if n % q = a then Λ n else 0) /
        (⌊x⌋₊+1:ℝ)) atTop (nhds (1/q.totient)) := by
      have heq:(fun x:ℝ ↦ (∑ n ∈ Iio (⌊x⌋₊+1),if n % q = a then Λ n else 0) /
          (⌊x⌋₊+1:ℝ)) = (fun N ↦ (∑ n ∈ Iio N,if n % q = a then Λ n else 0)/N) ∘
          (fun x:ℝ ↦ ⌊x⌋₊+1) := by ext x; simp [Function.comp_apply]
      exact heq ▸ hW.comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    have hgoal_eq:(ψ_aq/fun x ↦ x/(q.totient:ℝ)) =
        fun x ↦ ψ_aq x/x*q.totient := by ext x; simp only [Pi.div_apply,div_div_eq_mul_div]; ring
    rw [hgoal_eq,show (1:ℝ) = 1/q.totient*1*q.totient by field_simp]
    refine Tendsto.mul ?_ tendsto_const_nhds
    have heq':(fun x ↦ ψ_aq x/x) =ᶠ[atTop]
        fun x ↦ (∑ n ∈ Iio (⌊x⌋₊+1),if n % q = a then Λ n else 0)/(⌊x⌋₊+1:ℝ)*((⌊x⌋₊+1:ℝ)/x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [hψ_eq]; field_simp
    exact Tendsto.congr' heq'.symm (hlim1.mul tendsto_floor_add_one_div_self)
  refine hψ_equiv.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2*x.sqrt*x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1,one_pos,eventually_atTop.mpr ⟨2,fun x hx ↦ ?_⟩⟩
    simp only [Pi.sub_apply,norm_eq_abs,one_mul]
    have hdiff_nonneg:0 ≤ ψ_aq x-∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊),if p % q = a then log p else 0 := by
      simp only [ψ_aq,sub_nonneg]
      calc (∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊),if p % q = a then log p else (0:ℝ))
          ≤ ∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊),if p % q = a then Λ p else (0:ℝ) :=
            sum_le_sum fun p hp ↦ by split_ifs <;> simp [vonMangoldt_apply_prime (mem_filter.mp hp).2]
        _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊,if n % q = a then Λ n else (0:ℝ) :=
            sum_le_sum_of_subset_of_nonneg
              (fun p hp ↦ by simp only [mem_filter,mem_Iic,mem_Icc] at hp ⊢; exact ⟨hp.2.one_lt.le,hp.1⟩)
              (fun n _ _ ↦ by split_ifs <;> [exact vonMangoldt_nonneg; rfl])
    have hdiff_le:ψ_aq x-(∑ p ∈ filter Nat.Prime (Iic ⌊x⌋₊),if p % q = a then log p else (0:ℝ)) ≤ ψ x-θ x := by
      simp only [ψ_aq,Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc]
      conv_rhs => rw [Icc_zero_eq_insert,sum_insert (by simp:(0:ℕ) ∉ Icc 1 ⌊x⌋₊),
        show Λ 0 = 0 by simp only [ArithmeticFunction.map_zero],zero_add,
        show filter Nat.Prime (insert 0 (Icc 1 ⌊x⌋₊)) = filter Nat.Prime (Icc 1 ⌊x⌋₊) by
          simp [filter_insert,Nat.not_prime_zero]]
      rw [filter_prime_Iic_eq_Icc,← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime,
        show (∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊),if p % q = a then log p else (0:ℝ)) =
          ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊),if p % q = a then Λ p else (0:ℝ) from
          sum_congr rfl fun p hp ↦ by simp only [mem_filter] at hp; split_ifs <;> simp [vonMangoldt_apply_prime hp.2],
        ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime,
        show (∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊),Λ p) = ∑ p ∈ filter Nat.Prime (Icc 1 ⌊x⌋₊),log p from
          sum_congr rfl fun p hp ↦ vonMangoldt_apply_prime (mem_filter.mp hp).2]
      have h1:(∑ n ∈ (Icc 1 ⌊x⌋₊).filter (¬Nat.Prime ·),if n % q = a then Λ n else (0:ℝ)) ≤
          ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (¬Nat.Prime ·),Λ n :=
        sum_le_sum fun n _ ↦ by split_ifs <;> [exact le_refl _; exact vonMangoldt_nonneg]
      linarith
    rw [abs_of_nonneg hdiff_nonneg,abs_of_nonneg (by bound)]
    exact hdiff_le.trans ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)))
  · simpa only [mul_assoc] using
      (isLittleO_sqrt_mul_log.const_mul_left 2).trans_isTheta (isTheta_self_div_const htot_pos.ne')
end Fact727AP

-- KummerTransition
-- 用各位进位判断相邻两项之间素因子的增减。
section
namespace Erdos730
namespace KummerTransition
open Finset
def SelCarAt (p t i:ℕ):Prop :=
  p^i ≤ t % p^i+t % p^i
instance selfCarryAtDecidable (p t i:ℕ):Decidable (SelCarAt p t i) := by
  unfold SelCarAt
  infer_instance
def NoSelCar (p t:ℕ):Prop :=
  ∀ i,0 < i → ¬SelCarAt p t i
def LoHfDs (p t:ℕ):Prop :=
  ∀ d ∈ p.digits t,d ≤ (p-1)/2
lemma facCenBinEqCarCnt
    {p t b:ℕ} (hp:p.Prime) (hb:Nat.log p (2*t) < b) :
    t.centralBinom.factorization p =
      #{i ∈ Finset.Ico 1 b | SelCarAt p t i} := by
  classical
  simpa only [Nat.centralBinom,two_mul,SelCarAt] using
    (Nat.factorization_choose' (n := t) (k := t) hp (by simpa [two_mul] using hb))
lemma two_mul_paperHalf_add_one {p:ℕ} (hpodd:Odd p) :
    2*((p-1)/2)+1 = p := by
  have h := Nat.two_mul_div_two_add_one_of_odd hpodd
  omega
lemma two_mul_ofDigits_lt_pow_length
    {p:ℕ} (hpodd:Odd p) (l:List ℕ)
    (hl:∀ d ∈ l,d ≤ (p-1)/2) :
    2*Nat.ofDigits p l < p^l.length := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
      have hd:2*d+1 ≤ p := by
        have hd' := hl d (by simp)
        have hpform := two_mul_paperHalf_add_one hpodd
        omega
      have htail:∀ e ∈ l,e ≤ (p-1)/2 := by
        intro e he
        exact hl e (by simp [he])
      have hih := ih htail
      rw [Nat.ofDigits_cons,List.length_cons,pow_succ']
      rw [Nat.lt_iff_add_one_le]
      calc
        2*(d+p*Nat.ofDigits p l)+1 =
            (2*d+1)+p*(2*Nat.ofDigits p l) := by ring
        _ ≤ p+p*(2*Nat.ofDigits p l) :=
          Nat.add_le_add_right hd _
        _ = p*(2*Nat.ofDigits p l+1) := by ring
        _ ≤ p*p^l.length := by
          exact Nat.mul_le_mul_left p (Nat.lt_iff_add_one_le.mp hih)
lemma powMulGetEleLeOfDs
    (p:ℕ) (l:List ℕ) (j:ℕ) (hj:j < l.length) :
    p^j*l[j] ≤ Nat.ofDigits p l := by
  induction l generalizing j with
  | nil => simp at hj
  | cons d l ih =>
      cases j with
      | zero =>
          simp only [pow_zero,one_mul,List.getElem_cons_zero,Nat.ofDigits_cons]
          exact Nat.le_add_right _ _
      | succ j =>
          have hj':j < l.length := by simpa using hj
          have hih := ih j hj'
          simp only [List.getElem_cons_succ,pow_succ',Nat.ofDigits_cons]
          calc
            p*p^j*l[j] = p*(p^j*l[j]) := by ring
            _ ≤ p*Nat.ofDigits p l := Nat.mul_le_mul_left p hih
            _ ≤ d+p*Nat.ofDigits p l := Nat.le_add_left _ _
lemma noSelCarOfLoHfDs
    {p t:ℕ} (hp:p.Prime) (hpodd:Odd p)
    (ht:LoHfDs p t):NoSelCar p t := by
  intro i hi
  rw [SelCarAt,not_le]
  rw [Nat.self_mod_pow_eq_ofDigits_take i t hp.two_le]
  have htake:∀ d ∈ (p.digits t).take i,d ≤ (p-1)/2 := by
    intro d hd
    exact ht d (List.mem_of_mem_take hd)
  have hshort := two_mul_ofDigits_lt_pow_length hpodd _ htake
  simpa [two_mul] using hshort.trans_le
    (Nat.pow_le_pow_right hp.one_le (List.length_take_le i (p.digits t)))
lemma loHfDsOfNoSelCar
    {p t:ℕ} (hp:p.Prime) (hpodd:Odd p)
    (ht:NoSelCar p t):LoHfDs p t := by
  intro d hd
  obtain ⟨j,hj,rfl⟩ := (List.mem_iff_getElem.mp hd)
  by_contra hlarge
  have hdlarge:(p-1)/2 < (p.digits t)[j] := Nat.lt_of_not_ge hlarge
  have hp_le_two_digit:p ≤ 2*(p.digits t)[j] := by
    have hpform := two_mul_paperHalf_add_one hpodd
    omega
  have hjtake:j < ((p.digits t).take (j+1)).length := by
    simp [List.length_take,hj]
  have hget:((p.digits t).take (j+1))[j] = (p.digits t)[j] := by
    simp [List.getElem_take]
  have hlower := powMulGetEleLeOfDs p ((p.digits t).take (j+1)) j hjtake
  rw [hget] at hlower
  have hprefix :
      2*Nat.ofDigits p ((p.digits t).take (j+1)) < p^(j+1) := by
    have := ht (j+1) (by omega)
    rw [SelCarAt,not_le] at this
    simpa [Nat.self_mod_pow_eq_ofDigits_take (j+1) t hp.two_le,two_mul] using this
  have hcontra:p^(j+1) ≤
      2*Nat.ofDigits p ((p.digits t).take (j+1)) := by
    calc
      p^(j+1) = p^j*p := by rw [pow_succ]
      _ ≤ p^j*(2*(p.digits t)[j]) :=
        Nat.mul_le_mul_left (p^j) hp_le_two_digit
      _ = 2*(p^j*(p.digits t)[j]) := by ring
      _ ≤ 2*Nat.ofDigits p ((p.digits t).take (j+1)) :=
        Nat.mul_le_mul_left 2 hlower
  exact (not_le_of_gt hprefix) hcontra
lemma loHfDsIffNoSelCar
    {p t:ℕ} (hp:p.Prime) (hpodd:Odd p) :
    LoHfDs p t ↔ NoSelCar p t :=
  ⟨noSelCarOfLoHfDs hp hpodd,
    loHfDsOfNoSelCar hp hpodd⟩
lemma facCenBinEq0IffNoSelCar
    {p t:ℕ} (hp:p.Prime) :
    t.centralBinom.factorization p = 0 ↔ NoSelCar p t := by
  let b := Nat.log p (2*t)+1
  have hb:Nat.log p (2*t) < b := by
    simp only [b]
    omega
  rw [facCenBinEqCarCnt hp hb]
  constructor
  · intro hzero i hi
    have hempty:{j ∈ Finset.Ico 1 b | SelCarAt p t j} = ∅ :=
      Finset.card_eq_zero.mp hzero
    by_cases hib:i < b
    · have hiIco:i ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨hi,hib⟩
      exact (Finset.filter_eq_empty_iff.mp hempty) hiIco
    · rw [SelCarAt,not_le]
      have hbi:b ≤ i := Nat.le_of_not_gt hib
      have hlogi:Nat.log p (2*t) < i := hb.trans_le hbi
      have hpow:2*t < p^i := Nat.lt_pow_of_log_lt hp.one_lt hlogi
      have hmod:t % p^i ≤ t := Nat.mod_le _ _
      omega
  · intro hnone
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro i hi
    exact hnone i (Finset.mem_Ico.mp hi).1
lemma notDvdCenBinIffFacEq0
    {p t:ℕ} (hp:p.Prime) :
    ¬p ∣ t.centralBinom ↔ t.centralBinom.factorization p = 0 := by
  constructor
  · intro hnot
    exact (Nat.factorization_eq_zero_iff _ _).2 (Or.inr (Or.inl hnot))
  · intro hzero
    rcases (Nat.factorization_eq_zero_iff _ _).1 hzero with hnp | hnot | hzero'
    · exact (hnp hp).elim
    · exact hnot
    · exact (Nat.centralBinom_ne_zero t hzero').elim
lemma notDvdCenBinIffLoHfDs
    {p t:ℕ} (hp:p.Prime) (hp2:p ≠ 2) :
    ¬p ∣ t.centralBinom ↔ LoHfDs p t := by
  have hpodd:Odd p := hp.odd_of_ne_two hp2
  rw [notDvdCenBinIffFacEq0 hp,
    facCenBinEq0IffNoSelCar hp]
  exact (loHfDsIffNoSelCar hp hpodd).symm
lemma dvdCenBinIffNotLoHfDs
    {p t:ℕ} (hp:p.Prime) (hp2:p ≠ 2) :
    p ∣ t.centralBinom ↔ ¬LoHfDs p t := by
  constructor
  · intro hd hlow
    exact (notDvdCenBinIffLoHfDs hp hp2).2 hlow hd
  · intro hnlow
    by_contra hndvd
    exact hnlow ((notDvdCenBinIffLoHfDs hp hp2).1 hndvd)
lemma loHfDsPPowMulIff
    {p a c:ℕ} (hp:p.Prime) (hc:0 < c) :
    LoHfDs p (p^a*c) ↔ LoHfDs p c := by
  rw [LoHfDs,LoHfDs,
    Nat.digits_base_pow_mul hp.one_lt hc]
  constructor
  · intro h d hd
    exact h d (List.mem_append_right _ hd)
  · intro h d hd
    rcases List.mem_append.mp hd with hzero | hc
    · have hd0:d = 0 := List.eq_of_mem_replicate hzero
      omega
    · exact h d hc
lemma two_mul_ofDigits_replicate_paperHalf_add_one
    {p:ℕ} (hpodd:Odd p) (a:ℕ) :
    2*Nat.ofDigits p (List.replicate a ((p-1)/2))+1 = p^a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ']
      have hpform := two_mul_paperHalf_add_one hpodd
      calc
        2*((p-1)/2 +
            p*Nat.ofDigits p (List.replicate a ((p-1)/2)))+1 =
            (2*((p-1)/2)+1) +
              p*(2*Nat.ofDigits p
                (List.replicate a ((p-1)/2))) := by ring
        _ = p+p*(2*Nat.ofDigits p
              (List.replicate a ((p-1)/2))) := by rw [hpform]
        _ = p*(2*Nat.ofDigits p
              (List.replicate a ((p-1)/2))+1) := by ring
        _ = p*p^a := by rw [ih]
lemma ofDsRepPapHf
    {p:ℕ} (hpodd:Odd p) (a:ℕ) :
    Nat.ofDigits p (List.replicate a ((p-1)/2)) =
      (p^a-1)/2 := by
  have h := two_mul_ofDigits_replicate_paperHalf_add_one hpodd a
  omega
lemma dsPowSub1Div2
    {p:ℕ} (hp:p.Prime) (hp2:p ≠ 2) (a:ℕ) :
    p.digits ((p^a-1)/2) =
      List.replicate a ((p-1)/2) := by
  have hpodd := hp.odd_of_ne_two hp2
  rw [← ofDsRepPapHf hpodd a]
  apply Nat.digits_ofDigits p hp.one_lt
  · intro d hd
    have hdeq:d = (p-1)/2 := List.eq_of_mem_replicate hd
    rw [hdeq]
    have hpform := two_mul_paperHalf_add_one hpodd
    omega
  · intro hne
    cases a with
    | zero => simp at hne
    | succ a =>
        have hhalf:0 < (p-1)/2 := by
          have hpform := two_mul_paperHalf_add_one hpodd
          have hp3:3 ≤ p := by
            have hp2le := hp.two_le
            omega
          omega
        simpa using hhalf.ne'
lemma dsMulPowAddPowSub1Div2
    {p:ℕ} (hp:p.Prime) (hp2:p ≠ 2) (a m:ℕ) :
    p.digits (p^a*m+(p^a-1)/2) =
      List.replicate a ((p-1)/2) ++ p.digits m := by
  have happ := Nat.digits_append_digits (m := m)
    (n := (p^a-1)/2) hp.pos
  rw [dsPowSub1Div2 hp hp2 a] at happ
  simpa [List.length_replicate,Nat.add_comm] using happ.symm
lemma loHfDsMulPowAddPowSub1Div2Iff
    {p:ℕ} (hp:p.Prime) (hp2:p ≠ 2) (a m:ℕ) :
    LoHfDs p (p^a*m+(p^a-1)/2) ↔
      LoHfDs p m := by
  rw [LoHfDs,LoHfDs,
    dsMulPowAddPowSub1Div2 hp hp2 a m]
  constructor
  · intro h d hd
    exact h d (List.mem_append_right _ hd)
  · intro h d hd
    rcases List.mem_append.mp hd with hhalf | hm
    · exact (List.eq_of_mem_replicate hhalf).le
    · exact h d hm
lemma two_mul_ofDigits_upperHalfBlock
    {p:ℕ} (hpodd:Odd p) (a:ℕ) :
    2*Nat.ofDigits p
        (((p-1)/2+1) :: List.replicate a ((p-1)/2)) =
      p^(a+1)+1 := by
  rw [Nat.ofDigits_cons]
  have hpform := two_mul_paperHalf_add_one hpodd
  have hrep := two_mul_ofDigits_replicate_paperHalf_add_one hpodd a
  rw [pow_succ']
  calc
    2*((p-1)/2+1 +
        p*Nat.ofDigits p (List.replicate a ((p-1)/2))) =
        (2*((p-1)/2)+1)+1 +
          p*(2*Nat.ofDigits p
            (List.replicate a ((p-1)/2))) := by ring
    _ = p+1+p*(2*Nat.ofDigits p
          (List.replicate a ((p-1)/2))) := by rw [hpform]
    _ = p*(2*Nat.ofDigits p
          (List.replicate a ((p-1)/2))+1)+1 := by ring
    _ = p*p^a+1 := by rw [hrep]
lemma dsPowAdd1Div2
    {p:ℕ} (hp:p.Prime) (hp2:p ≠ 2) (a:ℕ) :
    p.digits ((p^(a+1)+1)/2) =
      ((p-1)/2+1) :: List.replicate a ((p-1)/2) := by
  have hpodd := hp.odd_of_ne_two hp2
  have hvalue:Nat.ofDigits p
      (((p-1)/2+1) :: List.replicate a ((p-1)/2)) =
      (p^(a+1)+1)/2 := by
    have h := two_mul_ofDigits_upperHalfBlock hpodd a
    omega
  rw [← hvalue]
  apply Nat.digits_ofDigits p hp.one_lt
  · intro d hd
    have hp2le := hp.two_le
    have hpform := two_mul_paperHalf_add_one hpodd
    have hp3:3 ≤ p := by omega
    rcases List.mem_cons.mp hd with rfl | hdrep
    · omega
    · have hdeq:d = (p-1)/2 := List.eq_of_mem_replicate hdrep
      omega
  · intro hne
    have hmem := List.getLast_mem hne
    have hp2le := hp.two_le
    have hpform := two_mul_paperHalf_add_one hpodd
    have hp3:3 ≤ p := by omega
    rcases List.mem_cons.mp hmem with hfirst | hrep
    · omega
    · have hlast := List.eq_of_mem_replicate hrep
      rw [hlast]
      omega
lemma notLoHfDsMulPowAddPowAdd1Div2
    {p:ℕ} (hp:p.Prime) (hp2:p ≠ 2) (a m:ℕ) :
    ¬LoHfDs p
      (p^(a+1)*m+(p^(a+1)+1)/2) := by
  have happ := Nat.digits_append_digits (m := m)
    (n := (p^(a+1)+1)/2) hp.pos
  rw [dsPowAdd1Div2 hp hp2 a] at happ
  have hdigits :
      p.digits (p^(a+1)*m+(p^(a+1)+1)/2) =
        (((p-1)/2+1) :: List.replicate a ((p-1)/2)) ++
          p.digits m := by
    simpa [Nat.add_comm] using happ.symm
  intro hlow
  have hforbidden := hlow ((p-1)/2+1) (by
    rw [hdigits]
    simp)
  omega
lemma notDvdCenBinPPowMulIff
    {p a c:ℕ} (hp:p.Prime) (hp2:p ≠ 2) (hc:0 < c) :
    ¬p ∣ (p^a*c).centralBinom ↔ LoHfDs p c := by
  rw [notDvdCenBinIffLoHfDs hp hp2,
    loHfDsPPowMulIff hp hc]
lemma notDvdCenBinLoHfBloIff
    {p:ℕ} (hp:p.Prime) (hp2:p ≠ 2) (a m:ℕ) :
    ¬p ∣ (p^a*m+(p^a-1)/2).centralBinom ↔
      LoHfDs p m := by
  rw [notDvdCenBinIffLoHfDs hp hp2,
    loHfDsMulPowAddPowSub1Div2Iff hp hp2]
lemma dvdCenBinUpHfBlo
    {p:ℕ} (hp:p.Prime) (hp2:p ≠ 2) (a m:ℕ) :
    p ∣ (p^(a+1)*m+(p^(a+1)+1)/2).centralBinom := by
  rw [dvdCenBinIffNotLoHfDs hp hp2]
  exact notLoHfDsMulPowAddPowAdd1Div2 hp hp2 a m
end KummerTransition
end Erdos730
end

-- ConsecutiveTransition
section
namespace Erdos730
namespace ConsecutiveTransition
open KummerTransition
def ExaPPwCof (p a c N:ℕ):Prop :=
  0 < a ∧ N = p^a*c ∧ ¬p ∣ c
def DroCon (n:ℕ):Prop :=
  ∀ {p:ℕ},p.Prime → p ≠ 2 → ∀ {a c:ℕ},
    ExaPPwCof p a c (n+1) →
      ¬LoHfDs p c
def EntCon (n:ℕ):Prop :=
  ∀ {p:ℕ},p.Prime → p ≠ 2 → ∀ {a c:ℕ},
    ExaPPwCof p a c (2*n+1) →
      ¬LoHfDs p ((c-1)/2)
def TrCon (n:ℕ):Prop :=
  DroCon n ∧ EntCon n
lemma exiExaPPwCofOfDvd
    {p N:ℕ} (hp:p.Prime) (hN:N ≠ 0) (hpd:p ∣ N) :
    ∃ a c,ExaPPwCof p a c N := by
  obtain ⟨a,c,hpc,hfac⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
  refine ⟨a,c,?_,hfac,hpc⟩
  by_contra ha
  have ha0:a = 0 := Nat.eq_zero_of_not_pos ha
  subst a
  simp only [pow_zero,one_mul] at hfac
  exact hpc (hfac ▸ hpd)
lemma copSuc2MulAdd1 (n:ℕ) :
    Nat.Coprime (n+1) (2*n+1) := by
  rw [two_mul,add_assoc,Nat.coprime_add_self_right,
    Nat.coprime_self_add_left]
  exact Nat.coprime_one_left n
lemma notDvd2MulAdd1OfDvdSuc
    {p n:ℕ} (hp:p.Prime) (hpd:p ∣ n+1) :
    ¬p ∣ 2*n+1 := by
  intro hpd'
  apply hp.not_dvd_one
  rw [← copSuc2MulAdd1 n]
  exact Nat.dvd_gcd hpd hpd'
lemma dvdCenBinSucIffOfAwa
    {p n:ℕ} (hp:p.Prime) (hp2:p ≠ 2)
    (hsucc:¬p ∣ n+1) (htwo:¬p ∣ 2*n+1) :
    p ∣ (n+1).centralBinom ↔ p ∣ n.centralBinom := by
  constructor
  · intro h
    have hprod:p ∣ 2*(2*n+1)*n.centralBinom := by
      rw [← Nat.succ_mul_centralBinom_succ]
      exact dvd_mul_of_dvd_right h (n+1)
    rcases hp.dvd_mul.mp hprod with hleft | hbinom
    · rcases hp.dvd_mul.mp hleft with htwo' | hlinear
      · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp htwo')).elim
      · exact (htwo hlinear).elim
    · exact hbinom
  · intro h
    have hprod:p ∣ (n+1)*(n+1).centralBinom := by
      rw [Nat.succ_mul_centralBinom_succ]
      exact dvd_mul_of_dvd_right h (2*(2*n+1))
    rcases hp.dvd_mul.mp hprod with hlinear | hbinom
    · exact (hsucc hlinear).elim
    · exact hbinom
lemma loEndDec
    {n q c:ℕ} (hq:Odd q) (hc:Odd c)
    (h:2*n+1 = q*c) :
    n = q*((c-1)/2)+(q-1)/2 := by
  rcases hq with ⟨r,rfl⟩
  rcases hc with ⟨s,rfl⟩
  simp at h ⊢
  nlinarith [h]
lemma upEndDec
    {n q c:ℕ} (hq:Odd q) (hc:Odd c)
    (h:2*n+1 = q*c) :
    n+1 = q*((c-1)/2)+(q+1)/2 := by
  rcases hq with ⟨r,rfl⟩
  rcases hc with ⟨s,rfl⟩
  simp at h ⊢
  have hhalf:(2*r+1+1)/2 = r+1 := by omega
  rw [hhalf]
  nlinarith [h]
lemma droTrOfExa
    {p a c n:ℕ} (hp:p.Prime) (hp2:p ≠ 2)
    (hexact:ExaPPwCof p a c (n+1)) :
    p ∣ n.centralBinom ∧
      (¬p ∣ (n+1).centralBinom ↔ LoHfDs p c) := by
  rcases hexact with ⟨ha,hfac,hpc⟩
  constructor
  · have hpPow:p ∣ p^a := dvd_pow_self p ha.ne'
    have hpsucc:p ∣ n+1 := by
      rw [hfac]
      exact dvd_mul_of_dvd_left hpPow c
    exact dvd_trans hpsucc (Nat.succ_dvd_centralBinom n)
  · simpa [hfac] using
      (notDvdCenBinPPowMulIff hp hp2
        (Nat.pos_of_ne_zero (fun hc0 ↦ hpc (hc0 ▸ dvd_zero p))) :
        ¬p ∣ (p^a*c).centralBinom ↔ LoHfDs p c)
lemma entTrOfExa
    {p a c n:ℕ} (hp:p.Prime) (hp2:p ≠ 2)
    (hexact:ExaPPwCof p a c (2*n+1)) :
    (¬p ∣ n.centralBinom ↔ LoHfDs p ((c-1)/2)) ∧
      p ∣ (n+1).centralBinom := by
  rcases hexact with ⟨ha,hfac,hpc⟩
  have hpodd:Odd p := hp.odd_of_ne_two hp2
  have hpowodd:Odd (p^a) := hpodd.pow
  have htotalOdd:Odd (2*n+1) := odd_two_mul_add_one n
  have hcodd:Odd c := by
    rw [hfac] at htotalOdd
    exact (Nat.odd_mul.mp htotalOdd).2
  have hnform :
      n = p^a*((c-1)/2)+(p^a-1)/2 :=
    loEndDec hpowodd hcodd hfac
  have hsuccform :
      n+1 = p^a*((c-1)/2)+(p^a+1)/2 :=
    upEndDec hpowodd hcodd hfac
  constructor
  · simpa [hnform] using
      (notDvdCenBinLoHfBloIff hp hp2 a ((c-1)/2))
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    simpa [hsuccform,Nat.succ_eq_add_one] using
      (dvdCenBinUpHfBlo hp hp2 b ((c-1)/2))
lemma pDvdAgrIffTrCon
    {n:ℕ} (hn:0 < n) :
    (∀ p,p.Prime →
        (p ∣ n.centralBinom ↔ p ∣ (n+1).centralBinom)) ↔
      TrCon n := by
  constructor
  · intro hagree
    constructor
    · intro p hp hp2 a c hexact hlow
      have htransition := droTrOfExa hp hp2 hexact
      have hupper:p ∣ (n+1).centralBinom :=
        (hagree p hp).mp htransition.1
      exact (htransition.2.mpr hlow) hupper
    · intro p hp hp2 a c hexact hlow
      have htransition := entTrOfExa hp hp2 hexact
      have hlower:p ∣ n.centralBinom :=
        (hagree p hp).mpr htransition.2
      exact (htransition.1.mpr hlow) hlower
  · rintro ⟨hdrop,hentry⟩ p hp
    by_cases hp2:p = 2
    · subst p
      constructor
      · intro _
        exact Nat.two_dvd_centralBinom_of_one_le (by omega)
      · intro _
        exact Nat.two_dvd_centralBinom_of_one_le hn
    · by_cases hsucc:p ∣ n+1
      · obtain ⟨a,c,hexact⟩ :=
          exiExaPPwCofOfDvd hp (by omega) hsucc
        have htransition := droTrOfExa hp hp2 hexact
        have hnotlow:¬LoHfDs p c := hdrop hp hp2 hexact
        have hupper:p ∣ (n+1).centralBinom := by
          by_contra hnot
          exact hnotlow (htransition.2.mp hnot)
        exact ⟨fun _ ↦ hupper,fun _ ↦ htransition.1⟩
      · by_cases htwo:p ∣ 2*n+1
        · obtain ⟨a,c,hexact⟩ :=
            exiExaPPwCofOfDvd hp (by omega) htwo
          have htransition := entTrOfExa hp hp2 hexact
          have hnotlow:¬LoHfDs p ((c-1)/2) :=
            hentry hp hp2 hexact
          have hlower:p ∣ n.centralBinom := by
            by_contra hnot
            exact hnotlow (htransition.1.mp hnot)
          exact ⟨fun _ ↦ htransition.2,fun _ ↦ hlower⟩
        · exact (dvdCenBinSucIffOfAwa hp hp2 hsucc htwo).symm
lemma pFacEqIffPDvdAgr (n:ℕ) :
    n.centralBinom.primeFactors = (n+1).centralBinom.primeFactors ↔
      ∀ p,p.Prime →
        (p ∣ n.centralBinom ↔ p ∣ (n+1).centralBinom) := by
  have hn0:n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hsucc0:(n+1).centralBinom ≠ 0 := Nat.centralBinom_ne_zero (n+1)
  constructor
  · intro heq p hp
    have hmem :
        p ∈ n.centralBinom.primeFactors ↔
          p ∈ (n+1).centralBinom.primeFactors := by
      rw [heq]
    simpa [Nat.mem_primeFactors_of_ne_zero hn0,
      Nat.mem_primeFactors_of_ne_zero hsucc0,hp] using hmem
  · intro hagree
    ext p
    simp only [Nat.mem_primeFactors_of_ne_zero hn0,
      Nat.mem_primeFactors_of_ne_zero hsucc0]
    constructor
    · rintro ⟨hp,hdvd⟩
      exact ⟨hp,(hagree p hp).mp hdvd⟩
    · rintro ⟨hp,hdvd⟩
      exact ⟨hp,(hagree p hp).mpr hdvd⟩
lemma conPFacEqIffTrCon
    {n:ℕ} (hn:0 < n) :
    n.centralBinom.primeFactors = (n+1).centralBinom.primeFactors ↔
      TrCon n := by
  rw [pFacEqIffPDvdAgr]
  exact pDvdAgrIffTrCon hn
def DroObs (n p a c:ℕ):Prop :=
  p.Prime ∧ p ≠ 2 ∧
    ExaPPwCof p a c (n+1) ∧
      LoHfDs p c
def EntObs (n p a c:ℕ):Prop :=
  p.Prime ∧ p ≠ 2 ∧
    ExaPPwCof p a c (2*n+1) ∧
      LoHfDs p ((c-1)/2)
lemma exiObsOfPFacNe
    {n:ℕ} (hn:0 < n)
    (hbad:n.centralBinom.primeFactors ≠
      (n+1).centralBinom.primeFactors) :
    (∃ p a c,DroObs n p a c) ∨
      (∃ p a c,EntObs n p a c) := by
  classical
  have hnot:¬TrCon n := by
    intro hconditions
    exact hbad
      ((conPFacEqIffTrCon hn).mpr hconditions)
  by_cases hdrop:DroCon n
  · have hnotentry:¬EntCon n := by
      intro hentry
      exact hnot ⟨hdrop,hentry⟩
    unfold EntCon at hnotentry
    push Not at hnotentry
    right
    rcases hnotentry with ⟨p,hp,hp2,a,c,hexact,hlow⟩
    exact ⟨p,a,c,hp,hp2,hexact,hlow⟩
  · unfold DroCon at hdrop
    push Not at hdrop
    left
    rcases hdrop with ⟨p,hp,hp2,a,c,hexact,hlow⟩
    exact ⟨p,a,c,hp,hp2,hexact,hlow⟩
end ConsecutiveTransition
end Erdos730
end

-- FullDensityCore
-- 在 n + 1 = PQ 和 2n + 1 = 3RS 中，四个因子都是参数的线性函数。
section
namespace Erdos730
namespace FullDensityCore
def T:ℕ := 3*41*43
def P (x:ℕ):ℕ := 42*T*x+11
def Q (x:ℕ):ℕ := 72*T*x+13
def R (x:ℕ):ℕ := 28*T*x+5
def S (x:ℕ):ℕ := 72*T*x+19
def n (x:ℕ):ℕ := P x*Q x-1
lemma brExp (x:ℕ) :
    P x = 222138*x+11 ∧
    Q x = 380808*x+13 ∧
    R x = 148092*x+5 ∧
    S x = 380808*x+19 := by
  norm_num [P,Q,R,S,T]
lemma nExp (x:ℕ) :
    n x = 84591927504*x^2+7076682*x+142 := by
  unfold n
  have hprod :
      P x*Q x = 84591927504*x^2+7076682*x+143 := by
    simp only [P,Q,T]
    ring
  rw [hprod]
  omega
lemma proIde (x:ℕ) :
    2*(P x*Q x) = 3*(R x*S x)+1 := by
  simp only [P,Q,R,S,T]
  ring
lemma idePq (x:ℕ):12*P x = 7*Q x+41 := by
  simp only [P,Q,T]
  ring
lemma ideRs (x:ℕ):18*R x+43 = 7*S x := by
  simp only [R,S,T]
  ring
lemma n_add_one (x:ℕ):n x+1 = P x*Q x := by
  have hpos:0 < P x*Q x := by
    simp only [P,Q,T]
    positivity
  simp only [n]
  omega
lemma two_n_add_one (x:ℕ):2*n x+1 = 3*(R x*S x) := by
  have hprod := proIde x
  have hn := n_add_one x
  omega
lemma braPos (x:ℕ) :
    0 < P x ∧ 0 < Q x ∧ 0 < R x ∧ 0 < S x := by
  simp only [P,Q,R,S,T]
  omega
lemma n_strictMono:StrictMono n := by
  apply strictMono_nat_of_lt_succ
  intro x
  rw [nExp,nExp]
  nlinarith
def GoodParameter (x:ℕ):Prop :=
  1 ≤ x ∧
    (n x).centralBinom.primeFactors =
      (n x+1).centralBinom.primeFactors
def GoodParameters:Set ℕ := {x | GoodParameter x}
lemma brMod41 (x:ℕ) :
    P x % 41 = 11 ∧ Q x % 41 = 13 ∧
    R x % 41 = 5 ∧ S x % 41 = 19 := by
  simp only [P,Q,R,S,T]
  omega
lemma brMod43 (x:ℕ) :
    P x % 43 = 11 ∧ Q x % 43 = 13 ∧
    R x % 43 = 5 ∧ S x % 43 = 19 := by
  simp only [P,Q,R,S,T]
  omega
lemma fPriDoNotDivBra (x:ℕ) :
    (¬41 ∣ P x ∧ ¬41 ∣ Q x ∧ ¬41 ∣ R x ∧ ¬41 ∣ S x) ∧
    (¬43 ∣ P x ∧ ¬43 ∣ Q x ∧ ¬43 ∣ R x ∧ ¬43 ∣ S x) := by
  rcases brMod41 x with ⟨hP41,hQ41,hR41,hS41⟩
  rcases brMod43 x with ⟨hP43,hQ43,hR43,hS43⟩
  simp only [Nat.dvd_iff_mod_eq_zero,hP41,hQ41,hR41,hS41,
    hP43,hQ43,hR43,hS43]
  norm_num
lemma brMod3 (x:ℕ) :
    P x % 3 = 2 ∧ Q x % 3 = 1 ∧
    R x % 3 = 2 ∧ S x % 3 = 1 := by
  simp only [P,Q,R,S,T]
  omega
lemma brMod7F (x:ℕ):P x % 7 = 4 ∧ R x % 7 = 5 := by
  simp only [P,R,T]
  omega
lemma copOfGcdDvdCop
    {a b c:ℕ} (hac:Nat.Coprime a c) (hdiv:Nat.gcd a b ∣ c) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply (Nat.coprime_self _).mp
  exact Nat.Coprime.of_dvd (Nat.gcd_dvd_left a b) hdiv hac
lemma PQCop (x:ℕ):Nat.Coprime (P x) (Q x) := by
  let g := Nat.gcd (P x) (Q x)
  have hgP:g ∣ P x := Nat.gcd_dvd_left _ _
  have hgQ:g ∣ Q x := Nat.gcd_dvd_right _ _
  have h12P:g ∣ 12*P x := dvd_mul_of_dvd_right hgP 12
  have h7Q:g ∣ 7*Q x := dvd_mul_of_dvd_right hgQ 7
  have hdiff:12*P x-7*Q x = 41 := by
    have hid := idePq x
    omega
  have hgdiff:g ∣ 12*P x-7*Q x := Nat.dvd_sub h12P h7Q
  rw [hdiff] at hgdiff
  have hnot:¬41 ∣ P x := (fPriDoNotDivBra x).1.1
  have hcop:Nat.Coprime (P x) 41 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num:Nat.Prime 41)).2 hnot).symm
  exact copOfGcdDvdCop hcop hgdiff
lemma RSCop (x:ℕ):Nat.Coprime (R x) (S x) := by
  let g := Nat.gcd (R x) (S x)
  have hgR:g ∣ R x := Nat.gcd_dvd_left _ _
  have hgS:g ∣ S x := Nat.gcd_dvd_right _ _
  have h18R:g ∣ 18*R x := dvd_mul_of_dvd_right hgR 18
  have h7S:g ∣ 7*S x := dvd_mul_of_dvd_right hgS 7
  have hdiff:7*S x-18*R x = 43 := by
    have hid := ideRs x
    omega
  have hgdiff:g ∣ 7*S x-18*R x := Nat.dvd_sub h7S h18R
  rw [hdiff] at hgdiff
  have hnot:¬43 ∣ R x := (fPriDoNotDivBra x).2.2.2.1
  have hcop:Nat.Coprime (R x) 43 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num:Nat.Prime 43)).2 hnot).symm
  exact copOfGcdDvdCop hcop hgdiff
end FullDensityCore
end Erdos730
end

-- DensityEvents
section
namespace Erdos730
namespace DensityEvents
open ConsecutiveTransition FullDensityCore
noncomputable section
def parRan (X:ℕ):Finset ℕ := Finset.Icc 1 X
def gooParUT (X:ℕ):Finset ℕ :=
  by
    classical
    exact (parRan X).filter GoodParameter
def badParUT (X:ℕ):Finset ℕ :=
  by
    classical
    exact (parRan X).filter fun x => ¬GoodParameter x
@[simp] lemma memParRan {X x:ℕ} :
    x ∈ parRan X ↔ 1 ≤ x ∧ x ≤ X := by
  simp [parRan]
@[simp] lemma memGooParUT {X x:ℕ} :
    x ∈ gooParUT X ↔ x ∈ parRan X ∧ GoodParameter x := by
  simp [gooParUT]
@[simp] lemma memBadParUT {X x:ℕ} :
    x ∈ badParUT X ↔ x ∈ parRan X ∧ ¬GoodParameter x := by
  simp [badParUT]
lemma gooBadDis (X:ℕ) :
    Disjoint (gooParUT X) (badParUT X) := by
  rw [Finset.disjoint_left]
  intro x hxgood hxbad
  exact (memBadParUT.mp hxbad).2
    (memGooParUT.mp hxgood).2
lemma gooUniBad (X:ℕ) :
    gooParUT X ∪ badParUT X = parRan X := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hxgood | hxbad
    · exact (memGooParUT.mp hxgood).1
    · exact (memBadParUT.mp hxbad).1
  · intro hx
    by_cases hgood:GoodParameter x
    · exact Finset.mem_union_left _ (memGooParUT.mpr ⟨hx,hgood⟩)
    · exact Finset.mem_union_right _ (memBadParUT.mpr ⟨hx,hgood⟩)
lemma parRanCd (X:ℕ):(parRan X).card = X := by
  simp [parRan]
lemma gooCdAddBadCd (X:ℕ) :
    (gooParUT X).card+(badParUT X).card = X := by
  rw [← Finset.card_union_of_disjoint (gooBadDis X),gooUniBad,
    parRanCd]
abbrev ObsW := ℕ × (ℕ × (ℕ × ℕ))
def wPar (w:ObsW):ℕ := w.1
def wP (w:ObsW):ℕ := w.2.1
def wExp (w:ObsW):ℕ := w.2.2.1
def wCof (w:ObsW):ℕ := w.2.2.2
def wBou (X:ℕ):ℕ := 2*n X+2
def wBox (X:ℕ):Finset ObsW :=
  (parRan X).product
    ((Finset.range (wBou X)).product
      ((Finset.range (wBou X)).product
        (Finset.range (wBou X))))
def droWsUT (X:ℕ):Finset ObsW :=
  by
    classical
    exact (wBox X).filter fun w =>
      DroObs (n (wPar w))
        (wP w) (wExp w) (wCof w)
def entWsUT (X:ℕ):Finset ObsW :=
  by
    classical
    exact (wBox X).filter fun w =>
      EntObs (n (wPar w))
        (wP w) (wExp w) (wCof w)
def droParUT (X:ℕ):Finset ℕ :=
  (droWsUT X).image wPar
def entParUT (X:ℕ):Finset ℕ :=
  (entWsUT X).image wPar
@[simp] lemma memWBox {X:ℕ} {w:ObsW} :
    w ∈ wBox X ↔
      w.1 ∈ parRan X ∧
      w.2.1 < wBou X ∧
      w.2.2.1 < wBou X ∧
      w.2.2.2 < wBou X := by
  simp [wBox]
@[simp] lemma memDroWsUT {X:ℕ} {w:ObsW} :
    w ∈ droWsUT X ↔
      w ∈ wBox X ∧
      DroObs (n (wPar w))
        (wP w) (wExp w) (wCof w) := by
  simp [droWsUT]
@[simp] lemma memEntWsUT {X:ℕ} {w:ObsW} :
    w ∈ entWsUT X ↔
      w ∈ wBox X ∧
      EntObs (n (wPar w))
        (wP w) (wExp w) (wCof w) := by
  simp [entWsUT]
lemma exaPPwCofCooBou
    {p a c N:ℕ} (hp:p.Prime)
    (h:ExaPPwCof p a c N) :
    p ≤ N ∧ a ≤ N ∧ c ≤ N := by
  rcases h with ⟨ha,hN,hpc⟩
  have hc:0 < c := by
    apply Nat.pos_of_ne_zero
    intro hc0
    subst c
    exact hpc (dvd_zero p)
  have hpow:0 < p^a := pow_pos hp.pos a
  constructor
  · calc
      p ≤ p^a := Nat.le_pow ha
      _ ≤ p^a*c := Nat.le_mul_of_pos_right _ hc
      _ = N := hN.symm
  constructor
  · calc
      a ≤ p^a := (Nat.lt_pow_self hp.one_lt).le
      _ ≤ p^a*c := Nat.le_mul_of_pos_right _ hc
      _ = N := hN.symm
  · calc
      c ≤ p^a*c := Nat.le_mul_of_pos_left _ hpow
      _ = N := hN.symm
lemma n_mono {x X:ℕ} (hx:x ≤ X):n x ≤ n X :=
  n_strictMono.monotone hx
lemma droFacLtWBou {x X:ℕ} (hx:x ≤ X) :
    n x+1 < wBou X := by
  have hmono := n_mono hx
  simp only [wBou]
  omega
lemma entFacLtWBou {x X:ℕ} (hx:x ≤ X) :
    2*n x+1 < wBou X := by
  have hmono := n_mono hx
  simp only [wBou]
  omega
lemma droWMem
    {X x p a c:ℕ} (hx:x ∈ parRan X)
    (hobs:DroObs (n x) p a c) :
    (x,(p,(a,c))) ∈ droWsUT X := by
  rcases hobs with ⟨hp,hp2,hexact,hlow⟩
  have hb := droFacLtWBou (memParRan.mp hx).2
  rcases exaPPwCofCooBou hp hexact with
    ⟨hpN,haN,hcN⟩
  rw [memDroWsUT]
  refine ⟨?_,hp,hp2,hexact,hlow⟩
  rw [memWBox]
  exact ⟨hx,hpN.trans_lt hb,haN.trans_lt hb,hcN.trans_lt hb⟩
lemma entWMem
    {X x p a c:ℕ} (hx:x ∈ parRan X)
    (hobs:EntObs (n x) p a c) :
    (x,(p,(a,c))) ∈ entWsUT X := by
  rcases hobs with ⟨hp,hp2,hexact,hlow⟩
  have hb := entFacLtWBou (memParRan.mp hx).2
  rcases exaPPwCofCooBou hp hexact with
    ⟨hpN,haN,hcN⟩
  rw [memEntWsUT]
  refine ⟨?_,hp,hp2,hexact,hlow⟩
  rw [memWBox]
  exact ⟨hx,hpN.trans_lt hb,haN.trans_lt hb,hcN.trans_lt hb⟩
lemma pDvdFacOfExaPPwCof
    {p a c N:ℕ} (h:ExaPPwCof p a c N):p ∣ N := by
  rcases h with ⟨ha,hN,_hpc⟩
  rw [hN]
  exact dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') c
lemma droEntWsDis (X:ℕ) :
    Disjoint (droWsUT X) (entWsUT X) := by
  rw [Finset.disjoint_left]
  intro w hdrop hentry
  rcases w with ⟨x,⟨p,⟨a,c⟩⟩⟩
  rcases (memDroWsUT.mp hdrop).2 with
    ⟨hp,_hp2,hexactDrop,_hlowDrop⟩
  rcases (memEntWsUT.mp hentry).2 with
    ⟨_hp,_hp2,hexactEntry,_hlowEntry⟩
  have hpDrop:p ∣ n x+1 :=
    pDvdFacOfExaPPwCof hexactDrop
  have hpEntry:p ∣ 2*n x+1 :=
    pDvdFacOfExaPPwCof hexactEntry
  exact (notDvd2MulAdd1OfDvdSuc hp hpDrop) hpEntry
lemma badMemDroParOrEntPar
    {X x:ℕ} (hx:x ∈ badParUT X) :
    x ∈ droParUT X ∨ x ∈ entParUT X := by
  rcases memBadParUT.mp hx with ⟨hxrange,hnotgood⟩
  have hxone:1 ≤ x := (memParRan.mp hxrange).1
  have hbad :
      (n x).centralBinom.primeFactors ≠
        (n x+1).centralBinom.primeFactors := by
    intro heq
    exact hnotgood ⟨hxone,heq⟩
  have hnpos:0 < n x := by
    rw [nExp]
    omega
  rcases exiObsOfPFacNe hnpos hbad with
    ⟨p,a,c,hdrop⟩ | ⟨p,a,c,hentry⟩
  · left
    rw [droParUT,Finset.mem_image]
    exact ⟨(x,(p,(a,c))),droWMem hxrange hdrop,rfl⟩
  · right
    rw [entParUT,Finset.mem_image]
    exact ⟨(x,(p,(a,c))),entWMem hxrange hentry,rfl⟩
lemma badSubDroUniEnt (X:ℕ) :
    badParUT X ⊆ droParUT X ∪ entParUT X := by
  intro x hx
  exact Finset.mem_union.mpr (badMemDroParOrEntPar hx)
lemma badCdLeDroParAddEntPar (X:ℕ) :
    (badParUT X).card ≤
      (droParUT X).card+(entParUT X).card := by
  exact (Finset.card_le_card (badSubDroUniEnt X)).trans
    (Finset.card_union_le _ _)
lemma droParCdLeDroWsCd (X:ℕ) :
    (droParUT X).card ≤ (droWsUT X).card := by
  exact Finset.card_image_le
lemma entParCdLeEntWsCd (X:ℕ) :
    (entParUT X).card ≤ (entWsUT X).card := by
  exact Finset.card_image_le
lemma badCdLeWitObsCnt (X:ℕ) :
    (badParUT X).card ≤
      (droWsUT X).card+(entWsUT X).card := by
  exact (badCdLeDroParAddEntPar X).trans
    (Nat.add_le_add (droParCdLeDroWsCd X)
      (entParCdLeEntWsCd X))
def obsWsUT (X:ℕ):Finset ObsW :=
  droWsUT X ∪ entWsUT X
lemma obsWsCdEqDroAddEnt (X:ℕ) :
    (obsWsUT X).card =
      (droWsUT X).card+(entWsUT X).card := by
  rw [obsWsUT,
    Finset.card_union_of_disjoint (droEntWsDis X)]
lemma badCdLeObsWsCd (X:ℕ) :
    (badParUT X).card ≤ (obsWsUT X).card := by
  rw [obsWsCdEqDroAddEnt]
  exact badCdLeWitObsCnt X
def hiPwWsUT (X:ℕ):Finset ObsW :=
  (obsWsUT X).filter fun w => 2 ≤ wExp w
def smPWsUT (X smallCut:ℕ):Finset ObsW :=
  (obsWsUT X).filter fun w =>
    wExp w = 1 ∧ wP w ≤ smallCut
def trPWsUT
    (X smallCut topCut:ℕ):Finset ObsW :=
  (obsWsUT X).filter fun w =>
    wExp w = 1 ∧
      smallCut < wP w ∧ wP w ≤ topCut
def topPWsUT (X topCut:ℕ):Finset ObsW :=
  (obsWsUT X).filter fun w =>
    wExp w = 1 ∧ topCut < wP w
@[simp] lemma memObsWsUT
    {X:ℕ} {w:ObsW} :
    w ∈ obsWsUT X ↔
      w ∈ droWsUT X ∨ w ∈ entWsUT X := by
  simp [obsWsUT]
@[simp] lemma memHiPwWsUT
    {X:ℕ} {w:ObsW} :
    w ∈ hiPwWsUT X ↔
      w ∈ obsWsUT X ∧ 2 ≤ wExp w := by
  simp [hiPwWsUT]
@[simp] lemma memSmPWsUT
    {X smallCut:ℕ} {w:ObsW} :
    w ∈ smPWsUT X smallCut ↔
      w ∈ obsWsUT X ∧
        wExp w = 1 ∧ wP w ≤ smallCut := by
  simp [smPWsUT]
@[simp] lemma memTrPWsUT
    {X smallCut topCut:ℕ} {w:ObsW} :
    w ∈ trPWsUT X smallCut topCut ↔
      w ∈ obsWsUT X ∧
        wExp w = 1 ∧
          smallCut < wP w ∧ wP w ≤ topCut := by
  simp [trPWsUT]
@[simp] lemma memTopPWsUT
    {X topCut:ℕ} {w:ObsW} :
    w ∈ topPWsUT X topCut ↔
      w ∈ obsWsUT X ∧
        wExp w = 1 ∧ topCut < wP w := by
  simp [topPWsUT]
lemma obsWExpPos
    {X:ℕ} {w:ObsW}
    (hw:w ∈ obsWsUT X) :
    0 < wExp w := by
  rcases memObsWsUT.mp hw with hdrop | hentry
  · rcases (memDroWsUT.mp hdrop).2 with
      ⟨_hp,_hp2,hexact,_hlow⟩
    exact hexact.1
  · rcases (memEntWsUT.mp hentry).2 with
      ⟨_hp,_hp2,hexact,_hlow⟩
    exact hexact.1
end
end DensityEvents
end Erdos730
end

-- BranchEvents
section
namespace Erdos730
namespace BranchEvents
open ConsecutiveTransition DensityEvents FullDensityCore KummerTransition
inductive Branch where
  | P | Q | R | S
  deriving DecidableEq
instance : Fintype Branch where
  elems := {.P, .Q, .R, .S}
  complete := by intro L; cases L <;> simp
def brVal:Branch → ℕ → ℕ
  | .P => FullDensityCore.P
  | .Q => FullDensityCore.Q
  | .R => FullDensityCore.R
  | .S => FullDensityCore.S
def TagObs (L:Branch) (x p a c:ℕ):Prop :=
  match L with
  | .P => DroObs (n x) p a c ∧ p ∣ P x
  | .Q => DroObs (n x) p a c ∧ p ∣ Q x
  | .R => EntObs (n x) p a c ∧ p ∣ R x
  | .S => EntObs (n x) p a c ∧ p ∣ S x
lemma RMulSEqSixMulAddFiv (x:ℕ) :
    R x*S x =
      6*(6*(24682*x)*(63468*x+3) +
        24682*x+5*(63468*x+3))+5 := by
  simp only [R,S,T]
  ring
lemma RMulSMod3 (x:ℕ):R x*S x % 3 = 2 := by
  rw [RMulSEqSixMulAddFiv]
  omega
lemma RMulSNotDvd3 (x:ℕ):¬3 ∣ R x*S x := by
  rw [Nat.dvd_iff_mod_eq_zero,RMulSMod3]
  norm_num
lemma ent3ExaCof
    {x a c:ℕ}
    (hexact:ExaPPwCof 3 a c (2*n x+1)) :
    a = 1 ∧ c = R x*S x := by
  rcases hexact with ⟨ha,hfac,hthreec⟩
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hfactor:3*(R x*S x) = 3*(3^b*c) := by
    rw [two_n_add_one] at hfac
    simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hfac
  have hcancel:R x*S x = 3^b*c :=
    Nat.mul_left_cancel (by norm_num) hfactor
  have hbzero:b = 0 := by
    by_contra hb
    have hbpos:0 < b := Nat.pos_of_ne_zero hb
    have hthreePow:3 ∣ 3^b := dvd_pow_self 3 hbpos.ne'
    have hthreeRS:3 ∣ R x*S x := by
      rw [hcancel]
      exact dvd_mul_of_dvd_left hthreePow c
    exact RMulSNotDvd3 x hthreeRS
  subst b
  simpa using hcancel.symm
lemma ent3TesEq3MulAdd2 (x:ℕ) :
    (R x*S x-1)/2 =
      3*(6*(24682*x)*(63468*x+3) +
        24682*x+5*(63468*x+3))+2 := by
  rw [RMulSEqSixMulAddFiv]
  omega
lemma ent3TesMod (x:ℕ) :
    (R x*S x-1)/2 % 3 = 2 := by
  rw [ent3TesEq3MulAdd2]
  omega
lemma notLoHfDsEnt3 (x:ℕ) :
    ¬LoHfDs 3 ((R x*S x-1)/2) := by
  intro hlow
  let t := (R x*S x-1)/2
  have htpos:0 < t := by
    dsimp [t]
    rw [ent3TesEq3MulAdd2]
    omega
  have hdigits:t % 3 ∈ Nat.digits 3 t := by
    rw [Nat.digits_eq_cons_digits_div (by norm_num) htpos.ne']
    simp
  have hhalf := hlow (t % 3) hdigits
  have htmod:t % 3 = 2 := by
    simpa [t] using ent3TesMod x
  norm_num [htmod] at hhalf
lemma entObsPNe3
    {x p a c:ℕ} (hobs:EntObs (n x) p a c):p ≠ 3 := by
  rintro rfl
  rcases hobs with ⟨_hprime,_hne2,hexact,hlow⟩
  rcases ent3ExaCof hexact with ⟨rfl,rfl⟩
  exact notLoHfDsEnt3 x hlow
lemma droObsHasBr
    {x p a c:ℕ} (hobs:DroObs (n x) p a c) :
    TagObs .P x p a c ∨ TagObs .Q x p a c := by
  have hp := hobs.1
  have hpFactor:p ∣ n x+1 :=
    pDvdFacOfExaPPwCof hobs.2.2.1
  rw [n_add_one] at hpFactor
  rcases hp.dvd_mul.mp hpFactor with hpP | hpQ
  · exact Or.inl ⟨hobs,hpP⟩
  · exact Or.inr ⟨hobs,hpQ⟩
lemma entObsHasBr
    {x p a c:ℕ} (hobs:EntObs (n x) p a c) :
    TagObs .R x p a c ∨ TagObs .S x p a c := by
  have hp := hobs.1
  have hp3:p ≠ 3 := entObsPNe3 hobs
  have hpFactor:p ∣ 2*n x+1 :=
    pDvdFacOfExaPPwCof hobs.2.2.1
  rw [two_n_add_one] at hpFactor
  rcases hp.dvd_mul.mp hpFactor with hpThree | hpRS
  · exact (hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpThree)).elim
  · rcases hp.dvd_mul.mp hpRS with hpR | hpS
    · exact Or.inl ⟨hobs,hpR⟩
    · exact Or.inr ⟨hobs,hpS⟩
lemma obsHasBr
    {x p a c:ℕ}
    (hobs:DroObs (n x) p a c ∨ EntObs (n x) p a c) :
    ∃ L,TagObs L x p a c := by
  rcases hobs with hdrop | hentry
  · rcases droObsHasBr hdrop with hP | hQ
    · exact ⟨.P,hP⟩
    · exact ⟨.Q,hQ⟩
  · rcases entObsHasBr hentry with hR | hS
    · exact ⟨.R,hR⟩
    · exact ⟨.S,hS⟩
lemma exaPPwCofLefOfCopPro
    {p a c N A B:ℕ} (hp:p.Prime)
    (hexact:ExaPPwCof p a c N)
    (hprod:N = A*B) (hcop:Nat.Coprime A B) (hpA:p ∣ A) :
    ∃ d,ExaPPwCof p a d A ∧ c = d*B := by
  rcases hexact with ⟨ha,hN,hpc⟩
  have hpCopB:Nat.Coprime p B := hcop.coprime_dvd_left hpA
  have hpowProd:p^a ∣ A*B := by
    rw [← hprod,hN]
    exact dvd_mul_right _ _
  have hpowA:p^a ∣ A :=
    (hpCopB.pow_left a).dvd_of_dvd_mul_right hpowProd
  obtain ⟨d,hA⟩ := hpowA
  have hcancel:d*B = c := by
    apply Nat.mul_left_cancel (pow_pos hp.pos a)
    calc
      p^a*(d*B) = (p^a*d)*B := by ring
      _ = A*B := by rw [hA]
      _ = N := hprod.symm
      _ = p^a*c := hN
  have hpd:¬p ∣ d := by
    intro hd
    apply hpc
    rw [← hcancel]
    exact dvd_mul_of_dvd_left hd B
  exact ⟨d,⟨ha,hA,hpd⟩,hcancel.symm⟩
lemma exaPPwCofRigOfCopPro
    {p a c N A B:ℕ} (hp:p.Prime)
    (hexact:ExaPPwCof p a c N)
    (hprod:N = A*B) (hcop:Nat.Coprime A B) (hpB:p ∣ B) :
    ∃ d,ExaPPwCof p a d B ∧ c = d*A := by
  apply exaPPwCofLefOfCopPro hp hexact
      (hprod.trans (Nat.mul_comm A B)) hcop.symm hpB
def brTesVal:Branch → ℕ → ℕ → ℕ
  | .P,x,d => d*Q x
  | .Q,x,d => d*P x
  | .R,x,d => (3*d*S x-1)/2
  | .S,x,d => (3*d*R x-1)/2
def brGloCof:Branch → ℕ → ℕ → ℕ
  | .P,x,d => d*Q x
  | .Q,x,d => d*P x
  | .R,x,d => 3*d*S x
  | .S,x,d => 3*d*R x
def LcBrObs (L:Branch) (x p a d:ℕ):Prop :=
  p.Prime ∧ p ≠ 2 ∧
    ExaPPwCof p a d (brVal L x) ∧
      LoHfDs p (brTesVal L x d)
lemma RCop3MulS (x:ℕ) :
    Nat.Coprime (R x) (3*S x) := by
  have hR3:Nat.Coprime (R x) 3 := by
    apply ((Nat.Prime.coprime_iff_not_dvd
      (by norm_num:Nat.Prime 3)).2 ?_).symm
    rw [Nat.dvd_iff_mod_eq_zero,(brMod3 x).2.2.1]
    norm_num
  exact hR3.mul_right (RSCop x)
lemma SCop3MulR (x:ℕ) :
    Nat.Coprime (S x) (3*R x) := by
  have hS3:Nat.Coprime (S x) 3 := by
    apply ((Nat.Prime.coprime_iff_not_dvd
      (by norm_num:Nat.Prime 3)).2 ?_).symm
    rw [Nat.dvd_iff_mod_eq_zero,(brMod3 x).2.2.2]
    norm_num
  exact hS3.mul_right (RSCop x).symm
lemma tagObsHasLcExa
    {L:Branch} {x p a c:ℕ}
    (h:TagObs L x p a c) :
    ∃ d,LcBrObs L x p a d ∧
      brGloCof L x d = c := by
  cases L with
  | P =>
      rcases h with ⟨hobs,hpP⟩
      rcases exaPPwCofLefOfCopPro hobs.1
          hobs.2.2.1 (n_add_one x) (PQCop x) hpP with
        ⟨d,hdExact,hc⟩
      exact ⟨d,⟨hobs.1,hobs.2.1,hdExact,by
        simpa [brTesVal,hc] using hobs.2.2.2⟩,
        by simpa [brGloCof] using hc.symm⟩
  | Q =>
      rcases h with ⟨hobs,hpQ⟩
      rcases exaPPwCofRigOfCopPro hobs.1
          hobs.2.2.1 (n_add_one x) (PQCop x) hpQ with
        ⟨d,hdExact,hc⟩
      exact ⟨d,⟨hobs.1,hobs.2.1,hdExact,by
        simpa [brTesVal,hc] using hobs.2.2.2⟩,
        by simpa [brGloCof] using hc.symm⟩
  | R =>
      rcases h with ⟨hobs,hpR⟩
      have hprod:2*n x+1 = R x*(3*S x) := by
        rw [two_n_add_one]
        ring
      rcases exaPPwCofLefOfCopPro hobs.1
          hobs.2.2.1 hprod (RCop3MulS x) hpR with
        ⟨d,hdExact,hc⟩
      exact ⟨d,⟨hobs.1,hobs.2.1,hdExact,by
        simpa [brTesVal,hc,mul_assoc,mul_left_comm,mul_comm]
          using hobs.2.2.2⟩,by
        simpa [brGloCof,mul_assoc,mul_left_comm,mul_comm]
          using hc.symm⟩
  | S =>
      rcases h with ⟨hobs,hpS⟩
      have hprod:2*n x+1 = S x*(3*R x) := by
        rw [two_n_add_one]
        ring
      rcases exaPPwCofLefOfCopPro hobs.1
          hobs.2.2.1 hprod (SCop3MulR x) hpS with
        ⟨d,hdExact,hc⟩
      exact ⟨d,⟨hobs.1,hobs.2.1,hdExact,by
        simpa [brTesVal,hc,mul_assoc,mul_left_comm,mul_comm]
          using hobs.2.2.2⟩,by
        simpa [brGloCof,mul_assoc,mul_left_comm,mul_comm]
          using hc.symm⟩
abbrev LcBrW := Branch × ObsW
def lcWBr (w:LcBrW):Branch := w.1
def lcWPar (w:LcBrW):ℕ := w.2.1
def lcWP (w:LcBrW):ℕ := w.2.2.1
def lcWExp (w:LcBrW):ℕ := w.2.2.2.1
def lcWCof (w:LcBrW):ℕ := w.2.2.2.2
def lcBrWBox (X:ℕ):Finset LcBrW :=
  Finset.univ.product (wBox X)
noncomputable def lcBrWsUT (X:ℕ):Finset LcBrW := by
  classical
  exact (lcBrWBox X).filter fun w =>
    LcBrObs (lcWBr w)
      (lcWPar w) (lcWP w)
      (lcWExp w) (lcWCof w)
@[simp] lemma memLcBrWsUT
    {X:ℕ} {w:LcBrW} :
    w ∈ lcBrWsUT X ↔
      w.2 ∈ wBox X ∧
        LcBrObs (lcWBr w)
          (lcWPar w) (lcWP w)
          (lcWExp w) (lcWCof w) := by
  simp [lcBrWsUT,lcBrWBox]
lemma brValLtWBou
    {X x:ℕ} (L:Branch) (hx:x ∈ parRan X) :
    brVal L x < wBou X := by
  have hxle := (memParRan.mp hx).2
  cases L with
  | P =>
      have hQ := (braPos x).2.1
      exact (Nat.le_mul_of_pos_right (P x) hQ).trans_lt (by
        rw [← n_add_one]
        exact droFacLtWBou hxle)
  | Q =>
      have hP := (braPos x).1
      exact (Nat.le_mul_of_pos_left (Q x) hP).trans_lt (by
        simpa [n_add_one,Nat.mul_comm] using
          droFacLtWBou hxle)
  | R =>
      have h3S:0 < 3*S x := mul_pos (by norm_num) (braPos x).2.2.2
      exact (Nat.le_mul_of_pos_right (R x) h3S).trans_lt (by
        rw [show R x*(3*S x) = 3*(R x*S x) by ring,
          ← two_n_add_one]
        exact entFacLtWBou hxle)
  | S =>
      have h3R:0 < 3*R x := mul_pos (by norm_num) (braPos x).2.2.1
      exact (Nat.le_mul_of_pos_right (S x) h3R).trans_lt (by
        rw [show S x*(3*R x) = 3*(R x*S x) by ring,
          ← two_n_add_one]
        exact entFacLtWBou hxle)
lemma lcBrWMem
    {X x p a d:ℕ} {L:Branch}
    (hx:x ∈ parRan X)
    (hlocal:LcBrObs L x p a d) :
    (L,(x,(p,(a,d)))) ∈ lcBrWsUT X := by
  rw [memLcBrWsUT,memWBox]
  have hb := brValLtWBou L hx
  rcases exaPPwCofCooBou
      hlocal.1 hlocal.2.2.1 with ⟨hpB,haB,hdB⟩
  exact ⟨⟨hx,hpB.trans_lt hb,haB.trans_lt hb,hdB.trans_lt hb⟩,hlocal⟩
def gloLcW (w:LcBrW):ObsW :=
  (lcWPar w,
    (lcWP w,
      (lcWExp w,
        brGloCof (lcWBr w)
          (lcWPar w) (lcWCof w))))
lemma gloLcWSurOn (X:ℕ) :
    Set.SurjOn gloLcW
      (lcBrWsUT X:Set LcBrW)
      (obsWsUT X:Set ObsW) := by
  intro w hw
  rcases w with ⟨x,p,a,c⟩
  have hobsMem := memObsWsUT.mp hw
  have hobs:DroObs (n x) p a c ∨
      EntObs (n x) p a c := by
    rcases hobsMem with hdrop | hentry
    · exact Or.inl (memDroWsUT.mp hdrop).2
    · exact Or.inr (memEntWsUT.mp hentry).2
  obtain ⟨L,htag⟩ := obsHasBr hobs
  obtain ⟨d,hlocal,hc⟩ := tagObsHasLcExa htag
  have hx:x ∈ parRan X := by
    rcases hobsMem with hdrop | hentry
    · exact (memWBox.mp (memDroWsUT.mp hdrop).1).1
    · exact (memWBox.mp (memEntWsUT.mp hentry).1).1
  refine ⟨(L,(x,p,a,d)),lcBrWMem hx hlocal,?_⟩
  simp [gloLcW,lcWPar,lcWP,
    lcWExp,lcWCof,lcWBr,hc]
lemma obsWsCdLeLcBrWsCd (X:ℕ) :
    (obsWsUT X).card ≤
      (lcBrWsUT X).card :=
  Finset.card_le_card_of_surjOn gloLcW
    (gloLcWSurOn X)
lemma badCdLeLcBrWsCd (X:ℕ) :
    (badParUT X).card ≤ (lcBrWsUT X).card :=
  (badCdLeObsWsCd X).trans
    (obsWsCdLeLcBrWsCd X)
noncomputable def lcHiPwWsUT (X:ℕ):Finset LcBrW :=
  (lcBrWsUT X).filter fun w => 2 ≤ lcWExp w
noncomputable def lcSmPWsUT (X smallCut:ℕ) :
    Finset LcBrW :=
  (lcBrWsUT X).filter fun w =>
    lcWExp w = 1 ∧ lcWP w ≤ smallCut
noncomputable def lcTrPWsUT (X smallCut topCut:ℕ) :
    Finset LcBrW :=
  (lcBrWsUT X).filter fun w =>
    lcWExp w = 1 ∧
      smallCut < lcWP w ∧ lcWP w ≤ topCut
noncomputable def lcTopPWsUT (X topCut:ℕ):Finset LcBrW :=
  (lcBrWsUT X).filter fun w =>
    lcWExp w = 1 ∧ topCut < lcWP w
lemma lcWExpPos
    {X:ℕ} {w:LcBrW}
    (hw:w ∈ lcBrWsUT X) :
    0 < lcWExp w := by
  exact (memLcBrWsUT.mp hw).2.2.2.1.1
lemma lcBrWsFouRan (X smallCut topCut:ℕ) :
    lcBrWsUT X =
      lcHiPwWsUT X ∪
        (lcSmPWsUT X smallCut ∪
          (lcTrPWsUT X smallCut topCut ∪
            lcTopPWsUT X topCut)) := by
  ext w
  simp only [lcHiPwWsUT,lcSmPWsUT,
    lcTrPWsUT,lcTopPWsUT,
    Finset.mem_union,Finset.mem_filter]
  constructor
  · intro hw
    have ha := lcWExpPos hw
    by_cases ha2:2 ≤ lcWExp w
    · exact Or.inl ⟨hw,ha2⟩
    have ha1:lcWExp w = 1 := by omega
    by_cases hs:lcWP w ≤ smallCut
    · exact Or.inr (Or.inl ⟨hw,ha1,hs⟩)
    by_cases ht:lcWP w ≤ topCut
    · exact Or.inr (Or.inr (Or.inl
        ⟨hw,ha1,Nat.lt_of_not_ge hs,ht⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hw,ha1,Nat.lt_of_not_ge ht⟩))
  · rintro (⟨hw,_⟩ | ⟨hw,_⟩ | ⟨hw,_⟩ | ⟨hw,_⟩) <;> exact hw
lemma lcHiDisRes (X smallCut topCut:ℕ) :
    Disjoint (lcHiPwWsUT X)
      (lcSmPWsUT X smallCut ∪
        (lcTrPWsUT X smallCut topCut ∪
          lcTopPWsUT X topCut)) := by
  rw [Finset.disjoint_left]
  intro w hh hr
  have ha2 := (Finset.mem_filter.mp hh).2
  rcases Finset.mem_union.mp hr with hs | hr
  · have ha1 := (Finset.mem_filter.mp hs).2.1
    omega
  rcases Finset.mem_union.mp hr with ht | hp
  · have ha1 := (Finset.mem_filter.mp ht).2.1
    omega
  · have ha1 := (Finset.mem_filter.mp hp).2.1
    omega
lemma lcSmDisRes
    (X smallCut topCut:ℕ) (hcuts:smallCut ≤ topCut) :
    Disjoint (lcSmPWsUT X smallCut)
      (lcTrPWsUT X smallCut topCut ∪
        lcTopPWsUT X topCut) := by
  rw [Finset.disjoint_left]
  intro w hs hr
  have hpSmall := (Finset.mem_filter.mp hs).2.2
  rcases Finset.mem_union.mp hr with ht | hp
  · have hpLarge := (Finset.mem_filter.mp ht).2.2.1
    omega
  · have hpTop := (Finset.mem_filter.mp hp).2.2
    omega
lemma lcTrDisTop (X smallCut topCut:ℕ) :
    Disjoint (lcTrPWsUT X smallCut topCut)
      (lcTopPWsUT X topCut) := by
  rw [Finset.disjoint_left]
  intro w ht hp
  have hle := (Finset.mem_filter.mp ht).2.2.2
  have hgt := (Finset.mem_filter.mp hp).2.2
  omega
lemma lcBrWsCdFouRan
    (X smallCut topCut:ℕ) (hcuts:smallCut ≤ topCut) :
    (lcBrWsUT X).card =
      (lcHiPwWsUT X).card +
        ((lcSmPWsUT X smallCut).card +
          ((lcTrPWsUT X smallCut topCut).card +
            (lcTopPWsUT X topCut).card)) := by
  rw [lcBrWsFouRan X smallCut topCut,
    Finset.card_union_of_disjoint
      (lcHiDisRes X smallCut topCut),
    Finset.card_union_of_disjoint
      (lcSmDisRes X smallCut topCut hcuts),
    Finset.card_union_of_disjoint
      (lcTrDisTop X smallCut topCut)]
end BranchEvents
end Erdos730
end

-- AnalyticInputs
section
open Filter Finset
open scoped Topology
namespace Erdos730.FullDensity
noncomputable def invPSum (N:ℕ):ℝ :=
  ∑ p ∈ (range (N+1)).filter Nat.Prime,(p:ℝ)⁻¹
end Erdos730.FullDensity
end

-- PNTAP
section
open Filter Finset Asymptotics
open scoped Topology Chebyshev
namespace Erdos730.FullDensity
noncomputable def thetaAP (A a:ℕ) (x:ℝ):ℝ :=
  ∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime,
    if p % A = a then Real.log p else 0
noncomputable def pApCouRea (A a:ℕ) (x:ℝ):ℝ :=
  (((Icc 0 ⌊x⌋₊).filter fun p => p.Prime ∧ p % A = a).card:ℝ)
noncomputable def apPrimes (A a:ℕ) (x:ℝ):Finset ℕ :=
  (Icc 0 ⌊x⌋₊).filter fun p => p.Prime ∧ p % A = a
lemma theApEqSumApPri (A a:ℕ) (x:ℝ) :
    thetaAP A a x = ∑ p ∈ apPrimes A a x,Real.log p := by
  rw [thetaAP,apPrimes,← Finset.sum_filter]
  congr 1
  ext p
  simp [and_assoc]
lemma cdFilPIic (n:ℕ) :
    ((Iic n).filter Nat.Prime).card = n.primeCounting := by
  simp only [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp
lemma theApNn (A a:ℕ) (x:ℝ):0 ≤ thetaAP A a x := by
  rw [theApEqSumApPri]
  exact Finset.sum_nonneg fun p hp => Real.log_nonneg <| by
    have hprime := (Finset.mem_filter.mp hp).2.1
    exact_mod_cast hprime.one_lt.le
lemma intOnTheApDivIdMulLogSq (A a:ℕ) (x:ℝ) :
    MeasureTheory.IntegrableOn
      (fun t => thetaAP A a t/(t*Real.log t^2))
      (Set.Icc 2 x) MeasureTheory.volume := by
  conv => arg 1; ext t
          rw [thetaAP,div_eq_mul_one_div,mul_comm,Finset.sum_filter]
  refine integrableOn_mul_sum_Icc _ (by norm_num) <|
    ContinuousOn.integrableOn_Icc fun t ht =>
      ContinuousAt.continuousWithinAt ?_
  have ht0:t ≠ 0 := by linarith [ht.1]
  have htlog:t*Real.log t^2 ≠ 0 := mul_ne_zero ht0 <| by
    simp
    grind
  fun_prop (disch := assumption)
lemma pApCouReaEqTheApDivLogAddInt
    (A a:ℕ) {x:ℝ} (hx:2 ≤ x) :
    pApCouRea A a x =
      thetaAP A a x/Real.log x +
        ∫ t in 2..x,thetaAP A a t/(t*Real.log t^2) := by
  rw [pApCouRea,Finset.card_eq_sum_ones,Finset.sum_filter]
  push_cast
  let b:ℕ → ℝ := Set.indicator
    {n:ℕ | n.Prime ∧ n % A = a} (fun n => Real.log n)
  trans ∑ n ∈ Icc 0 ⌊x⌋₊,(Real.log n)⁻¹*b n
  · refine Finset.sum_congr rfl fun n hn => ?_
    split_ifs with h
    · have hnlog:Real.log n ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (mod_cast h.1.pos) (mod_cast h.1.ne_one)
      simp [b,h,hnlog]
    · simp [b,h]
  rw [sum_mul_eq_sub_integral_mul₁ b (f := fun n => (Real.log n)⁻¹)
      (by simp [b]) (by simp [b]),← intervalIntegral.integral_of_le hx]
  · have int_deriv (f:ℝ → ℝ) :
        ∫ u in 2..x,deriv (fun y => (Real.log y)⁻¹) u*f u =
        ∫ u in 2..x,f u * -(u*Real.log u^2)⁻¹ :=
      intervalIntegral.integral_congr fun u _ => by
        simp [Real.deriv_inv_log,field]
    simp [-Real.deriv_inv_log,int_deriv,b,Set.indicator_apply,Finset.sum_filter,thetaAP]
    grind
  · intro z ⟨hz,_⟩
    have hz0:z ≠ 0 := by linarith
    have hzlog:Real.log z ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop (disch := assumption)
  · refine ContinuousOn.integrableOn_Icc fun z ⟨hz,_⟩ =>
      ContinuousWithinAt.congr ?_ (fun _ _ => Real.deriv_inv_log_apply)
        Real.deriv_inv_log_apply
    have hz0:z ≠ 0 := by linarith
    have hzlog:Real.log z^2 ≠ 0 := by
      refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
    exact ContinuousAt.continuousWithinAt <| by
      fun_prop (disch := assumption)
lemma theApLeThe (A a:ℕ) (x:ℝ) :
    thetaAP A a x ≤ Chebyshev.theta x := by
  rw [thetaAP,Chebyshev.theta_eq_sum_Icc]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs
  · exact le_rfl
  · exact Real.log_nonneg <| by
      have hprime := (Finset.mem_filter.mp hp).2
      exact_mod_cast hprime.one_lt.le
lemma intTheApDivLogSqIsLitO (A a:ℕ) :
    (fun x => ∫ t in 2..x,thetaAP A a t/(t*Real.log t^2))
      =o[atTop] (fun x => x/Real.log x) := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO
    Chebyshev.integral_theta_div_log_sq_isLittleO
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hapInt:IntervalIntegrable
      (fun t => thetaAP A a t/(t*Real.log t^2))
      MeasureTheory.volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (intOnTheApDivIdMulLogSq A a x)
  have hthetaInt:IntervalIntegrable
      (fun t => Chebyshev.theta t/(t*Real.log t^2))
      MeasureTheory.volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hapNonneg :
      0 ≤ ∫ t in 2..x,thetaAP A a t/(t*Real.log t^2) :=
    intervalIntegral.integral_nonneg hx fun t ht => by
      exact div_nonneg (theApNn A a t) <| mul_nonneg
        (by linarith [ht.1]) (sq_nonneg _)
  have hthetaNonneg :
      0 ≤ ∫ t in 2..x,Chebyshev.theta t/(t*Real.log t^2) :=
    intervalIntegral.integral_nonneg hx fun t ht => by
      exact div_nonneg (Chebyshev.theta_nonneg t) <| mul_nonneg
        (by linarith [ht.1]) (sq_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hapNonneg,
    abs_of_nonneg hthetaNonneg,one_mul]
  exact intervalIntegral.integral_mono_on hx hapInt hthetaInt fun t ht => by
    exact div_le_div_of_nonneg_right (theApLeThe A a t) <|
      mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
lemma theApAsy {A a:ℕ} (hA:0 < A) (ha:a.Coprime A)
    (haA:a < A) :
    thetaAP A a ~[atTop] (fun x:ℝ => x/A.totient) := by
  have he (k:ℕ):Icc 0 k = Iic k := by ext; simp
  simpa only [thetaAP,he] using! Fact727AP.chebyshev_asymptotic_pnt hA ha haA
lemma theApDivIdLim {A a:ℕ} (hA:0 < A) (ha:a.Coprime A)
    (haA:a < A) :
    Tendsto (fun x:ℝ => thetaAP A a x/x) atTop
      (𝓝 ((A.totient:ℝ)⁻¹)) := by
  have htot:(A.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hA).ne'
  have hden:∀ᶠ x:ℝ in atTop,x/(A.totient:ℝ) ≠ 0 := by
    filter_upwards [eventually_ne_atTop (0:ℝ)] with x hx
    exact div_ne_zero hx htot
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp
    (theApAsy hA ha haA)
  convert h.div_const (A.totient:ℝ) using 1
  · funext x
    simp only [Pi.div_apply]
    by_cases hx:x = 0
    · simp [hx]
    · field_simp
  · field_simp
lemma pApCouReaNLim {A a:ℕ}
    (hA:0 < A) (ha:a.Coprime A) (haA:a < A) :
    Tendsto
      (fun x:ℝ =>
        pApCouRea A a x/(x/Real.log x))
      atTop (𝓝 ((A.totient:ℝ)⁻¹)) := by
  have hint := (intTheApDivLogSqIsLitO A a).tendsto_div_nhds_zero
  have hsum := (theApDivIdLim hA ha haA).add hint
  simpa only [add_zero] using hsum.congr' <| by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    rw [pApCouReaEqTheApDivLogAddInt A a hx]
    have hx0:x ≠ 0 := by linarith
    have hlog:Real.log x ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    field
end Erdos730.FullDensity
end

-- Mertens
section
open Filter Finset MeasureTheory Real
open scoped ArithmeticFunction BigOperators Nat.Prime Topology
namespace Erdos730.FullDensity
lemma invPSumNn (N:ℕ) :
    0 ≤ invPSum N := by
  exact sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
lemma invPSumLeHar (N:ℕ) :
    invPSum N ≤ (harmonic N:ℝ) := by
  rw [invPSum]
  calc
    (∑ p ∈ (range (N+1)).filter Nat.Prime,(p:ℝ)⁻¹)
        ≤ ∑ p ∈ range (N+1),(p:ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro p _ _
          positivity
    _ = (harmonic N:ℝ) := by
      induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ,harmonic_succ,Rat.cast_add,Rat.cast_inv,
            Rat.cast_natCast,ih]
lemma invPSumLe1AddLog (N:ℕ) :
    invPSum N ≤ 1+Real.log N :=
  (invPSumLeHar N).trans (harmonic_le_one_add_log N)
noncomputable def vonManInvSum (t:ℕ):ℝ :=
  ∑ m ∈ Icc 1 t,Λ m/(m:ℝ)
private noncomputable def vonManFraErr (t:ℕ):ℝ :=
  (1/t)*∑ m ∈ Icc 1 t,Λ m*((t:ℝ)/m-((t/m:ℕ):ℝ))
private lemma one_div_mul_mul_natCast_div {a:ℝ} {t m:ℕ} (ht:t ≠ 0) :
    (1/(t:ℝ))*(a*((t:ℝ)/m)) = a/(m:ℝ) := by
  have ht0:(t:ℝ) ≠ 0 := by exact_mod_cast ht
  grind only
private lemma truEqModDiv {t m:ℕ} :
    ((t:ℝ)/m-↑(t/m)) = ↑(t % m)/m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have hmR:(m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    apply (eq_div_iff hmR).2
    have hdecomp:(↑(t % m):ℝ)+↑(t/m)*m = t := by
      have h:(↑(t % m+m*(t/m)):ℝ) = t := by
        exact_mod_cast (Nat.mod_add_div t m)
      simpa [Nat.cast_add,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc] using h
    grind only
private lemma truEqFra {t m:ℕ} :
    ((t:ℝ)/m-↑(t/m)) = Int.fract ((t:ℝ)/m) := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  exact truEqModDiv
private lemma sumVonManMulDivEqLogFac (N:ℕ) :
    (Icc 1 N).sum (fun m => Λ m*((N/m:ℕ):ℝ)) =
      Real.log (Nat.factorial N) := by
  have hI:Icc 1 N = Ioc 0 N := by
    ext n
    simp [mem_Icc,mem_Ioc,Nat.succ_le_iff]
  have hlogsum :
      (Icc 1 N).sum (fun n => Real.log (n:ℝ)) =
        Real.log (∏ n ∈ Icc 1 N,(n:ℝ)) := by
    symm
    refine Real.log_prod ?_
    intro n hn
    exact Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Nat.succ_le_iff.mp (mem_Icc.mp hn).1))
  have hprodRange :
      (∏ i ∈ range N,((i+1:ℕ):ℝ)) = Nat.factorial N := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial N
  have hprod:(∏ n ∈ Icc 1 N,(n:ℝ)) = Nat.factorial N := by
    rw [← Ico_add_one_right_eq_Icc 1 N,prod_Ico_eq_prod_range]
    simpa [Nat.succ_eq_add_one,add_comm] using hprodRange
  calc
    (Icc 1 N).sum (fun m => Λ m*((N/m:ℕ):ℝ)) =
        ∑ n ∈ Ioc 0 N,Λ n*((N/n:ℕ):ℝ) := by rw [hI]
    _ = ∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.vonMangoldt*ArithmeticFunction.zeta) n := by
          simpa using
            (ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
              ArithmeticFunction.vonMangoldt N).symm
    _ = ∑ n ∈ Ioc 0 N,Real.log (n:ℝ) := by
          simp [ArithmeticFunction.vonMangoldt_mul_zeta,ArithmeticFunction.log]
    _ = ∑ n ∈ Icc 1 N,Real.log (n:ℝ) := by rw [← hI]
    _ = Real.log (Nat.factorial N) := by rw [hlogsum,hprod]
private lemma logFacEqSumRan (N:ℕ) :
    Real.log (Nat.factorial N) =
      ∑ i ∈ range N,Real.log ((i+1:ℕ):ℝ) := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,Real.log_prod]
  grind only
private lemma intLogLeLogFac {N:ℕ} (hN:1 ≤ N) :
    ∫ x in ((1:ℕ):ℝ)..N,Real.log x ≤ Real.log (Nat.factorial N) := by
  have hmono:MonotoneOn Real.log (Set.Icc ((1:ℕ):ℝ) (N:ℝ)) := by
    intro x hx y _ hxy
    have hx1:(0:ℝ) < x :=
      lt_of_lt_of_le (by norm_num:(0:ℝ) < ((1:ℕ):ℝ)) hx.1
    exact Real.log_le_log hx1 hxy
  calc
    ∫ x in ((1:ℕ):ℝ)..N,Real.log x
      ≤ ∑ i ∈ Ico 1 N,Real.log ((i+1:ℕ):ℝ) :=
        MonotoneOn.integral_le_sum_Ico (f := Real.log) hN hmono
    _ = ∑ i ∈ range N,Real.log ((i+1:ℕ):ℝ) := by
        have hpred:N-1+1 = N := Nat.sub_add_cancel hN
        rw [sum_Ico_eq_sum_range]
        rw [← hpred,sum_range_succ']
        simp [Nat.cast_add,add_left_comm,add_comm]
    _ = Real.log (Nat.factorial N) := (logFacEqSumRan N).symm
private lemma logFacLeLogAddIntLog {N:ℕ} (hN:1 ≤ N) :
    Real.log (Nat.factorial N) ≤
      Real.log N+∫ x in ((1:ℕ):ℝ)..N,Real.log x := by
  have hmono:MonotoneOn Real.log (Set.Icc ((1:ℕ):ℝ) (N:ℝ)) := by
    intro x hx y _ hxy
    have hx1:(0:ℝ) < x :=
      lt_of_lt_of_le (by norm_num:(0:ℝ) < ((1:ℕ):ℝ)) hx.1
    exact Real.log_le_log hx1 hxy
  have hsum :
      ∑ i ∈ Ico 1 N,Real.log (i:ℝ) ≤
        ∫ x in ((1:ℕ):ℝ)..N,Real.log x :=
    MonotoneOn.sum_le_integral_Ico (f := Real.log) hN hmono
  have hsum' :
      ∑ i ∈ Ico 1 N,Real.log (i:ℝ) =
        Real.log (Nat.factorial (N-1)) := by
    rw [sum_Ico_eq_sum_range]
    simpa [Nat.cast_add,add_comm] using
      (logFacEqSumRan (N-1)).symm
  have hfacNat:Nat.factorial N = N*Nat.factorial (N-1) := by
    have hpred:N-1+1 = N := Nat.sub_add_cancel hN
    simpa [Nat.succ_eq_add_one,hpred] using Nat.factorial_succ (N-1)
  have hfac :
      Real.log (Nat.factorial N) =
        Real.log N+Real.log (Nat.factorial (N-1)) := by
    rw [hfacNat,Nat.cast_mul,Real.log_mul]
    · exact_mod_cast Nat.ne_of_gt hN
    · exact_mod_cast Nat.factorial_ne_zero (N-1)
  grind only
private lemma absLogFacDivSubLogLe1 {N:ℕ} (hN:1 ≤ N) :
    |Real.log (Nat.factorial N)/N-Real.log N| ≤ 1 := by
  have hNpos:(0:ℝ) < N := by exact_mod_cast hN
  have hint :
      ∫ x in ((1:ℕ):ℝ)..N,Real.log x =
        (N:ℝ)*Real.log N-N+1 := by
    simp [integral_log]
  have hlower:Real.log N-1 ≤ Real.log (Nat.factorial N)/N := by
    apply (le_div_iff₀ hNpos).2
    have hcomp :
        (N:ℝ)*Real.log N-N+1 ≤ Real.log (Nat.factorial N) := by
      simpa [hint] using intLogLeLogFac hN
    linarith
  have hupper:Real.log (Nat.factorial N)/N ≤ Real.log N := by
    apply (div_le_iff₀ hNpos).2
    have hcomp :
        Real.log (Nat.factorial N) ≤
          Real.log N+((N:ℝ)*Real.log N-N+1) := by
      simpa [hint] using logFacLeLogAddIntLog hN
    have hlog:Real.log N ≤ N-1 := by
      simpa using Real.log_le_sub_one_of_pos hNpos
    linarith
  grind only [= abs.eq_1,= max_def]
private lemma vonManInvSumEqLogFacDivAddFra
    (t:ℕ) :
    vonManInvSum t =
      Real.log (Nat.factorial t)/t+vonManFraErr t := by
  by_cases ht:t = 0
  · subst ht
    simp [vonManInvSum,vonManFraErr]
  · rw [vonManInvSum,vonManFraErr]
    calc
      ∑ m ∈ Icc 1 t,Λ m/(m:ℝ) =
          ∑ m ∈ Icc 1 t,
            ((1/(t:ℝ))*(Λ m*(((t/m:ℕ):ℝ))) +
              (1/(t:ℝ)) *
                (Λ m*((t:ℝ)/m-↑(t/m)))) := by
            refine sum_congr rfl ?_
            intro m _
            calc
              Λ m/(m:ℝ) =
                  (1/(t:ℝ))*(Λ m*((t:ℝ)/m)) := by
                symm
                exact one_div_mul_mul_natCast_div (a := Λ m) ht
              _ = (1/(t:ℝ))*(Λ m*(((t/m:ℕ):ℝ))) +
                    (1/(t:ℝ)) *
                      (Λ m*((t:ℝ)/m-↑(t/m))) := by ring
      _ = (1/(t:ℝ)) *
              ∑ m ∈ Icc 1 t,Λ m*(((t/m:ℕ):ℝ)) +
            (1/(t:ℝ)) *
              ∑ m ∈ Icc 1 t,
                Λ m*((t:ℝ)/m-↑(t/m)) := by
            rw [sum_add_distrib,mul_sum,mul_sum]
      _ = Real.log (Nat.factorial t)/t+vonManFraErr t := by
            rw [sumVonManMulDivEqLogFac]
            rw [vonManFraErr]
            ring_nf
private lemma vonManFraErrNn {t:ℕ} (ht:1 ≤ t) :
    0 ≤ vonManFraErr t := by
  rw [vonManFraErr]
  refine mul_nonneg ?_ (sum_nonneg ?_)
  · exact one_div_nonneg.mpr (show (0:ℝ) ≤ t by positivity)
  · intro m _
    rw [truEqFra]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Int.fract_nonneg _)
private lemma vonManFraErrLe {t:ℕ} (ht:2 ≤ t) :
    vonManFraErr t ≤ Real.log 4+4 := by
  rw [vonManFraErr]
  have hsum :
      ∑ m ∈ Icc 1 t,Λ m*((t:ℝ)/m-↑(t/m)) ≤
        ∑ m ∈ Icc 1 t,Λ m := by
    refine sum_le_sum ?_
    intro m _
    rw [truEqFra]
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := m),
      (Int.fract_lt_one ((t:ℝ)/m)).le]
  have hcheb:Chebyshev.psi t ≤ (Real.log 4+4)*t := by
    simpa using Chebyshev.psi_le_const_mul_self (x := (t:ℝ))
      (show 0 ≤ (t:ℝ) by positivity)
  have hI:Icc 1 t = Ioc 0 t := by
    ext n
    simp [mem_Icc,mem_Ioc,Nat.succ_le_iff]
  calc
    (1/t:ℝ) *
        ∑ m ∈ Icc 1 t,Λ m*((t:ℝ)/m-↑(t/m))
      ≤ (1/t:ℝ)*∑ m ∈ Icc 1 t,Λ m :=
        mul_le_mul_of_nonneg_left hsum
          (one_div_nonneg.mpr (show (0:ℝ) ≤ t by positivity))
    _ = Chebyshev.psi t/t := by
        simp [hI,Chebyshev.psi,Nat.floor_natCast,div_eq_mul_inv,mul_comm]
    _ ≤ Real.log 4+4 := by
        have htR:0 < (t:ℝ) := by positivity
        exact (div_le_iff₀ htR).mpr hcheb
lemma vonManInvSumBouErr :
    ∀ ⦃t:ℕ⦄,2 ≤ t →
      |vonManInvSum t-Real.log (t:ℝ)| ≤ Real.log 4+5 := by
  intro t ht
  have ht1:1 ≤ t := by omega
  rw [vonManInvSumEqLogFacDivAddFra t]
  calc
    |Real.log (Nat.factorial t)/t+vonManFraErr t -
        Real.log (t:ℝ)| =
      |(Real.log (Nat.factorial t)/t-Real.log (t:ℝ)) +
        vonManFraErr t| := by
          congr
          ring
    _ ≤ |Real.log (Nat.factorial t)/t-Real.log (t:ℝ)| +
          |vonManFraErr t| := abs_add_le _ _
    _ = |Real.log (Nat.factorial t)/t-Real.log (t:ℝ)| +
          vonManFraErr t := by
        rw [abs_of_nonneg (vonManFraErrNn ht1)]
    _ ≤ 1+(Real.log 4+4) := by
        gcongr
        · exact absLogFacDivSubLogLe1 ht1
        · exact vonManFraErrLe ht
    _ = Real.log 4+5 := by ring
lemma sumNonVonManDiv :
    Summable fun n:ℕ => (if n.Prime then 0 else Λ n)/n := by
  have h :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
      (a := (0:ZMod 1))
  refine h.congr fun n => ?_
  have hn:(n:ZMod 1) = 0 := Subsingleton.elim _ _
  simp [ArithmeticFunction.vonMangoldt.residueClass,hn]
noncomputable def logWeiPSum (N:ℕ):ℝ :=
  ∑ p ∈ (Icc 1 N).filter Nat.Prime,Real.log p/p
noncomputable def nonVonManC:ℝ :=
  ∑' n:ℕ,(if n.Prime then 0 else Λ n)/n
lemma nonVonManCNn:0 ≤ nonVonManC := by
  exact tsum_nonneg fun n => by
    split_ifs
    · simp
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
lemma vonManInvSumEqLogWeiPSumAdd (N:ℕ) :
    vonManInvSum N =
      logWeiPSum N +
        ∑ n ∈ Icc 1 N,(if n.Prime then 0 else Λ n)/n := by
  rw [vonManInvSum,logWeiPSum,sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn:n.Prime
  · simp [hn,ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [hn]
lemma sumNonVonManDivLeC (N:ℕ) :
    ∑ n ∈ Icc 1 N,(if n.Prime then 0 else Λ n)/n ≤
      nonVonManC := by
  exact sumNonVonManDiv.sum_le_tsum (Icc 1 N)
    (fun n _ => by
      split_ifs
      · simp
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
private lemma absLogFloSubLogLeLog2 {t:ℝ} (ht:2 ≤ t) :
    |Real.log ((⌊t⌋₊:ℕ):ℝ)-Real.log t| ≤ Real.log 2 := by
  have hfloor_pos:0 < ((⌊t⌋₊:ℕ):ℝ) := by
    have hfloor_one:(1:ℝ) < ((⌊t⌋₊:ℕ):ℝ) := by
      exact_mod_cast lt_of_lt_of_le one_lt_two (Nat.le_floor ht)
    linarith
  have ht_pos:0 < t := by linarith
  have hfloor_le:((⌊t⌋₊:ℕ):ℝ) ≤ t := Nat.floor_le ht_pos.le
  have htwo:t ≤ ((⌊t⌋₊:ℕ):ℝ)*2 := by
    have hlt:t < ((⌊t⌋₊:ℕ):ℝ)+1 := Nat.lt_floor_add_one t
    grind only
  have habs:Real.log ((⌊t⌋₊:ℕ):ℝ)-Real.log t ≤ 0 := by
    exact sub_nonpos.mpr (Real.log_le_log hfloor_pos hfloor_le)
  rw [abs_of_nonpos habs,neg_sub,← Real.log_div
    (show t ≠ 0 by linarith)
    (show (((⌊t⌋₊:ℕ):ℝ) ≠ 0) by positivity)]
  have hratio_pos:0 < t/(((⌊t⌋₊:ℕ):ℝ)) := by positivity
  refine Real.log_le_log hratio_pos ?_
  exact (div_le_iff₀' hfloor_pos).mpr htwo
lemma vonManInvSumFloBouErr {x:ℝ} (hx:2 ≤ x) :
    |vonManInvSum ⌊x⌋₊-Real.log x| ≤
      Real.log 4+5+Real.log 2 := by
  have hfloor:2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  calc
    |vonManInvSum ⌊x⌋₊-Real.log x|
      ≤ |vonManInvSum ⌊x⌋₊-Real.log ((⌊x⌋₊:ℕ):ℝ)| +
          |Real.log ((⌊x⌋₊:ℕ):ℝ)-Real.log x| := by
            simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
              abs_sub_le (vonManInvSum ⌊x⌋₊)
                (Real.log ((⌊x⌋₊:ℕ):ℝ)) (Real.log x)
    _ ≤ (Real.log 4+5)+Real.log 2 :=
      add_le_add (vonManInvSumBouErr hfloor)
        (absLogFloSubLogLeLog2 hx)
noncomputable def logWeiPErr (x:ℝ):ℝ :=
  logWeiPSum ⌊x⌋₊-Real.log x
lemma logWeiPErrAbsLe {x:ℝ} (hx:2 ≤ x) :
    |logWeiPErr x| ≤
      Real.log 4+5+Real.log 2+nonVonManC := by
  let R:ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊,(if n.Prime then 0 else Λ n)/n
  have hR0:0 ≤ R := by
    exact sum_nonneg fun n _ => by
      split_ifs
      · simp
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hRC:R ≤ nonVonManC :=
    sumNonVonManDivLeC ⌊x⌋₊
  have hA := vonManInvSumFloBouErr hx
  have hdecomp := vonManInvSumEqLogWeiPSumAdd ⌊x⌋₊
  rw [abs_le] at hA ⊢
  constructor
  · dsimp [logWeiPErr]
    rw [hdecomp] at hA
    dsimp [R] at hR0 hRC ⊢
    linarith
  · dsimp [logWeiPErr]
    rw [hdecomp] at hA
    dsimp [R] at hR0 hRC ⊢
    linarith
private lemma sumIoc1EqSumIoc0Aux {f:ℕ → ℝ} {N:ℕ}
    (hN:1 ≤ N) (hf1:f 1 = 0) :
    ∑ n ∈ Ioc 1 N,f n = ∑ n ∈ Ioc 0 N,f n := by
  calc
    ∑ n ∈ Ioc 1 N,f n = f 1+∑ n ∈ Ioc 1 N,f n := by rw [hf1,zero_add]
    _ = ∑ n ∈ Icc 1 N,f n := add_sum_Ioc_eq_sum_Icc hN
    _ = ∑ n ∈ Ioc 0 N,f n := by congr 1
private lemma sumIoc1EqSumIcc0Aux {f:ℕ → ℝ} {N:ℕ}
    (hN:1 ≤ N) (hf1:f 1 = 0) (hf0:f 0 = 0) :
    ∑ n ∈ Ioc 1 N,f n = ∑ n ∈ Icc 0 N,f n := by
  calc
    ∑ n ∈ Ioc 1 N,f n = f 1+∑ n ∈ Ioc 1 N,f n := by rw [hf1,zero_add]
    _ = ∑ n ∈ Icc 1 N,f n := add_sum_Ioc_eq_sum_Icc hN
    _ = ∑ n ∈ Ioc 0 N,f n := by
      congr 1
    _ = ∑ n ∈ Icc 0 N,f n := by
      rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),hf0,zero_add]
private lemma sumDivLogEq {x:ℝ} (hx:2 ≤ x) (f:ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊x⌋₊,f n/Real.log n =
      (∑ n ∈ Ioc 1 ⌊x⌋₊,f n)/Real.log x +
        ∫ t in 2..x,
          (∑ n ∈ Ioc 1 ⌊t⌋₊,f n)/(t*Real.log t^2) := by
  let g:ℕ → ℝ := fun n => if n < 2 then 0 else f n
  trans ∑ n ∈ Icc 0 ⌊x⌋₊,(Real.log n)⁻¹*g n
  · rw [← sumIoc1EqSumIcc0Aux (Nat.le_floor (by grind))
      (by simp) (by simp)]
    refine sum_congr rfl fun n hn => ?_
    have hn1:¬n ≤ 1 := by simp_all
    simp [g,hn1]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := fun n => (Real.log n)⁻¹)
    (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm,← div_eq_mul_inv,
      ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sumIoc1EqSumIcc0Aux (Nat.le_floor (by grind))
        (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      simp only [mem_Ioc] at hn
      have hn1:¬n ≤ 1 := by linarith
      simp [g,hn1]
    · rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht => ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sumIoc1EqSumIcc0Aux (Nat.le_floor (by grind))
        (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn => ?_
      simp only [mem_Ioc] at hn
      have hn1:¬n ≤ 1 := by linarith
      simp [g,hn1]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have:Real.log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext y; rw [deriv_inv_log]
    have:Real.log t^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private lemma intConDivMulLogSq {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    IntegrableOn (fun t => c/(t*Real.log t^2)) (Set.Ioi x) volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply Integrable.const_mul
  refine integrableOn_Ioi_deriv_of_nonneg' ?_ ?_
    Real.tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have hlog:Real.log t ≠ 0 := by simp; grind
    have hdiff:DifferentiableAt ℝ (fun y => -(Real.log y)⁻¹) t := by
      fun_prop (disch := grind)
    refine hdiff.hasDerivAt.congr_deriv ?_
    simp [deriv_inv_log_apply]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private lemma intLogWeiPErrDivMulLogSq
    {x:ℝ} (hx:2 ≤ x) :
    IntegrableOn
      (fun t => logWeiPErr t/(t*Real.log t^2))
      (Set.Ioi x) volume := by
  let C := Real.log 4+5+Real.log 2+nonVonManC
  have hC:0 < C := by
    dsimp [C]
    positivity [nonVonManCNn]
  apply Integrable.mono (intConDivMulLogSq C hx)
  · exact Measurable.aestronglyMeasurable (by
      unfold logWeiPErr logWeiPSum
      fun_prop)
  · filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,Real.norm_eq_abs,norm_mul,norm_pow,sq_abs,
      abs_of_pos hC]
    gcongr
    exact logWeiPErrAbsLe (by linarith)
private lemma derLogLog {x:ℝ} (hx:1 < x) :
    deriv (fun t => Real.log (Real.log t)) x = 1/(x*Real.log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind),deriv_log]
  field
private lemma int1DivMulLog {x:ℝ} (hx:2 ≤ x) :
    ∫ t in 2..x,1/(t*Real.log t) =
      Real.log (Real.log x)-Real.log (Real.log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub
    (f := fun t => Real.log (Real.log t))]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [derLogLog]
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    have:Real.log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := fun t => 1/(t*Real.log t))
    · refine fun t ht => ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      have:Real.log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      exact derLogLog (by linarith)
private lemma ivInt1DivMulLog {x:ℝ} (hx:2 ≤ x) :
    IntervalIntegrable (fun t => 1/(t*Real.log t)) volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht =>
    ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:Real.log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private lemma intConDivMulLogSqAux {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    ∫ t in Set.Ioi x,c/(t*Real.log t^2) = c/Real.log x := by
  convert integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0)
    (f := fun y => -c/Real.log y) ?_
    (intConDivMulLogSq c hx) ?_ using 1
  · grind
  · intro t ht
    simp at ht
    refine (HasDerivAt.fun_div (hasDerivAt_const _ (-c))
      (hasDerivAt_log (by linarith)) ?_).congr_deriv ?_
    · simp
      grind
    · grind
  · have h := Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c)
    simpa [div_eq_mul_inv] using! h
noncomputable def invPSumRea (x:ℝ):ℝ :=
  ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime,(p:ℝ)⁻¹
private lemma sumIccLogWeiEq (x:ℝ) :
    ∑ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime,Real.log p/p =
      logWeiPSum ⌊x⌋₊ := by
  rw [logWeiPSum]
  congr 1
noncomputable def invPMerC:ℝ :=
  (∫ t in Set.Ioi 2,
      logWeiPErr t/(t*Real.log t^2)) +
    1-Real.log (Real.log 2)
noncomputable def invPMerErr (x:ℝ):ℝ :=
  invPSumRea x-Real.log (Real.log x) -
    invPMerC
lemma invPMerErrEq {x:ℝ} (hx:2 ≤ x) :
    invPMerErr x =
      logWeiPErr x/Real.log x -
        ∫ t in Set.Ioi x,
          logWeiPErr t/(t*Real.log t^2) := by
  unfold invPMerErr invPSumRea
  rw [sum_filter,
    ← sumIoc1EqSumIoc0Aux (Nat.le_floor (by grind))
      (by simp [Nat.not_prime_one])]
  have hterm (n:ℕ) :
      (if n.Prime then (n:ℝ)⁻¹ else 0) =
        (if n.Prime then Real.log n/n else 0)/Real.log n := by
    split_ifs with hn
    · have hlog:Real.log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · simp
  simp_rw [hterm]
  rw [sumDivLogEq hx,
    sumIoc1EqSumIcc0Aux (Nat.le_floor (by grind))
      (by simp) (by simp),← sum_filter,sumIccLogWeiEq]
  have hmain :
      ∫ t in 2..x,
          (∑ n ∈ Ioc 1 ⌊t⌋₊,
            if n.Prime then Real.log n/n else 0) /
              (t*Real.log t^2) =
        ∫ t in 2..x,
          (1/(t*Real.log t) +
            logWeiPErr t/(t*Real.log t^2)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [sumIoc1EqSumIcc0Aux (Nat.le_floor (by grind))
      (by simp) (by simp),← sum_filter,sumIccLogWeiEq]
    unfold logWeiPErr
    field
  rw [hmain,intervalIntegral.integral_add]
  · rw [int1DivMulLog hx,
      show logWeiPSum ⌊x⌋₊ =
        Real.log x+logWeiPErr x by
          unfold logWeiPErr
          ring,
      add_div,
      div_self (by simp; grind)]
    unfold invPMerC
    calc
      _ = logWeiPErr x/Real.log x +
          (∫ t in 2..x,
            logWeiPErr t/(t*Real.log t^2)) -
          (∫ t in Set.Ioi 2,
            logWeiPErr t/(t*Real.log t^2)) := by ring
      _ = _ := by
        rw [← intervalIntegral.integral_interval_add_Ioi
          (intLogWeiPErrDivMulLogSq (by rfl))
          (intLogWeiPErrDivMulLogSq hx)]
        ring
  · exact ivInt1DivMulLog hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact (intLogWeiPErrDivMulLogSq
      (x := 2) (by rfl)).mono (by grind) (by rfl)
noncomputable def invPMerErrC:ℝ :=
  2*(Real.log 4+5+Real.log 2+nonVonManC)
lemma invPMerErrCPos :
    0 < invPMerErrC := by
  unfold invPMerErrC
  positivity [nonVonManCNn]
lemma invPMerErrAbsLe {x:ℝ} (hx:2 ≤ x) :
    |invPMerErr x| ≤
      invPMerErrC/Real.log x := by
  let C := Real.log 4+5+Real.log 2+nonVonManC
  have hC:0 < C := by
    dsimp [C]
    positivity [nonVonManCNn]
  have hlog:0 < Real.log x := Real.log_pos (by linarith)
  rw [invPMerErrEq hx,abs_le']
  constructor
  · have hE:logWeiPErr x ≤ C := by
      simpa [C] using (abs_le.mp (logWeiPErrAbsLe hx)).2
    have htail :
        ∫ t in Set.Ioi x,
            logWeiPErr t/(t*Real.log t^2) ≥
          (-C)/Real.log x := calc
      _ ≥ ∫ t in Set.Ioi x,(-C)/(t*Real.log t^2) := by
        apply setIntegral_mono_on
          (intConDivMulLogSq (-C) hx)
          (intLogWeiPErrDivMulLogSq hx)
          (by measurability)
        intro y hy
        simp only [Set.mem_Ioi] at hy
        have hden:0 ≤ y*Real.log y^2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        apply div_le_div_of_nonneg_right _ hden
        simpa [C] using (abs_le.mp
          (logWeiPErrAbsLe (x := y) (by linarith))).1
      _ = _ := intConDivMulLogSqAux (-C) hx
    have hEdiv := div_le_div_of_nonneg_right hE hlog.le
    calc
      logWeiPErr x/Real.log x -
          ∫ t in Set.Ioi x,
            logWeiPErr t/(t*Real.log t^2) ≤
          C/Real.log x-(-C/Real.log x) :=
        sub_le_sub hEdiv htail
      _ = invPMerErrC/Real.log x := by
        simp only [invPMerErrC,C]
        ring
  · have hE : -C ≤ logWeiPErr x := by
      simpa [C] using (abs_le.mp (logWeiPErrAbsLe hx)).1
    have htail :
        ∫ t in Set.Ioi x,
            logWeiPErr t/(t*Real.log t^2) ≤
          C/Real.log x := calc
      _ ≤ ∫ t in Set.Ioi x,C/(t*Real.log t^2) := by
        apply setIntegral_mono_on
          (intLogWeiPErrDivMulLogSq hx)
          (intConDivMulLogSq C hx)
          (by measurability)
        intro y hy
        simp only [Set.mem_Ioi] at hy
        have hden:0 ≤ y*Real.log y^2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        apply div_le_div_of_nonneg_right _ hden
        simpa [C] using (abs_le.mp
          (logWeiPErrAbsLe (x := y) (by linarith))).2
      _ = _ := intConDivMulLogSqAux C hx
    have hEdiv := div_le_div_of_nonneg_right hE hlog.le
    calc
      -(logWeiPErr x/Real.log x -
          ∫ t in Set.Ioi x,
            logWeiPErr t/(t*Real.log t^2)) =
          (∫ t in Set.Ioi x,
            logWeiPErr t/(t*Real.log t^2)) -
              logWeiPErr x/Real.log x := by ring
      _ ≤ C/Real.log x-(-C/Real.log x) :=
        sub_le_sub htail hEdiv
      _ = invPMerErrC/Real.log x := by
        simp only [invPMerErrC,C]
        ring
end Erdos730.FullDensity
end

-- PrimeBands
section
open Filter Finset
open scoped Topology
namespace Erdos730.FullDensity
noncomputable def fDPBLo (r:ℕ) (X:ℝ):ℝ :=
  X^(((r+2:ℕ):ℝ)⁻¹)
noncomputable def fDPBUp (r:ℕ) (X:ℝ):ℝ :=
  X^(((r+1:ℕ):ℝ)⁻¹)
noncomputable def fDInvPB (r:ℕ) (X:ℝ):ℝ :=
  invPSumRea (fDPBUp r X) -
    invPSumRea (fDPBLo r X)
noncomputable def fDPBMaiTer (r:ℕ):ℝ :=
  Real.log (((r+2:ℕ):ℝ)/((r+1:ℕ):ℝ))
lemma fDPBLoPos (r:ℕ) {X:ℝ} (hX:0 < X) :
    0 < fDPBLo r X := by
  exact Real.rpow_pos_of_pos hX _
lemma fDPBUpPos (r:ℕ) {X:ℝ} (hX:0 < X) :
    0 < fDPBUp r X := by
  exact Real.rpow_pos_of_pos hX _
lemma logFDPBLo (r:ℕ) {X:ℝ} (hX:0 < X) :
    Real.log (fDPBLo r X) =
      (((r+2:ℕ):ℝ)⁻¹)*Real.log X := by
  exact Real.log_rpow hX _
lemma logFDPBUp (r:ℕ) {X:ℝ} (hX:0 < X) :
    Real.log (fDPBUp r X) =
      (((r+1:ℕ):ℝ)⁻¹)*Real.log X := by
  exact Real.log_rpow hX _
lemma fDPBLoLeUp (r:ℕ) {X:ℝ} (hX:1 ≤ X) :
    fDPBLo r X ≤ fDPBUp r X := by
  apply Real.rpow_le_rpow_of_exponent_le hX
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  norm_num
lemma fDPBLogSubEq (r:ℕ) {X:ℝ} (hX:1 < X) :
    Real.log (Real.log (fDPBUp r X)) -
        Real.log (Real.log (fDPBLo r X)) =
      fDPBMaiTer r := by
  rw [logFDPBUp r (zero_lt_one.trans hX),
    logFDPBLo r (zero_lt_one.trans hX)]
  have hlog:Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hr1:(((r+1:ℕ):ℝ)) ≠ 0 := by positivity
  have hr2:(((r+2:ℕ):ℝ)) ≠ 0 := by positivity
  rw [← Real.log_div (mul_ne_zero (inv_ne_zero hr1) hlog)
    (mul_ne_zero (inv_ne_zero hr2) hlog)]
  unfold fDPBMaiTer
  congr 1
  field_simp
lemma fDInvPBSubMaiAbsLeOfBou
    (r:ℕ) {M C X:ℝ} (hX:1 < X)
    (hlower:2 ≤ fDPBLo r X)
    (hMertens:∀ x:ℝ,2 ≤ x →
      |invPSumRea x-Real.log (Real.log x)-M| ≤
        C/Real.log x) :
    |fDInvPB r X -
        fDPBMaiTer r| ≤
      C*(((2*r+3:ℕ):ℝ))/Real.log X := by
  have hupper:2 ≤ fDPBUp r X :=
    hlower.trans (fDPBLoLeUp r hX.le)
  have hlowError := hMertens (fDPBLo r X) hlower
  have huppError := hMertens (fDPBUp r X) hupper
  have hlog:Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hr1:(((r+1:ℕ):ℝ)) ≠ 0 := by positivity
  have hr2:(((r+2:ℕ):ℝ)) ≠ 0 := by positivity
  have hrewrite :
      fDInvPB r X -
          fDPBMaiTer r =
        (invPSumRea (fDPBUp r X) -
            Real.log (Real.log (fDPBUp r X))-M) -
          (invPSumRea (fDPBLo r X) -
            Real.log (Real.log (fDPBLo r X))-M) := by
    unfold fDInvPB
    rw [← fDPBLogSubEq r hX]
    ring
  rw [hrewrite]
  calc
    |(invPSumRea (fDPBUp r X) -
          Real.log (Real.log (fDPBUp r X))-M) -
        (invPSumRea (fDPBLo r X) -
          Real.log (Real.log (fDPBLo r X))-M)| ≤
        |invPSumRea (fDPBUp r X) -
          Real.log (Real.log (fDPBUp r X))-M| +
        |invPSumRea (fDPBLo r X) -
          Real.log (Real.log (fDPBLo r X))-M| :=
      abs_sub _ _
    _ ≤ C/Real.log (fDPBUp r X) +
        C/Real.log (fDPBLo r X) :=
      add_le_add huppError hlowError
    _ = C*(((2*r+3:ℕ):ℝ))/Real.log X := by
      rw [logFDPBUp r (zero_lt_one.trans hX),
        logFDPBLo r (zero_lt_one.trans hX)]
      field_simp
      push_cast
      ring
lemma fDInvPBLeOfBou
    (r:ℕ) {M C X:ℝ} (hC:0 ≤ C) (hX:1 < X)
    (hlower:2 ≤ fDPBLo r X)
    (hMertens:∀ x:ℝ,2 ≤ x →
      |invPSumRea x-Real.log (Real.log x)-M| ≤
        C/Real.log x) :
    fDInvPB r X ≤
      fDPBMaiTer r +
        2*C*(((r+2:ℕ):ℝ))/Real.log X := by
  have habs := fDInvPBSubMaiAbsLeOfBou
    r hX hlower hMertens
  have hsub := (le_abs_self
    (fDInvPB r X -
      fDPBMaiTer r)).trans habs
  have hlog:0 < Real.log X := Real.log_pos hX
  have hcoeff :
      C*(((2*r+3:ℕ):ℝ))/Real.log X ≤
        2*C*(((r+2:ℕ):ℝ))/Real.log X := by
    apply div_le_div_of_nonneg_right _ hlog.le
    push_cast
    nlinarith
  linarith
lemma fDInvPBLe
    (r:ℕ) {X:ℝ} (hX:1 < X)
    (hlower:2 ≤ fDPBLo r X) :
    fDInvPB r X ≤
      fDPBMaiTer r +
        2*invPMerErrC *
          (((r+2:ℕ):ℝ))/Real.log X := by
  refine fDInvPBLeOfBou
    (M := invPMerC)
    (C := invPMerErrC) r
    invPMerErrCPos.le hX hlower ?_
  intro x hx
  simpa only [invPMerErr] using
    invPMerErrAbsLe hx
lemma limInvPMerErrAtTop :
    Tendsto invPMerErr atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero'
  · exact Eventually.of_forall fun X ↦ abs_nonneg _
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with X hX
    exact invPMerErrAbsLe hX
  · simpa [div_eq_mul_inv] using
      Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul
        invPMerErrC
lemma limFDInvPB (r:ℕ) :
    Tendsto (fDInvPB r) atTop
      (𝓝 (fDPBMaiTer r)) := by
  have hlowerTop:Tendsto (fDPBLo r) atTop atTop := by
    exact tendsto_rpow_atTop (by positivity)
  have hupperTop:Tendsto (fDPBUp r) atTop atTop := by
    exact tendsto_rpow_atTop (by positivity)
  have hlowerError := limInvPMerErrAtTop.comp hlowerTop
  have hupperError := limInvPMerErrAtTop.comp hupperTop
  have hlim := (hupperError.sub hlowerError).add
    (tendsto_const_nhds:Tendsto
      (fun _:ℝ ↦ fDPBMaiTer r) atTop
      (𝓝 (fDPBMaiTer r)))
  have hlim':Tendsto
      (fun X:ℝ ↦
        invPMerErr (fDPBUp r X) -
          invPMerErr (fDPBLo r X) +
            fDPBMaiTer r)
      atTop (𝓝 (fDPBMaiTer r)) := by
    simpa only [Function.comp_apply,sub_zero,zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  unfold fDInvPB invPMerErr
  rw [← fDPBLogSubEq r hX]
  ring
lemma limFDInvPBNat (r:ℕ) :
    Tendsto (fun X:ℕ ↦ fDInvPB r (X:ℝ))
      atTop (𝓝 (fDPBMaiTer r)) :=
  (limFDInvPB r).comp
    tendsto_natCast_atTop_atTop
noncomputable def trPBLo (X:ℝ):ℝ :=
  Real.sqrt X
noncomputable def trPBUp (X:ℝ):ℝ :=
  Real.sqrt X*Real.log X^2
noncomputable def trInvPB (X:ℝ):ℝ :=
  invPSumRea (trPBUp X) -
    invPSumRea (trPBLo X)
lemma logTrPBLo {X:ℝ} (hX:0 ≤ X) :
    Real.log (trPBLo X) = Real.log X/2 := by
  exact Real.log_sqrt hX
lemma logTrPBUp {X:ℝ} (hX:1 < X) :
    Real.log (trPBUp X) =
      Real.log X/2+2*Real.log (Real.log X) := by
  have hsqrt:Real.sqrt X ≠ 0 := (Real.sqrt_pos.2 (zero_lt_one.trans hX)).ne'
  have hlog:Real.log X ≠ 0 := (Real.log_pos hX).ne'
  rw [trPBUp,Real.log_mul hsqrt (pow_ne_zero 2 hlog),
    Real.log_sqrt (zero_lt_one.trans hX).le,Real.log_pow]
  norm_num
lemma trPBLogSubEq {X:ℝ}
    (hX:Real.exp 1 < X) :
    Real.log (Real.log (trPBUp X)) -
        Real.log (Real.log (trPBLo X)) =
      Real.log
        (1+4*Real.log (Real.log X)/Real.log X) := by
  have hexp:1 < Real.exp 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (zero_lt_one:(0:ℝ) < 1))
  have hX1:1 < X := hexp.trans hX
  have hlog:0 < Real.log X := Real.log_pos hX1
  have honeLog:1 < Real.log X := by
    apply Real.exp_lt_exp.mp
    simpa [Real.exp_log (zero_lt_one.trans hX1)] using hX
  have hlowerLog:0 < Real.log (trPBLo X) := by
    rw [logTrPBLo (zero_lt_one.trans hX1).le]
    positivity
  have hupperLog:0 < Real.log (trPBUp X) := by
    rw [logTrPBUp hX1]
    have hloglog:0 < Real.log (Real.log X) := Real.log_pos honeLog
    positivity
  rw [← Real.log_div hupperLog.ne' hlowerLog.ne',
    logTrPBUp hX1,
    logTrPBLo (zero_lt_one.trans hX1).le]
  congr 1
  field_simp [hlog.ne']
  ring
private lemma limLogLogDivLogAtTop :
    Tendsto (fun X:ℝ ↦ Real.log (Real.log X)/Real.log X)
      atTop (𝓝 0) := by
  simpa using!
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      Real.tendsto_log_atTop
lemma limTrPBLogSub :
    Tendsto (fun X:ℝ ↦
      Real.log (Real.log (trPBUp X)) -
        Real.log (Real.log (trPBLo X)))
      atTop (𝓝 0) := by
  have hinside:Tendsto
      (fun X:ℝ ↦
        1+4*Real.log (Real.log X)/Real.log X)
      atTop (𝓝 1) := by
    simpa only [mul_div_assoc,mul_zero,add_zero] using
      (tendsto_const_nhds:Tendsto (fun _:ℝ ↦ (1:ℝ)) atTop (𝓝 1)).add
        (limLogLogDivLogAtTop.const_mul 4)
  have hlog:Tendsto
      (fun X:ℝ ↦
        Real.log (1+4*Real.log (Real.log X)/Real.log X))
      atTop (𝓝 0) := by
    simpa using! (Real.continuousAt_log one_ne_zero).tendsto.comp hinside
  apply hlog.congr'
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
  exact (trPBLogSubEq hX).symm
lemma limTrInvPB :
    Tendsto trInvPB atTop (𝓝 0) := by
  have hlowerTop:Tendsto trPBLo atTop atTop := by
    exact Real.tendsto_sqrt_atTop
  have hlogSqTop:Tendsto (fun X:ℝ ↦ Real.log X^2)
      atTop atTop := by
    exact (tendsto_pow_atTop (by norm_num:(2:ℕ) ≠ 0)).comp
      Real.tendsto_log_atTop
  have hupperTop:Tendsto trPBUp atTop atTop := by
    exact hlowerTop.atTop_mul_atTop₀ hlogSqTop
  have hlowerError := limInvPMerErrAtTop.comp hlowerTop
  have hupperError := limInvPMerErrAtTop.comp hupperTop
  have hlim := (hupperError.sub hlowerError).add
    limTrPBLogSub
  have hlim':Tendsto
      (fun X:ℝ ↦
        invPMerErr (trPBUp X) -
          invPMerErr (trPBLo X) +
            (Real.log (Real.log (trPBUp X)) -
              Real.log (Real.log (trPBLo X))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_zero,zero_add] using hlim
  apply hlim'.congr'
  filter_upwards with X
  unfold trInvPB invPMerErr
  ring
lemma limTrInvPBNat :
    Tendsto (fun X:ℕ ↦ trInvPB (X:ℝ))
      atTop (𝓝 0) :=
  limTrInvPB.comp tendsto_natCast_atTop_atTop
end Erdos730.FullDensity
end

-- TransitionDensity
section
open Filter Finset
open scoped Topology
namespace Erdos730.TransitionDensity
open BranchEvents DensityEvents FullDensityCore ConsecutiveTransition
open FullDensity
noncomputable def trTopCut (X:ℕ):ℕ :=
  ⌊trPBUp (X:ℝ)⌋₊
noncomputable def trPSet (X:ℕ):Finset ℕ :=
  (Ioc (Nat.sqrt X) (trTopCut X)).filter Nat.Prime
def brSlo:Branch → ℕ
  | .P => 222138
  | .Q => 380808
  | .R => 148092
  | .S => 380808
def brOff:Branch → ℕ
  | .P => 11
  | .Q => 13
  | .R => 5
  | .S => 19
lemma brValEqSloMulAdd (L:Branch) (x:ℕ) :
    brVal L x = brSlo L*x+brOff L := by
  cases L with
  | P => simpa [brVal,brSlo,brOff] using
      (brExp x).1
  | Q => simpa [brVal,brSlo,brOff] using
      (brExp x).2.1
  | R => simpa [brVal,brSlo,brOff] using
      (brExp x).2.2.1
  | S => simpa [brVal,brSlo,brOff] using
      (brExp x).2.2.2
lemma brSloPos (L:Branch):0 < brSlo L := by
  cases L <;> norm_num [brSlo]
lemma brSloLeMax (L:Branch):brSlo L ≤ 380808 := by
  cases L <;> norm_num [brSlo]
noncomputable def brDivPar
    (L:Branch) (p X:ℕ):Finset ℕ :=
  (parRan X).filter fun x => p ∣ brVal L x
lemma brRooModEq
    {L:Branch} {p x y:ℕ} (hp:p.Prime)
    (hslope:brSlo L < p)
    (hx:p ∣ brVal L x) (hy:p ∣ brVal L y) :
    x ≡ y [MOD p] := by
  have hvalues:brVal L x ≡ brVal L y [MOD p] :=
    hx.modEq_zero_nat.trans hy.modEq_zero_nat.symm
  rw [brValEqSloMulAdd,brValEqSloMulAdd] at hvalues
  have hmul:brSlo L*x ≡ brSlo L*y [MOD p] :=
    (Nat.ModEq.refl (brOff L)).add_right_cancel hvalues
  have hnot:¬p ∣ brSlo L :=
    Nat.not_dvd_of_pos_of_lt (brSloPos L) hslope
  have hcop:Nat.Coprime p (brSlo L) :=
    (hp.coprime_iff_not_dvd).2 hnot
  exact Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hmul
lemma cdLeDivAdd1OfModEq
    {S:Finset ℕ} {p v X:ℕ}
    (hbound:∀ x ∈ S,x ≤ X)
    (hmod:∀ x ∈ S,x ≡ v [MOD p]) :
    S.card ≤ X/p+1 := by
  have hcard := Finset.card_le_card_of_injOn
    (fun x:ℕ => x/p)
    (s := S) (t := Finset.range (X/p+1))
    (fun x hx => by
      simpa using Nat.lt_succ_of_le
        (Nat.div_le_div_right (hbound x hx)))
    (fun x hx y hy hdiv => by
      change x/p = y/p at hdiv
      have hxy:x ≡ y [MOD p] :=
        (hmod x hx).trans (hmod y hy).symm
      unfold Nat.ModEq at hxy
      calc
        x = p*(x/p)+x % p := (Nat.div_add_mod x p).symm
        _ = p*(y/p)+y % p := by rw [hdiv,hxy]
        _ = y := Nat.div_add_mod y p)
  simpa using hcard
lemma brDivParCdLe
    {L:Branch} {p X:ℕ} (hp:p.Prime)
    (hslope:brSlo L < p) :
    (brDivPar L p X).card ≤ X/p+1 := by
  classical
  by_cases hempty:brDivPar L p X = ∅
  · simp [hempty]
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    apply cdLeDivAdd1OfModEq
    · intro x hx
      exact (memParRan.mp
        (Finset.mem_filter.mp hx).1).2
    · intro x hx
      exact brRooModEq hp hslope
        (Finset.mem_filter.mp hx).2
        (Finset.mem_filter.mp hv).2
abbrev TrKey := Σ _L:Branch,Σ _p:ℕ,ℕ
def trWKey (w:LcBrW):TrKey :=
  ⟨lcWBr w,
    ⟨lcWP w,lcWPar w⟩⟩
noncomputable def trDivKey (X:ℕ):Finset TrKey :=
  (Finset.univ:Finset Branch).sigma fun L =>
    (trPSet X).sigma fun p =>
      brDivPar L p X
lemma trWKeyMapT (X:ℕ) :
    Set.MapsTo trWKey
      (lcTrPWsUT X (Nat.sqrt X) (trTopCut X) :
        Set LcBrW)
      (trDivKey X:Set TrKey) := by
  intro w hw
  change w ∈ lcTrPWsUT X (Nat.sqrt X)
    (trTopCut X) at hw
  change trWKey w ∈ trDivKey X
  have htrans := Finset.mem_filter.mp hw
  have hlocal := memLcBrWsUT.mp htrans.1
  rw [trDivKey]
  simp only [trWKey,Finset.mem_sigma,Finset.mem_univ,
    true_and]
  constructor
  · rw [trPSet,Finset.mem_filter,Finset.mem_Ioc]
    exact ⟨⟨htrans.2.2.1,htrans.2.2.2⟩,hlocal.2.1⟩
  · rw [brDivPar,Finset.mem_filter]
    exact ⟨(memWBox.mp hlocal.1).1,
      pDvdFacOfExaPPwCof hlocal.2.2.2.1⟩
lemma trWKeyInjOn (X:ℕ) :
    Set.InjOn trWKey
      (lcTrPWsUT X (Nat.sqrt X) (trTopCut X) :
        Set LcBrW) := by
  rintro ⟨L,x,p,a,d⟩ hw ⟨K,y,q,b,e⟩ hv hkey
  simp only [trWKey,lcWBr,lcWP,
    lcWPar,Sigma.mk.injEq] at hkey
  rcases hkey with ⟨rfl,rfl,rfl⟩
  have hwa := (Finset.mem_filter.mp hw).2.1
  have hvb := (Finset.mem_filter.mp hv).2.1
  change a = 1 at hwa
  change b = 1 at hvb
  subst a
  subst b
  have hwd := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hw).1).2.2.2.1.2.1
  have hve := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hv).1).2.2.2.1.2.1
  change brVal L x = p^1*d at hwd
  change brVal L x = p^1*e at hve
  have hp:0 < p := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hw).1).2.1.pos
  have hde:d = e := by
    apply Nat.mul_left_cancel (pow_pos hp 1)
    rw [← hwd,← hve]
  subst e
  rfl
lemma trWsCdLeKey (X:ℕ) :
    (lcTrPWsUT X (Nat.sqrt X)
      (trTopCut X)).card ≤
        (trDivKey X).card :=
  Finset.card_le_card_of_injOn trWKey
    (trWKeyMapT X) (trWKeyInjOn X)
lemma trDivKeyCd (X:ℕ) :
    (trDivKey X).card =
      ∑ L:Branch,∑ p ∈ trPSet X,
        (brDivPar L p X).card := by
  simp [trDivKey,Finset.card_sigma]
lemma trWsCdLeSum (X:ℕ)
    (hroot:380808 ≤ Nat.sqrt X) :
    (lcTrPWsUT X (Nat.sqrt X)
      (trTopCut X)).card ≤
        4*∑ p ∈ trPSet X,(X/p+1) := by
  calc
    _ ≤ (trDivKey X).card :=
      trWsCdLeKey X
    _ = ∑ L:Branch,∑ p ∈ trPSet X,
        (brDivPar L p X).card :=
      trDivKeyCd X
    _ ≤ ∑ _L:Branch,∑ p ∈ trPSet X,
        (X/p+1) := by
      apply Finset.sum_le_sum
      intro L _hL
      apply Finset.sum_le_sum
      intro p hp
      have hpMem := Finset.mem_filter.mp hp
      exact brDivParCdLe hpMem.2
        ((brSloLeMax L).trans_lt
          (hroot.trans_lt (Finset.mem_Ioc.mp hpMem.1).1))
    _ = _ := by
      have hcard:Fintype.card Branch = 4 := by decide
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard]
      norm_num
noncomputable def trPMas (X:ℕ):ℝ :=
  ∑ p ∈ trPSet X,(p:ℝ)⁻¹
lemma trPMasEqB {X:ℕ}
    (hcut:Nat.sqrt X ≤ trTopCut X) :
    trPMas X = trInvPB (X:ℝ) := by
  have hdis:Disjoint
      ((Ioc 0 (Nat.sqrt X)).filter Nat.Prime)
      ((Ioc (Nat.sqrt X) (trTopCut X)).filter Nat.Prime) :=
    Finset.disjoint_filter_filter
      (Finset.Ioc_disjoint_Ioc_of_le (le_refl (Nat.sqrt X)))
  have hunion :
      (Ioc 0 (Nat.sqrt X)).filter Nat.Prime ∪
          (Ioc (Nat.sqrt X) (trTopCut X)).filter Nat.Prime =
        (Ioc 0 (trTopCut X)).filter Nat.Prime := by
    rw [← Finset.filter_union,
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hcut]
  have hsum := Finset.sum_union hdis
    (f := fun p:ℕ ↦ (p:ℝ)⁻¹)
  rw [hunion] at hsum
  unfold trPMas trPSet
  rw [trInvPB,invPSumRea,
    invPSumRea,trPBLo,trTopCut,
    Real.nat_floor_real_sqrt_eq_nat_sqrt]
  unfold trTopCut at hsum
  linarith
lemma evSqrLeTrTopCut :
    ∀ᶠ X:ℕ in atTop,Nat.sqrt X ≤ trTopCut X := by
  filter_upwards [eventually_ge_atTop 3] with X hX
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
  apply Nat.floor_mono
  have hXpos:(0:ℝ) < X := by exact_mod_cast (by omega:0 < X)
  have hexp:Real.exp 1 < (X:ℝ) :=
    Real.exp_one_lt_three.trans_le (by exact_mod_cast hX)
  have hlog:1 < Real.log (X:ℝ) := by
    apply Real.exp_lt_exp.mp
    simpa [Real.exp_log hXpos] using hexp
  have hsqrt:0 ≤ Real.sqrt (X:ℝ) := Real.sqrt_nonneg _
  unfold trPBUp
  nlinarith [sq_nonneg (Real.log (X:ℝ)-1)]
lemma limTrPMas :
    Tendsto trPMas atTop (𝓝 0) := by
  apply limTrInvPBNat.congr'
  filter_upwards [evSqrLeTrTopCut] with X hcut
  exact (trPMasEqB hcut).symm
lemma trWsCasCdLe (X:ℕ)
    (hroot:380808 ≤ Nat.sqrt X) :
    ((lcTrPWsUT X (Nat.sqrt X)
      (trTopCut X)).card:ℝ) ≤
        4*((X:ℝ)*trPMas X +
          (trPSet X).card) := by
  have hnat := trWsCdLeSum X hroot
  calc
    ((lcTrPWsUT X (Nat.sqrt X)
      (trTopCut X)).card:ℝ) ≤
        ((4*∑ p ∈ trPSet X,(X/p+1):ℕ):ℝ) := by
      exact_mod_cast hnat
    _ = 4*∑ p ∈ trPSet X,
        (((X/p+1:ℕ):ℝ)) := by push_cast; ring
    _ ≤ 4*∑ p ∈ trPSet X,
        ((X:ℝ)/(p:ℝ)+1) := by
      gcongr with p hp
      simpa only [Nat.cast_add,Nat.cast_one] using
        add_le_add (Nat.cast_div_le (m := X) (n := p) (α := ℝ)) le_rfl
    _ = 4*((X:ℝ)*trPMas X +
        (trPSet X).card) := by
      unfold trPMas
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp
lemma nTrWsLe (X:ℕ)
    (hX:0 < X) (hroot:380808 ≤ Nat.sqrt X) :
    ((lcTrPWsUT X (Nat.sqrt X)
        (trTopCut X)).card:ℝ)/(X:ℝ) ≤
      4*trPMas X +
        4*(trPSet X).card/(X:ℝ) := by
  calc
    _ ≤ (4*((X:ℝ)*trPMas X +
        (trPSet X).card))/(X:ℝ) :=
      div_le_div_of_nonneg_right (trWsCasCdLe X hroot)
        (Nat.cast_nonneg X)
    _ = _ := by
      have hX0:(X:ℝ) ≠ 0 := by exact_mod_cast hX.ne'
      field_simp
lemma limTrPBUpAtTop :
    Tendsto trPBUp atTop atTop := by
  have hlogSq:Tendsto (fun X:ℝ ↦ Real.log X^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num:(2:ℕ) ≠ 0)).comp
      Real.tendsto_log_atTop
  exact Real.tendsto_sqrt_atTop.atTop_mul_atTop₀ hlogSq
lemma limTrPBUpNatAtTop :
    Tendsto (fun X:ℕ ↦ trPBUp (X:ℝ))
      atTop atTop :=
  limTrPBUpAtTop.comp tendsto_natCast_atTop_atTop
lemma limTrPBUpDiv :
    Tendsto (fun X:ℝ ↦ trPBUp X/X)
      atTop (𝓝 0) := by
  have hbase:Tendsto
      (fun X:ℝ ↦ Real.log (Real.sqrt X)^2/Real.sqrt X)
      atTop (𝓝 0) := by
    simpa using!
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        Real.tendsto_sqrt_atTop
  have hscaled:Tendsto
      (fun X:ℝ ↦
        4*(Real.log (Real.sqrt X)^2/Real.sqrt X))
      atTop (𝓝 0) := by
    simpa using hbase.const_mul 4
  apply hscaled.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  have hsqrt0:Real.sqrt X ≠ 0 := (Real.sqrt_pos.2 hX).ne'
  unfold trPBUp
  rw [Real.log_sqrt hX.le]
  field_simp
  nlinarith [Real.sq_sqrt hX.le]
lemma limTrPBUpDivNat :
    Tendsto (fun X:ℕ ↦
      trPBUp (X:ℝ)/(X:ℝ))
      atTop (𝓝 0) :=
  limTrPBUpDiv.comp tendsto_natCast_atTop_atTop
private lemma limTrPCouN :
    Tendsto (fun X:ℕ ↦
      pApCouRea 1 0 (trPBUp (X:ℝ)) /
        (trPBUp (X:ℝ) /
          Real.log (trPBUp (X:ℝ))))
      atTop (𝓝 1) := by
  have h := (pApCouReaNLim
    (A := 1) (a := 0) (by norm_num) (by norm_num) (by norm_num)).comp
      limTrPBUpNatAtTop
  simpa using! h
private lemma limTrPntSca :
    Tendsto (fun X:ℕ ↦
      (trPBUp (X:ℝ) /
        Real.log (trPBUp (X:ℝ)))/(X:ℝ))
      atTop (𝓝 0) := by
  have hinvLog:Tendsto (fun X:ℕ ↦
      (Real.log (trPBUp (X:ℝ)))⁻¹)
      atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp
      limTrPBUpNatAtTop).inv_tendsto_atTop
  have hmul := limTrPBUpDivNat.mul hinvLog
  have hmul':Tendsto (fun X:ℕ ↦
      (trPBUp (X:ℝ)/(X:ℝ)) *
        (Real.log (trPBUp (X:ℝ)))⁻¹)
      atTop (𝓝 0) := by simpa using hmul
  apply hmul'.congr'
  exact Eventually.of_forall fun X ↦ by ring
lemma limTrPCouDiv :
    Tendsto (fun X:ℕ ↦
      pApCouRea 1 0 (trPBUp (X:ℝ)) /
        (X:ℝ)) atTop (𝓝 0) := by
  have hprod := limTrPCouN.mul
    limTrPntSca
  have hprod':Tendsto (fun X:ℕ ↦
      (pApCouRea 1 0 (trPBUp (X:ℝ)) /
        (trPBUp (X:ℝ) /
          Real.log (trPBUp (X:ℝ)))) *
      ((trPBUp (X:ℝ) /
        Real.log (trPBUp (X:ℝ)))/(X:ℝ)))
      atTop (𝓝 0) := by simpa using hprod
  apply hprod'.congr'
  filter_upwards
      [limTrPBUpNatAtTop.eventually_gt_atTop
        (Real.exp 1),eventually_gt_atTop (0:ℕ)] with X hupper hX
  have hu0:trPBUp (X:ℝ) ≠ 0 := by
    exact ne_of_gt (Real.exp_pos 1 |>.trans hupper)
  have hlog0:Real.log (trPBUp (X:ℝ)) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one
    · exact Real.exp_pos 1 |>.trans hupper
    · linarith [Real.exp_one_gt_two]
  have hX0:(X:ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  field_simp
lemma trPSetCdLePCou (X:ℕ) :
    ((trPSet X).card:ℝ) ≤
      pApCouRea 1 0 (trPBUp (X:ℝ)) := by
  unfold pApCouRea
  norm_cast
  apply Finset.card_le_card
  intro p hp
  rw [trPSet,Finset.mem_filter,Finset.mem_Ioc] at hp
  rw [Finset.mem_filter,Finset.mem_Icc]
  refine ⟨⟨Nat.zero_le p,?_⟩,hp.2,Nat.mod_one p⟩
  simpa [trTopCut] using hp.1.2
lemma limTrPSetCdDiv :
    Tendsto (fun X:ℕ ↦
      ((trPSet X).card:ℝ)/(X:ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall fun X ↦ by positivity
  · exact Eventually.of_forall fun X ↦
      div_le_div_of_nonneg_right
        (trPSetCdLePCou X) (Nat.cast_nonneg X)
  · exact limTrPCouDiv
noncomputable def nTrWCnt (X:ℕ):ℝ :=
  ((lcTrPWsUT X (Nat.sqrt X)
    (trTopCut X)).card:ℝ)/(X:ℝ)
lemma limNTrWCnt :
    Tendsto nTrWCnt atTop (𝓝 0) := by
  have hmajorant:Tendsto (fun X:ℕ ↦
      4*trPMas X +
        4*(trPSet X).card/(X:ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add,mul_div_assoc] using
      (limTrPMas.const_mul 4).add
        (limTrPSetCdDiv.const_mul 4)
  apply squeeze_zero'
  · exact Eventually.of_forall fun X ↦ by
      unfold nTrWCnt
      positivity
  · filter_upwards
      [eventually_ge_atTop (380808*380808)] with X hX
    unfold nTrWCnt
    apply nTrWsLe X
    · omega
    · exact Nat.le_sqrt.mpr hX
  · exact hmajorant
end Erdos730.TransitionDensity
end

-- FullDensityBudget
section
namespace Erdos730
noncomputable def ataLogUp (x:ℝ):ℝ :=
  2*(x+x^3/3)+2*x^5/(5*(1-x^2))
lemma log1AddDiv1SubLtAtaLogUp
    {x:ℝ} (hx0:0 < x) (hx1:x < 1) :
    Real.log ((1+x)/(1-x)) < ataLogUp x := by
  let f:ℕ → ℝ := fun k ↦
    2*(1/(2*(k:ℝ)+1))*x^(2*k+1)
  let g:ℕ → ℝ := fun k ↦
    (2/5)*x^5*(x^2)^k
  have habs: |x| < 1 := by simpa [abs_of_pos hx0] using hx1
  have hf:HasSum f (Real.log (1+x)-Real.log (1-x)) := by
    simpa [f,Nat.cast_add,Nat.cast_mul] using
      (Real.hasSum_log_sub_log_of_abs_lt_one habs)
  have hratio :
      Real.log ((1+x)/(1-x)) =
        Real.log (1+x)-Real.log (1-x) := by
    rw [Real.log_div (by linarith) (by linarith)]
  have hx2_nonneg:0 ≤ x^2 := sq_nonneg x
  have hx2_lt:x^2 < 1 := (sq_lt_one_iff₀ hx0.le).2 hx1
  have hgeom:Summable (fun k:ℕ ↦ (x^2)^k) :=
    summable_geometric_of_lt_one hx2_nonneg hx2_lt
  have hg:Summable g := (hgeom.mul_left ((2/5)*x^5))
  have hpow (k:ℕ):x^(2*(k+2)+1) = x^5*(x^2)^k := by
    rw [show 2*(k+2)+1 = 5+2*k by omega,pow_add,pow_mul]
  have hle (k:ℕ):f (k+2) ≤ g k := by
    have hk:(0:ℝ) ≤ k := Nat.cast_nonneg k
    have hden:(5:ℝ) ≤ 2*(k:ℝ)+5 := by linarith
    have hinv:1/(2*(k:ℝ)+5) ≤ (1:ℝ)/5 := by
      exact one_div_le_one_div_of_le (by norm_num) hden
    dsimp only [f,g]
    rw [show 2*((k+2:ℕ):ℝ)+1 = 2*(k:ℝ)+5 by
      push_cast
      ring,hpow]
    have hxpow:0 ≤ x^5 := (pow_nonneg hx0.le 5)
    have hxgeom:0 ≤ (x^2)^k := pow_nonneg hx2_nonneg k
    calc
      2*(1/(2*(k:ℝ)+5))*(x^5*(x^2)^k) ≤
          2*((1:ℝ)/5)*(x^5*(x^2)^k) := by
        gcongr
      _ = 2/5*x^5*(x^2)^k := by ring
  have hlt:f (1+2) < g 1 := by
    dsimp only [f,g]
    rw [show 2*((1+2:ℕ):ℝ)+1 = 7 by norm_num,hpow]
    have hx5:0 < x^5 := pow_pos hx0 5
    have hx2:0 < x^2 := pow_pos hx0 2
    norm_num
    nlinarith [mul_pos hx5 hx2]
  have htail:(∑' k:ℕ,f (k+2)) < ∑' k:ℕ,g k := by
    exact Summable.tsum_lt_tsum hle hlt
      ((summable_nat_add_iff 2).2 hf.summable) hg
  have hsplit := hf.summable.sum_add_tsum_nat_add 2
  have hg_sum :
      (∑' k:ℕ,g k) = (2/5)*x^5/(1-x^2) := by
    rw [show (∑' k:ℕ,g k) = (2/5)*x^5 *
        (∑' k:ℕ,(x^2)^k) by
      simp only [g,tsum_mul_left]]
    rw [tsum_geometric_of_lt_one hx2_nonneg hx2_lt]
    field_simp
  rw [hg_sum] at htail
  have hhead :
      (∑ k ∈ Finset.range 2,f k) = 2*x+2*x^3/3 := by
    norm_num [f,Finset.sum_range_succ]
    ring
  calc
    Real.log ((1+x)/(1-x)) =
        (∑ k ∈ Finset.range 2,f k)+∑' k:ℕ,f (k+2) := by
      rw [hratio,← hf.tsum_eq,hsplit]
    _ < (2*x+2*x^3/3) +
        (2/5)*x^5/(1-x^2) := by
      rw [hhead]
      linarith
    _ = ataLogUp x := by
      rw [ataLogUp]
      field_simp
noncomputable def U (d:ℕ):ℝ := ataLogUp (1/(d:ℝ))
lemma logSucDivPreLtU {d:ℕ} (hd:3 ≤ d) :
    Real.log (((d+1:ℕ):ℝ)/(d-1:ℕ)) < U d := by
  have hdR:(3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0:(0:ℝ) < d := by linarith
  have hx0:(0:ℝ) < 1/d := one_div_pos.mpr hd0
  have hx1:(1:ℝ)/d < 1 := (div_lt_one hd0).2 (by linarith)
  have h := log1AddDiv1SubLtAtaLogUp hx0 hx1
  have hd1:1 ≤ d := by omega
  have hratio :
      (((d+1:ℕ):ℝ)/(d-1:ℕ)) =
        (1+1/(d:ℝ))/(1-1/(d:ℝ)) := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hd1,Nat.cast_one]
    field_simp
  rw [hratio,U]
  exact h
lemma U_three:U 3 = (1123:ℝ)/1620 := by
  norm_num [U,ataLogUp]
lemma logDenRatLtU (r:ℕ) :
    Real.log (((r+2:ℕ):ℝ)/(r+1:ℕ)) < U (2*r+3) := by
  have h := logSucDivPreLtU (d := 2*r+3) (by omega)
  convert h using 1
  congr 1
  push_cast
  field_simp
  ring
noncomputable def denBudTer (r:ℕ):ℝ :=
  if r = 0 then 0
  else (1/4:ℝ)^r*Real.log (((r+2:ℕ):ℝ)/(r+1:ℕ))
noncomputable def denBudSer:ℝ :=
  ∑' r:ℕ,denBudTer r
lemma denBudTerNn (r:ℕ):0 ≤ denBudTer r := by
  by_cases hr:r = 0
  · simp [denBudTer,hr]
  · have hden:(0:ℝ) < (r+1:ℕ) := by positivity
    have hratio:(1:ℝ) ≤ (((r+2:ℕ):ℝ)/(r+1:ℕ)) := by
      rw [le_div_iff₀ hden]
      push_cast
      linarith
    simp only [denBudTer,hr,if_false]
    exact mul_nonneg (pow_nonneg (by norm_num) r) (Real.log_nonneg hratio)
lemma logDenRatLeInvSuc (r:ℕ) :
    Real.log (((r+2:ℕ):ℝ)/(r+1:ℕ)) ≤ 1/(r+1:ℕ) := by
  have hden:(0:ℝ) < (r+1:ℕ) := by positivity
  have hpos:(0:ℝ) < (((r+2:ℕ):ℝ)/(r+1:ℕ)) := by positivity
  calc
    Real.log (((r+2:ℕ):ℝ)/(r+1:ℕ)) ≤
        (((r+2:ℕ):ℝ)/(r+1:ℕ))-1 :=
      Real.log_le_sub_one_of_pos hpos
    _ = 1/(r+1:ℕ) := by
      field_simp
      push_cast
      ring
lemma denBudTerLeGeo (r:ℕ) :
    denBudTer r ≤ (1/4:ℝ)^r := by
  by_cases hr:r = 0
  · simp [denBudTer,hr]
  · have hlog := logDenRatLeInvSuc r
    have hinv:(1:ℝ)/(r+1:ℕ) ≤ 1 := by
      rw [div_le_one]
      · norm_num
      · positivity
    simp only [denBudTer,hr,if_false]
    calc
      (1/4:ℝ)^r *
          Real.log (((r+2:ℕ):ℝ)/(r+1:ℕ)) ≤
          (1/4:ℝ)^r*1 := by
        gcongr
        exact hlog.trans hinv
      _ = (1/4:ℝ)^r := mul_one _
lemma denBudTerSum:Summable denBudTer := by
  exact Summable.of_nonneg_of_le denBudTerNn
    denBudTerLeGeo
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
lemma denBudTerLeEigGeo {r:ℕ} (hr:7 ≤ r) :
    denBudTer r ≤ (1/8:ℝ)*(1/4:ℝ)^r := by
  have hr0:r ≠ 0 := by omega
  have hden:(8:ℝ) ≤ (r+1:ℕ) := by exact_mod_cast (show 8 ≤ r+1 by omega)
  have hinv:(1:ℝ)/(r+1:ℕ) ≤ 1/8 := by
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hlog :
      Real.log (((r+2:ℕ):ℝ)/(r+1:ℕ)) ≤ 1/8 :=
    (logDenRatLeInvSuc r).trans hinv
  simp only [denBudTer,hr0,if_false]
  calc
    (1/4:ℝ)^r *
        Real.log (((r+2:ℕ):ℝ)/(r+1:ℕ)) ≤
        (1/4:ℝ)^r*(1/8) := by
      gcongr
    _ = (1/8:ℝ)*(1/4:ℝ)^r := by ring
lemma denBudTlLe :
    (∑' n:ℕ,denBudTer (n+7)) ≤ (1:ℝ)/98304 := by
  let g:ℕ → ℝ := fun n ↦ (1/8:ℝ)*(1/4:ℝ)^(n+7)
  have hg:HasSum g ((1:ℝ)/98304) := by
    have hgeom := hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)
    have hscaled := hgeom.mul_left ((1/8:ℝ)*(1/4:ℝ)^7)
    have hfun:g = fun i ↦ (1/8:ℝ)*(1/4:ℝ)^7*(1/4:ℝ)^i := by
      funext n
      simp only [g,pow_add]
      ring
    have hval:(1:ℝ)/98304 = (1/8:ℝ)*(1/4:ℝ)^7*(1-1/4)⁻¹ := by
      norm_num
    rw [hfun,hval]
    exact hscaled
  calc
    (∑' n:ℕ,denBudTer (n+7)) ≤ ∑' n:ℕ,g n := by
      exact ((summable_nat_add_iff 7).2 denBudTerSum).tsum_le_tsum
        (fun n ↦ denBudTerLeEigGeo (by omega)) hg.summable
    _ = (1:ℝ)/98304 := hg.tsum_eq
noncomputable def denBudFinMaj (r:ℕ):ℝ :=
  if r = 0 then 0 else (1/4:ℝ)^r*U (2*r+3)
lemma denBudTerLeFinMaj (r:ℕ) :
    denBudTer r ≤ denBudFinMaj r := by
  by_cases hr:r = 0
  · simp [denBudTer,denBudFinMaj,hr]
  · simp only [denBudTer,denBudFinMaj,hr,if_false]
    exact (mul_lt_mul_of_pos_left (logDenRatLtU r)
      (pow_pos (by norm_num) r)).le
lemma denBudTer1LtFinMaj :
    denBudTer 1 < denBudFinMaj 1 := by
  simp only [denBudTer,denBudFinMaj,one_ne_zero,if_false]
  exact mul_lt_mul_of_pos_left (logDenRatLtU 1) (by norm_num)
lemma denBudFinAndTlCer :
    (∑ r ∈ Finset.range 7,denBudFinMaj r)+(1:ℝ)/98304 =
      (11117760449158646497:ℝ)/89848527388139520000 := by
  norm_num [denBudFinMaj,U,ataLogUp,Finset.sum_range_succ]
lemma denBudSerLtCer :
    denBudSer <
      (11117760449158646497:ℝ)/89848527388139520000 := by
  have hfinite :
      (∑ r ∈ Finset.range 7,denBudTer r) <
        ∑ r ∈ Finset.range 7,denBudFinMaj r := by
    exact Finset.sum_lt_sum
      (fun r _ ↦ denBudTerLeFinMaj r)
      ⟨1,by simp,denBudTer1LtFinMaj⟩
  have hsplit := denBudTerSum.sum_add_tsum_nat_add 7
  rw [denBudSer,← hsplit]
  calc
    (∑ r ∈ Finset.range 7,denBudTer r) +
        ∑' n:ℕ,denBudTer (n+7) <
        (∑ r ∈ Finset.range 7,denBudFinMaj r) +
          ∑' n:ℕ,denBudTer (n+7) := by
      gcongr
    _ ≤ (∑ r ∈ Finset.range 7,denBudFinMaj r) +
          (1:ℝ)/98304 := by
      gcongr
      exact denBudTlLe
    _ = (11117760449158646497:ℝ)/89848527388139520000 :=
      denBudFinAndTlCer
lemma log2LtU3:Real.log 2 < U 3 := by
  have h := logSucDivPreLtU (d := 3) (by norm_num)
  norm_num at h ⊢
  exact h
lemma denBudTotUpIde :
    4*((11117760449158646497:ℝ)/89848527388139520000) +
        (2/3)*((1123:ℝ)/1620) =
      (21498408212212214497:ℝ)/22462131847034880000 := by
  norm_num
lemma denBudTotLtExa :
    4*denBudSer+(2/3)*Real.log 2 <
      (21498408212212214497:ℝ)/22462131847034880000 := by
  have hS := denBudSerLtCer
  have hlog:Real.log 2 < (1123:ℝ)/1620 := by
    rw [← U_three]
    exact log2LtU3
  calc
    4*denBudSer+(2/3)*Real.log 2 <
        4*((11117760449158646497:ℝ)/89848527388139520000) +
          (2/3)*((1123:ℝ)/1620) := by
      nlinarith
    _ = (21498408212212214497:ℝ)/22462131847034880000 :=
      denBudTotUpIde
lemma denBudFinLt :
    4*denBudSer+(2/3)*Real.log 2 < (2393:ℝ)/2500 := by
  exact denBudTotLtExa.trans (by norm_num)
end Erdos730
end

-- PositiveDensityBridge
section
open Filter
open scoped Topology
namespace Erdos730.FullDensity
def parCnt (good:ℕ → Prop) [DecidablePred good] (X:ℕ):ℕ :=
  ((Finset.Icc 1 X).filter good).card
def HasCanPosDen (good:ℕ → Prop) [DecidablePred good]:Prop :=
  (107:ℝ)/2500 <
    liminf (fun X:ℕ => (parCnt good X:ℝ)/X) atTop
lemma parSetInfOfCanPosDen
    (good:ℕ → Prop) [DecidablePred good]
    (h:HasCanPosDen good) :
    Set.Infinite {x:ℕ | good x} := by
  intro hfinite
  let C:ℕ := hfinite.toFinset.card
  have hcount (X:ℕ):parCnt good X ≤ C := by
    simp only [parCnt,C]
    exact Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_filter,Finset.mem_Icc] at hx
      simpa using hx.2)
  have hbounded:IsBoundedUnder (· ≥ ·) atTop
      (fun X:ℕ => (parCnt good X:ℝ)/X) := by
    change ∃ b:ℝ,∀ᶠ X:ℕ in atTop,
      b ≤ (parCnt good X:ℝ)/X
    refine ⟨0,Eventually.of_forall (fun X:ℕ => ?_)⟩
    exact div_nonneg (by positivity:(0:ℝ) ≤ parCnt good X)
      (by positivity:(0:ℝ) ≤ X)
  have hevent:∀ᶠ X:ℕ in atTop,
      (107:ℝ)/2500 < (parCnt good X:ℝ)/X :=
    eventually_lt_of_lt_liminf h hbounded
  have hlarge:∀ᶠ X:ℕ in atTop,C*2500 < 107*X := by
    exact eventually_atTop.2 ⟨C*2500+1,fun X hX => by omega⟩
  obtain ⟨X,hratio,hCX,hX⟩ :=
    (hevent.and (hlarge.and (eventually_gt_atTop 0))).exists
  have hcast:(parCnt good X:ℝ) ≤ C := by
    exact_mod_cast hcount X
  have hden:(0:ℝ) < X := by
    exact_mod_cast hX
  have hupper:(parCnt good X:ℝ)/X ≤ C/X :=
    div_le_div_of_nonneg_right hcast hden.le
  have hsmall:(C:ℝ)/X < (107:ℝ)/2500 := by
    rw [div_lt_div_iff₀ hden (by norm_num:(0:ℝ) < 2500)]
    exact_mod_cast hCX
  linarith
end Erdos730.FullDensity
end

-- DensityAssembly
section
open Filter
open scoped Topology
namespace Erdos730
namespace DensityAssembly
open DensityEvents FullDensityCore
noncomputable section
local instance:DecidablePred GoodParameter :=
  fun _ ↦ Classical.propDecidable _
def badDen (X:ℕ):ℝ :=
  ((badParUT X).card:ℝ)/(X:ℝ)
def gooDen (X:ℕ):ℝ :=
  ((gooParUT X).card:ℝ)/(X:ℝ)
lemma badParCdLe (X:ℕ) :
    (badParUT X).card ≤ X := by
  calc
    (badParUT X).card ≤ (parRan X).card :=
      Finset.card_le_card (by
        intro x hx
        exact (memBadParUT.mp hx).1)
    _ = X := parRanCd X
lemma badDenNn (X:ℕ):0 ≤ badDen X := by
  unfold badDen
  positivity
lemma badDenLe1 (X:ℕ):badDen X ≤ 1 := by
  by_cases hX:X = 0
  · subst X
    simp [badDen]
  · rw [badDen,div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hX)]
    exact_mod_cast badParCdLe X
lemma badDenIsBouUndLe :
    IsBoundedUnder (· ≤ ·) atTop badDen := by
  exact isBoundedUnder_of ⟨1,badDenLe1⟩
lemma badDenIsCobUndLe :
    IsCoboundedUnder (· ≤ ·) atTop badDen := by
  exact isCoboundedUnder_le_of_le atTop badDenNn
lemma gooDenEq1SubBadDen {X:ℕ} (hX:0 < X) :
    gooDen X = 1-badDen X := by
  have hsum := gooCdAddBadCd X
  have hsumR:((gooParUT X).card:ℝ) +
      ((badParUT X).card:ℝ) = (X:ℝ) := by
    exact_mod_cast hsum
  have hXR:(X:ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  unfold gooDen badDen
  field_simp [hXR]
  linarith [hsumR]
lemma limGooDenEq1SubLimBadDen :
    liminf gooDen atTop = 1-limsup badDen atTop := by
  rw [liminf_congr ((eventually_gt_atTop (0:ℕ)).mono fun X hX ↦
    gooDenEq1SubBadDen hX),
    liminf_const_sub atTop badDen 1 badDenIsBouUndLe
      badDenIsCobUndLe]
lemma parCntEqGooCd (X:ℕ) :
    FullDensity.parCnt GoodParameter X = (gooParUT X).card := by
  rfl
lemma hasCanPosDenOfLimBadLe
    (hbad:limsup badDen atTop ≤
      4*denBudSer+(2/3)*Real.log 2) :
    FullDensity.HasCanPosDen GoodParameter := by
  unfold FullDensity.HasCanPosDen
  simp_rw [parCntEqGooCd]
  change (107:ℝ)/2500 < liminf gooDen atTop
  rw [limGooDenEq1SubLimBadDen]
  have hbudget := denBudFinLt
  linarith
end
end DensityAssembly
end Erdos730
end

-- RangeAssembly
-- 分别计数高次幂、小素数、过渡区间和大素数对应的例外。
section
open Filter
open scoped Topology
namespace Erdos730
namespace RangeAssembly
open BranchEvents DensityAssembly DensityEvents FullDensityCore
  TransitionDensity
noncomputable section
local instance:DecidablePred GoodParameter :=
  fun _ ↦ Classical.propDecidable _
def nHiPwWCnt (X:ℕ):ℝ :=
  ((lcHiPwWsUT X).card:ℝ)/(X:ℝ)
def nSmPWCnt (X:ℕ):ℝ :=
  ((lcSmPWsUT X (Nat.sqrt X)).card:ℝ)/(X:ℝ)
def nTopPWCnt (X:ℕ):ℝ :=
  ((lcTopPWsUT X (trTopCut X)).card:ℝ)/(X:ℝ)
def nFouRanCnt (X:ℕ):ℝ :=
  nHiPwWCnt X +
    (nSmPWCnt X +
      (nTrWCnt X +
        nTopPWCnt X))
lemma nHiPwWCntNn (X:ℕ) :
    0 ≤ nHiPwWCnt X := by
  unfold nHiPwWCnt
  positivity
lemma nSmPWCntNn (X:ℕ) :
    0 ≤ nSmPWCnt X := by
  unfold nSmPWCnt
  positivity
lemma nTopPWCntNn (X:ℕ) :
    0 ≤ nTopPWCnt X := by
  unfold nTopPWCnt
  positivity
lemma badDenLeNFouRanCnt
    (X:ℕ) (hcut:Nat.sqrt X ≤ trTopCut X) :
    badDen X ≤ nFouRanCnt X := by
  have hcard := badCdLeLcBrWsCd X
  rw [lcBrWsCdFouRan X (Nat.sqrt X)
    (trTopCut X) hcut] at hcard
  unfold badDen nFouRanCnt
  unfold nHiPwWCnt nSmPWCnt
    nTrWCnt nTopPWCnt
  have hcast :
      ((badParUT X).card:ℝ) ≤
        ((lcHiPwWsUT X).card:ℝ) +
          (((lcSmPWsUT X (Nat.sqrt X)).card:ℝ) +
            (((lcTrPWsUT X (Nat.sqrt X)
              (trTopCut X)).card:ℝ) +
              ((lcTopPWsUT X
                (trTopCut X)).card:ℝ))) := by
    exact_mod_cast hcard
  simpa only [add_div] using
    (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg X))
lemma evBadDenLeNFouRanCnt :
    badDen ≤ᶠ[atTop] nFouRanCnt := by
  filter_upwards [evSqrLeTrTopCut] with X hcut
  exact badDenLeNFouRanCnt X hcut
lemma limBadDenLeBudOfRanEst
    (hhigher:Tendsto nHiPwWCnt atTop (𝓝 0))
    (hsmallBdd :
      IsBoundedUnder (· ≤ ·) atTop nSmPWCnt)
    (hsmall:limsup nSmPWCnt atTop ≤
      4*denBudSer)
    (htopBdd :
      IsBoundedUnder (· ≤ ·) atTop nTopPWCnt)
    (htop:limsup nTopPWCnt atTop ≤
      (2/3)*Real.log 2) :
    limsup badDen atTop ≤
      4*denBudSer+(2/3)*Real.log 2 := by
  let vanishing:ℕ → ℝ := fun X ↦
    nHiPwWCnt X +
      nTrWCnt X
  let principal:ℕ → ℝ := fun X ↦
    nSmPWCnt X +
      nTopPWCnt X
  have hvanishing:Tendsto vanishing atTop (𝓝 0) := by
    simpa only [vanishing,zero_add] using
      hhigher.add limNTrWCnt
  have hsmallCob :
      IsCoboundedUnder (· ≤ ·) atTop nSmPWCnt :=
    isCoboundedUnder_le_of_le atTop nSmPWCntNn
  have hsmallLower :
      IsBoundedUnder (· ≥ ·) atTop nSmPWCnt := by
    exact isBoundedUnder_of
      ⟨0,nSmPWCntNn⟩
  have htopCob :
      IsCoboundedUnder (· ≤ ·) atTop nTopPWCnt :=
    isCoboundedUnder_le_of_le atTop nTopPWCntNn
  have htopLower :
      IsBoundedUnder (· ≥ ·) atTop nTopPWCnt := by
    exact isBoundedUnder_of
      ⟨0,nTopPWCntNn⟩
  have hprincipalBdd:IsBoundedUnder (· ≤ ·) atTop principal := by
    simpa only [principal] using! isBoundedUnder_le_add hsmallBdd htopBdd
  have hprincipalCob:IsCoboundedUnder (· ≤ ·) atTop principal := by
    exact isCoboundedUnder_le_of_le atTop fun X ↦ by
      dsimp only [principal]
      exact add_nonneg (nSmPWCntNn X)
        (nTopPWCntNn X)
  have hprincipal:limsup principal atTop ≤
      4*denBudSer+(2/3)*Real.log 2 := by
    calc
      limsup principal atTop ≤
          limsup nSmPWCnt atTop +
            limsup nTopPWCnt atTop := by
        simpa only [principal] using!
          (limsup_add_le (f := atTop)
            (u := nSmPWCnt)
            (v := nTopPWCnt)
            (h₁ := hsmallLower) (h₂ := hsmallBdd)
            (h₃ := htopCob) (h₄ := htopBdd))
      _ ≤ 4*denBudSer+(2/3)*Real.log 2 :=
        add_le_add hsmall htop
  have hrangeBdd :
      IsBoundedUnder (· ≤ ·) atTop nFouRanCnt := by
    unfold nFouRanCnt
    exact isBoundedUnder_le_add hhigher.isBoundedUnder_le
      (isBoundedUnder_le_add hsmallBdd
        (isBoundedUnder_le_add
          limNTrWCnt.isBoundedUnder_le htopBdd))
  have hbadToRange := limsup_le_limsup
    evBadDenLeNFouRanCnt
    badDenIsCobUndLe hrangeBdd
  calc
    limsup badDen atTop ≤ limsup nFouRanCnt atTop :=
      hbadToRange
    _ = limsup (vanishing+principal) atTop := by
      apply limsup_congr
      exact Eventually.of_forall fun X ↦ by
        dsimp only [vanishing,principal]
        unfold nFouRanCnt
        change nHiPwWCnt X +
            (nSmPWCnt X +
              (nTrWCnt X +
                nTopPWCnt X)) =
          (nHiPwWCnt X +
              nTrWCnt X) +
            (nSmPWCnt X +
              nTopPWCnt X)
        ring
    _ ≤ limsup vanishing atTop+limsup principal atTop := by
      exact limsup_add_le (f := atTop) (u := vanishing) (v := principal)
        (h₁ := hvanishing.isBoundedUnder_ge)
        (h₂ := hvanishing.isBoundedUnder_le)
        (h₃ := hprincipalCob) (h₄ := hprincipalBdd)
    _ ≤ 4*denBudSer+(2/3)*Real.log 2 := by
      rw [hvanishing.limsup_eq,zero_add]
      exact hprincipal
lemma hasCanPosDenOfRanEst
    (hhigher:Tendsto nHiPwWCnt atTop (𝓝 0))
    (hsmallBdd :
      IsBoundedUnder (· ≤ ·) atTop nSmPWCnt)
    (hsmall:limsup nSmPWCnt atTop ≤
      4*denBudSer)
    (htopBdd :
      IsBoundedUnder (· ≤ ·) atTop nTopPWCnt)
    (htop:limsup nTopPWCnt atTop ≤
      (2/3)*Real.log 2) :
    FullDensity.HasCanPosDen GoodParameter := by
  exact hasCanPosDenOfLimBadLe
    (limBadDenLeBudOfRanEst
      hhigher hsmallBdd hsmall htopBdd htop)
end
end RangeAssembly
end Erdos730
end

-- DivisorSwitching
section
open Filter Finset MeasureTheory
open scoped Topology Chebyshev
namespace Erdos730
namespace DivisorSwitching
open BranchEvents ConsecutiveTransition FullDensityCore KummerTransition
open FullDensity
noncomputable section
def gloBrBou:ℕ := 380827
def topPSca (X:ℝ):ℝ :=
  Real.sqrt X*Real.log X^2
def topPCut (X:ℕ):ℕ :=
  ⌊topPSca X⌋₊
def brSlo:Branch → ℕ
  | .P => 222138
  | .Q => 380808
  | .R => 148092
  | .S => 380808
def brInt:Branch → ℕ
  | .P => 11
  | .Q => 13
  | .R => 5
  | .S => 19
lemma brValEqSloMulAdd (L:Branch) (x:ℕ) :
    brVal L x = brSlo L*x+brInt L := by
  cases L <;> simp [brVal,brSlo,brInt,
    brExp]
lemma brValLeGloBrBouMul
    {L:Branch} {x X:ℕ} (hX:1 ≤ X) (hx:x ≤ X) :
    brVal L x ≤ gloBrBou*X := by
  rw [brValEqSloMulAdd]
  cases L <;> simp only [brSlo,brInt,gloBrBou] <;>
    nlinarith
def TopCutHyp (X:ℕ):Prop :=
  130*gloBrBou*X < topPCut X^2
lemma topRatAndSqu
    {L:Branch} {X x p c:ℕ}
    (hX:1 ≤ X) (hx:x ≤ X)
    (hcut:TopCutHyp X)
    (hpCut:topPCut X < p)
    (hbranch:brVal L x = p*c) :
    130*c < p ∧ brVal L x < p^2 := by
  have hL := brValLeGloBrBouMul hX hx (L := L)
  have hpSq:topPCut X^2 < p^2 := by nlinarith
  have h130L:130*brVal L x < p^2 := by
    calc
      130*brVal L x ≤ 130*(gloBrBou*X) :=
        Nat.mul_le_mul_left 130 hL
      _ < topPCut X^2 := by
        simpa [TopCutHyp,mul_assoc] using hcut
      _ < p^2 := hpSq
  constructor
  · rw [hbranch] at h130L
    have hp0:0 < p := by omega
    nlinarith
  · exact (Nat.le_mul_of_pos_left _ (by norm_num:0 < 130)).trans_lt h130L
lemma cofPosOfExa1 {p c N:ℕ}
    (hp:p.Prime) (h:ExaPPwCof p 1 c N):0 < c := by
  rcases h with ⟨_,hN,hpc⟩
  apply Nat.pos_of_ne_zero
  rintro rfl
  exact hpc (dvd_zero p)
lemma leaDgLoHf
    {p t:ℕ} (hp:p.Prime) (hp2:p ≠ 2)
    (ht:0 < t) (hlow:LoHfDs p t) :
    2*(t % p) ≤ p-1 := by
  have hdigit:t % p ∈ p.digits t := by
    rw [Nat.digits_eq_cons_digits_div hp.one_lt ht.ne']
    simp
  have h := hlow (t % p) hdigit
  have hpodd := hp.odd_of_ne_two hp2
  have hhalf := two_mul_paperHalf_add_one hpodd
  omega
lemma brTesValPos
    {L:Branch} {x p c:ℕ}
    (hlocal:LcBrObs L x p 1 c) :
    0 < brTesVal L x c := by
  rcases hlocal with ⟨hp,hp2,hexact,hlow⟩
  have hc := cofPosOfExa1 hp hexact
  cases L with
  | P =>
      simp only [brTesVal]
      exact mul_pos hc (braPos x).2.1
  | Q =>
      simp only [brTesVal]
      exact mul_pos hc (braPos x).1
  | R =>
      simp only [brTesVal]
      have hS := (braPos x).2.2.2
      have hlarge:2 < 3*c*S x := by nlinarith
      omega
  | S =>
      simp only [brTesVal]
      have hR := (braPos x).2.2.1
      have hlarge:2 < 3*c*FullDensityCore.R x := by nlinarith
      omega
lemma PBrTesCle {x p c:ℕ}
    (hbranch:P x = p*c) :
    7*brTesVal .P x c+41*c = 12*p*c^2 := by
  simp only [brTesVal]
  have hid := idePq x
  nlinarith
lemma QBrTesCle {x p c:ℕ}
    (hbranch:Q x = p*c) :
    12*brTesVal .Q x c = 7*p*c^2+41*c := by
  simp only [brTesVal]
  have hid := idePq x
  nlinarith
lemma RBrTesCle {x p c:ℕ}
    (hbranch:FullDensityCore.R x = p*c) :
    14*brTesVal .R x c+7 =
      54*p*c^2+129*c := by
  simp only [brTesVal]
  have hRodd:Odd (FullDensityCore.R x) := by
    refine ⟨14*T*x+2,?_⟩
    simp only [FullDensityCore.R]
    ring
  have hcodd:Odd c := by
    have hprod:Odd (p*c) := hbranch ▸ hRodd
    exact (Nat.odd_mul.mp hprod).2
  have hSodd:Odd (FullDensityCore.S x) := by
    refine ⟨36*T*x+9,?_⟩
    simp only [FullDensityCore.S]
    ring
  have hnum:2*((3*c*FullDensityCore.S x-1)/2) =
      3*c*FullDensityCore.S x-1 := by
    rcases hcodd with ⟨u,rfl⟩
    rcases hSodd with ⟨v,hv⟩
    rw [hv]
    have hprod:3*(2*u+1)*(2*v+1) =
        2*(6*u*v+3*u+3*v+1)+1 := by ring
    rw [hprod]
    simp
  have hcpos:0 < c := by
    by_contra hc
    have:c = 0 := Nat.eq_zero_of_not_pos hc
    subst c
    exact (Nat.ne_of_gt (braPos x).2.2.1) hbranch
  have hone:2*brTesVal .R x c+1 =
      3*c*FullDensityCore.S x := by
    simp only [brTesVal]
    have hpos:0 < 3*c*FullDensityCore.S x :=
      mul_pos (mul_pos (by norm_num) hcpos) (braPos x).2.2.2
    omega
  have hid := ideRs x
  calc
    14*brTesVal .R x c+7 =
        7*(2*brTesVal .R x c+1) := by ring
    _ = 7*(3*c*FullDensityCore.S x) := by rw [hone]
    _ = 3*c*(7*FullDensityCore.S x) := by ring
    _ = 3*c*(18*FullDensityCore.R x+43) := by rw [hid]
    _ = 54*p*c^2+129*c := by rw [hbranch]; ring
lemma SBrTesCle {x p c:ℕ}
    (hbranch:FullDensityCore.S x = p*c) :
    12*brTesVal .S x c+43*c+6 =
      7*p*c^2 := by
  simp only [brTesVal]
  have hSodd:Odd (FullDensityCore.S x) := by
    refine ⟨36*T*x+9,?_⟩
    simp only [FullDensityCore.S]
    ring
  have hcodd:Odd c := by
    have hprod:Odd (p*c) := hbranch ▸ hSodd
    exact (Nat.odd_mul.mp hprod).2
  have hRodd:Odd (FullDensityCore.R x) := by
    refine ⟨14*T*x+2,?_⟩
    simp only [FullDensityCore.R]
    ring
  have hnum:2*((3*c*FullDensityCore.R x-1)/2) =
      3*c*FullDensityCore.R x-1 := by
    rcases hcodd with ⟨u,rfl⟩
    rcases hRodd with ⟨v,hv⟩
    rw [hv]
    have hprod:3*(2*u+1)*(2*v+1) =
        2*(6*u*v+3*u+3*v+1)+1 := by ring
    rw [hprod]
    simp
  have hcpos:0 < c := by
    by_contra hc
    have:c = 0 := Nat.eq_zero_of_not_pos hc
    subst c
    exact (Nat.ne_of_gt (braPos x).2.2.2) hbranch
  have hone:2*brTesVal .S x c+1 =
      3*c*FullDensityCore.R x := by
    simp only [brTesVal]
    have hpos:0 < 3*c*FullDensityCore.R x :=
      mul_pos (mul_pos (by norm_num) hcpos) (braPos x).2.2.1
    omega
  have hid := ideRs x
  calc
    12*brTesVal .S x c+43*c+6 =
        6*(2*brTesVal .S x c+1)+43*c := by ring
    _ = 6*(3*c*FullDensityCore.R x)+43*c := by
      rw [hone]
    _ = c*(18*FullDensityCore.R x+43) := by ring
    _ = c*(7*FullDensityCore.S x) := by rw [hid]
    _ = 7*p*c^2 := by rw [hbranch]; ring
lemma copModLef {c m:ℕ} (hc:c.Coprime m) :
    (c % m).Coprime m := by
  rw [Nat.Coprime] at hc ⊢
  rw [Nat.gcd_comm] at hc
  rwa [Nat.gcd_rec] at hc
lemma PBrCopSev {x p c:ℕ}
    (hbranch:P x = p*c):c.Coprime 7 := by
  have hPcop:(P x).Coprime 7 := by
    have hmod := (brMod7F x).1
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,hmod]
    norm_num
  apply Nat.Coprime.coprime_dvd_left (m := c) (k := P x)
  · exact ⟨p,by rw [hbranch]; ring⟩
  · exact hPcop
lemma QBrCopTwe {x p c:ℕ}
    (hbranch:Q x = p*c):c.Coprime 12 := by
  have hQmod:Q x % 12 = 1 := by
    simp only [Q,T]
    omega
  have hQcop:(Q x).Coprime 12 := by
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,hQmod]
    norm_num
  apply Nat.Coprime.coprime_dvd_left (m := c) (k := Q x)
  · exact ⟨p,by rw [hbranch]; ring⟩
  · exact hQcop
lemma RBrCopFou {x p c:ℕ}
    (hbranch:FullDensityCore.R x = p*c):c.Coprime 14 := by
  have hRmod:FullDensityCore.R x % 14 = 5 := by
    simp only [FullDensityCore.R,T]
    omega
  have hRcop:(FullDensityCore.R x).Coprime 14 := by
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,hRmod]
    norm_num
  apply Nat.Coprime.coprime_dvd_left (m := c)
      (k := FullDensityCore.R x)
  · exact ⟨p,by rw [hbranch]; ring⟩
  · exact hRcop
lemma SBrCopTwe {x p c:ℕ}
    (hbranch:FullDensityCore.S x = p*c):c.Coprime 12 := by
  have hSmod:FullDensityCore.S x % 12 = 7 := by
    simp only [FullDensityCore.S,T]
    omega
  have hScop:(FullDensityCore.S x).Coprime 12 := by
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,hSmod]
    norm_num
  apply Nat.Coprime.coprime_dvd_left (m := c)
      (k := FullDensityCore.S x)
  · exact ⟨p,by rw [hbranch]; ring⟩
  · exact hScop
lemma PTopLcCla
    {x p c:ℕ} (hlocal:LcBrObs .P x p 1 c)
    (hratio:130*c < p):c % 7 = 3 ∨ c % 7 = 4 := by
  rcases hlocal with ⟨hp,hp2,hexact,hlow⟩
  have hbranch:P x = p*c := by
    simpa [brVal] using hexact.2.1
  have hcpos := cofPosOfExa1 hp hexact
  let t := brTesVal .P x c
  let d := t % p
  let k := t/p
  have htpos:0 < t := brTesValPos ⟨hp,hp2,hexact,hlow⟩
  have hhalf:2*d ≤ p-1 :=
    leaDgLoHf hp hp2 htpos hlow
  have hp0:0 < p := hp.pos
  have hdlt:d < p := Nat.mod_lt _ hp0
  have htdecomp:t = d+p*k := by
    simpa [d,k,add_comm] using (Nat.mod_add_div t p).symm
  have hclear := PBrTesCle hbranch
  have hclearZ :
      (7:ℤ)*t+41*c = 12*p*(c:ℤ)^2 := by
    exact_mod_cast hclear
  have hrdef :
      ((7*d+41*c:ℕ):ℤ) =
        (p:ℤ)*(12*(c:ℤ)^2-7*(k:ℤ)) := by
    have htdecompZ:(t:ℤ) = d+p*k := by exact_mod_cast htdecomp
    rw [htdecompZ] at hclearZ
    push_cast at hclearZ ⊢
    linear_combination hclearZ
  let r:ℤ := 12*(c:ℤ)^2-7*(k:ℤ)
  have hrEq:((7*d+41*c:ℕ):ℤ) = (p:ℤ)*r := by
    simpa [r] using hrdef
  have hrpos:0 < r := by
    have hleft:0 < (7*d+41*c:ℕ) := by omega
    push_cast at hleft
    nlinarith
  have hrlt:r < 4 := by
    have hhalf':2*d+1 ≤ p := by omega
    push_cast at hhalf' hratio
    nlinarith
  have hcop := copModLef (PBrCopSev hbranch)
  have hcnot:c % 7 ≠ 0 := by
    intro hc0
    rw [Nat.Coprime,hc0] at hcop
    norm_num at hcop
  have hcmodlt:c % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have hrformula:r = 12*(c:ℤ)^2-7*(k:ℤ) := rfl
  have hrcong:r ≡ 12*(c:ℤ)^2 [ZMOD 7] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(k:ℤ),?_⟩
    rw [hrformula]
    ring
  have hccong:(c:ℤ) ≡ ((c % 7:ℕ):ℤ) [ZMOD 7] := by
    exact_mod_cast (Nat.mod_modEq c 7).symm
  have hrsmallcong :
      r ≡ 12*(((c % 7:ℕ):ℤ)^2) [ZMOD 7] :=
    hrcong.trans ((hccong.pow 2).mul_left 12)
  interval_cases hcm:c % 7 <;>
    norm_num [Int.ModEq,hcm] at hrsmallcong ⊢ <;> omega
lemma QTopLcImp
    {x p c:ℕ} (hlocal:LcBrObs .Q x p 1 c)
    (hratio:130*c < p):False := by
  rcases hlocal with ⟨hp,hp2,hexact,hlow⟩
  have hbranch:Q x = p*c := by
    simpa [brVal] using hexact.2.1
  have hcpos := cofPosOfExa1 hp hexact
  let t := brTesVal .Q x c
  let d := t % p
  let k := t/p
  have htpos:0 < t := brTesValPos ⟨hp,hp2,hexact,hlow⟩
  have hhalf:2*d ≤ p-1 :=
    leaDgLoHf hp hp2 htpos hlow
  have hp0:0 < p := hp.pos
  have htdecomp:t = d+p*k := by
    simpa [d,k,add_comm] using (Nat.mod_add_div t p).symm
  have hclear := QBrTesCle hbranch
  have hclearZ :
      (12:ℤ)*t = 7*p*(c:ℤ)^2+41*c := by
    exact_mod_cast hclear
  have hrdef :
      (12:ℤ)*d-41*c =
        (p:ℤ)*(7*(c:ℤ)^2-12*(k:ℤ)) := by
    have htdecompZ:(t:ℤ) = d+p*k := by exact_mod_cast htdecomp
    rw [htdecompZ] at hclearZ
    push_cast at hclearZ ⊢
    linear_combination hclearZ
  let r:ℤ := 7*(c:ℤ)^2-12*(k:ℤ)
  have hrEq:(12:ℤ)*d-41*c = (p:ℤ)*r := by
    simpa [r] using hrdef
  have hrnonneg:0 ≤ r := by
    push_cast at hratio
    have hlower : -(p:ℤ) < (12:ℤ)*d-41*c := by nlinarith
    nlinarith
  have hrlt:r < 6 := by
    have hhalf':2*d+1 ≤ p := by omega
    push_cast at hhalf' hratio
    nlinarith
  have hremod:r % 12 = r :=
    Int.emod_eq_of_lt hrnonneg (by omega)
  have hcop := copModLef (QBrCopTwe hbranch)
  have hcmodlt:c % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hrformula:r = 7*(c:ℤ)^2-12*(k:ℤ) := rfl
  have hrcong:r ≡ 7*(c:ℤ)^2 [ZMOD 12] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(k:ℤ),?_⟩
    rw [hrformula]
    ring
  have hccong:(c:ℤ) ≡ ((c % 12:ℕ):ℤ) [ZMOD 12] := by
    exact_mod_cast (Nat.mod_modEq c 12).symm
  have hrsmallcong :
      r ≡ 7*(((c % 12:ℕ):ℤ)^2) [ZMOD 12] :=
    hrcong.trans ((hccong.pow 2).mul_left 7)
  interval_cases hcm:c % 12
  all_goals norm_num [Nat.Coprime,hcm] at hcop
  all_goals norm_num [Int.ModEq,hcm,hremod] at hrsmallcong
  all_goals omega
lemma RTopLcCla
    {x p c:ℕ} (hlocal:LcBrObs .R x p 1 c)
    (hratio:130*c < p):c % 14 = 5 ∨ c % 14 = 9 := by
  rcases hlocal with ⟨hp,hp2,hexact,hlow⟩
  have hbranch:FullDensityCore.R x = p*c := by
    simpa [brVal] using hexact.2.1
  have hcpos := cofPosOfExa1 hp hexact
  let t := brTesVal .R x c
  let d := t % p
  let k := t/p
  have htpos:0 < t := brTesValPos ⟨hp,hp2,hexact,hlow⟩
  have hhalf:2*d ≤ p-1 :=
    leaDgLoHf hp hp2 htpos hlow
  have hp0:0 < p := hp.pos
  have htdecomp:t = d+p*k := by
    simpa [d,k,add_comm] using (Nat.mod_add_div t p).symm
  have hclear := RBrTesCle hbranch
  have hclearZ :
      (14:ℤ)*t+7 = 54*p*(c:ℤ)^2+129*c := by
    exact_mod_cast hclear
  have hrdef :
      (14:ℤ)*d+7-129*c =
        (p:ℤ)*(54*(c:ℤ)^2-14*(k:ℤ)) := by
    have htdecompZ:(t:ℤ) = d+p*k := by exact_mod_cast htdecomp
    rw [htdecompZ] at hclearZ
    push_cast at hclearZ ⊢
    linear_combination hclearZ
  let r:ℤ := 54*(c:ℤ)^2-14*(k:ℤ)
  have hrEq :
      (14:ℤ)*d+7-129*c = (p:ℤ)*r := by
    simpa [r] using hrdef
  have hrnonneg:0 ≤ r := by
    push_cast at hratio
    have hlower : -(p:ℤ) < (14:ℤ)*d+7-129*c := by
      nlinarith
    nlinarith
  have hrlt:r < 7 := by
    have hhalf':2*d+1 ≤ p := by omega
    push_cast at hhalf' hratio
    nlinarith
  have hremod:r % 14 = r :=
    Int.emod_eq_of_lt hrnonneg (by omega)
  have hcop := copModLef (RBrCopFou hbranch)
  have hcmodlt:c % 14 < 14 := Nat.mod_lt _ (by norm_num)
  have hrformula:r = 54*(c:ℤ)^2-14*(k:ℤ) := rfl
  have hrcong:r ≡ 54*(c:ℤ)^2 [ZMOD 14] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(k:ℤ),?_⟩
    rw [hrformula]
    ring
  have hccong:(c:ℤ) ≡ ((c % 14:ℕ):ℤ) [ZMOD 14] := by
    exact_mod_cast (Nat.mod_modEq c 14).symm
  have hrsmallcong :
      r ≡ 54*(((c % 14:ℕ):ℤ)^2) [ZMOD 14] :=
    hrcong.trans ((hccong.pow 2).mul_left 54)
  interval_cases hcm:c % 14
  all_goals norm_num [Nat.Coprime,hcm] at hcop
  all_goals norm_num [Int.ModEq,hcm,hremod] at hrsmallcong
  all_goals omega
lemma STopLcImp
    {x p c:ℕ} (hlocal:LcBrObs .S x p 1 c)
    (hratio:130*c < p):False := by
  rcases hlocal with ⟨hp,hp2,hexact,hlow⟩
  have hbranch:FullDensityCore.S x = p*c := by
    simpa [brVal] using hexact.2.1
  have hcpos := cofPosOfExa1 hp hexact
  let t := brTesVal .S x c
  let d := t % p
  let k := t/p
  have htpos:0 < t := brTesValPos ⟨hp,hp2,hexact,hlow⟩
  have hhalf:2*d ≤ p-1 :=
    leaDgLoHf hp hp2 htpos hlow
  have hp0:0 < p := hp.pos
  have htdecomp:t = d+p*k := by
    simpa [d,k,add_comm] using (Nat.mod_add_div t p).symm
  have hclear := SBrTesCle hbranch
  have hclearZ :
      (12:ℤ)*t+43*c+6 = 7*p*(c:ℤ)^2 := by
    exact_mod_cast hclear
  have hrdef :
      (12:ℤ)*d+43*c+6 =
        (p:ℤ)*(7*(c:ℤ)^2-12*(k:ℤ)) := by
    have htdecompZ:(t:ℤ) = d+p*k := by exact_mod_cast htdecomp
    rw [htdecompZ] at hclearZ
    push_cast at hclearZ ⊢
    linear_combination hclearZ
  let r:ℤ := 7*(c:ℤ)^2-12*(k:ℤ)
  have hrEq :
      (12:ℤ)*d+43*c+6 = (p:ℤ)*r := by
    simpa [r] using hrdef
  have hrpos:0 < r := by
    push_cast at hcpos
    nlinarith
  have hrlt:r < 7 := by
    have hhalf':2*d+1 ≤ p := by omega
    have haux:43*c+6 < p := by nlinarith
    push_cast at hhalf' haux
    nlinarith
  have hremod:r % 12 = r :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hcop := copModLef (SBrCopTwe hbranch)
  have hcmodlt:c % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hrformula:r = 7*(c:ℤ)^2-12*(k:ℤ) := rfl
  have hrcong:r ≡ 7*(c:ℤ)^2 [ZMOD 12] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(k:ℤ),?_⟩
    rw [hrformula]
    ring
  have hccong:(c:ℤ) ≡ ((c % 12:ℕ):ℤ) [ZMOD 12] := by
    exact_mod_cast (Nat.mod_modEq c 12).symm
  have hrsmallcong :
      r ≡ 7*(((c % 12:ℕ):ℤ)^2) [ZMOD 12] :=
    hrcong.trans ((hccong.pow 2).mul_left 7)
  interval_cases hcm:c % 12
  all_goals norm_num [Nat.Coprime,hcm] at hcop
  all_goals norm_num [Int.ModEq,hcm,hremod] at hrsmallcong
  all_goals omega
lemma PPResOfCof
    {x p c:ℕ} (hbranch:P x = p*c)
    (hc:c % 7 = 3 ∨ c % 7 = 4) :
    p % 7 = 1 ∨ p % 7 = 6 := by
  have hPmod := (brMod7F x).1
  have hprod:(p % 7)*(c % 7) % 7 = 4 := by
    rw [← Nat.mul_mod,← hbranch]
    exact hPmod
  have hpmodlt:p % 7 < 7 := Nat.mod_lt _ (by norm_num)
  rcases hc with hc | hc
  · interval_cases hpm:p % 7
    all_goals norm_num [hc,hpm] at hprod
    all_goals norm_num [hpm]
  · interval_cases hpm:p % 7
    all_goals norm_num [hc,hpm] at hprod
    all_goals norm_num [hpm]
lemma RPResOfCof
    {x p c:ℕ} (hbranch:FullDensityCore.R x = p*c)
    (hc:c % 14 = 5 ∨ c % 14 = 9) :
    p % 14 = 1 ∨ p % 14 = 13 := by
  have hRmod:FullDensityCore.R x % 14 = 5 := by
    simp only [FullDensityCore.R,T]
    omega
  have hprod:(p % 14)*(c % 14) % 14 = 5 := by
    rw [← Nat.mul_mod,← hbranch]
    exact hRmod
  have hpmodlt:p % 14 < 14 := Nat.mod_lt _ (by norm_num)
  rcases hc with hc | hc
  · interval_cases hpm:p % 14
    all_goals norm_num [hc,hpm] at hprod
    all_goals norm_num [hpm]
  · interval_cases hpm:p % 14
    all_goals norm_num [hc,hpm] at hprod
    all_goals norm_num [hpm]
noncomputable def topBrWsUT (L:Branch) (X:ℕ) :
    Finset LcBrW :=
  (lcTopPWsUT X (topPCut X)).filter fun w =>
    lcWBr w = L
noncomputable def PTopPSet (X:ℕ):Finset ℕ :=
  (Ioc (topPCut X) (gloBrBou*X)).filter fun p =>
    p.Prime ∧ (p % 7 = 1 ∨ p % 7 = 6)
noncomputable def RTopPSet (X:ℕ):Finset ℕ :=
  (Ioc (topPCut X) (gloBrBou*X)).filter fun p =>
    p.Prime ∧ (p % 14 = 1 ∨ p % 14 = 13)
abbrev PParKey := Σ _p:ℕ,ℕ
def topWKey (w:LcBrW):PParKey :=
  ⟨lcWP w,lcWPar w⟩
noncomputable def topBrKey
    (L:Branch) (primes:Finset ℕ) (X:ℕ):Finset PParKey :=
  primes.sigma fun p =>
    TransitionDensity.brDivPar L p X
lemma topWKeyInjOn (L:Branch) (X:ℕ) :
    Set.InjOn topWKey (topBrWsUT L X :
      Set LcBrW) := by
  rintro ⟨K,x,p,a,d⟩ hw ⟨M,y,q,b,e⟩ hv hkey
  have hK := (Finset.mem_filter.mp hw).2
  have hM := (Finset.mem_filter.mp hv).2
  change K = L at hK
  change M = L at hM
  subst K
  subst M
  simp only [topWKey,lcWP,lcWPar,
    Sigma.mk.injEq] at hkey
  rcases hkey with ⟨rfl,rfl⟩
  have hwa := (Finset.mem_filter.mp
    (Finset.mem_filter.mp hw).1).2.1
  have hvb := (Finset.mem_filter.mp
    (Finset.mem_filter.mp hv).1).2.1
  change a = 1 at hwa
  change b = 1 at hvb
  subst a
  subst b
  have hwd := (memLcBrWsUT.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).2.2.2.1.2.1
  have hve := (memLcBrWsUT.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.2.2.1.2.1
  change brVal L x = p^1*d at hwd
  change brVal L x = p^1*e at hve
  have hp:0 < p := (memLcBrWsUT.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).2.1.pos
  have hde:d = e := by
    apply Nat.mul_left_cancel (pow_pos hp 1)
    rw [← hwd,← hve]
  subst e
  rfl
lemma topWPLe
    {L:Branch} {X:ℕ} {w:LcBrW}
    (hX:1 ≤ X) (hw:w ∈ topBrWsUT L X) :
    lcWP w ≤ gloBrBou*X := by
  have hwlocal := memLcBrWsUT.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
  change lcWExp w = 1 at ha
  have hbranch := hwlocal.2.2.2.1.2.1
  have hexact := hwlocal.2.2.2.1
  rw [ha] at hexact
  have hcpos := cofPosOfExa1 hwlocal.2.1 hexact
  have hp_le:lcWP w ≤ brVal (lcWBr w)
      (lcWPar w) := by
    rw [hbranch,ha,pow_one]
    exact Nat.le_mul_of_pos_right (lcWP w) hcpos
  have hx := (DensityEvents.memWBox.mp hwlocal.1).1
  have htag := (Finset.mem_filter.mp hw).2
  change lcWBr w = L at htag
  rw [htag] at hp_le
  exact hp_le.trans (brValLeGloBrBouMul hX
    (DensityEvents.memParRan.mp hx).2)
lemma PTopWKeyMapT
    (X:ℕ) (hX:1 ≤ X) (hcut:TopCutHyp X) :
    Set.MapsTo topWKey (topBrWsUT .P X :
      Set LcBrW) (topBrKey .P (PTopPSet X) X :
        Set PParKey) := by
  intro w hw
  change topWKey w ∈ topBrKey .P (PTopPSet X) X
  have htop := Finset.mem_filter.mp hw
  have hlocalMem := Finset.mem_filter.mp htop.1
  have hlocal := (memLcBrWsUT.mp hlocalMem.1).2
  have htag := htop.2
  change lcWBr w = Branch.P at htag
  have ha := hlocalMem.2.1
  change lcWExp w = 1 at ha
  have hpCut := hlocalMem.2.2
  have hxRange := (DensityEvents.memWBox.mp
    (memLcBrWsUT.mp hlocalMem.1).1).1
  have hexact := hlocal.2.2.1
  have hbranch := hexact.2.1
  have hbranch1:brVal .P (lcWPar w) =
      lcWP w*lcWCof w := by
    simpa [htag,ha] using hbranch
  have hratio := (topRatAndSqu hX
    (DensityEvents.memParRan.mp hxRange).2 hcut hpCut hbranch1).1
  have hlocalP:LcBrObs .P
      (lcWPar w) (lcWP w) 1
      (lcWCof w) := by
    simpa [htag,ha] using hlocal
  have hc := PTopLcCla hlocalP hratio
  have hpResidue:lcWP w % 7 = 1 ∨
      lcWP w % 7 = 6 := by
    apply PPResOfCof
      (x := lcWPar w)
      (c := lcWCof w)
    · simpa [brVal] using hbranch1
    · exact hc
  rw [topBrKey]
  simp only [topWKey,Finset.mem_sigma]
  constructor
  · rw [PTopPSet,Finset.mem_filter,Finset.mem_Ioc]
    exact ⟨⟨hpCut,topWPLe hX hw⟩,hlocal.1,hpResidue⟩
  · rw [TransitionDensity.brDivPar,
      Finset.mem_filter]
    exact ⟨hxRange,
      ⟨lcWCof w,by rw [hbranch1]⟩⟩
lemma RTopWKeyMapT
    (X:ℕ) (hX:1 ≤ X) (hcut:TopCutHyp X) :
    Set.MapsTo topWKey (topBrWsUT .R X :
      Set LcBrW) (topBrKey .R (RTopPSet X) X :
        Set PParKey) := by
  intro w hw
  change topWKey w ∈ topBrKey .R (RTopPSet X) X
  have htop := Finset.mem_filter.mp hw
  have hlocalMem := Finset.mem_filter.mp htop.1
  have hlocal := (memLcBrWsUT.mp hlocalMem.1).2
  have htag := htop.2
  change lcWBr w = Branch.R at htag
  have ha := hlocalMem.2.1
  change lcWExp w = 1 at ha
  have hpCut := hlocalMem.2.2
  have hxRange := (DensityEvents.memWBox.mp
    (memLcBrWsUT.mp hlocalMem.1).1).1
  have hexact := hlocal.2.2.1
  have hbranch := hexact.2.1
  have hbranch1:brVal .R (lcWPar w) =
      lcWP w*lcWCof w := by
    simpa [htag,ha] using hbranch
  have hratio := (topRatAndSqu hX
    (DensityEvents.memParRan.mp hxRange).2 hcut hpCut hbranch1).1
  have hlocalR:LcBrObs .R
      (lcWPar w) (lcWP w) 1
      (lcWCof w) := by
    simpa [htag,ha] using hlocal
  have hc := RTopLcCla hlocalR hratio
  have hpResidue:lcWP w % 14 = 1 ∨
      lcWP w % 14 = 13 := by
    apply RPResOfCof
      (x := lcWPar w)
      (c := lcWCof w)
    · simpa [brVal] using hbranch1
    · exact hc
  rw [topBrKey]
  simp only [topWKey,Finset.mem_sigma]
  constructor
  · rw [RTopPSet,Finset.mem_filter,Finset.mem_Ioc]
    exact ⟨⟨hpCut,topWPLe hX hw⟩,hlocal.1,hpResidue⟩
  · rw [TransitionDensity.brDivPar,
      Finset.mem_filter]
    exact ⟨hxRange,
      ⟨lcWCof w,by rw [hbranch1]⟩⟩
lemma QTopBrWsEqEmp
    (X:ℕ) (hX:1 ≤ X) (hcut:TopCutHyp X) :
    topBrWsUT .Q X = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨w,hw⟩
  have htop := Finset.mem_filter.mp hw
  have hlocalMem := Finset.mem_filter.mp htop.1
  have hlocal := (memLcBrWsUT.mp hlocalMem.1).2
  have htag := htop.2
  change lcWBr w = Branch.Q at htag
  have ha := hlocalMem.2.1
  change lcWExp w = 1 at ha
  have hpCut := hlocalMem.2.2
  have hxRange := (DensityEvents.memWBox.mp
    (memLcBrWsUT.mp hlocalMem.1).1).1
  have hbranch:brVal .Q (lcWPar w) =
      lcWP w*lcWCof w := by
    simpa [htag,ha] using hlocal.2.2.1.2.1
  have hratio := (topRatAndSqu hX
    (DensityEvents.memParRan.mp hxRange).2 hcut hpCut hbranch).1
  apply QTopLcImp (p := lcWP w)
    (c := lcWCof w) (x := lcWPar w)
    (hratio := hratio)
  simpa [htag,ha] using hlocal
lemma STopBrWsEqEmp
    (X:ℕ) (hX:1 ≤ X) (hcut:TopCutHyp X) :
    topBrWsUT .S X = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨w,hw⟩
  have htop := Finset.mem_filter.mp hw
  have hlocalMem := Finset.mem_filter.mp htop.1
  have hlocal := (memLcBrWsUT.mp hlocalMem.1).2
  have htag := htop.2
  change lcWBr w = Branch.S at htag
  have ha := hlocalMem.2.1
  change lcWExp w = 1 at ha
  have hpCut := hlocalMem.2.2
  have hxRange := (DensityEvents.memWBox.mp
    (memLcBrWsUT.mp hlocalMem.1).1).1
  have hbranch:brVal .S (lcWPar w) =
      lcWP w*lcWCof w := by
    simpa [htag,ha] using hlocal.2.2.1.2.1
  have hratio := (topRatAndSqu hX
    (DensityEvents.memParRan.mp hxRange).2 hcut hpCut hbranch).1
  apply STopLcImp (p := lcWP w)
    (c := lcWCof w) (x := lcWPar w)
    (hratio := hratio)
  simpa [htag,ha] using hlocal
lemma PTopBrWsCdLeSum
    (X:ℕ) (hX:1 ≤ X) (hcut:TopCutHyp X)
    (hlarge:380808 ≤ topPCut X) :
    (topBrWsUT .P X).card ≤
      ∑ p ∈ PTopPSet X,(X/p+1) := by
  calc
    _ ≤ (topBrKey .P (PTopPSet X) X).card :=
      Finset.card_le_card_of_injOn topWKey
        (PTopWKeyMapT X hX hcut) (topWKeyInjOn .P X)
    _ = ∑ p ∈ PTopPSet X,
        (TransitionDensity.brDivPar .P p X).card := by
      simp [topBrKey,Finset.card_sigma]
    _ ≤ ∑ p ∈ PTopPSet X,(X/p+1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2.1
      have hpCut := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      apply TransitionDensity.brDivParCdLe hp'
      have hslope := TransitionDensity.brSloLeMax Branch.P
      omega
lemma RTopBrWsCdLeSum
    (X:ℕ) (hX:1 ≤ X) (hcut:TopCutHyp X)
    (hlarge:380808 ≤ topPCut X) :
    (topBrWsUT .R X).card ≤
      ∑ p ∈ RTopPSet X,(X/p+1) := by
  calc
    _ ≤ (topBrKey .R (RTopPSet X) X).card :=
      Finset.card_le_card_of_injOn topWKey
        (RTopWKeyMapT X hX hcut) (topWKeyInjOn .R X)
    _ = ∑ p ∈ RTopPSet X,
        (TransitionDensity.brDivPar .R p X).card := by
      simp [topBrKey,Finset.card_sigma]
    _ ≤ ∑ p ∈ RTopPSet X,(X/p+1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2.1
      have hpCut := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      apply TransitionDensity.brDivParCdLe hp'
      have hslope := TransitionDensity.brSloLeMax Branch.R
      omega
lemma topWsCdEqSumBra (X:ℕ) :
    (lcTopPWsUT X (topPCut X)).card =
      ∑ L:Branch,(topBrWsUT L X).card := by
  classical
  unfold topBrWsUT
  simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp
lemma topWsCdLeAllSum
    (X:ℕ) (hX:1 ≤ X) (hcut:TopCutHyp X)
    (hlarge:380808 ≤ topPCut X) :
    (lcTopPWsUT X (topPCut X)).card ≤
      (∑ p ∈ PTopPSet X,(X/p+1)) +
        ∑ p ∈ RTopPSet X,(X/p+1) := by
  rw [topWsCdEqSumBra]
  let pSum := ∑ p ∈ PTopPSet X,(X/p+1)
  let rSum := ∑ p ∈ RTopPSet X,(X/p+1)
  calc
    ∑ L:Branch,(topBrWsUT L X).card ≤
        ∑ L:Branch,match L with
          | .P => pSum
          | .Q => 0
          | .R => rSum
          | .S => 0 := by
      apply Finset.sum_le_sum
      intro L _
      cases L with
      | P => exact PTopBrWsCdLeSum X hX hcut hlarge
      | Q => rw [QTopBrWsEqEmp X hX hcut]; simp
      | R => exact RTopBrWsCdLeSum X hX hcut hlarge
      | S => rw [STopBrWsEqEmp X hX hcut]; simp
    _ = pSum+rSum := by
      have huniv:(Finset.univ:Finset Branch) =
          {.P,.Q,.R,.S} := by decide
      rw [huniv]
      simp
    _ = _ := rfl
noncomputable def invPApSumRea (A a:ℕ) (x:ℝ):ℝ :=
  ∑ p ∈ apPrimes A a x,(p:ℝ)⁻¹
lemma invPApSumReaEqCntDivAddInt
    (A a:ℕ) {x:ℝ} (hx:2 ≤ x) :
    invPApSumRea A a x =
      pApCouRea A a x/x +
        ∫ t in (2:ℝ)..x,pApCouRea A a t/t^2 := by
  have hdiff:∀ t ∈ Set.Icc (2:ℝ) x,
      DifferentiableAt ℝ (fun y:ℝ => y⁻¹) t := by
    intro t ht
    exact differentiableAt_inv (ne_of_gt (zero_lt_two.trans_le ht.1))
  have hint:IntegrableOn (deriv fun y:ℝ => y⁻¹)
      (Set.Icc (2:ℝ) x) := by
    rw [deriv_inv']
    refine ContinuousOn.integrableOn_Icc ?_
    exact ((continuous_id.pow 2).continuousOn.inv₀ fun t ht hzero =>
      (zero_lt_two.trans_le ht.1).ne' (eq_zero_of_pow_eq_zero hzero)).neg
  rw [invPApSumRea,apPrimes,Finset.sum_filter]
  let b:ℕ → ℝ := Set.indicator
    {p:ℕ | p.Prime ∧ p % A = a} (fun _ => 1)
  trans ∑ k ∈ Icc 0 ⌊x⌋₊,(k:ℝ)⁻¹*b k
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · simp [b,hk]
    · simp [b,hk]
  rw [sum_mul_eq_sub_integral_mul₁ b
      (by simp [b,Nat.not_prime_zero])
      (by simp [b,Nat.not_prime_one]) x hdiff hint,
    ← intervalIntegral.integral_of_le hx]
  have int_deriv (f:ℝ → ℝ) :
      ∫ u in (2:ℝ)..x,
          deriv (fun y:ℝ => y⁻¹) u*f u =
        ∫ u in (2:ℝ)..x,f u * -(u^2)⁻¹ :=
    intervalIntegral.integral_congr fun u _ => by rw [deriv_inv']; ring
  rw [int_deriv]
  simp [b,Set.indicator_apply,Finset.sum_filter,
    pApCouRea,div_eq_mul_inv]
  ring
lemma intOnPApCouReaDivSq
    (A a:ℕ) (x:ℝ) :
    IntegrableOn (fun t => pApCouRea A a t/t^2)
      (Set.Icc 2 x) MeasureTheory.volume := by
  unfold pApCouRea
  conv =>
    arg 1
    ext t
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  push_cast
  conv =>
    arg 1
    ext t
    rw [div_eq_mul_one_div,mul_comm]
  refine integrableOn_mul_sum_Icc
      (a := 2) (b := x) (m := 0)
      (fun p:ℕ => if p.Prime ∧ p % A = a then (1:ℝ) else 0)
      (by norm_num) <|
    ContinuousOn.integrableOn_Icc fun t ht =>
      ContinuousAt.continuousWithinAt ?_
  have ht0:t^2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.1])
  fun_prop (disch := assumption)
def topPUp (X:ℕ):ℝ :=
  (gloBrBou:ℝ)*(X:ℝ)
def topLogB (X:ℕ):ℝ :=
  Real.log (Real.log (topPUp X)) -
    Real.log (Real.log (topPSca X))
lemma limTopPScaAtTop :
    Tendsto (fun X:ℕ => topPSca X) atTop atTop := by
  simpa [topPSca,FullDensity.trPBUp] using
    TransitionDensity.limTrPBUpNatAtTop
lemma limTopPUpAtTop :
    Tendsto topPUp atTop atTop := by
  unfold topPUp
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by
    norm_num [gloBrBou])
private lemma limLogLogDivLogNat :
    Tendsto (fun X:ℕ =>
      Real.log (Real.log (X:ℝ))/Real.log (X:ℝ))
      atTop (𝓝 0) := by
  have hreal:Tendsto
      (fun X:ℝ => Real.log (Real.log X)/Real.log X)
      atTop (𝓝 0) := by
    simpa using!
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        Real.tendsto_log_atTop
  exact hreal.comp tendsto_natCast_atTop_atTop
lemma limTopLogRat :
    Tendsto (fun X:ℕ =>
      Real.log (topPUp X)/Real.log (topPSca X))
      atTop (𝓝 2) := by
  have hinvLog:Tendsto (fun X:ℕ =>
      (Real.log (X:ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hnum:Tendsto (fun X:ℕ =>
      1+Real.log (gloBrBou:ℝ)/Real.log (X:ℝ))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds:Tendsto (fun _:ℕ => (1:ℝ))
      atTop (𝓝 1)).add
        (hinvLog.const_mul (Real.log (gloBrBou:ℝ)))
    simpa [div_eq_mul_inv] using h
  have hden:Tendsto (fun X:ℕ =>
      (1/2:ℝ) +
        2*(Real.log (Real.log (X:ℝ))/Real.log (X:ℝ)))
      atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_const_nhds.add
      (limLogLogDivLogNat.const_mul 2))
  have hquot := hnum.div hden (by norm_num:(1/2:ℝ) ≠ 0)
  have hquot':Tendsto (fun X:ℕ =>
      (1+Real.log (gloBrBou:ℝ)/Real.log (X:ℝ)) /
        ((1/2:ℝ) +
          2*(Real.log (Real.log (X:ℝ))/Real.log (X:ℝ))))
      atTop (𝓝 2) := by
    norm_num at hquot ⊢
    exact hquot
  apply hquot'.congr'
  filter_upwards [eventually_gt_atTop (Nat.ceil (Real.exp 1))] with X hX
  have hXreal:Real.exp 1 < (X:ℝ) := by
    exact (Nat.le_ceil (Real.exp 1)).trans_lt (by exact_mod_cast hX)
  have hX1:1 < (X:ℝ) := (by
    have:(1:ℝ) < Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr zero_lt_one
    exact this.trans hXreal)
  have hlogX:Real.log (X:ℝ) ≠ 0 := (Real.log_pos hX1).ne'
  have hscaleEq:Real.log (topPSca X) =
      Real.log (X:ℝ)/2 +
        2*Real.log (Real.log (X:ℝ)) := by
    simpa [topPSca,FullDensity.trPBUp] using
      (FullDensity.logTrPBUp hX1)
  have hscaleLog:Real.log (topPSca X) ≠ 0 := by
    rw [hscaleEq]
    have hloglog:0 < Real.log (Real.log (X:ℝ)) := by
      have:1 < Real.log (X:ℝ) := by
        apply Real.exp_lt_exp.mp
        simpa [Real.exp_log (by positivity)] using hXreal
      exact Real.log_pos this
    positivity
  rw [topPUp,Real.log_mul (by norm_num [gloBrBou])
    (by positivity),hscaleEq]
  field_simp
  ring
lemma limTopLogB :
    Tendsto topLogB atTop (𝓝 (Real.log 2)) := by
  have hlogRatio := (limTopLogRat.log (by norm_num:(2:ℝ) ≠ 0))
  apply hlogRatio.congr'
  filter_upwards
      [limTopPScaAtTop.eventually_gt_atTop (Real.exp 1),
       limTopPUpAtTop.eventually_gt_atTop (Real.exp 1)]
      with X hscale hupper
  unfold topLogB
  have hslog:Real.log (topPSca X) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one
    · exact (Real.exp_pos 1).trans hscale
    · linarith [Real.exp_one_gt_two]
  have hulog:Real.log (topPUp X) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one
    · exact (Real.exp_pos 1).trans hupper
    · linarith [Real.exp_one_gt_two]
  rw [← Real.log_div hulog hslog]
lemma evTopPScaLeUp :
    ∀ᶠ X:ℕ in atTop,topPSca X ≤ topPUp X := by
  have hdiv := TransitionDensity.limTrPBUpDivNat
  have hlt := (tendsto_order.1 hdiv).2
    (gloBrBou:ℝ) (by norm_num [gloBrBou])
  filter_upwards [hlt,eventually_gt_atTop (0:ℕ)] with X hratio hX
  have hXreal:(0:ℝ) < X := by exact_mod_cast hX
  have h := (div_lt_iff₀ hXreal).mp hratio
  simpa [topPSca,FullDensity.trPBUp,
    topPUp] using h.le
private lemma derLogLog {x:ℝ} (hx:1 < x) :
    deriv (fun t => Real.log (Real.log t)) x =
      1/(x*Real.log x) := by
  rw [deriv.log (Real.differentiableAt_log (by linarith))
    (by simp; grind),Real.deriv_log]
  field
lemma int1DivMulLogBet
    {y z:ℝ} (hy:1 < y) (hyz:y ≤ z) :
    ∫ t in y..z,1/(t*Real.log t) =
      Real.log (Real.log z)-Real.log (Real.log y) := by
  rw [← intervalIntegral.integral_deriv_eq_sub
    (f := fun t => Real.log (Real.log t))]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [derLogLog]
    rw [Set.uIcc_of_le hyz,Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hyz,Set.mem_Icc] at ht
    have htlog:Real.log t ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := fun t => 1/(t*Real.log t))
    · refine fun t ht => ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hyz,Set.mem_Icc] at ht
      have htlog:Real.log t ≠ 0 := by
        apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hyz,Set.mem_Icc] at ht
      exact derLogLog (by linarith)
noncomputable def invPApTopB
    (A a:ℕ) (X:ℕ):ℝ :=
  invPApSumRea A a (topPUp X) -
    invPApSumRea A a (topPSca X)
lemma invPApTopBLeOfN
    (A a X:ℕ) (C:ℝ)
    (hscale:2 ≤ topPSca X)
    (hle:topPSca X ≤ topPUp X)
    (hnorm:∀ t:ℝ,topPSca X ≤ t → t ≤ topPUp X →
      pApCouRea A a t/(t/Real.log t) ≤ C) :
    invPApTopB A a X ≤
      pApCouRea A a (topPUp X)/topPUp X +
        C*topLogB X := by
  let f:ℝ → ℝ := fun t => pApCouRea A a t/t^2
  have hupper:2 ≤ topPUp X := hscale.trans hle
  have hi2s:IntervalIntegrable f MeasureTheory.volume 2
      (topPSca X) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hscale]
    exact intOnPApCouReaDivSq A a _
  have hi2u:IntervalIntegrable f MeasureTheory.volume 2
      (topPUp X) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hupper]
    exact intOnPApCouReaDivSq A a _
  have hisu:IntervalIntegrable f MeasureTheory.volume
      (topPSca X) (topPUp X) := by
    apply hi2u.mono_set
    rw [Set.uIcc_of_le hle,Set.uIcc_of_le hupper]
    intro t ht
    exact ⟨hscale.trans ht.1,ht.2⟩
  have hband:invPApTopB A a X =
      pApCouRea A a (topPUp X)/topPUp X -
        pApCouRea A a (topPSca X)/topPSca X +
          ∫ t in topPSca X..topPUp X,f t := by
    unfold invPApTopB
    rw [invPApSumReaEqCntDivAddInt A a hupper,
      invPApSumReaEqCntDivAddInt A a hscale]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi2s hisu]
    dsimp [f]
    ring
  have hbaseInt:IntervalIntegrable
      (fun t:ℝ => C*(1/(t*Real.log t)))
      MeasureTheory.volume (topPSca X) (topPUp X) := by
    refine ContinuousOn.intervalIntegrable fun t ht =>
      ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hle,Set.mem_Icc] at ht
    have htlog:Real.log t ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith
    fun_prop (disch := grind)
  have hintLe :
      (∫ t in topPSca X..topPUp X,f t) ≤
        ∫ t in topPSca X..topPUp X,
          C*(1/(t*Real.log t)) := by
    apply intervalIntegral.integral_mono_on hle hisu hbaseInt
    intro t ht
    have ht1:1 < t := (by linarith [hscale,ht.1])
    have htpos:0 < t := zero_lt_one.trans ht1
    have htlog:0 < Real.log t := Real.log_pos ht1
    have hn := hnorm t ht.1 ht.2
    have hid:f t =
        (pApCouRea A a t/(t/Real.log t)) *
          (1/(t*Real.log t)) := by
      dsimp [f]
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  rw [hband]
  have hpiNonneg:0 ≤
      pApCouRea A a (topPSca X)/topPSca X := by
    exact div_nonneg (by unfold pApCouRea; positivity)
      (by linarith)
  have hbase :
      (∫ t in topPSca X..topPUp X,
        C*(1/(t*Real.log t))) = C*topLogB X := by
    rw [intervalIntegral.integral_const_mul,
      int1DivMulLogBet (by linarith) hle]
    rfl
  rw [hbase] at hintLe
  linarith
lemma evInvPApTopBLe
    {A a:ℕ} (hA:0 < A) (ha:a.Coprime A) (haA:a < A)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ X:ℕ in atTop,
      invPApTopB A a X ≤
        pApCouRea A a (topPUp X)/topPUp X +
          ((A.totient:ℝ)⁻¹+ε)*topLogB X := by
  have hpnt := pApCouReaNLim hA ha haA
  have hpntUpper:∀ᶠ t:ℝ in atTop,
      pApCouRea A a t/(t/Real.log t) ≤
        (A.totient:ℝ)⁻¹+ε := by
    have hlt := (tendsto_order.1 hpnt).2
      ((A.totient:ℝ)⁻¹+ε) (by linarith)
    exact hlt.mono fun _ h => h.le
  obtain ⟨M,hM⟩ := (eventually_atTop.1 hpntUpper)
  filter_upwards
      [limTopPScaAtTop.eventually_ge_atTop (max 2 M),
       evTopPScaLeUp]
      with X hscale hle
  apply invPApTopBLeOfN A a X
    ((A.totient:ℝ)⁻¹+ε) ((le_max_left 2 M).trans hscale) hle
  intro t hst _htz
  exact hM t (le_trans (le_max_right 2 M) (hscale.trans hst))
lemma limPApTopEnd
    {A a:ℕ} (hA:0 < A) (ha:a.Coprime A) (haA:a < A) :
    Tendsto (fun X:ℕ =>
      pApCouRea A a (topPUp X)/topPUp X)
      atTop (𝓝 0) := by
  have hpnt := (pApCouReaNLim hA ha haA).comp
    limTopPUpAtTop
  have hinvLog:Tendsto (fun X:ℕ =>
      (Real.log (topPUp X))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp limTopPUpAtTop).inv_tendsto_atTop
  have hprod := hpnt.mul hinvLog
  have hprod':Tendsto (fun X:ℕ =>
      (pApCouRea A a (topPUp X) /
        (topPUp X/Real.log (topPUp X))) *
          (Real.log (topPUp X))⁻¹)
      atTop (𝓝 0) := by simpa using hprod
  apply hprod'.congr'
  filter_upwards
      [limTopPUpAtTop.eventually_gt_atTop (Real.exp 1)]
      with X hupper
  have hu0:topPUp X ≠ 0 :=
    ne_of_gt ((Real.exp_pos 1).trans hupper)
  have hlog0:Real.log (topPUp X) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one
    · exact (Real.exp_pos 1).trans hupper
    · linarith [Real.exp_one_gt_two]
  field_simp
noncomputable def topApPSet (A a X:ℕ):Finset ℕ :=
  (Ioc (topPCut X) (gloBrBou*X)).filter fun p =>
    p.Prime ∧ p % A = a
lemma invPApTopBEqSumTopApPSet
    (A a X:ℕ) (hle:topPSca X ≤ topPUp X) :
    invPApTopB A a X =
      ∑ p ∈ topApPSet A a X,(p:ℝ)⁻¹ := by
  have hfloorUpper:⌊topPUp X⌋₊ = gloBrBou*X := by
    rw [topPUp,← Nat.cast_mul,Nat.floor_natCast]
  have hfloorScale:⌊topPSca X⌋₊ = topPCut X := rfl
  have hsubset:apPrimes A a (topPSca X) ⊆
      apPrimes A a (topPUp X) := by
    intro p hp
    rw [apPrimes,Finset.mem_filter,Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans (Nat.floor_mono hle)⟩,hp.2⟩
  have hdiff:apPrimes A a (topPUp X) \
      apPrimes A a (topPSca X) = topApPSet A a X := by
    ext p
    simp only [apPrimes,topApPSet,Finset.mem_sdiff,
      Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    rw [hfloorUpper,hfloorScale]
    constructor
    · rintro ⟨⟨⟨_,hpU⟩,hprime,hmod⟩,hnot⟩
      refine ⟨⟨?_,hpU⟩,hprime,hmod⟩
      by_contra hn
      apply hnot
      exact ⟨⟨Nat.zero_le p,Nat.le_of_not_gt hn⟩,hprime,hmod⟩
    · rintro ⟨⟨hpL,hpU⟩,hprime,hmod⟩
      refine ⟨⟨⟨Nat.zero_le p,hpU⟩,hprime,hmod⟩,?_⟩
      rintro ⟨⟨_,hpLe⟩,_,_⟩
      omega
  unfold invPApTopB invPApSumRea
  rw [← hdiff]
  have hsum := Finset.sum_sdiff (f := fun p:ℕ => (p:ℝ)⁻¹) hsubset
  linarith
lemma PTopPSetEqUni (X:ℕ) :
    PTopPSet X = topApPSet 7 1 X ∪ topApPSet 7 6 X := by
  ext p
  simp only [PTopPSet,topApPSet,Finset.mem_filter,
    Finset.mem_Ioc,Finset.mem_union]
  aesop
lemma RTopPSetEqUni (X:ℕ) :
    RTopPSet X = topApPSet 14 1 X ∪ topApPSet 14 13 X := by
  ext p
  simp only [RTopPSet,topApPSet,Finset.mem_filter,
    Finset.mem_Ioc,Finset.mem_union]
  aesop
lemma topApPSetDis
    {A a b X:ℕ} (hab:a ≠ b) :
    Disjoint (topApPSet A a X) (topApPSet A b X) := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have ha := (Finset.mem_filter.mp hpa).2.2
  have hb := (Finset.mem_filter.mp hpb).2.2
  exact hab (ha.symm.trans hb)
lemma sumPTopPSetEqBan
    (X:ℕ) (hle:topPSca X ≤ topPUp X) :
    (∑ p ∈ PTopPSet X,(p:ℝ)⁻¹) =
      invPApTopB 7 1 X +
        invPApTopB 7 6 X := by
  rw [PTopPSetEqUni,
    Finset.sum_union (topApPSetDis (by norm_num:(1:ℕ) ≠ 6)),
    invPApTopBEqSumTopApPSet 7 1 X hle,
    invPApTopBEqSumTopApPSet 7 6 X hle]
lemma sumRTopPSetEqBan
    (X:ℕ) (hle:topPSca X ≤ topPUp X) :
    (∑ p ∈ RTopPSet X,(p:ℝ)⁻¹) =
      invPApTopB 14 1 X +
        invPApTopB 14 13 X := by
  rw [RTopPSetEqUni,
    Finset.sum_union (topApPSetDis (by norm_num:(1:ℕ) ≠ 13)),
    invPApTopBEqSumTopApPSet 14 1 X hle,
    invPApTopBEqSumTopApPSet 14 13 X hle]
lemma casSumDivAdd1Le
    (S:Finset ℕ) (X:ℕ) :
    ((∑ p ∈ S,(X/p+1):ℕ):ℝ) ≤
      (X:ℝ)*(∑ p ∈ S,(p:ℝ)⁻¹)+S.card := by
  calc
    ((∑ p ∈ S,(X/p+1):ℕ):ℝ) =
        ∑ p ∈ S,(((X/p:ℕ):ℝ)+1) := by norm_cast
    _ ≤ ∑ p ∈ S,((X:ℝ)*(p:ℝ)⁻¹+1) := by
      apply Finset.sum_le_sum
      intro p hp
      exact add_le_add (by
        simpa [div_eq_mul_inv] using
          (Nat.cast_div_le (m := X) (n := p) (α := ℝ))) le_rfl
    _ = (X:ℝ)*(∑ p ∈ S,(p:ℝ)⁻¹)+S.card := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp
lemma allPSetCdLeOrdCnt (X:ℕ) :
    ((PTopPSet X).card:ℝ)+(RTopPSet X).card ≤
      2*pApCouRea 1 0 (topPUp X) := by
  have hP:((PTopPSet X).card:ℝ) ≤
      pApCouRea 1 0 (topPUp X) := by
    unfold pApCouRea
    norm_cast
    apply Finset.card_le_card
    intro p hp
    rw [PTopPSet,Finset.mem_filter,Finset.mem_Ioc] at hp
    rw [Finset.mem_filter,Finset.mem_Icc]
    have hfloor:⌊topPUp X⌋₊ = gloBrBou*X := by
      rw [topPUp,← Nat.cast_mul,Nat.floor_natCast]
    exact ⟨⟨Nat.zero_le p,by simpa [hfloor] using hp.1.2⟩,
      hp.2.1,Nat.mod_one p⟩
  have hR:((RTopPSet X).card:ℝ) ≤
      pApCouRea 1 0 (topPUp X) := by
    unfold pApCouRea
    norm_cast
    apply Finset.card_le_card
    intro p hp
    rw [RTopPSet,Finset.mem_filter,Finset.mem_Ioc] at hp
    rw [Finset.mem_filter,Finset.mem_Icc]
    have hfloor:⌊topPUp X⌋₊ = gloBrBou*X := by
      rw [topPUp,← Nat.cast_mul,Nat.floor_natCast]
    exact ⟨⟨Nat.zero_le p,by simpa [hfloor] using hp.1.2⟩,
      hp.2.1,Nat.mod_one p⟩
  linarith
lemma limOrdTopCntDivPar :
    Tendsto (fun X:ℕ =>
      pApCouRea 1 0 (topPUp X)/(X:ℝ))
      atTop (𝓝 0) := by
  have hend := limPApTopEnd
    (A := 1) (a := 0) (by norm_num) (by norm_num) (by norm_num)
  have hscaled := hend.const_mul (gloBrBou:ℝ)
  have hscaled':Tendsto (fun X:ℕ =>
      (gloBrBou:ℝ) *
        (pApCouRea 1 0 (topPUp X)/topPUp X))
      atTop (𝓝 0) := by simpa using hscaled
  apply hscaled'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  have hX0:(X:ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hC0:(gloBrBou:ℝ) ≠ 0 := by
    norm_num [gloBrBou]
  unfold topPUp
  field_simp
noncomputable def topAnaMaj (ε:ℝ) (X:ℕ):ℝ :=
  pApCouRea 7 1 (topPUp X)/topPUp X +
    pApCouRea 7 6 (topPUp X)/topPUp X +
    pApCouRea 14 1 (topPUp X)/topPUp X +
    pApCouRea 14 13 (topPUp X)/topPUp X +
    4*((1/6:ℝ)+ε)*topLogB X +
    2*pApCouRea 1 0 (topPUp X)/(X:ℝ)
lemma limTopAnaMaj (ε:ℝ) :
    Tendsto (topAnaMaj ε) atTop
      (𝓝 (4*((1/6:ℝ)+ε)*Real.log 2)) := by
  have h71 := limPApTopEnd
    (A := 7) (a := 1) (by norm_num) (by norm_num) (by norm_num)
  have h76 := limPApTopEnd
    (A := 7) (a := 6) (by norm_num) (by norm_num) (by norm_num)
  have h141 := limPApTopEnd
    (A := 14) (a := 1) (by norm_num) (by norm_num) (by norm_num)
  have h1413 := limPApTopEnd
    (A := 14) (a := 13) (by norm_num) (by norm_num) (by norm_num)
  have hmain := limTopLogB.const_mul
    (4*((1/6:ℝ)+ε))
  have hcount := limOrdTopCntDivPar.const_mul 2
  have htotal := (((((h71.add h76).add h141).add h1413).add hmain).add hcount)
  convert htotal using 1
  · funext X
    unfold topAnaMaj
    ring
  · ring
lemma nTopPWCntLeMaj
    (X:ℕ) (hX:1 ≤ X) (hcut:TopCutHyp X)
    (hlarge:380808 ≤ topPCut X)
    (hle:topPSca X ≤ topPUp X)
    (ε:ℝ)
    (h71:invPApTopB 7 1 X ≤
      pApCouRea 7 1 (topPUp X)/topPUp X +
        ((1/6:ℝ)+ε)*topLogB X)
    (h76:invPApTopB 7 6 X ≤
      pApCouRea 7 6 (topPUp X)/topPUp X +
        ((1/6:ℝ)+ε)*topLogB X)
    (h141:invPApTopB 14 1 X ≤
      pApCouRea 14 1 (topPUp X)/topPUp X +
        ((1/6:ℝ)+ε)*topLogB X)
    (h1413:invPApTopB 14 13 X ≤
      pApCouRea 14 13 (topPUp X)/topPUp X +
        ((1/6:ℝ)+ε)*topLogB X) :
    ((lcTopPWsUT X (topPCut X)).card:ℝ) /
        (X:ℝ) ≤ topAnaMaj ε X := by
  have hcard := topWsCdLeAllSum X hX hcut hlarge
  have hcardCast :
      ((lcTopPWsUT X (topPCut X)).card:ℝ) ≤
        ((∑ p ∈ PTopPSet X,(X/p+1):ℕ):ℝ) +
          ((∑ p ∈ RTopPSet X,(X/p+1):ℕ):ℝ) := by
    exact_mod_cast hcard
  have hP := casSumDivAdd1Le (PTopPSet X) X
  have hR := casSumDivAdd1Le (RTopPSet X) X
  have hmassP := sumPTopPSetEqBan X hle
  have hmassR := sumRTopPSetEqBan X hle
  have hraw :
      ((lcTopPWsUT X (topPCut X)).card:ℝ) ≤
        (X:ℝ) *
          (invPApTopB 7 1 X +
            invPApTopB 7 6 X +
            invPApTopB 14 1 X +
            invPApTopB 14 13 X) +
          ((PTopPSet X).card:ℝ)+(RTopPSet X).card := by
    rw [hmassP] at hP
    rw [hmassR] at hR
    linarith
  have hXreal:(0:ℝ) < X := by exact_mod_cast hX
  have hnormalized :
      ((lcTopPWsUT X (topPCut X)).card:ℝ) /
          (X:ℝ) ≤
        invPApTopB 7 1 X +
          invPApTopB 7 6 X +
          invPApTopB 14 1 X +
          invPApTopB 14 13 X +
          (((PTopPSet X).card:ℝ)+(RTopPSet X).card) /
            (X:ℝ) := by
    apply (div_le_iff₀ hXreal).2
    calc
      ((lcTopPWsUT X (topPCut X)).card:ℝ) ≤ _ := hraw
      _ = (invPApTopB 7 1 X +
          invPApTopB 7 6 X +
          invPApTopB 14 1 X +
          invPApTopB 14 13 X +
          (((PTopPSet X).card:ℝ)+(RTopPSet X).card) /
            (X:ℝ))*(X:ℝ) := by
        field_simp
        ring
  have hcards := allPSetCdLeOrdCnt X
  have hcardsDiv :
      (((PTopPSet X).card:ℝ)+(RTopPSet X).card) /
          (X:ℝ) ≤
        2*pApCouRea 1 0 (topPUp X)/(X:ℝ) :=
    div_le_div_of_nonneg_right hcards hXreal.le
  unfold topAnaMaj
  linarith
lemma evLarTopPCut :
    ∀ᶠ X:ℕ in atTop,380808 ≤ topPCut X := by
  filter_upwards
      [limTopPScaAtTop.eventually_ge_atTop (380808:ℝ)]
      with X hX
  unfold topPCut
  exact Nat.le_floor hX
lemma evTopCutHyp :
    ∀ᶠ X:ℕ in atTop,TopCutHyp X := by
  have hlogPow:Tendsto (fun X:ℕ => Real.log (X:ℝ)^4)
      atTop atTop := by
    exact (tendsto_pow_atTop (by norm_num:(4:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards
      [hlogPow.eventually_gt_atTop
        (4*(130*gloBrBou:ℝ)),
       limTopPScaAtTop.eventually_gt_atTop 2,
       eventually_gt_atTop (0:ℕ)]
      with X hlog hscale hX
  have hXreal:(0:ℝ) < X := by exact_mod_cast hX
  have hfloor:topPSca X < (topPCut X:ℝ)+1 := by
    exact Nat.lt_floor_add_one (topPSca X)
  have hhalf:topPSca X/2 < (topPCut X:ℝ) := by
    nlinarith
  have hscaleSq:topPSca X^2 =
      (X:ℝ)*Real.log (X:ℝ)^4 := by
    unfold topPSca
    rw [mul_pow,Real.sq_sqrt hXreal.le]
    ring
  have hreal :
      ((130*gloBrBou*X:ℕ):ℝ) <
        ((topPCut X^2:ℕ):ℝ) := by
    push_cast
    rw [pow_two]
    have hhalfSq:(topPSca X/2)^2 <
        (topPCut X:ℝ)^2 := by
      nlinarith [sq_nonneg (topPSca X/2),
        sq_nonneg (topPCut X:ℝ)]
    have hhalfSq':topPSca X^2/4 <
        (topPCut X:ℝ)^2 := by
      nlinarith
    rw [hscaleSq] at hhalfSq'
    nlinarith
  unfold TopCutHyp
  exact_mod_cast hreal
lemma topPCutEqTrTopCut (X:ℕ) :
    topPCut X = TransitionDensity.trTopCut X := by
  rfl
lemma evNTopPWCntLeMaj
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ X:ℕ in atTop,
      RangeAssembly.nTopPWCnt X ≤
        topAnaMaj ε X := by
  have h71 := evInvPApTopBLe
    (A := 7) (a := 1) (by norm_num) (by norm_num) (by norm_num) hε
  have h76 := evInvPApTopBLe
    (A := 7) (a := 6) (by norm_num) (by norm_num) (by norm_num) hε
  have h141 := evInvPApTopBLe
    (A := 14) (a := 1) (by norm_num) (by norm_num) (by norm_num) hε
  have h1413 := evInvPApTopBLe
    (A := 14) (a := 13) (by norm_num) (by norm_num) (by norm_num) hε
  filter_upwards
      [h71,h76,h141,h1413,evTopCutHyp,
       evLarTopPCut,evTopPScaLeUp,
       eventually_ge_atTop (1:ℕ)]
      with X h71X h76X h141X h1413X hcut hlarge hle hX
  rw [RangeAssembly.nTopPWCnt,
    ← topPCutEqTrTopCut]
  apply nTopPWCntLeMaj X hX hcut hlarge hle ε
  · simpa [show Nat.totient 7 = 6 by decide] using h71X
  · simpa [show Nat.totient 7 = 6 by decide] using h76X
  · simpa [show Nat.totient 14 = 6 by decide] using h141X
  · simpa [show Nat.totient 14 = 6 by decide] using h1413X
lemma evNTopPWCntLt
    {y:ℝ} (hy:(2/3:ℝ)*Real.log 2 < y) :
    ∀ᶠ X:ℕ in atTop,
      RangeAssembly.nTopPWCnt X < y := by
  have hlog2:0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε:ℝ := (y-(2/3:ℝ)*Real.log 2) /
    (8*Real.log 2)
  have hε:0 < ε := by
    dsimp [ε]
    exact div_pos (sub_pos.mpr hy) (mul_pos (by norm_num) hlog2)
  have hbound := evNTopPWCntLeMaj hε
  have hlim := limTopAnaMaj ε
  have hlimitLt :
      4*((1/6:ℝ)+ε)*Real.log 2 < y := by
    dsimp [ε]
    field_simp
    linarith
  have hmajorLt := (tendsto_order.1 hlim).2 y hlimitLt
  filter_upwards [hbound,hmajorLt] with X hX hM
  exact hX.trans_lt hM
lemma nTopPWCntIsBouUnd :
    IsBoundedUnder (· ≤ ·) atTop
      RangeAssembly.nTopPWCnt := by
  have h := evNTopPWCntLt
    (y := (2/3:ℝ)*Real.log 2+1) (by linarith)
  apply isBoundedUnder_of_eventually_le
  exact h.mono fun _ hx => hx.le
lemma limNTopPWCntLe :
    limsup RangeAssembly.nTopPWCnt atTop ≤
      (2/3:ℝ)*Real.log 2 := by
  apply (limsup_le_iff
    (h₁ := isCoboundedUnder_le_of_le atTop
      RangeAssembly.nTopPWCntNn)
    (h₂ := nTopPWCntIsBouUnd)).2
  intro y hy
  exact evNTopPWCntLt hy
end
end DivisorSwitching
end Erdos730
end

-- PadicIsometry
section
namespace Erdos730
def padBrMap {R:Type*} [CommRing R]
    (p q u b v k:R):R :=
  p*q*k^2+(p*u+b)*k+v
lemma padBrMapSubFac {R:Type*} [CommRing R]
    (p q u b v x y:R) :
    padBrMap p q u b v x-padBrMap p q u b v y =
      (x-y)*(p*q*(x+y)+p*u+b) := by
  simp only [padBrMap]
  ring
lemma zmoPMulIsNil {p j:ℕ} (z:ZMod (p^j)) :
    IsNilpotent ((p:ZMod (p^j))*z) := by
  refine ⟨j,?_⟩
  rw [mul_pow,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
lemma padBrMapDifFacIsUni
    {p j:ℕ} {b:ZMod (p^j)} (hb:IsUnit b)
    (q u x y:ZMod (p^j)) :
    IsUnit ((p:ZMod (p^j))*q*(x+y)+p*u+b) := by
  have hnil:IsNilpotent
      ((p:ZMod (p^j))*(q*(x+y)+u)) :=
    zmoPMulIsNil _
  rw [show (p:ZMod (p^j))*q*(x+y)+p*u+b =
      p*(q*(x+y)+u)+b by ring]
  exact hnil.isUnit_add_right_of_commute hb (Commute.all _ _)
lemma padBrMapEqIff
    {p j:ℕ} {b:ZMod (p^j)} (hb:IsUnit b)
    (q u v x y:ZMod (p^j)) :
    padBrMap (p:ZMod (p^j)) q u b v x =
        padBrMap (p:ZMod (p^j)) q u b v y ↔ x = y := by
  constructor
  · intro hxy
    have hunit := padBrMapDifFacIsUni hb q u x y
    have hzero :
        (x-y)*((p:ZMod (p^j))*q*(x+y)+p*u+b) = 0 := by
      rw [← padBrMapSubFac]
      rw [hxy,sub_self]
    have hsub:x-y = 0 := hunit.mul_left_injective (by simpa using hzero)
    exact sub_eq_zero.mp hsub
  · exact fun hxy ↦ congrArg (padBrMap (p:ZMod (p^j)) q u b v) hxy
lemma padBrMapBij
    {p j:ℕ} (hp0:0 < p) {b:ZMod (p^j)} (hb:IsUnit b)
    (q u v:ZMod (p^j)) :
    Function.Bijective (padBrMap (p:ZMod (p^j)) q u b v) := by
  have hinj:Function.Injective
      (padBrMap (p:ZMod (p^j)) q u b v) := by
    intro x y hxy
    exact (padBrMapEqIff hb q u v x y).mp hxy
  letI:NeZero (p^j) := ⟨pow_ne_zero j (Nat.ne_of_gt hp0)⟩
  exact ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
lemma natCasIsUniZmoPPow
    {p j b:ℕ} (hp:p.Prime) (hpb:¬p ∣ b) :
    IsUnit (b:ZMod (p^j)) := by
  exact (ZMod.isUnit_iff_coprime b (p^j)).2
    (hp.coprime_pow_of_not_dvd hpb)
lemma cdFilPreOfBij
    {α:Type*} [Fintype α] [DecidableEq α]
    (G:α → α) (hG:Function.Bijective G) (A:Finset α) :
    (Finset.univ.filter fun x ↦ G x ∈ A).card = A.card := by
  exact Finset.card_bijective G hG (by intro x; simp)
def ResDgBox {α:Type*} [DecidableEq α]
    (A:Finset α) (endpoint:α) (d:ℕ) :=
  ↥(A.erase endpoint) × (Fin (d-1) → ↥A)
instance restrictedDigitBoxFintype {α:Type*} [DecidableEq α]
    (A:Finset α) (endpoint:α) (d:ℕ) :
    Fintype (ResDgBox A endpoint d) := by
  unfold ResDgBox
  infer_instance
end Erdos730
end

-- HigherPowerCount
section
namespace Erdos730
def ivResCnt (q start N:ℕ) (P:ZMod q → Prop)
    [DecidablePred P]:ℕ :=
  (Finset.range N).filter (fun i ↦ P ((start+i:ℕ):ZMod q)) |>.card
lemma ivResCntLe
    {q start N:ℕ} [NeZero q] (P:ZMod q → Prop) [DecidablePred P] :
    ivResCnt q start N P ≤
      (N/q+1)*(Finset.univ.filter P).card := by
  let source:Finset ℕ :=
    (Finset.range N).filter (fun i ↦ P ((start+i:ℕ):ZMod q))
  let target:Type := Fin (N/q+1) × ↑(Finset.univ.filter P)
  let encode:↑source → target := fun i ↦
    (⟨i.1/q,by
        apply Nat.lt_succ_iff.mpr
        apply Nat.div_le_div_right
        exact (Finset.mem_range.mp (Finset.mem_filter.mp i.2).1).le⟩,
      ⟨((start+i.1:ℕ):ZMod q),by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp i.2).2⟩⟩)
  have hencode:Function.Injective encode := by
    intro i j hij
    have hdiv:i.1/q = j.1/q := by
      simpa [encode] using congrArg (fun z:target ↦ (z.1:ℕ)) hij
    have hcast:((start+i.1:ℕ):ZMod q) =
        ((start+j.1:ℕ):ZMod q) := by
      simpa [encode] using congrArg (fun z:target ↦ (z.2.1:ZMod q)) hij
    have hadd:start+i.1 ≡ start+j.1 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hmod:i.1 % q = j.1 % q := by
      exact Nat.ModEq.add_left_cancel' start hadd
    apply Subtype.ext
    calc
      i.1 = q*(i.1/q)+i.1 % q := (Nat.div_add_mod i.1 q).symm
      _ = q*(j.1/q)+j.1 % q := by rw [hdiv,hmod]
      _ = j.1 := Nat.div_add_mod j.1 q
  have hcard := Fintype.card_le_of_injective encode hencode
  simpa [ivResCnt,source,target,Fintype.card_subtype] using hcard
lemma ivBijPreCntLe
    {q start N:ℕ} [NeZero q]
    (G:ZMod q → ZMod q) (hG:Function.Bijective G)
    (A:Finset (ZMod q)) :
    ivResCnt q start N (fun z ↦ G z ∈ A) ≤
      (N/q+1)*A.card := by
  calc
    ivResCnt q start N (fun z ↦ G z ∈ A) ≤
        (N/q+1)*(Finset.univ.filter fun z ↦ G z ∈ A).card :=
      ivResCntLe _
    _ = (N/q+1)*A.card := by
      rw [cdFilPreOfBij G hG A]
def padBrAllCnt
    (p r start N:ℕ) (q u b v:ZMod (p^r))
    (A:Finset (ZMod (p^r))):ℕ :=
  ivResCnt (p^r) start N
    (fun z ↦ padBrMap (p:ZMod (p^r)) q u b v z ∈ A)
lemma padBrAllCntLe
    {p r start N H:ℕ} (hp:p.Prime)
    (q u v:ZMod (p^r)) {b:ZMod (p^r)} (hb:IsUnit b)
    (A:Finset (ZMod (p^r))) (hA:A.card = H^r) :
    padBrAllCnt p r start N q u b v A ≤
      (N/p^r+1)*H^r := by
  letI:NeZero (p^r) := ⟨pow_ne_zero r hp.ne_zero⟩
  unfold padBrAllCnt
  calc
    ivResCnt (p^r) start N
          (fun z ↦ padBrMap (p:ZMod (p^r)) q u b v z ∈ A)
        ≤ (N/p^r+1)*A.card :=
      ivBijPreCntLe _
        (padBrMapBij hp.pos hb q u v) A
    _ = (N/p^r+1)*H^r := by rw [hA]
def cubRooFlo (Z:ℕ):ℕ :=
  Nat.findGreatest (fun n ↦ n^3 ≤ Z) Z
lemma cubRooFloPowLe (Z:ℕ):cubRooFlo Z^3 ≤ Z := by
  unfold cubRooFlo
  exact Nat.findGreatest_spec (P := fun n ↦ n^3 ≤ Z) (m := 0)
    (Nat.zero_le Z) (by norm_num)
lemma leCubRooFlo {n Z:ℕ} (hnZ:n ≤ Z) (hcube:n^3 ≤ Z) :
    n ≤ cubRooFlo Z := by
  exact Nat.le_findGreatest hnZ hcube
def hiPPwPai (Z:ℕ):Finset (ℕ × ℕ) :=
  ((Finset.range (Z+1)).product (Finset.range (Nat.log 2 Z+1))).filter
    (fun pa ↦ pa.1.Prime ∧ 2 ≤ pa.2 ∧ pa.1^pa.2 ≤ Z)
lemma memHiPPwPaiIff {p a Z:ℕ} :
    (p,a) ∈ hiPPwPai Z ↔
      p.Prime ∧ 2 ≤ a ∧ p^a ≤ Z := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hp,ha2,hpow⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩,⟨hp,ha2,hpow⟩⟩
    · have hp_le_pow:p ≤ p^a := by
        calc
          p = p^1 := by simp
          _ ≤ p^a := pow_le_pow_right' hp.one_le (by omega)
      omega
    · have htwoPow:2^a ≤ Z :=
        (Nat.pow_le_pow_left hp.two_le a).trans hpow
      have haLog:a ≤ Nat.log 2 Z :=
        Nat.le_log_of_pow_le (by norm_num) htwoPow
      omega
lemma hiPPwPaiSubBox (Z:ℕ) :
    hiPPwPai Z ⊆
      ((Finset.Icc 2 (Nat.sqrt Z)).product {2}) ∪
        ((Finset.Icc 2 (cubRooFlo Z)).product
          (Finset.Icc 3 (Nat.log 2 Z))) := by
  intro pa hpa
  rcases memHiPPwPaiIff.mp hpa with ⟨hp,ha2,hpow⟩
  by_cases hea:pa.2 = 2
  · apply Finset.mem_union_left
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hp.two_le,?_⟩,
      Finset.mem_singleton.mpr hea⟩
    exact Nat.le_sqrt'.2 (by simpa [hea] using hpow)
  · apply Finset.mem_union_right
    have ha3:3 ≤ pa.2 := by omega
    have hpone:1 ≤ pa.1 := hp.one_le
    have hp3:pa.1^3 ≤ Z :=
      (pow_le_pow_right' hpone ha3).trans hpow
    have hp_le_cube:pa.1 ≤ pa.1^3 := by
      calc
        pa.1 = pa.1^1 := by simp
        _ ≤ pa.1^3 := pow_le_pow_right' hpone (by omega)
    have hp_le_Z:pa.1 ≤ Z := hp_le_cube.trans hp3
    have hpCube:pa.1 ≤ cubRooFlo Z := leCubRooFlo hp_le_Z hp3
    have htwoPow:2^pa.2 ≤ Z :=
      (Nat.pow_le_pow_left hp.two_le pa.2).trans hpow
    have haBound:pa.2 ≤ Nat.log 2 Z :=
      Nat.le_log_of_pow_le (by norm_num) htwoPow
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hpCube⟩,
        Finset.mem_Icc.mpr ⟨ha3,haBound⟩⟩
lemma hiPPwPaiCdLe (Z:ℕ) :
    (hiPPwPai Z).card ≤
      Nat.sqrt Z+cubRooFlo Z*Nat.log 2 Z := by
  let squares:Finset (ℕ × ℕ) :=
    (Finset.Icc 2 (Nat.sqrt Z)).product {2}
  let higher:Finset (ℕ × ℕ) :=
    (Finset.Icc 2 (cubRooFlo Z)).product
      (Finset.Icc 3 (Nat.log 2 Z))
  have hsubset:hiPPwPai Z ⊆ squares ∪ higher := by
    simpa [squares,higher] using hiPPwPaiSubBox Z
  have hsq:squares.card ≤ Nat.sqrt Z := by
    have hcard := Finset.card_product (Finset.Icc 2 (Nat.sqrt Z)) ({2}:Finset ℕ)
    rw [Nat.card_Icc,Finset.card_singleton,mul_one] at hcard
    rw [show squares.card = Nat.sqrt Z+1-2 from hcard]
    omega
  have hhigher:higher.card ≤ cubRooFlo Z*Nat.log 2 Z := by
    have hcard := Finset.card_product (Finset.Icc 2 (cubRooFlo Z))
      (Finset.Icc 3 (Nat.log 2 Z))
    rw [Nat.card_Icc,Nat.card_Icc] at hcard
    rw [show higher.card =
      (cubRooFlo Z+1-2)*(Nat.log 2 Z+1-3) from hcard]
    apply Nat.mul_le_mul <;> omega
  calc
    (hiPPwPai Z).card ≤ (squares ∪ higher).card :=
      Finset.card_le_card hsubset
    _ ≤ squares.card+higher.card := Finset.card_union_le _ _
    _ ≤ Nat.sqrt Z+cubRooFlo Z*Nat.log 2 Z :=
      Nat.add_le_add hsq hhigher
end Erdos730
end

-- DominatedLimit
section
open Filter Topology
namespace Erdos730
abbrev HiPwInd := Nat.Primes × ℕ
noncomputable def hiPwMaj (i:HiPwInd):ℝ :=
  (2*(i.1:ℝ)⁻¹^2)*(i.1:ℝ)⁻¹^i.2
lemma hiPwMajEq (i:HiPwInd) :
    hiPwMaj i = 2/(i.1:ℝ)^(i.2+2) := by
  rw [hiPwMaj,div_eq_mul_inv,inv_pow,pow_add]
  ring
lemma hiPwMajNn (i:HiPwInd) :
    0 ≤ hiPwMaj i := by
  unfold hiPwMaj
  positivity
private lemma pInvLeHf (p:Nat.Primes) :
    (p:ℝ)⁻¹ ≤ (2:ℝ)⁻¹ := by
  rw [inv_le_inv₀ (by exact_mod_cast p.prop.pos) (by norm_num:(0:ℝ) < 2)]
  exact_mod_cast p.prop.two_le
lemma hiPwMajSum:Summable hiPwMaj := by
  have hpNat:Summable (fun n:ℕ ↦ 2*((n:ℝ)^2)⁻¹) := by
    exact (Real.summable_nat_pow_inv.mpr (by omega)).mul_left 2
  have hp:Summable (fun p:Nat.Primes ↦ 2*(p:ℝ)⁻¹^2) := by
    have h := hpNat.comp_injective (i := fun p:Nat.Primes ↦ (p:ℕ))
      Subtype.val_injective
    simpa [inv_pow] using! h
  have ha:Summable (fun k:ℕ ↦ ((2:ℝ)⁻¹)^k) := by
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hprod:Summable (fun i:HiPwInd ↦
      (2*(i.1:ℝ)⁻¹^2)*((2:ℝ)⁻¹)^i.2) :=
    hp.mul_of_nonneg ha (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine hprod.of_nonneg_of_le hiPwMajNn ?_
  intro i
  unfold hiPwMaj
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (pInvLeHf i.1) i.2)
    (by positivity)
lemma limTsuHiPwOfDom
    (f:ℕ → HiPwInd → ℝ)
    (hpoint:∀ i,Tendsto (fun X ↦ f X i) atTop (𝓝 0))
    (hnonneg:∀ X i,0 ≤ f X i)
    (hbound:∀ X i,f X i ≤ hiPwMaj i) :
    Tendsto (fun X ↦ ∑' i,f X i) atTop (𝓝 0) := by
  have hdom:∀ᶠ X in atTop,∀ i,‖f X i‖ ≤ hiPwMaj i :=
    Eventually.of_forall fun X i ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (hnonneg X i)]
      exact hbound X i
  simpa using tendsto_tsum_of_dominated_convergence
    hiPwMajSum hpoint hdom
lemma limRpoThiMulLogDivAtTop :
    Tendsto (fun x:ℝ ↦ x^(1/3:ℝ)*Real.logb 2 x/x)
      atTop (𝓝 0) := by
  have hlog:Tendsto (fun x:ℝ ↦ Real.log x/x^(2/3:ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 2/3)).tendsto_div_nhds_zero
  have hscaled := hlog.const_mul ((Real.log 2)⁻¹)
  simpa only [mul_zero] using hscaled.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hrpow:x^(1/3:ℝ)/x = 1/x^(2/3:ℝ) := by
      calc
        x^(1/3:ℝ)/x =
            x^(1/3:ℝ)/x^(1:ℝ) := by rw [Real.rpow_one]
        _ = x^((1/3:ℝ)-1) := (Real.rpow_sub hx _ _).symm
        _ = x^(-(2/3:ℝ)) := by norm_num
        _ = 1/x^(2/3:ℝ) := by
          rw [Real.rpow_neg hx.le]
          simp [one_div]
    rw [Real.logb]
    calc
      (Real.log 2)⁻¹*(Real.log x/x^(2/3:ℝ)) =
          (Real.log x/Real.log 2)*(1/x^(2/3:ℝ)) := by ring
      _ = (Real.log x/Real.log 2)*(x^(1/3:ℝ)/x) := by rw [hrpow]
      _ = x^(1/3:ℝ)*(Real.log x/Real.log 2)/x := by ring)
lemma cubRooFloCasLeRpo (Z:ℕ) :
    (cubRooFlo Z:ℝ) ≤ (Z:ℝ)^(1/3:ℝ) := by
  rw [show (1/3:ℝ) = (3:ℝ)⁻¹ by norm_num,
    Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by norm_num:(0:ℝ) < 3)]
  exact_mod_cast cubRooFloPowLe Z
lemma limHiPPwBoxBouDiv :
    Tendsto (fun Z:ℕ ↦
      ((Nat.sqrt Z+cubRooFlo Z*Nat.log 2 Z:ℕ):ℝ)/(Z:ℝ))
      atTop (𝓝 0) := by
  let comparison:ℕ → ℝ := fun Z ↦
    Real.sqrt (Z:ℝ)/(Z:ℝ) +
      ((Z:ℝ)^(1/3:ℝ)*Real.logb 2 (Z:ℝ))/(Z:ℝ)
  have hsqrt:Tendsto (fun Z:ℕ ↦ Real.sqrt (Z:ℝ)/(Z:ℝ))
      atTop (𝓝 0) := by
    have htop:Tendsto (fun Z:ℕ ↦ Real.sqrt (Z:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [Real.sqrt_div_self] using! htop.inv_tendsto_atTop
  have hcubelog:Tendsto (fun Z:ℕ ↦
      ((Z:ℝ)^(1/3:ℝ)*Real.logb 2 (Z:ℝ))/(Z:ℝ))
      atTop (𝓝 0) :=
    limRpoThiMulLogDivAtTop.comp tendsto_natCast_atTop_atTop
  have hcomparison:Tendsto comparison atTop (𝓝 0) := by
    simpa only [comparison,zero_add] using hsqrt.add hcubelog
  apply squeeze_zero' (Eventually.of_forall fun Z ↦ by positivity)
    (Eventually.of_forall fun Z ↦ ?_) hcomparison
  have hsqrtLe:(Nat.sqrt Z:ℝ) ≤ Real.sqrt (Z:ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  have hcubeLe:(cubRooFlo Z:ℝ) ≤ (Z:ℝ)^(1/3:ℝ) :=
    cubRooFloCasLeRpo Z
  have hlogLe:(Nat.log 2 Z:ℝ) ≤ Real.logb 2 (Z:ℝ) :=
    Real.natLog_le_logb Z 2
  have hcubeLogLe :
      (cubRooFlo Z:ℝ)*(Nat.log 2 Z:ℝ) ≤
        (Z:ℝ)^(1/3:ℝ)*Real.logb 2 (Z:ℝ) := by
    exact mul_le_mul hcubeLe hlogLe (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hnum :
      (Nat.sqrt Z:ℝ)+(cubRooFlo Z:ℝ)*(Nat.log 2 Z:ℝ) ≤
        Real.sqrt (Z:ℝ) +
          (Z:ℝ)^(1/3:ℝ)*Real.logb 2 (Z:ℝ) :=
    add_le_add hsqrtLe hcubeLogLe
  simpa only [comparison,Nat.cast_add,Nat.cast_mul,add_div] using
    div_le_div_of_nonneg_right hnum (Nat.cast_nonneg Z)
lemma limHiPPwPaiCdDiv :
    Tendsto (fun Z:ℕ ↦ ((hiPPwPai Z).card:ℝ)/(Z:ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun Z ↦ by positivity)
    (Eventually.of_forall fun Z ↦ ?_)
    limHiPPwBoxBouDiv
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast hiPPwPaiCdLe Z) (Nat.cast_nonneg Z)
end Erdos730
end

-- FixedDepthParity
section
namespace Erdos730
def dgParCou (marked unmarked:ℕ):ℕ → ℕ × ℕ
  | 0 => (1,0)
  | d+1 =>
      let previous := dgParCou marked unmarked d
      (unmarked*previous.1+marked*previous.2,
        marked*previous.1+unmarked*previous.2)
def eveDgParCnt (marked unmarked d:ℕ):ℕ :=
  (dgParCou marked unmarked d).1
def oddDgParCnt (marked unmarked d:ℕ):ℕ :=
  (dgParCou marked unmarked d).2
@[simp] lemma eveDgParCnt0 (marked unmarked:ℕ) :
    eveDgParCnt marked unmarked 0 = 1 := rfl
@[simp] lemma oddDgParCnt0 (marked unmarked:ℕ) :
    oddDgParCnt marked unmarked 0 = 0 := rfl
@[simp] lemma eveDgParCntSuc (marked unmarked d:ℕ) :
    eveDgParCnt marked unmarked (d+1) =
      unmarked*eveDgParCnt marked unmarked d +
        marked*oddDgParCnt marked unmarked d := by
  rfl
@[simp] lemma oddDgParCntSuc (marked unmarked d:ℕ) :
    oddDgParCnt marked unmarked (d+1) =
      marked*eveDgParCnt marked unmarked d +
        unmarked*oddDgParCnt marked unmarked d := by
  rfl
lemma dgParCouTot (marked unmarked d:ℕ) :
    eveDgParCnt marked unmarked d +
        oddDgParCnt marked unmarked d =
      (marked+unmarked)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [eveDgParCntSuc,oddDgParCntSuc,pow_succ]
      calc
        unmarked*eveDgParCnt marked unmarked d +
              marked*oddDgParCnt marked unmarked d +
            (marked*eveDgParCnt marked unmarked d +
              unmarked*oddDgParCnt marked unmarked d) =
            (marked+unmarked) *
              (eveDgParCnt marked unmarked d +
                oddDgParCnt marked unmarked d) := by ring
        _ = (marked+unmarked)*(marked+unmarked)^d := by rw [ih]
        _ = (marked+unmarked)^d*(marked+unmarked) := by ring
end Erdos730
end

-- ObstructionMaps
section
namespace Erdos730
namespace ObstructionMaps
open FullDensityCore
def Tz:ℤ := (FullDensityCore.T:ℤ)
def Pz (x:ℤ):ℤ := 42*Tz*x+11
def Qz (x:ℤ):ℤ := 72*Tz*x+13
def Rz (x:ℤ):ℤ := 28*Tz*x+5
def Sz (x:ℤ):ℤ := 72*Tz*x+19
lemma Tz_eq:Tz = 5289 := by
  norm_num [Tz,FullDensityCore.T]
lemma brCas (x:ℕ) :
    Pz x = (FullDensityCore.P x:ℤ) ∧
    Qz x = (FullDensityCore.Q x:ℤ) ∧
    Rz x = (FullDensityCore.R x:ℤ) ∧
    Sz x = (FullDensityCore.S x:ℤ) := by
  norm_num [Pz,Qz,Rz,Sz,Tz,FullDensityCore.P,
    FullDensityCore.Q,FullDensityCore.R,FullDensityCore.S,
    FullDensityCore.T]
lemma idePQz (x:ℤ):12*Pz x = 7*Qz x+41 := by
  simp only [Pz,Qz]
  ring
lemma ideRSz (x:ℤ):18*Rz x+43 = 7*Sz x := by
  simp only [Rz,Sz]
  ring
lemma Rz_odd (x:ℤ):Odd (Rz x) := by
  refine ⟨14*Tz*x+2,?_⟩
  simp only [Rz]
  ring
lemma Sz_odd (x:ℤ):Odd (Sz x) := by
  refine ⟨36*Tz*x+9,?_⟩
  simp only [Sz]
  ring
def PhiP (x c:ℤ):ℤ := c*Qz x
def PhiQ (x c:ℤ):ℤ := c*Pz x
def PhiR (x c:ℤ):ℤ := (3*c*Sz x-1)/2
def PhiS (x c:ℤ):ℤ := (3*c*Rz x-1)/2
lemma two_dvd_PhiR_numerator {x c:ℤ} (hc:Odd c) :
    (2:ℤ) ∣ 3*c*Sz x-1 := by
  rcases hc with ⟨d,hd⟩
  rcases Sz_odd x with ⟨e,he⟩
  refine ⟨6*d*e+3*d+3*e+1,?_⟩
  rw [hd,he]
  ring
lemma two_dvd_PhiS_numerator {x c:ℤ} (hc:Odd c) :
    (2:ℤ) ∣ 3*c*Rz x-1 := by
  rcases hc with ⟨d,hd⟩
  rcases Rz_odd x with ⟨e,he⟩
  refine ⟨6*d*e+3*d+3*e+1,?_⟩
  rw [hd,he]
  ring
lemma two_mul_PhiR {x c:ℤ} (hc:Odd c) :
    2*PhiR x c = 3*c*Sz x-1 := by
  have h := Int.ediv_mul_cancel (two_dvd_PhiR_numerator (x := x) hc)
  simpa only [PhiR,mul_comm] using h
lemma two_mul_PhiS {x c:ℤ} (hc:Odd c) :
    2*PhiS x c = 3*c*Rz x-1 := by
  have h := Int.ediv_mul_cancel (two_dvd_PhiS_numerator (x := x) hc)
  simpa only [PhiS,mul_comm] using h
lemma RCofOdd {q x c:ℤ} (hbranch:q*c = Rz x):Odd c := by
  have hprod:Odd (q*c) := by
    rw [hbranch]
    exact Rz_odd x
  exact (Int.odd_mul.mp hprod).2
lemma SCofOdd {q x c:ℤ} (hbranch:q*c = Sz x):Odd c := by
  have hprod:Odd (q*c) := by
    rw [hbranch]
    exact Sz_odd x
  exact (Int.odd_mul.mp hprod).2
lemma PhiPCle {q x c:ℤ} (hbranch:q*c = Pz x) :
    7*PhiP x c = 12*q*c^2-41*c := by
  simp only [PhiP]
  have hid := idePQz x
  linear_combination -c*hid-12*c*hbranch
lemma PhiQCle {q x c:ℤ} (hbranch:q*c = Qz x) :
    12*PhiQ x c = 7*q*c^2+41*c := by
  simp only [PhiQ]
  have hid := idePQz x
  linear_combination c*hid-7*c*hbranch
lemma PhiRCle {q x c:ℤ} (hbranch:q*c = Rz x) :
    14*PhiR x c = 54*q*c^2+129*c-7 := by
  have hc := RCofOdd hbranch
  have hhalf := two_mul_PhiR (x := x) hc
  have hid := ideRSz x
  linear_combination 7*hhalf-3*c*hid-54*c*hbranch
lemma PhiSCle {q x c:ℤ} (hbranch:q*c = Sz x) :
    12*PhiS x c = 7*q*c^2-43*c-6 := by
  have hc := SCofOdd hbranch
  have hhalf := two_mul_PhiS (x := x) hc
  have hid := ideRSz x
  linear_combination 6*hhalf+c*hid-7*c*hbranch
lemma PShiBr {q x0 c0 k:ℤ} (hbranch:q*c0 = Pz x0) :
    q*(c0+42*Tz*k) = Pz (x0+q*k) := by
  simp only [Pz] at hbranch ⊢
  linear_combination hbranch
lemma QShiBr {q x0 c0 k:ℤ} (hbranch:q*c0 = Qz x0) :
    q*(c0+72*Tz*k) = Qz (x0+q*k) := by
  simp only [Qz] at hbranch ⊢
  linear_combination hbranch
lemma RShiBr {q x0 c0 k:ℤ} (hbranch:q*c0 = Rz x0) :
    q*(c0+28*Tz*k) = Rz (x0+q*k) := by
  simp only [Rz] at hbranch ⊢
  linear_combination hbranch
lemma SShiBr {q x0 c0 k:ℤ} (hbranch:q*c0 = Sz x0) :
    q*(c0+72*Tz*k) = Sz (x0+q*k) := by
  simp only [Sz] at hbranch ⊢
  linear_combination hbranch
lemma PhiPRooPro {q x0 c0:ℤ}
    (hbranch:q*c0 = Pz x0) (k:ℤ) :
    PhiP (x0+q*k) (c0+42*Tz*k) =
      3024*Tz^2*q*k^2 +
        (q*(144*Tz*c0)-246*Tz)*k+PhiP x0 c0 := by
  have hbase := PhiPCle hbranch
  have hshift := PhiPCle (PShiBr (k := k) hbranch)
  have hscaled :
      7*PhiP (x0+q*k) (c0+42*Tz*k) =
        7*(3024*Tz^2*q*k^2 +
          (q*(144*Tz*c0)-246*Tz)*k+PhiP x0 c0) := by
    linear_combination hshift-hbase
  omega
lemma PhiQRooPro {q x0 c0:ℤ}
    (hbranch:q*c0 = Qz x0) (k:ℤ) :
    PhiQ (x0+q*k) (c0+72*Tz*k) =
      3024*Tz^2*q*k^2 +
        (q*(84*Tz*c0)+246*Tz)*k+PhiQ x0 c0 := by
  have hbase := PhiQCle hbranch
  have hshift := PhiQCle (QShiBr (k := k) hbranch)
  have hscaled :
      12*PhiQ (x0+q*k) (c0+72*Tz*k) =
        12*(3024*Tz^2*q*k^2 +
          (q*(84*Tz*c0)+246*Tz)*k+PhiQ x0 c0) := by
    linear_combination hshift-hbase
  omega
lemma PhiRRooPro {q x0 c0:ℤ}
    (hbranch:q*c0 = Rz x0) (k:ℤ) :
    PhiR (x0+q*k) (c0+28*Tz*k) =
      3024*Tz^2*q*k^2 +
        (q*(216*Tz*c0)+258*Tz)*k+PhiR x0 c0 := by
  have hbase := PhiRCle hbranch
  have hshift := PhiRCle (RShiBr (k := k) hbranch)
  have hscaled :
      14*PhiR (x0+q*k) (c0+28*Tz*k) =
        14*(3024*Tz^2*q*k^2 +
          (q*(216*Tz*c0)+258*Tz)*k+PhiR x0 c0) := by
    linear_combination hshift-hbase
  omega
lemma PhiSRooPro {q x0 c0:ℤ}
    (hbranch:q*c0 = Sz x0) (k:ℤ) :
    PhiS (x0+q*k) (c0+72*Tz*k) =
      3024*Tz^2*q*k^2 +
        (q*(84*Tz*c0)-258*Tz)*k+PhiS x0 c0 := by
  have hbase := PhiSCle hbranch
  have hshift := PhiSCle (SShiBr (k := k) hbranch)
  have hscaled :
      12*PhiS (x0+q*k) (c0+72*Tz*k) =
        12*(3024*Tz^2*q*k^2 +
          (q*(84*Tz*c0)-258*Tz)*k+PhiS x0 c0) := by
    linear_combination hshift-hbase
  omega
lemma excCoeFac :
    246*FullDensityCore.T = 2*3^2*41^2*43 ∧
    258*FullDensityCore.T = 2*3^2*41*43^2 := by
  norm_num [FullDensityCore.T]
private lemma pEqOfDvdP {p q:ℕ}
    (hp:Nat.Prime p) (hq:Nat.Prime q) (h:p ∣ q):p = q := by
  rcases (Nat.dvd_prime hq).mp h with hp1 | hpq
  · exact (hp.ne_one hp1).elim
  · exact hpq
private lemma pDvdFouFac {p a b c d:ℕ} (hp:Nat.Prime p)
    (h:p ∣ a*b*c*d):p ∣ a ∨ p ∣ b ∨ p ∣ c ∨ p ∣ d := by
  rcases hp.dvd_mul.mp h with habc | hd
  · rcases hp.dvd_mul.mp habc with hab | hc
    · rcases hp.dvd_mul.mp hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr hd))
lemma pDvdResSup {p:ℕ} (hp:Nat.Prime p)
    (h:p ∣ 246*FullDensityCore.T ∨
      p ∣ 258*FullDensityCore.T) :
    p = 2 ∨ p = 3 ∨ p = 41 ∨ p = 43 := by
  rcases h with h246 | h258
  · rw [excCoeFac.1] at h246
    have h':p ∣ 2*3^2*41^2*43 := h246
    rcases pDvdFouFac hp h' with h2 | h3sq | h41sq | h43
    · exact Or.inl (pEqOfDvdP hp Nat.prime_two h2)
    · have h3:p ∣ 3 := hp.dvd_of_dvd_pow h3sq
      exact Or.inr (Or.inl (pEqOfDvdP hp Nat.prime_three h3))
    · have h41:p ∣ 41 := hp.dvd_of_dvd_pow h41sq
      exact Or.inr (Or.inr (Or.inl
        (pEqOfDvdP hp (by norm_num) h41)))
    · exact Or.inr (Or.inr (Or.inr
        (pEqOfDvdP hp (by norm_num) h43)))
  · rw [excCoeFac.2] at h258
    have h':p ∣ 2*3^2*41*43^2 := h258
    rcases pDvdFouFac hp h' with h2 | h3sq | h41 | h43sq
    · exact Or.inl (pEqOfDvdP hp Nat.prime_two h2)
    · have h3:p ∣ 3 := hp.dvd_of_dvd_pow h3sq
      exact Or.inr (Or.inl (pEqOfDvdP hp Nat.prime_three h3))
    · exact Or.inr (Or.inr (Or.inl
        (pEqOfDvdP hp (by norm_num) h41)))
    · have h43:p ∣ 43 := hp.dvd_of_dvd_pow h43sq
      exact Or.inr (Or.inr (Or.inr
        (pEqOfDvdP hp (by norm_num) h43)))
end ObstructionMaps
end Erdos730
end

-- FullDensityReduction
section
open Filter
namespace Erdos730
namespace FullDensityReduction
open FullDensityCore
noncomputable section
local instance:DecidablePred GoodParameter :=
  fun _ => Classical.propDecidable _
def CanPosDenCla:Prop :=
  FullDensity.HasCanPosDen GoodParameter
lemma goodParameters_infinite_of_candidatePositiveDensity
    (h:CanPosDenCla):GoodParameters.Infinite := by
  exact FullDensity.parSetInfOfCanPosDen
    GoodParameter (by simpa [CanPosDenCla] using h)
end
end FullDensityReduction
end Erdos730
end

-- DigitBoxes
section
namespace Erdos730
namespace DigitBoxes
open KummerTransition
def hfDgCnt (p:ℕ):ℕ := (p+1)/2
lemma hfDgCntEqSucHf {p:ℕ} (hpodd:p % 2 = 1) :
    hfDgCnt p = (p-1)/2+1 := by
  unfold hfDgCnt
  omega
lemma hfDgCntPos {p:ℕ} (hp:1 ≤ p) :
    0 < hfDgCnt p := by
  unfold hfDgCnt
  omega
lemma one_lt_halfDigitCount {p:ℕ} (hp:3 ≤ p) :
    1 < hfDgCnt p := by
  unfold hfDgCnt
  omega
lemma hfDgCntLe {p:ℕ} (hp:1 ≤ p) :
    hfDgCnt p ≤ p := by
  unfold hfDgCnt
  omega
noncomputable def loHfResNat (p r:ℕ):Finset ℕ := by
  classical
  by_cases hH:1 < hfDgCnt p
  · exact (List.fixedLengthDigits hH r).image (Nat.ofDigits p)
  · exact ∅
private lemma ofDsInjOnLoHf
    {p r:ℕ} (hp:1 < p) (hH:1 < hfDgCnt p)
    (hHp:hfDgCnt p ≤ p) :
    Set.InjOn (Nat.ofDigits p) (List.fixedLengthDigits hH r) := by
  intro L hL K hK hEq
  have hLm := (List.mem_fixedLengthDigits_iff hH).mp hL
  have hKm := (List.mem_fixedLengthDigits_iff hH).mp hK
  exact Nat.ofDigits_inj_of_len_eq hp (hLm.1.trans hKm.1.symm)
    (fun d hd ↦ (hLm.2 d hd).trans_le hHp)
    (fun d hd ↦ (hKm.2 d hd).trans_le hHp) hEq
lemma loHfResNatCd
    {p r:ℕ} (hp:3 ≤ p) :
    (loHfResNat p r).card = hfDgCnt p^r := by
  classical
  have hp1:1 < p := by omega
  have hH:1 < hfDgCnt p := one_lt_halfDigitCount hp
  have hHp:hfDgCnt p ≤ p := hfDgCntLe (by omega)
  rw [loHfResNat,dif_pos hH,
    Finset.card_image_iff.mpr (ofDsInjOnLoHf hp1 hH hHp),
    List.card_fixedLengthDigits]
lemma memLoHfResNatLtPow
    {p r n:ℕ} (hp:3 ≤ p)
    (hn:n ∈ loHfResNat p r):n < p^r := by
  classical
  have hH:1 < hfDgCnt p := one_lt_halfDigitCount hp
  rw [loHfResNat,dif_pos hH,Finset.mem_image] at hn
  obtain ⟨L,hL,rfl⟩ := hn
  have hLm := (List.mem_fixedLengthDigits_iff hH).mp hL
  rw [← hLm.1]
  exact Nat.ofDigits_lt_base_pow_length (by omega)
    (fun d hd ↦ (hLm.2 d hd).trans_le (hfDgCntLe (by omega)))
noncomputable def loHfRes (p r:ℕ):Finset (ZMod (p^r)) :=
  Finset.image (fun n:ℕ ↦ (n:ZMod (p^r)))
    (loHfResNat p r)
private lemma natCasInjOnLoHf
    {p r:ℕ} (hp:3 ≤ p) :
    Set.InjOn (fun n:ℕ ↦ (n:ZMod (p^r)))
      (loHfResNat p r) := by
  intro m hm n hn hcast
  have hmLt := memLoHfResNatLtPow hp hm
  have hnLt := memLoHfResNatLtPow hp hn
  have hval := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hmLt,
    Nat.mod_eq_of_lt hnLt] using hval
lemma loHfResCd {p r:ℕ} (hp:3 ≤ p) :
    (loHfRes p r).card = hfDgCnt p^r := by
  classical
  rw [loHfRes,
    Finset.card_image_iff.mpr (natCasInjOnLoHf hp),
    loHfResNatCd hp]
private def padLowDs (p r n:ℕ):List ℕ :=
  let low := (Nat.digits p n).take r
  low ++ List.replicate (r-low.length) 0
private lemma padLowDsLen (p r n:ℕ) :
    (padLowDs p r n).length = r := by
  simp only [padLowDs,List.length_append,List.length_replicate,
    List.length_take]
  omega
private lemma padLowDsDsLtHf
    {p r n:ℕ} (hp:p.Prime) (hp2:p ≠ 2)
    (hn:LoHfDs p n) :
    ∀ d ∈ padLowDs p r n,d < hfDgCnt p := by
  intro d hd
  rw [padLowDs,List.mem_append,List.mem_replicate] at hd
  rcases hd with hd | ⟨_hrep,rfl⟩
  · have hdDigits:d ∈ Nat.digits p n :=
      List.mem_of_mem_take hd
    have hdHalf := hn d hdDigits
    rw [hfDgCntEqSucHf
      ((hp.mod_two_eq_one_iff_ne_two).2 hp2)]
    omega
  · exact hfDgCntPos hp.one_le
private lemma ofDsPadLowDs
    {p r n:ℕ} (hp:p.Prime) :
    Nat.ofDigits p (padLowDs p r n) = n % p^r := by
  unfold padLowDs
  rw [Nat.ofDigits_append_replicate_zero]
  exact (Nat.self_mod_pow_eq_ofDigits_take r n hp.two_le).symm
lemma natCasMemLoHfRes
    {p r n:ℕ} (hp:p.Prime) (hp2:p ≠ 2)
    (hn:LoHfDs p n) :
    (n:ZMod (p^r)) ∈ loHfRes p r := by
  classical
  have hp3:3 ≤ p := by
    have hp2le := hp.two_le
    omega
  have hH:1 < hfDgCnt p := one_lt_halfDigitCount hp3
  let L := padLowDs p r n
  have hLmem:L ∈ List.fixedLengthDigits hH r := by
    rw [List.mem_fixedLengthDigits_iff hH]
    exact ⟨padLowDsLen p r n,
      padLowDsDsLtHf hp hp2 hn⟩
  have hNat:Nat.ofDigits p L ∈ loHfResNat p r := by
    rw [loHfResNat,dif_pos hH]
    exact Finset.mem_image.mpr ⟨L,hLmem,rfl⟩
  rw [loHfRes,Finset.mem_image]
  refine ⟨Nat.ofDigits p L,hNat,?_⟩
  have hDigits:Nat.ofDigits p L = n % p^r := by
    simpa [L] using ofDsPadLowDs (p := p) (r := r) (n := n) hp
  calc
    ((Nat.ofDigits p L:ℕ):ZMod (p^r)) =
        ((n % p^r:ℕ):ZMod (p^r)) := congrArg (fun m:ℕ ↦
          (m:ZMod (p^r))) hDigits
    _ = (n:ZMod (p^r)) := ZMod.natCast_mod n (p^r)
end DigitBoxes
end Erdos730
end

-- HigherPowerDecay
section
open Filter Topology
namespace Erdos730
def hiPwD (p a X:ℕ):ℕ :=
  Nat.log p (X/p^a)
lemma limHiPwDAtTop
    {p:ℕ} (hp:1 < p) (a:ℕ) :
    Tendsto (hiPwD p a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro r
  refine ⟨p^(a+r),fun X hX ↦ ?_⟩
  unfold hiPwD
  apply Nat.le_log_of_pow_le hp
  rw [Nat.le_div_iff_mul_le (pow_pos (by omega:0 < p) a)]
  calc
    p^r*p^a = p^(a+r) := by
      rw [← pow_add]
      congr 1
      omega
    _ ≤ X := hX
lemma limPowHiPwD0
    {p:ℕ} (hp:1 < p) (a:ℕ) {ρ:ℝ}
    (hρ0:0 ≤ ρ) (hρ1:ρ < 1) :
    Tendsto (fun X ↦ ρ^hiPwD p a X) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
    (limHiPwDAtTop hp a)
noncomputable def hiPwRho (p:ℕ):ℝ :=
  (p+1:ℝ)/(2*p:ℝ)
lemma hiPwRhoNn (p:ℕ):0 ≤ hiPwRho p := by
  unfold hiPwRho
  positivity
lemma hiPwRhoLt1 {p:ℕ} (hp:1 < p) :
    hiPwRho p < 1 := by
  unfold hiPwRho
  rw [div_lt_one (by positivity:(0:ℝ) < 2*p)]
  exact_mod_cast (show p+1 < 2*p by omega)
lemma limHiPwNTer0
    {p:ℕ} (hp:p.Prime) (a:ℕ) :
    Tendsto
      (fun X ↦ (2/(p:ℝ)^a) *
        hiPwRho p^hiPwD p a X)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (limPowHiPwD0 hp.one_lt a
      (hiPwRhoNn p) (hiPwRhoLt1 hp.one_lt)).const_mul
      (2/(p:ℝ)^a)
end Erdos730
end

-- HigherPowerDensity
section
open Filter Topology
namespace Erdos730
noncomputable def hiPwEnv (X:ℕ) (i:HiPwInd):ℝ :=
  (2/(i.1:ℝ)^(i.2+2)) *
    hiPwRho i.1^hiPwD i.1 (i.2+2) X
lemma hiPwEnvNn (X:ℕ) (i:HiPwInd) :
    0 ≤ hiPwEnv X i := by
  unfold hiPwEnv
  exact mul_nonneg (by positivity)
    (pow_nonneg (hiPwRhoNn (i.1:ℕ)) _)
lemma hiPwEnvLeMaj (X:ℕ) (i:HiPwInd) :
    hiPwEnv X i ≤ hiPwMaj i := by
  rw [hiPwMajEq]
  unfold hiPwEnv
  have hρ0 := hiPwRhoNn (i.1:ℕ)
  have hρ1 := (hiPwRhoLt1 i.1.prop.one_lt).le
  have hpow:hiPwRho (i.1:ℕ) ^
      hiPwD (i.1:ℕ) (i.2+2) X ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hρ0 hρ1
      (hiPwD (i.1:ℕ) (i.2+2) X)
  have hcoef:0 ≤ 2/((i.1:ℝ)^(i.2+2)) := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hcoef
lemma limHiPwEnv0 (i:HiPwInd) :
    Tendsto (fun X ↦ hiPwEnv X i) atTop (𝓝 0) := by
  simpa only [hiPwEnv] using
    limHiPwNTer0 i.1.prop (i.2+2)
lemma limTsuHiPwEnv0 :
    Tendsto (fun X ↦ ∑' i:HiPwInd,hiPwEnv X i)
      atTop (𝓝 0) :=
  limTsuHiPwOfDom hiPwEnv
    limHiPwEnv0 hiPwEnvNn
    hiPwEnvLeMaj
def hiPwBrHei:ℕ := 380827
lemma hiPwBrHeiPos:0 < hiPwBrHei := by
  norm_num [hiPwBrHei]
lemma limHiPwScaCut :
    Tendsto (fun X:ℕ ↦ hiPwBrHei*X) atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (Eventually.of_forall fun X:ℕ ↦ ?_) tendsto_id
  unfold hiPwBrHei
  simpa only [id_eq,one_mul] using
    Nat.mul_le_mul_right X (show 1 ≤ 380827 by norm_num)
lemma limHiPPwPaiScaCdDiv :
    Tendsto (fun X:ℕ ↦
      ((hiPPwPai (hiPwBrHei*X)).card:ℝ) /
        (X:ℝ)) atTop (𝓝 0) := by
  have hbase := limHiPPwPaiCdDiv.comp
    limHiPwScaCut
  have hscaled := hbase.const_mul (hiPwBrHei:ℝ)
  have hscaled0:Tendsto (fun X:ℕ ↦
      (hiPwBrHei:ℝ) *
        (((hiPPwPai (hiPwBrHei*X)).card:ℝ) /
          ((hiPwBrHei*X:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using hscaled
  apply hscaled0.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  have hXR:(X:ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hC:(hiPwBrHei:ℝ) ≠ 0 := by
    exact_mod_cast hiPwBrHeiPos.ne'
  simp only [Function.comp_apply,Nat.cast_mul,mul_zero]
  field_simp
end Erdos730
end

-- HigherPowerEvents
section
open Filter Finset Topology
namespace Erdos730.HigherPowerEvents
open BranchEvents ConsecutiveTransition DensityEvents DigitBoxes
open FullDensityCore KummerTransition ObstructionMaps
def brSlo:Branch → ℕ
  | .P => 222138
  | .Q => 380808
  | .R => 148092
  | .S => 380808
def brOff:Branch → ℕ
  | .P => 11
  | .Q => 13
  | .R => 5
  | .S => 19
lemma brValEqSloMulAdd (L:Branch) (x:ℕ) :
    brVal L x = brSlo L*x+brOff L := by
  cases L with
  | P => simpa [brVal,brSlo,brOff] using
      (brExp x).1
  | Q => simpa [brVal,brSlo,brOff] using
      (brExp x).2.1
  | R => simpa [brVal,brSlo,brOff] using
      (brExp x).2.2.1
  | S => simpa [brVal,brSlo,brOff] using
      (brExp x).2.2.2
lemma brSloPos (L:Branch):0 < brSlo L := by
  cases L <;> norm_num [brSlo]
lemma three_not_dvd_branchValue (L:Branch) (x:ℕ) :
    ¬3 ∣ brVal L x := by
  rw [Nat.dvd_iff_mod_eq_zero]
  cases L with
  | P => simpa [brVal] using ne_of_eq_of_ne (brMod3 x).1 (by norm_num)
  | Q => simpa [brVal] using ne_of_eq_of_ne (brMod3 x).2.1 (by norm_num)
  | R => simpa [brVal] using ne_of_eq_of_ne (brMod3 x).2.2.1 (by norm_num)
  | S => simpa [brVal] using ne_of_eq_of_ne (brMod3 x).2.2.2 (by norm_num)
lemma for1NotDvdBrVal (L:Branch) (x:ℕ) :
    ¬41 ∣ brVal L x := by
  rcases fPriDoNotDivBra x with ⟨h41,_h43⟩
  cases L with
  | P => exact h41.1
  | Q => exact h41.2.1
  | R => exact h41.2.2.1
  | S => exact h41.2.2.2
lemma for3NotDvdBrVal (L:Branch) (x:ℕ) :
    ¬43 ∣ brVal L x := by
  rcases fPriDoNotDivBra x with ⟨_h41,h43⟩
  cases L with
  | P => exact h43.1
  | Q => exact h43.2.1
  | R => exact h43.2.2.1
  | S => exact h43.2.2.2
lemma lcPAvoExc
    {L:Branch} {x p a d:ℕ}
    (hlocal:LcBrObs L x p a d) :
    p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 41 ∧ p ≠ 43 := by
  have hpBranch:p ∣ brVal L x :=
    pDvdFacOfExaPPwCof hlocal.2.2.1
  refine ⟨hlocal.2.1,?_,?_,?_⟩
  · rintro rfl
    exact three_not_dvd_branchValue L x hpBranch
  · rintro rfl
    exact for1NotDvdBrVal L x hpBranch
  · rintro rfl
    exact for3NotDvdBrVal L x hpBranch
lemma lcPNotDvdBrSlo
    {L:Branch} {x p a d:ℕ}
    (hlocal:LcBrObs L x p a d) :
    ¬p ∣ brSlo L := by
  intro hpSlope
  have hpValue:p ∣ brVal L x :=
    pDvdFacOfExaPPwCof hlocal.2.2.1
  have hpProduct:p ∣ brSlo L*x := dvd_mul_of_dvd_left hpSlope x
  have hpOffset:p ∣ brOff L := by
    rw [brValEqSloMulAdd] at hpValue
    exact (Nat.dvd_add_iff_right hpProduct).mpr hpValue
  cases L with
  | P =>
      have hpEq:p = 11 := by
        rcases (Nat.dvd_prime (by norm_num:Nat.Prime 11)).mp
            (by simpa [brOff] using hpOffset) with hpOne | hpEq
        · exact (hlocal.1.ne_one hpOne).elim
        · exact hpEq
      subst p
      norm_num [brSlo] at hpSlope
  | Q =>
      have hpEq:p = 13 := by
        rcases (Nat.dvd_prime (by norm_num:Nat.Prime 13)).mp
            (by simpa [brOff] using hpOffset) with hpOne | hpEq
        · exact (hlocal.1.ne_one hpOne).elim
        · exact hpEq
      subst p
      norm_num [brSlo] at hpSlope
  | R =>
      have hpEq:p = 5 := by
        rcases (Nat.dvd_prime (by norm_num:Nat.Prime 5)).mp
            (by simpa [brOff] using hpOffset) with hpOne | hpEq
        · exact (hlocal.1.ne_one hpOne).elim
        · exact hpEq
      subst p
      norm_num [brSlo] at hpSlope
  | S =>
      have hpEq:p = 19 := by
        rcases (Nat.dvd_prime (by norm_num:Nat.Prime 19)).mp
            (by simpa [brOff] using hpOffset) with hpOne | hpEq
        · exact (hlocal.1.ne_one hpOne).elim
        · exact hpEq
      subst p
      norm_num [brSlo] at hpSlope
lemma lcPPowCopBrSlo
    {L:Branch} {x p a d:ℕ}
    (hlocal:LcBrObs L x p a d) :
    Nat.Coprime (p^a) (brSlo L) := by
  exact (hlocal.1.coprime_iff_not_dvd.mpr
    (lcPNotDvdBrSlo hlocal)).pow_left a
lemma lcBrRooModEq
    {L:Branch} {x y p a d e:ℕ}
    (hx:LcBrObs L x p a d)
    (hy:LcBrObs L y p a e) :
    x ≡ y [MOD p^a] := by
  have hxDiv:p^a ∣ brVal L x :=
    ⟨d,hx.2.2.1.2.1⟩
  have hyDiv:p^a ∣ brVal L y :=
    ⟨e,hy.2.2.1.2.1⟩
  have hvalues:brVal L x ≡ brVal L y [MOD p^a] :=
    hxDiv.modEq_zero_nat.trans hyDiv.modEq_zero_nat.symm
  rw [brValEqSloMulAdd,brValEqSloMulAdd] at hvalues
  have hmul:brSlo L*x ≡ brSlo L*y [MOD p^a] :=
    (Nat.ModEq.refl (brOff L)).add_right_cancel hvalues
  exact Nat.ModEq.cancel_left_of_coprime
    (lcPPowCopBrSlo hx).gcd_eq_one hmul
lemma brValModPowDvd
    {L:Branch} {x p a d:ℕ}
    (hlocal:LcBrObs L x p a d) :
    p^a ∣ brVal L (x % p^a) := by
  have hxDiv:p^a ∣ brVal L x :=
    ⟨d,hlocal.2.2.1.2.1⟩
  have hroot:brVal L (x % p^a) ≡
      brVal L x [MOD p^a] := by
    rw [brValEqSloMulAdd,brValEqSloMulAdd]
    exact (Nat.mod_modEq x (p^a)).mul_left (brSlo L) |>.add
      (Nat.ModEq.refl (brOff L))
  exact Nat.modEq_zero_iff_dvd.mp
    (hroot.trans hxDiv.modEq_zero_nat)
lemma lcCofPos
    {L:Branch} {x p a d:ℕ}
    (hlocal:LcBrObs L x p a d):0 < d := by
  have hbranchPos:0 < brVal L x := by
    cases L with
    | P => simpa [brVal] using (braPos x).1
    | Q => simpa [brVal] using (braPos x).2.1
    | R => simpa [brVal] using (braPos x).2.2.1
    | S => simpa [brVal] using (braPos x).2.2.2
  have hpPow:0 < p^a := pow_pos hlocal.1.pos a
  have hfac := hlocal.2.2.1.2.1
  nlinarith
lemma brTesValIntEqPhi
    {L:Branch} {x d:ℕ} (hd:0 < d) :
    (brTesVal L x d:ℤ) =
      match L with
      | .P => PhiP x d
      | .Q => PhiQ x d
      | .R => PhiR x d
      | .S => PhiS x d := by
  have hbranches := brCas x
  cases L with
  | P => simp [brTesVal,PhiP,hbranches.2.1]
  | Q => simp [brTesVal,PhiQ,hbranches.1]
  | R =>
      have hle:1 ≤ 3*d*S x := by
        have hS := (braPos x).2.2.2
        have hpos:0 < 3*d*S x := by positivity
        omega
      simp only [brTesVal,PhiR]
      rw [Int.natCast_ediv]
      rw [Nat.cast_sub hle]
      simp [hbranches.2.2.2]
  | S =>
      have hle:1 ≤ 3*d*FullDensityCore.R x := by
        have hR := (braPos x).2.2.1
        have hpos:0 < 3*d*FullDensityCore.R x := by positivity
        omega
      simp only [brTesVal,PhiS]
      rw [Int.natCast_ediv]
      rw [Nat.cast_sub hle]
      simp [hbranches.2.2.1]
def comQuaCoe:ℤ := 3024*Tz^2
def brUCoe:Branch → ℤ
  | .P => 144*Tz
  | .Q => 84*Tz
  | .R => 216*Tz
  | .S => 84*Tz
def brResCoe:Branch → ℤ
  | .P => -246*Tz
  | .Q => 246*Tz
  | .R => 258*Tz
  | .S => -258*Tz
def brResNat:Branch → ℕ
  | .P => 246*T
  | .Q => 246*T
  | .R => 258*T
  | .S => 258*T
lemma lcPNotDvdBrResNat
    {L:Branch} {x p a d:ℕ}
    (hlocal:LcBrObs L x p a d) :
    ¬p ∣ brResNat L := by
  intro hdiv
  have hsupp:p = 2 ∨ p = 3 ∨ p = 41 ∨ p = 43 := by
    apply pDvdResSup hlocal.1
    cases L with
    | P => exact Or.inl (by simpa [brResNat] using hdiv)
    | Q => exact Or.inl (by simpa [brResNat] using hdiv)
    | R => exact Or.inr (by simpa [brResNat] using hdiv)
    | S => exact Or.inr (by simpa [brResNat] using hdiv)
  rcases lcPAvoExc hlocal with ⟨hp2,hp3,hp41,hp43⟩
  rcases hsupp with h | h | h | h
  · exact hp2 h
  · exact hp3 h
  · exact hp41 h
  · exact hp43 h
lemma brResCoeIsUni
    {L:Branch} {x p a d r:ℕ}
    (hlocal:LcBrObs L x p a d) :
    IsUnit (brResCoe L:ZMod (p^r)) := by
  have hu := natCasIsUniZmoPPow (j := r) hlocal.1
    (lcPNotDvdBrResNat hlocal)
  cases L with
  | P => simpa [brResCoe,brResNat,Tz] using hu.neg
  | Q => simpa [brResCoe,brResNat,Tz] using hu
  | R => simpa [brResCoe,brResNat,Tz] using hu
  | S => simpa [brResCoe,brResNat,Tz] using hu.neg
def brPadQua (p a:ℕ):ℤ :=
  comQuaCoe*(p^(a-1):ℕ)
def brPadLin (L:Branch) (p a c₀:ℕ):ℤ :=
  (p^(a-1):ℕ)*(brUCoe L*c₀)
lemma brTesValRooPro
    {L:Branch} {x₀ x p a d₀ d:ℕ}
    (h₀:LcBrObs L x₀ p a d₀)
    (h:LcBrObs L x p a d) :
    let q:ℕ := p^a
    let s:ℕ := x₀ % q
    let c₀:ℕ := brVal L s/q
    let k:ℕ := x/q
    (brTesVal L x d:ℤ) =
      comQuaCoe*q*k^2 +
        ((q:ℤ)*(brUCoe L*c₀) +
          brResCoe L)*k +
        brTesVal L s c₀ := by
  dsimp only
  let q:ℕ := p^a
  let s:ℕ := x₀ % q
  let c₀:ℕ := brVal L s/q
  let k:ℕ := x/q
  have hqPos:0 < q := pow_pos h₀.1.pos a
  have hsDiv:q ∣ brVal L s := by
    simpa [q,s] using brValModPowDvd h₀
  have hbase:q*c₀ = brVal L s := by
    simpa [c₀] using Nat.mul_div_cancel' hsDiv
  have hmod:x ≡ x₀ [MOD q] := by
    simpa [q] using lcBrRooModEq h h₀
  have hrem:x % q = s := by
    simpa [s,Nat.ModEq] using hmod
  have hxProgression:x = s+q*k := by
    calc
      x = q*(x/q)+x % q := (Nat.div_add_mod x q).symm
      _ = s+q*k := by rw [hrem]; simp [k,Nat.add_comm]
  have hdProgression:d = c₀+brSlo L*k := by
    have hfactor := h.2.2.1.2.1
    apply Nat.mul_left_cancel hqPos
    calc
      q*d = brVal L x := hfactor.symm
      _ = brSlo L*(s+q*k)+brOff L := by
        rw [hxProgression,brValEqSloMulAdd]
      _ = q*(c₀+brSlo L*k) := by
        rw [brValEqSloMulAdd] at hbase
        calc
          brSlo L*(s+q*k)+brOff L =
              (brSlo L*s+brOff L) +
                brSlo L*(q*k) := by ring
          _ = q*c₀+brSlo L*(q*k) := by rw [← hbase]
          _ = q*(c₀+brSlo L*k) := by ring
  have hc₀Pos:0 < c₀ := by
    have hsPos:0 < brVal L s := by
      cases L with
      | P => simpa [brVal] using (braPos s).1
      | Q => simpa [brVal] using (braPos s).2.1
      | R => simpa [brVal] using (braPos s).2.2.1
      | S => simpa [brVal] using (braPos s).2.2.2
    nlinarith
  have htest := brTesValIntEqPhi (L := L)
    (x := x) (d := d) (lcCofPos h)
  have htest₀ := brTesValIntEqPhi (L := L)
    (x := s) (d := c₀) hc₀Pos
  change (brTesVal L x d:ℤ) =
    comQuaCoe*(q:ℤ)*(k:ℤ)^2 +
      ((q:ℤ)*(brUCoe L*(c₀:ℤ)) +
        brResCoe L)*(k:ℤ) +
      (brTesVal L s c₀:ℤ)
  cases L with
  | P =>
      have hbaseZ:(q:ℤ)*(c₀:ℤ) = Pz s := by
        rw [(brCas s).1]
        exact_mod_cast hbase
      have hphi := PhiPRooPro hbaseZ (k:ℤ)
      rw [htest,htest₀,hxProgression,hdProgression]
      simpa [comQuaCoe,brUCoe,
        brResCoe,brSlo,Tz_eq] using! hphi
  | Q =>
      have hbaseZ:(q:ℤ)*(c₀:ℤ) = Qz s := by
        rw [(brCas s).2.1]
        exact_mod_cast hbase
      have hphi := PhiQRooPro hbaseZ (k:ℤ)
      rw [htest,htest₀,hxProgression,hdProgression]
      simpa [comQuaCoe,brUCoe,
        brResCoe,brSlo,Tz_eq] using! hphi
  | R =>
      have hbaseZ:(q:ℤ)*(c₀:ℤ) = Rz s := by
        rw [(brCas s).2.2.1]
        exact_mod_cast hbase
      have hphi := PhiRRooPro hbaseZ (k:ℤ)
      rw [htest,htest₀,hxProgression,hdProgression]
      simpa [comQuaCoe,brUCoe,
        brResCoe,brSlo,Tz_eq] using! hphi
  | S =>
      have hbaseZ:(q:ℤ)*(c₀:ℤ) = Sz s := by
        rw [(brCas s).2.2.2]
        exact_mod_cast hbase
      have hphi := PhiSRooPro hbaseZ (k:ℤ)
      rw [htest,htest₀,hxProgression,hdProgression]
      simpa [comQuaCoe,brUCoe,
        brResCoe,brSlo,Tz_eq] using! hphi
lemma brTesValEqPadBrMap
    {L:Branch} {x₀ x p a d₀ d r:ℕ}
    (h₀:LcBrObs L x₀ p a d₀)
    (h:LcBrObs L x p a d) :
    let q:ℕ := p^a
    let s:ℕ := x₀ % q
    let c₀:ℕ := brVal L s/q
    let k:ℕ := x/q
    (brTesVal L x d:ZMod (p^r)) =
      padBrMap (p:ZMod (p^r))
        (brPadQua p a:ZMod (p^r))
        (brPadLin L p a c₀:ZMod (p^r))
        (brResCoe L:ZMod (p^r))
        (brTesVal L s c₀:ZMod (p^r))
        (k:ZMod (p^r)) := by
  dsimp only
  let q:ℕ := p^a
  let s:ℕ := x₀ % q
  let c₀:ℕ := brVal L s/q
  let k:ℕ := x/q
  have haPos:0 < a := h₀.2.2.1.1
  have hpow:p^a = p*p^(a-1) := by
    conv_lhs => rw [show a = (a-1)+1 by omega,pow_succ]
    ring
  have hroot := brTesValRooPro h₀ h
  have hcast := congrArg (fun z:ℤ ↦ (z:ZMod (p^r))) hroot
  push_cast at hcast
  have hxquot :
      (((x:ℤ)/(p:ℤ)^a:ℤ):ZMod (p^r)) =
        ((x/p^a:ℕ):ZMod (p^r)) := by
    calc
      _ = (((x/p^a:ℕ):ℤ):ZMod (p^r)) :=
        congrArg (fun z:ℤ ↦ (z:ZMod (p^r)))
          (by simpa using (Int.natCast_ediv x (p^a)).symm)
      _ = _ := Int.cast_natCast (R := ZMod (p^r)) _
  have hcquot :
      ((((brVal L (x₀ % p^a):ℕ):ℤ) /
          (p:ℤ)^a:ℤ):ZMod (p^r)) =
        ((brVal L (x₀ % p^a)/p^a:ℕ) :
          ZMod (p^r)) := by
    calc
      _ = (((brVal L (x₀ % p^a)/p^a:ℕ):ℤ) :
          ZMod (p^r)) :=
        congrArg (fun z:ℤ ↦ (z:ZMod (p^r)))
          (by simpa using
            (Int.natCast_ediv (brVal L (x₀ % p^a)) (p^a)).symm)
      _ = _ := Int.cast_natCast (R := ZMod (p^r)) _
  rw [hxquot,hcquot] at hcast
  have hquadratic :
      (p:ZMod (p^r)) *
          (brPadQua p a:ZMod (p^r)) =
        (comQuaCoe:ZMod (p^r))*(p^a:ℕ) := by
    simp [brPadQua,hpow]
    ring
  have hlinear :
      (p:ZMod (p^r)) *
          (brPadLin L p a c₀:ZMod (p^r)) =
        (p^a:ℕ) *
          ((brUCoe L:ZMod (p^r))*(c₀:ℕ)) := by
    simp [brPadLin,hpow]
    ring
  change (brTesVal L x d:ZMod (p^r)) = _
  rw [padBrMap,hquadratic,hlinear]
  simpa [q,s,c₀,k] using hcast
lemma hfDgCntCasDivEqRho
    {p:ℕ} (hp:p.Prime) (hp2:p ≠ 2) :
    (hfDgCnt p:ℝ)/(p:ℝ) = hiPwRho p := by
  have hpOdd:p % 2 = 1 := (hp.mod_two_eq_one_iff_ne_two).2 hp2
  have htwo:2 ∣ p+1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  unfold hfDgCnt hiPwRho
  rw [Nat.cast_div_charZero htwo]
  have hpR:(p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  push_cast
  ring
noncomputable def lcHiPwFib
    (X:ℕ) (L:Branch) (p a:ℕ):Finset ℕ := by
  classical
  exact (parRan X).filter fun x ↦
    ∃ d,LcBrObs L x p a d
@[simp] lemma memLcHiPwFib
    {X x p a:ℕ} {L:Branch} :
    x ∈ lcHiPwFib X L p a ↔
      x ∈ parRan X ∧
        ∃ d,LcBrObs L x p a d := by
  classical
  simp [lcHiPwFib]
lemma lcHiPwFibCdLeBlo
    {X p a:ℕ} {L:Branch} :
    (lcHiPwFib X L p a).card ≤
      (((X/p^a+1)/p^hiPwD p a X)+1) *
        hfDgCnt p^hiPwD p a X := by
  classical
  by_cases hempty:lcHiPwFib X L p a = ∅
  · simp [hempty]
  · obtain ⟨x₀,hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    rcases memLcHiPwFib.mp hx₀ with ⟨_hx₀Range,d₀,h₀⟩
    let r:ℕ := hiPwD p a X
    let q:ℕ := p^a
    let s:ℕ := x₀ % q
    let c₀:ℕ := brVal L s/q
    let A:Finset (ZMod (p^r)) := loHfRes p r
    let admissible:Finset ℕ :=
      (Finset.range (X/q+1)).filter fun k ↦
        padBrMap (p:ZMod (p^r))
          (brPadQua p a:ZMod (p^r))
          (brPadLin L p a c₀:ZMod (p^r))
          (brResCoe L:ZMod (p^r))
          (brTesVal L s c₀:ZMod (p^r))
          (k:ZMod (p^r)) ∈ A
    have hmap:∀ x ∈ lcHiPwFib X L p a,
        x/q ∈ admissible := by
      intro x hx
      rcases memLcHiPwFib.mp hx with ⟨hxRange,d,hlocal⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_,?_⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right
          (memParRan.mp hxRange).2)
      · have hdigit := natCasMemLoHfRes (r := r)
          hlocal.1 hlocal.2.1 hlocal.2.2.2
        change padBrMap (p:ZMod (p^r))
            (brPadQua p a:ZMod (p^r))
            (brPadLin L p a c₀:ZMod (p^r))
            (brResCoe L:ZMod (p^r))
            (brTesVal L s c₀:ZMod (p^r))
            (x/q:ZMod (p^r)) ∈ A
        rw [← brTesValEqPadBrMap h₀ hlocal]
        exact hdigit
    have hinj:Set.InjOn (fun x:ℕ ↦ x/q)
        (lcHiPwFib X L p a:Set ℕ) := by
      intro x hx y hy hdiv
      rcases memLcHiPwFib.mp hx with ⟨_hxRange,d,hxlocal⟩
      rcases memLcHiPwFib.mp hy with ⟨_hyRange,e,hylocal⟩
      change x/q = y/q at hdiv
      have hmod:x % q = y % q := by
        have hxy:x ≡ y [MOD q] := by
          simpa [q] using lcBrRooModEq hxlocal hylocal
        exact hxy
      calc
        x = q*(x/q)+x % q := (Nat.div_add_mod x q).symm
        _ = q*(y/q)+y % q := by rw [hdiv,hmod]
        _ = y := Nat.div_add_mod y q
    have hfiber:(lcHiPwFib X L p a).card ≤ admissible.card :=
      Finset.card_le_card_of_injOn (fun x:ℕ ↦ x/q) hmap hinj
    have hp3:3 ≤ p := by
      have hp2le := h₀.1.two_le
      have hpne2 := h₀.2.1
      omega
    have hblock:admissible.card ≤
        (((X/q+1)/p^r)+1)*hfDgCnt p^r := by
      have hcount := padBrAllCntLe h₀.1
        (brPadQua p a:ZMod (p^r))
        (brPadLin L p a c₀:ZMod (p^r))
        (brTesVal L s c₀:ZMod (p^r))
        (brResCoeIsUni (r := r) h₀)
        A (loHfResCd hp3)
        (start := 0) (N := X/q+1)
      simpa [admissible,padBrAllCnt,ivResCnt]
        using hcount
    simpa [q,r] using hfiber.trans hblock
lemma lcHiPwFibCdLeRooCnt
    {X p a:ℕ} {L:Branch} :
    (lcHiPwFib X L p a).card ≤ X/p^a+1 := by
  classical
  by_cases hempty:lcHiPwFib X L p a = ∅
  · simp [hempty]
  · obtain ⟨x₀,hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    rcases memLcHiPwFib.mp hx₀ with ⟨_hx₀Range,d₀,h₀⟩
    apply Erdos730.TransitionDensity.cdLeDivAdd1OfModEq
      (v := x₀)
    · intro x hx
      exact (memParRan.mp
        (memLcHiPwFib.mp hx).1).2
    · intro x hx
      rcases memLcHiPwFib.mp hx with ⟨_hxRange,d,hlocal⟩
      exact lcBrRooModEq hlocal h₀
lemma lcHiPwFibCdLe1OfLt
    {X p a:ℕ} {L:Branch} (hXq:X < p^a) :
    (lcHiPwFib X L p a).card ≤ 1 := by
  have hzero:X/p^a = 0 := Nat.div_eq_of_lt hXq
  simpa [hzero] using
    (lcHiPwFibCdLeRooCnt (X := X) (p := p)
      (a := a) (L := L))
lemma brValLeHiPwBrHei
    {X x:ℕ} (L:Branch) (hx:x ∈ parRan X) :
    brVal L x ≤ hiPwBrHei*X := by
  rcases memParRan.mp hx with ⟨hx1,hxX⟩
  rw [brValEqSloMulAdd]
  cases L <;>
    simp only [brSlo,brOff,hiPwBrHei] <;>
    omega
lemma lcPPwLeHiPwBrHei
    {X x p a d:ℕ} {L:Branch}
    (hx:x ∈ parRan X)
    (hlocal:LcBrObs L x p a d) :
    p^a ≤ hiPwBrHei*X := by
  have hq:p^a ≤ p^a*d :=
    Nat.le_mul_of_pos_right _ (lcCofPos hlocal)
  rw [← hlocal.2.2.1.2.1] at hq
  exact hq.trans (brValLeHiPwBrHei L hx)
lemma sucDivLeDivAdd1 (U P:ℕ) :
    (U+1)/P ≤ U/P+1 := by
  rw [Nat.succ_div]
  split <;> omega
noncomputable def hiPwPaiInd (pa:ℕ × ℕ):HiPwInd := by
  classical
  exact if hp:pa.1.Prime then (⟨pa.1,hp⟩,pa.2-2)
    else (⟨2,Nat.prime_two⟩,pa.2-2)
lemma hiPwPaiIndEq
    {p a:ℕ} (hp:p.Prime) :
    hiPwPaiInd (p,a) = (⟨p,hp⟩,a-2) := by
  simp [hiPwPaiInd,hp]
lemma hiPwPaiIndInjOn (Z:ℕ) :
    Set.InjOn hiPwPaiInd (hiPPwPai Z:Set (ℕ × ℕ)) := by
  classical
  rintro ⟨p,a⟩ hpa ⟨q,b⟩ hqb heq
  rcases memHiPPwPaiIff.mp hpa with ⟨hp,ha2,_hpaZ⟩
  rcases memHiPPwPaiIff.mp hqb with ⟨hq,hb2,_hqbZ⟩
  simp only [hiPwPaiInd,dif_pos hp,dif_pos hq] at heq
  obtain ⟨hpq,hab⟩ := Prod.mk.inj heq
  have hpq':p = q := congrArg Subtype.val hpq
  subst q
  have:a = b := by omega
  subst b
  rfl
lemma lcHiPwFibNLe2Env
    {X p a:ℕ} {L:Branch}
    (hp:p.Prime) (hp2:p ≠ 2) (ha2:2 ≤ a)
    (hqX:p^a ≤ X) :
    ((lcHiPwFib X L p a).card:ℝ)/(X:ℝ) ≤
      2*hiPwEnv X (⟨p,hp⟩,a-2) := by
  let q:ℕ := p^a
  let r:ℕ := hiPwD p a X
  let P:ℕ := p^r
  let H:ℕ := hfDgCnt p
  let U:ℕ := X/q
  let D:ℕ := U/P
  let B:ℕ := (lcHiPwFib X L p a).card
  have hqPos:0 < q := pow_pos hp.pos a
  have hXPos:0 < X := hqPos.trans_le hqX
  have hUPos:0 < U := by
    exact Nat.div_pos hqX hqPos
  have hPPos:0 < P := pow_pos hp.pos r
  have hPleU:P ≤ U := by
    simpa [P,r] using! Nat.pow_log_le_self p hUPos.ne'
  have hDPos:0 < D := Nat.div_pos hPleU hPPos
  have hcoeff:(U+1)/P+1 ≤ 4*D := by
    have hsucc := sucDivLeDivAdd1 U P
    omega
  have hblock:B ≤ ((U+1)/P+1)*H^r := by
    simpa [B,U,P,H,r,q] using
      (lcHiPwFibCdLeBlo
        (X := X) (p := p) (a := a) (L := L))
  have hBgeom:B ≤ 4*D*H^r :=
    hblock.trans (Nat.mul_le_mul_right (H^r) hcoeff)
  have hDP:D*P ≤ U := by
    simpa [D] using Nat.div_mul_le_self U P
  have hUq:U*q ≤ X := by
    simpa [U] using Nat.div_mul_le_self X q
  have hDPq:D*P*q ≤ X :=
    (Nat.mul_le_mul_right q hDP).trans hUq
  have hnat:B*q*P ≤ 4*X*H^r := by
    calc
      B*q*P ≤ (4*D*H^r)*q*P :=
        Nat.mul_le_mul_right P (Nat.mul_le_mul_right q hBgeom)
      _ = (4*H^r)*(D*P*q) := by ring
      _ ≤ (4*H^r)*X := Nat.mul_le_mul_left _ hDPq
      _ = 4*X*H^r := by ring
  have hreal:(B:ℝ)*(q:ℝ)*(P:ℝ) ≤
      4*(X:ℝ)*(H:ℝ)^r := by
    exact_mod_cast hnat
  have hratio:(B:ℝ)/(X:ℝ) ≤
      (4*(H:ℝ)^r)/((q:ℝ)*(P:ℝ)) := by
    apply (div_le_div_iff₀ (by exact_mod_cast hXPos)
      (mul_pos (by exact_mod_cast hqPos) (by exact_mod_cast hPPos))).2
    simpa [mul_assoc,mul_left_comm,mul_comm] using hreal
  calc
    ((lcHiPwFib X L p a).card:ℝ)/(X:ℝ) =
        (B:ℝ)/(X:ℝ) := by rfl
    _ ≤ (4*(H:ℝ)^r)/((q:ℝ)*(P:ℝ)) := hratio
    _ = 2*hiPwEnv X (⟨p,hp⟩,a-2) := by
      have ha:a-2+2 = a := by omega
      rw [hiPwEnv,ha,
        ← hfDgCntCasDivEqRho hp hp2,div_pow]
      simp only [q,P,H,r,Nat.cast_pow]
      ring
lemma lcHiPwFibNLePaiPay
    {X p a Z:ℕ} {L:Branch} (hX:0 < X)
    (hpa:(p,a) ∈ hiPPwPai Z) :
    ((lcHiPwFib X L p a).card:ℝ)/(X:ℝ) ≤
      2*hiPwEnv X (hiPwPaiInd (p,a)) +
        1/(X:ℝ) := by
  rcases memHiPPwPaiIff.mp hpa with ⟨hp,ha2,_hpowZ⟩
  by_cases hp2:p = 2
  · subst p
    have hempty:lcHiPwFib X L 2 a = ∅ := by
      by_contra hne
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rcases memLcHiPwFib.mp hx with ⟨_hx,d,hlocal⟩
      exact hlocal.2.1 rfl
    rw [hempty]
    simp only [Finset.card_empty,Nat.cast_zero,zero_div]
    exact add_nonneg
      (mul_nonneg (by norm_num) (hiPwEnvNn X _))
      (by positivity)
  · rw [hiPwPaiIndEq hp]
    by_cases hqX:p^a ≤ X
    · exact (lcHiPwFibNLe2Env
        hp hp2 ha2 hqX).trans (le_add_of_nonneg_right (by positivity))
    · have hterminal := lcHiPwFibCdLe1OfLt
          (L := L) (Nat.lt_of_not_ge hqX)
      have hcast:((lcHiPwFib X L p a).card:ℝ) ≤ 1 := by
        exact_mod_cast hterminal
      have hdiv:((lcHiPwFib X L p a).card:ℝ) /
          (X:ℝ) ≤ 1/(X:ℝ) :=
        div_le_div_of_nonneg_right hcast (by positivity)
      exact hdiv.trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (hiPwEnvNn X _)))
abbrev HiPwKey := Σ _L:Branch,Σ _pa:ℕ × ℕ,ℕ
def hiPwWKey (w:LcBrW):HiPwKey :=
  ⟨lcWBr w,
    ⟨(lcWP w,lcWExp w),
      lcWPar w⟩⟩
noncomputable def hiPwKey (X:ℕ):Finset HiPwKey :=
  (Finset.univ:Finset Branch).sigma fun L ↦
    (hiPPwPai (hiPwBrHei*X)).sigma fun pa ↦
      lcHiPwFib X L pa.1 pa.2
lemma hiPwWKeyMapT (X:ℕ) :
    Set.MapsTo hiPwWKey
      (lcHiPwWsUT X:Set LcBrW)
      (hiPwKey X:Set HiPwKey) := by
  intro w hw
  have hhigh := Finset.mem_filter.mp hw
  have hlocal := memLcBrWsUT.mp hhigh.1
  have hx:lcWPar w ∈ parRan X :=
    (memWBox.mp hlocal.1).1
  change hiPwWKey w ∈ hiPwKey X
  rw [hiPwKey]
  simp only [hiPwWKey,Finset.mem_sigma,Finset.mem_univ,
    true_and]
  constructor
  · apply memHiPPwPaiIff.mpr
    exact ⟨hlocal.2.1,hhigh.2,
      lcPPwLeHiPwBrHei hx hlocal.2⟩
  · exact memLcHiPwFib.mpr
      ⟨hx,⟨lcWCof w,hlocal.2⟩⟩
lemma hiPwWKeyInjOn (X:ℕ) :
    Set.InjOn hiPwWKey
      (lcHiPwWsUT X:Set LcBrW) := by
  rintro ⟨L,x,p,a,d⟩ hw ⟨K,y,q,b,e⟩ hv hkey
  have hL:L = K := congrArg (fun z:HiPwKey ↦ z.1) hkey
  have hpa:(p,a) = (q,b) :=
    congrArg (fun z:HiPwKey ↦ z.2.1) hkey
  have hxy:x = y := congrArg (fun z:HiPwKey ↦ z.2.2) hkey
  subst K
  injection hpa with hpq hab
  subst q
  subst b
  subst y
  have hwd := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hw).1).2.2.2.1.2.1
  have hve := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hv).1).2.2.2.1.2.1
  change brVal L x = p^a*d at hwd
  change brVal L x = p^a*e at hve
  have hp:0 < p := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hw).1).2.1.pos
  have hde:d = e := by
    apply Nat.mul_left_cancel (pow_pos hp a)
    rw [← hwd,← hve]
  subst e
  rfl
lemma lcHiPwWsCdLeKey (X:ℕ) :
    (lcHiPwWsUT X).card ≤ (hiPwKey X).card :=
  Finset.card_le_card_of_injOn hiPwWKey
    (hiPwWKeyMapT X) (hiPwWKeyInjOn X)
lemma hiPwKeyCd (X:ℕ) :
    (hiPwKey X).card =
      ∑ L:Branch,
        ∑ pa ∈ hiPPwPai (hiPwBrHei*X),
          (lcHiPwFib X L pa.1 pa.2).card := by
  simp [hiPwKey,Finset.card_sigma]
lemma hiPwPaiEnvSumLeTsu (X Z:ℕ) :
    (∑ pa ∈ hiPPwPai Z,
      hiPwEnv X (hiPwPaiInd pa)) ≤
        ∑' i:HiPwInd,hiPwEnv X i := by
  classical
  rw [← Finset.sum_image (f := hiPwEnv X)
    (hiPwPaiIndInjOn Z)]
  have hsum:Summable (hiPwEnv X) :=
    hiPwMajSum.of_nonneg_of_le
      (hiPwEnvNn X)
      (hiPwEnvLeMaj X)
  exact hsum.sum_le_tsum _
    (fun i _hi ↦ hiPwEnvNn X i)
lemma brHiPwFibSumNLe
    (X:ℕ) (hX:0 < X) (L:Branch) :
    ((∑ pa ∈ hiPPwPai (hiPwBrHei*X),
        (lcHiPwFib X L pa.1 pa.2).card:ℕ):ℝ) /
        (X:ℝ) ≤
      2*(∑' i:HiPwInd,hiPwEnv X i) +
        ((hiPPwPai (hiPwBrHei*X)).card:ℝ) /
          (X:ℝ) := by
  classical
  let S := hiPPwPai (hiPwBrHei*X)
  have hterm :
      ∑ pa ∈ S,
          ((lcHiPwFib X L pa.1 pa.2).card:ℝ)/(X:ℝ) ≤
        ∑ pa ∈ S,
          (2*hiPwEnv X (hiPwPaiInd pa) +
            1/(X:ℝ)) := by
    apply Finset.sum_le_sum
    intro pa hpa
    exact lcHiPwFibNLePaiPay hX hpa
  have hfinite :
      (∑ pa ∈ S,hiPwEnv X (hiPwPaiInd pa)) ≤
        ∑' i:HiPwInd,hiPwEnv X i := by
    simpa [S] using hiPwPaiEnvSumLeTsu X
      (hiPwBrHei*X)
  calc
    ((∑ pa ∈ hiPPwPai (hiPwBrHei*X),
        (lcHiPwFib X L pa.1 pa.2).card:ℕ):ℝ) /
        (X:ℝ) =
        ∑ pa ∈ S,
          ((lcHiPwFib X L pa.1 pa.2).card:ℝ)/(X:ℝ) := by
      simp only [S,Nat.cast_sum,Finset.sum_div]
    _ ≤ ∑ pa ∈ S,
          (2*hiPwEnv X (hiPwPaiInd pa) +
            1/(X:ℝ)) := hterm
    _ = 2*(∑ pa ∈ S,
          hiPwEnv X (hiPwPaiInd pa)) +
          (S.card:ℝ)/(X:ℝ) := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ 2*(∑' i:HiPwInd,hiPwEnv X i) +
          (S.card:ℝ)/(X:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hfinite
        (show (0:ℝ) ≤ 2 by norm_num)) le_rfl
    _ = _ := by simp [S]
lemma nHiPwWCntLeMaj
    (X:ℕ) (hX:0 < X) :
    Erdos730.RangeAssembly.nHiPwWCnt X ≤
      4*(2*(∑' i:HiPwInd,hiPwEnv X i) +
        ((hiPPwPai (hiPwBrHei*X)).card:ℝ) /
          (X:ℝ)) := by
  have hcardNat := lcHiPwWsCdLeKey X
  rw [hiPwKeyCd] at hcardNat
  have hcardReal:((lcHiPwWsUT X).card:ℝ) ≤
      ((∑ L:Branch,
        ∑ pa ∈ hiPPwPai (hiPwBrHei*X),
          (lcHiPwFib X L pa.1 pa.2).card:ℕ):ℝ) := by
    exact_mod_cast hcardNat
  unfold Erdos730.RangeAssembly.nHiPwWCnt
  calc
    ((lcHiPwWsUT X).card:ℝ)/(X:ℝ) ≤
        ((∑ L:Branch,
          ∑ pa ∈ hiPPwPai (hiPwBrHei*X),
            (lcHiPwFib X L pa.1 pa.2).card:ℕ):ℝ) /
          (X:ℝ) :=
      div_le_div_of_nonneg_right hcardReal (by positivity)
    _ = ∑ L:Branch,
        (((∑ pa ∈ hiPPwPai (hiPwBrHei*X),
          (lcHiPwFib X L pa.1 pa.2).card:ℕ):ℝ) /
            (X:ℝ)) := by
      simp only [Nat.cast_sum,Finset.sum_div]
    _ ≤ ∑ _L:Branch,
        (2*(∑' i:HiPwInd,hiPwEnv X i) +
          ((hiPPwPai (hiPwBrHei*X)).card:ℝ) /
            (X:ℝ)) := by
      apply Finset.sum_le_sum
      intro L _hL
      exact brHiPwFibSumNLe X hX L
    _ = 4*(2*(∑' i:HiPwInd,hiPwEnv X i) +
        ((hiPPwPai (hiPwBrHei*X)).card:ℝ) /
          (X:ℝ)) := by
      have hcard:Fintype.card Branch = 4 := by decide
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard]
      norm_num
lemma limNHiPwWCnt0 :
    Tendsto Erdos730.RangeAssembly.nHiPwWCnt
      atTop (nhds 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall
      Erdos730.RangeAssembly.nHiPwWCntNn
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
    exact nHiPwWCntLeMaj X hX
  · have hgeo := limTsuHiPwEnv0.const_mul 2
    have hsum := hgeo.add limHiPPwPaiScaCdDiv
    simpa only [mul_zero,zero_add] using hsum.const_mul 4
end Erdos730.HigherPowerEvents
end

-- FixedDepthFourier
section
namespace Erdos730
namespace FixedDepthFourier
open scoped ZMod
open Finset AddChar
noncomputable section
def finInd {α:Type*} [DecidableEq α] (A:Finset α) (x:α):ℂ :=
  if x ∈ A then 1 else 0
@[simp] lemma finIndAppMem
    {α:Type*} [DecidableEq α] {A:Finset α} {x:α} (hx:x ∈ A) :
    finInd A x = 1 := by
  simp [finInd,hx]
@[simp] lemma finIndAppNotMem
    {α:Type*} [DecidableEq α] {A:Finset α} {x:α} (hx:x ∉ A) :
    finInd A x = 0 := by
  simp [finInd,hx]
lemma sumFinIndEqCd
    {α:Type*} [Fintype α] [DecidableEq α] (A:Finset α) :
    ∑ x:α,finInd A x = (A.card:ℂ) := by
  simp [finInd]
lemma finFtInvAt
    {Q:ℕ} [NeZero Q] (Φ:ZMod Q → ℂ) (x:ZMod Q) :
    Φ x = (Q:ℂ)⁻¹ *
      ∑ h:ZMod Q,ZMod.stdAddChar (h*x)*ZMod.dft Φ h := by
  have hinv := congrFun (ZMod.dft.symm_apply_apply Φ) x
  rw [ZMod.invDFT_apply] at hinv
  simpa [smul_eq_mul,mul_comm] using hinv.symm
def ivPhaSum {Q:ℕ} [NeZero Q]
    (N:ℕ) (F:ℕ → ZMod Q) (h:ZMod Q):ℂ :=
  ∑ t ∈ Finset.range N,ZMod.stdAddChar (h*F t)
def ivHitCnt {Q:ℕ} [NeZero Q]
    (N:ℕ) (F:ℕ → ZMod Q) (A:Finset (ZMod Q)):ℕ :=
  ((Finset.range N).filter fun t => F t ∈ A).card
lemma ivHitCntFtIde
    {Q:ℕ} [NeZero Q]
    (N:ℕ) (F:ℕ → ZMod Q) (A:Finset (ZMod Q)) :
    (ivHitCnt N F A:ℂ) =
      (Q:ℂ)⁻¹*∑ h:ZMod Q,
        ZMod.dft (finInd A) h*ivPhaSum N F h := by
  have hcount :
      (ivHitCnt N F A:ℂ) =
        ∑ t ∈ Finset.range N,finInd A (F t) := by
    simp only [ivHitCnt,Finset.sum_boole,finInd]
  rw [hcount]
  simp_rw [finFtInvAt (finInd A)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext h
  simp only [ivPhaSum]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _ht
  ring
def finPhaSum {Q:ℕ} [NeZero Q]
    (B:Finset (ZMod Q)) (s:ZMod Q):ℂ :=
  ∑ x ∈ B,ZMod.stdAddChar (s*x)
def comTwi {Q:ℕ} [NeZero Q]
    (f:ZMod Q → ℂ) (s:ZMod Q):ℂ :=
  ∑ z:ZMod Q,ZMod.stdAddChar (s*z)*f z
lemma finComIde
    {Q:ℕ} [NeZero Q] (f:ZMod Q → ℂ) (B:Finset (ZMod Q)) :
    (∑ x ∈ B,f x) =
      (Q:ℂ)⁻¹*∑ s:ZMod Q,
        comTwi f s*finPhaSum B (-s) := by
  calc
    (∑ x ∈ B,f x) =
        ∑ x ∈ B,(Q:ℂ)⁻¹ *
          ∑ h:ZMod Q,
            ZMod.stdAddChar (h*x)*ZMod.dft f h := by
      apply Finset.sum_congr rfl
      intro x _hx
      exact finFtInvAt f x
    _ = (Q:ℂ)⁻¹*∑ h:ZMod Q,
          ZMod.dft f h*finPhaSum B h := by
      simp only [finPhaSum,Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext h
      apply Finset.sum_congr rfl
      intro x _hx
      ring
    _ = (Q:ℂ)⁻¹*∑ s:ZMod Q,
          comTwi f s*finPhaSum B (-s) := by
      congr 1
      exact Fintype.sum_equiv (Equiv.neg (ZMod Q))
        (fun h:ZMod Q ↦ ZMod.dft f h*finPhaSum B h)
        (fun s:ZMod Q ↦ comTwi f s*finPhaSum B (-s))
        (fun h ↦ by
          simp only [Equiv.neg_apply,neg_neg]
          congr 1
          simp only [comTwi,ZMod.dft_apply,smul_eq_mul]
          apply Finset.sum_congr rfl
          intro z _hz
          congr 2
          ring)
@[simp] lemma ivPhaSum0
    {Q:ℕ} [NeZero Q] (N:ℕ) (F:ℕ → ZMod Q) :
    ivPhaSum N F 0 = N := by
  simp [ivPhaSum]
lemma ivHitCntDisIde
    {Q:ℕ} [NeZero Q]
    (N:ℕ) (F:ℕ → ZMod Q) (A:Finset (ZMod Q)) :
    (ivHitCnt N F A:ℂ)-(A.card:ℂ)*N/Q =
      (Q:ℂ)⁻¹*∑ h ∈ (Finset.univ.erase (0:ZMod Q)),
        ZMod.dft (finInd A) h*ivPhaSum N F h := by
  rw [ivHitCntFtIde]
  rw [← Finset.add_sum_erase Finset.univ
    (fun h:ZMod Q ↦
      ZMod.dft (finInd A) h*ivPhaSum N F h)
    (Finset.mem_univ (0:ZMod Q))]
  rw [ZMod.dft_apply_zero,sumFinIndEqCd,ivPhaSum0]
  simp only [div_eq_mul_inv]
  ring
lemma ivHitCntDisLe
    {Q:ℕ} [NeZero Q]
    (N:ℕ) (F:ℕ → ZMod Q) (A:Finset (ZMod Q)) :
    ‖(ivHitCnt N F A:ℂ)-(A.card:ℂ)*N/Q‖ ≤
      (Q:ℝ)⁻¹*∑ h ∈ (Finset.univ.erase (0:ZMod Q)),
        ‖ZMod.dft (finInd A) h‖*‖ivPhaSum N F h‖ := by
  rw [ivHitCntDisIde,norm_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg Q))
  calc
    ‖∑ h ∈ (Finset.univ.erase (0:ZMod Q)),
        ZMod.dft (finInd A) h*ivPhaSum N F h‖ ≤
      ∑ h ∈ (Finset.univ.erase (0:ZMod Q)),
        ‖ZMod.dft (finInd A) h*ivPhaSum N F h‖ := by
          exact norm_sum_le _ _
    _ = ∑ h ∈ (Finset.univ.erase (0:ZMod Q)),
        ‖ZMod.dft (finInd A) h‖*‖ivPhaSum N F h‖ := by
          apply Finset.sum_congr rfl
          intro h _hh
          rw [norm_mul]
lemma sumRanZmoEqSum
    {Q:ℕ} [NeZero Q] {M:Type*} [AddCommMonoid M] (g:ZMod Q → M) :
    (∑ n ∈ Finset.range Q,g n) = ∑ z:ZMod Q,g z := by
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ Q =>
      rw [← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_equiv (ZMod.finEquiv (Q+1))
        (fun i:Fin (Q+1) ↦ g ((i:ℕ):ZMod (Q+1))) g
        (fun i ↦
          congrArg g <| ZMod.natCast_zmod_val ((ZMod.finEquiv (Q+1)) i))
lemma sumRanZmoBlo
    {Q:ℕ} [NeZero Q] (g:ZMod Q → ℂ) (K:ℕ) :
    (∑ n ∈ Finset.range (Q*K),g n) = K • ∑ z:ZMod Q,g z := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih]
      have hblock :
          (∑ x ∈ Finset.range Q,
              g ((Q*K+x:ℕ):ZMod Q)) =
            ∑ x ∈ Finset.range Q,g x := by
        apply Finset.sum_congr rfl
        intro x _hx
        congr 1
        simp
      rw [hblock,sumRanZmoEqSum]
      exact (succ_nsmul (∑ z:ZMod Q,g z) K).symm
lemma comSumEq0OfCShi
    {R:Type*} [AddCommGroup R] [Fintype R]
    (ψ:AddChar R ℂ) (f:R → R) (d c:R)
    (hshift:∀ z,f (d+z) = f z+c)
    (hc:ψ c ≠ 1) :
    ∑ z:R,ψ (f z) = 0 := by
  have hperm :
      (∑ z:R,ψ (f (d+z))) = ∑ z:R,ψ (f z) :=
    Fintype.sum_equiv (Equiv.addLeft d) _ _ fun _ => rfl
  simp_rw [hshift,map_add_eq_mul] at hperm
  have hmul:ψ c*(∑ z:R,ψ (f z)) = ∑ z:R,ψ (f z) := by
    rw [Finset.mul_sum]
    simpa [mul_comm] using hperm
  exact eq_zero_of_mul_eq_self_left hc hmul
def quaPha {R:Type*} [CommRing R]
    (A B C z:R):R := A*z^2+B*z+C
lemma quaPhaShiOfMulEq0
    {R:Type*} [CommRing R] (A B C d z:R) (hAd:A*d = 0) :
    quaPha A B C (d+z) =
      quaPha A B C z+B*d := by
  simp only [quaPha]
  linear_combination (d+2*z)*hAd
lemma pPowShiMulEq0
    {p m:ℕ} [NeZero (p^m)] (hm:1 ≤ m) :
    (p:ZMod (p^m))*(p^(m-1):ZMod (p^m)) = 0 := by
  rw [← Nat.cast_pow,← Nat.cast_mul]
  have heq:p*p^(m-1) = p^m := by
    calc
      p*p^(m-1) = p^(m-1)*p := by ac_rfl
      _ = p^((m-1)+1) := (pow_succ p (m-1)).symm
      _ = p^m := by congr 1 <;> omega
  rw [heq,ZMod.natCast_self]
lemma pPowTopLayNe0
    {p m b:ℕ} [NeZero (p^m)]
    (hp:p.Prime) (hm:1 ≤ m) (hb:¬p ∣ b) :
    (b:ZMod (p^m))*(p^(m-1):ZMod (p^m)) ≠ 0 := by
  rw [← Nat.cast_pow,← Nat.cast_mul]
  intro hz
  have hdiv:p^m ∣ b*p^(m-1) :=
    (ZMod.natCast_eq_zero_iff (b*p^(m-1)) (p^m)).mp hz
  apply hb
  have hpow:0 < p^(m-1) := pow_pos hp.pos _
  have hm':m = (m-1)+1 := by omega
  have hbase:p^m = p^(m-1)*p := by
    conv_lhs => rw [hm',pow_succ]
  have hrhs:b*p^(m-1) = p^(m-1)*b := by ac_rfl
  rw [hbase,hrhs] at hdiv
  exact (Nat.mul_dvd_mul_iff_left hpow).mp hdiv
def pPowKerMap
    {p m:ℕ} [NeZero (p^m)] (hm:1 ≤ m) (j:Fin p) :
    {z:ZMod (p^m) // (p:ZMod (p^m))*z = 0} := by
  refine ⟨((j.val*p^(m-1):ℕ):ZMod (p^m)),?_⟩
  rw [Nat.cast_mul]
  calc
    (p:ZMod (p^m)) *
        ((j.val:ZMod (p^m)) *
          ((p^(m-1):ℕ):ZMod (p^m))) =
      (j.val:ZMod (p^m)) *
        ((p:ZMod (p^m)) *
          ((p^(m-1):ℕ):ZMod (p^m))) := by ring
    _ = 0 := by
      rw [Nat.cast_pow,pPowShiMulEq0 hm,mul_zero]
lemma cdPPowMulKer
    {p m:ℕ} [NeZero (p^m)] (hp:p.Prime) (hm:1 ≤ m) :
    Fintype.card {z:ZMod (p^m) // (p:ZMod (p^m))*z = 0} = p := by
  let d := p^(m-1)
  have hd:0 < d := pow_pos hp.pos _
  have hq:p^m = p*d := by
    dsimp [d]
    calc
      p^m = p^((m-1)+1) := by congr 1 <;> omega
      _ = p^(m-1)*p := pow_succ p (m-1)
      _ = p*p^(m-1) := by ac_rfl
  have hinj:Function.Injective (pPowKerMap (p := p) (m := m) hm) := by
    intro j k hjk
    apply Fin.ext
    have hval := congrArg (fun z ↦ z.1.val) hjk
    have hjlt:j.val*d < p^m := by
      rw [hq]
      exact Nat.mul_lt_mul_of_pos_right j.isLt hd
    have hklt:k.val*d < p^m := by
      rw [hq]
      exact Nat.mul_lt_mul_of_pos_right k.isLt hd
    have hmul:j.val*d = k.val*d := by
      simpa only [pPowKerMap,d,ZMod.val_natCast_of_lt hjlt,
        ZMod.val_natCast_of_lt hklt] using hval
    exact Nat.mul_right_cancel hd hmul
  have hsurj:Function.Surjective (pPowKerMap (p := p) (m := m) hm) := by
    intro z
    have hzcast :
        (((p*z.1.val:ℕ):ZMod (p^m))) = 0 := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val]
      exact z.2
    have hqdiv:p^m ∣ p*z.1.val :=
      (ZMod.natCast_eq_zero_iff (p*z.1.val) (p^m)).mp hzcast
    have hqdiv':p*d ∣ p*z.1.val := by
      rcases hqdiv with ⟨c,hc⟩
      refine ⟨c,?_⟩
      calc
        p*z.1.val = p^m*c := hc
        _ = (p*d)*c := by rw [hq]
    have hddiv:d ∣ z.1.val :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hqdiv'
    have hjlt:z.1.val/d < p := by
      rw [Nat.div_lt_iff_lt_mul hd]
      calc
        z.1.val < p^m := ZMod.val_lt z.1
        _ = p*d := hq
    let j:Fin p := ⟨z.1.val/d,hjlt⟩
    refine ⟨j,?_⟩
    apply Subtype.ext
    change (((j.val*p^(m-1):ℕ):ZMod (p^m))) = z.1
    have hjd:j.val*p^(m-1) = z.1.val := by
      dsimp [j,d] at *
      exact Nat.div_mul_cancel hddiv
    rw [hjd]
    exact ZMod.natCast_zmod_val z.1
  let e := Equiv.ofBijective (pPowKerMap (p := p) (m := m) hm) ⟨hinj,hsurj⟩
  simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
lemma comQuaSumEq0OfNotDvd
    {p m alpha b gamma:ℕ} [NeZero (p^m)]
    (hp:p.Prime) (hm:1 ≤ m) (hb:¬p ∣ b) :
    (∑ z:ZMod (p^m),
      ZMod.stdAddChar
        (quaPha ((p:ZMod (p^m))*(alpha:ZMod (p^m)))
          (b:ZMod (p^m)) (gamma:ZMod (p^m)) z)) = 0 := by
  let d:ZMod (p^m) := (p^(m-1):ℕ)
  let c:ZMod (p^m) := (b:ZMod (p^m))*d
  have hpd:(p:ZMod (p^m))*d = 0 := by
    simpa [d] using pPowShiMulEq0 (p := p) (m := m) hm
  have hAd :
      ((p:ZMod (p^m))*(alpha:ZMod (p^m)))*d = 0 := by
    calc
      ((p:ZMod (p^m))*(alpha:ZMod (p^m)))*d =
          (alpha:ZMod (p^m))*((p:ZMod (p^m))*d) := by ring
      _ = 0 := by rw [hpd,mul_zero]
  have hc0:c ≠ 0 := by
    simpa [c,d] using
      pPowTopLayNe0 (p := p) (m := m) (b := b) hp hm hb
  have hchar:ZMod.stdAddChar c ≠ 1 := by
    intro hc
    exact hc0
      ((ZMod.isPrimitive_stdAddChar (p^m)).zmod_char_eq_one_iff
        (p^m) c |>.mp hc)
  apply comSumEq0OfCShi
    ZMod.stdAddChar
    (quaPha ((p:ZMod (p^m))*(alpha:ZMod (p^m)))
      (b:ZMod (p^m)) (gamma:ZMod (p^m))) d c
  · intro z
    simpa [add_comm,c] using
      quaPhaShiOfMulEq0
        ((p:ZMod (p^m))*(alpha:ZMod (p^m)))
          (b:ZMod (p^m)) (gamma:ZMod (p^m)) d z hAd
  · exact hchar
def fDQua {p m:ℕ}
    (α β γ t:ZMod (p^m)):ZMod (p^m) :=
  (p:ZMod (p^m))*α*t^2+β*t+γ
lemma fDQuaBij
    {p m:ℕ} (hp0:0 < p) {β:ZMod (p^m)} (hβ:IsUnit β)
    (α γ:ZMod (p^m)) :
    Function.Bijective (fDQua α β γ) := by
  have hfun:fDQua α β γ =
      padBrMap (p:ZMod (p^m)) α 0 β γ := by
    funext t
    simp [fDQua,padBrMap]
  rw [hfun]
  exact padBrMapBij (p := p) (j := m) hp0 hβ α 0 γ
lemma comFDQuaSumEq0
    {p m:ℕ} [NeZero (p^m)] (hp0:0 < p)
    {β:ZMod (p^m)} (hβ:IsUnit β)
    (α γ u:ZMod (p^m)) (hu:u ≠ 0) :
    (∑ z:ZMod (p^m),
      ZMod.stdAddChar (u*fDQua α β γ z)) = 0 := by
  have hperm :
      (∑ z:ZMod (p^m),
          ZMod.stdAddChar (u*fDQua α β γ z)) =
        ∑ y:ZMod (p^m),ZMod.stdAddChar (u*y) :=
    Fintype.sum_bijective (fDQua α β γ)
      (fDQuaBij hp0 hβ α γ)
      (fun z ↦ ZMod.stdAddChar (u*fDQua α β γ z))
      (fun y ↦ ZMod.stdAddChar (u*y)) (fun _z ↦ rfl)
  rw [hperm]
  simpa [hu,mul_comm] using
    AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar (p^m))
lemma incFDQuaSumEq0OfLe
    {p m r:ℕ} [NeZero (p^m)] (hp0:0 < p) (hmr:m ≤ r)
    {β:ZMod (p^m)} (hβ:IsUnit β)
    (α γ u:ZMod (p^m)) (hu:u ≠ 0) :
    (∑ t ∈ Finset.range (p^r),
      ZMod.stdAddChar
        (u*fDQua α β γ (t:ZMod (p^m)))) = 0 := by
  have hpow:p^r = p^m*p^(r-m) := by
    rw [← pow_add,Nat.add_sub_of_le hmr]
  rw [hpow]
  calc
    (∑ t ∈ Finset.range (p^m*p^(r-m)),
      ZMod.stdAddChar
        (u*fDQua α β γ (t:ZMod (p^m)))) =
        p^(r-m) • ∑ z:ZMod (p^m),
          ZMod.stdAddChar (u*fDQua α β γ z) := by
      exact sumRanZmoBlo
        (fun z:ZMod (p^m) ↦
          ZMod.stdAddChar (u*fDQua α β γ z)) _
    _ = 0 := by
      rw [comFDQuaSumEq0 hp0 hβ α γ u hu,nsmul_zero]
lemma pPowDegQuaGauSumNorSq
    {p m:ℕ} [NeZero (p^m)] (hp:p.Prime) (hm:1 ≤ m)
    (α b c:ZMod (p^m)) (h2α:IsUnit ((2:ZMod (p^m))*α)) :
    Complex.normSq
      (∑ x:ZMod (p^m),
        ZMod.stdAddChar
          (quaPha ((p:ZMod (p^m))*α)
            ((p:ZMod (p^m))*b) c x)) =
      ((p^(m+1):ℕ):ℝ) := by
  let A:ZMod (p^m) := (p:ZMod (p^m))*α
  let B:ZMod (p^m) := (p:ZMod (p^m))*b
  let G:ℂ := ∑ x:ZMod (p^m),
    ZMod.stdAddChar (quaPha A B c x)
  have hkernel (h:ZMod (p^m)) :
      ((2:ZMod (p^m))*A)*h = 0 ↔
        (p:ZMod (p^m))*h = 0 := by
    have hrewrite:((2:ZMod (p^m))*A)*h =
        ((2:ZMod (p^m))*α)*((p:ZMod (p^m))*h) := by
      dsimp only [A]
      ring
    rw [hrewrite]
    constructor
    · intro hh
      apply h2α.mul_left_cancel
      simpa using hh
    · intro hh
      rw [hh,mul_zero]
  have hphasezero (h:ZMod (p^m))
      (hh:(p:ZMod (p^m))*h = 0) :
      A*h^2+B*h = 0 := by
    dsimp only [A,B]
    calc
      ((p:ZMod (p^m))*α)*h^2 +
          ((p:ZMod (p^m))*b)*h =
        α*h*((p:ZMod (p^m))*h) +
          b*((p:ZMod (p^m))*h) := by ring
      _ = 0 := by rw [hh]; simp
  have hshift (x:ZMod (p^m)) :
      (∑ y:ZMod (p^m),
          ZMod.stdAddChar
            (-quaPha A B c x+quaPha A B c y)) =
        ∑ h:ZMod (p^m),
          ZMod.stdAddChar
            (quaPha A B c (x+h)-quaPha A B c x) := by
    exact (Fintype.sum_equiv (Equiv.addLeft x)
      (fun h:ZMod (p^m) ↦
        ZMod.stdAddChar
          (quaPha A B c (x+h)-quaPha A B c x))
      (fun y:ZMod (p^m) ↦
        ZMod.stdAddChar
          (-quaPha A B c x+quaPha A B c y))
      (fun h ↦ by
        change ZMod.stdAddChar
            (quaPha A B c (x+h)-quaPha A B c x) =
          ZMod.stdAddChar
            (-quaPha A B c x+quaPha A B c (x+h))
        congr 1
        ring)).symm
  have hsum :
      (∑ h:ZMod (p^m),
          ZMod.stdAddChar (A*h^2+B*h) *
            ((if (p:ZMod (p^m))*h = 0 then p^m else 0:ℕ):ℂ)) =
        ((p^(m+1):ℕ):ℂ) := by
    calc
      (∑ h:ZMod (p^m),
          ZMod.stdAddChar (A*h^2+B*h) *
            ((if (p:ZMod (p^m))*h = 0 then p^m else 0:ℕ):ℂ)) =
        ∑ h:ZMod (p^m),
          if (p:ZMod (p^m))*h = 0 then
            (((p^m:ℕ):ℂ)) else 0 := by
            apply Finset.sum_congr rfl
            intro h _hh
            by_cases hz:(p:ZMod (p^m))*h = 0
            · simp [hz,hphasezero h hz]
            · simp [hz]
      _ = (Fintype.card
            {h:ZMod (p^m) // (p:ZMod (p^m))*h = 0}:ℂ) *
              ((p^m:ℕ):ℂ) := by
          rw [Fintype.card_subtype]
          simp [Finset.sum_ite]
      _ = ((p^(m+1):ℕ):ℂ) := by
          rw [cdPPowMulKer hp hm,pow_succ]
          push_cast
          ring
  have hcomplex:((Complex.normSq G:ℝ):ℂ) = (p^(m+1):ℕ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [G]
    rw [map_sum]
    simp_rw [← AddChar.map_neg_eq_conj]
    rw [Finset.sum_mul_sum]
    simp_rw [← AddChar.map_add_eq_mul]
    simp_rw [hshift]
    rw [Finset.sum_comm]
    simp_rw [quaPha]
    have hphase (h x:ZMod (p^m)) :
        A*(x+h)^2+B*(x+h)+c -
            (A*x^2+B*x+c) =
          (A*h^2+B*h) +
            x*(((2:ZMod (p^m))*A)*h) := by
      ring
    simp_rw [hphase,AddChar.map_add_eq_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (p^m))]
    simp_rw [hkernel]
    simpa only [ZMod.card,AddChar.map_add_eq_mul] using hsum
  dsimp only [G,A,B] at hcomplex
  exact_mod_cast hcomplex
lemma pPowDegQuaGauSumNor
    {p m:ℕ} [NeZero (p^m)] (hp:p.Prime) (hm:1 ≤ m)
    (α b c:ZMod (p^m)) (h2α:IsUnit ((2:ZMod (p^m))*α)) :
    ‖∑ x:ZMod (p^m),
      ZMod.stdAddChar
        (quaPha ((p:ZMod (p^m))*α)
          ((p:ZMod (p^m))*b) c x)‖ =
      Real.sqrt ((p^(m+1):ℕ):ℝ) := by
  have hsq :
      ‖∑ x:ZMod (p^m),
        ZMod.stdAddChar
          (quaPha ((p:ZMod (p^m))*α)
            ((p:ZMod (p^m))*b) c x)‖^2 =
        ((p^(m+1):ℕ):ℝ) := by
    rw [← Complex.normSq_eq_norm_sq,
      pPowDegQuaGauSumNorSq hp hm α b c h2α]
  have hsqrt :
      (Real.sqrt (((p^(m+1):ℕ):ℝ)))^2 =
        ((p^(m+1):ℕ):ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  nlinarith [norm_nonneg
    (∑ x:ZMod (p^m),
      ZMod.stdAddChar
        (quaPha ((p:ZMod (p^m))*α)
          ((p:ZMod (p^m))*b) c x)),
    Real.sqrt_nonneg (((p^(m+1):ℕ):ℝ))]
def geoPhaSum (z:ℂ) (N:ℕ):ℂ :=
  ∑ v ∈ Finset.range N,z^v
lemma norGeoPhaSumLeLen
    {z:ℂ} (hz:‖z‖ = 1) (N:ℕ) :
    ‖geoPhaSum z N‖ ≤ N := by
  calc
    ‖geoPhaSum z N‖ ≤ ∑ v ∈ Finset.range N,‖z^v‖ := by
      exact norm_sum_le _ _
    _ = ∑ _v ∈ Finset.range N,(1:ℝ) := by
      apply Finset.sum_congr rfl
      intro v _hv
      simp [norm_pow,hz]
    _ = N := by simp
lemma norGeoPhaSumLe2Div
    {z:ℂ} (hz:‖z‖ = 1) (hz1:z ≠ 1) (N:ℕ) :
    ‖geoPhaSum z N‖ ≤ 2/‖z-1‖ := by
  rw [geoPhaSum,geom_sum_eq hz1,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z^N-1‖ ≤ ‖z^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow,hz] <;> norm_num
lemma norConPwSumEq
    {z:ℂ} (hz:‖z‖ = 1) (M N:ℕ) :
    ‖∑ e ∈ Finset.Ico M (M+N),z^e‖ = ‖geoPhaSum z N‖ := by
  rw [Finset.sum_Ico_eq_sum_range]
  rw [show M+N-M = N by omega]
  simp only [pow_add,← Finset.mul_sum,geoPhaSum,
    norm_mul,norm_pow,hz,one_pow,one_mul]
lemma reaHarLayLe (N:ℕ) :
    (∑ k ∈ Finset.Icc 1 N,((k:ℝ)⁻¹)) ≤ 1+Real.log N := by
  calc
    (∑ k ∈ Finset.Icc 1 N,((k:ℝ)⁻¹)) =
        ((harmonic N:ℚ):ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
    _ ≤ 1+Real.log N := harmonic_le_one_add_log N
lemma sumIcoInvSubEq (p:ℕ) :
    (∑ j ∈ Finset.Ico 1 p,((((p-j:ℕ):ℝ))⁻¹)) =
      ∑ j ∈ Finset.Ico 1 p,((j:ℝ)⁻¹) := by
  simpa using
    (Finset.sum_Ico_reflect (fun j:ℕ ↦ ((j:ℝ)⁻¹)) 1
      (m := p) (n := p) (by omega))
lemma sumIcoInvLe1AddLog (p:ℕ) :
    (∑ j ∈ Finset.Ico 1 p,((j:ℝ)⁻¹)) ≤ 1+Real.log p := by
  calc
    (∑ j ∈ Finset.Ico 1 p,((j:ℝ)⁻¹)) ≤
        ∑ j ∈ Finset.Icc 1 p,((j:ℝ)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        simp only [Finset.mem_Ico,Finset.mem_Icc] at hj ⊢
        omega
      · intro j _hjIcc _hjIco
        positivity
    _ ≤ 1+Real.log p := reaHarLayLe p
def reaUniPha (x:ℝ):ℂ :=
  Complex.exp (Complex.I*(x:ℂ))
@[simp] lemma norReaUniPha (x:ℝ) :
    ‖reaUniPha x‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal x
lemma reaUniPhaChoLo
    (u v:ℝ) (hvu:v ≤ u) (hu0:0 ≤ u) (huhalf:u ≤ 1/2) :
    4*v ≤ ‖reaUniPha (2*Real.pi*u)-1‖ := by
  rw [reaUniPha,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*u/2 = Real.pi*u by ring]
  rw [Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  have hx0:0 ≤ Real.pi*u := mul_nonneg Real.pi_pos.le hu0
  have hxhalf:Real.pi*u ≤ Real.pi/2 := by
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin
    (x := Real.pi*u) (abs_le.2 ⟨by linarith,hxhalf⟩)
  rw [abs_of_nonneg hx0] at hsin
  field_simp [Real.pi_ne_zero] at hsin
  nlinarith [Real.pi_pos]
lemma reaUniPhaChoUp
    (u v:ℝ) (hvu:v ≤ 1-u)
    (huhalf:1/2 ≤ u) (hu1:u ≤ 1) :
    4*v ≤ ‖reaUniPha (2*Real.pi*u)-1‖ := by
  have hy0:0 ≤ 1-u := by linarith
  have hyhalf:1-u ≤ 1/2 := by linarith
  have hbase := reaUniPhaChoLo (1-u) v hvu hy0 hyhalf
  rw [reaUniPha,Complex.norm_exp_I_mul_ofReal_sub_one] at hbase ⊢
  rw [show 2*Real.pi*u/2 = Real.pi*u by ring]
  rw [show 2*Real.pi*(1-u)/2 =
      Real.pi-Real.pi*u by ring] at hbase
  rw [Real.sin_pi_sub] at hbase
  exact hbase
lemma norGeoPhaSumShiGriLo
    {p j:ℕ} (hp:0 < p) (hj:0 < j)
    (theta:ℝ) (htheta:0 ≤ theta)
    (hhalf:theta+(j:ℝ)/p ≤ 1/2) (N:ℕ) :
    ‖geoPhaSum
        (reaUniPha (2*Real.pi*(theta+(j:ℝ)/p))) N‖ ≤
      (p:ℝ)/(2*j) := by
  let z := reaUniPha (2*Real.pi*(theta+(j:ℝ)/p))
  have hchord:(4:ℝ)*((j:ℝ)/p) ≤ ‖z-1‖ := by
    exact reaUniPhaChoLo
      (theta+(j:ℝ)/p) ((j:ℝ)/p)
      (by linarith) (by positivity) hhalf
  have hchordpos:0 < ‖z-1‖ := by
    have:0 < (4:ℝ)*((j:ℝ)/p) := by positivity
    linarith
  have hz1:z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hchordpos)
  refine (norGeoPhaSumLe2Div
    (z := z) (by simp [z]) hz1 N).trans ?_
  have hpR:(0:ℝ) < p := by positivity
  have hjR:(0:ℝ) < 2*j := by positivity
  rw [div_le_div_iff₀ hchordpos hjR]
  have hchord':(4:ℝ)*j/p ≤ ‖z-1‖ := by
    convert hchord using 1 <;> ring
  have hmul := (div_le_iff₀ hpR).mp hchord'
  nlinarith
lemma norGeoPhaSumShiGriUp
    {p j:ℕ} (hp:0 < p) (hjp:j+1 < p)
    (theta:ℝ) (htheta:theta ≤ (1:ℝ)/p)
    (hhalf:1/2 ≤ theta+(j:ℝ)/p) (N:ℕ) :
    ‖geoPhaSum
        (reaUniPha (2*Real.pi*(theta+(j:ℝ)/p))) N‖ ≤
      (p:ℝ)/(2*((p-1-j:ℕ):ℝ)) := by
  let u:ℝ := theta+(j:ℝ)/p
  let v:ℝ := ((p-1-j:ℕ):ℝ)/p
  let z := reaUniPha (2*Real.pi*u)
  have hsubpos:0 < p-1-j := by omega
  have hvpos:0 < v := by
    dsimp [v]
    positivity
  have hvu:v ≤ 1-u := by
    dsimp [u,v]
    have hpR:(0:ℝ) < p := by positivity
    have hjcast:((p-1-j:ℕ):ℝ) = p-1-j := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      norm_num
    rw [hjcast]
    have htheta' := (le_div_iff₀ hpR).mp htheta
    field_simp [ne_of_gt hpR]
    nlinarith
  have hu1:u ≤ 1 := by
    dsimp [u]
    have hpR:(0:ℝ) < p := by positivity
    have hjcast:(j:ℝ)+1 ≤ p := by
      exact_mod_cast (show j+1 ≤ p by omega)
    have htheta' := (le_div_iff₀ hpR).mp htheta
    field_simp [ne_of_gt hpR]
    nlinarith
  have hchord:(4:ℝ)*v ≤ ‖z-1‖ := by
    exact reaUniPhaChoUp u v hvu hhalf hu1
  have hchordpos:0 < ‖z-1‖ := by
    have:0 < (4:ℝ)*v := by positivity
    linarith
  have hz1:z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hchordpos)
  refine (norGeoPhaSumLe2Div
    (z := z) (by simp [z]) hz1 N).trans ?_
  have hpR:(0:ℝ) < p := by positivity
  have hsubR:(0:ℝ) < 2*(p-1-j:ℕ) := by positivity
  rw [div_le_div_iff₀ hchordpos hsubR]
  have hchord':(4:ℝ)*(p-1-j:ℕ)/p ≤ ‖z-1‖ := by
    dsimp [v] at hchord
    convert hchord using 1 <;> ring
  have hmul := (div_le_iff₀ hpR).mp hchord'
  nlinarith
lemma norGeoPhaSumShiGriLeSym
    {p j:ℕ} (hp:0 < p) (hj:0 < j) (hjp:j+1 < p)
    (theta:ℝ) (htheta0:0 ≤ theta)
    (hthetap:theta ≤ (1:ℝ)/p) (N:ℕ) :
    ‖geoPhaSum
        (reaUniPha (2*Real.pi*(theta+(j:ℝ)/p))) N‖ ≤
      (p:ℝ)/2 *
        (((j:ℝ)⁻¹)+((((p-1-j:ℕ):ℝ))⁻¹)) := by
  rcases le_total (theta+(j:ℝ)/p) (1/2) with hhalf | hhalf
  · refine (norGeoPhaSumShiGriLo
      hp hj theta htheta0 hhalf N).trans ?_
    calc
      (p:ℝ)/(2*j) = (p:ℝ)/2*(j:ℝ)⁻¹ := by
        field_simp
      _ ≤ (p:ℝ)/2 *
          (((j:ℝ)⁻¹)+((((p-1-j:ℕ):ℝ))⁻¹)) := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · refine (norGeoPhaSumShiGriUp
      hp hjp theta hthetap hhalf N).trans ?_
    calc
      (p:ℝ)/(2*((p-1-j:ℕ):ℝ)) =
          (p:ℝ)/2*(((p-1-j:ℕ):ℝ))⁻¹ := by
        field_simp
      _ ≤ (p:ℝ)/2 *
          (((j:ℝ)⁻¹)+((((p-1-j:ℕ):ℝ))⁻¹)) := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)
lemma shiGriFreMasLe
    {p N:ℕ} (hp2:2 ≤ p) (hN:N ≤ p)
    (theta:ℝ) (htheta0:0 ≤ theta)
    (hthetap:theta ≤ (1:ℝ)/p) :
    (∑ j ∈ Finset.range p,
      ‖geoPhaSum
        (reaUniPha (2*Real.pi*(theta+(j:ℝ)/p))) N‖) ≤
      (p:ℝ)*(3+Real.log p) := by
  have hp:0 < p := by omega
  let f:ℕ → ℝ := fun j ↦
    ‖geoPhaSum
      (reaUniPha (2*Real.pi*(theta+(j:ℝ)/p))) N‖
  have hend (j:ℕ):f j ≤ (p:ℝ) := by
    refine (norGeoPhaSumLeLen
      (z := reaUniPha (2*Real.pi*(theta+(j:ℝ)/p)))
      (by simp) N).trans ?_
    exact_mod_cast hN
  have hsplit :
      (∑ j ∈ Finset.range p,f j) =
        f 0+(∑ j ∈ Finset.Ico 1 (p-1),f j)+f (p-1) := by
    rw [Finset.range_eq_Ico]
    calc
      ∑ j ∈ Finset.Ico 0 p,f j =
          (∑ j ∈ Finset.Ico 0 (p-1),f j) +
            ∑ j ∈ Finset.Ico (p-1) p,f j :=
        (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm
      _ = ((∑ j ∈ Finset.Ico 0 1,f j) +
            ∑ j ∈ Finset.Ico 1 (p-1),f j) +
            ∑ j ∈ Finset.Ico (p-1) p,f j := by
        congr 1
        exact (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm
      _ = f 0+(∑ j ∈ Finset.Ico 1 (p-1),f j)+f (p-1) := by
        have hp_succ:p = (p-1)+1 := by omega
        rw [hp_succ]
        norm_num
  have hreflect :
      (∑ j ∈ Finset.Ico 1 (p-1),
        ((((p-1-j:ℕ):ℝ))⁻¹)) =
        ∑ j ∈ Finset.Ico 1 (p-1),((j:ℝ)⁻¹) := by
    exact sumIcoInvSubEq (p-1)
  have hharmonic :
      (∑ j ∈ Finset.Ico 1 (p-1),((j:ℝ)⁻¹)) ≤
        1+Real.log p := by
    calc
      (∑ j ∈ Finset.Ico 1 (p-1),((j:ℝ)⁻¹)) ≤
          ∑ j ∈ Finset.Ico 1 p,((j:ℝ)⁻¹) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_Ico] at hj ⊢
          omega
        · intro j _hj _hj'
          positivity
      _ ≤ 1+Real.log p := sumIcoInvLe1AddLog p
  have hinterior :
      (∑ j ∈ Finset.Ico 1 (p-1),f j) ≤
        (p:ℝ)*(1+Real.log p) := by
    calc
      (∑ j ∈ Finset.Ico 1 (p-1),f j) ≤
          ∑ j ∈ Finset.Ico 1 (p-1),
            (p:ℝ)/2 *
              (((j:ℝ)⁻¹)+((((p-1-j:ℕ):ℝ))⁻¹)) := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_Ico] at hj
        exact norGeoPhaSumShiGriLeSym
          hp hj.1 (by omega) theta htheta0 hthetap N
      _ = (p:ℝ) *
          ∑ j ∈ Finset.Ico 1 (p-1),((j:ℝ)⁻¹) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib,hreflect]
        ring
      _ ≤ (p:ℝ)*(1+Real.log p) :=
        mul_le_mul_of_nonneg_left hharmonic (Nat.cast_nonneg p)
  rw [hsplit]
  calc
    f 0+(∑ j ∈ Finset.Ico 1 (p-1),f j)+f (p-1) ≤
        (p:ℝ)+(p:ℝ)*(1+Real.log p)+(p:ℝ) :=
      add_le_add (add_le_add (hend 0) hinterior) (hend (p-1))
    _ = (p:ℝ)*(3+Real.log p) := by ring
abbrev DgTup {d:ℕ} (E:Fin d → Finset ℕ) :=
  (i:Fin d) → ↑(E i)
def dgPha {d p:ℕ} [NeZero (p^d)]
    (E:Fin d → Finset ℕ) (h:ZMod (p^d))
    (i:Fin d) (e:↑(E i)):ZMod (p^d) :=
  -(h*(((e:ℕ)*p^(i:ℕ):ℕ):ZMod (p^d)))
def dgBoxFtCoe {d p:ℕ} [NeZero (p^d)]
    (E:Fin d → Finset ℕ) (h:ZMod (p^d)):ℂ :=
  ∑ x:DgTup E,
    ZMod.stdAddChar (∑ i:Fin d,dgPha E h i (x i))
def dgFtFac {d p:ℕ} [NeZero (p^d)]
    (E:Fin d → Finset ℕ) (h:ZMod (p^d)) (i:Fin d):ℂ :=
  ∑ e:↑(E i),ZMod.stdAddChar (dgPha E h i e)
lemma dgBoxFtCoeFac
    {d p:ℕ} [NeZero (p^d)]
    (E:Fin d → Finset ℕ) (h:ZMod (p^d)) :
    dgBoxFtCoe E h = ∏ i:Fin d,dgFtFac E h i := by
  simp only [dgBoxFtCoe,dgFtFac]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _hx
  have hmap (s:Finset (Fin d)) :
      ZMod.stdAddChar (∑ i ∈ s,dgPha E h i (x i)) =
        ∏ i ∈ s,ZMod.stdAddChar (dgPha E h i (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi,Finset.prod_insert hi,
          AddChar.map_add_eq_mul,ih]
  simpa only [Finset.sum_filter,Finset.mem_univ,↓reduceIte,
    Finset.prod_filter] using hmap Finset.univ
lemma stdAddChaPSca {p d x:ℕ} [NeZero p] :
    ZMod.stdAddChar (((p*x:ℕ):ZMod (p^(d+1)))) =
      ZMod.stdAddChar ((x:ℕ):ZMod (p^d)) := by
  rw [show ((p*x:ℕ):ZMod (p^(d+1))) =
      ((p*x:ℤ):ZMod (p^(d+1))) by norm_num,
    show ((x:ℕ):ZMod (p^d)) = ((x:ℤ):ZMod (p^d)) by norm_num,
    ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [pow_succ]
  have hpC:(p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp [hpC]
lemma stdAddChaTlDg {p d a b e i:ℕ} [NeZero p] :
    ZMod.stdAddChar
        (-((((a+p^d*b)*e*p^(i+1):ℕ)) :
          ZMod (p^(d+1)))) =
      ZMod.stdAddChar
        (-(((a*e*p^i:ℕ)):ZMod (p^d))) := by
  have hnat :
      (a+p^d*b)*e*p^(i+1) =
        p*(a*e*p^i)+p^(d+1)*(b*e*p^i) := by
    rw [pow_succ p d,pow_succ p i]
    ring
  have hphase :
      ((((a+p^d*b)*e*p^(i+1):ℕ)) :
          ZMod (p^(d+1))) =
        ((p*(a*e*p^i):ℕ):ZMod (p^(d+1))) := by
    rw [hnat]
    push_cast
    have hpzero:(p:ZMod (p^(d+1)))^(d+1) = 0 := by
      rw [← Nat.cast_pow,ZMod.natCast_self]
    rw [hpzero,zero_mul,add_zero]
  rw [hphase,AddChar.map_neg_eq_conj,AddChar.map_neg_eq_conj,
    stdAddChaPSca]
def natDgFtFac (p:ℕ) [NeZero p] {d:ℕ}
    (E:Fin d → Finset ℕ) (h:ℕ) (i:Fin d):ℂ :=
  ∑ e:↑(E i),ZMod.stdAddChar
    (-(((h*(e:ℕ)*p^(i:ℕ):ℕ)):ZMod (p^d)))
def natDgBoxFtCoe (p:ℕ) [NeZero p] {d:ℕ}
    (E:Fin d → Finset ℕ) (h:ℕ):ℂ :=
  ∏ i:Fin d,natDgFtFac p E h i
lemma dgFtFacNatCasEq {d p:ℕ} [NeZero p]
    (E:Fin d → Finset ℕ) (h:ℕ) (i:Fin d) :
    dgFtFac E (h:ZMod (p^d)) i = natDgFtFac p E h i := by
  apply Finset.sum_congr rfl
  intro e _he
  congr 1
  simp only [dgPha]
  push_cast
  ring
lemma dgBoxFtCoeNatCasEq {d p:ℕ} [NeZero p]
    (E:Fin d → Finset ℕ) (h:ℕ) :
    dgBoxFtCoe E (h:ZMod (p^d)) = natDgBoxFtCoe p E h := by
  rw [dgBoxFtCoeFac]
  apply Finset.prod_congr rfl
  intro i _hi
  exact dgFtFacNatCasEq E h i
lemma norNatDgFtFacIv
    {d p:ℕ} [NeZero p] (E:Fin d → Finset ℕ)
    (h:ℕ) (i:Fin d) (M N:ℕ)
    (hE:E i = Finset.Ico M (M+N)) :
    ‖natDgFtFac p E h i‖ =
      ‖geoPhaSum
        (ZMod.stdAddChar
          (-(((h*p^(i:ℕ):ℕ)):ZMod (p^d)))) N‖ := by
  let z:ℂ := ZMod.stdAddChar
    (-(((h*p^(i:ℕ):ℕ)):ZMod (p^d)))
  have hterm (e:ℕ) :
      ZMod.stdAddChar
          (-(((h*e*p^(i:ℕ):ℕ)):ZMod (p^d))) =
        z^e := by
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    push_cast
    simp only [nsmul_eq_mul]
    ring
  rw [natDgFtFac,hE]
  rw [Finset.sum_coe_sort (Finset.Ico M (M+N))
    (fun e:ℕ ↦ ZMod.stdAddChar
      (-(((h*e*p^(i:ℕ):ℕ)):ZMod (p^d))))]
  simp_rw [hterm]
  exact norConPwSumEq
    (AddChar.norm_apply ZMod.stdAddChar
      (-(((h*p^(i:ℕ):ℕ)):ZMod (p^d)))) M N
lemma reaUniPhaNeg (x:ℝ) :
    reaUniPha (-x) = (starRingEnd ℂ) (reaUniPha x) := by
  rw [reaUniPha,reaUniPha,← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]
  push_cast
  ring
lemma stdAddChaNatCasAsReaUniPha
    {q h:ℕ} [NeZero q] :
    ZMod.stdAddChar (h:ZMod q) =
      reaUniPha (2*Real.pi*((h:ℝ)/q)) := by
  rw [show (h:ZMod q) = ((h:ℤ):ZMod q) by norm_num,
    ZMod.stdAddChar_coe]
  unfold reaUniPha
  congr 1
  push_cast
  ring
lemma stdAddChaNegNatCasAsReaUniPha
    {q h:ℕ} [NeZero q] :
    ZMod.stdAddChar (-(h:ZMod q)) =
      reaUniPha (-2*Real.pi*((h:ℝ)/q)) := by
  rw [AddChar.map_neg_eq_conj,stdAddChaNatCasAsReaUniPha]
  convert (reaUniPhaNeg (2*Real.pi*((h:ℝ)/q))).symm using 1 <;>
    ring
lemma norGeoPhaSumReaUniPhaNeg (x:ℝ) (N:ℕ) :
    ‖geoPhaSum (reaUniPha (-x)) N‖ =
      ‖geoPhaSum (reaUniPha x) N‖ := by
  have hconj :
      geoPhaSum (reaUniPha (-x)) N =
        (starRingEnd ℂ) (geoPhaSum (reaUniPha x) N) := by
    rw [reaUniPhaNeg]
    simp only [geoPhaSum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    exact (map_pow (starRingEnd ℂ) (reaUniPha x) v).symm
  rw [hconj,Complex.norm_conj]
lemma topDgFacBloMasLe
    {p d:ℕ} [NeZero p] (hp2:2 ≤ p)
    (E:Fin (d+1) → Finset ℕ) (a M N:ℕ) (ha:a < p^d)
    (hE:E ⟨0,Nat.succ_pos d⟩ = Finset.Ico M (M+N))
    (hN:N ≤ p) :
    (∑ b ∈ Finset.range p,
      ‖natDgFtFac p E (a+p^d*b) ⟨0,Nat.succ_pos d⟩‖) ≤
        (p:ℝ)*(3+Real.log p) := by
  have hp:0 < p := by omega
  let theta:ℝ := (a:ℝ)/p^(d+1)
  have htheta0:0 ≤ theta := by
    dsimp [theta]
    positivity
  have hthetap:theta ≤ (1:ℝ)/p := by
    dsimp [theta]
    have hpR:(0:ℝ) < p := by positivity
    have hpowR:(0:ℝ) < p^d := by positivity
    have haR:(a:ℝ) ≤ p^d := by exact_mod_cast ha.le
    rw [pow_succ]
    field_simp [ne_of_gt hpR,ne_of_gt hpowR]
    nlinarith
  have hfactor (b:ℕ) :
      ‖natDgFtFac p E (a+p^d*b) ⟨0,Nat.succ_pos d⟩‖ =
        ‖geoPhaSum
          (reaUniPha (2*Real.pi*(theta+(b:ℝ)/p))) N‖ := by
    rw [norNatDgFtFacIv E (a+p^d*b)
      ⟨0,Nat.succ_pos d⟩ M N hE]
    simp only [Fin.val_zero,pow_zero,mul_one,
      stdAddChaNegNatCasAsReaUniPha]
    calc
      ‖geoPhaSum
          (reaUniPha
            (-2*Real.pi*(((a+p^d*b:ℕ):ℝ) /
              ((p^(d+1):ℕ):ℝ)))) N‖ =
        ‖geoPhaSum
          (reaUniPha
            (2*Real.pi*(((a+p^d*b:ℕ):ℝ) /
              ((p^(d+1):ℕ):ℝ)))) N‖ := by
          convert norGeoPhaSumReaUniPhaNeg
            (2*Real.pi*(((a+p^d*b:ℕ):ℝ) /
              ((p^(d+1):ℕ):ℝ))) N using 1 <;>
            ring
      _ = ‖geoPhaSum
          (reaUniPha (2*Real.pi*(theta+(b:ℝ)/p))) N‖ := by
        congr 3
        dsimp [theta]
        push_cast
        rw [pow_succ]
        have hpR:(p:ℝ) ≠ 0 := by positivity
        have hpowR:(p:ℝ)^d ≠ 0 := pow_ne_zero _ hpR
        field_simp [hpR,hpowR]
  simp_rw [hfactor]
  exact shiGriFreMasLe hp2 hN theta htheta0 hthetap
lemma natDgFtFacSuc
    {p d a b:ℕ} [NeZero p] (E:Fin (d+1) → Finset ℕ)
    (i:Fin d) :
    natDgFtFac p E (a+p^d*b) i.succ =
      natDgFtFac p (fun k:Fin d ↦ E k.succ) a i := by
  apply Finset.sum_congr rfl
  intro e _he
  exact stdAddChaTlDg
lemma natDgBoxFtCoeSpl
    {p d a b:ℕ} [NeZero p] (E:Fin (d+1) → Finset ℕ) :
    natDgBoxFtCoe p E (a+p^d*b) =
      natDgFtFac p E (a+p^d*b) ⟨0,Nat.succ_pos d⟩ *
        natDgBoxFtCoe p (fun k:Fin d ↦ E k.succ) a := by
  rw [natDgBoxFtCoe,Fin.prod_univ_succ,natDgBoxFtCoe]
  congr 1
  apply Finset.prod_congr rfl
  intro i _hi
  exact natDgFtFacSuc E i
lemma sumRanMulBlo
    {M:Type*} [AddCommMonoid M] (A p:ℕ) (f:ℕ → M) :
    (∑ h ∈ Finset.range (A*p),f h) =
      ∑ a ∈ Finset.range A,∑ b ∈ Finset.range p,f (a+A*b) := by
  rw [mul_comm A p]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ h:Fin (p*A),f h) =
        ∑ ba:Fin p × Fin A,f ((finProdFinEquiv ba:Fin (p*A)):ℕ) := by
      exact (Fintype.sum_equiv finProdFinEquiv
        (fun ba:Fin p × Fin A ↦
          f ((finProdFinEquiv ba:Fin (p*A)):ℕ))
        (fun h:Fin (p*A) ↦ f h) (fun _ ↦ rfl)).symm
    _ = ∑ a:Fin A,∑ b:Fin p,f ((a:ℕ)+A*(b:ℕ)) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      rfl
def IsIvDgBox {d:ℕ} (p:ℕ) (E:Fin d → Finset ℕ):Prop :=
  ∀ i,∃ M N:ℕ,E i = Finset.Ico M (M+N) ∧ N ≤ p
lemma natDgBoxFtCoeL1Le
    {d p:ℕ} [NeZero p] (hp2:2 ≤ p)
    (E:Fin d → Finset ℕ) (hE:IsIvDgBox p E) :
    (∑ h ∈ Finset.range (p^d),‖natDgBoxFtCoe p E h‖) ≤
      (p:ℝ)^d*(3+Real.log p)^d := by
  induction d with
  | zero =>
      simp [natDgBoxFtCoe]
  | succ d ih =>
      let E':Fin d → Finset ℕ := fun i ↦ E i.succ
      have hE':IsIvDgBox p E' := by
        intro i
        exact hE i.succ
      rcases hE ⟨0,Nat.succ_pos d⟩ with ⟨M,N,hE0,hN⟩
      have hC:0 ≤ (p:ℝ)*(3+Real.log p) := by positivity
      have hblock (a:ℕ) (ha:a < p^d) :
          (∑ b ∈ Finset.range p,
            ‖natDgBoxFtCoe p E (a+p^d*b)‖) ≤
            (p:ℝ)*(3+Real.log p)*‖natDgBoxFtCoe p E' a‖ := by
        have htop := topDgFacBloMasLe hp2 E a M N ha hE0 hN
        calc
          (∑ b ∈ Finset.range p,
            ‖natDgBoxFtCoe p E (a+p^d*b)‖) =
              (∑ b ∈ Finset.range p,
                ‖natDgFtFac p E (a+p^d*b)
                  ⟨0,Nat.succ_pos d⟩‖)*‖natDgBoxFtCoe p E' a‖ := by
            simp_rw [natDgBoxFtCoeSpl,norm_mul]
            rw [Finset.sum_mul]
          _ ≤ ((p:ℝ)*(3+Real.log p))*‖natDgBoxFtCoe p E' a‖ :=
            mul_le_mul_of_nonneg_right htop (norm_nonneg _)
      rw [pow_succ,sumRanMulBlo]
      calc
        (∑ a ∈ Finset.range (p^d),
          ∑ b ∈ Finset.range p,
            ‖natDgBoxFtCoe p E (a+p^d*b)‖) ≤
            ∑ a ∈ Finset.range (p^d),
              ((p:ℝ)*(3+Real.log p))*‖natDgBoxFtCoe p E' a‖ := by
          apply Finset.sum_le_sum
          intro a ha
          exact hblock a (Finset.mem_range.mp ha)
        _ = ((p:ℝ)*(3+Real.log p)) *
            ∑ a ∈ Finset.range (p^d),‖natDgBoxFtCoe p E' a‖ := by
          rw [Finset.mul_sum]
        _ ≤ ((p:ℝ)*(3+Real.log p)) *
            ((p:ℝ)^d*(3+Real.log p)^d) :=
          mul_le_mul_of_nonneg_left (ih E' hE') hC
        _ = (p:ℝ)^(d+1)*(3+Real.log p)^(d+1) := by
          ring
lemma dgBoxFtCoeIvL1Le
    {d p:ℕ} [NeZero p] (hp2:2 ≤ p)
    (E:Fin d → Finset ℕ) (hE:IsIvDgBox p E) :
    (∑ h:ZMod (p^d),‖dgBoxFtCoe E h‖) ≤
      (p:ℝ)^d*(3+Real.log p)^d := by
  calc
    (∑ h:ZMod (p^d),‖dgBoxFtCoe E h‖) =
        ∑ h ∈ Finset.range (p^d),
          ‖dgBoxFtCoe E (h:ZMod (p^d))‖ :=
      (sumRanZmoEqSum
        (fun h:ZMod (p^d) ↦ ‖dgBoxFtCoe E h‖)).symm
    _ = ∑ h ∈ Finset.range (p^d),‖natDgBoxFtCoe p E h‖ := by
      apply Finset.sum_congr rfl
      intro h _hh
      rw [dgBoxFtCoeNatCasEq]
    _ ≤ (p:ℝ)^d*(3+Real.log p)^d :=
      natDgBoxFtCoeL1Le hp2 E hE
def resClaMap {p q s0:ℕ} [NeZero p] [NeZero q]
    (hs0:s0 < p) (j:Fin q) :
    {s:ZMod (p*q) // s.val % p = s0} := by
  have hnlt:s0+p*j.val < p*q := by
    have hp:0 < p := NeZero.pos p
    have hq:0 < q := NeZero.pos q
    calc
      s0+p*j.val < p+p*j.val := Nat.add_lt_add_right hs0 _
      _ = p*(j.val+1) := by ring
      _ ≤ p*q := Nat.mul_le_mul_left p (Nat.succ_le_of_lt j.isLt)
  refine ⟨((s0+p*j.val:ℕ):ZMod (p*q)),?_⟩
  rw [ZMod.val_natCast_of_lt hnlt,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hs0]
lemma resClaMapBij
    {p q s0:ℕ} [NeZero p] [NeZero q] (hs0:s0 < p) :
    Function.Bijective (resClaMap (p := p) (q := q) hs0) := by
  have hp:0 < p := NeZero.pos p
  have hq:0 < q := NeZero.pos q
  constructor
  · intro j k hjk
    apply Fin.ext
    have hval := congrArg (fun z ↦ z.1.val) hjk
    have hjlt:s0+p*j.val < p*q := by
      calc
        s0+p*j.val < p+p*j.val := Nat.add_lt_add_right hs0 _
        _ = p*(j.val+1) := by ring
        _ ≤ p*q := Nat.mul_le_mul_left p (Nat.succ_le_of_lt j.isLt)
    have hklt:s0+p*k.val < p*q := by
      calc
        s0+p*k.val < p+p*k.val := Nat.add_lt_add_right hs0 _
        _ = p*(k.val+1) := by ring
        _ ≤ p*q := Nat.mul_le_mul_left p (Nat.succ_le_of_lt k.isLt)
    simp only [resClaMap,ZMod.val_natCast_of_lt hjlt,
      ZMod.val_natCast_of_lt hklt] at hval
    have hmul:p*j.val = p*k.val := Nat.add_left_cancel hval
    exact Nat.mul_left_cancel hp hmul
  · intro s
    have hdivlt:s.1.val/p < q := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [mul_comm] using s.1.val_lt
    let j:Fin q := ⟨s.1.val/p,hdivlt⟩
    refine ⟨j,?_⟩
    apply Subtype.ext
    change (((s0+p*j.val:ℕ):ZMod (p*q))) = s.1
    have hn:s0+p*j.val = s.1.val := by
      dsimp [j]
      calc
        s0+p*(s.1.val/p) =
            s.1.val % p+p*(s.1.val/p) := by rw [s.2]
        _ = s.1.val := Nat.mod_add_div s.1.val p
    rw [hn]
    exact ZMod.natCast_zmod_val s.1
def resClaEqu {p q s0:ℕ} [NeZero p] [NeZero q]
    (hs0:s0 < p) :
    Fin q ≃ {s:ZMod (p*q) // s.val % p = s0} :=
  Equiv.ofBijective (resClaMap (p := p) (q := q) hs0)
    (resClaMapBij hs0)
lemma sumResClaEq
    {p q s0:ℕ} [NeZero p] [NeZero q] (hs0:s0 < p)
    (f:ZMod (p*q) → ℝ) :
    (∑ s:ZMod (p*q),if s.val % p = s0 then f s else 0) =
      ∑ j ∈ Finset.range q,f ((s0+p*j:ℕ):ZMod (p*q)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ s:ZMod (p*q),if s.val % p = s0 then f s else 0) =
        ∑ s:{s:ZMod (p*q) // s.val % p = s0},f s.1 := by
      rw [← Finset.sum_filter]
      simpa using
        (Finset.sum_subtype
          (Finset.univ.filter fun s:ZMod (p*q) ↦ s.val % p = s0)
          (fun s ↦ by simp) f)
    _ = ∑ j:Fin q,
        f ((resClaEqu hs0 j).1) := by
      exact Fintype.sum_equiv (resClaEqu hs0).symm
        (fun s:{s:ZMod (p*q) // s.val % p = s0} ↦ f s.1)
        (fun j:Fin q ↦ f ((resClaEqu hs0 j).1)) (fun s ↦ by simp)
    _ = ∑ j:Fin q,f ((s0+p*(j:ℕ):ℕ):ZMod (p*q)) := by
      apply Finset.sum_congr rfl
      intro j _hj
      rfl
lemma resClaGeoMasLe
    {p q s0 N:ℕ} [NeZero p] [NeZero q]
    (hq2:2 ≤ q) (hs0:s0 < p) (hN:N ≤ q) :
    (∑ s:ZMod (p*q),
      if s.val % p = s0 then
        ‖geoPhaSum (ZMod.stdAddChar (-s)) N‖ else 0) ≤
      (q:ℝ)*(3+Real.log q) := by
  have hp:0 < p := NeZero.pos p
  have hq:0 < q := NeZero.pos q
  let theta:ℝ := (s0:ℝ)/(p*q)
  have htheta0:0 ≤ theta := by
    dsimp [theta]
    positivity
  have hthetaq:theta ≤ (1:ℝ)/q := by
    dsimp [theta]
    have hpR:(0:ℝ) < p := by positivity
    have hqR:(0:ℝ) < q := by positivity
    have hs0R:(s0:ℝ) ≤ p := by exact_mod_cast hs0.le
    push_cast
    field_simp [ne_of_gt hpR,ne_of_gt hqR]
    nlinarith
  rw [sumResClaEq hs0]
  have hfactor (j:ℕ) :
      ‖geoPhaSum
          (ZMod.stdAddChar
            (-((s0+p*j:ℕ):ZMod (p*q)))) N‖ =
        ‖geoPhaSum
          (reaUniPha (2*Real.pi*(theta+(j:ℝ)/q))) N‖ := by
    rw [stdAddChaNegNatCasAsReaUniPha]
    calc
      ‖geoPhaSum
          (reaUniPha
            (-2*Real.pi*(((s0+p*j:ℕ):ℝ)/((p*q:ℕ):ℝ)))) N‖ =
          ‖geoPhaSum
            (reaUniPha
              (2*Real.pi*(((s0+p*j:ℕ):ℝ) /
                ((p*q:ℕ):ℝ)))) N‖ := by
        convert norGeoPhaSumReaUniPhaNeg
          (2*Real.pi*(((s0+p*j:ℕ):ℝ) /
            ((p*q:ℕ):ℝ))) N using 1 <;> ring
      _ = ‖geoPhaSum
          (reaUniPha (2*Real.pi*(theta+(j:ℝ)/q))) N‖ := by
        congr 3
        dsimp [theta]
        push_cast
        have hpR:(p:ℝ) ≠ 0 := by positivity
        have hqR:(q:ℝ) ≠ 0 := by positivity
        field_simp [hpR,hqR]
  simp_rw [hfactor]
  exact shiGriFreMasLe hq2 hN theta htheta0 hthetaq
lemma resClaGeoMasLeOfModEq
    {Q p q s0 N:ℕ} [NeZero Q] [NeZero p] [NeZero q]
    (hQ:Q = p*q) (hq2:2 ≤ q) (hs0:s0 < p) (hN:N ≤ q) :
    (∑ s:ZMod Q,
      if s.val % p = s0 then
        ‖geoPhaSum (ZMod.stdAddChar (-s)) N‖ else 0) ≤
      (q:ℝ)*(3+Real.log q) := by
  subst Q
  exact resClaGeoMasLe hq2 hs0 hN
lemma dvdAddIffModEqCom
    {p c n:ℕ} (hp:0 < p) (hc:¬p ∣ c) :
    p ∣ c+n ↔ n % p = p-c % p := by
  have hcp:c % p < p := Nat.mod_lt c hp
  have hnp:n % p < p := Nat.mod_lt n hp
  have hcmod:c % p ≠ 0 := by
    intro h
    exact hc (Nat.dvd_iff_mod_eq_zero.2 h)
  constructor
  · intro hdiv
    have hmod:(c % p+n % p) % p = 0 := by
      rw [← Nat.add_mod]
      exact Nat.dvd_iff_mod_eq_zero.1 hdiv
    have hsumdiv:p ∣ c % p+n % p :=
      Nat.dvd_iff_mod_eq_zero.2 hmod
    rcases hsumdiv with ⟨k,hk⟩
    have hsumpos:0 < c % p+n % p := by omega
    have hsumlt:c % p+n % p < 2*p := by omega
    have hk1:k = 1 := by nlinarith
    have hsumeq:c % p+n % p = p := by simpa [hk1] using hk
    omega
  · intro hn
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hn]
    have hcp_le:c % p ≤ p := hcp.le
    rw [Nat.add_sub_of_le hcp_le,Nat.mod_self]
def resIv {Q:ℕ} [NeZero Q] (N:ℕ):Finset (ZMod Q) :=
  (Finset.range N).image fun t:ℕ ↦ (t:ZMod Q)
lemma natCasInjOnRan
    {Q N:ℕ} [NeZero Q] (hN:N ≤ Q) :
    Set.InjOn (fun t:ℕ ↦ (t:ZMod Q)) (Finset.range N) := by
  intro a ha b hb hab
  have haQ:a < Q := (Finset.mem_range.mp ha).trans_le hN
  have hbQ:b < Q := (Finset.mem_range.mp hb).trans_le hN
  have hval := congrArg ZMod.val hab
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt haQ,
    Nat.mod_eq_of_lt hbQ] using hval
lemma sumResIv
    {Q N:ℕ} [NeZero Q] (hN:N ≤ Q) (f:ZMod Q → ℂ) :
    (∑ x ∈ resIv N,f x) =
      ∑ t ∈ Finset.range N,f (t:ZMod Q) := by
  rw [resIv,Finset.sum_image (natCasInjOnRan hN)]
lemma finPhaSumResIv
    {Q N:ℕ} [NeZero Q] (hN:N ≤ Q) (s:ZMod Q) :
    finPhaSum (resIv N) s =
      ivPhaSum N (fun t:ℕ ↦ (t:ZMod Q)) s := by
  rw [finPhaSum,sumResIv hN]
  rfl
lemma ivComIde
    {Q N:ℕ} [NeZero Q] (hN:N ≤ Q) (f:ZMod Q → ℂ) :
    (∑ t ∈ Finset.range N,f (t:ZMod Q)) =
      (Q:ℂ)⁻¹*∑ s:ZMod Q,
        comTwi f s *
          ivPhaSum N (fun t:ℕ ↦ (t:ZMod Q)) (-s) := by
  rw [← sumResIv hN]
  rw [finComIde]
  congr 1
  apply Finset.sum_congr rfl
  intro s _hs
  rw [finPhaSumResIv hN]
def fDPhaFun {p m:ℕ} [NeZero (p^m)]
    (alpha beta gamma u:ℕ) (z:ZMod (p^m)):ℂ :=
  ZMod.stdAddChar
    ((u:ZMod (p^m)) *
      fDQua (p := p) (m := m)
        (alpha:ZMod (p^m)) (beta:ZMod (p^m))
        (gamma:ZMod (p^m)) z)
lemma comTwiFDPhaFun
    {p m:ℕ} [NeZero (p^m)]
    (alpha beta gamma u:ℕ) (s:ZMod (p^m)) :
    comTwi (fDPhaFun alpha beta gamma u) s =
      ∑ z:ZMod (p^m),
        ZMod.stdAddChar
          (quaPha
            ((p:ZMod (p^m)) *
              ((u*alpha:ℕ):ZMod (p^m)))
            ((u*beta+s.val:ℕ):ZMod (p^m))
            ((u*gamma:ℕ):ZMod (p^m)) z) := by
  simp only [comTwi,fDPhaFun,← AddChar.map_add_eq_mul]
  apply Finset.sum_congr rfl
  intro z _hz
  congr 1
  have hs:((s.val:ℕ):ZMod (p^m)) = s :=
    ZMod.natCast_zmod_val s
  rw [Nat.cast_add,hs]
  simp only [fDQua,quaPha]
  push_cast
  ring
lemma comTwiFDPhaFunEq0OfNotDvd
    {p m alpha beta gamma u:ℕ} [NeZero (p^m)]
    (hp:p.Prime) (hm:1 ≤ m) (s:ZMod (p^m))
    (hs:¬p ∣ u*beta+s.val) :
    comTwi (fDPhaFun alpha beta gamma u) s = 0 := by
  rw [comTwiFDPhaFun]
  exact comQuaSumEq0OfNotDvd
    (p := p) (m := m) (alpha := u*alpha)
    (b := u*beta+s.val) (gamma := u*gamma) hp hm hs
lemma norComTwiFDPhaFunOfDvd
    {p m alpha beta gamma u:ℕ} [NeZero (p^m)]
    (hp:p.Prime) (hm:1 ≤ m) (hp2:p ≠ 2)
    (halpha:¬p ∣ alpha) (hu:¬p ∣ u)
    (s:ZMod (p^m)) (hs:p ∣ u*beta+s.val) :
    ‖comTwi (fDPhaFun alpha beta gamma u) s‖ =
      Real.sqrt ((p^(m+1):ℕ):ℝ) := by
  have h2:¬p ∣ 2 := by
    rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    exact hp2
  have hua:¬p ∣ u*alpha := by
    simpa only [hp.dvd_mul] using not_or_intro hu halpha
  have hunit2:IsUnit (2:ZMod (p^m)) :=
    natCasIsUniZmoPPow hp h2
  have hunitUA:IsUnit ((u*alpha:ℕ):ZMod (p^m)) :=
    natCasIsUniZmoPPow hp hua
  have h2ua :
      IsUnit ((2:ZMod (p^m)) *
        ((u*alpha:ℕ):ZMod (p^m))) := hunit2.mul hunitUA
  let b':ℕ := (u*beta+s.val)/p
  have hb:p*b' = u*beta+s.val := by
    exact Nat.mul_div_cancel' hs
  rw [comTwiFDPhaFun]
  convert pPowDegQuaGauSumNor hp hm
    (((u*alpha:ℕ):ZMod (p^m)))
    ((b':ℕ):ZMod (p^m))
    (((u*gamma:ℕ):ZMod (p^m))) h2ua using 1
  apply congrArg norm
  apply Finset.sum_congr rfl
  intro z _hz
  congr 2
  push_cast
  simpa only [Nat.cast_add,Nat.cast_mul] using
    congrArg (fun n:ℕ ↦ (n:ZMod (p^m))) hb.symm
lemma ivPhaSumNatEqGeo
    {Q N:ℕ} [NeZero Q] (s:ZMod Q) :
    ivPhaSum N (fun t:ℕ ↦ (t:ZMod Q)) s =
      geoPhaSum (ZMod.stdAddChar s) N := by
  simp only [ivPhaSum,geoPhaSum]
  apply Finset.sum_congr rfl
  intro t _ht
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simp only [nsmul_eq_mul]
  push_cast
  ring
lemma norFDIncSumLeCom
    {p m N alpha beta gamma u:ℕ} [NeZero (p^m)]
    (hp:p.Prime) (hm2:2 ≤ m) (hp2:p ≠ 2)
    (halpha:¬p ∣ alpha) (hbeta:¬p ∣ beta) (hu:¬p ∣ u)
    (hN:N ≤ p^(m-1)) :
    ‖∑ t ∈ Finset.range N,
      fDPhaFun (p := p) (m := m) alpha beta gamma u
        (t:ZMod (p^m))‖ ≤
      ((p^m:ℕ):ℝ)⁻¹ *
        Real.sqrt ((p^(m+1):ℕ):ℝ) *
          (((p^(m-1):ℕ):ℝ) *
            (3+Real.log (p^(m-1)))) := by
  letI:NeZero p := ⟨hp.ne_zero⟩
  let q:ℕ := p^(m-1)
  have hmq:1 ≤ m-1 := by omega
  have hq2:2 ≤ q := by
    calc
      2 ≤ p := hp.two_le
      _ = p^1 := by simp
      _ ≤ p^(m-1) := Nat.pow_le_pow_right hp.pos hmq
      _ = q := rfl
  letI:NeZero q := ⟨by omega⟩
  have hQ:p^m = p*q := by
    dsimp [q]
    calc
      p^m = p^((m-1)+1) := by congr 1 <;> omega
      _ = p^(m-1)*p := pow_succ p (m-1)
      _ = p*p^(m-1) := by ac_rfl
  have hNQ:N ≤ p^m := by
    refine hN.trans ?_
    rw [hQ]
    calc
      q = 1*q := by simp
      _ ≤ p*q := Nat.mul_le_mul_right q hp.one_le
  have hc:¬p ∣ u*beta := by
    simpa only [hp.dvd_mul] using not_or_intro hu hbeta
  let s0:ℕ := p-(u*beta) % p
  have hcmod:(u*beta) % p ≠ 0 := by
    intro h
    exact hc (Nat.dvd_iff_mod_eq_zero.2 h)
  have hcmodlt:(u*beta) % p < p := Nat.mod_lt _ hp.pos
  have hs0pos:0 < s0 := by omega
  have hs0lt:s0 < p := by omega
  have hmass :
      (∑ s:ZMod (p^m),
        if s.val % p = s0 then
          ‖geoPhaSum (ZMod.stdAddChar (-s)) N‖ else 0) ≤
        (q:ℝ)*(3+Real.log q) := by
    exact resClaGeoMasLeOfModEq
      hQ hq2 hs0lt hN
  rw [ivComIde hNQ]
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc
    ‖∑ s:ZMod (p^m),
        comTwi (fDPhaFun alpha beta gamma u) s *
          ivPhaSum N (fun t:ℕ ↦ (t:ZMod (p^m))) (-s)‖ ≤
        ∑ s:ZMod (p^m),
          ‖comTwi (fDPhaFun alpha beta gamma u) s *
            ivPhaSum N (fun t:ℕ ↦ (t:ZMod (p^m))) (-s)‖ :=
      norm_sum_le _ _
    _ = ∑ s:ZMod (p^m),
        if s.val % p = s0 then
          Real.sqrt ((p^(m+1):ℕ):ℝ) *
            ‖geoPhaSum (ZMod.stdAddChar (-s)) N‖ else 0 := by
      apply Finset.sum_congr rfl
      intro s _hs
      rw [ivPhaSumNatEqGeo]
      have hsupport:p ∣ u*beta+s.val ↔ s.val % p = s0 := by
        simpa [s0] using
          (dvdAddIffModEqCom (p := p) (c := u*beta)
            (n := s.val) hp.pos hc)
      by_cases hs:s.val % p = s0
      · have hdvd:p ∣ u*beta+s.val := hsupport.2 hs
        rw [if_pos hs,norm_mul,
          norComTwiFDPhaFunOfDvd
            hp (by omega) hp2 halpha hu s hdvd]
      · have hndvd:¬p ∣ u*beta+s.val := by
          exact fun h ↦ hs (hsupport.1 h)
        rw [if_neg hs,
          comTwiFDPhaFunEq0OfNotDvd
            hp (by omega) s hndvd,zero_mul,norm_zero]
    _ = Real.sqrt ((p^(m+1):ℕ):ℝ) *
        (∑ s:ZMod (p^m),
          if s.val % p = s0 then
            ‖geoPhaSum (ZMod.stdAddChar (-s)) N‖ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _hs
      by_cases hs:s.val % p = s0 <;> simp [hs]
    _ ≤ Real.sqrt ((p^(m+1):ℕ):ℝ) *
        ((q:ℝ)*(3+Real.log q)) :=
      mul_le_mul_of_nonneg_left hmass (Real.sqrt_nonneg _)
    _ = Real.sqrt ((p^(m+1):ℕ):ℝ) *
        (((p^(m-1):ℕ):ℝ) *
          (3+Real.log (p^(m-1)))) := by
      dsimp [q]
      simp only [Nat.cast_pow]
lemma pPwComPreEqSqr
    {p m:ℕ} (hp:0 < p) (hm:1 ≤ m) :
    ((p^m:ℕ):ℝ)⁻¹*Real.sqrt ((p^(m+1):ℕ):ℝ) *
        ((p^(m-1):ℕ):ℝ) =
      Real.sqrt ((p^(m-1):ℕ):ℝ) := by
  have hpR:(0:ℝ) < p := by positivity
  have hpowR:(0:ℝ) < (p:ℝ)^(m-1) := by positivity
  push_cast
  have hexp:m+1 = 2+(m-1) := by omega
  rw [hexp,pow_add]
  rw [Real.sqrt_mul (sq_nonneg (p:ℝ))]
  rw [show (p:ℝ)^2 = (p:ℝ)^2 by rfl,
    Real.sqrt_sq_eq_abs,abs_of_pos hpR]
  rw [show m = 1+(m-1) by omega,pow_add,pow_one]
  field_simp [ne_of_gt hpR,ne_of_gt hpowR]
  congr 1
  omega
lemma pPwLogFacLe
    {p m r:ℕ} (hp:0 < p) (hmr:m ≤ 2*r) :
    3+Real.log (p^(m-1)) ≤
      ((2*r+3:ℕ):ℝ)*(1+Real.log p) := by
  have hp1:(1:ℝ) ≤ p := by exact_mod_cast hp
  have hlog:0 ≤ Real.log (p:ℝ) := Real.log_nonneg hp1
  rw [Real.log_pow]
  have hmcast:((m-1:ℕ):ℝ) ≤ 2*r := by exact_mod_cast (by omega:m-1 ≤ 2*r)
  have hrcast:(0:ℝ) ≤ r := by positivity
  push_cast
  nlinarith
lemma pPwSqrFacLe
    {p m r:ℕ} (hp:0 < p) (hm:1 ≤ m) (hr:1 ≤ r)
    (hmr:m ≤ 2*r) :
    Real.sqrt ((p^(m-1):ℕ):ℝ) ≤
      Real.sqrt ((p^(2*r-1):ℕ):ℝ) := by
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.pow_le_pow_right hp (by omega:m-1 ≤ 2*r-1)
lemma norFDIncSumLeUni
    {p m r alpha beta gamma u:ℕ} [NeZero (p^m)]
    (hp:p.Prime) (hr:1 ≤ r) (hrm:r < m) (hmr:m ≤ 2*r)
    (hp2:p ≠ 2) (halpha:¬p ∣ alpha) (hbeta:¬p ∣ beta)
    (hu:¬p ∣ u) :
    ‖∑ t ∈ Finset.range (p^r),
      fDPhaFun (p := p) (m := m) alpha beta gamma u
        (t:ZMod (p^m))‖ ≤
      Real.sqrt ((p^(2*r-1):ℕ):ℝ) *
        (((2*r+3:ℕ):ℝ)*(1+Real.log p)) := by
  have hm2:2 ≤ m := by omega
  have hN:p^r ≤ p^(m-1) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  have hbase := norFDIncSumLeCom
    (p := p) (m := m) (N := p^r) (alpha := alpha) (beta := beta)
    (gamma := gamma) (u := u) hp hm2 hp2 halpha hbeta hu hN
  calc
    ‖∑ t ∈ Finset.range (p^r),
      fDPhaFun (p := p) (m := m) alpha beta gamma u
        (t:ZMod (p^m))‖ ≤
        ((p^m:ℕ):ℝ)⁻¹ *
          Real.sqrt ((p^(m+1):ℕ):ℝ) *
            (((p^(m-1):ℕ):ℝ) *
              (3+Real.log (p^(m-1)))) := hbase
    _ = Real.sqrt ((p^(m-1):ℕ):ℝ) *
        (3+Real.log (p^(m-1))) := by
      rw [show
        ((p^m:ℕ):ℝ)⁻¹ *
            Real.sqrt ((p^(m+1):ℕ):ℝ) *
              (((p^(m-1):ℕ):ℝ) *
                (3+Real.log (p^(m-1)))) =
          (((p^m:ℕ):ℝ)⁻¹ *
            Real.sqrt ((p^(m+1):ℕ):ℝ) *
              ((p^(m-1):ℕ):ℝ)) *
                (3+Real.log (p^(m-1))) by ring]
      rw [pPwComPreEqSqr hp.pos (by omega)]
    _ ≤ Real.sqrt ((p^(2*r-1):ℕ):ℝ) *
        (((2*r+3:ℕ):ℝ)*(1+Real.log p)) := by
      apply mul_le_mul
      · exact pPwSqrFacLe hp.pos (by omega) hr hmr
      · exact pPwLogFacLe hp.pos hmr
      · apply add_nonneg (by norm_num)
        apply Real.log_nonneg
        exact_mod_cast (Nat.one_le_pow (m-1) p hp.one_le)
      · exact Real.sqrt_nonneg _
lemma norFDIncSumShiLeUni
    {p m r alpha beta gamma u:ℕ} [NeZero (p^m)]
    (hp:p.Prime) (hr:1 ≤ r) (hrm:r < m) (hmr:m ≤ 2*r)
    (hp2:p ≠ 2) (halpha:¬p ∣ alpha) (hbeta:¬p ∣ beta)
    (hu:¬p ∣ u) (M:ℕ) :
    ‖∑ t ∈ Finset.range (p^r),
      fDPhaFun (p := p) (m := m) alpha beta gamma u
        ((M+t:ℕ):ZMod (p^m))‖ ≤
      Real.sqrt ((p^(2*r-1):ℕ):ℝ) *
        (((2*r+3:ℕ):ℝ)*(1+Real.log p)) := by
  let beta':ℕ := beta+2*p*alpha*M
  let gamma':ℕ := p*alpha*M^2+beta*M+gamma
  have hmultiple:p ∣ 2*p*alpha*M := by
    refine ⟨2*alpha*M,?_⟩
    ring
  have hbeta':¬p ∣ beta' := by
    intro h
    exact hbeta ((Nat.dvd_add_iff_left hmultiple).mpr h)
  have hphase (t:ℕ) :
      fDPhaFun (p := p) (m := m) alpha beta gamma u
          ((M+t:ℕ):ZMod (p^m)) =
        fDPhaFun (p := p) (m := m) alpha beta' gamma' u
          (t:ZMod (p^m)) := by
    simp only [fDPhaFun]
    congr 1
    simp only [fDQua]
    dsimp [beta',gamma']
    push_cast
    ring
  simp_rw [hphase]
  exact norFDIncSumLeUni
    hp hr hrm hmr hp2 halpha hbeta' hu
def fDQuaNat
    (p alpha beta gamma t:ℕ):ℕ :=
  p*alpha*t^2+beta*t+gamma
lemma fDPhaRedOfExpEq
    {p q v m alpha beta gamma u t:ℕ} [NeZero p]
    (hq:q = v+m) :
    ZMod.stdAddChar
        (((p^v*u:ℕ):ZMod (p^q)) *
          fDQua
            (alpha:ZMod (p^q))
            (beta:ZMod (p^q))
            (gamma:ZMod (p^q))
            (t:ZMod (p^q))) =
      fDPhaFun (p := p) (m := m)
        alpha beta gamma u (t:ZMod (p^m)) := by
  rw [show
      (((p^v*u:ℕ):ZMod (p^q)) *
        fDQua
          (alpha:ZMod (p^q))
          (beta:ZMod (p^q))
          (gamma:ZMod (p^q))
          (t:ZMod (p^q))) =
        ((p^v*(u*fDQuaNat p alpha beta gamma t):ℕ) :
          ZMod (p^q)) by
      simp only [fDQua,fDQuaNat]
      push_cast
      ring]
  rw [show
      fDPhaFun (p := p) (m := m)
          alpha beta gamma u (t:ZMod (p^m)) =
        ZMod.stdAddChar
          ((u*fDQuaNat p alpha beta gamma t:ℕ) :
            ZMod (p^m)) by
      simp only [fDPhaFun,fDQua,
        fDQuaNat]
      congr 1
      push_cast
      ring]
  rw [show
      ((p^v*(u*fDQuaNat p alpha beta gamma t):ℕ) :
          ZMod (p^q)) =
        ((p^v*(u*fDQuaNat p alpha beta gamma t):ℤ) :
          ZMod (p^q)) by norm_num,
    show
      ((u*fDQuaNat p alpha beta gamma t:ℕ):ZMod (p^m)) =
        ((u*fDQuaNat p alpha beta gamma t:ℤ):ZMod (p^m)) by
          norm_num,
    ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [hq,pow_add]
  have hpC:(p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp [pow_ne_zero _ hpC]
lemma norFDIvPhaSumLeUni
    {p r alpha beta gamma:ℕ} [NeZero p]
    (hp:p.Prime) (hr:1 ≤ r) (hp2:p ≠ 2)
    (halpha:¬p ∣ alpha) (hbeta:¬p ∣ beta)
    (M:ℕ) (h:ZMod (p^(2*r))) (hh:h ≠ 0) :
    ‖ivPhaSum (p^r)
        (fun t:ℕ ↦
          fDQua
            (alpha:ZMod (p^(2*r)))
            (beta:ZMod (p^(2*r)))
            (gamma:ZMod (p^(2*r)))
            ((M+t:ℕ):ZMod (p^(2*r)))) h‖ ≤
      Real.sqrt ((p^(2*r-1):ℕ):ℝ) *
        (((2*r+3:ℕ):ℝ)*(1+Real.log p)) := by
  have hn:h.val ≠ 0 := (ZMod.val_ne_zero h).2 hh
  rcases Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one with
    ⟨v,u,hu,hval⟩
  have hv:v < 2*r := by
    by_contra hnot
    have hvle:2*r ≤ v := Nat.le_of_not_gt hnot
    have hdvd:p^(2*r) ∣ h.val := by
      rw [hval]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hvle) u
    have hpos:0 < h.val := Nat.pos_of_ne_zero hn
    have hle:p^(2*r) ≤ h.val := Nat.le_of_dvd hpos hdvd
    exact (not_le_of_gt h.val_lt) hle
  let m:ℕ := 2*r-v
  have hm:1 ≤ m := by dsimp [m]; omega
  have hmle:m ≤ 2*r := by dsimp [m]; omega
  have hexp:2*r = v+m := by dsimp [m]; omega
  have hsum :
      ivPhaSum (p^r)
          (fun t:ℕ ↦
            fDQua
              (alpha:ZMod (p^(2*r)))
              (beta:ZMod (p^(2*r)))
              (gamma:ZMod (p^(2*r)))
              ((M+t:ℕ):ZMod (p^(2*r)))) h =
        ∑ t ∈ Finset.range (p^r),
          fDPhaFun (p := p) (m := m)
            alpha beta gamma u ((M+t:ℕ):ZMod (p^m)) := by
    simp only [ivPhaSum]
    apply Finset.sum_congr rfl
    intro t _ht
    rw [← ZMod.natCast_zmod_val h,hval]
    exact
      (fDPhaRedOfExpEq (p := p) (q := 2*r)
        (v := v) (m := m)
        (alpha := alpha) (beta := beta) (gamma := gamma) (u := u)
        (t := M+t) hexp)
  rw [hsum]
  by_cases hmr:m ≤ r
  · let beta':ℕ := beta+2*p*alpha*M
    let gamma':ℕ := p*alpha*M^2+beta*M+gamma
    have hmultiple:p ∣ 2*p*alpha*M := by
      refine ⟨2*alpha*M,?_⟩
      ring
    have hbeta':¬p ∣ beta' := by
      intro hdiv
      exact hbeta ((Nat.dvd_add_iff_left hmultiple).mpr hdiv)
    have hphase (t:ℕ) :
        fDPhaFun (p := p) (m := m) alpha beta gamma u
            ((M+t:ℕ):ZMod (p^m)) =
          fDPhaFun (p := p) (m := m) alpha beta' gamma' u
            (t:ZMod (p^m)) := by
      simp only [fDPhaFun]
      congr 1
      simp only [fDQua]
      dsimp [beta',gamma']
      push_cast
      ring
    simp_rw [hphase]
    have hbetaUnit:IsUnit (beta':ZMod (p^m)) :=
      natCasIsUniZmoPPow hp hbeta'
    have huNe:(u:ZMod (p^m)) ≠ 0 := by
      intro hzero
      have hpowdvd:p^m ∣ u :=
        (ZMod.natCast_eq_zero_iff u (p^m)).1 hzero
      exact hu (by
        simpa only [pow_one] using
          ((Nat.pow_dvd_pow p hm).trans hpowdvd))
    have hzero := incFDQuaSumEq0OfLe
      (p := p) (m := m) (r := r) hp.pos hmr hbetaUnit
      (alpha:ZMod (p^m)) (gamma':ZMod (p^m))
      (u:ZMod (p^m)) huNe
    have hzero' :
        (∑ t ∈ Finset.range (p^r),
          fDPhaFun (p := p) (m := m)
            alpha beta' gamma' u (t:ZMod (p^m))) = 0 := by
      simpa only [fDPhaFun] using hzero
    rw [hzero',norm_zero]
    positivity
  · exact norFDIncSumShiLeUni
      hp hr (Nat.lt_of_not_ge hmr) hmle hp2 halpha hbeta hu M
lemma fDIvHitCntDisLe
    {p r alpha beta gamma:ℕ} [NeZero p]
    (hp:p.Prime) (hr:1 ≤ r) (hp2:p ≠ 2)
    (halpha:¬p ∣ alpha) (hbeta:¬p ∣ beta)
    (M:ℕ) (A:Finset (ZMod (p^(2*r))))
    (hA :
      (∑ h:ZMod (p^(2*r)),
          ‖ZMod.dft (finInd A) h‖) ≤
        ((p^(2*r):ℕ):ℝ) *
          (3+Real.log p)^(2*r)) :
    ‖(ivHitCnt (p^r)
          (fun t:ℕ ↦
            fDQua
              (alpha:ZMod (p^(2*r)))
              (beta:ZMod (p^(2*r)))
              (gamma:ZMod (p^(2*r)))
              ((M+t:ℕ):ZMod (p^(2*r)))) A:ℂ) -
        (A.card:ℂ)*(p^r)/(p^(2*r))‖ ≤
      Real.sqrt ((p^(2*r-1):ℕ):ℝ) *
        (((2*r+3:ℕ):ℝ)*(1+Real.log p)) *
          (3+Real.log p)^(2*r) := by
  let F:ℕ → ZMod (p^(2*r)) := fun t ↦
    fDQua
      (alpha:ZMod (p^(2*r)))
      (beta:ZMod (p^(2*r)))
      (gamma:ZMod (p^(2*r)))
      ((M+t:ℕ):ZMod (p^(2*r)))
  let C:ℝ :=
    Real.sqrt ((p^(2*r-1):ℕ):ℝ) *
      (((2*r+3:ℕ):ℝ)*(1+Real.log p))
  let L:ℝ := (3+Real.log p)^(2*r)
  have hlog:0 ≤ Real.log (p:ℝ) := by
    exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hC:0 ≤ C := by
    dsimp [C]
    positivity
  have hL:0 ≤ L := by
    dsimp [L]
    positivity
  have hphase (h:ZMod (p^(2*r))) (hh:h ≠ 0) :
      ‖ivPhaSum (p^r) F h‖ ≤ C := by
    exact norFDIvPhaSumLeUni
      hp hr hp2 halpha hbeta M h hh
  have herase :
      (∑ h ∈ (Finset.univ.erase (0:ZMod (p^(2*r)))),
          ‖ZMod.dft (finInd A) h‖) ≤
        ∑ h:ZMod (p^(2*r)),
          ‖ZMod.dft (finInd A) h‖ := by
    exact Finset.sum_le_univ_sum_of_nonneg
      (fun h ↦ norm_nonneg (ZMod.dft (finInd A) h))
  change
    ‖(ivHitCnt (p^r) F A:ℂ) -
        (A.card:ℂ)*(p^r)/(p^(2*r))‖ ≤ C*L
  calc
    ‖(ivHitCnt (p^r) F A:ℂ) -
        (A.card:ℂ)*(p^r)/(p^(2*r))‖ ≤
      (((p^(2*r):ℕ):ℝ)⁻¹) *
        ∑ h ∈ (Finset.univ.erase (0:ZMod (p^(2*r)))),
          ‖ZMod.dft (finInd A) h‖*‖ivPhaSum (p^r) F h‖ :=
      by
        simpa only [Nat.cast_pow] using
          (ivHitCntDisLe (p^r) F A)
    _ ≤ (((p^(2*r):ℕ):ℝ)⁻¹) *
        ∑ h ∈ (Finset.univ.erase (0:ZMod (p^(2*r)))),
          ‖ZMod.dft (finInd A) h‖*C := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum
      intro h hhmem
      exact mul_le_mul_of_nonneg_left
        (hphase h (Finset.ne_of_mem_erase hhmem))
        (norm_nonneg _)
    _ = (((p^(2*r):ℕ):ℝ)⁻¹) *
        ((∑ h ∈ (Finset.univ.erase (0:ZMod (p^(2*r)))),
          ‖ZMod.dft (finInd A) h‖)*C) := by
      rw [Finset.sum_mul]
    _ ≤ (((p^(2*r):ℕ):ℝ)⁻¹) *
        ((∑ h:ZMod (p^(2*r)),
          ‖ZMod.dft (finInd A) h‖)*C) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right herase hC)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (((p^(2*r):ℕ):ℝ)⁻¹) *
        ((((p^(2*r):ℕ):ℝ)*L)*C) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA hC)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = C*L := by
      have hpR:(0:ℝ) < p := by exact_mod_cast hp.pos
      have hQnat:p^(2*r) ≠ 0 := pow_ne_zero _ hp.ne_zero
      have hQ:(((p^(2*r):ℕ):ℝ)) ≠ 0 := by exact_mod_cast hQnat
      field_simp [hQ]
lemma fDIvHitCntLe
    {p r alpha beta gamma:ℕ} [NeZero p]
    (hp:p.Prime) (hr:1 ≤ r) (hp2:p ≠ 2)
    (halpha:¬p ∣ alpha) (hbeta:¬p ∣ beta)
    (M:ℕ) (A:Finset (ZMod (p^(2*r))))
    (hA :
      (∑ h:ZMod (p^(2*r)),
          ‖ZMod.dft (finInd A) h‖) ≤
        ((p^(2*r):ℕ):ℝ) *
          (3+Real.log p)^(2*r)) :
    (ivHitCnt (p^r)
        (fun t:ℕ ↦
          fDQua
            (alpha:ZMod (p^(2*r)))
            (beta:ZMod (p^(2*r)))
            (gamma:ZMod (p^(2*r)))
            ((M+t:ℕ):ZMod (p^(2*r)))) A:ℝ) ≤
      (A.card:ℝ)*(p^r:ℕ)/(p^(2*r):ℕ) +
        Real.sqrt ((p^(2*r-1):ℕ):ℝ) *
          (((2*r+3:ℕ):ℝ)*(1+Real.log p)) *
            (3+Real.log p)^(2*r) := by
  let F:ℕ → ZMod (p^(2*r)) := fun t ↦
    fDQua
      (alpha:ZMod (p^(2*r)))
      (beta:ZMod (p^(2*r)))
      (gamma:ZMod (p^(2*r)))
      ((M+t:ℕ):ZMod (p^(2*r)))
  let D:ℝ :=
    Real.sqrt ((p^(2*r-1):ℕ):ℝ) *
      (((2*r+3:ℕ):ℝ)*(1+Real.log p)) *
        (3+Real.log p)^(2*r)
  have hdisc := fDIvHitCntDisLe
    (p := p) (r := r) (alpha := alpha) (beta := beta) (gamma := gamma)
    hp hr hp2 halpha hbeta M A hA
  have hre :
      ((ivHitCnt (p^r) F A:ℝ) -
        (A.card:ℝ)*(p^r:ℕ)/(p^(2*r):ℕ)) ≤
        ‖(ivHitCnt (p^r) F A:ℂ) -
          (A.card:ℂ)*(p^r)/(p^(2*r))‖ := by
    have hre0 := Complex.re_le_norm
      ((ivHitCnt (p^r) F A:ℂ) -
        (A.card:ℂ)*(p^r)/(p^(2*r)))
    have hexp :
        ((A.card:ℂ)*(p^r)/(p^(2*r))).re =
          (A.card:ℝ)*(p^r:ℕ)/(p^(2*r):ℕ) := by
      have hz :
          (A.card:ℂ)*(p^r)/(p^(2*r)) =
            Complex.ofReal ((A.card:ℝ)*(p^r:ℕ) /
              (p^(2*r):ℕ)) := by
        norm_num
      rw [hz,Complex.ofReal_re]
    simpa only [Complex.sub_re,Complex.natCast_re,hexp] using hre0
  change (ivHitCnt (p^r) F A:ℝ) ≤
    (A.card:ℝ)*(p^r:ℕ)/(p^(2*r):ℕ)+D
  have hdisc' :
      ‖(ivHitCnt (p^r) F A:ℂ) -
          (A.card:ℂ)*(p^r)/(p^(2*r))‖ ≤ D := by
    simpa only [F,D] using hdisc
  linarith
end
end FixedDepthFourier
end Erdos730
end

-- FiniteBlockCount
section
namespace Erdos730.FiniteBlockCount
open Finset
open Erdos730.FixedDepthFourier
lemma cdFilRanLeComBloAddTer
    (N P B:ℕ) (accept:ℕ → Prop) [DecidablePred accept]
    (hP:0 < P)
    (hblock:∀ k:ℕ,
      ((Finset.range P).filter fun t ↦ accept (t+P*k)).card ≤ B) :
    ((Finset.range N).filter accept).card ≤ (N/P)*B+P := by
  let K := N/P
  let R := N % P
  let indicator:ℕ → ℕ := fun n ↦ if accept n then 1 else 0
  have hN:N = P*K+R := by
    dsimp only [K,R]
    exact (Nat.div_add_mod N P).symm
  have hprefix :
      (∑ n ∈ Finset.range (P*K),indicator n) ≤ K*B := by
    rw [sumRanMulBlo P K indicator,Finset.sum_comm]
    calc
      (∑ k ∈ Finset.range K,∑ t ∈ Finset.range P,
          indicator (t+P*k)) ≤
          ∑ _k ∈ Finset.range K,B := by
        apply Finset.sum_le_sum
        intro k _hk
        simpa only [indicator,Finset.sum_boole] using! hblock k
      _ = K*B := by simp
  have hterminal :
      (∑ t ∈ Finset.range R,indicator (P*K+t)) ≤ P := by
    calc
      (∑ t ∈ Finset.range R,indicator (P*K+t)) ≤
          ∑ _t ∈ Finset.range R,1 := by
        apply Finset.sum_le_sum
        intro t _ht
        dsimp only [indicator]
        split <;> omega
      _ = R := by simp
      _ ≤ P := by
        simpa only [R] using (Nat.mod_lt N hP).le
  have hcard :
      ((Finset.range N).filter accept).card =
        ∑ n ∈ Finset.range N,indicator n := by
    symm
    simpa only [indicator] using!
      (Finset.sum_boole (R := ℕ) accept (Finset.range N))
  rw [hcard]
  calc
    (∑ n ∈ Finset.range N,indicator n) =
        (∑ n ∈ Finset.range (P*K),indicator n) +
          ∑ t ∈ Finset.range R,indicator (P*K+t) := by
      conv_lhs => rw [hN]
      exact Finset.sum_range_add (f := indicator) (P*K) R
    _ ≤ K*B+P := Nat.add_le_add hprefix hterminal
    _ = (N/P)*B+P := by rfl
end Erdos730.FiniteBlockCount
end

-- FixedDepthDensity
section
open Filter Finset
open scoped Topology Chebyshev
namespace Erdos730
namespace FixedDepthDensity
open DigitBoxes FullDensity
noncomputable section
def fDPSet (r X:ℕ):Finset ℕ :=
  (Finset.Ioc
      ⌊fDPBLo r (X:ℝ)⌋₊
      ⌊fDPBUp r (X:ℝ)⌋₊).filter Nat.Prime
def relDgDen (r p:ℕ):ℝ :=
  (((hfDgCnt p:ℕ):ℝ)/(p:ℝ))^(2*r)
def fDBasDen (r:ℕ):ℝ := (1/4:ℝ)^r
def fDDenErrC (r:ℕ):ℝ :=
  (2*r:ℕ)*(2:ℝ)^(2*r)
lemma relDgDenEqCdRat
    {r p:ℕ} (hp:3 ≤ p) :
    relDgDen r p =
      ((loHfRes p (2*r)).card:ℝ)/(p:ℝ)^(2*r) := by
  rw [loHfResCd hp]
  simp only [relDgDen,Nat.cast_pow]
  rw [div_pow]
lemma hfDgCntCasEq {p:ℕ} (hpodd:p % 2 = 1) :
    ((hfDgCnt p:ℕ):ℝ) = ((p:ℝ)+1)/2 := by
  have hpform:p = 2*(p/2)+1 := by omega
  unfold hfDgCnt
  rw [hpform]
  norm_num
lemma relDgDenFor
    {r p:ℕ} (hpodd:p % 2 = 1) (hp:1 ≤ p) :
    relDgDen r p =
      fDBasDen r*(1+(p:ℝ)⁻¹)^(2*r) := by
  have hpR:(p:ℝ) ≠ 0 := by positivity
  rw [relDgDen,hfDgCntCasEq hpodd,
    fDBasDen]
  have hratio:(((p:ℝ)+1)/2)/(p:ℝ) =
      (1/2:ℝ)*(1+(p:ℝ)⁻¹) := by
    field_simp
  rw [hratio,mul_pow]
  congr 1
  rw [show 2*r = r+r by omega,pow_add]
  rw [← mul_pow]
  norm_num
lemma one_add_pow_sub_one_le
    (n:ℕ) {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) :
    (1+x)^n-1 ≤ (n:ℝ)*2^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
      have ha0:0 ≤ 1+x := by linarith
      have ha1:1 ≤ 1+x := by linarith
      have ha2:1+x ≤ 2 := by linarith
      have hdiff0:0 ≤ (1+x)^n-1 := by
        exact sub_nonneg.mpr (one_le_pow₀ ha1)
      calc
        (1+x)^(n+1)-1 =
            ((1+x)^n-1)*(1+x)+x := by ring
        _ ≤ ((n:ℝ)*2^n*x)*2+x := by
          gcongr
        _ ≤ ((n+1:ℕ):ℝ)*2^(n+1)*x := by
          have hpow:(1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
          have hxpow:x ≤ 2^(n+1)*x :=
            by simpa using mul_le_mul_of_nonneg_right hpow hx0
          calc
            ((n:ℝ)*2^n*x)*2+x =
                (n:ℝ)*2^(n+1)*x+x := by
              rw [pow_succ]
              ring
            _ ≤ (n:ℝ)*2^(n+1)*x+2^(n+1)*x :=
              add_le_add_right hxpow _
            _ = ((n+1:ℕ):ℝ)*2^(n+1)*x := by
              push_cast
              ring
lemma relDgDenSubBasNn
    {r p:ℕ} (hpodd:p % 2 = 1) (hp:1 ≤ p) :
    0 ≤ relDgDen r p-fDBasDen r := by
  rw [relDgDenFor hpodd hp]
  have hbase:0 ≤ fDBasDen r := by
    exact pow_nonneg (by norm_num [fDBasDen]) _
  have hinv:0 ≤ (p:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hpow:1 ≤ (1+(p:ℝ)⁻¹)^(2*r) :=
    one_le_pow₀ (by linarith)
  nlinarith
lemma relDgDenSubBasLe
    {r p:ℕ} (hpodd:p % 2 = 1) (hp:1 ≤ p) :
    relDgDen r p-fDBasDen r ≤
      fDDenErrC r/(p:ℝ) := by
  have hpR:(0:ℝ) < p := by positivity
  have hx0:0 ≤ (p:ℝ)⁻¹ := inv_nonneg.mpr hpR.le
  have hx1:(p:ℝ)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ hpR).2 (by exact_mod_cast hp)
  have hpow := one_add_pow_sub_one_le (2*r) hx0 hx1
  have hbase0:0 ≤ fDBasDen r := by
    exact pow_nonneg (by norm_num [fDBasDen]) _
  have hbase1:fDBasDen r ≤ 1 := by
    exact pow_le_one₀ (a := (1/4:ℝ)) (by norm_num) (by norm_num)
  rw [relDgDenFor hpodd hp]
  calc
    fDBasDen r*(1+(p:ℝ)⁻¹)^(2*r) -
          fDBasDen r =
        fDBasDen r *
          ((1+(p:ℝ)⁻¹)^(2*r)-1) := by ring
    _ ≤ fDBasDen r *
          (((2*r:ℕ):ℝ)*2^(2*r)*(p:ℝ)⁻¹) := by
      gcongr
    _ ≤ ((2*r:ℕ):ℝ)*2^(2*r)*(p:ℝ)⁻¹ := by
      have hA:0 ≤ ((2*r:ℕ):ℝ)*2^(2*r)*(p:ℝ)⁻¹ := by
        positivity
      simpa using mul_le_mul_of_nonneg_right hbase1 hA
    _ = fDDenErrC r/(p:ℝ) := by
      rw [fDDenErrC,div_eq_mul_inv]
lemma relDgDenWeiErrLe
    {r p:ℕ} (hpodd:p % 2 = 1) (hp:1 ≤ p) :
    (relDgDen r p-fDBasDen r)/(p:ℝ) ≤
      fDDenErrC r/(p:ℝ)^2 := by
  have hpR:(0:ℝ) < p := by positivity
  calc
    (relDgDen r p-fDBasDen r)/(p:ℝ) ≤
        (fDDenErrC r/(p:ℝ))/(p:ℝ) :=
      div_le_div_of_nonneg_right
        (relDgDenSubBasLe hpodd hp) hpR.le
    _ = fDDenErrC r/(p:ℝ)^2 := by ring
lemma relDgDenNn (r p:ℕ) :
    0 ≤ relDgDen r p := by
  unfold relDgDen
  positivity
lemma relDgDenLe1
    {r p:ℕ} (hp:1 ≤ p) :
    relDgDen r p ≤ 1 := by
  unfold relDgDen
  apply pow_le_one₀
  · positivity
  · apply (div_le_one₀ (by positivity:(0:ℝ) < p)).2
    exact_mod_cast hfDgCntLe hp
lemma sumIocEqRanShi (f:ℕ → ℝ) (L U:ℕ) :
    (∑ n ∈ Finset.Ioc L U,f n) =
      ∑ k ∈ Finset.range (U-L),f (k+L+1) := by
  classical
  apply Finset.sum_bij (fun n hn ↦ n-(L+1))
  · intro n hn
    simp only [Finset.mem_range]
    simp only [Finset.mem_Ioc] at hn
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_Ioc] at ha hb
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨k+L+1,?_,?_⟩
    · simp only [Finset.mem_Ioc]
      omega
    · omega
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    congr 1
    omega
lemma sumIocLeTl {f:ℕ → ℝ}
    (hf:∀ n,0 ≤ f n) (hs:Summable f) (L U:ℕ) :
    (∑ n ∈ Finset.Ioc L U,f n) ≤
      ∑' k:ℕ,f (k+L+1) := by
  rw [sumIocEqRanShi]
  have hshift:Summable (fun k:ℕ ↦ f (k+L+1)) := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ((summable_nat_add_iff (L+1)).2 hs)
  exact hshift.sum_le_tsum (Finset.range (U-L)) (fun k _ ↦ hf _)
lemma limFDPBLoFlo (r:ℕ) :
    Tendsto (fun X:ℕ ↦
      ⌊fDPBLo r (X:ℝ)⌋₊) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
lemma limFDPBUpNat (r:ℕ) :
    Tendsto (fun X:ℕ ↦ fDPBUp r (X:ℝ))
      atTop atTop := by
  exact (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
def invSquTl (L:ℕ):ℝ :=
  ∑' k:ℕ,(((k+L+1:ℕ):ℝ)^2)⁻¹
lemma invSquSum :
    Summable (fun n:ℕ ↦ (((n:ℕ):ℝ)^2)⁻¹) :=
  Real.summable_nat_pow_inv.mpr (by omega)
lemma limInvSquTl0 :
    Tendsto invSquTl atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add
    (f := fun n:ℕ ↦ (((n:ℕ):ℝ)^2)⁻¹)
  have h' := h.comp (tendsto_add_atTop_nat 1)
  simpa only [invSquTl,Nat.add_assoc] using! h'
def fDDenCor (r X:ℕ):ℝ :=
  ∑ p ∈ fDPSet r X,
    (relDgDen r p-fDBasDen r)/(p:ℝ)
lemma fDDenCorNn
    {r X:ℕ}
    (hL:2 ≤ ⌊fDPBLo r (X:ℝ)⌋₊) :
    0 ≤ fDDenCor r X := by
  apply Finset.sum_nonneg
  intro p hp
  rw [fDPSet,Finset.mem_filter,Finset.mem_Ioc] at hp
  have hp2:p ≠ 2 := by omega
  have hpodd:p % 2 = 1 :=
    (hp.2.mod_two_eq_one_iff_ne_two).2 hp2
  exact div_nonneg (relDgDenSubBasNn hpodd (by omega))
    (Nat.cast_nonneg p)
lemma fDDenCorLeTl
    {r X:ℕ}
    (hL:2 ≤ ⌊fDPBLo r (X:ℝ)⌋₊) :
    fDDenCor r X ≤
      fDDenErrC r *
        invSquTl
          ⌊fDPBLo r (X:ℝ)⌋₊ := by
  let L := ⌊fDPBLo r (X:ℝ)⌋₊
  let U := ⌊fDPBUp r (X:ℝ)⌋₊
  have hC:0 ≤ fDDenErrC r := by
    unfold fDDenErrC
    positivity
  have hsquare:Summable
      (fun p:ℕ ↦ fDDenErrC r *
        (((p:ℕ):ℝ)^2)⁻¹) :=
    invSquSum.mul_left _
  calc
    fDDenCor r X =
        ∑ p ∈ fDPSet r X,
          (relDgDen r p-fDBasDen r)/(p:ℝ) := rfl
    _ ≤ ∑ p ∈ fDPSet r X,
          fDDenErrC r*(((p:ℕ):ℝ)^2)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      rw [fDPSet,Finset.mem_filter,Finset.mem_Ioc] at hp
      have hp2:p ≠ 2 := by omega
      have hpodd:p % 2 = 1 :=
        (hp.2.mod_two_eq_one_iff_ne_two).2 hp2
      simpa [div_eq_mul_inv] using
        relDgDenWeiErrLe (r := r) hpodd (by omega)
    _ ≤ ∑ p ∈ Finset.Ioc L U,
          fDDenErrC r*(((p:ℕ):ℝ)^2)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have hp' := hp
        rw [fDPSet,Finset.mem_filter] at hp'
        simpa [L,U] using hp'.1
      · intro p _hp _hnot
        positivity
    _ ≤ ∑' k:ℕ,
          fDDenErrC r *
            ((((k+L+1:ℕ):ℕ):ℝ)^2)⁻¹ :=
      sumIocLeTl (fun _ ↦ by positivity) hsquare L U
    _ = fDDenErrC r*invSquTl L := by
      rw [invSquTl,tsum_mul_left]
    _ = fDDenErrC r *
        invSquTl
          ⌊fDPBLo r (X:ℝ)⌋₊ := by rfl
lemma limFDDenCor0 (r:ℕ) :
    Tendsto (fDDenCor r) atTop (𝓝 0) := by
  have htail := limInvSquTl0.comp
    (limFDPBLoFlo r)
  have hmajorant:Tendsto (fun X:ℕ ↦
      fDDenErrC r *
        invSquTl
          ⌊fDPBLo r (X:ℝ)⌋₊) atTop (𝓝 0) := by
    simpa using htail.const_mul (fDDenErrC r)
  apply squeeze_zero'
  · filter_upwards
      [(limFDPBLoFlo r).eventually_ge_atTop 2]
      with X hL
    exact fDDenCorNn hL
  · filter_upwards
      [(limFDPBLoFlo r).eventually_ge_atTop 2]
      with X hL
    exact fDDenCorLeTl hL
  · exact hmajorant
lemma fDPSetInvSumEq
    {r X:ℕ} (hX:1 ≤ X) :
    (∑ p ∈ fDPSet r X,(p:ℝ)⁻¹) =
      fDInvPB r (X:ℝ) := by
  let L := ⌊fDPBLo r (X:ℝ)⌋₊
  let U := ⌊fDPBUp r (X:ℝ)⌋₊
  have hLU:L ≤ U := by
    apply Nat.floor_mono
    exact fDPBLoLeUp r (by exact_mod_cast hX)
  have hunion :
      (Finset.Ioc 0 L).filter Nat.Prime ∪
          (Finset.Ioc L U).filter Nat.Prime =
        (Finset.Ioc 0 U).filter Nat.Prime := by
    rw [← Finset.filter_union,Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le L) hLU]
  have hdis:Disjoint
      ((Finset.Ioc 0 L).filter Nat.Prime)
      ((Finset.Ioc L U).filter Nat.Prime) :=
    (Finset.Ioc_disjoint_Ioc_of_le (le_refl L)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [fDInvPB,invPSumRea,
    invPSumRea]
  change (∑ p ∈ (Finset.Ioc L U).filter Nat.Prime,(p:ℝ)⁻¹) =
    (∑ p ∈ (Finset.Ioc 0 U).filter Nat.Prime,(p:ℝ)⁻¹) -
      ∑ p ∈ (Finset.Ioc 0 L).filter Nat.Prime,(p:ℝ)⁻¹
  rw [← hunion,Finset.sum_union hdis]
  ring
lemma fDRelPMasEq
    {r X:ℕ} (hX:1 ≤ X) :
    (∑ p ∈ fDPSet r X,
        relDgDen r p/(p:ℝ)) =
      fDBasDen r *
          fDInvPB r (X:ℝ) +
        fDDenCor r X := by
  rw [← fDPSetInvSumEq hX,
    fDDenCor,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  ring
lemma limFDRelPMas (r:ℕ) :
    Tendsto (fun X:ℕ ↦
      ∑ p ∈ fDPSet r X,
        relDgDen r p/(p:ℝ)) atTop
      (𝓝 (fDBasDen r*fDPBMaiTer r)) := by
  have hmain :=
    (limFDInvPBNat r).const_mul
      (fDBasDen r)
  have h := hmain.add (limFDDenCor0 r)
  have h':Tendsto (fun X:ℕ ↦
      fDBasDen r *
          fDInvPB r (X:ℝ) +
        fDDenCor r X) atTop
      (𝓝 (fDBasDen r*fDPBMaiTer r)) := by
    simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  exact (fDRelPMasEq hX).symm
def fDFtWei (r p:ℕ):ℝ :=
  (3+Real.log p)^(2*r+1) *
    (p:ℝ)^(-(3/2:ℝ))
def fDFtBErr (r X:ℕ):ℝ :=
  ∑ p ∈ fDPSet r X,fDFtWei r p
def fDFtErrC (r:ℕ):ℝ :=
  2*(2*r+3:ℕ)*(3:ℝ)^(2*r)
def fDFtErr (r X:ℕ):ℝ :=
  fDFtErrC r*fDFtBErr r X
def fDBloDis (r p:ℕ):ℝ :=
  Real.sqrt (((p^(2*r-1):ℕ):ℝ)) *
    (((2*r+3:ℕ):ℝ)*(1+Real.log p)) *
      (3+Real.log p)^(2*r)
lemma fDBloDisNn (r p:ℕ) :
    0 ≤ fDBloDis r p := by
  unfold fDBloDis
  exact mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (by positivity)))
    (pow_nonneg (by positivity) _)
lemma one_le_fixedDepthBlockDiscrepancy
    {r p:ℕ} (hp:0 < p) (hr:1 ≤ r) :
    1 ≤ fDBloDis r p := by
  have hp1:1 ≤ p := hp
  have hpowNat:1 ≤ p^(2*r-1) :=
    Nat.one_le_pow _ p hp
  have hpowReal:(1:ℝ) ≤ ((p^(2*r-1):ℕ):ℝ) := by
    exact_mod_cast hpowNat
  have hsqrt:(1:ℝ) ≤
      Real.sqrt (((p^(2*r-1):ℕ):ℝ)) := by
    exact Real.le_sqrt_of_sq_le (by simpa using hpowReal)
  have hlog:0 ≤ Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp1)
  have hcoef:(1:ℝ) ≤ ((2*r+3:ℕ):ℝ) := by
    exact_mod_cast (by omega:1 ≤ 2*r+3)
  have hlog1:(1:ℝ) ≤ 1+Real.log p := by linarith
  have hlog3:(1:ℝ) ≤ (3+Real.log p)^(2*r) :=
    one_le_pow₀ (by linarith)
  rw [fDBloDis]
  calc
    (1:ℝ) = 1*(1*1)*1 := by norm_num
    _ ≤ Real.sqrt (((p^(2*r-1):ℕ):ℝ)) *
        (((2*r+3:ℕ):ℝ)*(1+Real.log p)) *
          (3+Real.log p)^(2*r) := by gcongr
lemma fDBloCntMulPowLe
    {X p r:ℕ} (hp:0 < p) (hr:1 ≤ r)
    (hband:p^(r+1) ≤ X) :
    ((X/p+1)/p^r)*p^(r+1) ≤ 2*X := by
  let B := (X/p+1)/p^r
  have hdiv:B*p^r ≤ X/p+1 := by
    exact Nat.div_mul_le_self (X/p+1) (p^r)
  have hpX:p ≤ X := by
    calc
      p = p^1 := by simp
      _ ≤ p^(r+1) := Nat.pow_le_pow_right hp (by omega)
      _ ≤ X := hband
  have hXp:(X/p)*p ≤ X := Nat.div_mul_le_self X p
  calc
    B*p^(r+1) = (B*p^r)*p := by
      rw [pow_succ]
      ring
    _ ≤ (X/p+1)*p := Nat.mul_le_mul_right p hdiv
    _ = (X/p)*p+p := by ring
    _ ≤ X+X := Nat.add_le_add hXp hpX
    _ = 2*X := by ring
lemma fDBloCntNLe
    {X p r:ℕ} (hp:0 < p) (hX:0 < X) (hr:1 ≤ r)
    (hband:p^(r+1) ≤ X) :
    ((((X/p+1)/p^r:ℕ):ℝ)/(X:ℝ)) ≤
      2/(p:ℝ)^(r+1) := by
  have hnat := fDBloCntMulPowLe hp hr hband
  have hreal:(((X/p+1)/p^r:ℕ):ℝ) *
      (p:ℝ)^(r+1) ≤ 2*(X:ℝ) := by
    exact_mod_cast hnat
  have hXR:(0:ℝ) < X := by exact_mod_cast hX
  have hpR:(0:ℝ) < p := by exact_mod_cast hp
  apply (div_le_div_iff₀ hXR (pow_pos hpR (r+1))).2
  simpa [mul_assoc,mul_left_comm,mul_comm] using hreal
lemma sqrPPowDiv (p r:ℕ) (hp:0 < p) (hr:1 ≤ r) :
    Real.sqrt (((p^(2*r-1):ℕ):ℝ)) /
        (p:ℝ)^(r+1) =
      (p:ℝ)^(-(3/2:ℝ)) := by
  have hpR:(0:ℝ) < p := by exact_mod_cast hp
  have hexp:(((2*r-1:ℕ):ℝ)*(1/2:ℝ)) =
      (r:ℝ)-1/2 := by
    rw [Nat.cast_sub (by omega:1 ≤ 2*r)]
    push_cast
    ring
  rw [Nat.cast_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast,
    ← Real.rpow_mul hpR.le,hexp,← Real.rpow_natCast]
  rw [← Real.rpow_sub hpR]
  congr 1
  push_cast
  ring
lemma fDBloDisDouScaLe
    {p r:ℕ} (hp:0 < p) (hr:1 ≤ r) :
    (4/(p:ℝ)^(r+1))*fDBloDis r p ≤
      fDFtErrC r*fDFtWei r p := by
  have hpR:(0:ℝ) < p := by exact_mod_cast hp
  have hlog:0 ≤ Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp)
  have hsqrt := sqrPPowDiv p r hp hr
  have hz:0 ≤ (p:ℝ)^(-(3/2:ℝ)) :=
    Real.rpow_nonneg hpR.le _
  have hC:0 ≤ (((2*r+3:ℕ):ℝ)) := by positivity
  calc
    (4/(p:ℝ)^(r+1))*fDBloDis r p =
        4*(Real.sqrt (((p^(2*r-1):ℕ):ℝ)) /
          (p:ℝ)^(r+1)) *
          (((2*r+3:ℕ):ℝ))*(1+Real.log p) *
            (3+Real.log p)^(2*r) := by
      rw [fDBloDis]
      ring
    _ = 4*(p:ℝ)^(-(3/2:ℝ)) *
          (((2*r+3:ℕ):ℝ))*(1+Real.log p) *
            (3+Real.log p)^(2*r) := by rw [hsqrt]
    _ ≤ 4*(p:ℝ)^(-(3/2:ℝ)) *
          (((2*r+3:ℕ):ℝ))*(3+Real.log p) *
            (3+Real.log p)^(2*r) := by
      gcongr
      norm_num
    _ = 4*(((2*r+3:ℕ):ℝ)) *
          ((3+Real.log p)^(2*r+1) *
            (p:ℝ)^(-(3/2:ℝ))) := by
      rw [pow_succ]
      ring
    _ ≤ fDFtErrC r*fDFtWei r p := by
      rw [fDFtErrC,fDFtWei]
      have hpow:(2:ℝ) ≤ 3^(2*r) := by
        calc
          (2:ℝ) ≤ 3^2 := by norm_num
          _ ≤ 3^(2*r) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hfac:4*(((2*r+3:ℕ):ℝ)) ≤
          2*(((2*r+3:ℕ):ℝ))*3^(2*r) := by
        nlinarith [mul_nonneg hC (sub_nonneg.mpr hpow)]
      exact mul_le_mul_of_nonneg_right hfac
        (mul_nonneg (pow_nonneg (by linarith) _) hz)
lemma two_mul_fixedDepthCompleteBlocks_normalized_discrepancy_le
    {X p r:ℕ} (hp:0 < p) (hX:0 < X) (hr:1 ≤ r)
    (hband:p^(r+1) ≤ X) :
    2*(((((X/p+1)/p^r:ℕ):ℝ) *
        fDBloDis r p)/(X:ℝ)) ≤
      fDFtErrC r*fDFtWei r p := by
  have hD := fDBloDisNn r p
  calc
    2*(((((X/p+1)/p^r:ℕ):ℝ) *
          fDBloDis r p)/(X:ℝ)) =
        (2*((((X/p+1)/p^r:ℕ):ℝ)/(X:ℝ))) *
          fDBloDis r p := by ring
    _ ≤ (4/(p:ℝ)^(r+1)) *
          fDBloDis r p := by
      apply mul_le_mul_of_nonneg_right _ hD
      have htwo := mul_le_mul_of_nonneg_left
        (fDBloCntNLe hp hX hr hband)
        (by norm_num:(0:ℝ) ≤ 2)
      convert htwo using 1 <;> ring
    _ ≤ fDFtErrC r*fDFtWei r p :=
      fDBloDisDouScaLe hp hr
lemma ev3AddLogPowLeRpo (K:ℕ) :
    ∀ᶠ x:ℝ in atTop,
      (3+Real.log x)^K ≤ x^(1/4:ℝ) := by
  let A:ℝ := (2:ℝ)^K
  have hA:0 < A := by
    dsimp [A]
    positivity
  have hsmall :=
    (isLittleO_log_rpow_rpow_atTop (K:ℝ)
      (by norm_num:(0:ℝ) < 1/4)).bound (inv_pos.mpr hA)
  filter_upwards [hsmall,Real.tendsto_log_atTop.eventually_ge_atTop 3,
      eventually_gt_atTop (0:ℝ)] with x hx hlog hx0
  have hlog0:0 ≤ Real.log x := by linarith
  have hnormlog:‖Real.log x^(K:ℝ)‖ = Real.log x^K := by
    rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hlog0 K)]
  have hnormx:‖x^(1/4:ℝ)‖ = x^(1/4:ℝ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  rw [hnormlog,hnormx] at hx
  have hscaled:A*Real.log x^K ≤ x^(1/4:ℝ) := by
    calc
      A*Real.log x^K ≤ A*(A⁻¹*x^(1/4:ℝ)) :=
        mul_le_mul_of_nonneg_left hx hA.le
      _ = x^(1/4:ℝ) := by field_simp
  calc
    (3+Real.log x)^K ≤ (2*Real.log x)^K := by
      gcongr
      linarith
    _ = A*Real.log x^K := by rw [mul_pow]
    _ ≤ x^(1/4:ℝ) := hscaled
lemma evFDFtWeiLe (r:ℕ) :
    ∀ᶠ p:ℕ in atTop,
      fDFtWei r p ≤ (p:ℝ)^(-(5/4:ℝ)) := by
  have h := tendsto_natCast_atTop_atTop.eventually
    (ev3AddLogPowLeRpo (2*r+1))
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with p hp hp0
  have hpR:(0:ℝ) < p := by exact_mod_cast hp0
  rw [fDFtWei]
  calc
    (3+Real.log ↑p)^(2*r+1)*↑p^(-(3/2:ℝ)) ≤
        ↑p^(1/4:ℝ)*↑p^(-(3/2:ℝ)) := by
      gcongr
    _ = ↑p^(-(5/4:ℝ)) := by
      rw [← Real.rpow_add hpR]
      norm_num
lemma invFivQuaSum :
    Summable (fun n:ℕ ↦ (n:ℝ)^(-(5/4:ℝ))) :=
  Real.summable_nat_rpow.mpr (by norm_num)
def invFivQuaTl (L:ℕ):ℝ :=
  ∑' k:ℕ,((k+L+1:ℕ):ℝ)^(-(5/4:ℝ))
lemma limInvFivQuaTl0 :
    Tendsto invFivQuaTl atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add
    (f := fun n:ℕ ↦ (n:ℝ)^(-(5/4:ℝ)))
  have h' := h.comp (tendsto_add_atTop_nat 1)
  simpa only [invFivQuaTl,Nat.add_assoc] using! h'
lemma fDFtBErrNn (r X:ℕ) :
    0 ≤ fDFtBErr r X := by
  apply Finset.sum_nonneg
  intro p _hp
  unfold fDFtWei
  exact mul_nonneg (pow_nonneg (by positivity) _)
    (Real.rpow_nonneg (Nat.cast_nonneg p) _)
lemma evFDFtBErrLeTl (r:ℕ) :
    ∀ᶠ X:ℕ in atTop,
      fDFtBErr r X ≤
        invFivQuaTl
          ⌊fDPBLo r (X:ℝ)⌋₊ := by
  have hweight := evFDFtWeiLe r
  rw [eventually_atTop] at hweight
  obtain ⟨N,hN⟩ := hweight
  filter_upwards
      [(limFDPBLoFlo r).eventually_ge_atTop N]
      with X hL
  let L := ⌊fDPBLo r (X:ℝ)⌋₊
  let U := ⌊fDPBUp r (X:ℝ)⌋₊
  calc
    fDFtBErr r X =
        ∑ p ∈ fDPSet r X,fDFtWei r p := rfl
    _ ≤ ∑ p ∈ fDPSet r X,
          (p:ℝ)^(-(5/4:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := hp
      rw [fDPSet,Finset.mem_filter,Finset.mem_Ioc] at hp'
      exact hN p (by omega)
    _ ≤ ∑ p ∈ Finset.Ioc L U,
          (p:ℝ)^(-(5/4:ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have hp' := hp
        rw [fDPSet,Finset.mem_filter] at hp'
        simpa [L,U] using hp'.1
      · intro p _hp _hnot
        exact Real.rpow_nonneg (Nat.cast_nonneg p) _
    _ ≤ ∑' k:ℕ,
          ((k+L+1:ℕ):ℝ)^(-(5/4:ℝ)) :=
      sumIocLeTl
        (fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)
        invFivQuaSum L U
    _ = invFivQuaTl
        ⌊fDPBLo r (X:ℝ)⌋₊ := by rfl
lemma limFDFtBErr0 (r:ℕ) :
    Tendsto (fDFtBErr r) atTop (𝓝 0) := by
  have htail := limInvFivQuaTl0.comp
    (limFDPBLoFlo r)
  apply squeeze_zero'
  · exact Eventually.of_forall (fDFtBErrNn r)
  · exact evFDFtBErrLeTl r
  · exact htail
lemma limFDFtErr0 (r:ℕ) :
    Tendsto (fDFtErr r) atTop (𝓝 0) := by
  simpa [fDFtErr] using!
    (limFDFtBErr0 r).const_mul
      (fDFtErrC r)
def fDUpCut (r X:ℕ):ℕ :=
  ⌊fDPBUp r (X:ℝ)⌋₊
lemma fDPSetCdLeUpCut (r X:ℕ) :
    (fDPSet r X).card ≤ fDUpCut r X := by
  calc
    (fDPSet r X).card ≤
        (Finset.Ioc 0 (fDUpCut r X)).card := by
      apply Finset.card_le_card
      intro p hp
      rw [fDPSet,Finset.mem_filter,Finset.mem_Ioc] at hp
      rw [Finset.mem_Ioc]
      dsimp [fDUpCut]
      omega
    _ = fDUpCut r X := by simp
lemma cdFilPIic (n:ℕ) :
    ((Finset.Iic n).filter Nat.Prime).card = n.primeCounting := by
  simp only [Nat.primeCounting,Nat.primeCounting',
    Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp
lemma fDPSetCdLePCou (r X:ℕ) :
    (fDPSet r X).card ≤
      (fDUpCut r X).primeCounting := by
  rw [← cdFilPIic]
  apply Finset.card_le_card
  intro p hp
  rw [fDPSet,Finset.mem_filter,Finset.mem_Ioc] at hp
  rw [Finset.mem_filter,Finset.mem_Iic]
  exact ⟨hp.1.2,hp.2⟩
def fDTerBloErr (r X:ℕ):ℝ :=
  (∑ p ∈ fDPSet r X,(p:ℝ)^r)/(X:ℝ)
def fDUniErr (r X:ℕ):ℝ :=
  ((fDPSet r X).card:ℝ)/(X:ℝ)
def fDTerCheMaj (r X:ℕ):ℝ :=
  ((fDUpCut r X).primeCounting:ℝ) /
    fDPBUp r (X:ℝ)
lemma limFDUpDivSel0
    (r:ℕ) (hr:1 ≤ r) :
    Tendsto (fun X:ℕ ↦
      fDPBUp r (X:ℝ)/(X:ℝ))
      atTop (𝓝 0) := by
  let b:ℝ := 1-(((r+1:ℕ):ℝ)⁻¹)
  have hb:0 < b := by
    dsimp [b]
    apply sub_pos.mpr
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (show 1 < r+1 by omega)
  have h := (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  have hXR:(0:ℝ) < X := by exact_mod_cast hX
  change (X:ℝ)^(-b) =
    (X:ℝ)^(((r+1:ℕ):ℝ)⁻¹)/X
  calc
    (X:ℝ)^(-b) =
        (X:ℝ)^((((r+1:ℕ):ℝ)⁻¹)-1) := by
      congr 1
      dsimp [b]
      ring
    _ = (X:ℝ)^(((r+1:ℕ):ℝ)⁻¹)/X := by
      simpa using
        Real.rpow_sub hXR (((r+1:ℕ):ℝ)⁻¹) 1
lemma fDUniErrNn (r X:ℕ) :
    0 ≤ fDUniErr r X := by
  unfold fDUniErr
  positivity
lemma fDUniErrLeUpDivSel
    {r X:ℕ} (hX:1 ≤ X) :
    fDUniErr r X ≤
      fDPBUp r (X:ℝ)/(X:ℝ) := by
  have hXR:(0:ℝ) < X := by positivity
  apply div_le_div_of_nonneg_right _ hXR.le
  calc
    ((fDPSet r X).card:ℝ) ≤ fDUpCut r X := by
      exact_mod_cast fDPSetCdLeUpCut r X
    _ ≤ fDPBUp r (X:ℝ) := by
      exact Nat.floor_le (fDPBUpPos r (by positivity)).le
lemma limFDUniErr0
    (r:ℕ) (hr:1 ≤ r) :
    Tendsto (fDUniErr r) atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall (fDUniErrNn r)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    exact fDUniErrLeUpDivSel hX
  · exact limFDUpDivSel0 r hr
lemma fDTerBloErrNn (r X:ℕ) :
    0 ≤ fDTerBloErr r X := by
  unfold fDTerBloErr
  positivity
lemma fDTerBloErrLeChe
    {r X:ℕ} (hX:1 ≤ X) :
    fDTerBloErr r X ≤
      fDTerCheMaj r X := by
  let u := fDPBUp r (X:ℝ)
  let U := fDUpCut r X
  have hXR:(0:ℝ) < X := by positivity
  have hu0:0 < u := fDPBUpPos r hXR
  have hUu:(U:ℝ) ≤ u := by
    exact Nat.floor_le hu0.le
  have hsum :
      (∑ p ∈ fDPSet r X,(p:ℝ)^r) ≤
        ((fDPSet r X).card:ℝ)*u^r := by
    calc
      (∑ p ∈ fDPSet r X,(p:ℝ)^r) ≤
          ∑ _p ∈ fDPSet r X,u^r := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := hp
        rw [fDPSet,Finset.mem_filter,Finset.mem_Ioc] at hp'
        apply pow_le_pow_left₀ (Nat.cast_nonneg p)
        exact (by exact_mod_cast hp'.1.2:(p:ℝ) ≤ U) |>.trans hUu
      _ = ((fDPSet r X).card:ℝ)*u^r := by simp
  have hcard:((fDPSet r X).card:ℝ) ≤
      ((fDUpCut r X).primeCounting:ℝ) := by
    exact_mod_cast fDPSetCdLePCou r X
  have hsum' :
      (∑ p ∈ fDPSet r X,(p:ℝ)^r) ≤
        ((fDUpCut r X).primeCounting:ℝ)*u^r :=
    hsum.trans (mul_le_mul_of_nonneg_right hcard (pow_nonneg hu0.le r))
  have huPow:u^(r+1) = (X:ℝ) := by
    simpa [u,fDPBUp] using
      (Real.rpow_inv_natCast_pow (x := (X:ℝ)) hXR.le
        (show r+1 ≠ 0 by omega))
  unfold fDTerBloErr fDTerCheMaj
  change (∑ p ∈ fDPSet r X,(p:ℝ)^r)/(X:ℝ) ≤
    ((fDUpCut r X).primeCounting:ℝ)/u
  calc
    (∑ p ∈ fDPSet r X,(p:ℝ)^r)/(X:ℝ) ≤
        (((fDUpCut r X).primeCounting:ℝ)*u^r) /
          (X:ℝ) := div_le_div_of_nonneg_right hsum' hXR.le
    _ = ((fDUpCut r X).primeCounting:ℝ)/u := by
      rw [← huPow,pow_succ]
      field_simp
lemma limFDTerCheMaj0 (r:ℕ) :
    Tendsto (fDTerCheMaj r) atTop (𝓝 0) := by
  let C:ℝ := Real.log 4+1
  have hcheb :=
    Chebyshev.eventually_primeCounting_le (ε := (1:ℝ)) one_pos
  have hcheb' :=
    (limFDPBUpNat r).eventually hcheb
  have hbound:∀ᶠ X:ℕ in atTop,
      fDTerCheMaj r X ≤
        C/Real.log (fDPBUp r (X:ℝ)) := by
    filter_upwards [hcheb',
      (limFDPBUpNat r).eventually_gt_atTop 1]
      with X hC hu
    have hu0:0 < fDPBUp r (X:ℝ) :=
      zero_lt_one.trans hu
    change ((fDUpCut r X).primeCounting:ℝ) /
      fDPBUp r (X:ℝ) ≤ _
    have hC':((fDUpCut r X).primeCounting:ℝ) ≤
        C*fDPBUp r (X:ℝ) /
          Real.log (fDPBUp r (X:ℝ)) := by
      simpa [fDUpCut,C] using hC
    calc
      ((fDUpCut r X).primeCounting:ℝ) /
          fDPBUp r (X:ℝ) ≤
        (C*fDPBUp r (X:ℝ) /
          Real.log (fDPBUp r (X:ℝ))) /
          fDPBUp r (X:ℝ) :=
        div_le_div_of_nonneg_right hC' hu0.le
      _ = C/Real.log (fDPBUp r (X:ℝ)) := by
        field_simp
  have hright:Tendsto (fun X:ℕ ↦
      C/Real.log (fDPBUp r (X:ℝ)))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((Real.tendsto_log_atTop.comp
        (limFDPBUpNat r)).inv_tendsto_atTop.const_mul C)
  apply squeeze_zero'
  · exact Eventually.of_forall fun X ↦ by
      unfold fDTerCheMaj
      exact div_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  · exact hbound
  · exact hright
lemma limFDTerBloErr0 (r:ℕ) :
    Tendsto (fDTerBloErr r) atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall (fDTerBloErrNn r)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    exact fDTerBloErrLeChe hX
  · exact limFDTerCheMaj0 r
def fDAnaMaj (r X:ℕ):ℝ :=
  (∑ p ∈ fDPSet r X,
      relDgDen r p/(p:ℝ)) +
    fDFtErr r X +
    fDTerBloErr r X +
    fDUniErr r X
lemma limFDAnaMaj
    (r:ℕ) (hr:1 ≤ r) :
    Tendsto (fDAnaMaj r) atTop
      (𝓝 (fDBasDen r*fDPBMaiTer r)) := by
  have h := (((limFDRelPMas r).add
    (limFDFtErr0 r)).add
      (limFDTerBloErr0 r)).add
        (limFDUniErr0 r hr)
  simpa only [fDAnaMaj,add_zero] using! h
end
end FixedDepthDensity
end Erdos730
end

-- LimsupSeries
section
open Filter
open scoped Topology
namespace Erdos730.LimsupSeries
variable {ι κ:Type*} {f:Filter κ} [f.NeBot]
omit [f.NeBot] in
lemma isBouUndLeFinSum
    (s:Finset ι) (u:ι → κ → ℝ)
    (hbdd:∀ i ∈ s,IsBoundedUnder (· ≤ ·) f (u i)) :
    IsBoundedUnder (· ≤ ·) f (fun x ↦ ∑ i ∈ s,u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds (x := (0:ℝ))).isBoundedUnder_le
  | @insert i s hi ih =>
      have hiBdd := hbdd i (Finset.mem_insert_self i s)
      have hsBdd := ih fun j hj ↦ hbdd j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert,hi] using! isBoundedUnder_le_add hiBdd hsBdd
lemma limFinSumLeSumLim
    (s:Finset ι) (u:ι → κ → ℝ)
    (hnonneg:∀ i ∈ s,∀ x,0 ≤ u i x)
    (hbdd:∀ i ∈ s,IsBoundedUnder (· ≤ ·) f (u i)) :
    limsup (fun x ↦ ∑ i ∈ s,u i x) f ≤
      ∑ i ∈ s,limsup (u i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hiNonneg:∀ x,0 ≤ u i x :=
        hnonneg i (Finset.mem_insert_self i s)
      have hiLower:IsBoundedUnder (· ≥ ·) f (u i) := by
        exact isBoundedUnder_of ⟨0,hiNonneg⟩
      have hiBdd := hbdd i (Finset.mem_insert_self i s)
      let rest:κ → ℝ := fun x ↦ ∑ j ∈ s,u j x
      have hrestNonneg:∀ x,0 ≤ rest x := by
        intro x
        dsimp only [rest]
        exact Finset.sum_nonneg fun j hj ↦
          hnonneg j (Finset.mem_insert_of_mem hj) x
      have hrestCob:IsCoboundedUnder (· ≤ ·) f rest :=
        isCoboundedUnder_le_of_le f hrestNonneg
      have hrestBdd:IsBoundedUnder (· ≤ ·) f rest := by
        dsimp only [rest]
        exact isBouUndLeFinSum s u fun j hj ↦
          hbdd j (Finset.mem_insert_of_mem hj)
      have hadd := limsup_add_le (f := f) (u := u i) (v := rest)
        (h₁ := hiLower) (h₂ := hiBdd)
        (h₃ := hrestCob) (h₄ := hrestBdd)
      have hrest := ih
        (fun j hj ↦ hnonneg j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hbdd j (Finset.mem_insert_of_mem hj))
      have hrest':limsup rest f ≤
          ∑ j ∈ s,limsup (u j) f := by
        simpa only [rest] using hrest
      rw [Finset.sum_insert hi]
      calc
        limsup (fun x ↦ ∑ j ∈ insert i s,u j x) f =
            limsup (u i+rest) f := by
          apply limsup_congr
          exact Eventually.of_forall fun x ↦ by
            simp [rest,hi]
        _ ≤ limsup (u i) f+limsup rest f := hadd
        _ ≤ limsup (u i) f+∑ j ∈ s,limsup (u j) f := by
          exact add_le_add le_rfl hrest'
variable {term:ℕ → ℝ} {total:κ → ℝ} {band:ℕ → κ → ℝ}
  {tail:ℕ → κ → ℝ}
lemma limLeTsuOfFinDAndTl
    (htermNonneg:∀ r,0 ≤ term r)
    (htermSum:Summable term)
    (htotalNonneg:∀ x,0 ≤ total x)
    (hbandNonneg:∀ r x,0 ≤ band r x)
    (hbandBdd:∀ r,IsBoundedUnder (· ≤ ·) f (band r))
    (hbandLimsup:∀ r,limsup (band r) f ≤ term r)
    (htailNonneg:∀ R x,0 ≤ tail R x)
    (htailBdd:∀ R,IsBoundedUnder (· ≤ ·) f (tail R))
    (epsilon:ℕ → ℝ)
    (hepsilon:Tendsto epsilon atTop (𝓝 0))
    (htailLimsup:∀ R,limsup (tail R) f ≤ epsilon R)
    (hdecomp:∀ R,total ≤ᶠ[f]
      fun x ↦ (∑ r ∈ Finset.range R,band r x)+tail R x) :
    limsup total f ≤ ∑' r,term r := by
  have htotalCob:IsCoboundedUnder (· ≤ ·) f total :=
    isCoboundedUnder_le_of_le f htotalNonneg
  have hboundForall:∀ R,
      limsup total f ≤ (∑ r ∈ Finset.range R,term r)+epsilon R := by
    intro R
    let partialSum:κ → ℝ := fun x ↦ ∑ r ∈ Finset.range R,band r x
    have hpartialBdd:IsBoundedUnder (· ≤ ·) f partialSum := by
      dsimp only [partialSum]
      exact isBouUndLeFinSum (Finset.range R) band
        (fun r _ ↦ hbandBdd r)
    have hpartialLower:IsBoundedUnder (· ≥ ·) f partialSum := by
      exact isBoundedUnder_of ⟨0,fun x ↦ by
        dsimp only [partialSum]
        exact Finset.sum_nonneg fun r _ ↦ hbandNonneg r x⟩
    have htailCob:IsCoboundedUnder (· ≤ ·) f (tail R) :=
      isCoboundedUnder_le_of_le f (htailNonneg R)
    have hrhsBdd:IsBoundedUnder (· ≤ ·) f (partialSum+tail R) :=
      isBoundedUnder_le_add hpartialBdd (htailBdd R)
    have hmono:limsup total f ≤ limsup (partialSum+tail R) f := by
      apply limsup_le_limsup (hdecomp R) htotalCob hrhsBdd
    have hadd:limsup (partialSum+tail R) f ≤
        limsup partialSum f+limsup (tail R) f :=
      limsup_add_le (f := f) (u := partialSum) (v := tail R)
        (h₁ := hpartialLower) (h₂ := hpartialBdd)
        (h₃ := htailCob) (h₄ := htailBdd R)
    have hpartial:limsup partialSum f ≤
        ∑ r ∈ Finset.range R,limsup (band r) f := by
      dsimp only [partialSum]
      exact limFinSumLeSumLim (Finset.range R) band
        (fun r _ ↦ hbandNonneg r) (fun r _ ↦ hbandBdd r)
    calc
      limsup total f ≤ limsup (partialSum+tail R) f := hmono
      _ ≤ limsup partialSum f+limsup (tail R) f := hadd
      _ ≤ (∑ r ∈ Finset.range R,limsup (band r) f) +
          limsup (tail R) f := add_le_add hpartial le_rfl
      _ ≤ (∑ r ∈ Finset.range R,term r)+epsilon R := by
        exact add_le_add
          (Finset.sum_le_sum fun r _ ↦ hbandLimsup r)
          (htailLimsup R)
  have hpartialLe (R:ℕ) :
      (∑ r ∈ Finset.range R,term r) ≤ ∑' r,term r := by
    exact htermSum.sum_le_tsum (Finset.range R) fun r _ ↦ htermNonneg r
  have heventual:∀ᶠ R:ℕ in atTop,
      limsup total f ≤ (∑' r,term r)+epsilon R :=
    Eventually.of_forall fun R ↦
      (hboundForall R).trans
        (add_le_add (hpartialLe R) le_rfl)
  have hlimit:Tendsto (fun R:ℕ ↦ (∑' r,term r)+epsilon R)
      atTop (𝓝 (∑' r,term r)) := by
    have hconst:Tendsto (fun _:ℕ ↦ ∑' r,term r) atTop
        (𝓝 (∑' r,term r)) := tendsto_const_nhds
    simpa only [zero_add,add_zero] using hconst.add hepsilon
  exact ge_of_tendsto hlimit heventual
end Erdos730.LimsupSeries
end

-- LowerHalfFourier
section
namespace Erdos730.LowerHalfFourier
open DigitBoxes FixedDepthFourier
open scoped ZMod
noncomputable section
def loHfDgInt (p d:ℕ):Fin d → Finset ℕ :=
  fun _ ↦ Finset.range (hfDgCnt p)
def loHfTupVal {p d:ℕ}
    (x:DgTup (loHfDgInt p d)):ℕ :=
  Nat.ofDigits p (List.ofFn fun i:Fin d ↦ (x i:ℕ))
def loHfTupRes (p d:ℕ):Finset (ZMod (p^d)) :=
  (Finset.univ:Finset (DgTup (loHfDgInt p d))).image
    fun x ↦ (loHfTupVal x:ZMod (p^d))
lemma loHfTupLisMemFLenDs
    {p d:ℕ} (hp:3 ≤ p)
    (x:DgTup (loHfDgInt p d)) :
    List.ofFn (fun i:Fin d ↦ (x i:ℕ)) ∈
      List.fixedLengthDigits (one_lt_halfDigitCount hp) d := by
  rw [List.mem_fixedLengthDigits_iff (one_lt_halfDigitCount hp)]
  refine ⟨List.length_ofFn,?_⟩
  intro a ha
  rw [List.mem_ofFn'] at ha
  rcases ha with ⟨i,rfl⟩
  exact Finset.mem_range.mp (x i).property
lemma loHfTupValEqOfDs
    {p d:ℕ} (x:DgTup (loHfDgInt p d)) :
    loHfTupVal x =
      Nat.ofDigits p (List.ofFn fun i:Fin d ↦ (x i:ℕ)) := by
  rfl
lemma loHfTupValLtPow
    {p d:ℕ} (hp:3 ≤ p)
    (x:DgTup (loHfDgInt p d)) :
    loHfTupVal x < p^d := by
  rw [loHfTupValEqOfDs]
  have hmem := loHfTupLisMemFLenDs hp x
  have hdigits := (List.mem_fixedLengthDigits_iff
    (one_lt_halfDigitCount hp)).mp hmem
  have hlt := Nat.ofDigits_lt_base_pow_length (by omega) fun a ha ↦
    (hdigits.2 a ha).trans_le (hfDgCntLe (by omega))
  simpa [loHfTupVal,hdigits.1] using hlt
lemma loHfTupResSub (p d:ℕ) (hp:3 ≤ p) :
    loHfTupRes p d ⊆ loHfRes p d := by
  intro z hz
  rw [loHfTupRes,Finset.mem_image] at hz
  rcases hz with ⟨x,_hx,rfl⟩
  rw [loHfRes,Finset.mem_image]
  refine ⟨loHfTupVal x,?_,rfl⟩
  rw [loHfResNat,dif_pos (one_lt_halfDigitCount hp),
    Finset.mem_image]
  refine ⟨List.ofFn (fun i:Fin d ↦ (x i:ℕ)),
    loHfTupLisMemFLenDs hp x,?_⟩
  exact (loHfTupValEqOfDs x).symm
lemma loHfTupResMapInj
    {p d:ℕ} (hp:3 ≤ p) :
    Function.Injective
      (fun x:DgTup (loHfDgInt p d) ↦
        (loHfTupVal x:ZMod (p^d))) := by
  intro x y hxy
  have hxlt := loHfTupValLtPow hp x
  have hylt := loHfTupValLtPow hp y
  have hval := congrArg ZMod.val hxy
  have hnat:loHfTupVal x = loHfTupVal y := by
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hxlt,
      Nat.mod_eq_of_lt hylt] using hval
  have hlist:List.ofFn (fun i:Fin d ↦ (x i:ℕ)) =
      List.ofFn (fun i:Fin d ↦ (y i:ℕ)) := by
    apply Nat.ofDigits_inj_of_len_eq (by omega:1 < p)
      (by simp)
    · intro a ha
      have hmem := loHfTupLisMemFLenDs hp x
      exact ((List.mem_fixedLengthDigits_iff
        (one_lt_halfDigitCount hp)).mp hmem).2 a ha |>.trans_le
          (hfDgCntLe (by omega))
    · intro a ha
      have hmem := loHfTupLisMemFLenDs hp y
      exact ((List.mem_fixedLengthDigits_iff
        (one_lt_halfDigitCount hp)).mp hmem).2 a ha |>.trans_le
          (hfDgCntLe (by omega))
    · simpa only [← loHfTupValEqOfDs] using hnat
  have hfun:(fun i:Fin d ↦ (x i:ℕ)) =
      fun i:Fin d ↦ (y i:ℕ) := List.ofFn_injective hlist
  funext i
  exact Subtype.ext (congrFun hfun i)
lemma loHfTupResCd
    {p d:ℕ} (hp:3 ≤ p) :
    (loHfTupRes p d).card = hfDgCnt p^d := by
  rw [loHfTupRes,
    Finset.card_image_iff.mpr (loHfTupResMapInj hp).injOn,
    Finset.card_univ]
  change Fintype.card
      ((i:Fin d) → (loHfDgInt p d i)) =
    hfDgCnt p^d
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  simp [loHfDgInt]
lemma loHfTupResEqLoHfRes
    {p d:ℕ} (hp:3 ≤ p) :
    loHfTupRes p d = loHfRes p d := by
  apply Finset.eq_of_subset_of_card_le (loHfTupResSub p d hp)
  rw [loHfResCd hp,loHfTupResCd hp]
lemma loHfDgIntIsIv
    {p d:ℕ} (hp:3 ≤ p) :
    IsIvDgBox p (loHfDgInt p d) := by
  intro i
  refine ⟨0,hfDgCnt p,?_,hfDgCntLe (by omega)⟩
  change Finset.range (hfDgCnt p) =
    Finset.Ico 0 (0+hfDgCnt p)
  rw [Nat.zero_add,Finset.range_eq_Ico]
lemma loHfTupValCasEqSum
    {p d:ℕ} (x:DgTup (loHfDgInt p d)) :
    (loHfTupVal x:ZMod (p^d)) =
      ∑ i:Fin d,
        (((x i:ℕ)*p^(i:ℕ):ℕ):ZMod (p^d)) := by
  simp only [loHfTupVal,Nat.ofDigits_eq_sum_mapIdx,
    List.mapIdx_eq_ofFn,List.get_ofFn,List.length_ofFn,
    Fin.val_cast,List.sum_ofFn,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  congr 3
lemma dftFinIndEqPhaSum
    {Q:ℕ} [NeZero Q] (A:Finset (ZMod Q)) (h:ZMod Q) :
    ZMod.dft (finInd A) h =
      ∑ z ∈ A,ZMod.stdAddChar (-(z*h)) := by
  rw [ZMod.dft_apply]
  simp [finInd]
lemma loHfTupPhaEq
    {p d:ℕ} [NeZero (p^d)] (h:ZMod (p^d))
    (x:DgTup (loHfDgInt p d)) :
    ZMod.stdAddChar
        (-((loHfTupVal x:ZMod (p^d))*h)) =
      ZMod.stdAddChar
        (∑ i:Fin d,
          dgPha (loHfDgInt p d) h i (x i)) := by
  congr 1
  rw [loHfTupValCasEqSum]
  simp only [dgPha,Nat.cast_mul,Nat.cast_pow]
  rw [Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  ring
lemma dftLoHfResEqDgBoxFtCoe
    {p d:ℕ} [NeZero (p^d)] (hp:3 ≤ p) (h:ZMod (p^d)) :
    ZMod.dft (finInd (loHfRes p d)) h =
      dgBoxFtCoe (loHfDgInt p d) h := by
  rw [← loHfTupResEqLoHfRes hp,
    dftFinIndEqPhaSum,loHfTupRes]
  rw [Finset.sum_image (loHfTupResMapInj hp).injOn]
  simp only [dgBoxFtCoe]
  apply Finset.sum_congr rfl
  intro x _hx
  exact loHfTupPhaEq h x
lemma dftLoHfResL1Le
    {p d:ℕ} [NeZero (p^d)] (hp:3 ≤ p) :
    (∑ h:ZMod (p^d),
      ‖ZMod.dft (finInd (loHfRes p d)) h‖) ≤
      (p:ℝ)^d*(3+Real.log p)^d := by
  letI:NeZero p := ⟨by omega⟩
  simp_rw [dftLoHfResEqDgBoxFtCoe hp]
  exact dgBoxFtCoeIvL1Le (by omega)
    (loHfDgInt p d) (loHfDgIntIsIv hp)
end
end Erdos730.LowerHalfFourier
end

-- SmallPrimeDepth
section
namespace Erdos730.SmallPrimeDepth
open BranchEvents RangeAssembly
noncomputable section
def smPD (p X:ℕ):ℕ := Nat.log p X-1
lemma smPDSpe
    {p X:ℕ} (hp:p.Prime) (hX:0 < X) (hpSmall:p ≤ Nat.sqrt X) :
    1 ≤ smPD p X ∧
      p^(smPD p X+1) ≤ X ∧
      X < p^(smPD p X+2) := by
  have hp2:p^2 ≤ X := by
    rw [pow_two]
    exact Nat.le_sqrt.mp hpSmall
  have hlog2:2 ≤ Nat.log p X :=
    Nat.le_log_of_pow_le hp.one_lt hp2
  have hpowLow:p^Nat.log p X ≤ X :=
    Nat.pow_log_le_self p hX.ne'
  have hpowHigh:X < p^(Nat.log p X).succ :=
    Nat.lt_pow_succ_log_self hp.one_lt X
  unfold smPD
  constructor
  · omega
  constructor
  · have hexp:Nat.log p X-1+1 = Nat.log p X := by omega
    rw [hexp]
    exact hpowLow
  · have hexp:Nat.log p X-1+2 = (Nat.log p X).succ := by omega
    rw [hexp]
    exact hpowHigh
noncomputable def lcSmPDWsUT (X r:ℕ) :
    Finset LcBrW :=
  (lcSmPWsUT X (Nat.sqrt X)).filter fun w ↦
    smPD (lcWP w) X = r
noncomputable def lcSmPDTlWsUT (X R:ℕ) :
    Finset LcBrW :=
  (lcSmPWsUT X (Nat.sqrt X)).filter fun w ↦
    R ≤ smPD (lcWP w) X
@[simp] lemma memLcSmPDWsUT
    {X r:ℕ} {w:LcBrW} :
    w ∈ lcSmPDWsUT X r ↔
      w ∈ lcSmPWsUT X (Nat.sqrt X) ∧
        smPD (lcWP w) X = r := by
  simp [lcSmPDWsUT]
@[simp] lemma memLcSmPDTlWsUT
    {X R:ℕ} {w:LcBrW} :
    w ∈ lcSmPDTlWsUT X R ↔
      w ∈ lcSmPWsUT X (Nat.sqrt X) ∧
        R ≤ smPD (lcWP w) X := by
  simp [lcSmPDTlWsUT]
lemma lcSmPWsDUniTl (X R:ℕ) :
    lcSmPWsUT X (Nat.sqrt X) =
      (Finset.range R).biUnion
          (lcSmPDWsUT X) ∪
        lcSmPDTlWsUT X R := by
  classical
  ext w
  constructor
  · intro hw
    by_cases hdepth:smPD (lcWP w) X < R
    · apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      exact ⟨smPD (lcWP w) X,
        Finset.mem_range.mpr hdepth,
        memLcSmPDWsUT.mpr ⟨hw,rfl⟩⟩
    · apply Finset.mem_union_right
      exact memLcSmPDTlWsUT.mpr
        ⟨hw,Nat.le_of_not_gt hdepth⟩
  · intro hw
    rcases Finset.mem_union.mp hw with hfinite | htail
    · rcases Finset.mem_biUnion.mp hfinite with ⟨r,_hr,hw⟩
      exact (memLcSmPDWsUT.mp hw).1
    · exact (memLcSmPDTlWsUT.mp htail).1
lemma lcSmPWsCdLeDSumAddTl (X R:ℕ) :
    (lcSmPWsUT X (Nat.sqrt X)).card ≤
      (∑ r ∈ Finset.range R,
        (lcSmPDWsUT X r).card) +
        (lcSmPDTlWsUT X R).card := by
  rw [lcSmPWsDUniTl X R]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_biUnion_le le_rfl)
def nSmPDWCnt (r X:ℕ):ℝ :=
  ((lcSmPDWsUT X r).card:ℝ)/(X:ℝ)
def nSmPDTlWCnt (R X:ℕ):ℝ :=
  ((lcSmPDTlWsUT X R).card:ℝ)/(X:ℝ)
lemma nSmPDWCntNn (r X:ℕ) :
    0 ≤ nSmPDWCnt r X := by
  unfold nSmPDWCnt
  positivity
lemma nSmPDTlWCntNn (R X:ℕ) :
    0 ≤ nSmPDTlWCnt R X := by
  unfold nSmPDTlWCnt
  positivity
lemma nSmPWCntLeDSumAddTl (X R:ℕ) :
    nSmPWCnt X ≤
      (∑ r ∈ Finset.range R,nSmPDWCnt r X) +
        nSmPDTlWCnt R X := by
  have hcard := lcSmPWsCdLeDSumAddTl X R
  have hcast :
      ((lcSmPWsUT X (Nat.sqrt X)).card:ℝ) ≤
        (∑ r ∈ Finset.range R,
          ((lcSmPDWsUT X r).card:ℝ)) +
          ((lcSmPDTlWsUT X R).card:ℝ) := by
    exact_mod_cast hcard
  unfold nSmPWCnt
    nSmPDWCnt
    nSmPDTlWCnt
  rw [← Finset.sum_div]
  simpa only [add_div] using
    (div_le_div_of_nonneg_right hcast (Nat.cast_nonneg X))
end
end Erdos730.SmallPrimeDepth
end

-- SmallPrimeTail
section
open Filter
open scoped Topology
namespace Erdos730.SmallPrimeTail
open Erdos730.FullDensity
noncomputable section
def uniDMaiTer (r:ℕ):ℝ :=
  (2/3:ℝ)^r*fDPBMaiTer r
def uniDMaiTl (R:ℕ):ℝ :=
  ∑' n:ℕ,uniDMaiTer (n+R)
lemma fDPBMaiTerNn (r:ℕ) :
    0 ≤ fDPBMaiTer r := by
  unfold fDPBMaiTer
  have hden:(0:ℝ) < (r+1:ℕ) := by positivity
  apply Real.log_nonneg
  rw [le_div_iff₀ hden]
  push_cast
  norm_num
lemma fDPBMaiTerLe1 (r:ℕ) :
    fDPBMaiTer r ≤ 1 := by
  exact (Erdos730.logDenRatLeInvSuc r).trans <| by
    have hden:(0:ℝ) < (r+1:ℕ) := by positivity
    exact (div_le_one hden).2 (by norm_num)
lemma uniDMaiTerNn (r:ℕ) :
    0 ≤ uniDMaiTer r := by
  exact mul_nonneg (pow_nonneg (by norm_num) r)
    (fDPBMaiTerNn r)
lemma uniDMaiTerLeGeo (r:ℕ) :
    uniDMaiTer r ≤ (2/3:ℝ)^r := by
  unfold uniDMaiTer
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (fDPBMaiTerLe1 r) (pow_nonneg (by norm_num) r)
lemma uniDMaiTerSum:Summable uniDMaiTer := by
  exact Summable.of_nonneg_of_le uniDMaiTerNn
    uniDMaiTerLeGeo
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
lemma uniDMaiTlNn (R:ℕ):0 ≤ uniDMaiTl R := by
  unfold uniDMaiTl
  exact tsum_nonneg fun n ↦ uniDMaiTerNn (n+R)
lemma uniDMaiTlLe (R:ℕ) :
    uniDMaiTl R ≤ 3*(2/3:ℝ)^R := by
  have hgeom:Summable (fun n:ℕ ↦ (2/3:ℝ)^(n+R)) := by
    simpa only [pow_add,mul_comm] using
      (summable_geometric_of_lt_one (by norm_num:(0:ℝ) ≤ 2/3)
        (by norm_num:(2:ℝ)/3 < 1)).mul_left ((2/3:ℝ)^R)
  have hmain:Summable (fun n:ℕ ↦ uniDMaiTer (n+R)) :=
    hgeom.of_nonneg_of_le
      (fun n ↦ uniDMaiTerNn (n+R))
      (fun n ↦ uniDMaiTerLeGeo (n+R))
  calc
    uniDMaiTl R ≤ ∑' n:ℕ,(2/3:ℝ)^(n+R) := by
      unfold uniDMaiTl
      exact hmain.tsum_le_tsum
        (fun n ↦ uniDMaiTerLeGeo (n+R)) hgeom
    _ = 3*(2/3:ℝ)^R := by
      calc
        (∑' n:ℕ,(2/3:ℝ)^(n+R)) =
            ∑' n:ℕ,(2/3:ℝ)^n*(2/3:ℝ)^R := by
          congr 1
          funext n
          rw [pow_add]
        _ = (∑' n:ℕ,(2/3:ℝ)^n)*(2/3:ℝ)^R :=
          tsum_mul_right
        _ = 3*(2/3:ℝ)^R := by
          rw [tsum_geometric_of_norm_lt_one
            (by norm_num:‖(2/3:ℝ)‖ < 1)]
          norm_num
lemma uniDMaiSumIcoLeTl (R J:ℕ) :
    (∑ r ∈ Finset.Ico R J,uniDMaiTer r) ≤
      uniDMaiTl R := by
  have hshift:Summable (fun n:ℕ ↦ uniDMaiTer (n+R)) :=
    uniDMaiTerSum.comp_injective
      (fun _ _ h ↦ Nat.add_right_cancel h)
  rw [Finset.sum_Ico_eq_sum_range]
  unfold uniDMaiTl
  simpa only [add_comm] using
    hshift.sum_le_tsum (Finset.range (J-R))
      (fun n _ ↦ uniDMaiTerNn (n+R))
lemma limUniDMaiTl0 :
    Tendsto uniDMaiTl atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall uniDMaiTlNn
  · exact Eventually.of_forall uniDMaiTlLe
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ) ≤ 2/3)
        (by norm_num:(2:ℝ)/3 < 1)).const_mul 3
def movDLog (X:ℕ):ℕ := Nat.log 3 (Nat.sqrt X)
def deeBMaj (X:ℕ):ℝ :=
  (2/3:ℝ)^(movDLog X-1) *
    invPSum (Nat.sqrt X)
lemma limNatSqrAtTop:Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨N*N,fun X hX ↦ ?_⟩
  exact Nat.le_sqrt.mpr hX
lemma limNatLog3AtTop :
    Tendsto (Nat.log 3) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨3^N,fun X hX ↦ ?_⟩
  exact Nat.le_log_of_pow_le (by norm_num) hX
lemma limMovDLogAtTop :
    Tendsto movDLog atTop atTop := by
  exact limNatLog3AtTop.comp limNatSqrAtTop
def deeDCon (m:ℕ):ℝ :=
  (2/3:ℝ)^(m-1) *
    (1+((m+1:ℕ):ℝ)*Real.log 3)
lemma limDeeDCon0 :
    Tendsto deeDCon atTop (𝓝 0) := by
  let q:ℝ := 2/3
  have hq0:0 ≤ q := by norm_num [q]
  have hq1:q < 1 := by norm_num [q]
  have hpow:Tendsto (fun m:ℕ ↦ q^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hmulpow:Tendsto (fun m:ℕ ↦ (m:ℝ)*q^m)
      atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hq0 hq1
  have hinside:Tendsto (fun m:ℕ ↦
      q^m*(1+((m+1:ℕ):ℝ)*Real.log 3))
      atTop (𝓝 0) := by
    have hsum := hpow.add ((hmulpow.add hpow).const_mul (Real.log 3))
    convert hsum using 1
    · funext m
      push_cast
      ring
    · simp
  have hscaled := hinside.const_mul ((q^1)⁻¹)
  have hscaled':Tendsto (fun m:ℕ ↦
      (q^1)⁻¹ *
        (q^m*(1+((m+1:ℕ):ℝ)*Real.log 3)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hscaled
  apply hscaled'.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  unfold deeDCon
  rw [pow_sub₀ q (by norm_num [q]) hm]
  norm_num [q]
  ring
lemma deeBMajNn (X:ℕ) :
    0 ≤ deeBMaj X := by
  unfold deeBMaj
  exact mul_nonneg (pow_nonneg (by norm_num) _)
    (invPSumNn _)
lemma deeBMajLeCon
    {X:ℕ} (hX:9 ≤ X) :
    deeBMaj X ≤ deeDCon (movDLog X) := by
  let N := Nat.sqrt X
  let m := Nat.log 3 N
  have hN3:3 ≤ N := by
    dsimp only [N]
    apply Nat.le_sqrt.mpr
    norm_num1
    exact hX
  have hNpos:0 < N := by omega
  have hm1:1 ≤ m := by
    dsimp only [m]
    exact Nat.le_log_of_pow_le (by norm_num) hN3
  have hNpow:N < 3^(m+1) := by
    dsimp only [m]
    simpa only [Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self (by norm_num:1 < 3) N
  have hlogN:Real.log N < ((m+1:ℕ):ℝ)*Real.log 3 := by
    have hcast:(N:ℝ) < ((3^(m+1):ℕ):ℝ) := by
      exact_mod_cast hNpow
    have hlog := Real.strictMonoOn_log
      (show (N:ℝ) ∈ Set.Ioi 0 by
        rw [Set.mem_Ioi]
        exact_mod_cast hNpos)
      (show ((3^(m+1):ℕ):ℝ) ∈ Set.Ioi 0 by
        rw [Set.mem_Ioi]
        positivity)
      hcast
    rw [Nat.cast_pow,Real.log_pow] at hlog
    simpa [mul_comm] using hlog
  have hrec:invPSum N ≤
      1+((m+1:ℕ):ℝ)*Real.log 3 :=
    (invPSumLe1AddLog N).trans
      (add_le_add le_rfl hlogN.le)
  unfold deeBMaj deeDCon movDLog
  change (2/3:ℝ)^(m-1)*invPSum N ≤
    (2/3:ℝ)^(m-1) *
      (1+((m+1:ℕ):ℝ)*Real.log 3)
  exact mul_le_mul_of_nonneg_left hrec (pow_nonneg (by norm_num) _)
lemma limDeeBMaj0 :
    Tendsto deeBMaj atTop (𝓝 0) := by
  have hcontrol:Tendsto
      (fun X ↦ deeDCon (movDLog X)) atTop (𝓝 0) :=
    limDeeDCon0.comp limMovDLogAtTop
  apply squeeze_zero'
  · exact Eventually.of_forall deeBMajNn
  · filter_upwards [eventually_ge_atTop 9] with X hX
    exact deeBMajLeCon hX
  · exact hcontrol
def uniMerWei (r:ℕ):ℝ :=
  (2/3:ℝ)^r*((r+2:ℕ):ℝ)
def uniMerWeiSer:ℝ :=
  ∑' r:ℕ,uniMerWei r
lemma uniMerWeiNn (r:ℕ) :
    0 ≤ uniMerWei r := by
  unfold uniMerWei
  positivity
lemma uniMerWeiSum :
    Summable uniMerWei := by
  have hq:‖(2/3:ℝ)‖ < 1 := by norm_num
  have hlinear:Summable (fun r:ℕ ↦
      (r:ℝ)*(2/3:ℝ)^r) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq)
  have hconst:Summable (fun r:ℕ ↦
      2*(2/3:ℝ)^r) :=
    (summable_geometric_of_norm_lt_one hq).mul_left 2
  convert hlinear.add hconst using 1
  funext r
  unfold uniMerWei
  push_cast
  ring
def uniMerErrMaj (X:ℕ):ℝ :=
  2*invPMerErrC*uniMerWeiSer /
    Real.log (X:ℝ)
lemma limUniMerErrMaj0 :
    Tendsto uniMerErrMaj atTop (𝓝 0) := by
  have hlogInv:Tendsto (fun X:ℕ ↦ (Real.log (X:ℝ))⁻¹)
      atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop.comp
      tendsto_natCast_atTop_atTop
  have hscaled := hlogInv.const_mul
    (2*invPMerErrC*uniMerWeiSer)
  simpa only [uniMerErrMaj,div_eq_mul_inv,mul_zero] using! hscaled
lemma weiFDInvPBLe
    (r:ℕ) {X:ℝ} (hX:1 < X)
    (hlower:2 ≤ fDPBLo r X) :
    (2/3:ℝ)^r*fDInvPB r X ≤
      uniDMaiTer r +
        (2*invPMerErrC/Real.log X) *
          uniMerWei r := by
  have hband := fDInvPBLe r hX hlower
  have hq:0 ≤ (2/3:ℝ)^r := pow_nonneg (by norm_num) r
  calc
    (2/3:ℝ)^r*fDInvPB r X ≤
        (2/3:ℝ)^r *
          (fDPBMaiTer r +
            2*invPMerErrC *
              (((r+2:ℕ):ℝ))/Real.log X) :=
      mul_le_mul_of_nonneg_left hband hq
    _ = uniDMaiTer r +
        (2*invPMerErrC/Real.log X) *
          uniMerWei r := by
      unfold uniDMaiTer uniMerWei
      ring
lemma weiFDBSumLeMaiAddErr
    (s:Finset ℕ) {X:ℕ} (hX:1 < X)
    (hlower:∀ r ∈ s,
      2 ≤ fDPBLo r (X:ℝ)) :
    (∑ r ∈ s,
      (2/3:ℝ)^r*fDInvPB r (X:ℝ)) ≤
      (∑ r ∈ s,uniDMaiTer r) +
        uniMerErrMaj X := by
  let coeff:ℝ :=
    2*invPMerErrC/Real.log (X:ℝ)
  have hlog:0 < Real.log (X:ℝ) :=
    Real.log_pos (by exact_mod_cast hX)
  have hcoeff:0 ≤ coeff := by
    dsimp only [coeff]
    positivity [invPMerErrCPos]
  have hsumWeight :
      (∑ r ∈ s,uniMerWei r) ≤
        uniMerWeiSer := by
    unfold uniMerWeiSer
    exact uniMerWeiSum.sum_le_tsum s
      (fun r _ ↦ uniMerWeiNn r)
  calc
    (∑ r ∈ s,
        (2/3:ℝ)^r*fDInvPB r (X:ℝ)) ≤
        ∑ r ∈ s,(uniDMaiTer r +
          coeff*uniMerWei r) := by
      apply Finset.sum_le_sum
      intro r hr
      exact weiFDInvPBLe r
        (by exact_mod_cast hX) (hlower r hr)
    _ = (∑ r ∈ s,uniDMaiTer r) +
        coeff*∑ r ∈ s,uniMerWei r := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ (∑ r ∈ s,uniDMaiTer r) +
        coeff*uniMerWeiSer := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsumWeight hcoeff)
    _ = (∑ r ∈ s,uniDMaiTer r) +
        uniMerErrMaj X := by
      unfold uniMerErrMaj
      dsimp only [coeff]
      ring
end
end Erdos730.SmallPrimeTail
end

-- SmallPrimeEvents
section
open Filter Finset
open scoped Topology
namespace Erdos730.SmallPrimeEvents
open BranchEvents DensityEvents DigitBoxes FullDensity FullDensityCore
open FiniteBlockCount FixedDepthDensity FixedDepthFourier
open HigherPowerEvents KummerTransition LimsupSeries RangeAssembly
open LowerHalfFourier
open SmallPrimeDepth SmallPrimeTail
noncomputable section
lemma cdFilRanCasLeComBloAddTer
    (N P:ℕ) (accept:ℕ → Prop) [DecidablePred accept]
    (hP:0 < P) (main D:ℝ) (hmain:0 ≤ main) (hD:1 ≤ D)
    (hblock:∀ k:ℕ,
      (((Finset.range P).filter fun t ↦ accept (t+P*k)).card:ℝ) ≤
        main+D) :
    (((Finset.range N).filter accept).card:ℝ) ≤
      ((N/P:ℕ):ℝ)*(main+2*D)+P := by
  let B:ℕ := ⌈main+D⌉₊
  have hsum0:0 ≤ main+D := by linarith
  have hblockNat (k:ℕ) :
      ((Finset.range P).filter fun t ↦ accept (t+P*k)).card ≤ B := by
    have hreal := (hblock k).trans (Nat.le_ceil (main+D))
    exact_mod_cast hreal
  have hnat := cdFilRanLeComBloAddTer
    N P B accept hP hblockNat
  have hB:(B:ℝ) ≤ main+2*D := by
    have hceil := (Nat.ceil_lt_add_one hsum0).le
    dsimp only [B]
    linarith
  calc
    (((Finset.range N).filter accept).card:ℝ) ≤
        (((N/P)*B+P:ℕ):ℝ) := by exact_mod_cast hnat
    _ = ((N/P:ℕ):ℝ)*(B:ℝ)+(P:ℝ) := by
      push_cast
      ring
    _ ≤ ((N/P:ℕ):ℝ)*(main+2*D)+P := by
      gcongr
def fDNatAlp:ℕ := 84591927504
lemma fDNatAlpIntCas :
    (fDNatAlp:ℤ) = comQuaCoe := by
  norm_num [fDNatAlp,comQuaCoe,
    ObstructionMaps.Tz_eq]
lemma larPNotDvdFDNatAlp
    {p:ℕ} (hp:p.Prime) (hp43:43 < p) :
    ¬p ∣ fDNatAlp := by
  intro h
  have hfac:fDNatAlp =
      2^4*3^5*7*41^2*43^2 := by
    norm_num [fDNatAlp]
  rw [hfac] at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · have hp2 := hp.dvd_of_dvd_pow h
          have := Nat.le_of_dvd (by norm_num:0 < 2) hp2
          omega
        · have hp3 := hp.dvd_of_dvd_pow h
          have := Nat.le_of_dvd (by norm_num:0 < 3) hp3
          omega
      · have := Nat.le_of_dvd (by norm_num:0 < 7) h
        omega
    · have hp41 := hp.dvd_of_dvd_pow h
      have := Nat.le_of_dvd (by norm_num:0 < 41) hp41
      omega
  · have hp43' := hp.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by norm_num:0 < 43) hp43'
    omega
def fDNatBet (p r:ℕ) (L:Branch) (c₀:ℕ):ℕ :=
  ((p:ZMod (p^(2*r))) *
      (brPadLin L p 1 c₀:ZMod (p^(2*r))) +
    (brResCoe L:ZMod (p^(2*r)))).val
def fDNatGam
    (p r:ℕ) (L:Branch) (s c₀:ℕ):ℕ :=
  ((brTesVal L s c₀:ℕ):ZMod (p^(2*r))).val
lemma fDNatAlpCas
    {p r:ℕ} [NeZero p] :
    (fDNatAlp:ZMod (p^(2*r))) =
      (brPadQua p 1:ZMod (p^(2*r))) := by
  rw [show (fDNatAlp:ZMod (p^(2*r))) =
      ((fDNatAlp:ℤ):ZMod (p^(2*r))) by
    norm_num]
  rw [fDNatAlpIntCas]
  simp [brPadQua]
lemma fDNatBetCas
    {p r:ℕ} [NeZero p] (L:Branch) (c₀:ℕ) :
    (fDNatBet p r L c₀:ZMod (p^(2*r))) =
      (p:ZMod (p^(2*r))) *
          (brPadLin L p 1 c₀:ZMod (p^(2*r))) +
        (brResCoe L:ZMod (p^(2*r))) := by
  exact ZMod.natCast_zmod_val _
lemma fDNatGamCas
    {p r:ℕ} [NeZero p] (L:Branch) (s c₀:ℕ) :
    (fDNatGam p r L s c₀:ZMod (p^(2*r))) =
      (brTesVal L s c₀:ZMod (p^(2*r))) := by
  exact ZMod.natCast_zmod_val _
lemma pNotDvdFDNatBet
    {L:Branch} {x p a d r c₀:ℕ}
    (hr:1 ≤ r) (hlocal:LcBrObs L x p a d) :
    ¬p ∣ fDNatBet p r L c₀ := by
  letI:NeZero p := ⟨hlocal.1.ne_zero⟩
  let Q:ℕ := p^(2*r)
  have hunitResidual :
      IsUnit (brResCoe L:ZMod Q) := by
    simpa only [Q] using
      (brResCoeIsUni (r := 2*r) hlocal)
  have hnil:IsNilpotent
      ((p:ZMod Q)*(brPadLin L p 1 c₀:ZMod Q)) :=
    zmoPMulIsNil _
  have hunitSum:IsUnit
      ((p:ZMod Q)*(brPadLin L p 1 c₀:ZMod Q) +
        (brResCoe L:ZMod Q)) :=
    hnil.isUnit_add_right_of_commute hunitResidual (Commute.all _ _)
  have hunitBeta :
      IsUnit (fDNatBet p r L c₀:ZMod Q) := by
    rw [show
      (fDNatBet p r L c₀:ZMod Q) =
        (p:ZMod Q)*(brPadLin L p 1 c₀:ZMod Q) +
          (brResCoe L:ZMod Q) by
      simpa only [Q] using fDNatBetCas L c₀]
    exact hunitSum
  have hcop:Nat.Coprime (fDNatBet p r L c₀) Q :=
    (ZMod.isUnit_iff_coprime _ _).1 hunitBeta
  intro hdiv
  have hpQ:p ∣ Q := by
    dsimp only [Q]
    exact dvd_pow_self p (by omega)
  have hpgcd:p ∣ Nat.gcd (fDNatBet p r L c₀) Q :=
    Nat.dvd_gcd hdiv hpQ
  rw [hcop.gcd_eq_one] at hpgcd
  exact hlocal.1.ne_one (Nat.dvd_one.mp hpgcd)
lemma padBrMapEqFDQua
    {p r:ℕ} [NeZero p] (L:Branch) (s c₀:ℕ)
    (k:ZMod (p^(2*r))) :
    padBrMap (p:ZMod (p^(2*r)))
        (brPadQua p 1:ZMod (p^(2*r)))
        (brPadLin L p 1 c₀:ZMod (p^(2*r)))
        (brResCoe L:ZMod (p^(2*r)))
        (brTesVal L s c₀:ZMod (p^(2*r))) k =
      fDQua
        (fDNatAlp:ZMod (p^(2*r)))
        (fDNatBet p r L c₀:ZMod (p^(2*r)))
        (fDNatGam p r L s c₀:ZMod (p^(2*r))) k := by
  rw [fDNatAlpCas,fDNatBetCas,
    fDNatGamCas]
  simp only [padBrMap,fDQua]
def smPBPri (X r:ℕ):Finset ℕ :=
  (Finset.Icc 2 (Nat.sqrt X)).filter fun p ↦
    p.Prime ∧ smPD p X = r
def smPTlPri (X R:ℕ):Finset ℕ :=
  (Finset.Icc 2 (Nat.sqrt X)).filter fun p ↦
    p.Prime ∧ R ≤ smPD p X
@[simp] lemma memSmPBPri {X r p:ℕ} :
    p ∈ smPBPri X r ↔
      2 ≤ p ∧ p ≤ Nat.sqrt X ∧ p.Prime ∧
        smPD p X = r := by
  simp [smPBPri,and_assoc]
@[simp] lemma memSmPTlPri {X R p:ℕ} :
    p ∈ smPTlPri X R ↔
      2 ≤ p ∧ p ≤ Nat.sqrt X ∧ p.Prime ∧
        R ≤ smPD p X := by
  simp [smPTlPri,and_assoc]
abbrev SmPKey := Σ _L:Branch,Σ _p:ℕ,ℕ
def smPWKey (w:LcBrW):SmPKey :=
  ⟨lcWBr w,
    ⟨lcWP w,lcWPar w⟩⟩
def smPKey (X:ℕ) (s:Finset ℕ):Finset SmPKey :=
  (Finset.univ:Finset Branch).sigma fun L ↦
    s.sigma fun p ↦ lcHiPwFib X L p 1
lemma smPKeyCd (X:ℕ) (s:Finset ℕ) :
    (smPKey X s).card =
      ∑ L:Branch,∑ p ∈ s,(lcHiPwFib X L p 1).card := by
  simp [smPKey,Finset.card_sigma]
lemma smPDWKeyMapT (X r:ℕ) :
    Set.MapsTo smPWKey
      (lcSmPDWsUT X r:Set LcBrW)
      (smPKey X (smPBPri X r):Set SmPKey) := by
  intro w hw
  rcases memLcSmPDWsUT.mp hw with ⟨hsmall,hdepth⟩
  rcases Finset.mem_filter.mp hsmall with ⟨hledger,ha,hpSmall⟩
  have hlocal := memLcBrWsUT.mp hledger
  have hx:lcWPar w ∈ parRan X :=
    (memWBox.mp hlocal.1).1
  change smPWKey w ∈
    smPKey X (smPBPri X r)
  rw [smPKey]
  simp only [smPWKey,Finset.mem_sigma,Finset.mem_univ,
    true_and]
  constructor
  · exact memSmPBPri.mpr
      ⟨hlocal.2.1.two_le,hpSmall,hlocal.2.1,hdepth⟩
  · exact memLcHiPwFib.mpr
      ⟨hx,⟨lcWCof w,by simpa [ha] using hlocal.2⟩⟩
lemma smPTlWKeyMapT (X R:ℕ) :
    Set.MapsTo smPWKey
      (lcSmPDTlWsUT X R:Set LcBrW)
      (smPKey X (smPTlPri X R):Set SmPKey) := by
  intro w hw
  rcases memLcSmPDTlWsUT.mp hw with
    ⟨hsmall,hdepth⟩
  rcases Finset.mem_filter.mp hsmall with ⟨hledger,ha,hpSmall⟩
  have hlocal := memLcBrWsUT.mp hledger
  have hx:lcWPar w ∈ parRan X :=
    (memWBox.mp hlocal.1).1
  change smPWKey w ∈
    smPKey X (smPTlPri X R)
  rw [smPKey]
  simp only [smPWKey,Finset.mem_sigma,Finset.mem_univ,
    true_and]
  constructor
  · exact memSmPTlPri.mpr
      ⟨hlocal.2.1.two_le,hpSmall,hlocal.2.1,hdepth⟩
  · exact memLcHiPwFib.mpr
      ⟨hx,⟨lcWCof w,by simpa [ha] using hlocal.2⟩⟩
lemma smPWKeyInjOn (X:ℕ) :
    Set.InjOn smPWKey
      (lcSmPWsUT X (Nat.sqrt X) :
        Set LcBrW) := by
  rintro ⟨L,x,p,a,d⟩ hw ⟨K,y,q,b,e⟩ hv hkey
  have hL:L = K := congrArg (fun z:SmPKey ↦ z.1) hkey
  have hpq:p = q := congrArg (fun z:SmPKey ↦ z.2.1) hkey
  have hxy:x = y := congrArg (fun z:SmPKey ↦ z.2.2) hkey
  subst K
  subst q
  subst y
  have hwa := (Finset.mem_filter.mp hw).2.1
  have hvb := (Finset.mem_filter.mp hv).2.1
  change a = 1 at hwa
  change b = 1 at hvb
  subst a
  subst b
  have hwd := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hw).1).2.2.2.1.2.1
  have hve := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hv).1).2.2.2.1.2.1
  change brVal L x = p^1*d at hwd
  change brVal L x = p^1*e at hve
  have hp:0 < p := (memLcBrWsUT.mp
    (Finset.mem_filter.mp hw).1).2.1.pos
  have hde:d = e := by
    apply Nat.mul_left_cancel hp
    simpa using hwd.symm.trans hve
  subst e
  rfl
lemma lcSmPDWsCdLeKey (X r:ℕ) :
    (lcSmPDWsUT X r).card ≤
      (smPKey X (smPBPri X r)).card := by
  apply Finset.card_le_card_of_injOn smPWKey
      (smPDWKeyMapT X r)
  exact smPWKeyInjOn X |>.mono fun _ hw ↦
    (memLcSmPDWsUT.mp hw).1
lemma lcSmPDTlWsCdLeKey (X R:ℕ) :
    (lcSmPDTlWsUT X R).card ≤
      (smPKey X (smPTlPri X R)).card := by
  apply Finset.card_le_card_of_injOn smPWKey
      (smPTlWKeyMapT X R)
  exact smPWKeyInjOn X |>.mono fun _ hw ↦
    (memLcSmPDTlWsUT.mp hw).1
lemma lcSmPDWs0EqEmp (X:ℕ) :
    lcSmPDWsUT X 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rcases memLcSmPDWsUT.mp hw with
    ⟨hsmall,hdepth⟩
  rcases Finset.mem_filter.mp hsmall with ⟨hlocal,_ha,hpSmall⟩
  have hlocal' := memLcBrWsUT.mp hlocal
  have hX:0 < X := by
    have hx := memParRan.mp (memWBox.mp hlocal'.1).1
    omega
  have hdepthPos :=
    (smPDSpe hlocal'.2.1 hX hpSmall).1
  omega
@[simp] lemma nSmPDWCnt0 (X:ℕ) :
    nSmPDWCnt 0 X = 0 := by
  simp [nSmPDWCnt,
    lcSmPDWs0EqEmp]
lemma hiPwD1EqSmPD (p X:ℕ) :
    hiPwD p 1 X = smPD p X := by
  simp [hiPwD,smPD,Nat.log_div_base]
lemma hiPwRhoLe2Thi
    {p:ℕ} (hp3:3 ≤ p):hiPwRho p ≤ (2/3:ℝ) := by
  unfold hiPwRho
  have hp0:(0:ℝ) < p := by positivity
  have hp3R:(3:ℝ) ≤ p := by exact_mod_cast hp3
  rw [div_le_iff₀ (by positivity:(0:ℝ) < 2*p)]
  push_cast
  norm_num
  linarith
lemma lcSmPFibNLeUni
    {X p r:ℕ} {L:Branch}
    (hX:0 < X) (hp:p.Prime) (hp2:p ≠ 2)
    (hpSmall:p ≤ Nat.sqrt X)
    (hr:smPD p X = r) :
    ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ) ≤
      (3/(p:ℝ))*(2/3:ℝ)^r := by
  have hp3:3 ≤ p :=
    Nat.succ_le_iff.mpr (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  let U:ℕ := X/p
  let P:ℕ := p^r
  let H:ℕ := hfDgCnt p
  let B:ℕ := (lcHiPwFib X L p 1).card
  have hspec := smPDSpe hp hX hpSmall
  have hr1:1 ≤ r := by simpa [hr] using hspec.1
  have hPX:p*P ≤ X := by
    simpa [P,hr,pow_succ',Nat.add_comm,Nat.add_left_comm,
      Nat.add_assoc] using hspec.2.1
  have hPPos:0 < P := pow_pos hp.pos r
  have hPleU:P ≤ U := by
    rw [Nat.le_div_iff_mul_le hp.pos]
    simpa [P,mul_comm] using hPX
  have hDPos:0 < U/P := Nat.div_pos hPleU hPPos
  have hcoeff:(U+1)/P+1 ≤ 3*(U/P) := by
    have hs := HigherPowerEvents.sucDivLeDivAdd1 U P
    omega
  have hblock:B ≤ ((U+1)/P+1)*H^r := by
    have h := lcHiPwFibCdLeBlo
      (X := X) (p := p) (a := 1) (L := L)
    simpa [B,U,P,H,hiPwD1EqSmPD,hr]
      using h
  have hUP:(U/P)*P ≤ U := Nat.div_mul_le_self U P
  have hpU:p*U ≤ X := by
    simpa [U,mul_comm] using Nat.div_mul_le_self X p
  have hnat:B*p*P ≤ 3*X*H^r := by
    calc
      B*p*P ≤
          (((U+1)/P+1)*H^r)*p*P :=
        Nat.mul_le_mul_right P (Nat.mul_le_mul_right p hblock)
      _ ≤ (3*(U/P)*H^r)*p*P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right p
          (Nat.mul_le_mul_right (H^r) hcoeff))
      _ = 3*H^r*p*((U/P)*P) := by ring
      _ ≤ 3*H^r*p*U :=
        Nat.mul_le_mul_left _ hUP
      _ ≤ 3*H^r*X :=
        by simpa [mul_assoc] using Nat.mul_le_mul_left (3*H^r) hpU
      _ = 3*X*H^r := by ring
  have hreal:(B:ℝ)*(p:ℝ)*(P:ℝ) ≤
      3*(X:ℝ)*(H:ℝ)^r := by
    exact_mod_cast hnat
  have hpR:(0:ℝ) < p := by exact_mod_cast hp.pos
  have hPR:(0:ℝ) < P := by exact_mod_cast hPPos
  have hXR:(0:ℝ) < X := by exact_mod_cast hX
  have hratio:(B:ℝ)/(X:ℝ) ≤
      (3/(p:ℝ))*((H:ℝ)/(p:ℝ))^r := by
    have hquot:(B:ℝ)/(X:ℝ) ≤
        (3*(H:ℝ)^r)/((p:ℝ)*(P:ℝ)) := by
      apply (div_le_div_iff₀ hXR (mul_pos hpR hPR)).2
      simpa [mul_assoc,mul_left_comm,mul_comm] using hreal
    calc
      (B:ℝ)/(X:ℝ) ≤
          (3*(H:ℝ)^r)/((p:ℝ)*(P:ℝ)) := hquot
      _ = (3/(p:ℝ))*((H:ℝ)/(p:ℝ))^r := by
        simp only [P,Nat.cast_pow,div_pow]
        field_simp
  have hrho:((H:ℝ)/(p:ℝ)) ≤ (2/3:ℝ) := by
    rw [show (H:ℝ)/(p:ℝ) = hiPwRho p by
      simpa [H] using hfDgCntCasDivEqRho hp hp2]
    exact hiPwRhoLe2Thi hp3
  calc
    ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ) =
        (B:ℝ)/(X:ℝ) := by rfl
    _ ≤ (3/(p:ℝ))*((H:ℝ)/(p:ℝ))^r := hratio
    _ ≤ (3/(p:ℝ))*(2/3:ℝ)^r := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hrho r) (by positivity)
lemma lcSmPFibCdCasLeFDRaw
    {X p r:ℕ} {L:Branch}
    (hX:0 < X) (hp:p.Prime) (hp43:43 < p)
    (hpSmall:p ≤ Nat.sqrt X)
    (hdepth:smPD p X = r) :
    ((lcHiPwFib X L p 1).card:ℝ) ≤
      ((((X/p+1)/p^r:ℕ):ℝ) *
          (((loHfRes p (2*r)).card:ℝ) *
              (p^r:ℕ)/(p^(2*r):ℕ) +
            2*fDBloDis r p)) +
        (p^r:ℕ) := by
  classical
  have hp2:p ≠ 2 := by omega
  have hp3:3 ≤ p := by omega
  have hr:1 ≤ r := by
    simpa only [hdepth] using (smPDSpe hp hX hpSmall).1
  letI:NeZero p := ⟨hp.ne_zero⟩
  by_cases hempty:lcHiPwFib X L p 1 = ∅
  · rw [hempty]
    simp only [card_empty,Nat.cast_zero]
    exact add_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (by positivity)
          (mul_nonneg (by norm_num)
            (fDBloDisNn r p))))
      (Nat.cast_nonneg _)
  · obtain ⟨x₀,hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    rcases memLcHiPwFib.mp hx₀ with ⟨_hx₀Range,d₀,h₀⟩
    let s:ℕ := x₀ % p
    let c₀:ℕ := brVal L s/p
    let A:Finset (ZMod (p^(2*r))) := loHfRes p (2*r)
    let F:ℕ → ZMod (p^(2*r)) := fun k ↦
      fDQua
        (fDNatAlp:ZMod (p^(2*r)))
        (fDNatBet p r L c₀:ZMod (p^(2*r)))
        (fDNatGam p r L s c₀:ZMod (p^(2*r)))
        (k:ZMod (p^(2*r)))
    let admissible:Finset ℕ :=
      (Finset.range (X/p+1)).filter fun k ↦ F k ∈ A
    have hmap:∀ x ∈ lcHiPwFib X L p 1,
        x/p ∈ admissible := by
      intro x hx
      rcases memLcHiPwFib.mp hx with ⟨hxRange,d,hlocal⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_,?_⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right
          (memParRan.mp hxRange).2)
      · have hdigit := natCasMemLoHfRes (r := 2*r)
          hlocal.1 hlocal.2.1 hlocal.2.2.2
        change F (x/p) ∈ A
        have hphase:F (x/p) =
            (brTesVal L x d:ZMod (p^(2*r))) := by
          rw [show F (x/p) =
              padBrMap (p:ZMod (p^(2*r)))
                (brPadQua p 1:ZMod (p^(2*r)))
                (brPadLin L p 1 c₀:ZMod (p^(2*r)))
                (brResCoe L:ZMod (p^(2*r)))
                (brTesVal L s c₀:ZMod (p^(2*r)))
                (x/p:ZMod (p^(2*r))) by
            dsimp only [F]
            exact (padBrMapEqFDQua L s c₀ _).symm]
          simpa only [s,c₀,pow_one] using
            (brTesValEqPadBrMap
              (r := 2*r) h₀ hlocal).symm
        rw [hphase]
        simpa only [A] using hdigit
    have hinj:Set.InjOn (fun x:ℕ ↦ x/p)
        (lcHiPwFib X L p 1:Set ℕ) := by
      intro x hx y hy hdiv
      rcases memLcHiPwFib.mp hx with ⟨_hxRange,d,hxlocal⟩
      rcases memLcHiPwFib.mp hy with ⟨_hyRange,e,hylocal⟩
      change x/p = y/p at hdiv
      have hmod:x % p = y % p := by
        have hxy:x ≡ y [MOD p] := by
          simpa only [pow_one] using lcBrRooModEq hxlocal hylocal
        exact hxy
      calc
        x = p*(x/p)+x % p := (Nat.div_add_mod x p).symm
        _ = p*(y/p)+y % p := by rw [hdiv,hmod]
        _ = y := Nat.div_add_mod y p
    have hfiber:(lcHiPwFib X L p 1).card ≤ admissible.card :=
      Finset.card_le_card_of_injOn (fun x:ℕ ↦ x/p) hmap hinj
    have hA :
        (∑ h:ZMod (p^(2*r)),
            ‖ZMod.dft (finInd A) h‖) ≤
          ((p^(2*r):ℕ):ℝ) *
            (3+Real.log p)^(2*r) := by
      simpa only [A,Nat.cast_pow] using
        (dftLoHfResL1Le (p := p) (d := 2*r) hp3)
    have hblock (k:ℕ) :
        (((Finset.range (p^r)).filter fun t ↦
            F (t+p^r*k) ∈ A).card:ℝ) ≤
          ((A.card:ℝ)*(p^r:ℕ)/(p^(2*r):ℕ)) +
            fDBloDis r p := by
      have hfourier := fDIvHitCntLe
        (p := p) (r := r)
        (alpha := fDNatAlp)
        (beta := fDNatBet p r L c₀)
        (gamma := fDNatGam p r L s c₀)
        hp hr hp2
        (larPNotDvdFDNatAlp hp hp43)
        (pNotDvdFDNatBet (c₀ := c₀) hr h₀)
        (p^r*k) A hA
      simpa only [ivHitCnt,F,fDBloDis,
        add_comm] using hfourier
    have hadmissible:(admissible.card:ℝ) ≤
        ((((X/p+1)/p^r:ℕ):ℝ) *
          (((A.card:ℝ)*(p^r:ℕ)/(p^(2*r):ℕ)) +
            2*fDBloDis r p)) +
          (p^r:ℕ) := by
      exact cdFilRanCasLeComBloAddTer
        (X/p+1) (p^r) (fun k ↦ F k ∈ A)
        (pow_pos hp.pos r)
        ((A.card:ℝ)*(p^r:ℕ)/(p^(2*r):ℕ))
        (fDBloDis r p)
        (by positivity)
        (one_le_fixedDepthBlockDiscrepancy hp.pos hr)
        hblock
    calc
      ((lcHiPwFib X L p 1).card:ℝ) ≤
          (admissible.card:ℝ) := by exact_mod_cast hfiber
      _ ≤ _ := by simpa only [A] using hadmissible
lemma lcSmPFibNLeFD
    {X p r:ℕ} {L:Branch}
    (hX:0 < X) (hp:p.Prime) (hp43:43 < p)
    (hpSmall:p ≤ Nat.sqrt X)
    (hdepth:smPD p X = r) :
    ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ) ≤
      relDgDen r p/(p:ℝ)+1/(X:ℝ) +
        fDFtErrC r*fDFtWei r p +
          (p:ℝ)^r/(X:ℝ) := by
  have hp0:0 < p := hp.pos
  have hp3:3 ≤ p := by omega
  have hr:1 ≤ r := by
    simpa only [hdepth] using (smPDSpe hp hX hpSmall).1
  let B:ℕ := (X/p+1)/p^r
  let A:Finset (ZMod (p^(2*r))) := loHfRes p (2*r)
  have hraw := lcSmPFibCdCasLeFDRaw
    (L := L) hX hp hp43 hpSmall hdepth
  have hmain :
      ((A.card:ℝ)*(p^r:ℕ)/(p^(2*r):ℕ)) =
        relDgDen r p*(p:ℝ)^r := by
    rw [relDgDenEqCdRat hp3]
    simp only [A,Nat.cast_pow]
    ring
  have hBPnat:B*p^r ≤ X/p+1 := by
    exact Nat.div_mul_le_self (X/p+1) (p^r)
  have hBP:(B:ℝ)*(p:ℝ)^r ≤ ((X/p+1:ℕ):ℝ) := by
    exact_mod_cast hBPnat
  have hN:((X/p+1:ℕ):ℝ) ≤
      (X:ℝ)/(p:ℝ)+1 := by
    push_cast
    linarith [(Nat.cast_div_le:((X/p:ℕ):ℝ) ≤
      (X:ℝ)/(p:ℝ))]
  have hdelta0:0 ≤ relDgDen r p :=
    relDgDenNn r p
  have hmainBound :
      ((B:ℝ) *
          ((A.card:ℝ)*(p^r:ℕ) /
            (p^(2*r):ℕ)))/(X:ℝ) ≤
        relDgDen r p/(p:ℝ) +
          relDgDen r p/(X:ℝ) := by
    rw [hmain]
    have hprod :
        (B:ℝ)*(p:ℝ)^r*relDgDen r p ≤
          ((X:ℝ)/(p:ℝ)+1)*relDgDen r p := by
      exact mul_le_mul_of_nonneg_right (hBP.trans hN) hdelta0
    have hXR:(0:ℝ) < X := by exact_mod_cast hX
    calc
      (B:ℝ)*(relDgDen r p*(p:ℝ)^r) /
          (X:ℝ) =
          ((B:ℝ)*(p:ℝ)^r*relDgDen r p) /
            (X:ℝ) := by ring
      _ ≤ (((X:ℝ)/(p:ℝ)+1) *
          relDgDen r p)/(X:ℝ) :=
        div_le_div_of_nonneg_right hprod hXR.le
      _ = relDgDen r p/(p:ℝ) +
          relDgDen r p/(X:ℝ) := by
        have hpR:(p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hXR0:(X:ℝ) ≠ 0 := by exact_mod_cast hX.ne'
        field_simp [hpR,hXR0]
  have hband := (smPDSpe hp hX hpSmall).2.1
  rw [hdepth] at hband
  have hdisc :=
    two_mul_fixedDepthCompleteBlocks_normalized_discrepancy_le
      hp0 hX hr hband
  have hdeltaOne :
      relDgDen r p/(X:ℝ) ≤ 1/(X:ℝ) := by
    exact div_le_div_of_nonneg_right
      (relDgDenLe1 hp.one_le) (by positivity)
  have hrawDiv :
      ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ) ≤
        (((B:ℝ) *
          (((A.card:ℝ)*(p^r:ℕ) /
              (p^(2*r):ℕ)) +
            2*fDBloDis r p)) +
          (p:ℝ)^r)/(X:ℝ) := by
    have := div_le_div_of_nonneg_right hraw (by positivity:(0:ℝ) ≤ X)
    simpa only [B,A,Nat.cast_pow] using this
  calc
    ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ) ≤
        (((B:ℝ) *
          (((A.card:ℝ)*(p^r:ℕ) /
              (p^(2*r):ℕ)) +
            2*fDBloDis r p)) +
          (p:ℝ)^r)/(X:ℝ) := hrawDiv
    _ = ((B:ℝ) *
          ((A.card:ℝ)*(p^r:ℕ) /
            (p^(2*r):ℕ)))/(X:ℝ) +
        2*(((B:ℝ)*fDBloDis r p) /
          (X:ℝ)) +
        (p:ℝ)^r/(X:ℝ) := by ring
    _ ≤ (relDgDen r p/(p:ℝ) +
          relDgDen r p/(X:ℝ)) +
        fDFtErrC r*fDFtWei r p +
        (p:ℝ)^r/(X:ℝ) := by
      exact add_le_add (add_le_add hmainBound hdisc) le_rfl
    _ ≤ relDgDen r p/(p:ℝ)+1/(X:ℝ) +
        fDFtErrC r*fDFtWei r p +
        (p:ℝ)^r/(X:ℝ) := by
      gcongr
def reaDPB (X r:ℕ):Finset ℕ :=
  (Finset.Ioc
      ⌊FullDensity.fDPBLo r (X:ℝ)⌋₊
      ⌊FullDensity.fDPBUp r (X:ℝ)⌋₊).filter
    Nat.Prime
lemma smPBPriSubReaDPB
    {X r:ℕ} (hX:0 < X) :
    smPBPri X r ⊆ reaDPB X r := by
  intro p hpBand
  rcases memSmPBPri.mp hpBand with
    ⟨_hp2,hpSmall,hp,hdepth⟩
  have hspec := smPDSpe hp hX hpSmall
  rw [hdepth] at hspec
  have hlowCast:(p:ℝ)^((r+1:ℕ):ℝ) ≤ (X:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hspec.2.1
  have hhighCast:(X:ℝ) <
      (p:ℝ)^((r+2:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hspec.2.2
  have hX0:(0:ℝ) ≤ X := by positivity
  have hp0:(0:ℝ) ≤ p := by positivity
  have hlower:fDPBLo r (X:ℝ) < (p:ℝ) := by
    exact (Real.rpow_inv_lt_iff_of_pos hX0 hp0 (by positivity)).2 hhighCast
  have hupper:(p:ℝ) ≤ fDPBUp r (X:ℝ) := by
    exact (Real.le_rpow_inv_iff_of_pos hp0 hX0 (by positivity)).2 hlowCast
  rw [reaDPB,Finset.mem_filter,Finset.mem_Ioc]
  refine ⟨⟨?_,Nat.le_floor hupper⟩,hp⟩
  exact (Nat.floor_lt (fDPBLoPos r
    (by exact_mod_cast hX)).le).2 hlower
lemma evNSmPDWCntLeMaj
    (r:ℕ) (hr:1 ≤ r) :
    ∀ᶠ X:ℕ in atTop,
      nSmPDWCnt r X ≤
        4*fDAnaMaj r X := by
  filter_upwards
      [(limFDPBLoFlo r).eventually_ge_atTop 43,
        eventually_gt_atTop (0:ℕ)] with X hfloor hX
  have hsubset:smPBPri X r ⊆ fDPSet r X := by
    simpa only [reaDPB,fDPSet] using
      (smPBPriSubReaDPB (X := X) (r := r) hX)
  let g:ℕ → ℝ := fun p ↦
    relDgDen r p/(p:ℝ)+1/(X:ℝ) +
      fDFtErrC r*fDFtWei r p +
        (p:ℝ)^r/(X:ℝ)
  have hg_nonneg (p:ℕ):0 ≤ g p := by
    dsimp only [g]
    have hdelta := relDgDenNn r p
    have hweight:0 ≤ fDFtWei r p := by
      unfold fDFtWei
      positivity
    have hconstant:0 ≤ fDFtErrC r := by
      unfold fDFtErrC
      positivity
    positivity
  have hsumIdentity :
      (∑ p ∈ fDPSet r X,g p) =
        fDAnaMaj r X := by
    unfold g fDAnaMaj fDFtErr
      fDFtBErr fDTerBloErr
      fDUniErr
    simp_rw [Finset.sum_add_distrib,Finset.sum_div]
    simp only [Finset.sum_const,nsmul_eq_mul]
    rw [Finset.mul_sum]
    ring
  have hprime (L:Branch) :
      (∑ p ∈ smPBPri X r,
          ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ)) ≤
        fDAnaMaj r X := by
    calc
      (∑ p ∈ smPBPri X r,
          ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ)) ≤
          ∑ p ∈ smPBPri X r,g p := by
        apply Finset.sum_le_sum
        intro p hpBand
        have hpBand' := memSmPBPri.mp hpBand
        have hpFull := hsubset hpBand
        have hp43:43 < p := by
          rw [fDPSet,Finset.mem_filter,Finset.mem_Ioc] at hpFull
          omega
        exact lcSmPFibNLeFD
          (L := L) hX hpBand'.2.2.1 hp43 hpBand'.2.1 hpBand'.2.2.2
      _ ≤ ∑ p ∈ fDPSet r X,g p := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun p _hpFull _hpBand ↦ hg_nonneg p)
      _ = fDAnaMaj r X := hsumIdentity
  have hcard := lcSmPDWsCdLeKey X r
  have hcast :
      ((lcSmPDWsUT X r).card:ℝ) ≤
        ((smPKey X (smPBPri X r)).card:ℝ) := by
    exact_mod_cast hcard
  unfold nSmPDWCnt
  calc
    ((lcSmPDWsUT X r).card:ℝ)/(X:ℝ) ≤
        ((smPKey X (smPBPri X r)).card:ℝ) /
          (X:ℝ) := by
      exact div_le_div_of_nonneg_right hcast (by positivity)
    _ = ∑ L:Branch,∑ p ∈ smPBPri X r,
          ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ) := by
      rw [smPKeyCd]
      push_cast
      simp only [Finset.sum_div]
    _ ≤ ∑ _L:Branch,fDAnaMaj r X := by
      exact Finset.sum_le_sum fun L _hL ↦ hprime L
    _ = 4*fDAnaMaj r X := by
      have hbranch:Fintype.card Branch = 4 := by decide
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hbranch]
      norm_num
lemma fDInvPBEqSumReaDPB
    {X r:ℕ} (hX:1 < X) :
    fDInvPB r (X:ℝ) =
      ∑ p ∈ reaDPB X r,(p:ℝ)⁻¹ := by
  let lo:ℕ := ⌊fDPBLo r (X:ℝ)⌋₊
  let hi:ℕ := ⌊fDPBUp r (X:ℝ)⌋₊
  have hlohi:lo ≤ hi := by
    apply Nat.floor_mono
    exact fDPBLoLeUp r (by exact_mod_cast hX.le)
  have hdisj:Disjoint
      ((Finset.Ioc 0 lo).filter Nat.Prime)
      ((Finset.Ioc lo hi).filter Nat.Prime) := by
    exact Finset.disjoint_filter_filter
      (Finset.Ioc_disjoint_Ioc_of_le (a := 0) (d := hi) le_rfl)
  have hunion :
      (Finset.Ioc 0 lo).filter Nat.Prime ∪
          (Finset.Ioc lo hi).filter Nat.Prime =
        (Finset.Ioc 0 hi).filter Nat.Prime := by
    rw [← Finset.filter_union,
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le lo) hlohi]
  have hsum := Finset.sum_union hdisj
      (f := fun p:ℕ ↦ (p:ℝ)⁻¹)
  rw [hunion] at hsum
  unfold fDInvPB invPSumRea
  change (∑ p ∈ (Finset.Ioc 0 hi).filter Nat.Prime,(p:ℝ)⁻¹) -
      (∑ p ∈ (Finset.Ioc 0 lo).filter Nat.Prime,(p:ℝ)⁻¹) = _
  rw [reaDPB]
  change _ = ∑ p ∈ (Finset.Ioc lo hi).filter Nat.Prime,(p:ℝ)⁻¹
  linarith
def smPBMas (X r:ℕ):ℝ :=
  ∑ p ∈ smPBPri X r,(p:ℝ)⁻¹
def weiSmPTlMas (X R:ℕ):ℝ :=
  ∑ p ∈ smPTlPri X R,
    (2/3:ℝ)^smPD p X*(p:ℝ)⁻¹
lemma smPBMasLeFDInvPB
    {X r:ℕ} (hX:1 < X) :
    smPBMas X r ≤
      fDInvPB r (X:ℝ) := by
  rw [fDInvPBEqSumReaDPB hX]
  unfold smPBMas
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (smPBPriSubReaDPB (by omega))
    (fun p _ _ ↦ by positivity)
def shaSmPTlPri (X R J:ℕ):Finset ℕ :=
  (smPTlPri X R).filter fun p ↦ smPD p X < J
def deeSmPTlPri (X R J:ℕ):Finset ℕ :=
  (smPTlPri X R).filter fun p ↦ J ≤ smPD p X
@[simp] lemma memShaSmPTlPri {X R J p:ℕ} :
    p ∈ shaSmPTlPri X R J ↔
      p ∈ smPTlPri X R ∧ smPD p X < J := by
  simp [shaSmPTlPri]
@[simp] lemma memDeeSmPTlPri {X R J p:ℕ} :
    p ∈ deeSmPTlPri X R J ↔
      p ∈ smPTlPri X R ∧ J ≤ smPD p X := by
  simp [deeSmPTlPri]
lemma shaSmPTlPriEqBiUni (X R J:ℕ) :
    shaSmPTlPri X R J =
      (Finset.Ico R J).biUnion (smPBPri X) := by
  ext p
  constructor
  · intro hp
    rcases memShaSmPTlPri.mp hp with ⟨htail,hJ⟩
    have htail' := memSmPTlPri.mp htail
    rw [Finset.mem_biUnion]
    exact ⟨smPD p X,
      Finset.mem_Ico.mpr ⟨htail'.2.2.2,hJ⟩,
      memSmPBPri.mpr
        ⟨htail'.1,htail'.2.1,htail'.2.2.1,rfl⟩⟩
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨r,hr,hpBand⟩
    have hr' := Finset.mem_Ico.mp hr
    have hpBand' := memSmPBPri.mp hpBand
    apply memShaSmPTlPri.mpr
    refine ⟨memSmPTlPri.mpr
      ⟨hpBand'.1,hpBand'.2.1,hpBand'.2.2.1,?_⟩,?_⟩
    · simpa [hpBand'.2.2.2] using hr'.1
    · simpa [hpBand'.2.2.2] using hr'.2
lemma smPBPriPaiDis (X:ℕ) (s:Finset ℕ) :
    (s:Set ℕ).PairwiseDisjoint (smPBPri X) := by
  intro r _hr t _ht hrt
  change Disjoint (smPBPri X r) (smPBPri X t)
  rw [Finset.disjoint_left]
  intro p hpr hpt
  have er := (memSmPBPri.mp hpr).2.2.2
  have et := (memSmPBPri.mp hpt).2.2.2
  exact hrt (er.symm.trans et)
lemma weiShaSmPTlSumEq (X R J:ℕ) :
    (∑ p ∈ shaSmPTlPri X R J,
      (2/3:ℝ)^smPD p X*(p:ℝ)⁻¹) =
      ∑ r ∈ Finset.Ico R J,
        (2/3:ℝ)^r*smPBMas X r := by
  rw [shaSmPTlPriEqBiUni,
    Finset.sum_biUnion (smPBPriPaiDis X
      (Finset.Ico R J))]
  apply Finset.sum_congr rfl
  intro r hr
  calc
    (∑ p ∈ smPBPri X r,
        (2/3:ℝ)^smPD p X*(p:ℝ)⁻¹) =
        ∑ p ∈ smPBPri X r,
          (2/3:ℝ)^r*(p:ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(memSmPBPri.mp hp).2.2.2]
    _ = (2/3:ℝ)^r*smPBMas X r := by
      unfold smPBMas
      rw [Finset.mul_sum]
lemma smPTlPriShaUniDee (X R J:ℕ) :
    smPTlPri X R =
      shaSmPTlPri X R J ∪
        deeSmPTlPri X R J := by
  ext p
  simp only [memSmPTlPri,memShaSmPTlPri,
    memDeeSmPTlPri,Finset.mem_union]
  constructor
  · intro hp
    by_cases hd:smPD p X < J
    · exact Or.inl ⟨hp,hd⟩
    · exact Or.inr ⟨hp,Nat.le_of_not_gt hd⟩
  · rintro (⟨hp,_⟩ | ⟨hp,_⟩) <;> exact hp
lemma shaDeeDis (X R J:ℕ) :
    Disjoint (shaSmPTlPri X R J)
      (deeSmPTlPri X R J) := by
  rw [Finset.disjoint_left]
  intro p hs hd
  have hs' := (memShaSmPTlPri.mp hs).2
  have hd' := (memDeeSmPTlPri.mp hd).2
  omega
lemma deeSmPTlMasLe (X R J:ℕ) :
    (∑ p ∈ deeSmPTlPri X R J,
      (2/3:ℝ)^smPD p X*(p:ℝ)⁻¹) ≤
      (2/3:ℝ)^J*invPSum (Nat.sqrt X) := by
  calc
    (∑ p ∈ deeSmPTlPri X R J,
        (2/3:ℝ)^smPD p X*(p:ℝ)⁻¹) ≤
        ∑ p ∈ deeSmPTlPri X R J,
          (2/3:ℝ)^J*(p:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (memDeeSmPTlPri.mp hp).2)
        (by positivity)
    _ = (2/3:ℝ)^J *
        ∑ p ∈ deeSmPTlPri X R J,(p:ℝ)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ (2/3:ℝ)^J*invPSum (Nat.sqrt X) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) J)
      unfold invPSum
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have hpTail := (memDeeSmPTlPri.mp hp).1
        have hpTail' := memSmPTlPri.mp hpTail
        rw [Finset.mem_filter,Finset.mem_range]
        exact ⟨by omega,hpTail'.2.2.1⟩
      · intro p _ _
        positivity
lemma weiSmPTlMasLeShaAddDee
    (X R J:ℕ) :
    weiSmPTlMas X R ≤
      (∑ r ∈ Finset.Ico R J,
        (2/3:ℝ)^r*smPBMas X r) +
        (2/3:ℝ)^J*invPSum (Nat.sqrt X) := by
  unfold weiSmPTlMas
  rw [smPTlPriShaUniDee X R J,
    Finset.sum_union (shaDeeDis X R J),
    weiShaSmPTlSumEq]
  exact add_le_add le_rfl (deeSmPTlMasLe X R J)
lemma lcHiPwFib2EqEmp (X:ℕ) (L:Branch) :
    lcHiPwFib X L 2 1 = ∅ := by
  ext x
  simp [memLcHiPwFib,LcBrObs]
lemma nSmPDTlWCntLeWeiMas
    {X R:ℕ} (hX:0 < X) :
    nSmPDTlWCnt R X ≤
      12*weiSmPTlMas X R := by
  have hcard := lcSmPDTlWsCdLeKey X R
  have hcast :
      ((lcSmPDTlWsUT X R).card:ℝ) ≤
        ((smPKey X (smPTlPri X R)).card:ℝ) := by
    exact_mod_cast hcard
  unfold nSmPDTlWCnt
  calc
    ((lcSmPDTlWsUT X R).card:ℝ)/(X:ℝ) ≤
        ((smPKey X (smPTlPri X R)).card:ℝ) /
          (X:ℝ) := by
      exact div_le_div_of_nonneg_right hcast (by positivity)
    _ = ∑ L:Branch,∑ p ∈ smPTlPri X R,
          ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ) := by
      rw [smPKeyCd]
      push_cast
      simp only [Finset.sum_div]
    _ ≤ ∑ L:Branch,∑ p ∈ smPTlPri X R,
          3*((2/3:ℝ)^smPD p X*(p:ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro L _hL
      apply Finset.sum_le_sum
      intro p hpTail
      have hpTail' := memSmPTlPri.mp hpTail
      by_cases hp2:p = 2
      · subst p
        rw [lcHiPwFib2EqEmp]
        simp
        positivity
      · have hfiber := lcSmPFibNLeUni
            hX hpTail'.2.2.1 hp2 hpTail'.2.1
            (r := smPD p X) rfl (L := L)
        calc
          ((lcHiPwFib X L p 1).card:ℝ)/(X:ℝ) ≤
              (3/(p:ℝ)) *
                (2/3:ℝ)^smPD p X := hfiber
          _ = 3*((2/3:ℝ)^smPD p X *
                (p:ℝ)⁻¹) := by ring
    _ = 12*weiSmPTlMas X R := by
      unfold weiSmPTlMas
      rw [← Finset.mul_sum]
      have hbranch:Fintype.card Branch = 4 := by decide
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hbranch]
      ring
lemma fDPBLoGe2OfLtMovD
    {X r:ℕ} (hX:9 ≤ X)
    (hr:r < movDLog X-1) :
    2 ≤ fDPBLo r (X:ℝ) := by
  let N:ℕ := Nat.sqrt X
  let m:ℕ := Nat.log 3 N
  have hNpos:0 < N := by
    dsimp only [N]
    exact Nat.sqrt_pos.2 (by omega)
  have hr':r < m-1 := by
    simpa only [movDLog,N,m] using hr
  have hrm:r+2 ≤ m := by
    omega
  have hpowLog:3^m ≤ N := by
    exact Nat.pow_log_le_self 3 hNpos.ne'
  have hpowTwo:2^(r+2) ≤ X := by
    calc
      2^(r+2) ≤ 3^(r+2) :=
        Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 3^m := Nat.pow_le_pow_right (by norm_num) hrm
      _ ≤ N := hpowLog
      _ ≤ X := by
        dsimp only [N]
        exact Nat.sqrt_le_self X
  unfold fDPBLo
  rw [Real.le_rpow_inv_iff_of_pos (by norm_num:(0:ℝ) ≤ 2)
    (by positivity:(0:ℝ) ≤ X)
    (by positivity:(0:ℝ) < (r+2:ℕ))]
  rw [Real.rpow_natCast]
  exact_mod_cast hpowTwo
lemma weiSmPTlMasLeMaj
    {X R:ℕ} (hX:9 ≤ X) :
    weiSmPTlMas X R ≤
      uniDMaiTl R+uniMerErrMaj X +
        deeBMaj X := by
  let J:ℕ := movDLog X-1
  have hX1:1 < X := by omega
  have hband :
      (∑ r ∈ Finset.Ico R J,
        (2/3:ℝ)^r*smPBMas X r) ≤
      ∑ r ∈ Finset.Ico R J,
        (2/3:ℝ)^r *
          fDInvPB r (X:ℝ) := by
    apply Finset.sum_le_sum
    intro r hr
    exact mul_le_mul_of_nonneg_left
      (smPBMasLeFDInvPB hX1)
      (pow_nonneg (by norm_num) r)
  have hMertens := weiFDBSumLeMaiAddErr
    (Finset.Ico R J) hX1 (fun r hr ↦
      fDPBLoGe2OfLtMovD hX
        (by simpa only [J] using (Finset.mem_Ico.mp hr).2))
  have hmain := uniDMaiSumIcoLeTl R J
  calc
    weiSmPTlMas X R ≤
        (∑ r ∈ Finset.Ico R J,
          (2/3:ℝ)^r*smPBMas X r) +
          (2/3:ℝ)^J*invPSum (Nat.sqrt X) :=
      weiSmPTlMasLeShaAddDee X R J
    _ ≤ (∑ r ∈ Finset.Ico R J,
          (2/3:ℝ)^r *
            fDInvPB r (X:ℝ)) +
          (2/3:ℝ)^J*invPSum (Nat.sqrt X) :=
      add_le_add hband le_rfl
    _ ≤ ((∑ r ∈ Finset.Ico R J,uniDMaiTer r) +
          uniMerErrMaj X)+deeBMaj X := by
      exact add_le_add hMertens (by rfl)
    _ ≤ uniDMaiTl R+uniMerErrMaj X +
          deeBMaj X := by
      exact add_le_add (add_le_add hmain le_rfl) le_rfl
lemma nSmPDTlWCntLeMaj
    {X R:ℕ} (hX:9 ≤ X) :
    nSmPDTlWCnt R X ≤
      12*(uniDMaiTl R+uniMerErrMaj X +
        deeBMaj X) := by
  exact (nSmPDTlWCntLeWeiMas
    (by omega:0 < X)).trans (mul_le_mul_of_nonneg_left
      (weiSmPTlMasLeMaj hX) (by norm_num))
def smPDTlMaj (R X:ℕ):ℝ :=
  12*(uniDMaiTl R+uniMerErrMaj X +
    deeBMaj X)
lemma limSmPDTlMaj (R:ℕ) :
    Tendsto (smPDTlMaj R) atTop
      (nhds (12*uniDMaiTl R)) := by
  have hconst:Tendsto (fun _:ℕ ↦ uniDMaiTl R) atTop
      (nhds (uniDMaiTl R)) := tendsto_const_nhds
  have hsum := (hconst.add
    limUniMerErrMaj0).add
      limDeeBMaj0
  have hmul := hsum.const_mul 12
  simpa only [smPDTlMaj,add_zero,mul_zero] using! hmul
lemma evNSmPDTlWCntLeMaj
    (R:ℕ) :
    ∀ᶠ X:ℕ in atTop,
      nSmPDTlWCnt R X ≤
        smPDTlMaj R X := by
  filter_upwards [eventually_ge_atTop 9] with X hX
  exact nSmPDTlWCntLeMaj hX
lemma nSmPDTlWCntIsBouUnd
    (R:ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      (nSmPDTlWCnt R) := by
  rcases (limSmPDTlMaj R).isBoundedUnder_le.eventually_le
    with ⟨C,hC⟩
  apply isBoundedUnder_of_eventually_le (a := C)
  filter_upwards
    [evNSmPDTlWCntLeMaj R,
      hC] with X htail hmajor
  exact htail.trans hmajor
lemma limNSmPDTlWCntLe (R:ℕ) :
    limsup (nSmPDTlWCnt R) atTop ≤
      12*uniDMaiTl R := by
  have htailCob:IsCoboundedUnder (· ≤ ·) atTop
      (nSmPDTlWCnt R) :=
    isCoboundedUnder_le_of_le atTop
      (nSmPDTlWCntNn R)
  have hmajorBdd :=
    (limSmPDTlMaj R).isBoundedUnder_le
  calc
    limsup (nSmPDTlWCnt R) atTop ≤
        limsup (smPDTlMaj R) atTop :=
      limsup_le_limsup
        (evNSmPDTlWCntLeMaj R)
        htailCob hmajorBdd
    _ = 12*uniDMaiTl R :=
      (limSmPDTlMaj R).limsup_eq
def smPDBudTer (r:ℕ):ℝ :=
  4*denBudTer r
lemma smPDBudTerNn (r:ℕ) :
    0 ≤ smPDBudTer r := by
  exact mul_nonneg (by norm_num) (denBudTerNn r)
lemma smPDBudTerSum :
    Summable smPDBudTer := by
  exact denBudTerSum.mul_left 4
lemma tsuSmPDBudTer :
    (∑' r:ℕ,smPDBudTer r) =
      4*denBudSer := by
  unfold smPDBudTer denBudSer
  rw [tsum_mul_left]
lemma limSmPDTlBud0 :
    Tendsto (fun R:ℕ ↦ 12*uniDMaiTl R) atTop
      (nhds 0) := by
  simpa only [mul_zero] using
    limUniDMaiTl0.const_mul 12
lemma nSmPDWCntIsBouUnd (r:ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      (nSmPDWCnt r) := by
  by_cases hr0:r = 0
  · subst r
    apply isBoundedUnder_of_eventually_le (a := 0)
    exact Eventually.of_forall fun X ↦ by
      simp
  · have hr:1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hlim := (limFDAnaMaj r hr).const_mul 4
    rcases hlim.isBoundedUnder_le.eventually_le with ⟨C,hC⟩
    apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards
      [evNSmPDWCntLeMaj r hr,
        hC] with X hcount hmajor
    exact hcount.trans hmajor
lemma limNSmPDWCntLe (r:ℕ) :
    limsup (nSmPDWCnt r) atTop ≤
      smPDBudTer r := by
  by_cases hr0:r = 0
  · subst r
    have hfun:nSmPDWCnt 0 =
        (fun _:ℕ ↦ (0:ℝ)) := by
      funext X
      exact nSmPDWCnt0 X
    rw [hfun]
    have hconst:Tendsto (fun _:ℕ ↦ (0:ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds
    rw [hconst.limsup_eq]
    simp [smPDBudTer,denBudTer]
  · have hr:1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hlim := (limFDAnaMaj r hr).const_mul 4
    have hcountCob:IsCoboundedUnder (· ≤ ·) atTop
        (nSmPDWCnt r) :=
      isCoboundedUnder_le_of_le atTop
        (nSmPDWCntNn r)
    calc
      limsup (nSmPDWCnt r) atTop ≤
          limsup (fun X:ℕ ↦ 4*fDAnaMaj r X) atTop :=
        limsup_le_limsup
          (evNSmPDWCntLeMaj r hr)
          hcountCob hlim.isBoundedUnder_le
      _ = 4*(fDBasDen r *
          fDPBMaiTer r) := hlim.limsup_eq
      _ = smPDBudTer r := by
        simp only [smPDBudTer,denBudTer,hr0,
          if_false,fDBasDen,fDPBMaiTer]
lemma nSmPWCntIsBouUnd :
    IsBoundedUnder (· ≤ ·) atTop nSmPWCnt := by
  rcases
      (nSmPDTlWCntIsBouUnd 0).eventually_le
    with ⟨C,hC⟩
  apply isBoundedUnder_of_eventually_le (a := C)
  filter_upwards [hC] with X htail
  have hdecomp := nSmPWCntLeDSumAddTl X 0
  have htotalTail:nSmPWCnt X ≤
      nSmPDTlWCnt 0 X := by
    simpa using hdecomp
  exact htotalTail.trans htail
lemma limNSmPWCntLe :
    limsup nSmPWCnt atTop ≤
      4*denBudSer := by
  have hseries := limLeTsuOfFinDAndTl
    (f := atTop)
    (term := smPDBudTer)
    (total := nSmPWCnt)
    (band := nSmPDWCnt)
    (tail := nSmPDTlWCnt)
    smPDBudTerNn
    smPDBudTerSum
    nSmPWCntNn
    nSmPDWCntNn
    nSmPDWCntIsBouUnd
    limNSmPDWCntLe
    nSmPDTlWCntNn
    nSmPDTlWCntIsBouUnd
    (fun R:ℕ ↦ 12*uniDMaiTl R)
    limSmPDTlBud0
    limNSmPDTlWCntLe
    (fun R ↦ Eventually.of_forall fun X ↦
      nSmPWCntLeDSumAddTl X R)
  simpa only [tsuSmPDBudTer] using hseries
end
end Erdos730.SmallPrimeEvents
end

-- FullDensityTheorem
-- 四项估计相加，留下下密度大于 107/2500 的好参数。
section
open Filter
open scoped Topology
namespace Erdos730.FullDensityTheorem
open Erdos730
lemma candidatePositiveDensity :
    FullDensityReduction.CanPosDenCla := by
  exact RangeAssembly.hasCanPosDenOfRanEst
    HigherPowerEvents.limNHiPwWCnt0
    SmallPrimeEvents.nSmPWCntIsBouUnd
    SmallPrimeEvents.limNSmPWCntLe
    DivisorSwitching.nTopPWCntIsBouUnd
    DivisorSwitching.limNTopPWCntLe
end Erdos730.FullDensityTheorem
end

-- 从好参数得到任意下界以上的相邻解。中心二项式系数为正，故两种素因子集定义相同。
open Erdos730 Erdos730.FullDensityCore
private lemma centralFactors_eq (m:ℕ) :
    OMA.S_oeis_a129515.primeFactors (Nat.choose (2*m) m) = m.centralBinom.primeFactors := by
  change OMA.S_oeis_a129515.primeFactors m.centralBinom = _
  ext p
  rw [OMA.S_oeis_a129515.primeFactors,Finset.mem_filter,Finset.mem_Icc,Nat.mem_primeFactors]
  have h := Nat.centralBinom_pos m
  exact ⟨fun t => ⟨t.2.1,t.2.2,h.ne'⟩,
    fun t => ⟨⟨t.1.two_le,Nat.le_of_dvd h t.2.1⟩,t.1,t.2.1⟩⟩
theorem OMA.solution : type_of% @OMA.S_oeis_a129515.main := by
  intro N
  have hi := FullDensityReduction.goodParameters_infinite_of_candidatePositiveDensity
    FullDensityTheorem.candidatePositiveDensity
  obtain ⟨x,hx,hNx⟩ := hi.exists_gt N
  refine ⟨n x,hNx.trans_le (n_strictMono.id_le x),n x+1,Nat.lt_succ_self _,?_⟩
  unfold OMA.S_oeis_a129515.samePrimeFactors
  rw [centralFactors_eq,centralFactors_eq]
  exact hx.2
