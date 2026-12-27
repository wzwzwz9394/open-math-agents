import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Shells.HighShellNormalization
section
namespace OAI
namespace PlanarFalconer
theorem high_shell_descriptor_scale {sig v : ℝ} (hsig : 0 ≤ sig)
    (N l a t : ℕ) (hl : 2*(l:ℝ) ≤ (t:ℝ)-a)
    (hgap : 0 ≤ v-a) (hv : (t:ℝ)-sig*N ≤ v) :
    (sourceAngularRadius N sig l)⁻¹ ≤ (2:ℝ)^((v-a)/2) := by
  rw [sourceAngularRadius_inv]
  apply max_le
  · exact Real.one_le_rpow (by norm_num) (by linarith)
  · rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    nlinarith [mul_nonneg (Nat.cast_nonneg N) hsig]
theorem high_shell_extracted_scale {ι : Type*} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) {sig v : ℝ}
    (hsig : 0 ≤ sig) (N a t j : ℕ)
    (hl : ∀ i ∈ S, 2*(descriptorLength (b i):ℝ) ≤ (t:ℝ)-a)
    (hgap : 0 ≤ v-a) (hv : (t:ℝ)-sig*N ≤ v) (hk : ∑ i ∈ S, k i ≤ 2*j) :
    (∏ i ∈ S, ((sourceAngularRadius N sig (descriptorLength (b i)))⁻¹)^(k i)) ≤
      (2:ℝ)^((j:ℝ)*(v-a)) := by
  calc
    _ ≤ ∏ i ∈ S, ((2:ℝ)^((v-a)/2))^(k i) := by
      apply Finset.prod_le_prod (fun index _ =>
        pow_nonneg (inv_nonneg.mpr (sourceAngularRadius_pos N sig (descriptorLength (b index))).le) _)
      intro i hi
      exact pow_le_pow_left₀ (inv_nonneg.mpr (sourceAngularRadius_pos _ _ _).le)
        (high_shell_descriptor_scale hsig N _ a t (hl i hi) hgap hv) _
    _ = ((2:ℝ)^((v-a)/2))^(∑ i ∈ S, k i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ ((2:ℝ)^((v-a)/2))^(2*j) :=
      pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) (by linarith)) hk
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
theorem high_shell_inverse_power_split (a v r d : ℝ) (j : ℕ) :
    ((r*d)⁻¹)^j = ((2:ℝ)^(-(j:ℝ)*(v-a))) *
      ((r/(2:ℝ)^v)⁻¹)^j * ((d/(2:ℝ)^(-a))⁻¹)^j := by
  have hp : (2:ℝ)^(v-a) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have he : (2:ℝ)^(-(j:ℝ)*(v-a)) = (((2:ℝ)^(v-a))⁻¹)^j := by
    rw [← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [he,← mul_pow,← mul_pow]
  congr 1
  rw [inv_div,inv_div,mul_inv_rev]
  have he : (2:ℝ)^v*(2:ℝ)^(-a) = (2:ℝ)^(v-a) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; rfl
  symm
  calc
    _ = r⁻¹*d⁻¹*(((2:ℝ)^(v-a))⁻¹*((2:ℝ)^v*(2:ℝ)^(-a))) := by ring
    _ = _ := by rw [he,inv_mul_cancel₀ hp]; ring
theorem high_shell_weight_cancellation {r d s : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hs : 0 < s) :
    (d/s)^(-(1/2:ℝ))*(r*d)^(1/2:ℝ) = (r*s)^(1/2:ℝ) := by
  rw [Real.div_rpow hd.le hs.le, Real.mul_rpow hr.le hd.le,
    Real.mul_rpow hr.le hs.le]
  have he : d^(-(1/2:ℝ))*d^(1/2:ℝ) = 1 := by
    rw [← Real.rpow_add hd]; norm_num
  have hs' : s^(-(1/2:ℝ)) = (s^(1/2:ℝ))⁻¹ := Real.rpow_neg hs.le _
  rw [hs',div_inv_eq_mul]
  calc
    _ = r^(1/2:ℝ)*s^(1/2:ℝ)*(d^(-(1/2:ℝ))*d^(1/2:ℝ)) := by ring
    _ = _ := by rw [he,mul_one]
theorem high_shell_energy_prefactor (a v : ℝ) :
    (2:ℝ)^(-a)*(2:ℝ)^v*(2:ℝ)^(v-a) = (2:ℝ)^(2*(v-a)) := by
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ListWeightedShell
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
theorem list_weighted_shell_square {ι : Type*} (L : List ι)
    (μ : Measure ℝ) (F : ι → ℝ → ℂ) (w : ι → ℝ) {B : ℝ}
    (hw : ∀ i ∈ L, 0 ≤ w i)
    (hi : ∀ i ∈ L, Integrable (fun r => ‖F i r‖^2) μ)
    (hm : ∀ i ∈ L, AEStronglyMeasurable (F i) μ)
    (hB : ∀ i ∈ L, (∫ r, ‖F i r‖^2 ∂μ) ≤ (w i)^2*B) :
    (∫ r, ‖(L.map (fun i => F i r)).sum‖^2 ∂μ) ≤ (L.map w).sum^2*B := by
  have hh := finite_weighted_shell_square (Finset.univ : Finset (Fin L.length)) μ
    (fun i => F L[i]) (fun i => w L[i])
    (fun i _ => hw _ (List.getElem_mem i.isLt))
    (fun i _ => hi _ (List.getElem_mem i.isLt))
    (fun i _ => hm _ (List.getElem_mem i.isLt))
    (fun i _ => hB _ (List.getElem_mem i.isLt))
  have he (f : ι → ℂ) : (∑ i : Fin L.length, f L[i]) = (L.map f).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map L f
  have hw' : (∑ i : Fin L.length, w L[i]) = (L.map w).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map L w
  simp_rw [show ∀ r, (∑ i : Fin L.length, F L[i] r) =
    (L.map (fun i => F i r)).sum from fun r => he (fun i => F i r),hw'] at hh
  exact hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellMultipliers
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
theorem shell_multiplier_square (μ : Measure ℝ) (u F : ℝ → ℂ)
    (hu : Measurable u) (hF : Measurable F)
    (hi : Integrable (fun r => ‖F r‖^2) μ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ᵐ r ∂μ, ‖u r‖ ≤ A) :
    Integrable (fun r => ‖u r*F r‖^2) μ ∧
      (∫ r, ‖u r*F r‖^2 ∂μ) ≤ A^2*(∫ r, ‖F r‖^2 ∂μ) := by
  have hp : ∀ᵐ r ∂μ, ‖u r*F r‖^2 ≤ A^2*‖F r‖^2 := by
    filter_upwards [hb] with r hr
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hA).mpr hr) (sq_nonneg _)
  have hi' : Integrable (fun r => ‖u r*F r‖^2) μ := by
    apply (hi.const_mul (A^2)).mono' ((hu.mul hF).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hp] with r hr
    change ‖‖u r*F r‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hr
  exact ⟨hi', (integral_mono_ae hi' (hi.const_mul (A^2)) hp).trans_eq (integral_const_mul _ _)⟩
theorem continuous_shell_mixture_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : Plane → ℂ) (hc : Measurable c) (hic : Integrable c)
    (F : Plane × ℝ → ℂ) (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖F p‖ ≤ C) :
    Measurable (fun r => ∫ ξ, c ξ*F (ξ,r)) ∧
    (∀ r, ‖∫ ξ, c ξ*F (ξ,r)‖ ≤ (∫ ξ, ‖c ξ‖)*C) ∧
    Integrable (fun r => ‖∫ ξ, c ξ*F (ξ,r)‖^2) μ := by
  have hm : Measurable (fun r => ∫ ξ, c ξ*F (ξ,r)) :=
    ((hc.comp measurable_fst).mul hF).stronglyMeasurable.integral_prod_left'.measurable
  have hn (r : ℝ) : ‖∫ ξ, c ξ*F (ξ,r)‖ ≤ (∫ ξ, ‖c ξ‖)*C := by
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul]
    have hi := integrable_coeff_norm_power volume c (fun ξ => F (ξ,r)) hic
      (hF.comp (measurable_id.prodMk measurable_const)) hC (fun ξ => hb (ξ,r)) 1
    apply (integral_mono (by simpa using hi) (hic.norm.mul_const C)
      (fun ξ => mul_le_mul_of_nonneg_left (hb (ξ,r)) (norm_nonneg _))).trans_eq
    exact integral_mul_const _ _
  refine ⟨hm,hn,?_⟩
  apply Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable
    (((∫ ξ, ‖c ξ‖)*C)^2)
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hn r) 2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellRadialBounds
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem high_shell_radial_inverse {v r : ℝ} (hr : (2:ℝ)^(v-1) ≤ r) (j : ℕ) :
    ‖((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ)‖ ≤ (2:ℝ)^j := by
  have hp : 0 < r := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hr
  have he : (2:ℝ)^(v-1) = (2:ℝ)^v/2 := by rw [Real.rpow_sub (by norm_num)]; norm_num
  have hi : (r/(2:ℝ)^v)⁻¹ ≤ 2 := by
    rw [inv_div,div_le_iff₀ hp]
    rw [he] at hr
    linarith
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) hi j
theorem high_shell_radial_sqrt {a v r : ℝ}
    (hr : r ∈ Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) :
    ‖(((r*(2:ℝ)^(-a))^(1/2:ℝ):ℝ):ℂ)‖ ≤ Real.sqrt (2*(2:ℝ)^(v-a)) := by
  have hp : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num) _).le.trans hr.1
  have he : (2:ℝ)^(v+1)*(2:ℝ)^(-a) = 2*(2:ℝ)^(v-a) := by
    rw [Real.rpow_add (by norm_num),Real.rpow_one]
    have hh : (2:ℝ)^v*(2:ℝ)^(-a) = (2:ℝ)^(v-a) := by
      rw [← Real.rpow_add (by norm_num)]; rfl
    calc
      _ = 2*((2:ℝ)^v*(2:ℝ)^(-a)) := by ring
      _ = _ := by rw [hh]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hr.2 (by positivity)).trans_eq he)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OrderedLeibniz
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def orderedDerivAssignments {ι : Type*} [DecidableEq ι]
    (S : Finset ι) : ℕ → List (ι → ℕ)
  | 0 => [fun _ => 0]
  | n+1 => (orderedDerivAssignments S n).flatMap
      (fun k => S.toList.map (fun i => Function.update k i (k i+1)))
theorem orderedDerivAssignments_length {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (n : ℕ) : (orderedDerivAssignments S n).length = S.card^n := by
  induction n with
  | zero => simp [orderedDerivAssignments]
  | succ n ih => simp [orderedDerivAssignments,List.length_flatMap,ih,pow_succ]
theorem orderedDerivAssignments_budget {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (n : ℕ) {k : ι → ℕ} (hk : k ∈ orderedDerivAssignments S n) :
    ∑ i ∈ S, k i = n := by
  induction n generalizing k with
  | zero => simp only [orderedDerivAssignments,List.mem_singleton] at hk; subst k; simp
  | succ n ih =>
    obtain ⟨l,hl,hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    have hi : i ∈ S := Finset.mem_toList.mp hi
    rw [Finset.sum_update_of_mem hi,Finset.sdiff_singleton_eq_erase]
    have he := Finset.add_sum_erase S l hi
    rw [ih hl] at he
    omega
public noncomputable def assignedDerivProduct {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℂ) (k : ι → ℕ) : ℝ → ℂ :=
  fun x => ∏ i ∈ S, iteratedDeriv (k i) (f i) x
theorem assignedDerivProduct_contDiff {ι : Type*} (S : Finset ι)
    (f : ι → ℝ → ℂ) (k : ι → ℕ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (assignedDerivProduct S f k) :=
  contDiff_prod (fun i hi => AngularDifferentialExpr.smooth_iteratedDeriv (hf i hi) (k i))
theorem assignedDerivProduct_deriv {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ → ℂ) (k : ι → ℕ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (x : ℝ) :
    deriv (assignedDerivProduct S f k) x =
      ∑ i ∈ S, assignedDerivProduct S f (Function.update k i (k i+1)) x := by
  unfold assignedDerivProduct
  rw [deriv_fun_finsetProd (fun i hi =>
    (AngularDifferentialExpr.smooth_iteratedDeriv (hf i hi) _).differentiable (by simp) |>.differentiableAt)]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (fun j => iteratedDeriv (Function.update k i (k i+1) j) (f j) x) =
      Function.update (fun j => iteratedDeriv (k j) (f j) x) i (iteratedDeriv (k i+1) (f i) x) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [he,Finset.prod_update_of_mem hi]
  simp [iteratedDeriv_succ,smul_eq_mul,mul_comm,Finset.sdiff_singleton_eq_erase]
theorem contDiff_list_sum {α : Type*} (L : List α) (g : α → ℝ → ℂ)
    (hg : ∀ i ∈ L, ContDiff ℝ ∞ (g i)) :
    ContDiff ℝ ∞ (fun x => (L.map (fun i => g i x)).sum) := by
  induction L with
  | nil => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0:ℂ)))
  | cons a L ih =>
    simpa using (hg a (by simp)).add (ih (fun i hi => hg i (by simp [hi])))
theorem deriv_list_sum {α : Type*} (L : List α) (g : α → ℝ → ℂ)
    (hg : ∀ i ∈ L, ContDiff ℝ ∞ (g i)) (x : ℝ) :
    deriv (fun x => (L.map (fun i => g i x)).sum) x =
      (L.map (fun i => deriv (g i) x)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [deriv_fun_add ((hg a (by simp)).differentiable (by simp)).differentiableAt
      ((contDiff_list_sum L g (fun i hi => hg i (by simp [hi]))).differentiable (by simp)).differentiableAt]
    rw [ih (fun i hi => hg i (by simp [hi]))]
theorem iteratedDeriv_ordered_product {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (n : ℕ) :
    iteratedDeriv n (fun x => ∏ i ∈ S, f i x) =
      fun x => ((orderedDerivAssignments S n).map (fun k => assignedDerivProduct S f k x)).sum := by
  induction n with
  | zero => simp [orderedDerivAssignments,assignedDerivProduct]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [deriv_list_sum _ _ (fun k _ => assignedDerivProduct_contDiff S f k hf)]
    simp only [orderedDerivAssignments,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    rw [assignedDerivProduct_deriv S f k hf]
    simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularOperatorTerms
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
namespace AngularDifferentialExpr
public noncomputable def terms : AngularDifferentialExpr → List (ℂ × ℕ)
  | .term c k => [(c,k)]
  | .add p q => p.terms ++ q.terms
  | .comp p q => p.terms.flatMap (fun a => q.terms.map (fun b => (a.1*b.1,a.2+b.2)))
theorem terms_order (p : AngularDifferentialExpr) {a : ℂ × ℕ} (ha : a ∈ p.terms) :
    a.2 ≤ p.order := by
  induction p generalizing a with
  | term c k =>
    have he : a = (c,k) := List.mem_singleton.mp ha
    subst a
    exact le_rfl
  | add p q hp hq =>
    obtain ha | ha := List.mem_append.mp ha
    · exact (hp ha).trans (le_max_left _ _)
    · exact (hq ha).trans (le_max_right _ _)
  | comp p q hp hq =>
    obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    exact Nat.add_le_add (hp hb) (hq hc)
theorem terms_cost (p : AngularDifferentialExpr) :
    (p.terms.map (fun a => ‖a.1‖)).sum = p.cost := by
  induction p with
  | term c k => simp [terms,cost]
  | add p q hp hq => simp [terms,cost,hp,hq]
  | comp p q hp hq =>
    simp only [terms,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
      Function.comp_def,norm_mul,List.sum_map_mul_left,List.sum_map_mul_right,hp,hq,cost]
theorem terms_derivative (p : AngularDifferentialExpr) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (p.apply f) x =
      (p.terms.map (fun a => a.1*iteratedDeriv (n+a.2) f x)).sum := by
  induction p generalizing f n with
  | term c k => simp [terms,apply,iteratedDeriv_const_mul_field,iteratedDeriv_iterated]
  | add p q hp hq =>
    simp only [terms,List.map_append,List.sum_append,apply]
    rw [iteratedDeriv_fun_add (smooth_finite (p.apply_contDiff hf) n x)
      (smooth_finite (q.apply_contDiff hf) n x),hp hf,hq hf]
  | comp p q hp hq =>
    change iteratedDeriv n (p.apply (q.apply f)) x = _
    rw [hp (q.apply_contDiff hf)]
    simp only [terms,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
      Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [hq hf,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    simp [Nat.add_assoc,mul_assoc]
theorem terms_apply (p : AngularDifferentialExpr) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    p.apply f x = (p.terms.map (fun a => a.1*iteratedDeriv a.2 f x)).sum := by
  simpa using p.terms_derivative hf 0 x
end AngularDifferentialExpr
theorem inverseStationaryOperator_terms (j : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    inverseStationaryOperator j f x =
      ((inverseStationaryExpr j).terms.map (fun a => a.1*iteratedDeriv a.2 f x)).sum :=
  (inverseStationaryExpr j).terms_apply hf x
theorem inverseStationaryOperator_terms_order (j : ℕ) {a : ℂ × ℕ}
    (ha : a ∈ (inverseStationaryExpr j).terms) : a.2 ≤ 2*j :=
  ((inverseStationaryExpr j).terms_order ha).trans (inverseStationaryExpr_order j)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.InverseLeibniz
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def inverseLeibnizTerms {ι : Type*} [DecidableEq ι] (j : ℕ) (S : Finset ι) :
    List (ℂ × (ι → ℕ)) :=
  (inverseStationaryExpr j).terms.flatMap (fun a =>
    (orderedDerivAssignments S a.2).map (fun k => (a.1,k)))
theorem inverseLeibnizTerms_budget {ι : Type*} [DecidableEq ι] (j : ℕ) (S : Finset ι)
    {a : ℂ × (ι → ℕ)} (ha : a ∈ inverseLeibnizTerms j S) :
    ∑ i ∈ S, a.2 i ≤ 2*j := by
  obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  rw [orderedDerivAssignments_budget S b.2 hk]
  exact inverseStationaryOperator_terms_order j hb
theorem inverseLeibnizTerms_expansion {ι : Type*} [DecidableEq ι] (j : ℕ) (S : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (x : ℝ) :
    inverseStationaryOperator j (fun x => ∏ i ∈ S, f i x) x =
      ((inverseLeibnizTerms j S).map (fun a => a.1*assignedDerivProduct S f a.2 x)).sum := by
  rw [inverseStationaryOperator_terms j (contDiff_prod hf)]
  simp only [inverseLeibnizTerms,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [iteratedDeriv_ordered_product S f hf a.2]
  exact (List.sum_map_mul_left _ _ _).symm
theorem inverseLeibnizTerms_cost {ι : Type*} [DecidableEq ι] (j : ℕ) (S : Finset ι) :
    ((inverseLeibnizTerms j S).map (fun a => ‖a.1‖)).sum ≤
      (inverseStationaryExpr j).cost * (max 1 (S.card:ℝ))^(2*j) := by
  simp only [inverseLeibnizTerms,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    Function.comp_def]
  calc
    _ ≤ ((inverseStationaryExpr j).terms.map
        (fun a => ‖a.1‖*(max 1 (S.card:ℝ))^(2*j))).sum := by
      apply List.sum_le_sum
      intro a ha
      simp only [List.map_const',List.sum_replicate,orderedDerivAssignments_length,nsmul_eq_mul,
        Nat.cast_pow]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right 1 (S.card:ℝ)) a.2).trans
        (pow_le_pow_right₀ (le_max_left _ _) (inverseStationaryOperator_terms_order j ha))
    _ = _ := by rw [List.sum_map_mul_right,AngularDifferentialExpr.terms_cost]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualTwoPointStationary
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
 theorem complex_pair_derivatives_upto {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {C B D : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (n : ℕ)
    (hbf : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k)
    (hbg : ∀ k ≤ n, ∀ x, ‖iteratedDeriv k g x‖ ≤ B*D^k) :
    ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (fun y => f y*conj (g y)) x‖ ≤
      (C*B*2^n)*D^j := by
  intro j hj x
  have hbc : ∀ k ≤ j, ‖iteratedDeriv k (fun y => conj (g y)) x‖ ≤ B*D^k := by
    intro k hk
    rw [complex_iteratedDeriv_conj hg,Complex.norm_conj]
    exact hbg k (hk.trans hj) x
  apply (complex_mul_derivative_scale hf (Complex.conjCLE.contDiff.comp hg)
    hC hB hD hD j x (fun k hk => hbf k (hk.trans hj) x) hbc).trans
  calc
    _ = (C*B*2^j)*D^j := by rw [← two_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hC hB))
      (pow_nonneg hD j)
 theorem uniform_actual_two_point_stationary {c sig T : ℝ}
    (hc : 0 < c) (hsig : 0 < sig) (K : ℕ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L ≤ N, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x y : Plane),
    ‖h x‖ ≤ 1 → ‖h y‖ ≤ 1 →
    ∀ θ₀ Λ : ℝ, ((2:ℝ)^N)^(c*sig) ≤ Λ →
    sourceSymbolScale N sig L^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    let f := fun φ =>
      inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ) *
      conj (inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (sourceUnitDirection φ))
    ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ (θ-θ₀)*f θ) -
      fullCircleStationaryExpansion Λ (fun θ => f (θ+θ₀)) n‖ ≤
      Λ^(-1/2:ℝ)*((2:ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := full_circle_stationary_power (T := T) hc hsig
  let q := 2*(n+1)+2
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_actual_symbol_derivatives_upto hsig K q
  obtain ⟨N₂,h₂⟩ := hn (C*C*2^q) (by positivity)
  refine ⟨n,max N₁ N₂,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i h x y hx hy θ₀ Λ hlower hratio
  let fx := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ)
  let fy := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (sourceUnitDirection φ)
  let f := fun φ => fx φ*conj (fy φ)
  have hfx : ContDiff ℝ ∞ fx := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x
  have hfy : ContDiff ℝ ∞ fy := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h y
  have hf : ContDiff ℝ ∞ f := hfx.mul (Complex.conjCLE.contDiff.comp hfy)
  have hp : Function.Periodic f (2*Real.pi) := by
    intro θ
    have hpx : Function.Periodic fx (2*Real.pi) :=
      inheritedCircleSymbol_periodic S b k Q ρ m N lam sig J i h x
    have hpy : Function.Periodic fy (2*Real.pi) :=
      inheritedCircleSymbol_periodic S b k Q ρ m N lam sig J i h y
    change fx (θ+2*Real.pi)*conj (fy (θ+2*Real.pi)) = fx θ*conj (fy θ)
    rw [hpx,hpy]
  have hb := complex_pair_derivatives_upto hfx hfy hC hC (sourceSymbolScale_pos N sig L).le q
    (h₁ N ((le_max_left _ _).trans hN) S b k hcard hK L hL Q hQ ρ m lam J i h x hx)
    (h₁ N ((le_max_left _ _).trans hN) S b k hcard hK L hL Q hQ ρ m lam J i h y hy)
  have hfs : ContDiff ℝ ∞ (fun θ => f (θ+θ₀)) := hf.comp (contDiff_id.add contDiff_const)
  have hps : Function.Periodic (fun θ => f (θ+θ₀)) (2*Real.pi) := by
    intro θ
    change f (θ+2*Real.pi+θ₀) = f (θ+θ₀)
    rw [show θ+2*Real.pi+θ₀ = (θ+θ₀)+2*Real.pi by ring,hp]
  change ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ (θ-θ₀)*f θ) - _‖ ≤ _
  rw [rotated_circle_integral Λ θ₀ hp]
  apply h₂ N ((le_max_right _ _).trans hN) hfs hps (sourceSymbolScale_one_le N hsig.le L)
    hlower (sourceSymbolScale_upper N hsig.le hLN) hratio
  intro j hj θ
  rw [iteratedDeriv_comp_add_const]
  exact hb j hj _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualTwoPointDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
 theorem uniform_actual_pair_derivatives {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x y : Plane),
    ‖h x‖ ≤ 1 → ‖h y‖ ≤ 1 →
    let f := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ) *
      conj (inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (sourceUnitDirection φ))
    ContDiff ℝ ∞ f ∧ ∀ j ≤ n, ∀ θ, ‖iteratedDeriv j f θ‖ ≤ C*sourceSymbolScale N sig L^j := by
  obtain ⟨C,hC,N₀,h₀⟩ := uniform_actual_symbol_derivatives_upto hsig K n
  refine ⟨C*C*2^n,by positivity,N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i h x y hx hy
  have hfx := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x
  have hfy := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h y
  refine ⟨hfx.mul (Complex.conjCLE.contDiff.comp hfy),?_⟩
  exact complex_pair_derivatives_upto hfx hfy hC hC (sourceSymbolScale_pos N sig L).le n
    (h₀ N hN S b k hcard hK L hL Q hQ ρ m lam J i h x hx)
    (h₀ N hN S b k hcard hK L hL Q hQ ρ m lam J i h y hy)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.WeightedDistancePushforward
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
public noncomputable def weightedPair (d : PositiveDistanceData) : Measure (Plane × Plane) :=
  d.cellPair.withDensity (fun z => ENNReal.ofReal (d.levelMass^(-2:ℤ) * d.spatialWeight z))
public noncomputable def weightedDistance (d : PositiveDistanceData) : Measure ℝ :=
  Measure.map (fun z : Plane × Plane => dist z.1 z.2) d.weightedPair
theorem weightedPair_le (d : PositiveDistanceData) [SFinite d.ρ] (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) :
    d.weightedPair ≤ ENNReal.ofReal (d.levelMass^(-2:ℤ)) • d.cellPair := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [d.ae_cellPair_mem] with z hz
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right (by positivity) (d.spatialWeight_le_one hQ hs hz.1 hz.2)
theorem weightedPair_isFinite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) : IsFiniteMeasure d.weightedPair := by
  constructor
  apply (Measure.le_iff.mp (d.weightedPair_le hQ hs) univ MeasurableSet.univ).trans_lt
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem weightedDistance_isFinite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) : IsFiniteMeasure d.weightedDistance := by
  let := d.weightedPair_isFinite hQ hs
  unfold weightedDistance
  infer_instance
theorem weightedPair_lower (d : PositiveDistanceData) [SFinite d.ρ] (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    ENNReal.ofReal (d.levelMass^(-2:ℤ) * (2004:ℝ)^(-(1/2:ℝ))) • d.pair ≤
      d.weightedPair := by
  rw [pair,← withDensity_const,← withDensity_indicator d.measurable_good]
  apply withDensity_mono
  filter_upwards [d.ae_spatialWeight_bounds hQ hs hcarry] with z hz
  by_cases hg : z ∈ d.good
  · rw [Set.indicator_of_mem hg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hz.2 hg) (by positivity))
  · rw [Set.indicator_of_notMem hg]
    exact zero_le
theorem weightedDistance_lower (d : PositiveDistanceData) [SFinite d.ρ] (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    ENNReal.ofReal (d.levelMass^(-2:ℤ) * (2004:ℝ)^(-(1/2:ℝ))) • d.distance ≤
      d.weightedDistance := by
  have h := Measure.map_mono (d.weightedPair_lower hQ hs hcarry)
    (continuous_fst.dist continuous_snd).measurable
  rw [_oai_Measure_map_smul _ (continuous_fst.dist continuous_snd).measurable.aemeasurable] at h
  exact h
theorem integral_weightedDistance (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F d.weightedDistance) :
    (∫ s, F s ∂d.weightedDistance) =
      ∫ z, (d.levelMass^(-2:ℤ) * d.spatialWeight z) • F (dist z.1 z.2) ∂d.cellPair := by
  rw [weightedDistance,integral_map (by (have := @OAI.PlanarFalconer.PositiveDistanceData.measurable_spatialWeight; fun_prop)) hF,weightedPair]
  have hw : Measurable (fun z : Plane × Plane =>
      ENNReal.ofReal (d.levelMass^(-2:ℤ) * d.spatialWeight z)) :=
    ((measurable_const : Measurable (fun _ : Plane × Plane => d.levelMass^(-2:ℤ))).mul
      d.measurable_spatialWeight).ennreal_ofReal
  calc
    _ = ∫ z, (ENNReal.ofReal (d.levelMass^(-2:ℤ) * d.spatialWeight z)).toReal •
        F (dist z.1 z.2) ∂d.cellPair :=
      integral_withDensity_eq_integral_toReal_smul hw
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (d.spatialWeight_nonneg hQ z))]
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.WeightedDistanceFourier
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem weightedDistance_fourier (d : PositiveDistanceData) (hQ : 0 < d.Q.side) (r : ℝ) :
    charFun d.weightedDistance r =
      (d.levelMass^(-2:ℤ):ℝ) • ∫ z, (d.spatialWeight z : ℂ) *
        Complex.exp ((r*dist z.1 z.2:ℝ)*Complex.I) ∂d.cellPair := by
  rw [charFun_apply_real,d.integral_weightedDistance hQ _ (by (have := @OAI.PlanarFalconer.PositiveDistanceData.measurable_spatialWeight; fun_prop))]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.WeightedDistanceSourceMapping
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MinimalPairSymbol
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem inheritedCircleSymbol_zero_assignment (S : Finset PolicyDescriptor)
    (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ)
    (lam sig : ℝ) (J i : ℕ) (x : Plane) (dir : UnitCircle) :
    inheritedCircleSymbol S id (fun _ => 0) Q ρ m N lam sig J i (fun _ => 1) x dir =
      (descriptorListMask Q ρ m N lam sig J i S x dir : ℂ) := by
  simp [inheritedCircleSymbol,inheritedMaskProduct,normalizedMaskFactor,
    descriptorAngleMask,descriptorListMask,sourceUnitDirection_sourceAngle]
namespace PositiveDistanceData
public noncomputable def pairMaskSymbol (d : PositiveDistanceData) (z : Plane × Plane)
    (dir : UnitCircle) : ℂ :=
  (descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t) z.1 dir : ℂ) *
  (descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t) z.2 dir : ℂ)
theorem pairMaskSymbol_radial (d : PositiveDistanceData) (z : Plane × Plane) :
    d.pairMaskSymbol z (sourceRadialUnit z.2 z.1) = (d.minimalMask z : ℂ) := by
  simp only [pairMaskSymbol,minimalMask,Complex.ofReal_mul]
theorem pairMaskSymbol_inherited (d : PositiveDistanceData) (z : Plane × Plane) (dir : UnitCircle) :
    let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
    d.pairMaskSymbol z dir =
      inheritedCircleSymbol S id (fun _ => 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) z.1 dir *
      conj (inheritedCircleSymbol S id (fun _ => 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) z.2 dir) := by
  dsimp only
  rw [inheritedCircleSymbol_zero_assignment,inheritedCircleSymbol_zero_assignment]
  simp only [pairMaskSymbol,Complex.conj_ofReal]
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.NormalizedLeibnizAssignment
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem normalizedMaskFactor_extract {w : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0)
    (k : ℕ) (θ : ℝ) :
    (d⁻¹)^k * normalizedMaskFactor w d k θ = iteratedDeriv k w θ := by
  unfold normalizedMaskFactor
  rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ hd,one_pow,one_mul]
theorem assignedDerivProduct_normalized {ι : Type*} (S : Finset ι)
    (w : ι → ℝ → ℝ) (d : ι → ℝ) (k : ι → ℕ)
    (hw : ∀ i ∈ S, ContDiff ℝ ∞ (w i)) (hd : ∀ i ∈ S, d i ≠ 0) (θ : ℝ) :
    assignedDerivProduct S (fun i t => (w i t : ℂ)) k θ =
      ((∏ i ∈ S, (d i)⁻¹^(k i) : ℝ):ℂ) *
        ((∏ i ∈ S, normalizedMaskFactor (w i) (d i) (k i) θ : ℝ):ℂ) := by
  simp only [assignedDerivProduct,← Complex.ofReal_mul,← Finset.prod_mul_distrib,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [normalizedMaskFactor_extract (hd i hi),iteratedDeriv_ofReal (hw i hi)]
 theorem actual_assignment_normalized {ι : Type*} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (x : ι → Plane) (θ : ℝ) :
    assignedDerivProduct S
      (fun a t => (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a) t : ℂ)) k θ =
      ((∏ a ∈ S, (sourceAngularRadius N sig (descriptorLength (b a)))⁻¹^(k a) : ℝ):ℂ) *
        (inheritedMaskProduct S b k Q ρ m N lam sig J i x θ : ℂ) := by
  exact assignedDerivProduct_normalized S _ _ k
    (fun a _ => descriptorAngleMask_contDiff Q hQ ρ m N lam sig J i (b a) (x a))
    (fun a _ => (sourceAngularRadius_pos _ _ _).ne') θ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellLeibnizSymbols
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public abbrev PairMaskIndex := PolicyDescriptor × Fin 2
public noncomputable def pairMaskIndices (S : Finset PolicyDescriptor) : Finset PairMaskIndex :=
  S.product Finset.univ
public noncomputable def assignmentScale (S : Finset PolicyDescriptor) (N : ℕ) (sig : ℝ)
    (k : PairMaskIndex → ℕ) : ℝ :=
  ∏ a ∈ pairMaskIndices S, (sourceAngularRadius N sig (descriptorLength a.1))⁻¹^(k a)
theorem paired_inheritedMaskProduct (S : Finset PolicyDescriptor) (k : PairMaskIndex → ℕ)
    (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (x : Fin 2 → Plane) (θ : ℝ) :
    (inheritedMaskProduct (pairMaskIndices S) Prod.fst k Q ρ m N lam sig J i (fun a => x a.2) θ : ℂ) =
      inheritedCircleSymbol S id (fun b => k (b,0)) Q ρ m N lam sig J i (fun _ => 1) (x 0) (sourceUnitDirection θ) *
      conj (inheritedCircleSymbol S id (fun b => k (b,1)) Q ρ m N lam sig J i (fun _ => 1) (x 1) (sourceUnitDirection θ)) := by
  rw [inheritedCircleSymbol_comp,inheritedCircleSymbol_comp]
  simp only [one_mul,Complex.conj_ofReal,← Complex.ofReal_mul]
  congr 1
  simp [inheritedMaskProduct,pairMaskIndices,Finset.prod_product,Fin.prod_univ_two,
    Finset.prod_mul_distrib]
theorem paired_assignment_normalized (S : Finset PolicyDescriptor) (k : PairMaskIndex → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : Fin 2 → Plane) (θ : ℝ) :
    assignedDerivProduct (pairMaskIndices S)
      (fun a t => (descriptorAngleMask Q ρ m N lam sig J i a.1 (x a.2) t : ℂ)) k θ =
    (assignmentScale S N sig k : ℂ) *
      (inheritedCircleSymbol S id (fun b => k (b,0)) Q ρ m N lam sig J i (fun _ => 1) (x 0) (sourceUnitDirection θ) *
      conj (inheritedCircleSymbol S id (fun b => k (b,1)) Q ρ m N lam sig J i (fun _ => 1) (x 1) (sourceUnitDirection θ))) := by
  rw [actual_assignment_normalized _ _ _ _ hQ,paired_inheritedMaskProduct]
  rfl
namespace PositiveDistanceData
theorem pairMaskSymbol_product (d : PositiveDistanceData) (z : Plane × Plane) (θ : ℝ) :
    let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
    d.pairMaskSymbol z (sourceUnitDirection θ) =
      ∏ a ∈ pairMaskIndices S,
        (descriptorAngleMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i a.1 (![z.1,z.2] a.2) θ : ℂ) := by
  simp [pairMaskSymbol,pairMaskIndices,Finset.prod_product,Fin.prod_univ_two,
    Finset.prod_mul_distrib,descriptorAngleMask,descriptorListMask]
theorem pairMaskSymbol_inverse_leibniz (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (z : Plane × Plane) (j : ℕ) (θ : ℝ) :
    let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
    inverseStationaryOperator j (fun t => d.pairMaskSymbol z (sourceUnitDirection t)) θ =
      ((inverseLeibnizTerms j (pairMaskIndices S)).map (fun a =>
        a.1 * ((assignmentScale S d.N d.sig a.2:ℂ) *
          (inheritedCircleSymbol S id (fun b => a.2 (b,0)) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) z.1 (sourceUnitDirection θ) *
            conj (inheritedCircleSymbol S id (fun b => a.2 (b,1)) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) z.2 (sourceUnitDirection θ)))))).sum := by
  dsimp only
  let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  let f : PairMaskIndex → ℝ → ℂ := fun a t =>
    (descriptorAngleMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i a.1 (![z.1,z.2] a.2) t : ℂ)
  have hf : ∀ a ∈ pairMaskIndices S, ContDiff ℝ ∞ (f a) := by
    intro a ha
    exact Complex.ofRealCLM.contDiff.comp
      (descriptorAngleMask_contDiff d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i a.1 (![z.1,z.2] a.2))
  simp_rw [pairMaskSymbol_product]
  change inverseStationaryOperator j (fun t => ∏ a ∈ pairMaskIndices S, f a t) θ = _
  rw [inverseLeibnizTerms_expansion j (pairMaskIndices S) f hf]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  change a.1 * assignedDerivProduct (pairMaskIndices S)
    (fun b t => (descriptorAngleMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i b.1 (![z.1,z.2] b.2) t : ℂ)) a.2 θ = _
  rw [paired_assignment_normalized _ _ _ hQ]
  rfl
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellCoefficientBounds
section
namespace OAI
namespace PlanarFalconer
theorem pair_assignment_endpoint_budget (S : Finset PolicyDescriptor) (k : PairMaskIndex → ℕ)
    (K : ℕ) (hk : ∑ a ∈ pairMaskIndices S, k a ≤ K) (l : Fin 2) :
    ∑ b ∈ S, k (b,l) ≤ K := by
  apply le_trans _ hk
  change (∑ b ∈ S, k (b,l)) ≤ ∑ a ∈ S.product (Finset.univ : Finset (Fin 2)), k a
  rw [Finset.product_eq_sprod,Finset.sum_product S (Finset.univ : Finset (Fin 2)) k]
  apply Finset.sum_le_sum
  intro b hb
  exact Finset.single_le_sum (f := fun y : Fin 2 => k (b,y)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
theorem minimal_assignment_scale (A : ℕ → ℝ) {N q a t j : ℕ} {sig v : ℝ}
    (hsig : 0 ≤ sig) (hq : 0 < q) (hqscale : sig*N ≤ (q:ℝ))
    (hw : a+100*q < t) (hv : (t:ℝ)-sig*N ≤ v)
    {b : ℂ × (PairMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))) :
    assignmentScale (policyDescriptorList A N q a t) N sig b.2 ≤
      (2:ℝ)^((j:ℝ)*(v-a)) := by
  apply high_shell_extracted_scale _ Prod.fst b.2 hsig N a t j
  · intro c hc
    exact policyDescriptor_real_length A hq (Finset.mem_product.mp hc).1
  · have hg := high_shell_gap hqscale hw hv
    have hn : 0 ≤ sig*(N:ℝ) := mul_nonneg hsig (Nat.cast_nonneg _)
    linarith
  · exact hv
  · exact inverseLeibnizTerms_budget j _ hb
theorem minimal_assignment_scale_absorbed (A : ℕ → ℝ) {N q a t j : ℕ} {sig v : ℝ}
    (hsig : 0 ≤ sig) (hq : 0 < q) (hqscale : sig*N ≤ (q:ℝ))
    (hw : a+100*q < t) (hv : (t:ℝ)-sig*N ≤ v)
    {b : ℂ × (PairMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))) :
    0 ≤ (2:ℝ)^(-(j:ℝ)*(v-a))*assignmentScale (policyDescriptorList A N q a t) N sig b.2 ∧
    (2:ℝ)^(-(j:ℝ)*(v-a))*assignmentScale (policyDescriptorList A N q a t) N sig b.2 ≤ 1 := by
  have hpos : 0 ≤ assignmentScale (policyDescriptorList A N q a t) N sig b.2 :=
    Finset.prod_nonneg (fun c _ => pow_nonneg (inv_nonneg.mpr (sourceAngularRadius_pos _ _ _).le) _)
  refine ⟨mul_nonneg (by positivity) hpos,?_⟩
  apply (mul_le_mul_of_nonneg_left (minimal_assignment_scale A hsig hq hqscale hw hv hb)
    (by positivity : 0 ≤ (2:ℝ)^(-(j:ℝ)*(v-a)))).trans_eq
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  convert Real.rpow_zero 2 using 2
  ring
theorem minimal_inverseLeibniz_cost (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q) (j : ℕ) :
    ((inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))).map
      (fun b => ‖b.1‖)).sum ≤
    (inverseStationaryExpr j).cost * (2*((N:ℝ)+1)^3)^(2*j) := by
  apply (inverseLeibnizTerms_cost j _).trans
  apply mul_le_mul_of_nonneg_left _ (inverseStationaryExpr j).cost_nonneg
  apply pow_le_pow_left₀ (by positivity)
  apply max_le
  · have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    nlinarith [one_le_pow₀ (by linarith : (1:ℝ) ≤ (N:ℝ)+1) (n := 3)]
  · have hc : ((policyDescriptorList A N q a t).card:ℝ) ≤ ((N:ℝ)+1)^3 := by
      exact_mod_cast policyDescriptorList_card A hq
    change ((Finset.product (policyDescriptorList A N q a t) (Finset.univ : Finset (Fin 2))).card:ℝ) ≤ _
    rw [Finset.product_eq_sprod,Finset.card_product (policyDescriptorList A N q a t) (Finset.univ : Finset (Fin 2))]
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellEndpointTerms
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ComplexConjugate
namespace PositiveDistanceData
public noncomputable def inverseDescriptorList (d : PositiveDistanceData) : Finset PolicyDescriptor :=
  policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
public noncomputable def inverseEndpointSymbol (d : PositiveDistanceData) (k : PairMaskIndex → ℕ)
    (l : Fin 2) : Plane → UnitCircle → ℂ :=
  inheritedCircleSymbol d.inverseDescriptorList id (fun b => k (b,l)) d.Q d.ρ d.mass
    d.N d.lam d.sig d.J d.i (fun _ => 1)
 theorem inverseEndpointSymbol_measurable (d : PositiveDistanceData) (k : PairMaskIndex → ℕ)
    (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => d.inverseEndpointSymbol k l z.1 z.2) :=
  measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ measurable_const
 theorem inverseEndpointSymbol_norm (d : PositiveDistanceData) (hQ : 0 < d.Q.side) (j : ℕ)
    {b : ℂ × (PairMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList))
    (l : Fin 2) (x : Plane) (dir : UnitCircle) :
    ‖d.inverseEndpointSymbol b.2 l x dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) := by
  exact inheritedCircleSymbol_norm_le _ _ _ _ hQ _ _ _ _ _ _ _ _ (2*j)
    (pair_assignment_endpoint_budget _ _ _ (inverseLeibnizTerms_budget j _ hb) l) x (by simp) dir
 theorem inverseCircleOperator_pair_terms (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (z : Plane × Plane) (j : ℕ) (dir : UnitCircle) :
    inverseCircleOperator j (d.pairMaskSymbol z) dir =
      ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
        b.1 * ((assignmentScale d.inverseDescriptorList d.N d.sig b.2:ℂ) *
          (d.inverseEndpointSymbol b.2 0 z.1 dir * conj (d.inverseEndpointSymbol b.2 1 z.2 dir))))).sum := by
  have h := d.pairMaskSymbol_inverse_leibniz hQ z j (sourceAngle dir)
  simpa only [inverseCircleOperator, sourceUnitDirection_sourceAngle,
    inverseDescriptorList, inverseEndpointSymbol] using h
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellKernelTerms
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
 theorem integrable_list_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (L : List ι) (f : ι → α → ℂ) (hf : ∀ i ∈ L, Integrable (f i) μ) :
    Integrable (fun x => (L.map (fun i => f i x)).sum) μ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hf i (by simp)).add (ih (fun a ha => hf a (by simp [ha])))
 theorem integral_list_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (L : List ι) (f : ι → α → ℂ) (hf : ∀ i ∈ L, Integrable (f i) μ) :
    (∫ x, (L.map (fun i => f i x)).sum ∂μ) = (L.map (fun i => ∫ x, f i x ∂μ)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add (hf i (by simp)) (integrable_list_sum μ L f (fun a ha => hf a (by simp [ha]))),
      ih (fun a ha => hf a (by simp [ha]))]
namespace PositiveDistanceData
 theorem inverse_angular_kernel_terms (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (j : ℕ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (r : ℝ) (z : Plane × Plane) :
    (∫ dir, sourcePlaneWave r dir (z.1-z.2) *
      (ψ dir * inverseCircleOperator j (d.pairMaskSymbol z) dir) ∂sourceArcLength) =
      ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
        b.1 * ((assignmentScale d.inverseDescriptorList d.N d.sig b.2:ℂ) *
          sourceDistanceKernel ψ (d.inverseEndpointSymbol b.2 0)
            (d.inverseEndpointSymbol b.2 1) r z.1 z.2))).sum := by
  let L := inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)
  let f := fun (b : ℂ × (PairMaskIndex → ℕ)) (dir : UnitCircle) =>
    b.1 * ((assignmentScale d.inverseDescriptorList d.N d.sig b.2:ℂ) *
      (sourcePlaneWave r dir (z.1-z.2) * (ψ dir * d.inverseEndpointSymbol b.2 0 z.1 dir *
        conj (d.inverseEndpointSymbol b.2 1 z.2 dir))))
  have he (dir : UnitCircle) : sourcePlaneWave r dir (z.1-z.2) *
      (ψ dir * inverseCircleOperator j (d.pairMaskSymbol z) dir) = (L.map (fun b => f b dir)).sum := by
    rw [d.inverseCircleOperator_pair_terms hQ]
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    dsimp [f]
    ring
  have hi : ∀ b ∈ L, Integrable (f b) sourceArcLength := by
    intro b hb
    have hm₁ : Measurable (fun dir => d.inverseEndpointSymbol b.2 0 z.1 dir) :=
      (d.inverseEndpointSymbol_measurable b.2 0).comp
        (f := fun dir : UnitCircle => (z.1,dir)) (measurable_const.prodMk measurable_id)
    have hm₂ : Measurable (fun dir => d.inverseEndpointSymbol b.2 1 z.2 dir) :=
      (d.inverseEndpointSymbol_measurable b.2 1).comp
        (f := fun dir : UnitCircle => (z.2,dir)) (measurable_const.prodMk measurable_id)
    apply Integrable.const_mul
    apply Integrable.const_mul
    refine Integrable.of_bound ?_
      (P*(symbolDerivativeConstant (2*j)^(2*j))*(symbolDerivativeConstant (2*j)^(2*j))) ?_
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · unfold sourcePlaneWave; fun_prop
      · exact (hψ.mul hm₁).mul (Complex.continuous_conj.measurable.comp hm₂)
    · filter_upwards with dir
      exact distance_integrand_norm_le ψ _ _ hP
        (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
        (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _) hp
        (d.inverseEndpointSymbol_norm hQ j hb 0) (d.inverseEndpointSymbol_norm hQ j hb 1) r dir z.1 z.2
  simp_rw [he]
  rw [integral_list_sum sourceArcLength L f hi]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [f, integral_const_mul, sourceDistanceKernel]
 theorem inverseCircleIntegral_kernel_terms (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (n : ℕ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (r : ℝ) (z : Plane × Plane) :
    sourceInverseCircleIntegral n r (z.1-z.2) ψ (d.pairMaskSymbol z) =
      (((r*dist z.1 z.2)^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        (((r*dist z.1 z.2)⁻¹:ℝ):ℂ)^j *
          ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
            b.1 * ((assignmentScale d.inverseDescriptorList d.N d.sig b.2:ℂ) *
              sourceDistanceKernel ψ (d.inverseEndpointSymbol b.2 0)
                (d.inverseEndpointSymbol b.2 1) r z.1 z.2))).sum := by
  unfold sourceInverseCircleIntegral
  simp only [← dist_eq_norm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact d.inverse_angular_kernel_terms hQ j ψ hψ hP hp r z
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.NormalizedHighShellKernel
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
namespace PositiveDistanceData
public noncomputable def absorbedInverseCoefficient (d : PositiveDistanceData) (j : ℕ)
    (v : ℝ) (b : ℂ × (PairMaskIndex → ℕ)) : ℂ :=
  b.1 * ((2:ℝ)^(-(j:ℝ)*(v-d.a))*assignmentScale d.inverseDescriptorList d.N d.sig b.2 : ℝ)
public noncomputable def normalizedHighShellKernel (d : PositiveDistanceData) (n : ℕ)
    (v r : ℝ) (ψ : UnitCircle → ℂ) (z : Plane × Plane) : ℂ :=
  (((r*(2:ℝ)^(-(d.a:ℝ)))^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
    ((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ) *
      ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
        d.absorbedInverseCoefficient j v b *
          (((((dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)))⁻¹)^j:ℝ):ℂ) *
            sourceDistanceKernel ψ (d.inverseEndpointSymbol b.2 0)
              (d.inverseEndpointSymbol b.2 1) r z.1 z.2))).sum
 theorem absorbedInverseCoefficient_norm (d : PositiveDistanceData)
    (hsig : 0 ≤ d.sig) (hq : 0 < d.q) (hqs : d.sig*d.N ≤ (d.q:ℝ))
    (hw : d.a+100*d.q < d.t) {v : ℝ} (hv : (d.t:ℝ)-d.sig*d.N ≤ v) (j : ℕ)
    {b : ℂ × (PairMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)) :
    ‖d.absorbedInverseCoefficient j v b‖ ≤ ‖b.1‖ := by
  have he := minimal_assignment_scale_absorbed (fun n => d.mass n-(n:ℝ)/(d.N:ℝ))
    hsig hq hqs hw hv hb
  rw [absorbedInverseCoefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simp only [inverseDescriptorList]
  rw [abs_of_nonneg he.1]
  exact (mul_le_mul_of_nonneg_left he.2 (norm_nonneg _)).trans_eq (mul_one _)
 theorem weightedInverseCircle_normalized (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (n : ℕ) (v : ℝ) {r : ℝ} (hr : 0 < r) {z : Plane × Plane} (hz : 0 < dist z.1 z.2)
    (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) :
    (((dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)))^(-(1/2:ℝ)):ℝ):ℂ) *
      sourceInverseCircleIntegral n r (z.1-z.2) ψ (d.pairMaskSymbol z) =
      d.normalizedHighShellKernel n v r ψ z := by
  rw [d.inverseCircleIntegral_kernel_terms hQ n ψ hψ hP hp r z,
    ← mul_assoc, ← Complex.ofReal_mul,
    high_shell_weight_cancellation hr hz (by positivity)]
  unfold normalizedHighShellKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Complex.ofReal_pow, high_shell_inverse_power_split]
  simp only [Complex.ofReal_mul, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [absorbedInverseCoefficient, Complex.ofReal_mul]
  ring
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellCone
section
namespace OAI
namespace PlanarFalconer
open Set Filter
open scoped ContDiff Topology
theorem sourceConeCircle_zero_of_cos_neg (axis θ : ℝ)
    (hc : Real.cos (θ-axis) < 0) : sourceConeCircle axis (sourceUnitDirection θ) = 0 := by
  by_contra hn
  have hs : sourceAngle (sourceUnitDirection (θ-axis)) ∈ Icc (-1/5:ℝ) (1/5) := by
    apply graphConeCutoff_support
    apply subset_closure
    simpa only [Function.mem_support,sourceConeCircle,sourceCircleRotate_comp,
      sub_eq_add_neg] using hn
  have hcos : 0 ≤ Real.cos (sourceAngle (sourceUnitDirection (θ-axis))) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith only [hs.1, Real.one_le_pi_div_two])
      (by linarith only [hs.2, Real.one_le_pi_div_two])
  rw [periodic_sourceAngle Real.cos_periodic] at hcos
  exact (not_lt_of_ge hcos) hc
theorem sourceConeCircle_inverse_germs (axis : ℝ) {φ : ℝ} (hφ : |φ| ≤ 1/20) :
    (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) =ᶠ[𝓝 (φ+axis)] (fun _ => 1) ∧
    (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) =ᶠ[𝓝 (φ+axis+Real.pi)] (fun _ => 0) := by
  constructor
  · filter_upwards [Metric.ball_mem_nhds (φ+axis) (by norm_num : (0:ℝ) < 1/20)] with θ hθ
    have hh : |(θ-axis)-φ| ≤ 1/20 := by
      rw [Metric.mem_ball,Real.dist_eq] at hθ
      convert hθ.le using 1
      congr 1
      ring
    simpa using sourceConeCircle_one_near_centered_angle axis hφ hh
  · have hc : Real.cos (φ+axis+Real.pi-axis) < 0 := by
      have hp : -(Real.pi/2) < φ ∧ φ < Real.pi/2 := by
        have hh := abs_le.mp hφ
        constructor
        · linarith only [hh.1, Real.pi_gt_three]
        · linarith only [hh.2, Real.pi_gt_three]
      rw [show φ+axis+Real.pi-axis = φ+Real.pi by ring,Real.cos_add_pi]
      exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo hp)
    have hne : {θ : ℝ | Real.cos (θ-axis) < 0} ∈ 𝓝 (φ+axis+Real.pi) :=
      (isOpen_lt (Real.continuous_cos.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds hc
    filter_upwards [hne] with θ hθ
    exact sourceConeCircle_zero_of_cos_neg axis θ hθ
theorem sourceConeCircle_uniform_derivatives (n : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ axis : ℝ, ∀ j ≤ n, ∀ θ,
      ‖iteratedDeriv j (fun t => sourceConeCircle axis (sourceUnitDirection t)) θ‖ ≤ P := by
  let f := fun θ => sourceConeCircle 0 (sourceUnitDirection θ)
  have hf : ContDiff ℝ ∞ f := sourceConeCircle_angular_contDiff
  have hp : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (sourceConeCircle 0) (sourceUnitDirection_periodic θ)
  have hj (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ θ, ‖iteratedDeriv j f θ‖ ≤ B := by
    have hpj : Function.Periodic (iteratedDeriv j f) (2*Real.pi) := by
      have he : (fun x => f (x+2*Real.pi)) = f := funext hp
      have hh := iteratedDeriv_comp_add_const j f (2*Real.pi)
      rw [he] at hh
      intro x
      exact (congrFun hh x).symm
    obtain ⟨B,hB⟩ := (hpj.isBounded_of_continuous
      (by positivity : 2*Real.pi ≠ 0) (hf.continuous_iteratedDeriv j
        (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)))).exists_norm_le
    exact ⟨max 0 B,le_max_left _ _,fun θ => (hB _ ⟨θ,rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hb using hj
  refine ⟨∑ j ∈ Finset.range (n+1), B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro axis j hj θ
  rw [sourceConeCircle_rotated_deriv]
  exact (hb j (θ-axis)).trans (Finset.single_le_sum (fun k _ => hB k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ActualHighShellInverse
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace PositiveDistanceData
theorem uniform_actual_high_shell_inverse {sig T : ℝ} (hsig : 0 < sig) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, N₀ ≤ d.N → d.sig = sig →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    ∀ v r : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → (2:ℝ)^(v-1) ≤ r →
    ∀ x ∈ (d.Q.descendant d.X).carrier, ∀ y ∈ (d.Q.descendant d.Y).carrier,
    ‖Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ))*(d.minimalMask (x,y):ℂ) -
      sourceInverseCircleIntegral n r (x-y)
        (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
        (d.pairMaskSymbol (x,y))‖ ≤ ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,hn⟩ := rotated_inverse_circle_power (T := T) (c := 90) (by norm_num) hsig
  obtain ⟨P,hP,hPb⟩ := sourceConeCircle_uniform_derivatives (4*(n+1)+2)
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_actual_pair_derivatives hsig 0 (4*(n+1)+2)
  obtain ⟨N₂,h₂⟩ := hn P C hP hC
  refine ⟨n,max N₁ N₂,?_⟩
  intro d hN hdsig hQ hs hq hqscale hw ht v r hv hr x hx y hy
  subst sig
  let S := policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  let L := (d.t-d.a)/2
  have hLN : L ≤ d.N := by dsimp [L]; omega
  have hcard : S.card ≤ (d.N+1)^3+1 := (policyDescriptorList_card _ hq).trans (by omega)
  have hL : ∀ b ∈ S, descriptorLength b ≤ L := fun b hb => policyDescriptor_length_le_half _ hq hb
  have hder := h₁ d.N ((le_max_left _ _).trans hN) S id (fun _ => 0) hcard
    (by simp) L hL d.Q hQ d.ρ d.mass d.lam d.J d.i (fun _ => 1) x y (by simp) (by simp)
  let f := fun θ => d.pairMaskSymbol (x,y) (sourceUnitDirection θ)
  have he : f = fun θ =>
      inheritedCircleSymbol S id (fun _ => 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) x (sourceUnitDirection θ) *
      conj (inheritedCircleSymbol S id (fun _ => 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (fun _ => 1) y (sourceUnitDirection θ)) :=
    funext (fun θ => d.pairMaskSymbol_inherited (x,y) (sourceUnitDirection θ))
  have hf : ContDiff ℝ ∞ f := by rw [he]; exact hder.1
  have hb : ∀ j ≤ 4*(n+1)+2, ∀ θ, ‖iteratedDeriv j f θ‖ ≤ C*sourceSymbolScale d.N d.sig L^j := by
    rw [he]; exact hder.2
  let axis := sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)
  obtain ⟨φ,hφ,hdir,hgeom⟩ := strong_separation_parent_angle _ _
    (d.Q.descendant_side_pos hQ _) (d.Q.descendant_side_pos hQ _)
    hs.1 hs.2.1 hs.2.2.1 hx hy
  have hdir' : sourceUnitDirection (φ+axis) = sourceRadialUnit y x := by
    have hh := congrArg (sourceCircleRotate axis) hdir
    simpa only [axis,sourceCircleRotate_comp,sourceCircleRotate_add,neg_add_cancel,
      sourceCircleRotate_zero] using hh
  have hval : f (φ+axis) = (d.minimalMask (x,y):ℂ) := by
    change d.pairMaskSymbol (x,y) (sourceUnitDirection (φ+axis)) = _
    rw [hdir',pairMaskSymbol_radial]
  have hslack := d.actual_high_shell_stationary_slack hQ hs hsig.le hqscale hw hv hr (z := (x,y)) hx hy
  have hψ := sourceConeCircle_rotated_contDiff axis
  obtain ⟨hg₁,hg₂⟩ := sourceConeCircle_inverse_germs axis hφ
  have hpψ : Function.Periodic (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) (2*Real.pi) :=
    fun θ => congrArg (sourceConeCircle axis) (sourceUnitDirection_periodic θ)
  have hpf : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (d.pairMaskSymbol (x,y)) (sourceUnitDirection_periodic θ)
  have hh := h₂ d.N ((le_max_right _ _).trans hN) hψ hf hpψ hpf (φ+axis)
    hg₁ hg₂ (sourceSymbolScale_one_le d.N hsig.le L) hslack.1
    (sourceSymbolScale_upper d.N hsig.le hLN) hslack.2 (hPb axis) hb
  rw [hval] at hh
  rw [sourceInverseCircleIntegral_eq n r (φ+axis) hgeom hψ.continuous hf]
  simpa only [dist_eq_norm] using hh
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.WeightedHighShellInverse
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem uniform_weighted_high_shell_inverse {sig T : ℝ} (hsig : 0 < sig) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, N₀ ≤ d.N → d.sig = sig →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    ∀ v r : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → (2:ℝ)^(v-1) ≤ r →
    ∀ x ∈ (d.Q.descendant d.X).carrier, ∀ y ∈ (d.Q.descendant d.Y).carrier,
    ‖(d.spatialWeight (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      (((dist x y/(2:ℝ)^(-(d.a:ℝ)))^(-(1/2:ℝ)):ℝ):ℂ) *
      sourceInverseCircleIntegral n r (x-y)
        (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
        (d.pairMaskSymbol (x,y))‖ ≤ ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_actual_high_shell_inverse (T := T) hsig
  refine ⟨n,N₀,?_⟩
  intro d hN hd hQ hs hq hqs hw ht v r hv hr x hx y hy
  have hb := h₀ d hN hd hQ hs hq hqs hw ht v r hv hr x hx y hy
  have hratio := d.separated_distance_ratio hQ hs (z := (x,y)) hx hy
  let w := (dist x y/(2:ℝ)^(-(d.a:ℝ)))^(-(1/2:ℝ))
  have hw0 : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith :
    1 ≤ dist x y/(2:ℝ)^(-(d.a:ℝ))) (by norm_num)
  have he : (d.spatialWeight (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      (w:ℂ)*sourceInverseCircleIntegral n r (x-y)
        (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
        (d.pairMaskSymbol (x,y)) =
      (w:ℂ)*(Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ))*(d.minimalMask (x,y):ℂ) -
        sourceInverseCircleIntegral n r (x-y)
          (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
          (d.pairMaskSymbol (x,y))) := by
    simp only [spatialWeight,Complex.ofReal_mul]
    dsimp [w]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0]
  exact (mul_le_mul_of_nonneg_left hb hw0).trans
    (by simpa using mul_le_mul_of_nonneg_right hw1 (by positivity : 0 ≤ ((2:ℝ)^d.N)^(-T)))
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.NormalizedHighShellError
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
 theorem measurable_list_sum {α ι : Type*} [MeasurableSpace α] (L : List ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ L, Measurable (f i)) :
    Measurable (fun x => (L.map (fun i => f i x)).sum) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hf i (by simp)).add (ih (fun a ha => hf a (by simp [ha])))
namespace PositiveDistanceData
 theorem normalizedHighShellKernel_measurable (d : PositiveDistanceData) (n : ℕ)
    (v : ℝ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) :
    Measurable (fun p : ℝ × (Plane × Plane) => d.normalizedHighShellKernel n v p.1 ψ p.2) := by
  unfold normalizedHighShellKernel
  apply Measurable.mul
  · fun_prop
  · apply Finset.measurable_sum
    intro j _
    apply Measurable.mul
    · fun_prop
    · apply measurable_list_sum
      intro b _
      apply Measurable.const_mul
      apply Measurable.mul
      · fun_prop
      · exact measurable_sourceDistanceKernel ψ _ _ hψ
          (d.inverseEndpointSymbol_measurable b.2 0) (d.inverseEndpointSymbol_measurable b.2 1)
 theorem uniform_normalized_high_shell_error {sig T : ℝ} (hsig : 0 < sig) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, N₀ ≤ d.N → d.sig = sig →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    ∀ v r : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → (2:ℝ)^(v-1) ≤ r →
    ∀ x ∈ (d.Q.descendant d.X).carrier, ∀ y ∈ (d.Q.descendant d.Y).carrier,
    ‖(d.spatialWeight (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      d.normalizedHighShellKernel n v r
        (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y))) (x,y)‖ ≤
      ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_weighted_high_shell_inverse (T := T) hsig
  refine ⟨n,N₀,?_⟩
  intro d hN hd hQ hs hq hqs hw ht v r hv hr x hx y hy
  have he := h₀ d hN hd hQ hs hq hqs hw ht v r hv hr x hx y hy
  have hrp : 0 < r := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hr
  have hdist : 0 < dist x y := by
    have h := (d.separated_distance_ratio hQ hs (z := (x,y)) hx hy).1
    have hp : 0 < (2:ℝ)^(-(d.a:ℝ)) := by positivity
    exact (mul_pos (by norm_num : (0:ℝ) < 96) hp).trans_le ((le_div_iff₀ hp).mp h)
  rw [d.weightedInverseCircle_normalized hQ n v (r := r) hrp (z := (x,y)) hdist _
    (measurable_sourceConeCircle _) (by norm_num : (0:ℝ) ≤ 1) (sourceConeCircle_norm_le _)] at he
  exact he
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ListBoundedFunctions
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
theorem list_sum_measurable_bounded {ι : Type*} (L : List ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ L, Measurable (F i) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖F i r‖ ≤ C) :
    Measurable (fun r => (L.map (fun i => F i r)).sum) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖(L.map (fun i => F i r)).sum‖ ≤ C := by
  induction L with
  | nil => exact ⟨by simp,
      0,le_rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨ha,A,hA,hAb⟩ := hF a (by simp)
    obtain ⟨hl,D,hD,hDb⟩ := ih (fun i hi => hF i (by simp [hi]))
    refine ⟨?_,A+D,add_nonneg hA hD,?_⟩
    · exact ha.add hl
    intro r
    simpa using (norm_add_le (F a r) ((L.map (fun i => F i r)).sum)).trans
      (add_le_add (hAb r) (hDb r))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SpatialFourierIntegration
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
open scoped ComplexConjugate
public noncomputable def spatialPairPhase (s : ℝ) (ξ : Plane) (z : Plane × Plane) : ℂ :=
  spatialFourierPhase s ξ z.1 * conj (spatialFourierPhase s ξ z.2)
theorem spatialPairPhase_continuous (s : ℝ) :
    Continuous (fun p : Plane × (Plane × Plane) => spatialPairPhase s p.1 p.2) := by
  unfold spatialPairPhase spatialFourierPhase
  (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; fun_prop)
theorem spatialPairPhase_norm (s : ℝ) (ξ : Plane) (z : Plane × Plane) :
    ‖spatialPairPhase s ξ z‖ = 1 := by
  simp [spatialPairPhase, spatialFourierPhase_norm]
theorem spatialFourier_joint_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (μ : Measure (Plane × Plane)) [IsFiniteMeasure μ]
    (A : Plane × Plane → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    Integrable (fun p : Plane × (Plane × Plane) =>
      spatialFourierCoeff δ L hδ hL j p.1 * (spatialPairPhase s p.1 p.2 * A p.2))
      (volume.prod μ) := by
  have hm : AEStronglyMeasurable (fun p : Plane × (Plane × Plane) =>
      spatialFourierCoeff δ L hδ hL j p.1 * (spatialPairPhase s p.1 p.2 * A p.2))
      (volume.prod μ) :=
    (spatialFourierCoeff δ L hδ hL j).continuous.aestronglyMeasurable.comp_fst.mul
      ((spatialPairPhase_continuous s).aestronglyMeasurable.mul
        hA.aestronglyMeasurable.comp_snd)
  apply (((spatialFourierCoeff_integrable δ L hδ hL j).norm.comp_fst μ).mul_const C).mono' hm
  filter_upwards with p
  simp only [norm_mul, spatialPairPhase_norm, one_mul]
  exact mul_le_mul_of_nonneg_left (hb p.2) (norm_nonneg _)
theorem spatialFourier_integral_swap (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (μ : Measure (Plane × Plane)) [IsFiniteMeasure μ]
    (A : Plane × Plane → ℂ) (hA : Measurable A) {C : ℝ}
    (hb : ∀ z, ‖A z‖ ≤ C) :
    (∫ z, spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (z.1-z.2)) * A z ∂μ) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        ∫ z, spatialPairPhase s ξ z * A z ∂μ := by
  have he (z : Plane × Plane) :
      spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (z.1-z.2)) * A z =
        ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ * (spatialPairPhase s ξ z * A z) := by
    rw [← spatialFourierSeparation, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp [spatialPairPhase]
    ring
  simp_rw [he]
  simpa only [integral_const_mul] using
    (integral_integral_swap (f := fun ξ z => spatialFourierCoeff δ L hδ hL j ξ *
      (spatialPairPhase s ξ z * A z))
      (spatialFourier_joint_integrable δ L hδ hL j s μ A hA hb)).symm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SpatialPhasedSymbols
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ComplexConjugate
public noncomputable def spatialPhasedSymbol (s : ℝ) (ξ : Plane)
    (b : Plane → UnitCircle → ℂ) (x : Plane) (ω : UnitCircle) : ℂ :=
  spatialFourierPhase s ξ x * b x ω
theorem spatialPhasedSymbol_norm (s : ℝ) (ξ : Plane)
    (b : Plane → UnitCircle → ℂ) (x : Plane) (ω : UnitCircle) :
    ‖spatialPhasedSymbol s ξ b x ω‖ = ‖b x ω‖ := by
  simp [spatialPhasedSymbol, spatialFourierPhase_norm]
theorem spatialPhasedSymbol_measurable (s : ℝ) (ξ : Plane)
    (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2)) :
    Measurable (fun z : Plane × UnitCircle => spatialPhasedSymbol s ξ b z.1 z.2) := by
  apply Measurable.mul _ hb
  unfold spatialFourierPhase
  (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; fun_prop)
theorem spatialPhased_inherited {ι : Type*} (S : Finset ι) (d : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (s : ℝ) (ξ x : Plane) (ω : UnitCircle) :
    spatialPhasedSymbol s ξ (inheritedCircleSymbol S d k Q ρ m N lam sig J i h) x ω =
      inheritedCircleSymbol S d k Q ρ m N lam sig J i
        (fun x => spatialFourierPhase s ξ x * h x) x ω := by
  simp only [spatialPhasedSymbol, inheritedCircleSymbol, mul_assoc]
theorem sourceDistanceKernel_phased (s : ℝ) (ξ : Plane) (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (r : ℝ) (x y : Plane) :
    sourceDistanceKernel ψ (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r x y =
      spatialPairPhase s ξ (x,y) * sourceDistanceKernel ψ b₁ b₂ r x y := by
  simp only [sourceDistanceKernel, spatialPhasedSymbol, spatialPairPhase, map_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialPhasedDistanceForm
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
 theorem spatialPhasedDistanceF_formula (s : ℝ) (ξ : Plane)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    sourceDistanceF ψ
      (fun z => sourceAngularTransform ρ X M₁ (spatialPhasedSymbol s ξ b₁) z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ (spatialPhasedSymbol s ξ b₂) z.1 z.2) r =
      (M₁*M₂)⁻¹ • (∫ z, spatialPairPhase s ξ z * sourceDistanceKernel ψ b₁ b₂ r z.1 z.2
        ∂((ρ.restrict X).prod (ν.restrict Y))) := by
  have hm₁ := spatialPhasedSymbol_measurable s ξ b₁ h₁
  have hm₂ := spatialPhasedSymbol_measurable s ξ b₂ h₂
  have hb₁' : ∀ x ω, ‖spatialPhasedSymbol s ξ b₁ x ω‖ ≤ B₁ := by
    intro x ω; rw [spatialPhasedSymbol_norm]; exact hb₁ x ω
  have hb₂' : ∀ x ω, ‖spatialPhasedSymbol s ξ b₂ x ω‖ ≤ B₂ := by
    intro x ω; rw [spatialPhasedSymbol_norm]; exact hb₂ x ω
  rw [sourceDistanceF_endpoint_integral ρ ν X Y M₁ M₂ ψ _ _ hψ hm₁ hm₂
    hP hB₁ hB₂ hp hb₁' hb₂']
  have hm : Measurable (fun z : Plane × Plane => sourceDistanceKernel ψ
      (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r z.1 z.2) :=
    (measurable_sourceDistanceKernel ψ _ _ hψ hm₁ hm₂).comp (f := fun z : Plane × Plane => (r,z))
      (show Measurable (fun z : Plane × Plane => (r,z)) from measurable_const.prodMk measurable_id)
  have hi : Integrable (fun z : Plane × Plane => sourceDistanceKernel ψ
      (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r z.1 z.2)
      ((ρ.restrict X).prod (ν.restrict Y)) :=
    Integrable.of_bound hm.aestronglyMeasurable (P*B₁*B₂*sourceArcLength.real univ)
      (Eventually.of_forall (fun z => sourceDistanceKernel_norm_le ψ _ _ hP hB₁ hB₂
        hp hb₁' hb₂' r z.1 z.2))
  rw [← integral_prod _ hi]
  simp_rw [sourceDistanceKernel_phased]
 theorem spatialPhasedDistanceF_joint_measurable (s : ℝ)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) :
    Measurable (fun p : Plane × ℝ => sourceDistanceF ψ
      (fun z => sourceAngularTransform ρ X M₁ (spatialPhasedSymbol s p.1 b₁) z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ (spatialPhasedSymbol s p.1 b₂) z.1 z.2) p.2) := by
  simp_rw [spatialPhasedDistanceF_formula s _ ρ ν X Y M₁ M₂ ψ b₁ b₂ hψ h₁ h₂
    hP hB₁ hB₂ hp hb₁ hb₂]
  have hphase : Measurable (fun p : (Plane × ℝ) × (Plane × Plane) =>
      spatialPairPhase s p.1.1 p.2) :=
    (spatialPairPhase_continuous s).measurable.comp (f := fun p : (Plane × ℝ) × (Plane × Plane) => (p.1.1,p.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hkernel : Measurable (fun p : (Plane × ℝ) × (Plane × Plane) =>
      sourceDistanceKernel ψ b₁ b₂ p.1.2 p.2.1 p.2.2) :=
    (measurable_sourceDistanceKernel ψ b₁ b₂ hψ h₁ h₂).comp (f := fun p : (Plane × ℝ) × (Plane × Plane) => (p.1.2,p.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable (fun p : Plane × ℝ =>
      ∫ z, spatialPairPhase s p.1 z * sourceDistanceKernel ψ b₁ b₂ p.2 z.1 z.2
        ∂((ρ.restrict X).prod (ν.restrict Y))) :=
    (hphase.mul hkernel).stronglyMeasurable.integral_prod_right'.measurable
  exact hm.const_smul ((M₁*M₂)⁻¹ : ℝ)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RootEndpointData
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public structure RootEndpointData where
  Q : DyadicSquare
  ρ : Measure Plane
  mass : ℝ → ℝ
  lam : ℝ
  J : ℕ
  i : ℕ
  S : Finset PolicyDescriptor
namespace RootEndpointData
public noncomputable def mask (d : RootEndpointData) (N : ℕ) (sig : ℝ) : Plane → UnitCircle → ℝ :=
  descriptorListMask d.Q d.ρ d.mass N d.lam sig d.J d.i d.S
public noncomputable def symbol (d : RootEndpointData) (N : ℕ) (sig : ℝ)
    (k : PolicyDescriptor → ℕ) (h : Plane → ℂ) : Plane → UnitCircle → ℂ :=
  inheritedCircleSymbol d.S id k d.Q d.ρ d.mass N d.lam sig d.J d.i h
theorem symbol_zero (d : RootEndpointData) (N : ℕ) (sig : ℝ) (x : Plane) (dir : UnitCircle) :
    d.symbol N sig (fun _ => 0) (fun _ => 1) x dir = (d.mask N sig x dir : ℂ) :=
  inheritedCircleSymbol_zero_assignment _ _ _ _ _ _ _ _ _ _ _
theorem mask_bounds (d : RootEndpointData) (hQ : 0 < d.Q.side)
    (N : ℕ) (sig : ℝ) (x : Plane) (dir : UnitCircle) :
    0 ≤ d.mask N sig x dir ∧ d.mask N sig x dir ≤ 1 :=
  descriptorListMask_bounds _ hQ _ _ _ _ _ _ _ _ _ _
theorem mask_measurable (d : RootEndpointData) (N : ℕ) (sig : ℝ) :
    Measurable (fun z : Plane × UnitCircle => d.mask N sig z.1 z.2) :=
  measurable_descriptorListMask _ _ _ _ _ _ _ _ _
public noncomputable def ofOuter (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig kap : ℝ) (c : ℕ) : RootEndpointData :=
  ⟨Q,ρ,m,lam,sourceSmoothingLevels sig kap,0,
    outerDescriptorList m N (sourcePolicyBlock N kap) c⟩
end RootEndpointData
theorem outerDescriptorList_length (m : ℝ → ℝ) {N q c : ℕ}
    (hq : 0 < q) {b : PolicyDescriptor} (hb : b ∈ outerDescriptorList m N q c) :
    descriptorLength b ≤ max c ((N-c)/2) := by
  obtain rfl | hb := Finset.mem_insert.mp hb
  · simp [descriptorLength]
  · exact (policyDescriptor_length_le_half _ hq hb).trans (le_max_right _ _)
theorem outerDescriptorList_half (m : ℝ → ℝ) {N q c : ℕ}
    (hq : 0 < q) (hc : 2*c ≤ N) {b : PolicyDescriptor}
    (hb : b ∈ outerDescriptorList m N q c) : descriptorLength b ≤ N/2 := by
  exact (outerDescriptorList_length m hq hb).trans (max_le (by omega) (by omega))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootPairDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem uniform_root_pair_derivatives {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ d e : RootEndpointData, 0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    ∀ k l : PolicyDescriptor → ℕ, (∑ b ∈ d.S, k b) ≤ K → (∑ b ∈ e.S, l b) ≤ K →
    ∀ L : ℕ, (∀ b ∈ d.S, descriptorLength b ≤ L) →
    (∀ b ∈ e.S, descriptorLength b ≤ L) →
    ∀ (h g : Plane → ℂ) (x y : Plane), ‖h x‖ ≤ 1 → ‖g y‖ ≤ 1 →
    let f := fun θ => d.symbol N sig k h x (sourceUnitDirection θ) *
      conj (e.symbol N sig l g y (sourceUnitDirection θ))
    ContDiff ℝ ∞ f ∧ ∀ j ≤ n, ∀ θ, ‖iteratedDeriv j f θ‖ ≤ C*sourceSymbolScale N sig L^j := by
  obtain ⟨C,hC,N₀,h₀⟩ := uniform_actual_symbol_derivatives_upto hsig K n
  refine ⟨C*C*2^n,by positivity,N₀,?_⟩
  intro N hN d e hd he hc₁ hc₂ k l hk hl L hL₁ hL₂ h g x y hx hy
  have hf := inheritedCircleSymbol_contDiff d.S id k d.Q hd d.ρ d.mass N d.lam sig d.J d.i h x
  have hg := inheritedCircleSymbol_contDiff e.S id l e.Q he e.ρ e.mass N e.lam sig e.J e.i g y
  refine ⟨hf.mul (Complex.conjCLE.contDiff.comp hg),?_⟩
  exact complex_pair_derivatives_upto hf hg hC hC (sourceSymbolScale_pos N sig L).le n
    (h₀ N hN d.S id k hc₁ hk L hL₁ d.Q hd d.ρ d.mass d.lam d.J d.i h x hx)
    (h₀ N hN e.S id l hc₂ hl L hL₂ e.Q he e.ρ e.mass e.lam e.J e.i g y hy)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.RootPairSymbols
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def rootPairSymbol (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (dir : UnitCircle) : ℂ :=
  (d.mask N sig z.1 dir : ℂ)*(e.mask N sig z.2 dir : ℂ)
public noncomputable def rootPairMask (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) : ℝ :=
  d.mask N sig z.1 (sourceRadialUnit z.2 z.1) *
    e.mask N sig z.2 (sourceRadialUnit z.2 z.1)
public noncomputable def rootSpatialWeight (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) : ℝ :=
  (dist z.1 z.2)^(-(1/2:ℝ)) * rootPairMask d e N sig z
theorem rootPairSymbol_inherited (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (dir : UnitCircle) :
    rootPairSymbol d e N sig z dir =
      d.symbol N sig (fun _ => 0) (fun _ => 1) z.1 dir *
      conj (e.symbol N sig (fun _ => 0) (fun _ => 1) z.2 dir) := by
  rw [RootEndpointData.symbol_zero,RootEndpointData.symbol_zero,Complex.conj_ofReal]
  rfl
theorem rootPairSymbol_radial (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) :
    rootPairSymbol d e N sig z (sourceRadialUnit z.2 z.1) = (rootPairMask d e N sig z : ℂ) := by
  simp only [rootPairSymbol,rootPairMask,Complex.ofReal_mul]
theorem rootPairMask_measurable (d e : RootEndpointData) (N : ℕ) (sig : ℝ) :
    Measurable (rootPairMask d e N sig) := by
  have h₁ := (d.mask_measurable N sig).comp
    (f := fun z : Plane × Plane => (z.1,sourceRadialUnit z.2 z.1))
    (measurable_fst.prodMk measurable_pairRadialUnit)
  have h₂ := (e.mask_measurable N sig).comp
    (f := fun z : Plane × Plane => (z.2,sourceRadialUnit z.2 z.1))
    (measurable_snd.prodMk measurable_pairRadialUnit)
  exact h₁.mul h₂
theorem rootPairMask_bounds (d e : RootEndpointData) (hd : 0 < d.Q.side) (he : 0 < e.Q.side)
    (N : ℕ) (sig : ℝ) (z : Plane × Plane) :
    0 ≤ rootPairMask d e N sig z ∧ rootPairMask d e N sig z ≤ 1 := by
  have h₁ := d.mask_bounds hd N sig z.1 (sourceRadialUnit z.2 z.1)
  have h₂ := e.mask_bounds he N sig z.2 (sourceRadialUnit z.2 z.1)
  exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2⟩
theorem rootSpatialWeight_measurable (d e : RootEndpointData) (N : ℕ) (sig : ℝ) :
    Measurable (rootSpatialWeight d e N sig) :=
  ((continuous_fst.dist continuous_snd).measurable.pow_const _).mul (rootPairMask_measurable d e N sig)
theorem rootSpatialWeight_nonneg (d e : RootEndpointData) (hd : 0 < d.Q.side) (he : 0 < e.Q.side)
    (N : ℕ) (sig : ℝ) (z : Plane × Plane) : 0 ≤ rootSpatialWeight d e N sig z :=
  mul_nonneg (Real.rpow_nonneg dist_nonneg _) (rootPairMask_bounds d e hd he N sig z).1
theorem rootSpatialWeight_le (d e : RootEndpointData) (hd : 0 < d.Q.side) (he : 0 < e.Q.side)
    (N : ℕ) (sig : ℝ) {δ : ℝ} (hδ : 0 < δ) {z : Plane × Plane} (hz : δ ≤ dist z.1 z.2) :
    rootSpatialWeight d e N sig z ≤ δ^(-(1/2:ℝ)) := by
  apply (mul_le_of_le_one_right (Real.rpow_nonneg dist_nonneg _)
    (rootPairMask_bounds d e hd he N sig z).2).trans
  exact Real.rpow_le_rpow_of_nonpos hδ hz (by norm_num)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootWeightedDistance
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal
public noncomputable def rootWeightedPair (d e : RootEndpointData) (N : ℕ) (sig : ℝ) :
    Measure (Plane × Plane) :=
  (d.ρ.prod e.ρ).withDensity (fun z => ENNReal.ofReal (rootSpatialWeight d e N sig z))
public noncomputable def rootWeightedDistance (d e : RootEndpointData) (N : ℕ) (sig : ℝ) : Measure ℝ :=
  Measure.map (fun z : Plane × Plane => dist z.1 z.2) (rootWeightedPair d e N sig)
theorem rootWeightedPair_le (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2) :
    rootWeightedPair d e N sig ≤ ENNReal.ofReal (δ^(-(1/2:ℝ))) • d.ρ.prod e.ρ := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [hsep] with z hz
  exact ENNReal.ofReal_le_ofReal (rootSpatialWeight_le d e hd he N sig hδ hz)
theorem rootWeightedPair_isFinite (d e : RootEndpointData) [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (N : ℕ) (sig : ℝ) (hd : 0 < d.Q.side) (he : 0 < e.Q.side) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2) :
    IsFiniteMeasure (rootWeightedPair d e N sig) := by
  constructor
  apply (Measure.le_iff.mp (rootWeightedPair_le d e N sig hd he hδ hsep) univ MeasurableSet.univ).trans_lt
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem rootWeightedDistance_isFinite (d e : RootEndpointData) [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (N : ℕ) (sig : ℝ) (hd : 0 < d.Q.side) (he : 0 < e.Q.side) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2) :
    IsFiniteMeasure (rootWeightedDistance d e N sig) := by
  let := rootWeightedPair_isFinite d e N sig hd he hδ hsep
  unfold rootWeightedDistance
  infer_instance
theorem integral_rootWeightedDistance (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (F : ℝ → ℂ) (hF : AEStronglyMeasurable F (rootWeightedDistance d e N sig)) :
    (∫ t, F t ∂rootWeightedDistance d e N sig) =
      ∫ z, rootSpatialWeight d e N sig z • F (dist z.1 z.2) ∂d.ρ.prod e.ρ := by
  rw [rootWeightedDistance,integral_map (by fun_prop) hF,rootWeightedPair]
  calc
    _ = ∫ z, (ENNReal.ofReal (rootSpatialWeight d e N sig z)).toReal • F (dist z.1 z.2) ∂d.ρ.prod e.ρ :=
      integral_withDensity_eq_integral_toReal_smul
        (rootSpatialWeight_measurable d e N sig).ennreal_ofReal
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [ENNReal.toReal_ofReal (rootSpatialWeight_nonneg d e hd he N sig z)]
theorem rootWeightedDistance_fourier (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig r : ℝ) :
    charFun (rootWeightedDistance d e N sig) r =
      ∫ z, (rootSpatialWeight d e N sig z : ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ))
        ∂d.ρ.prod e.ρ := by
  rw [charFun_apply_real,integral_rootWeightedDistance d e hd he N sig _ (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring_nf
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RootStationaryScale
section
namespace OAI
namespace PlanarFalconer
theorem root_symbol_scale_square {sig : ℝ} (hsig : 0 ≤ sig) (hsmall : sig ≤ 1/4)
    (N L : ℕ) (hL : 2*L ≤ N) :
    sourceSymbolScale N sig L^2 ≤ ((2:ℝ)^N)^(1-2*sig) := by
  have hL' : 2*(L:ℝ) ≤ (N:ℝ) := by exact_mod_cast hL
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hns := mul_nonneg hn hsig
  have hbase : sourceSymbolScale N sig L ≤ (2:ℝ)^((N:ℝ)*(1/2-sig)) := by
    rw [sourceSymbolScale_dyadic]
    apply max_le <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    · nlinarith [mul_nonneg hn (sub_nonneg.mpr hsmall)]
    · nlinarith
  apply (pow_le_pow_left₀ (sourceSymbolScale_pos N sig L).le hbase 2).trans_eq
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
theorem root_frequency_lower {sig δ : ℝ} (hsig : 0 < sig) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r d : ℝ,
    (2:ℝ)^((N:ℝ)-1) ≤ r → δ ≤ d →
    ((2:ℝ)^N)^(1-sig) ≤ r*d := by
  obtain ⟨N₀,h₀⟩ := fixed_constant_absorbed hsig (2/δ)
  refine ⟨N₀,?_⟩
  intro N hN r d hr hd
  have hconst := (div_le_iff₀ hδ).mp (h₀ N hN)
  have hprod : (2:ℝ)^N/2*δ ≤ r*d := by
    have hr' : (2:ℝ)^N/2 ≤ r := by
      simpa [Real.rpow_sub (by norm_num : (0:ℝ) < 2)] using hr
    exact mul_le_mul hr' hd hδ.le ((by positivity : 0 < (2:ℝ)^N/2).trans_le hr').le
  apply le_trans _ hprod
  have hp : 0 < ((2:ℝ)^N)^sig := by positivity
  rw [Real.rpow_sub (by positivity : (0:ℝ) < (2:ℝ)^N),Real.rpow_one]
  apply (div_le_iff₀ hp).mpr
  have hh := mul_le_mul_of_nonneg_left hconst (by positivity : 0 ≤ (2:ℝ)^N/2)
  nlinarith
theorem root_stationary_slack {sig δ : ℝ} (hsig : 0 < sig) (hsmall : sig ≤ 1/4)
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℕ, 2*L ≤ N → ∀ r d : ℝ,
    (2:ℝ)^((N:ℝ)-1) ≤ r → δ ≤ d →
    ((2:ℝ)^N)^sig ≤ r*d ∧
    sourceSymbolScale N sig L^2/(r*d) ≤ ((2:ℝ)^N)^(-sig) := by
  obtain ⟨N₀,h₀⟩ := root_frequency_lower hsig hδ
  refine ⟨N₀,?_⟩
  intro N hN L hL r d hr hd
  have hΛ := h₀ N hN r d hr hd
  have hΛpos : 0 < r*d := (by positivity : 0 < ((2:ℝ)^N)^(1-sig)).trans_le hΛ
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hR (by linarith : sig ≤ 1-sig)).trans hΛ,?_⟩
  apply (div_le_iff₀ hΛpos).mpr
  calc
    _ ≤ ((2:ℝ)^N)^(1-2*sig) := root_symbol_scale_square hsig.le hsmall N L hL
    _ = ((2:ℝ)^N)^(-sig)*((2:ℝ)^N)^(1-sig) := by
      rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hΛ (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RootHighShellInverse
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology ComplexConjugate
theorem uniform_root_high_shell_inverse {sig δ T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∀ b ∈ d.S, descriptorLength b ≤ N/2) →
    (∀ b ∈ e.S, descriptorLength b ≤ N/2) →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ r : ℝ, (2:ℝ)^((N:ℝ)-1) ≤ r →
    ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y →
    ‖Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ))*(rootPairMask d e N sig (x,y):ℂ) -
      sourceInverseCircleIntegral n r (x-y) (sourceConeCircle (sourceParentAxis U V))
        (rootPairSymbol d e N sig (x,y))‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := rotated_inverse_circle_power (T := T) (c := 1) (by norm_num) hsig
  obtain ⟨P,hP,hPb⟩ := sourceConeCircle_uniform_derivatives (4*(n+1)+2)
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_root_pair_derivatives hsig 0 (4*(n+1)+2)
  obtain ⟨N₂,h₂⟩ := hn P C hP hC
  obtain ⟨N₃,h₃⟩ := root_stationary_slack hsig hsmall hδ
  refine ⟨n,max (max N₁ N₂) N₃,?_⟩
  intro N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ N := (le_max_right _ _).trans hN
  have hder := h₁ N hN₁ d e hd he hc₁ hc₂ (fun _ => 0) (fun _ => 0)
    (by simp) (by simp) (N/2) hL₁ hL₂ (fun _ => 1) (fun _ => 1) x y (by simp) (by simp)
  let f := fun θ => rootPairSymbol d e N sig (x,y) (sourceUnitDirection θ)
  have hf : ContDiff ℝ ∞ f := by
    simpa only [f,rootPairSymbol_inherited] using hder.1
  have hb : ∀ j ≤ 4*(n+1)+2, ∀ θ, ‖iteratedDeriv j f θ‖ ≤ C*sourceSymbolScale N sig (N/2)^j := by
    simpa only [f,rootPairSymbol_inherited] using hder.2
  let axis := sourceParentAxis U V
  obtain ⟨φ,hφ,hdir,hgeom⟩ := strong_separation_parent_angle U V hU hV hUs hVs hsep hx hy
  have hdir' : sourceUnitDirection (φ+axis) = sourceRadialUnit y x := by
    have hh := congrArg (sourceCircleRotate axis) hdir
    simpa only [axis,sourceCircleRotate_comp,sourceCircleRotate_add,neg_add_cancel,
      sourceCircleRotate_zero] using hh
  have hval : f (φ+axis) = (rootPairMask d e N sig (x,y):ℂ) := by
    change rootPairSymbol d e N sig (x,y) (sourceUnitDirection (φ+axis)) = _
    rw [hdir',rootPairSymbol_radial]
  have hslack := h₃ N hN₃ (N/2) (by omega) r (dist x y) hr hxy
  have hψ := sourceConeCircle_rotated_contDiff axis
  obtain ⟨hg₁,hg₂⟩ := sourceConeCircle_inverse_germs axis hφ
  have hpψ : Function.Periodic (fun θ => sourceConeCircle axis (sourceUnitDirection θ)) (2*Real.pi) :=
    fun θ => congrArg (sourceConeCircle axis) (sourceUnitDirection_periodic θ)
  have hpf : Function.Periodic f (2*Real.pi) :=
    fun θ => congrArg (rootPairSymbol d e N sig (x,y)) (sourceUnitDirection_periodic θ)
  have hh := h₂ N hN₂ hψ hf hpψ hpf (φ+axis) hg₁ hg₂
    (sourceSymbolScale_one_le N hsig.le (N/2))
    (by simpa only [one_mul] using hslack.1)
    (sourceSymbolScale_upper N hsig.le (Nat.div_le_self N 2))
    (by simpa only [neg_mul,one_mul] using hslack.2) (hPb axis) hb
  rw [hval] at hh
  rw [sourceInverseCircleIntegral_eq n r (φ+axis) hgeom hψ.continuous hf]
  simpa only [dist_eq_norm] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootWeightedInverse
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_root_weighted_inverse {sig δ T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∀ b ∈ d.S, descriptorLength b ≤ N/2) →
    (∀ b ∈ e.S, descriptorLength b ≤ N/2) →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ r : ℝ, (2:ℝ)^((N:ℝ)-1) ≤ r →
    ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y →
    ‖(rootSpatialWeight d e N sig (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      (((dist x y)^(-(1/2:ℝ)):ℝ):ℂ) *
        sourceInverseCircleIntegral n r (x-y) (sourceConeCircle (sourceParentAxis U V))
          (rootPairSymbol d e N sig (x,y))‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₁,h₁⟩ := uniform_root_high_shell_inverse (T := T+1) hsig hsmall hδ
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (δ^(-(1/2:ℝ)))
  refine ⟨n,max N₁ N₂,?_⟩
  intro N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hb := h₁ N ((le_max_left _ _).trans hN) d e hd he hc₁ hc₂ hL₁ hL₂
    U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hw0 : 0 ≤ (dist x y)^(-(1/2:ℝ)) := Real.rpow_nonneg dist_nonneg _
  have hw : (dist x y)^(-(1/2:ℝ)) ≤ ((2:ℝ)^N)^(1:ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hδ hxy (by norm_num)).trans (h₂ N ((le_max_right _ _).trans hN))
  have hexp : ((2:ℝ)^N)^(1:ℝ)*((2:ℝ)^N)^(-(T+1)) = ((2:ℝ)^N)^(-T) := by
    rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
    congr 1
    ring
  have heq : (rootSpatialWeight d e N sig (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      (((dist x y)^(-(1/2:ℝ)):ℝ):ℂ) *
        sourceInverseCircleIntegral n r (x-y) (sourceConeCircle (sourceParentAxis U V))
          (rootPairSymbol d e N sig (x,y)) =
      (((dist x y)^(-(1/2:ℝ)):ℝ):ℂ) *
        (Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ))*(rootPairMask d e N sig (x,y):ℂ) -
          sourceInverseCircleIntegral n r (x-y) (sourceConeCircle (sourceParentAxis U V))
            (rootPairSymbol d e N sig (x,y))) := by
    simp only [rootSpatialWeight,Complex.ofReal_mul]
    ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0]
  exact (mul_le_mul hw hb (norm_nonneg _) (by positivity)).trans_eq hexp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootLeibniz
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public abbrev RootMaskIndex := PolicyDescriptor ⊕ PolicyDescriptor
public noncomputable def rootMaskIndices (d e : RootEndpointData) : Finset RootMaskIndex := d.S.disjSum e.S
public def rootMaskDescriptor : RootMaskIndex → PolicyDescriptor := Sum.elim id id
public noncomputable def rootAngleFactor (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) : RootMaskIndex → ℝ → ℝ :=
  Sum.elim
    (fun b => descriptorAngleMask d.Q d.ρ d.mass N d.lam sig d.J d.i b z.1)
    (fun b => descriptorAngleMask e.Q e.ρ e.mass N e.lam sig e.J e.i b z.2)
public noncomputable def rootAssignmentScale (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (k : RootMaskIndex → ℕ) : ℝ :=
  ∏ b ∈ rootMaskIndices d e, (sourceAngularRadius N sig (descriptorLength (rootMaskDescriptor b)))⁻¹^(k b)
theorem rootAngleFactor_contDiff (d e : RootEndpointData) (hd : 0 < d.Q.side) (he : 0 < e.Q.side)
    (N : ℕ) (sig : ℝ) (z : Plane × Plane) (b : RootMaskIndex) :
    ContDiff ℝ ∞ (rootAngleFactor d e N sig z b) := by
  cases b with
  | inl b => exact descriptorAngleMask_contDiff _ hd _ _ _ _ _ _ _ _ _
  | inr b => exact descriptorAngleMask_contDiff _ he _ _ _ _ _ _ _ _ _
theorem rootPairSymbol_product (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (θ : ℝ) :
    rootPairSymbol d e N sig z (sourceUnitDirection θ) =
      ∏ b ∈ rootMaskIndices d e, (rootAngleFactor d e N sig z b θ : ℂ) := by
  simp [rootPairSymbol,RootEndpointData.mask,descriptorListMask,rootMaskIndices,
    Finset.prod_disjSum,rootAngleFactor,descriptorAngleMask,Complex.ofReal_prod]
theorem root_assignment_normalized (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (k : RootMaskIndex → ℕ) (z : Plane × Plane) (θ : ℝ) :
    assignedDerivProduct (rootMaskIndices d e) (fun b t => (rootAngleFactor d e N sig z b t : ℂ)) k θ =
      (rootAssignmentScale d e N sig k : ℂ) *
        (d.symbol N sig (fun b => k (.inl b)) (fun _ => 1) z.1 (sourceUnitDirection θ) *
          conj (e.symbol N sig (fun b => k (.inr b)) (fun _ => 1) z.2 (sourceUnitDirection θ))) := by
  rw [assignedDerivProduct_normalized _ _ _ k
    (fun b _ => rootAngleFactor_contDiff d e hd he N sig z b)
    (fun b _ => (sourceAngularRadius_pos N sig (descriptorLength (rootMaskDescriptor b))).ne') θ]
  congr 1
  simp only [RootEndpointData.symbol,inheritedCircleSymbol_comp,one_mul,Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  simp [rootMaskIndices,Finset.prod_disjSum,rootAngleFactor,rootMaskDescriptor,inheritedMaskProduct]
theorem rootPairSymbol_inverse_leibniz (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (j : ℕ) (θ : ℝ) :
    inverseStationaryOperator j (fun t => rootPairSymbol d e N sig z (sourceUnitDirection t)) θ =
      ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun a =>
        a.1 * ((rootAssignmentScale d e N sig a.2 : ℂ) *
          (d.symbol N sig (fun b => a.2 (.inl b)) (fun _ => 1) z.1 (sourceUnitDirection θ) *
            conj (e.symbol N sig (fun b => a.2 (.inr b)) (fun _ => 1) z.2 (sourceUnitDirection θ)))))).sum := by
  simp_rw [rootPairSymbol_product]
  rw [inverseLeibnizTerms_expansion j (rootMaskIndices d e)
    (fun b t => (rootAngleFactor d e N sig z b t : ℂ))
    (fun b _ => Complex.ofRealCLM.contDiff.comp (rootAngleFactor_contDiff d e hd he N sig z b))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [root_assignment_normalized d e hd he N sig a.2 z θ]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootLeibnizBounds
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem root_assignment_budgets (d e : RootEndpointData) (k : RootMaskIndex → ℕ)
    (K : ℕ) (hk : ∑ b ∈ rootMaskIndices d e, k b ≤ K) :
    (∑ b ∈ d.S, k (.inl b)) ≤ K ∧ (∑ b ∈ e.S, k (.inr b)) ≤ K := by
  simp only [rootMaskIndices,Finset.sum_disjSum] at hk
  constructor <;> omega
theorem root_assignment_scale (d e : RootEndpointData) (N j : ℕ) {sig : ℝ} (hsig : 0 ≤ sig)
    (hL₁ : ∀ b ∈ d.S, descriptorLength b ≤ N/2)
    (hL₂ : ∀ b ∈ e.S, descriptorLength b ≤ N/2)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) :
    rootAssignmentScale d e N sig b.2 ≤ (2:ℝ)^((j:ℝ)*(N:ℝ)) := by
  have hh := high_shell_extracted_scale (rootMaskIndices d e) rootMaskDescriptor b.2 (v := (N:ℝ)) hsig N 0 N j
  simp only [Nat.cast_zero,sub_zero] at hh
  apply hh
  · intro a ha
    have ha' : descriptorLength (rootMaskDescriptor a) ≤ N/2 := by
      cases a with
      | inl a => exact hL₁ a (by simpa [rootMaskIndices] using ha)
      | inr a => exact hL₂ a (by simpa [rootMaskIndices] using ha)
    have hn : 2*descriptorLength (rootMaskDescriptor a) ≤ N := by omega
    exact_mod_cast hn
  · exact Nat.cast_nonneg N
  · nlinarith [mul_nonneg hsig (Nat.cast_nonneg (α := ℝ) N)]
  · exact inverseLeibnizTerms_budget j _ hb
theorem root_assignment_scale_absorbed (d e : RootEndpointData) (N j : ℕ) {sig : ℝ}
    (hsig : 0 ≤ sig)
    (hL₁ : ∀ b ∈ d.S, descriptorLength b ≤ N/2)
    (hL₂ : ∀ b ∈ e.S, descriptorLength b ≤ N/2)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) :
    0 ≤ (2:ℝ)^(-(j:ℝ)*(N:ℝ))*rootAssignmentScale d e N sig b.2 ∧
    (2:ℝ)^(-(j:ℝ)*(N:ℝ))*rootAssignmentScale d e N sig b.2 ≤ 1 := by
  have hpos : 0 ≤ rootAssignmentScale d e N sig b.2 :=
    Finset.prod_nonneg (fun c _ => pow_nonneg (inv_nonneg.mpr (sourceAngularRadius_pos _ _ _).le) _)
  refine ⟨mul_nonneg (by positivity) hpos,?_⟩
  apply (mul_le_mul_of_nonneg_left (root_assignment_scale d e N j hsig hL₁ hL₂ hb)
    (by positivity : 0 ≤ (2:ℝ)^(-(j:ℝ)*(N:ℝ)))).trans_eq
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  convert Real.rpow_zero 2 using 2
  ring
theorem root_inverseLeibniz_cost (d e : RootEndpointData) (N j : ℕ)
    (hd : d.S.card ≤ (N+1)^3+1) (he : e.S.card ≤ (N+1)^3+1) :
    ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b => ‖b.1‖)).sum ≤
      (inverseStationaryExpr j).cost * (4*((N:ℝ)+1)^3)^(2*j) := by
  apply (inverseLeibnizTerms_cost j _).trans
  apply mul_le_mul_of_nonneg_left _ (inverseStationaryExpr j).cost_nonneg
  apply pow_le_pow_left₀ (by positivity)
  have hd' : (d.S.card:ℝ) ≤ ((N:ℝ)+1)^3+1 := by exact_mod_cast hd
  have he' : (e.S.card:ℝ) ≤ ((N:ℝ)+1)^3+1 := by exact_mod_cast he
  have hp : 1 ≤ ((N:ℝ)+1)^3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  simp only [rootMaskIndices,Finset.card_disjSum,Nat.cast_add]
  apply max_le <;> linarith
namespace RootEndpointData
theorem symbol_measurable (d : RootEndpointData) (N : ℕ) (sig : ℝ) (k : PolicyDescriptor → ℕ) :
    Measurable (fun z : Plane × UnitCircle => d.symbol N sig k (fun _ => 1) z.1 z.2) :=
  measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ measurable_const
theorem symbol_norm (d : RootEndpointData) (hd : 0 < d.Q.side) (N : ℕ) (sig : ℝ)
    (k : PolicyDescriptor → ℕ) (K : ℕ) (hk : ∑ b ∈ d.S, k b ≤ K) (x : Plane) (dir : UnitCircle) :
    ‖d.symbol N sig k (fun _ => 1) x dir‖ ≤ symbolDerivativeConstant K^K :=
  inheritedCircleSymbol_norm_le _ _ _ _ hd _ _ _ _ _ _ _ _ K hk x (by simp) dir
end RootEndpointData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RootEndpointTerms
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def rootLeftSymbol (d : RootEndpointData) (N : ℕ) (sig : ℝ)
    (k : RootMaskIndex → ℕ) : Plane → UnitCircle → ℂ :=
  d.symbol N sig (fun b => k (.inl b)) (fun _ => 1)
public noncomputable def rootRightSymbol (e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (k : RootMaskIndex → ℕ) : Plane → UnitCircle → ℂ :=
  e.symbol N sig (fun b => k (.inr b)) (fun _ => 1)
theorem rootLeftSymbol_measurable (d : RootEndpointData) (N : ℕ) (sig : ℝ) (k : RootMaskIndex → ℕ) :
    Measurable (fun z : Plane × UnitCircle => rootLeftSymbol d N sig k z.1 z.2) :=
  d.symbol_measurable N sig _
theorem rootRightSymbol_measurable (e : RootEndpointData) (N : ℕ) (sig : ℝ) (k : RootMaskIndex → ℕ) :
    Measurable (fun z : Plane × UnitCircle => rootRightSymbol e N sig k z.1 z.2) :=
  e.symbol_measurable N sig _
theorem rootLeftSymbol_norm (d e : RootEndpointData) (hd : 0 < d.Q.side) (N j : ℕ) (sig : ℝ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e))
    (x : Plane) (dir : UnitCircle) :
    ‖rootLeftSymbol d N sig b.2 x dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) :=
  d.symbol_norm hd N sig _ (2*j)
    (root_assignment_budgets d e _ _ (inverseLeibnizTerms_budget j _ hb)).1 x dir
theorem rootRightSymbol_norm (d e : RootEndpointData) (he : 0 < e.Q.side) (N j : ℕ) (sig : ℝ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e))
    (y : Plane) (dir : UnitCircle) :
    ‖rootRightSymbol e N sig b.2 y dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) :=
  e.symbol_norm he N sig _ (2*j)
    (root_assignment_budgets d e _ _ (inverseLeibnizTerms_budget j _ hb)).2 y dir
theorem root_inverseCircleOperator_terms (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (z : Plane × Plane) (j : ℕ) (dir : UnitCircle) :
    inverseCircleOperator j (rootPairSymbol d e N sig z) dir =
      ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
        b.1 * ((rootAssignmentScale d e N sig b.2:ℂ) *
          (rootLeftSymbol d N sig b.2 z.1 dir * conj (rootRightSymbol e N sig b.2 z.2 dir))))).sum := by
  simpa only [inverseCircleOperator,sourceUnitDirection_sourceAngle,rootLeftSymbol,rootRightSymbol] using
    rootPairSymbol_inverse_leibniz d e hd he N sig z j (sourceAngle dir)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.RootKernelTerms
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
 theorem root_inverse_angular_kernel_terms (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (j : ℕ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (r : ℝ) (z : Plane × Plane) :
    (∫ dir, sourcePlaneWave r dir (z.1-z.2) *
      (ψ dir * inverseCircleOperator j (rootPairSymbol d e N sig z) dir) ∂sourceArcLength) =
      ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
        b.1 * ((rootAssignmentScale d e N sig b.2:ℂ) *
          sourceDistanceKernel ψ (rootLeftSymbol d N sig b.2)
            (rootRightSymbol e N sig b.2) r z.1 z.2))).sum := by
  let L := inverseLeibnizTerms j (rootMaskIndices d e)
  let f := fun (b : ℂ × (RootMaskIndex → ℕ)) (dir : UnitCircle) =>
    b.1 * ((rootAssignmentScale d e N sig b.2:ℂ) *
      (sourcePlaneWave r dir (z.1-z.2) * (ψ dir * rootLeftSymbol d N sig b.2 z.1 dir *
        conj (rootRightSymbol e N sig b.2 z.2 dir))))
  have heq (dir : UnitCircle) : sourcePlaneWave r dir (z.1-z.2) *
      (ψ dir * inverseCircleOperator j (rootPairSymbol d e N sig z) dir) = (L.map (fun b => f b dir)).sum := by
    rw [root_inverseCircleOperator_terms d e hd he N sig]
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    dsimp [f]
    ring
  have hi : ∀ b ∈ L, Integrable (f b) sourceArcLength := by
    intro b hb
    have hm₁ : Measurable (fun dir => rootLeftSymbol d N sig b.2 z.1 dir) :=
      (rootLeftSymbol_measurable d N sig b.2).comp
        (f := fun dir : UnitCircle => (z.1,dir)) (measurable_const.prodMk measurable_id)
    have hm₂ : Measurable (fun dir => rootRightSymbol e N sig b.2 z.2 dir) :=
      (rootRightSymbol_measurable e N sig b.2).comp
        (f := fun dir : UnitCircle => (z.2,dir)) (measurable_const.prodMk measurable_id)
    apply Integrable.const_mul
    apply Integrable.const_mul
    refine Integrable.of_bound ?_
      (P*(symbolDerivativeConstant (2*j)^(2*j))*(symbolDerivativeConstant (2*j)^(2*j))) ?_
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · unfold sourcePlaneWave; fun_prop
      · exact (hψ.mul hm₁).mul (Complex.continuous_conj.measurable.comp hm₂)
    · filter_upwards with dir
      exact distance_integrand_norm_le ψ _ _ hP
        (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
        (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _) hp
        (rootLeftSymbol_norm d e hd N j sig hb) (rootRightSymbol_norm d e he N j sig hb) r dir z.1 z.2
  simp_rw [heq]
  rw [integral_list_sum sourceArcLength L f hi]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [f, integral_const_mul, sourceDistanceKernel]
 theorem root_inverseCircleIntegral_kernel_terms (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (n : ℕ) (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (r : ℝ) (z : Plane × Plane) :
    sourceInverseCircleIntegral n r (z.1-z.2) ψ (rootPairSymbol d e N sig z) =
      (((r*dist z.1 z.2)^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        (((r*dist z.1 z.2)⁻¹:ℝ):ℂ)^j *
          ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
            b.1 * ((rootAssignmentScale d e N sig b.2:ℂ) *
              sourceDistanceKernel ψ (rootLeftSymbol d N sig b.2)
                (rootRightSymbol e N sig b.2) r z.1 z.2))).sum := by
  unfold sourceInverseCircleIntegral
  simp only [← dist_eq_norm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact root_inverse_angular_kernel_terms d e hd he N sig j ψ hψ hP hp r z
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.RootNormalizedKernel
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
public noncomputable def rootAbsorbedCoefficient (d e : RootEndpointData) (N : ℕ) (sig : ℝ) (j : ℕ) (b : ℂ × (RootMaskIndex → ℕ)) : ℂ :=
  b.1 * ((2:ℝ)^(-(j:ℝ)*((N:ℝ)-0))*rootAssignmentScale d e N sig b.2 : ℝ)
public noncomputable def rootNormalizedKernel (d e : RootEndpointData) (N : ℕ) (sig : ℝ) (n : ℕ)
    (r : ℝ) (ψ : UnitCircle → ℂ) (z : Plane × Plane) : ℂ :=
  (((r*(2:ℝ)^(-(0:ℝ)))^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
    ((((r/(2:ℝ)^(N:ℝ))⁻¹)^j:ℝ):ℂ) *
      ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
        rootAbsorbedCoefficient d e N sig j b *
          (((((dist z.1 z.2/(2:ℝ)^(-(0:ℝ)))⁻¹)^j:ℝ):ℂ) *
            sourceDistanceKernel ψ (rootLeftSymbol d N sig b.2)
              (rootRightSymbol e N sig b.2) r z.1 z.2))).sum
 theorem root_weightedInverseCircle_normalized (d e : RootEndpointData)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) {z : Plane × Plane} (hz : 0 < dist z.1 z.2)
    (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) :
    (((dist z.1 z.2/(2:ℝ)^(-(0:ℝ)))^(-(1/2:ℝ)):ℝ):ℂ) *
      sourceInverseCircleIntegral n r (z.1-z.2) ψ (rootPairSymbol d e N sig z) =
      rootNormalizedKernel d e N sig n r ψ z := by
  rw [root_inverseCircleIntegral_kernel_terms d e hd he N sig n ψ hψ hP hp r z,
    ← mul_assoc, ← Complex.ofReal_mul,
    high_shell_weight_cancellation hr hz (by positivity)]
  unfold rootNormalizedKernel
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Complex.ofReal_pow, high_shell_inverse_power_split]
  simp only [Complex.ofReal_mul, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  simp only [rootAbsorbedCoefficient, Complex.ofReal_mul]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.RootNormalizedError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem rootNormalizedKernel_measurable (d e : RootEndpointData) (N : ℕ) (sig : ℝ) (n : ℕ)
    (ψ : UnitCircle → ℂ) (hψ : Measurable ψ) :
    Measurable (fun p : ℝ × (Plane × Plane) => rootNormalizedKernel d e N sig n p.1 ψ p.2) := by
  unfold rootNormalizedKernel
  apply Measurable.mul
  · fun_prop
  · apply Finset.measurable_sum
    intro j _hj
    apply Measurable.mul
    · fun_prop
    · apply measurable_list_sum
      intro b _hb
      apply Measurable.const_mul
      apply Measurable.mul
      · fun_prop
      · exact measurable_sourceDistanceKernel ψ _ _ hψ
          (rootLeftSymbol_measurable d N sig b.2) (rootRightSymbol_measurable e N sig b.2)
theorem uniform_root_normalized_error {sig δ T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∀ b ∈ d.S, descriptorLength b ≤ N/2) →
    (∀ b ∈ e.S, descriptorLength b ≤ N/2) →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ r : ℝ, (2:ℝ)^((N:ℝ)-1) ≤ r →
    ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y →
    ‖(rootSpatialWeight d e N sig (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
      rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)) (x,y)‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_root_weighted_inverse (T := T) hsig hsmall hδ
  refine ⟨n,N₀,?_⟩
  intro N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hb := h₀ N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr x hx y hy hxy
  have hrp : 0 < r := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hr
  have hdist : 0 < dist x y := hδ.trans_le hxy
  have heq := root_weightedInverseCircle_normalized d e hd he N sig n (r := r) hrp (z := (x,y)) hdist
    (sourceConeCircle (sourceParentAxis U V)) (measurable_sourceConeCircle _)
    (by norm_num : (0:ℝ) ≤ 1) (sourceConeCircle_norm_le _)
  simp only [neg_zero,Real.rpow_zero,div_one] at heq
  rw [heq] at hb
  exact hb
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.RootFourierError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
public noncomputable def rootNormalizedF (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (n : ℕ) (U V : DyadicSquare) (r : ℝ) : ℂ :=
  ∫ z, rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)) z ∂d.ρ.prod e.ρ
theorem rootNormalizedF_error_of_pointwise (d e : RootEndpointData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (N : ℕ) (sig : ℝ)
    (n : ℕ) (U V : DyadicSquare) (r ε : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2)
    (herr : ∀ᵐ z ∂d.ρ.prod e.ρ,
      ‖(rootSpatialWeight d e N sig z:ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ)) -
        rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)) z‖ ≤ ε) :
    Integrable (rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)))
      (d.ρ.prod e.ρ) ∧
    ‖charFun (rootWeightedDistance d e N sig) r - rootNormalizedF d e N sig n U V r‖ ≤
      (d.ρ.prod e.ρ).real univ * ε := by
  let μ := d.ρ.prod e.ρ
  let ψ := sourceConeCircle (sourceParentAxis U V)
  let K := rootNormalizedKernel d e N sig n r ψ
  let f := fun z : Plane × Plane =>
    (rootSpatialWeight d e N sig z:ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ))
  have hfm : Measurable f := by
    apply Measurable.mul (Complex.measurable_ofReal.comp (rootSpatialWeight_measurable d e N sig))
    fun_prop
  have hfb : ∀ᵐ z ∂μ, ‖f z‖ ≤ δ^(-(1/2:ℝ)) := by
    filter_upwards [hsep] with z hz
    have hw := rootSpatialWeight_le d e hd he N sig hδ hz
    have hw0 := rootSpatialWeight_nonneg d e hd he N sig z
    simpa [f,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.mul_im,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0] using hw
  have hfi : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable _ hfb
  have hkm : Measurable K := (rootNormalizedKernel_measurable d e N sig n ψ
    (measurable_sourceConeCircle _)).comp (f := fun z : Plane × Plane => (r,z))
      (measurable_const.prodMk measurable_id)
  have hki : Integrable K μ := by
    refine Integrable.of_bound hkm.aestronglyMeasurable (ε+δ^(-(1/2:ℝ))) ?_
    filter_upwards [herr,hfb] with z hz hb
    calc
      ‖K z‖ = ‖(K z-f z)+f z‖ := by rw [sub_add_cancel]
      _ ≤ ‖K z-f z‖+‖f z‖ := norm_add_le _ _
      _ ≤ ε+δ^(-(1/2:ℝ)) := add_le_add (by simpa only [norm_sub_rev] using hz) hb
  refine ⟨hki,?_⟩
  rw [rootWeightedDistance_fourier d e hd he N sig r,rootNormalizedF]
  change ‖(∫ z, f z ∂μ)-(∫ z, K z ∂μ)‖ ≤ _
  rw [← integral_sub hfi hki]
  exact (norm_integral_le_of_norm_le_const herr).trans_eq (mul_comm _ _)
theorem rootNormalizedF_measurable (d e : RootEndpointData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (N : ℕ) (sig : ℝ)
    (n : ℕ) (U V : DyadicSquare) : Measurable (rootNormalizedF d e N sig n U V) :=
  (rootNormalizedKernel_measurable d e N sig n _ (measurable_sourceConeCircle _)).stronglyMeasurable.integral_prod_right'.measurable
theorem root_pair_ae_patches (d e : RootEndpointData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (U V : DyadicSquare)
    (hU : ∀ᵐ x ∂d.ρ, x ∈ U.carrier) (hV : ∀ᵐ y ∂e.ρ, y ∈ V.carrier) :
    ∀ᵐ z ∂d.ρ.prod e.ρ, z.1 ∈ U.carrier ∧ z.2 ∈ V.carrier :=
  (Measure.quasiMeasurePreserving_fst.ae hU).and (Measure.quasiMeasurePreserving_snd.ae hV)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialDistanceFormSeparation
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ComplexConjugate
 theorem spatialDistanceForm_separation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    (M₁*M₂)⁻¹ • (∫ z, spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (z.1-z.2)) *
      sourceDistanceKernel ψ b₁ b₂ r z.1 z.2 ∂((ρ.restrict X).prod (ν.restrict Y))) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        sourceDistanceF ψ
          (fun z => sourceAngularTransform ρ X M₁ (spatialPhasedSymbol s ξ b₁) z.1 z.2)
          (fun z => sourceAngularTransform ν Y M₂ (spatialPhasedSymbol s ξ b₂) z.1 z.2) r := by
  have hmk : Measurable (fun z : Plane × Plane => sourceDistanceKernel ψ b₁ b₂ r z.1 z.2) :=
    (measurable_sourceDistanceKernel ψ b₁ b₂ hψ h₁ h₂).comp (f := fun z : Plane × Plane => (r,z))
      (show Measurable (fun z : Plane × Plane => (r,z)) from measurable_const.prodMk measurable_id)
  have hbk := sourceDistanceKernel_norm_le ψ b₁ b₂ hP hB₁ hB₂ hp hb₁ hb₂ r
  rw [spatialFourier_integral_swap δ L hδ hL j s _ _ hmk (fun z => hbk z.1 z.2),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with ξ
  have hm₁ := spatialPhasedSymbol_measurable s ξ b₁ h₁
  have hm₂ := spatialPhasedSymbol_measurable s ξ b₂ h₂
  have hb₁' : ∀ x ω, ‖spatialPhasedSymbol s ξ b₁ x ω‖ ≤ B₁ := by
    intro x ω
    rw [spatialPhasedSymbol_norm]
    exact hb₁ x ω
  have hb₂' : ∀ x ω, ‖spatialPhasedSymbol s ξ b₂ x ω‖ ≤ B₂ := by
    intro x ω
    rw [spatialPhasedSymbol_norm]
    exact hb₂ x ω
  rw [sourceDistanceF_endpoint_integral ρ ν X Y M₁ M₂ ψ _ _ hψ hm₁ hm₂
    hP hB₁ hB₂ hp hb₁' hb₂']
  have hm : Measurable (fun z : Plane × Plane => sourceDistanceKernel ψ
      (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r z.1 z.2) :=
    (measurable_sourceDistanceKernel ψ _ _ hψ hm₁ hm₂).comp (f := fun z : Plane × Plane => (r,z)) (show Measurable (fun z : Plane × Plane => (r,z)) from measurable_const.prodMk measurable_id)
  have hi : Integrable (fun z : Plane × Plane => sourceDistanceKernel ψ
      (spatialPhasedSymbol s ξ b₁) (spatialPhasedSymbol s ξ b₂) r z.1 z.2)
      ((ρ.restrict X).prod (ν.restrict Y)) :=
    Integrable.of_bound hm.aestronglyMeasurable (P*B₁*B₂*sourceArcLength.real univ)
      (Eventually.of_forall (fun z => sourceDistanceKernel_norm_le ψ _ _ hP hB₁ hB₂
        hp hb₁' hb₂' r z.1 z.2))
  rw [← integral_prod _ hi]
  simp_rw [sourceDistanceKernel_phased]
  simp only [Complex.real_smul]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SeparatedSpatialDistanceForm
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
 theorem separatedSpatialDistanceForm (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {s : ℝ} (hs : 0 < s) (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (X Y : Set Plane)
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y / s ∧ dist x y / s ≤ L)
    (M₁ M₂ : ℝ) (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {P B₁ B₂ : ℝ} (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ ω, ‖ψ ω‖ ≤ P) (hb₁ : ∀ x ω, ‖b₁ x ω‖ ≤ B₁)
    (hb₂ : ∀ y ω, ‖b₂ y ω‖ ≤ B₂) (r : ℝ) :
    (M₁*M₂)⁻¹ • (∫ z, (↑((dist z.1 z.2 / s)^j)⁻¹ : ℂ) *
      sourceDistanceKernel ψ b₁ b₂ r z.1 z.2 ∂((ρ.restrict X).prod (ν.restrict Y))) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        sourceDistanceF ψ
          (fun z => sourceAngularTransform ρ X M₁ (spatialPhasedSymbol s ξ b₁) z.1 z.2)
          (fun z => sourceAngularTransform ν Y M₂ (spatialPhasedSymbol s ξ b₂) z.1 z.2) r := by
  rw [← spatialDistanceForm_separation δ L hδ hL j s ρ ν X Y M₁ M₂ ψ b₁ b₂
    hψ h₁ h₂ hP hB₁ hB₂ hp hb₁ hb₂]
  congr 1
  apply integral_congr_ae
  have hx : ∀ᵐ z ∂((ρ.restrict X).prod (ν.restrict Y)), z.1 ∈ X :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hX)
  have hy : ∀ᵐ z ∂((ρ.restrict X).prod (ν.restrict Y)), z.2 ∈ Y :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hY)
  filter_upwards [hx,hy] with z hz₁ hz₂
  have hd := hsep z.1 hz₁ z.2 hz₂
  have he := spatialInverseDistance_separation δ L hδ hL j hs hd.1 hd.2
  rw [spatialFourierSeparation] at he
  rw [he]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootSpatialTerms
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
public noncomputable def rootDistanceEndpointKernel (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (U V : DyadicSquare) (j : ℕ) (k : RootMaskIndex → ℕ) (r : ℝ) (z : Plane × Plane) : ℂ :=
  (((dist z.1 z.2)⁻¹)^j:ℝ) * sourceDistanceKernel (sourceConeCircle (sourceParentAxis U V))
    (rootLeftSymbol d N sig k) (rootRightSymbol e N sig k) r z.1 z.2
theorem rootDistanceEndpointKernel_measurable (d e : RootEndpointData) (N : ℕ) (sig : ℝ)
    (U V : DyadicSquare) (j : ℕ) (k : RootMaskIndex → ℕ) (r : ℝ) :
    Measurable (rootDistanceEndpointKernel d e N sig U V j k r) := by
  unfold rootDistanceEndpointKernel
  apply Measurable.mul
  · fun_prop
  · exact (measurable_sourceDistanceKernel _ _ _ (measurable_sourceConeCircle _)
      (rootLeftSymbol_measurable d N sig k) (rootRightSymbol_measurable e N sig k)).comp
      (f := fun z : Plane × Plane => (r,z)) (measurable_const.prodMk measurable_id)
theorem rootDistanceEndpointKernel_integrable (d e : RootEndpointData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (N : ℕ) (sig : ℝ)
    (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (U V : DyadicSquare)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2)
    (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) (r : ℝ) :
    Integrable (rootDistanceEndpointKernel d e N sig U V j b.2 r) (d.ρ.prod e.ρ) := by
  let C := symbolDerivativeConstant (2*j)^(2*j)
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  refine Integrable.of_bound (rootDistanceEndpointKernel_measurable d e N sig U V j b.2 r).aestronglyMeasurable
    (δ⁻¹^j*(1*C*C*sourceArcLength.real univ)) ?_
  filter_upwards [hsep] with z hz
  have hinv := inv_anti₀ hδ hz
  have hn : ‖((((dist z.1 z.2)⁻¹)^j:ℝ):ℂ)‖ ≤ δ⁻¹^j := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hinv j
  have hk := sourceDistanceKernel_norm_le (sourceConeCircle (sourceParentAxis U V)) _ _ (by norm_num : (0:ℝ) ≤ 1) hC hC
    (sourceConeCircle_norm_le (sourceParentAxis U V)) (rootLeftSymbol_norm d e hd N j sig hb)
    (rootRightSymbol_norm d e he N j sig hb) r z.1 z.2
  change ‖_ * _‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul hn hk (norm_nonneg _) (by positivity)
theorem rootDistanceEndpointKernel_form (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (d e : RootEndpointData) [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (N : ℕ) (sig : ℝ) (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (U V : DyadicSquare)
    (hcarry₁ : ∀ᵐ x ∂d.ρ, x ∈ U.carrier) (hcarry₂ : ∀ᵐ y ∂e.ρ, y ∈ V.carrier)
    (hsep : ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y ∧ dist x y ≤ L)
    (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) (r : ℝ) :
    (∫ z, rootDistanceEndpointKernel d e N sig U V j b.2 r z ∂d.ρ.prod e.ρ) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        sourceParentDistanceF U V d.ρ e.ρ 1 1
          (spatialPhasedSymbol 1 ξ (rootLeftSymbol d N sig b.2))
          (spatialPhasedSymbol 1 ξ (rootRightSymbol e N sig b.2)) r := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  have hh := separatedSpatialDistanceForm δ L hδ hL j (s := 1) (by norm_num)
    d.ρ e.ρ U.carrier V.carrier U.measurable V.measurable
    (fun x hx y hy => by simpa only [div_one] using hsep x hx y hy)
    1 1 _ _ _ (measurable_sourceConeCircle (sourceParentAxis U V))
    (rootLeftSymbol_measurable d N sig b.2) (rootRightSymbol_measurable e N sig b.2)
    (by norm_num : (0:ℝ) ≤ 1) hC hC (sourceConeCircle_norm_le _)
    (rootLeftSymbol_norm d e hd N j sig hb) (rootRightSymbol_norm d e he N j sig hb) r
  rw [Measure.restrict_eq_self_of_ae_mem hcarry₁,Measure.restrict_eq_self_of_ae_mem hcarry₂] at hh
  simpa only [one_mul,inv_one,one_smul,div_one,inv_pow,rootDistanceEndpointKernel,sourceParentDistanceF] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootFiniteSeparation
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
theorem rootNormalizedF_finite_separation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (d e : RootEndpointData) [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (N : ℕ) (sig : ℝ) (hd : 0 < d.Q.side) (he : 0 < e.Q.side) (U V : DyadicSquare)
    (hcarry₁ : ∀ᵐ x ∂d.ρ, x ∈ U.carrier) (hcarry₂ : ∀ᵐ y ∂e.ρ, y ∈ V.carrier)
    (hsep : ∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y ∧ dist x y ≤ L)
    (n : ℕ) (r : ℝ) :
    rootNormalizedF d e N sig n U V r =
      (((r^(1/2:ℝ)):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        ((((r/(2:ℝ)^(N:ℝ))⁻¹)^j:ℝ):ℂ) *
          ((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b =>
            rootAbsorbedCoefficient d e N sig j b *
              ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
                sourceParentDistanceF U V d.ρ e.ρ 1 1
                  (spatialPhasedSymbol 1 ξ (rootLeftSymbol d N sig b.2))
                  (spatialPhasedSymbol 1 ξ (rootRightSymbol e N sig b.2)) r)).sum := by
  let I := fun j => inverseLeibnizTerms j (rootMaskIndices d e)
  let R := fun j => ((((r/(2:ℝ)^(N:ℝ))⁻¹)^j:ℝ):ℂ)
  let A := (((r^(1/2:ℝ)):ℝ):ℂ)
  let K := fun j (b : ℂ × (RootMaskIndex → ℕ)) => rootDistanceEndpointKernel d e N sig U V j b.2 r
  let c := fun j b => rootAbsorbedCoefficient d e N sig j b
  have hdist : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2 := by
    filter_upwards [root_pair_ae_patches d e U V hcarry₁ hcarry₂] with z hz
    exact (hsep z.1 hz.1 z.2 hz.2).1
  have hi (j : ℕ) (b : ℂ × (RootMaskIndex → ℕ)) (hb : b ∈ I j) :
      Integrable (fun z => c j b * K j b z) (d.ρ.prod e.ρ) :=
    (rootDistanceEndpointKernel_integrable d e N sig hd he U V hδ hdist j hb r).const_mul (c j b)
  have hiJ (j : ℕ) : Integrable (fun z => R j * ((I j).map (fun b => c j b * K j b z)).sum) (d.ρ.prod e.ρ) :=
    (integrable_list_sum (d.ρ.prod e.ρ) (I j) (fun b z => c j b * K j b z) (hi j)).const_mul (R j)
  have heJ (j : ℕ) :
      (∫ z, R j * ((I j).map (fun b => c j b * K j b z)).sum ∂d.ρ.prod e.ρ) =
        R j * ((I j).map (fun b => c j b * ∫ z, K j b z ∂d.ρ.prod e.ρ)).sum := by
    rw [integral_const_mul,integral_list_sum (d.ρ.prod e.ρ) (I j) _ (hi j)]
    simp_rw [integral_const_mul]
  have hk (z : Plane × Plane) : rootNormalizedKernel d e N sig n r
      (sourceConeCircle (sourceParentAxis U V)) z =
      A * ∑ j ∈ Finset.range (n+1), R j * ((I j).map (fun b => c j b * K j b z)).sum := by
    simp only [rootNormalizedKernel,neg_zero,Real.rpow_zero,mul_one,div_one,
      A,R,I,c,K,rootDistanceEndpointKernel]
  unfold rootNormalizedF
  simp_rw [hk]
  rw [integral_const_mul,integral_finsetSum (Finset.range (n+1)) (fun j _ => hiJ j)]
  simp_rw [heJ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _hj
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [show (∫ z, K j b z ∂d.ρ.prod e.ρ) = _ from
    rootDistanceEndpointKernel_form δ L hδ hL d e N sig hd he U V hcarry₁ hcarry₂ hsep j hb r]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellSubpower
section
namespace OAI
namespace PlanarFalconer
theorem uniform_minimal_inverseLeibniz_subpower {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (q a t : ℕ), 0 < q →
    ((inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))).map
      (fun b => ‖b.1‖)).sum * (2:ℝ)^j ≤ ((2:ℝ)^N)^eps := by
  let C := (inverseStationaryExpr j).cost * (2:ℝ)^(2*j) * (2:ℝ)^j
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) C
  obtain ⟨N₂,h₂⟩ := fixed_polynomial_subpower (6*j) (half_pos heps)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN A q a t hq
  have hpoly : (((N:ℝ)+1)^3)^(2*j) = ((N:ℝ)+1)^(6*j) := by
    rw [← pow_mul]
    congr 1
    omega
  have hbound := mul_le_mul_of_nonneg_right (minimal_inverseLeibniz_cost A (N := N) (a := a) (t := t) hq j)
    (by positivity : 0 ≤ (2:ℝ)^j)
  apply hbound.trans
  calc
    _ = C*((N:ℝ)+1)^(6*j) := by rw [mul_pow,hpoly]; dsimp [C]; ring
    _ ≤ C*(4*(N:ℝ)+1)^(6*j) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by have := Nat.cast_nonneg (α := ℝ) N; linarith) _)
      (by dsimp [C]; exact mul_nonneg (mul_nonneg (inverseStationaryExpr j).cost_nonneg (by positivity)) (by positivity))
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul (h₁ N ((le_max_left _ _).trans hN)) (h₂ N ((le_max_right _ _).trans hN))
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootCoefficientSubpower
section
namespace OAI
namespace PlanarFalconer
theorem uniform_root_inverseLeibniz_subpower {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
      d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    ((inverseLeibnizTerms j (rootMaskIndices d e)).map
      (fun b => ‖b.1‖)).sum * (2:ℝ)^j ≤ ((2:ℝ)^N)^eps := by
  let C := (inverseStationaryExpr j).cost * (4:ℝ)^(2*j) * (2:ℝ)^j
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) C
  obtain ⟨N₂,h₂⟩ := fixed_polynomial_subpower (6*j) (half_pos heps)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN d e hd he
  have hpoly : (((N:ℝ)+1)^3)^(2*j) = ((N:ℝ)+1)^(6*j) := by
    rw [← pow_mul]
    congr 1
    omega
  have hbound := mul_le_mul_of_nonneg_right (root_inverseLeibniz_cost d e N j hd he)
    (by positivity : 0 ≤ (2:ℝ)^j)
  apply hbound.trans
  calc
    _ = C*((N:ℝ)+1)^(6*j) := by rw [mul_pow,hpoly]; dsimp [C]; ring
    _ ≤ C*(4*(N:ℝ)+1)^(6*j) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by have := Nat.cast_nonneg (α := ℝ) N; linarith) _)
      (by dsimp [C]; exact mul_nonneg (mul_nonneg (inverseStationaryExpr j).cost_nonneg (by positivity)) (by positivity))
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul (h₁ N ((le_max_left _ _).trans hN)) (h₂ N ((le_max_right _ _).trans hN))
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.RootNormalizedCoefficients
section
namespace OAI
namespace PlanarFalconer
theorem rootAbsorbedCoefficient_norm (d e : RootEndpointData) (N j : ℕ) {sig : ℝ}
    (hsig : 0 ≤ sig)
    (hL₁ : ∀ b ∈ d.S, descriptorLength b ≤ N/2)
    (hL₂ : ∀ b ∈ e.S, descriptorLength b ≤ N/2)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (rootMaskIndices d e)) :
    ‖rootAbsorbedCoefficient d e N sig j b‖ ≤ ‖b.1‖ := by
  have hh := root_assignment_scale_absorbed d e N j hsig hL₁ hL₂ hb
  rw [rootAbsorbedCoefficient,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact (mul_le_mul_of_nonneg_left hh.2 (norm_nonneg _)).trans_eq (mul_one _)
public noncomputable def rootSpatialLeibnizCost (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (d e : RootEndpointData) (j : ℕ) : ℝ :=
  spatialFourierCost δ L hδ hL j *
    (((inverseLeibnizTerms j (rootMaskIndices d e)).map (fun b => ‖b.1‖)).sum * (2:ℝ)^j)
theorem uniform_root_spatialLeibniz_subpower (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    rootSpatialLeibnizCost δ L hδ hL d e j ≤ ((2:ℝ)^N)^eps := by
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) (spatialFourierCost δ L hδ hL j)
  obtain ⟨N₂,h₂⟩ := uniform_root_inverseLeibniz_subpower (half_pos heps) j
  refine ⟨max N₁ N₂,?_⟩
  intro N hN d e hd he
  unfold rootSpatialLeibnizCost
  calc
    _ ≤ spatialFourierCost δ L hδ hL j * ((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_left (h₂ N ((le_max_right _ _).trans hN) d e hd he)
        (spatialFourierCost_nonneg δ L hδ hL j)
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_right (h₁ N ((le_max_left _ _).trans hN)) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
theorem uniform_root_spatialLeibniz_sum_subpower (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    {eps : ℝ} (heps : 0 < eps) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∑ j ∈ Finset.range (n+1), rootSpatialLeibnizCost δ L hδ hL d e j) ≤ ((2:ℝ)^N)^eps := by
  classical
  choose K hK using (fun j => uniform_root_spatialLeibniz_subpower δ L hδ hL (half_pos heps) j)
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) ((n:ℝ)+1)
  refine ⟨max N₁ ((Finset.range (n+1)).sup K),?_⟩
  intro N hN d e hd he
  have hb : ∀ j ∈ Finset.range (n+1), rootSpatialLeibnizCost δ L hδ hL d e j ≤ ((2:ℝ)^N)^(eps/2) := by
    intro j hj
    exact hK j N ((Finset.le_sup hj).trans ((le_max_right _ _).trans hN)) d e hd he
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), ((2:ℝ)^N)^(eps/2) := Finset.sum_le_sum hb
    _ = ((n:ℝ)+1)*((2:ℝ)^N)^(eps/2) := by simp
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_right (h₁ N ((le_max_left _ _).trans hN)) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RootShellData
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public structure RootShellData where
  left : RootEndpointData
  right : RootEndpointData
  N : ℕ
  sig : ℝ
  U : DyadicSquare
  V : DyadicSquare
namespace RootShellData
public noncomputable def indices (d : RootShellData) := rootMaskIndices d.left d.right
public noncomputable def endpointLeft (d : RootShellData) (k : RootMaskIndex → ℕ) := rootLeftSymbol d.left d.N d.sig k
public noncomputable def endpointRight (d : RootShellData) (k : RootMaskIndex → ℕ) := rootRightSymbol d.right d.N d.sig k
public noncomputable def coefficient (d : RootShellData) (j : ℕ) (b : ℂ × (RootMaskIndex → ℕ)) :=
  rootAbsorbedCoefficient d.left d.right d.N d.sig j b
public noncomputable def mainF (d : RootShellData) (n : ℕ) := rootNormalizedF d.left d.right d.N d.sig n d.U d.V
public noncomputable def measure (d : RootShellData) := rootWeightedDistance d.left d.right d.N d.sig
public noncomputable def cost (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) :=
  rootSpatialLeibnizCost δ L hδ hL d.left d.right j
theorem endpointLeft_measurable (d : RootShellData) (k : RootMaskIndex → ℕ) :
    Measurable (fun z : Plane × UnitCircle => d.endpointLeft k z.1 z.2) :=
  rootLeftSymbol_measurable d.left d.N d.sig k
theorem endpointRight_measurable (d : RootShellData) (k : RootMaskIndex → ℕ) :
    Measurable (fun z : Plane × UnitCircle => d.endpointRight k z.1 z.2) :=
  rootRightSymbol_measurable d.right d.N d.sig k
theorem endpointLeft_norm (d : RootShellData) (hd : 0 < d.left.Q.side) (j : ℕ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j d.indices) (x : Plane) (dir : UnitCircle) :
    ‖d.endpointLeft b.2 x dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) :=
  rootLeftSymbol_norm d.left d.right hd d.N j d.sig hb x dir
theorem endpointRight_norm (d : RootShellData) (he : 0 < d.right.Q.side) (j : ℕ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j d.indices) (x : Plane) (dir : UnitCircle) :
    ‖d.endpointRight b.2 x dir‖ ≤ symbolDerivativeConstant (2*j)^(2*j) :=
  rootRightSymbol_norm d.left d.right he d.N j d.sig hb x dir
theorem coefficient_norm (d : RootShellData) (hsig : 0 ≤ d.sig)
    (hL₁ : ∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2)
    (hL₂ : ∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2) (j : ℕ)
    {b : ℂ × (RootMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j d.indices) :
    ‖d.coefficient j b‖ ≤ ‖b.1‖ := rootAbsorbedCoefficient_norm d.left d.right d.N j hsig hL₁ hL₂ hb
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RootShellMixture
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace RootShellData
public noncomputable def inversePhasedForm (d : RootShellData)
    (k : RootMaskIndex → ℕ) (ξ : Plane) : ℝ → ℂ :=
  sourceParentDistanceF d.U d.V
    d.left.ρ d.right.ρ 1 1
    (spatialPhasedSymbol 1 ξ (d.endpointLeft k))
    (spatialPhasedSymbol 1 ξ (d.endpointRight k))
public noncomputable def inverseSpatialMixture (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ)
    (k : RootMaskIndex → ℕ) (r : ℝ) : ℂ :=
  ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ * d.inversePhasedForm k ξ r
public noncomputable def inversePhasedBound (d : RootShellData) (j : ℕ) : ℝ :=
  (1*(symbolDerivativeConstant (2*j)^(2*j))*(symbolDerivativeConstant (2*j)^(2*j))*
    sourceArcLength.real univ) * ((d.left.ρ d.U.carrier).toReal/1)*
    ((d.right.ρ d.V.carrier).toReal/1)
theorem inversePhasedBound_nonneg (d : RootShellData) (j : ℕ) :
    0 ≤ d.inversePhasedBound j := by
  have hC := zero_le_one.trans (symbolDerivativeConstant_one_le (2*j))
  unfold inversePhasedBound
  positivity
theorem inversePhasedForm_data (d : RootShellData) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (d.indices)) :
    Measurable (fun p : Plane × ℝ => d.inversePhasedForm b.2 p.1 p.2) ∧
      ∀ p : Plane × ℝ, ‖d.inversePhasedForm b.2 p.1 p.2‖ ≤ d.inversePhasedBound j := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  constructor
  · exact spatialPhasedDistanceF_joint_measurable 1 d.left.ρ d.right.ρ d.U.carrier d.V.carrier 1 1
      _ _ _ (measurable_sourceConeCircle _) (d.endpointLeft_measurable b.2)
      (d.endpointRight_measurable b.2) (by norm_num) hC hC
      (sourceConeCircle_norm_le _) (d.endpointLeft_norm hd j hb)
      (d.endpointRight_norm he j hb)
  · intro p
    apply sourceDistanceF_norm_le d.left.ρ d.right.ρ d.U.carrier d.V.carrier
      (show (0:ℝ) < 1 by norm_num)
      (show (0:ℝ) < 1 by norm_num)
      _ _ _ (by norm_num) hC hC (sourceConeCircle_norm_le _)
    · intro x hx ω
      rw [spatialPhasedSymbol_norm]
      exact d.endpointLeft_norm hd j hb x ω
    · intro y hy ω
      rw [spatialPhasedSymbol_norm]
      exact d.endpointRight_norm he j hb y ω
theorem inverseSpatialMixture_data (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (d.indices))
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (d.inverseSpatialMixture δ L hδ hL j b.2) ∧
    (∀ r, ‖d.inverseSpatialMixture δ L hδ hL j b.2 r‖ ≤
      spatialFourierCost δ L hδ hL j*d.inversePhasedBound j) ∧
    Integrable (fun r => ‖d.inverseSpatialMixture δ L hδ hL j b.2 r‖^2) μ := by
  have hd := d.inversePhasedForm_data hd he j hb
  exact continuous_shell_mixture_bound μ _
    (spatialFourierCoeff δ L hδ hL j).continuous.measurable
    (spatialFourierCoeff_integrable _ _ _ _ _) _ hd.1 (d.inversePhasedBound_nonneg j) hd.2
theorem inverseSpatialMixture_shell (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (d.indices))
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B : ℝ}
    (hB : ∀ ξ, (∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ B) :
    (∫ r, ‖d.inverseSpatialMixture δ L hδ hL j b.2 r‖^2 ∂μ) ≤
      (spatialFourierCost δ L hδ hL j)^2*B := by
  have hd := d.inversePhasedForm_data hd he j hb
  exact continuous_coefficient_shell_square μ _
    (spatialFourierCoeff δ L hδ hL j).continuous.measurable
    (spatialFourierCoeff_integrable _ _ _ _ _) _ hd.1 (d.inversePhasedBound_nonneg j) hd.2 hB
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RootShellOrder
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
public noncomputable def inverseOrderForm (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) (r : ℝ) : ℂ :=
  ((inverseLeibnizTerms j (d.indices)).map (fun b =>
    d.coefficient j b*d.inverseSpatialMixture δ L hδ hL j b.2 r)).sum
theorem inverseOrderForm_data (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) :
    Measurable (d.inverseOrderForm δ L hδ hL j) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖d.inverseOrderForm δ L hδ hL j r‖ ≤ C := by
  apply list_sum_measurable_bounded
  intro b hb
  have hmdata := d.inverseSpatialMixture_data δ L hδ hL hd he j hb (Measure.dirac (0:ℝ))
  refine ⟨hmdata.1.const_mul _,
    ‖d.coefficient j b‖*
      (spatialFourierCost δ L hδ hL j*d.inversePhasedBound j),?_,?_⟩
  · exact mul_nonneg (norm_nonneg _) (mul_nonneg (spatialFourierCost_nonneg ..) (d.inversePhasedBound_nonneg j))
  · intro r
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hmdata.2.1 r) (norm_nonneg _)
theorem inverseOrderForm_shell (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (hsig : 0 ≤ d.sig)
    (hL₁ : ∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2)
    (hL₂ : ∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2) (j : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ b ∈ inverseLeibnizTerms j (d.indices), ∀ ξ,
      (∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ B) :
    (∫ r, ‖d.inverseOrderForm δ L hδ hL j r‖^2 ∂μ) ≤
      (spatialFourierCost δ L hδ hL j *
        ((inverseLeibnizTerms j (d.indices)).map (fun b => ‖b.1‖)).sum)^2*B := by
  let C := spatialFourierCost δ L hδ hL j
  have hC : 0 ≤ C := spatialFourierCost_nonneg ..
  let I := inverseLeibnizTerms j (d.indices)
  let F := fun b : ℂ × (RootMaskIndex → ℕ) =>
    fun r => d.coefficient j b*d.inverseSpatialMixture δ L hδ hL j b.2 r
  have ht (b : ℂ × (RootMaskIndex → ℕ)) (hb : b ∈ I) :
      Measurable (F b) ∧ Integrable (fun r => ‖F b r‖^2) μ ∧
        (∫ r, ‖F b r‖^2 ∂μ) ≤ (‖b.1‖*C)^2*B := by
    have hmdata := d.inverseSpatialMixture_data δ L hδ hL hd he j hb μ
    have hcoeff := d.coefficient_norm hsig hL₁ hL₂ j hb
    have hm := shell_multiplier_square μ (fun _ => d.coefficient j b)
      (d.inverseSpatialMixture δ L hδ hL j b.2) measurable_const hmdata.1 hmdata.2.2 (norm_nonneg b.1)
      (Eventually.of_forall (fun _ => hcoeff))
    refine ⟨hmdata.1.const_mul _,hm.1,?_⟩
    apply hm.2.trans
    apply (mul_le_mul_of_nonneg_left (d.inverseSpatialMixture_shell δ L hδ hL hd he j hb μ (hB b hb))
      (sq_nonneg ‖b.1‖)).trans_eq
    dsimp [C]
    ring
  have hh := list_weighted_shell_square I μ F (fun b => ‖b.1‖*C)
    (fun b _ => mul_nonneg (norm_nonneg _) hC)
    (fun b hb => (ht b hb).2.1) (fun b hb => (ht b hb).1.aestronglyMeasurable)
    (fun b hb => (ht b hb).2.2)
  have he : (I.map (fun b => ‖b.1‖*C)).sum = C*(I.map (fun b => ‖b.1‖)).sum := by
    rw [List.sum_map_mul_right]
    ring
  rw [he] at hh
  exact hh
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RootShellMain
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
theorem mainF_shell (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (hsig : 0 ≤ d.sig)
    (hL₁ : ∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2)
    (hL₂ : ∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2)
    (hcarry₁ : ∀ᵐ x ∂d.left.ρ, x ∈ d.U.carrier) (hcarry₂ : ∀ᵐ y ∂d.right.ρ, y ∈ d.V.carrier)
    (hsep : ∀ x ∈ d.U.carrier, ∀ y ∈ d.V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) (n : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j ∈ Finset.range (n+1),
      ∀ b ∈ inverseLeibnizTerms j (d.indices), ∀ ξ,
      (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖d.inversePhasedForm b.2 ξ r‖^2) ≤ B) :
    (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖d.mainF n r‖^2) ≤
      2*(2:ℝ)^((d.N:ℝ)) *
        (∑ j ∈ Finset.range (n+1), d.cost δ L hδ hL j)^2*B := by
  let μ := volume.restrict (Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)))
  let u := fun j (r : ℝ) => ((((r/(2:ℝ)^(d.N:ℝ))⁻¹)^j:ℝ):ℂ)
  let F := fun j r => u j r*d.inverseOrderForm δ L hδ hL j r
  let w := fun j => d.cost δ L hδ hL j
  have hu (j : ℕ) : Measurable (u j) := by dsimp [u]; fun_prop
  have huw (j : ℕ) : ∀ᵐ r ∂μ, ‖u j r‖ ≤ (2:ℝ)^j := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact high_shell_radial_inverse hr.1 j
  have hwn (j : ℕ) : 0 ≤ w j := by
    apply mul_nonneg (spatialFourierCost_nonneg ..)
    apply mul_nonneg _ (by positivity)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    positivity
  have hm (j : ℕ) : Measurable (F j) := (hu j).mul (d.inverseOrderForm_data δ L hδ hL hd he j).1
  have hi (j : ℕ) : Integrable (fun r => ‖F j r‖^2) μ := by
    obtain ⟨hm,C,hC,hCb⟩ := d.inverseOrderForm_data δ L hδ hL hd he j
    exact (shell_multiplier_square μ (u j) _ (hu j) hm
      (integrable_norm_square_bounded μ _ hm hC (Eventually.of_forall hCb))
      (by positivity) (huw j)).1
  have hE (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      (∫ r, ‖F j r‖^2 ∂μ) ≤ (w j)^2*B := by
    obtain ⟨hm,C,hC,hCb⟩ := d.inverseOrderForm_data δ L hδ hL hd he j
    have hmul := (shell_multiplier_square μ (u j) _ (hu j) hm
      (integrable_norm_square_bounded μ _ hm hC (Eventually.of_forall hCb))
      (by positivity) (huw j)).2
    apply hmul.trans
    apply (mul_le_mul_of_nonneg_left
      (d.inverseOrderForm_shell δ L hδ hL hd he hsig hL₁ hL₂ j μ hB0 (hB j hj))
      (sq_nonneg ((2:ℝ)^j))).trans_eq
    dsimp [w,cost,rootSpatialLeibnizCost,indices]
    ring
  let G := fun r => ∑ j ∈ Finset.range (n+1), F j r
  have hGm : Measurable G := Finset.measurable_sum _ (fun j _ => hm j)
  have hGi : Integrable (fun r => ‖G r‖^2) μ :=
    finite_sum_square_integrable _ μ F (fun j _ => hm j) (fun j _ => hi j)
  have hGE := finite_weighted_shell_square (Finset.range (n+1)) μ F w
    (fun j _ => hwn j) (fun j _ => hi j) (fun j _ => (hm j).aestronglyMeasurable) hE
  let p := fun r : ℝ => (((r)^(1/2:ℝ):ℝ):ℂ)
  have hpm : Measurable p := by dsimp [p]; fun_prop
  have hp : ∀ᵐ r ∂μ, ‖p r‖ ≤ Real.sqrt (2*(2:ℝ)^((d.N:ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa only [sub_zero,neg_zero,Real.rpow_zero,mul_one] using (high_shell_radial_sqrt (a := 0) hr)
  have hE' := (shell_multiplier_square μ p G hpm hGm hGi (Real.sqrt_nonneg _) hp).2
  rw [Real.sq_sqrt (by positivity)] at hE'
  have he (r : ℝ) : d.mainF n r = p r*G r :=
    by
      simpa only [p,G,F,u,mainF,indices,coefficient,endpointLeft,endpointRight,inverseOrderForm,
        inverseSpatialMixture,inversePhasedForm] using
        rootNormalizedF_finite_separation δ L hδ hL d.left d.right d.N d.sig hd he d.U d.V
          hcarry₁ hcarry₂ hsep n r
  simp_rw [he]
  exact hE'.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGE
      (show 0 ≤ 2*(2:ℝ)^((d.N:ℝ)) by positivity))
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.SmoothShellDomination
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem dyadic_shell_smooth_domination (v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hb : ∀ x, Ψ x ≤ W)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    (F : ℝ → ℂ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hCbound : ∀ r, ‖F r‖ ≤ C) :
    (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖F r‖^2) ≤
      (2:ℝ)^v * ∫ r, ‖F r‖^2 ∂sourceAngularShellMeasure v Ψ := by
  have hR : 0 < (2:ℝ)^v := by positivity
  have hzero : ∀ x ≤ 0, Ψ x = 0 := by
    intro x hx
    by_contra hn
    have := (hs x hn).1
    linarith
  rw [sourceAngularShellMeasure_integral v hΨ hpos hzero,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  have hi : Integrable (fun r => Ψ (r/(2:ℝ)^v)*‖F r‖^2) := by
    exact bounded_shell_integrable hΨ hs hW
      (fun x => by rw [abs_of_nonneg (hpos x)]; exact hb x) hR _
      (hF.norm.pow_const 2).aestronglyMeasurable (sq_nonneg C) (fun r => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hCbound r) 2)
  have hfi : IntegrableOn (fun r => ‖F r‖^2)
      (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) :=
    integrable_norm_square_bounded _ F hF hC (Filter.Eventually.of_forall hCbound)
  rw [← integral_indicator measurableSet_Icc]
  apply integral_mono (hfi.integrable_indicator measurableSet_Icc) hi
  intro r
  by_cases hr : r ∈ Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))
  · rw [indicator_of_mem hr]
    have he₁ : (2:ℝ)^(v-1) = (2:ℝ)^v/2 := by
      rw [Real.rpow_sub (by norm_num)]; norm_num
    have he₂ : (2:ℝ)^(v+1) = 2*(2:ℝ)^v := by
      rw [Real.rpow_add (by norm_num)]; norm_num; ring
    have hh : r/(2:ℝ)^v ∈ Icc (1/2:ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hR).mpr
        rw [he₁] at hr
        linarith [hr.1]
      · apply (div_le_iff₀ hR).mpr
        simpa only [he₂] using hr.2
    exact le_mul_of_one_le_left (sq_nonneg _) (hone _ hh)
  · rw [indicator_of_notMem hr]
    exact mul_nonneg (hpos _) (sq_nonneg _)
theorem dyadic_shell_le_radial_energy (a v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hb : ∀ x, Ψ x ≤ W)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    (F : ℝ → ℂ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hCbound : ∀ r, ‖F r‖ ≤ C) {H : ℝ}
    (hH : sourceRadialSquareEnergy a v Ψ F ≤ H) :
    (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖F r‖^2) ≤
      ((2:ℝ)^v/(2:ℝ)^(2*(v-a)))*H := by
  apply (dyadic_shell_smooth_domination v Ψ hΨ hpos hs hW hb hone F hF hC hCbound).trans
  have hh := (le_div_iff₀ (show 0 < (2:ℝ)^(2*(v-a)) by positivity)).mpr
    (show (∫ r, ‖F r‖^2 ∂sourceAngularShellMeasure v Ψ)*(2:ℝ)^(2*(v-a)) ≤ H by
      simpa only [sourceRadialSquareEnergy,mul_comm] using hH)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RootParentEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace RootShellData
public noncomputable def inversePhasedHF (d : RootShellData) (v : ℝ) (Ψ : ℝ → ℝ)
    (k : RootMaskIndex → ℕ) (ξ : Plane) : ℝ≥0∞ :=
  sourceParentHF (0:ℝ) v Ψ d.U d.V
    d.left.ρ d.right.ρ 1 1
    (spatialPhasedSymbol 1 ξ (d.endpointLeft k))
    (spatialPhasedSymbol 1 ξ (d.endpointRight k))
theorem inversePhasedHF_finite_eq (d : RootShellData) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (j : ℕ) {b : ℂ × (RootMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (d.indices))
    (v : ℝ) (Ψ : ℝ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hΨW : ∀ x, Ψ x ≤ W) (hs : ∀ x, 4 < x → Ψ x = 0) (ξ : Plane) :
    d.inversePhasedHF v Ψ b.2 ξ ≠ ⊤ ∧
      (d.inversePhasedHF v Ψ b.2 ξ).toReal =
        sourceRadialSquareEnergy (0:ℝ) v Ψ (d.inversePhasedForm b.2 ξ) := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  apply sourceParentHF_finite_eq _ _ _ _ _ d.left.ρ d.right.ρ
    (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 1 by norm_num) _ _
    (spatialPhasedSymbol_measurable _ _ _ (d.endpointLeft_measurable b.2))
    (spatialPhasedSymbol_measurable _ _ _ (d.endpointRight_measurable b.2)) hC hC hW
    _ _ hΨW hs
  · intro x dir
    rw [spatialPhasedSymbol_norm]
    exact d.endpointLeft_norm hd j hb x dir
  · intro x dir
    rw [spatialPhasedSymbol_norm]
    exact d.endpointRight_norm he j hb x dir
theorem mainF_parent_energy (d : RootShellData) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (hsig : 0 ≤ d.sig)
    (hL₁ : ∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2)
    (hL₂ : ∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2)
    (hcarry₁ : ∀ᵐ x ∂d.left.ρ, x ∈ d.U.carrier) (hcarry₂ : ∀ᵐ y ∂d.right.ρ, y ∈ d.V.carrier)
    (hsep : ∀ x ∈ d.U.carrier, ∀ y ∈ d.V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) (n : ℕ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ j ∈ Finset.range (n+1), ∀ b ∈ inverseLeibnizTerms j d.indices, ∀ ξ,
      (d.inversePhasedHF d.N Ψ b.2 ξ).toReal ≤ H) :
    (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖d.mainF n r‖^2) ≤
      2*(∑ j ∈ Finset.range (n+1), d.cost δ L hδ hL j)^2*H := by
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hE := d.mainF_shell δ L hδ hL hd he hsig hL₁ hL₂ hcarry₁ hcarry₂ hsep n
    (B := ((2:ℝ)^(d.N:ℝ)/(2:ℝ)^(2*(d.N:ℝ)))*H) (by positivity) (by
      intro j hj b hb ξ
      have hdata := d.inversePhasedForm_data hd he j hb
      have hm : Measurable (d.inversePhasedForm b.2 ξ) :=
        hdata.1.comp (f := fun r : ℝ => (ξ,r)) (measurable_const.prodMk measurable_id)
      have hrad : sourceRadialSquareEnergy 0 d.N Ψ (d.inversePhasedForm b.2 ξ) ≤ H := by
        rw [← (d.inversePhasedHF_finite_eq hd he j hb d.N Ψ hW hΨW hsupport ξ).2]
        exact hH j hj b hb ξ
      simpa only [sub_zero] using dyadic_shell_le_radial_energy 0 d.N Ψ hΨ hpos hs hW hΨW hone _ hm
        (d.inversePhasedBound_nonneg j) (fun r => hdata.2 (ξ,r)) hrad)
  apply hE.trans_eq
  let S := ∑ j ∈ Finset.range (n+1), d.cost δ L hδ hL j
  change 2*(2:ℝ)^(d.N:ℝ)*S^2*(((2:ℝ)^(d.N:ℝ)/(2:ℝ)^(2*(d.N:ℝ)))*H) = 2*S^2*H
  have hp : (2:ℝ)^(d.N:ℝ)*(2:ℝ)^(d.N:ℝ) = (2:ℝ)^(2*(d.N:ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = 2*S^2*H*((2:ℝ)^(d.N:ℝ)*(2:ℝ)^(d.N:ℝ)/(2:ℝ)^(2*(d.N:ℝ))) := by ring
    _ = _ := by rw [hp,div_self (by positivity),mul_one]
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootSupremum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace RootShellData
public noncomputable def inverseShellEnergies (d : RootShellData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) : Set ℝ :=
  insert 0 {h | ∃ j ∈ Finset.range (n+1),
    ∃ b ∈ inverseLeibnizTerms j (d.indices),
    ∃ ξ, h = (d.inversePhasedHF v Ψ b.2 ξ).toReal}
public noncomputable def inverseShellSupremum (d : RootShellData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) : ℝ := sSup (d.inverseShellEnergies n v Ψ)
theorem inverseShellEnergies_bddAbove (d : RootShellData) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hs : ∀ x, 4 < x → Ψ x = 0) : BddAbove (d.inverseShellEnergies n v Ψ) := by
  let μ := sourceAngularShellMeasure v Ψ
  let : IsFiniteMeasure μ := sourceAngularShellMeasure_finite v Ψ hW hΨW hs
  let E : ℝ := (2:ℝ)^(2*(v-(0:ℝ)))
  let C := ∑ j ∈ Finset.range (n+1), (d.inversePhasedBound j)^2
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨E*μ.real univ*C,?_⟩
  intro x hx
  rcases hx with rfl | ⟨j,hj,b,hb,ξ,rfl⟩
  · exact mul_nonneg (mul_nonneg (by dsimp [E]; positivity) measureReal_nonneg) hC
  · rw [(d.inversePhasedHF_finite_eq hd he j hb v Ψ hW hΨW hs ξ).2]
    have hdata := d.inversePhasedForm_data hd he j hb
    have hm : Measurable (d.inversePhasedForm b.2 ξ) :=
      hdata.1.comp (f := fun r : ℝ => (ξ,r)) (measurable_const.prodMk measurable_id)
    have hi := integrable_norm_square_bounded μ _ hm (d.inversePhasedBound_nonneg j)
      (Filter.Eventually.of_forall (fun r => hdata.2 (ξ,r)))
    have hbnd := integral_mono hi (integrable_const ((d.inversePhasedBound j)^2))
      (fun r => pow_le_pow_left₀ (norm_nonneg _) (hdata.2 (ξ,r)) 2)
    rw [integral_const,smul_eq_mul] at hbnd
    have hjC : (d.inversePhasedBound j)^2 ≤ C :=
      Finset.single_le_sum (fun i _ => sq_nonneg (d.inversePhasedBound i)) hj
    change E*(∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ _
    calc
      _ ≤ E*(μ.real univ*(d.inversePhasedBound j)^2) :=
        mul_le_mul_of_nonneg_left hbnd (by dsimp [E]; positivity)
      _ ≤ E*(μ.real univ*C) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hjC measureReal_nonneg) (by dsimp [E]; positivity)
      _ = _ := by ring
theorem inverseShellSupremum_majorizes (d : RootShellData) [IsFiniteMeasure d.left.ρ] [IsFiniteMeasure d.right.ρ]
    (hd : 0 < d.left.Q.side) (he : 0 < d.right.Q.side) (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hs : ∀ x, 4 < x → Ψ x = 0) :
    0 ≤ d.inverseShellSupremum n v Ψ ∧
    ∀ j ∈ Finset.range (n+1),
      ∀ b ∈ inverseLeibnizTerms j (d.indices), ∀ ξ,
        (d.inversePhasedHF v Ψ b.2 ξ).toReal ≤ d.inverseShellSupremum n v Ψ := by
  have hb := d.inverseShellEnergies_bddAbove hd he n v Ψ hW hΨW hs
  refine ⟨le_csSup hb (by exact Or.inl rfl),?_⟩
  intro j hj b hb' ξ
  exact le_csSup hb (Or.inr ⟨j,hj,b,hb',ξ,rfl⟩)
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularTerminalBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceAngularH_uniform_bound (a v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0)
    (U V : ℝ × UnitCircle → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbU : ∀ z, ‖U z‖ ≤ C) (hbV : ∀ z, ‖V z‖ ≤ D) :
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    (sourceAngularH a v Ψ U V).toReal ≤
      (2:ℝ)^(2*(v-a)) * ((C^2*sourceArcLength.real univ)*(D^2*sourceArcLength.real univ)) * (4*W) := by
  let := sourceAngularShellMeasure_finite v Ψ hW hw hs
  obtain ⟨hf,he⟩ := sourceAngularH_finite_integral a v Ψ U V hU hV hC hD hbU hbV
  refine ⟨hf,?_⟩
  rw [he]
  have hb : ∀ᵐ r ∂sourceAngularShellMeasure v Ψ,
      ‖sourceRealAngularMoment U r*sourceRealAngularMoment V r‖ ≤
        (C^2*sourceArcLength.real univ)*(D^2*sourceArcLength.real univ) := by
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sourceRealAngularMoment_nonneg U r)
      (sourceRealAngularMoment_nonneg V r))]
    exact mul_le_mul (sourceRealAngularMoment_bound U hbU r) (sourceRealAngularMoment_bound V hbV r)
      (sourceRealAngularMoment_nonneg V r) (by positivity)
  have hi := (le_abs_self (∫ r, sourceRealAngularMoment U r*sourceRealAngularMoment V r
      ∂sourceAngularShellMeasure v Ψ)).trans (norm_integral_le_of_norm_le_const hb)
  have hm := sourceAngularShellMeasure_real_mass_le v Ψ hW hw hs
  calc
    _ ≤ (2:ℝ)^(2*(v-a)) *
        ((sourceAngularShellMeasure v Ψ).real univ * ((C^2*sourceArcLength.real univ)*(D^2*sourceArcLength.real univ))) :=
      mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hi) (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hm
        (by positivity : 0 ≤ ((C^2*sourceArcLength.real univ)*(D^2*sourceArcLength.real univ)))
      nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (2:ℝ)^(2*(v-a)))]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngularTerminal
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem actual_inherited_angular_terminal
    {ι : Fin 2 → Type} (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (K : ℕ) (hK : ∀ l, (∑ t ∈ S l, k l t) ≤ K)
    (Q : Fin 2 → DyadicSquare) (hQ : ∀ l, 0 < (Q l).side)
    (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (N B : ℕ) (δ lam sig : ℝ)
    (hd : ∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l))
    (J i : ℕ) (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (a q : ℕ) (ha : a ≤ N) (A : Fin 2 → CellPath) (hA : ∀ l, (A l).length = a)
    (v : ℝ) (hv : v-a ≤ 100*q) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0) :
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let U := fun l => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ l) ((Q l).descendant (A l)).carrier (((2:ℝ)^N)^(-mass l a)) (β l) z.1 z.2
    sourceAngularH a v Ψ (U 0) (U 1) ≠ ⊤ ∧
    (sourceAngularH a v Ψ (U 0) (U 1)).toReal ≤
      (4*W*(symbolDerivativeConstant K^K)^4*(sourceArcLength.real univ)^2) *
        (2:ℝ)^(200*(q:ℝ)) * ((2:ℝ)^N)^(12*lam) := by
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  let U := fun l => fun z : ℝ × UnitCircle =>
    sourceAngularTransform (ρ l) ((Q l).descendant (A l)).carrier (((2:ℝ)^N)^(-mass l a)) (β l) z.1 z.2
  let C := symbolDerivativeConstant K^K
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have hm (l : Fin 2) : Measurable (U l) := measurable_sourceAngularTransform _ _ _ _
    (measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l) (hh l))
  have hb (l : Fin 2) (z : ℝ × UnitCircle) : ‖U l z‖ ≤ C*((2:ℝ)^N)^(3*lam) := by
    have ht := sourceAngularTransform_norm_le (ρ l) ((Q l).descendant (A l)).carrier
      (((2:ℝ)^N)^(-mass l a)) (by positivity) (β l) C
      (fun x _ dir => inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQ l) (ρ l)
        (mass l) N lam sig J i (h l) K (hK l) x (hhb l x) dir) z.1 z.2
    apply ht.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hd l).normalized_cell_mass_le ha (hA l)) hC
  have he := sourceAngularH_uniform_bound a v Ψ hW hw hs (U 0) (U 1) (hm 0) (hm 1)
    (by positivity) (by positivity) (hb 0) (hb 1)
  have hp : (((2:ℝ)^N)^(3*lam))^4 = ((2:ℝ)^N)^(12*lam) := by
    rw [← Real.rpow_natCast _ 4,← Real.rpow_mul (by positivity : (0:ℝ) ≤ (2:ℝ)^N)]
    congr 1
    norm_num
    ring
  have houter : (2:ℝ)^(2*(v-a)) ≤ (2:ℝ)^(200*(q:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨he.1,he.2.trans ?_⟩
  calc
    _ = (4*W*C^4*(sourceArcLength.real univ)^2) * (2:ℝ)^(2*(v-a)) * (((2:ℝ)^N)^(3*lam))^4 := by ring
    _ ≤ (4*W*C^4*(sourceArcLength.real univ)^2) * (2:ℝ)^(200*(q:ℝ)) * (((2:ℝ)^N)^(3*lam))^4 := by
      gcongr
    _ = _ := by rw [hp]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngularDropping
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
 theorem actual_inherited_H_drop
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (b₁ : ι₁ → PolicyDescriptor) (b₂ : ι₂ → PolicyDescriptor)
    (k₁ : ι₁ → ℕ) (k₂ : ι₂ → ℕ) (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side) (ρ₁ ρ₂ : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P₁ P₂ : CellPath)
    (h₁ h₂ : Plane → ℂ) (K₁ K₂ : ℕ) (hK₁ : ∑ c ∈ S₁, k₁ c ≤ K₁)
    (hK₂ : ∑ c ∈ S₂, k₂ c ≤ K₂) {z₁ z₂ : Plane}
    (hz₁ : z₁ ∈ (Q₁.descendant P₁).carrier) (hz₂ : z₂ ∈ (Q₂.descendant P₂).carrier)
    (M₁ M₂ a v : ℝ) (Ψ : ℝ → ℝ) :
    sourceAngularH a v Ψ
      (fun z => sourceAngularTransform ρ₁ (Q₁.descendant P₁).carrier M₁
        (inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam sig J i h₁) z.1 z.2)
      (fun z => sourceAngularTransform ρ₂ (Q₂.descendant P₂).carrier M₂
        (inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam sig J i h₂) z.1 z.2) ≤
    (ENNReal.ofReal (symbolDerivativeConstant K₁^K₁)^2 *
      ENNReal.ofReal (symbolDerivativeConstant K₂^K₂)^2) *
    sourceAngularH a v Ψ
      (fun z => sourceAngularTransform ρ₁ (Q₁.descendant P₁).carrier M₁
        (inheritedCircleSymbol (S₁.filter fun c => P₁.length < descriptorAnchor (b₁ c))
          b₁ k₁ Q₁ ρ₁ m₁ N lam sig J i h₁) z.1 z.2)
      (fun z => sourceAngularTransform ρ₂ (Q₂.descendant P₂).carrier M₂
        (inheritedCircleSymbol (S₂.filter fun c => P₂.length < descriptorAnchor (b₂ c))
          b₂ k₂ Q₂ ρ₂ m₂ N lam sig J i h₂) z.1 z.2) := by
  apply sourceAngularH_le_of_enorm _ _ _ _ _ _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · intro z
    exact inherited_transform_drop_enorm S₁ b₁ k₁ Q₁ hQ₁ ρ₁ m₁ N lam sig J i P₁ h₁ K₁ hK₁ hz₁ M₁ z.1 z.2
  · intro z
    exact inherited_transform_drop_enorm S₂ b₂ k₂ Q₂ hQ₂ ρ₂ m₂ N lam sig J i P₂ h₂ K₂ hK₂ hz₂ M₂ z.1 z.2
 theorem remaining_symbol_budget {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (a K : ℕ) (hK : ∑ c ∈ S, k c ≤ K) :
    ∑ c ∈ S.filter (fun c => a < descriptorAnchor (b c)), k c ≤ K :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hK
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularDroppedMaximum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal ContDiff
theorem finiteEnergyMaximum_le_mul {ι : Type*} (S : Finset ι) (E F : ι → ℝ≥0∞)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ i ∈ S, (E i).toReal ≤ c*(F i).toReal) :
    finiteEnergyMaximum S E ≤ c*finiteEnergyMaximum S F := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi,he⟩ := finiteEnergyMaximum_attained S hs E
    rw [he]
    exact (hb i hi).trans (mul_le_mul_of_nonneg_left (le_finiteEnergyMaximum S F hi) hc)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he,finiteEnergyMaximum_empty]
public noncomputable def remainingAngularEnergy
    {ι : Fin 2 → Type} (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane)
    (mass : Fin 2 → ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Fin 2 → Plane → ℂ)
    (M₁ M₂ p v : ℝ) (Ψ : ℝ → ℝ) (row : CellPath × CellPath) : ℝ≥0∞ :=
  sourceAngularH p v Ψ
    (fun z => sourceAngularTransform (ρ 0) ((Q 0).descendant row.1).carrier M₁
      (inheritedCircleSymbol ((S 0).filter (fun c => row.1.length < descriptorAnchor (d 0 c)))
        (d 0) (k 0) (Q 0) (ρ 0) (mass 0) N lam sig J i (h 0)) z.1 z.2)
    (fun z => sourceAngularTransform (ρ 1) ((Q 1).descendant row.2).carrier M₂
      (inheritedCircleSymbol ((S 1).filter (fun c => row.2.length < descriptorAnchor (d 1 c)))
        (d 1) (k 1) (Q 1) (ρ 1) (mass 1) N lam sig J i (h 1)) z.1 z.2)
theorem inherited_product_energy_drop_real
    {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)]
    (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (K : ℕ) (hK : ∀ l, (∑ t ∈ S l, k l t) ≤ K)
    (Q : Fin 2 → DyadicSquare) (hQ : ∀ l, 0 < (Q l).side)
    (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)]
    (mass : Fin 2 → ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (row : CellPath × CellPath) (p v : ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let E := sourceAngularH p v Ψ
      (fun z => sourceAngularTransform (ρ 0) ((Q 0).descendant row.1).carrier M₁ (β 0) z.1 z.2)
      (fun z => sourceAngularTransform (ρ 1) ((Q 1).descendant row.2).carrier M₂ (β 1) z.1 z.2)
    let F := remainingAngularEnergy S d k Q ρ mass N lam sig J i h M₁ M₂ p v Ψ row
    F ≠ ⊤ ∧ E.toReal ≤ (symbolDerivativeConstant K^K)^4*F.toReal := by
  classical
  let P : Fin 2 → CellPath := ![row.1,row.2]
  let S' := fun l => (S l).filter (fun c => (P l).length < descriptorAnchor (d l c))
  have hb (l : Fin 2) : (∑ t ∈ S' l, k l t) ≤ K :=
    remaining_symbol_budget (S l) (d l) (k l) (P l).length K (hK l)
  have hf := inherited_product_energy_finite S' d k K hb Q hQ ρ mass N lam sig J i h hh hhb
    ((Q 0).descendant row.1).carrier ((Q 1).descendant row.2).carrier p v hM₁ hM₂ hΨ hpos hs
  have hdrop := actual_inherited_H_drop (S 0) (S 1) (d 0) (d 1) (k 0) (k 1) (Q 0) (Q 1)
    (hQ 0) (hQ 1) (ρ 0) (ρ 1) (mass 0) (mass 1) N lam sig J i row.1 row.2 (h 0) (h 1)
    K K (hK 0) (hK 1)
    (((Q 0).descendant row.1).center_mem ((Q 0).descendant_side_pos (hQ 0) row.1))
    (((Q 1).descendant row.2).center_mem ((Q 1).descendant_side_pos (hQ 1) row.2)) M₁ M₂ p v Ψ
  dsimp only
  have hf' : remainingAngularEnergy S d k Q ρ mass N lam sig J i h M₁ M₂ p v Ψ row ≠ ⊤ := hf
  refine ⟨hf',?_⟩
  have hn : 0 ≤ symbolDerivativeConstant K^K := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hf') hdrop
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hn] at ht
  convert ht using 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.InheritedPolicyState
section
namespace OAI
namespace PlanarFalconer
public noncomputable def remainingPolicyDescriptors (A : ℕ → ℝ) (N q a₀ t₀ a : ℕ) : Finset PolicyDescriptor :=
  (policyDescriptorList A N q a₀ t₀).filter fun b => a < descriptorAnchor b
 theorem policyDescriptor_anchor_gt_left (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    {d : PolicyDescriptor} (hd : d ∈ policyDescriptorList A N q a t) : a < descriptorAnchor d := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,ha,_,hwide⟩ := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  have hp := policyDepth_interior A hq (policyBlocks_nonempty hq huN hwide)
  rw [originDescriptor_anchor A hd]
  omega
 theorem minimal_policy_list_survives (A : ℕ → ℝ) {N q a₀ t₀ a b v : ℕ}
    (hq : 0 < q) (hleft : a₀ ≤ b) (hright : v ≤ t₀) (hdepth : a ≤ b) :
    policyDescriptorList A N q b v ⊆ remainingPolicyDescriptors A N q a₀ t₀ a := by
  intro d hd
  exact Finset.mem_filter.mpr ⟨policyDescriptorList_mono A hleft hright hd,
    hdepth.trans_lt (policyDescriptor_anchor_gt_left A hq hd)⟩
 theorem remainingPolicyDescriptors_mono (A : ℕ → ℝ) (N q a₀ t₀ : ℕ) {a p : ℕ} (hap : a ≤ p) :
    remainingPolicyDescriptors A N q a₀ t₀ p ⊆ remainingPolicyDescriptors A N q a₀ t₀ a := by
  intro d hd
  obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hd,hap.trans_lt hp⟩
 theorem remainingPolicyDescriptors_drop (A : ℕ → ℝ) (N q a₀ t₀ : ℕ) {a p : ℕ} (hap : a ≤ p) :
    (remainingPolicyDescriptors A N q a₀ t₀ a).filter (fun d => p < descriptorAnchor d) =
      remainingPolicyDescriptors A N q a₀ t₀ p := by
  ext d
  simp only [remainingPolicyDescriptors,Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,hap.trans_lt h.2⟩,h.2⟩
 theorem remainingPolicyDescriptors_card (A : ℕ → ℝ) {N q a₀ t₀ a : ℕ} (hq : 0 < q) :
    (remainingPolicyDescriptors A N q a₀ t₀ a).card ≤ (N+1)^3 :=
  (Finset.card_filter_le _ _).trans (policyDescriptorList_card A hq)
 theorem reached_anchor_strictly_reduces_list (A : ℕ → ℝ) (N q a₀ t₀ : ℕ) {a p : ℕ}
    (hap : a ≤ p) {d : PolicyDescriptor}
    (hd : d ∈ remainingPolicyDescriptors A N q a₀ t₀ a) (hp : descriptorAnchor d ≤ p) :
    (remainingPolicyDescriptors A N q a₀ t₀ p).card <
      (remainingPolicyDescriptors A N q a₀ t₀ a).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨remainingPolicyDescriptors_mono A N q a₀ t₀ hap,?_⟩
  intro he
  rw [← he] at hd
  have hh := (Finset.mem_filter.mp hd).2
  omega
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStateData
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
public structure AngularStateData where
  Q : DyadicSquare
  ρ : Measure Plane
  mass : ℝ → ℝ
  N : ℕ
  q : ℕ
  a₀ : ℕ
  t₀ : ℕ
  a : ℕ
  v : ℕ
  J : ℕ
  i : ℕ
  lam : ℝ
  sig : ℝ
  X : CellPath
  Y : CellPath
namespace AngularStateData
public noncomputable def profile (d : AngularStateData) (n : ℕ) : ℝ := d.mass n-(n:ℝ)/d.N
public noncomputable def retainedList (d : AngularStateData) (p : ℕ) : Finset PolicyDescriptor :=
  remainingPolicyDescriptors d.profile d.N d.q d.a₀ d.t₀ p
public noncomputable def cellEnergy (d : AngularStateData) (S : Finset PolicyDescriptor)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (p : ℕ) (Ψ : ℝ → ℝ) (row : CellPath × CellPath) : ℝ≥0∞ :=
  sourceAngularH p d.v Ψ
    (fun z => sourceAngularTransform d.ρ (d.Q.descendant row.1).carrier
      (((2:ℝ)^d.N)^(-d.mass p))
      (inheritedCircleSymbol S id (k 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 0)) z.1 z.2)
    (fun z => sourceAngularTransform d.ρ (d.Q.descendant row.2).carrier
      (((2:ℝ)^d.N)^(-d.mass p))
      (inheritedCircleSymbol S id (k 1) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 1)) z.1 z.2)
public noncomputable def energy (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (Ψ : ℝ → ℝ) : ℝ≥0∞ :=
  d.cellEnergy (d.retainedList d.a) k h d.a Ψ (d.X,d.Y)
public noncomputable def childEnergy (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (p : ℕ) (Ψ : ℝ → ℝ) : CellPath × CellPath → ℝ≥0∞ :=
  d.cellEnergy (d.retainedList p) k h p Ψ
public noncomputable def children (d : AngularStateData) (p : ℕ) : Finset (CellPath × CellPath) :=
  sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a)
public noncomputable def childMaximum (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (p : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  finiteEnergyMaximum (d.children p) (d.childEnergy k h p Ψ)
theorem child_budget (d : AngularStateData) {a p K : ℕ} (hap : a ≤ p)
    (k : PolicyDescriptor → ℕ) (hk : ∑ b ∈ d.retainedList a, k b ≤ K) :
    ∑ b ∈ d.retainedList p, k b ≤ K := by
  exact (Finset.sum_le_sum_of_subset (remainingPolicyDescriptors_mono
    d.profile d.N d.q d.a₀ d.t₀ hap)).trans hk
theorem cellEnergy_finite (d : AngularStateData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (S : Finset PolicyDescriptor)
    (k : Fin 2 → PolicyDescriptor → ℕ) (K : ℕ) (hk : ∀ l, ∑ b ∈ S, k l b ≤ K)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (p : ℕ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) (row : CellPath × CellPath) :
    d.cellEnergy S k h p Ψ row ≠ ⊤ := by
  let : ∀ _l : Fin 2, IsFiniteMeasure d.ρ := fun _ => inferInstance
  exact inherited_product_energy_finite (fun _ : Fin 2 => S) (fun _ => id) k K hk
    (fun _ => d.Q) (fun _ => hQ) (fun _ => d.ρ) (fun _ => d.mass)
    d.N d.lam d.sig d.J d.i h hh hhb
    (d.Q.descendant row.1).carrier (d.Q.descendant row.2).carrier p d.v
    (by positivity) (by positivity) hΨ hpos hs
theorem childMaximum_nonneg (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (p : ℕ) (Ψ : ℝ → ℝ) :
    0 ≤ d.childMaximum k h p Ψ := finiteEnergyMaximum_nonneg _ _
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellFourierError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace PositiveDistanceData
public noncomputable def normalizedHighShellF (d : PositiveDistanceData) (n : ℕ) (v r : ℝ) : ℂ :=
  (d.levelMass^(-2:ℤ):ℝ) • ∫ z, d.normalizedHighShellKernel n v r
    (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y))) z ∂d.cellPair
 theorem normalizedHighShellF_error_of_pointwise (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (n : ℕ) (v r ε : ℝ)
    (herr : ∀ x ∈ (d.Q.descendant d.X).carrier, ∀ y ∈ (d.Q.descendant d.Y).carrier,
      ‖(d.spatialWeight (x,y):ℂ)*Complex.exp (Complex.I*((r*dist x y:ℝ):ℂ)) -
        d.normalizedHighShellKernel n v r
          (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y))) (x,y)‖ ≤ ε) :
    Integrable (d.normalizedHighShellKernel n v r
      (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))) d.cellPair ∧
    ‖charFun d.weightedDistance r - d.normalizedHighShellF n v r‖ ≤
      d.levelMass^(-2:ℤ) * d.cellPair.real univ * ε := by
  let ψ := sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y))
  let K := d.normalizedHighShellKernel n v r ψ
  let f : Plane × Plane → ℂ := fun z =>
    (d.spatialWeight z:ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ))
  have hfm : Measurable f := by
    apply Measurable.mul (Complex.measurable_ofReal.comp d.measurable_spatialWeight)
    (have := @OAI.PlanarFalconer.PositiveDistanceData.measurable_spatialWeight; fun_prop)
  have hfb : ∀ᵐ z ∂d.cellPair, ‖f z‖ ≤ 1 := by
    filter_upwards [d.ae_cellPair_mem] with z hz
    have hw₀ := d.spatialWeight_nonneg hQ z
    have hw₁ := d.spatialWeight_le_one hQ hs hz.1 hz.2
    simpa [f,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.mul_im,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw₀] using hw₁
  have hfi : Integrable f d.cellPair := Integrable.of_bound hfm.aestronglyMeasurable 1 hfb
  have hkm : Measurable K := (d.normalizedHighShellKernel_measurable n v ψ
    (measurable_sourceConeCircle _)).comp (f := fun z : Plane × Plane => (r,z))
      (measurable_const.prodMk measurable_id)
  have he : ∀ᵐ z ∂d.cellPair, ‖f z-K z‖ ≤ ε := by
    filter_upwards [d.ae_cellPair_mem] with z hz
    exact herr z.1 hz.1 z.2 hz.2
  have hki : Integrable K d.cellPair := by
    refine Integrable.of_bound hkm.aestronglyMeasurable (ε+1) ?_
    filter_upwards [he,hfb] with z hz hb
    calc
      ‖K z‖ = ‖(K z-f z)+f z‖ := by rw [sub_add_cancel]
      _ ≤ ‖K z-f z‖+‖f z‖ := norm_add_le _ _
      _ ≤ ε+1 := add_le_add (by simpa only [norm_sub_rev] using hz) hb
  refine ⟨hki,?_⟩
  have hfour : charFun d.weightedDistance r = (d.levelMass^(-2:ℤ):ℝ) • ∫ z, f z ∂d.cellPair := by
    rw [d.weightedDistance_fourier hQ]
    simp only [f,mul_comm Complex.I]
  rw [hfour,normalizedHighShellF,← smul_sub]
  change ‖(d.levelMass^(-2:ℤ):ℝ) • ((∫ z, f z ∂d.cellPair)-(∫ z, K z ∂d.cellPair))‖ ≤ _
  rw [← integral_sub hfi hki,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ d.levelMass^(-2:ℤ))]
  have hb := norm_integral_le_of_norm_le_const he
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ d.levelMass^(-2:ℤ))
  exact hh.trans_eq (by ring)
 theorem uniform_high_shell_fourier_error {sig T : ℝ} (hsig : 0 < sig) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, ∀ [IsFiniteMeasure d.ρ],
    N₀ ≤ d.N → d.sig = sig → 0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    ∀ v r : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → (2:ℝ)^(v-1) ≤ r →
    ‖charFun d.weightedDistance r - d.normalizedHighShellF n v r‖ ≤
      d.levelMass^(-2:ℤ) * d.cellPair.real univ * ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_normalized_high_shell_error (T := T) hsig
  refine ⟨n,N₀,?_⟩
  intro d inst hN hd hQ hs hq hqs hw ht v r hv hr
  exact (d.normalizedHighShellF_error_of_pointwise hQ hs n v r _
    (h₀ d hN hd hQ hs hq hqs hw ht v r hv hr)).2
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellProfileMass
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem normalized_cellPair_mass (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    d.levelMass^(-2:ℤ)*d.cellPair.real univ =
      ((d.ρ (d.Q.descendant d.X).carrier).toReal/d.levelMass)*
      ((d.ρ (d.Q.descendant d.Y).carrier).toReal/d.levelMass) := by
  have hp : d.cellPair univ =
      d.ρ (d.Q.descendant d.X).carrier*d.ρ (d.Q.descendant d.Y).carrier := by
    unfold cellPair
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
  rw [measureReal_def,hp,ENNReal.toReal_mul]
  simp only [zpow_neg,zpow_ofNat,div_eq_mul_inv]
  ring
theorem normalized_cellPair_profile_mass (d : PositiveDistanceData) {B : ℕ} {δ : ℝ}
    (hd : RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass)
    (ha : d.a ≤ d.N) (hX : d.X.length = d.a) (hY : d.Y.length = d.a) :
    d.levelMass^(-2:ℤ)*d.cellPair.real univ ≤ ((2:ℝ)^d.N)^(6*d.lam) := by
  let := hd.probability
  rw [d.normalized_cellPair_mass]
  have h := mul_le_mul (hd.normalized_cell_mass_le ha hX)
    (hd.normalized_cell_mass_le ha hY) (by positivity) (by positivity)
  rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^d.N)] at h
  dsimp only [PositiveDistanceData.levelMass]; exact h.trans_eq (by congr 1; ring)
theorem uniform_high_shell_profile_error {sig lam T : ℝ} (hsig : 0 < sig) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, ∀ (B : ℕ) (δ : ℝ),
    RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
    N₀ ≤ d.N → d.sig = sig → d.lam = lam →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    d.X.length = d.a → d.Y.length = d.a →
    ∀ v r : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → (2:ℝ)^(v-1) ≤ r →
    ‖charFun d.weightedDistance r-d.normalizedHighShellF n v r‖ ≤ ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_high_shell_fourier_error (T := T+6*lam) hsig
  refine ⟨n,N₀,?_⟩
  intro d B δ hd hN hsig' hlam hQ hs hq hqs hw ht hX hY v r hv hr
  let := hd.probability
  have he := h₀ d hN hsig' hQ hs hq hqs hw ht v r hv hr
  have hm := d.normalized_cellPair_profile_mass hd (by omega) hX hY
  rw [hlam] at hm
  apply he.trans
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ((2:ℝ)^d.N)^(-(T+6*lam)))).trans_eq
  rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^d.N)]
  congr 1
  ring
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualDistanceTerminal
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem coincidence_trivial_profile_bound (d : PositiveDistanceData) {B : ℕ} {δ : ℝ}
    (hd : RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass)
    (ha : d.a ≤ d.N) (hX : d.X.length = d.a) (hY : d.Y.length = d.a) :
    d.coincidence.toReal ≤ (2:ℝ)^((d.t:ℝ)-d.a)*((2:ℝ)^d.N)^(12*d.lam) := by
  let := hd.probability
  have hmass := d.normalized_cellPair_profile_mass hd ha hX hY
  have hquad : (d.cellPair.prod d.cellPair) univ = d.cellPair univ*d.cellPair univ := by
    rw [← univ_prod_univ,Measure.prod_prod]
  have hc : d.coincidence.toReal ≤ d.normalization.toReal*(d.cellPair.real univ)^2 := by
    rw [d.coincidence_four_point,ENNReal.toReal_mul]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    calc
      _ ≤ ((d.cellPair.prod d.cellPair) univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top (d.cellPair.prod d.cellPair) univ)
          (measure_mono (subset_univ _))
      _ = _ := by rw [hquad,ENNReal.toReal_mul]; simp only [pow_two,measureReal_def]
  have he : d.normalization.toReal*(d.cellPair.real univ)^2 =
      (2:ℝ)^((d.t:ℝ)-d.a)*(d.levelMass^(-2:ℤ)*d.cellPair.real univ)^2 := by
    rw [normalization,ENNReal.toReal_ofReal (by positivity)]
    simp only [zpow_neg,zpow_ofNat]
    field_simp
  have hp := pow_le_pow_left₀ (show 0 ≤ d.levelMass^(-2:ℤ)*d.cellPair.real univ by positivity) hmass 2
  have hr : (((2:ℝ)^d.N)^(6*d.lam))^2 = ((2:ℝ)^d.N)^(12*d.lam) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ)^d.N)]
    congr 1
    norm_num
    ring
  rw [hr] at hp
  exact hc.trans (he.trans_le (mul_le_mul_of_nonneg_left hp (by positivity)))
theorem actual_distance_terminal (d : PositiveDistanceData) {B : ℕ} {δ : ℝ}
    (hd : RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass)
    (ha : d.a ≤ d.N) (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (ht : d.t ≤ d.a+100*d.q) :
    d.coincidence.toReal ≤ (2:ℝ)^(200*(d.q:ℝ))*((2:ℝ)^d.N)^(12*d.lam) := by
  have htR : (d.t:ℝ) ≤ (d.a:ℝ)+100*d.q := by exact_mod_cast ht
  have he : (2:ℝ)^((d.t:ℝ)-d.a) ≤ (2:ℝ)^(200*(d.q:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (0:ℝ) ≤ d.q by positivity])
  exact (d.coincidence_trivial_profile_bound hd ha hX hY).trans
    (mul_le_mul_of_nonneg_right he (by positivity))
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.Bins
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
theorem diagonal_bin_mass_le {ι : Type*} [Countable ι]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (I : ι → Set ℝ)
    (hmeas : ∀ i, MeasurableSet (I i))
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j)) (w : ℝ)
    (hdiam : ∀ i x, x ∈ I i → ∀ y, y ∈ I i → |x-y| ≤ w) :
    (∑' i, (μ (I i))^2) ≤ (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w} := by
  have hd : Pairwise fun i j => Disjoint (I i ×ˢ I i) (I j ×ˢ I j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact Set.disjoint_left.mp (hdisj hij) hi.1 hj.1
  calc
    (∑' i, (μ (I i))^2) = ∑' i, (μ.prod μ) (I i ×ˢ I i) := by
      simp only [Measure.prod_prod, pow_two]
    _ = (μ.prod μ) (⋃ i, I i ×ˢ I i) :=
      (measure_iUnion hd (fun i => (hmeas i).prod (hmeas i))).symm
    _ ≤ (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w} := by
      apply measure_mono
      intro z hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      exact hdiam i z.1 hi.1 z.2 hi.2
public def realBin (w : ℝ) (j : ℤ) : Set ℝ :=
  Set.Ico ((j : ℝ)*w) (((j+1 : ℤ) : ℝ)*w)
theorem realBin_measurable (w : ℝ) (j : ℤ) : MeasurableSet (realBin w j) :=
  measurableSet_Ico
theorem realBin_disjoint {w : ℝ} (hw : 0 < w) :
    Pairwise fun i j => Disjoint (realBin w i) (realBin w j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have hc : ((i+1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show i+1 ≤ j by omega)
    have hm := mul_le_mul_of_nonneg_right hc hw.le
    exact (not_lt_of_ge (hxj.1.trans' hm)) hxi.2
  · have hc : ((j+1 : ℤ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show j+1 ≤ i by omega)
    have hm := mul_le_mul_of_nonneg_right hc hw.le
    exact (not_lt_of_ge (hxi.1.trans' hm)) hxj.2
theorem realBin_diameter (w : ℝ) (j : ℤ) {x y : ℝ}
    (hx : x ∈ realBin w j) (hy : y ∈ realBin w j) : |x-y| ≤ w := by
  simp only [realBin, Set.mem_Ico, Int.cast_add, Int.cast_one] at hx hy
  apply abs_le.mpr
  constructor <;> nlinarith
theorem real_bin_collision_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℝ} (hw : 0 < w) :
    (∑' j : ℤ, (μ (realBin w j))^2) ≤
      (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w} :=
  diagonal_bin_mass_le μ (realBin w) (realBin_measurable w) (realBin_disjoint hw) w
    (fun j _ hx _ hy => realBin_diameter w j hx hy)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.BinOffsets
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def binL2Norm (μ : Measure ℝ) (w : ℝ) : ℝ≥0∞ :=
  (∑' j : ℤ, (μ (realBin w j))^2)^(1/2 : ℝ)
 theorem ennreal_offset_cauchy (a b : ℤ → ℝ≥0∞) (h : ℤ) :
    (∑' j : ℤ, a j*b (j-h)) ≤
      (∑' j : ℤ, (a j)^2)^(1/2 : ℝ) * (∑' j : ℤ, (b j)^2)^(1/2 : ℝ) := by
  have hpq : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ) hpq
    (measurable_of_countable a).aemeasurable
    (measurable_of_countable (fun j => b (j-h))).aemeasurable
  simp only [lintegral_count, ENNReal.rpow_two] at hh
  have he : (∑' j : ℤ, (b (j-h))^2) = ∑' j : ℤ, (b j)^2 :=
    (Equiv.subRight h).tsum_eq (fun j => (b j)^2)
  simpa only [one_div, he, Pi.mul_apply] using hh
 theorem realBin_cover {w : ℝ} (hw : 0 < w) (x : ℝ) :
    x ∈ realBin w ⌊x/w⌋ := by
  constructor
  · exact (le_div_iff₀ hw).mp (Int.floor_le (x/w))
  · simpa only [Int.cast_add,Int.cast_one] using
      (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x/w))
 theorem offset_rectangles_mass_le (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (w : ℝ) (h : ℤ) :
    (μ.prod ν) (⋃ j : ℤ, realBin w j ×ˢ realBin w (j-h)) ≤
      binL2Norm μ w * binL2Norm ν w := by
  apply (measure_iUnion_le _).trans
  simp only [Measure.prod_prod]
  exact ennreal_offset_cauchy (fun j => μ (realBin w j)) (fun j => ν (realBin w j)) h
 theorem finite_offset_rectangles_mass_le (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (w : ℝ) (H : Finset ℤ) :
    (μ.prod ν) (⋃ h ∈ H, ⋃ j : ℤ, realBin w j ×ˢ realBin w (j-h)) ≤
      (H.card : ℝ≥0∞) * (binL2Norm μ w * binL2Norm ν w) := by
  calc
    _ ≤ ∑ h ∈ H, (μ.prod ν) (⋃ j : ℤ, realBin w j ×ˢ realBin w (j-h)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ H, binL2Norm μ w * binL2Norm ν w :=
      Finset.sum_le_sum (fun h _ => offset_rectangles_mass_le μ ν w h)
    _ = _ := by simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.BinKernel
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
 theorem half_le_abs_int_add_half (h : ℤ) : (1/2:ℝ) ≤ |(h:ℝ)+1/2| := by
  by_cases hh : 0 ≤ h
  · have hr : (0:ℝ) ≤ h := by exact_mod_cast hh
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hr : (h:ℝ) ≤ -1 := by exact_mod_cast (show h ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith
 theorem realBin_kernel_bound {w x y : ℝ} (hw : 0 < w) {i j : ℤ}
    (hi : x ∈ realBin w i) (hj : y ∈ realBin w j) :
    1/(1+|x-y|/w)^2 ≤ 4/(((i-j:ℤ):ℝ)+1/2)^2 := by
  have hi1 : (i:ℝ) ≤ x/w := (le_div_iff₀ hw).mpr hi.1
  have hi2 : x/w < (i:ℝ)+1 := by
    simpa only [Int.cast_add,Int.cast_one] using (div_lt_iff₀ hw).mpr hi.2
  have hj1 : (j:ℝ) ≤ y/w := (le_div_iff₀ hw).mpr hj.1
  have hj2 : y/w < (j:ℝ)+1 := by
    simpa only [Int.cast_add,Int.cast_one] using (div_lt_iff₀ hw).mpr hj.2
  have hd : |(((i-j:ℤ):ℝ)+1/2)| ≤ 2*(1+|x-y|/w) := by
    rw [abs_le]
    have h1 := neg_abs_le ((x-y)/w)
    have h2 := le_abs_self ((x-y)/w)
    rw [abs_div,abs_of_pos hw,sub_div] at h1 h2
    simp only [Int.cast_sub]
    constructor <;> linarith [div_nonneg (abs_nonneg (x-y)) hw.le]
  have hpos : 0 < 1+|x-y|/w := by positivity
  have hh := half_le_abs_int_add_half (i-j)
  have hsq : 0 < ((((i-j:ℤ):ℝ)+1/2)^2) := by
    nlinarith [sq_abs ((((i-j:ℤ):ℝ)+1/2))]
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) hsq).mpr
  nlinarith [sq_abs ((((i-j:ℤ):ℝ)+1/2)), sq_nonneg (2*(1+|x-y|/w)-|(((i-j:ℤ):ℝ)+1/2)|)]
public noncomputable def binKernelWeight (h : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (4/((h:ℝ)+1/2)^2)
public noncomputable def binKernelConstant : ℝ≥0∞ := ∑' h : ℤ, binKernelWeight h
 theorem binKernelConstant_ne_top : binKernelConstant ≠ ∞ := by
  have hs := (Real.summable_one_div_int_add_rpow (1/2) 2).mpr (by norm_num)
  have ht : Summable (fun h : ℤ => 4/((h:ℝ)+1/2)^2) := by
    simpa only [Real.rpow_two,sq_abs,mul_one_div] using hs.mul_left 4
  exact ht.tsum_ofReal_ne_top
 theorem weighted_offset_kernel_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (w : ℝ) (c : ℤ → ℝ≥0∞) :
    (∫⁻ z : ℝ × ℝ, ∑' h : ℤ, ∑' j : ℤ,
      (realBin w j ×ˢ realBin w (j-h)).indicator (fun _ => c h) z ∂μ.prod ν) ≤
      (∑' h : ℤ, c h) * (binL2Norm μ w * binL2Norm ν w) := by
  have hm (h j : ℤ) : Measurable ((realBin w j ×ˢ realBin w (j-h)).indicator
      (fun _ : ℝ × ℝ => c h)) :=
    measurable_const.indicator ((realBin_measurable w j).prod (realBin_measurable w (j-h)))
  rw [lintegral_tsum (fun h => (Measurable.tsum (fun j => hm h j)).aemeasurable)]
  simp_rw [lintegral_tsum (fun j => (hm _ j).aemeasurable)]
  simp_rw [lintegral_indicator_const ((realBin_measurable w _).prod (realBin_measurable w _)),
    Measure.prod_prod, ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' h : ℤ, c h * (binL2Norm μ w * binL2Norm ν w) := by
      apply ENNReal.tsum_le_tsum
      intro h
      exact mul_le_mul_right (ennreal_offset_cauchy (fun j => μ (realBin w j))
        (fun j => ν (realBin w j)) h) (c h)
    _ = _ := ENNReal.tsum_mul_right
 theorem real_bin_decaying_kernel_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {w : ℝ} (hw : 0 < w) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+|z.1-z.2|/w)^2) ∂μ.prod ν) ≤
      binKernelConstant * (binL2Norm μ w * binL2Norm ν w) := by
  apply le_trans (lintegral_mono (fun z => ?_))
    (weighted_offset_kernel_bound μ ν w binKernelWeight)
  let i : ℤ := ⌊z.1/w⌋
  let j : ℤ := ⌊z.2/w⌋
  have hi := realBin_cover hw z.1
  have hj := realBin_cover hw z.2
  have he : i-(i-j)=j := by omega
  have hz : z ∈ realBin w i ×ˢ realBin w (i-(i-j)) := ⟨hi,by simpa only [he] using hj⟩
  calc
    _ ≤ binKernelWeight (i-j) := ENNReal.ofReal_le_ofReal (realBin_kernel_bound hw hi hj)
    _ = (realBin w i ×ˢ realBin w (i-(i-j))).indicator
        (fun _ : ℝ × ℝ => binKernelWeight (i-j)) z := (indicator_of_mem hz (fun _ : ℝ × ℝ => binKernelWeight (i-j))).symm
    _ ≤ ∑' k : ℤ, (realBin w k ×ˢ realBin w (k-(i-j))).indicator
        (fun _ : ℝ × ℝ => binKernelWeight (i-j)) z :=
      ENNReal.le_tsum (f := fun index : ℤ =>
        (realBin w index ×ˢ realBin w (index-(i-j))).indicator
          (fun _ : ℝ × ℝ => binKernelWeight (i-j)) z) i
    _ ≤ ∑' h : ℤ, ∑' k : ℤ, (realBin w k ×ˢ realBin w (k-h)).indicator
        (fun _ : ℝ × ℝ => binKernelWeight h) z :=
      ENNReal.le_tsum (f := fun offset : ℤ => ∑' index : ℤ,
        (realBin w index ×ˢ realBin w (index-offset)).indicator
          (fun _ : ℝ × ℝ => binKernelWeight offset) z) (i-j)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.BinBands
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def bandOffsets (C : ℝ) : Finset ℤ := Finset.Icc (-(⌈C⌉₊ : ℤ)-2) ((⌈C⌉₊ : ℤ)+2)
 theorem realBin_band_offset {w C s₀ x y : ℝ} (hw : 0 < w)
    (hb : |x-y-s₀| ≤ C*w) {i j : ℤ}
    (hi : x ∈ realBin w i) (hj : y ∈ realBin w j) :
    i-j-⌊s₀/w⌋ ∈ bandOffsets C := by
  have hi1 : (i:ℝ) ≤ x/w := (le_div_iff₀ hw).mpr hi.1
  have hi2 : x/w < (i:ℝ)+1 := by
    simpa only [Int.cast_add,Int.cast_one] using (div_lt_iff₀ hw).mpr hi.2
  have hj1 : (j:ℝ) ≤ y/w := (le_div_iff₀ hw).mpr hj.1
  have hj2 : y/w < (j:ℝ)+1 := by
    simpa only [Int.cast_add,Int.cast_one] using (div_lt_iff₀ hw).mpr hj.2
  have hm1 := Int.floor_le (s₀/w)
  have hm2 := Int.lt_floor_add_one (s₀/w)
  have hb' : |x/w-y/w-s₀/w| ≤ C := by
    rw [← sub_div,← sub_div,abs_div,abs_of_pos hw]
    exact (div_le_iff₀ hw).mpr hb
  obtain ⟨hl,hu⟩ := abs_le.mp hb'
  have hC := Nat.le_ceil C
  apply Finset.mem_Icc.mpr
  constructor
  · have h : -((⌈C⌉₊:ℕ):ℝ)-2 ≤ (i:ℝ)-(j:ℝ)-(⌊s₀/w⌋:ℝ) := by linarith
    exact_mod_cast h
  · have h : (i:ℝ)-(j:ℝ)-(⌊s₀/w⌋:ℝ) ≤ ((⌈C⌉₊:ℕ):ℝ)+2 := by linarith
    exact_mod_cast h
 theorem real_bin_shifted_band_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {w : ℝ} (hw : 0 < w) (C s₀ : ℝ) :
    (μ.prod ν) {z : ℝ × ℝ | |z.1-z.2-s₀| ≤ C*w} ≤
      ((bandOffsets C).card : ℝ≥0∞) * (binL2Norm μ w * binL2Norm ν w) := by
  let m : ℤ := ⌊s₀/w⌋
  have hs : {z : ℝ × ℝ | |z.1-z.2-s₀| ≤ C*w} ⊆
      ⋃ h ∈ bandOffsets C, ⋃ j : ℤ, realBin w j ×ˢ realBin w (j-(h+m)) := by
    intro z hz
    let i : ℤ := ⌊z.1/w⌋
    let j : ℤ := ⌊z.2/w⌋
    have hi := realBin_cover hw z.1
    have hj := realBin_cover hw z.2
    refine mem_iUnion.mpr ⟨i-j-m,mem_iUnion.mpr ⟨realBin_band_offset hw hz hi hj,?_⟩⟩
    apply mem_iUnion.mpr
    refine ⟨i,hi,?_⟩
    have he : i-(i-j-m+m)=j := by omega
    simpa only [he] using hj
  calc
    _ ≤ (μ.prod ν) (⋃ h ∈ bandOffsets C, ⋃ j : ℤ,
        realBin w j ×ˢ realBin w (j-(h+m))) := measure_mono hs
    _ ≤ ∑ h ∈ bandOffsets C, (μ.prod ν) (⋃ j : ℤ,
        realBin w j ×ˢ realBin w (j-(h+m))) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ bandOffsets C, binL2Norm μ w * binL2Norm ν w :=
      Finset.sum_le_sum (fun h _ => offset_rectangles_mass_le μ ν w (h+m))
    _ = _ := by simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.BinEstimates
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem binL2Norm_mul_self (μ : Measure ℝ) (w : ℝ) :
    binL2Norm μ w * binL2Norm μ w = ∑' j : ℤ, (μ (realBin w j))^2 := by
  unfold binL2Norm
  rw [← ENNReal.rpow_add_of_nonneg (1/2) (1/2) (by norm_num) (by norm_num)]
  norm_num
theorem real_bin_shifted_self_band_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℝ} (hw : 0 < w) (C s₀ : ℝ) :
    (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2-s₀| ≤ C*w} ≤
      ((bandOffsets C).card : ℝ≥0∞) *
        (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w} := by
  have h := real_bin_shifted_band_bound μ μ hw C s₀
  rw [binL2Norm_mul_self] at h
  exact h.trans (mul_le_mul_right (real_bin_collision_bound μ hw) _)
theorem real_bin_decaying_self_kernel_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℝ} (hw : 0 < w) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+|z.1-z.2|/w)^2) ∂μ.prod μ) ≤
      binKernelConstant * (μ.prod μ) {z : ℝ × ℝ | |z.1-z.2| ≤ w} := by
  have h := real_bin_decaying_kernel_bound μ μ hw
  rw [binL2Norm_mul_self] at h
  exact h.trans (mul_le_mul_right (real_bin_collision_bound μ hw) _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PositiveDistanceBins
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem width_pos (d : PositiveDistanceData) : 0 < d.width := by
  unfold width; positivity
theorem levelMass_pos (d : PositiveDistanceData) : 0 < d.levelMass := by
  unfold levelMass; positivity
theorem normalization_pos (d : PositiveDistanceData) : 0 < d.normalization := by
  apply ENNReal.ofReal_pos.mpr
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos d.levelMass_pos _)
theorem normalization_ne_top (d : PositiveDistanceData) : d.normalization ≠ ∞ :=
  ENNReal.ofReal_ne_top
theorem normalization_inv (d : PositiveDistanceData) :
    d.normalization⁻¹ = ENNReal.ofReal
      (d.levelMass^4 * (2:ℝ)^(-((d.t:ℝ)-d.a))) := by
  rw [normalization,← ENNReal.ofReal_inv_of_pos
    (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos d.levelMass_pos _)),
    inv_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv]
theorem coincidence_ne_top (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    d.coincidence ≠ ∞ :=
  ENNReal.mul_ne_top d.normalization_ne_top (measure_ne_top _ _)
theorem unnormalized_coincidence (d : PositiveDistanceData) :
    d.normalization⁻¹ * d.coincidence =
      (d.pair.prod d.pair)
        {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ 100*d.width} := by
  rw [coincidence,← mul_assoc,
    ENNReal.inv_mul_cancel (ne_of_gt d.normalization_pos) d.normalization_ne_top,one_mul]
theorem bin_norm_sq_le_coincidence (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    binL2Norm d.distance d.width * binL2Norm d.distance d.width ≤
      ENNReal.ofReal (d.levelMass^4 * (2:ℝ)^(-((d.t:ℝ)-d.a))) * d.coincidence := by
  rw [← d.normalization_inv,d.unnormalized_coincidence,binL2Norm_mul_self]
  apply (real_bin_collision_bound d.distance d.width_pos).trans
  rw [d.distance_collision]
  apply measure_mono
  intro z hz
  change |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ d.width at hz
  change |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ 100*d.width
  exact hz.trans (by nlinarith [d.width_pos])
theorem bin_norm_le_coincidence_sqrt (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    binL2Norm d.distance d.width ≤
      (d.normalization⁻¹ * d.coincidence)^(1/2:ℝ) := by
  have h := d.bin_norm_sq_le_coincidence
  rw [← d.normalization_inv] at h
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← pow_two,← ENNReal.rpow_two,← ENNReal.rpow_mul] at hh
  norm_num at hh
  exact hh
theorem distance_kernel_bound (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (ht : d.t = e.t) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+|z.1-z.2|/d.width)^2)
      ∂d.distance.prod e.distance) ≤
      binKernelConstant * ((d.normalization⁻¹*d.coincidence)^(1/2:ℝ) *
        (e.normalization⁻¹*e.coincidence)^(1/2:ℝ)) := by
  have hw : d.width = e.width := by simp only [width,ht]
  apply (real_bin_decaying_kernel_bound d.distance e.distance d.width_pos).trans
  apply mul_le_mul_right
  exact mul_le_mul' d.bin_norm_le_coincidence_sqrt (hw ▸ e.bin_norm_le_coincidence_sqrt)
theorem common_profile_distance_kernel_bound (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (ht : d.t = e.t) (hn : d.normalization = e.normalization) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+|z.1-z.2|/d.width)^2)
      ∂d.distance.prod e.distance) ≤
      binKernelConstant * ENNReal.ofReal
        (d.levelMass^4 * (2:ℝ)^(-((d.t:ℝ)-d.a))) *
        (d.coincidence*e.coincidence)^(1/2:ℝ) := by
  have h := distance_kernel_bound d e ht
  rw [← hn] at h
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)] at h ⊢
  have he (x : ℝ≥0∞) : x^(1/2:ℝ)*x^(1/2:ℝ) = x := by
    rw [← ENNReal.rpow_add_of_nonneg (1/2) (1/2) (by norm_num) (by norm_num)]
    norm_num
  have hr (x y z : ℝ≥0∞) : (x*y)*(x*z) = (x*x)*(y*z) := by ring
  rw [hr,he,d.normalization_inv] at h
  simpa only [mul_assoc] using h
theorem common_profile_distance_kernel_max (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (ht : d.t = e.t) (hn : d.normalization = e.normalization) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+|z.1-z.2|/d.width)^2)
      ∂d.distance.prod e.distance) ≤
      binKernelConstant * ENNReal.ofReal
        (d.levelMass^4 * (2:ℝ)^(-((d.t:ℝ)-d.a))) *
        max d.coincidence e.coincidence := by
  apply (common_profile_distance_kernel_bound d e ht hn).trans
  apply mul_le_mul_right
  have h := ENNReal.rpow_le_rpow (mul_le_mul'
    (le_max_left d.coincidence e.coincidence) (le_max_right d.coincidence e.coincidence))
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← pow_two,← ENNReal.rpow_two,← ENNReal.rpow_mul] at h
  norm_num at h
  simpa only [le_max_iff] using h
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceStateTerminal
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem PositiveDistanceData.terminal_power (d : PositiveDistanceData) {B : ℕ} {δ eps : ℝ}
    (hd : RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass)
    (hN : 0 < d.N) (ha : d.a ≤ d.N) (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (ht : d.t ≤ d.a+100*d.q) (heps : 0 ≤ eps) :
    d.coincidence ≠ ⊤ ∧
    d.coincidence.toReal ≤ ((2:ℝ)^d.N)^(200*(d.q:ℝ)/d.N+12*d.lam+eps) := by
  let := hd.probability
  refine ⟨d.coincidence_ne_top,(d.actual_distance_terminal hd ha hX hY ht).trans ?_⟩
  rw [two_rpow_as_scale d.N hN,← Real.rpow_add (by positivity : 0 < (2:ℝ)^d.N)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
theorem AngularStateData.terminal_bound (d : AngularStateData) {B : ℕ} {δ W : ℝ}
    (hd : RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass)
    (hQ : 0 < d.Q.side) (ha : d.a ≤ d.N) (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (ht : d.v ≤ d.a+100*d.q) (K : ℕ)
    (k : Fin 2 → PolicyDescriptor → ℕ) (hk : ∀ l, ∑ e ∈ d.retainedList d.a, k l e ≤ K)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (Ψ : ℝ → ℝ) (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0) :
    d.energy k h Ψ ≠ ⊤ ∧ (d.energy k h Ψ).toReal ≤
      (4*W*(symbolDerivativeConstant K^K)^4*(sourceArcLength.real univ)^2)*
        (2:ℝ)^(200*(d.q:ℝ))*((2:ℝ)^d.N)^(12*d.lam) := by
  have htR : (d.v:ℝ) ≤ (d.a:ℝ)+100*d.q := by exact_mod_cast ht
  have hp : ∀ l : Fin 2, (![d.X,d.Y] l).length = d.a := by
    intro l
    fin_cases l <;> simp [hX,hY]
  exact actual_inherited_angular_terminal (fun _ => d.retainedList d.a) (fun _ => id) k K hk
    (fun _ => d.Q) (fun _ => hQ) (fun _ => d.ρ) (fun _ => d.mass) d.N B δ d.lam d.sig
    (fun _ => hd) d.J d.i h hh hhb d.a d.q ha ![d.X,d.Y] hp d.v (by linarith) Ψ hW hw hs
theorem uniform_angular_state_terminal (K : ℕ) {eps W : ℝ} (heps : 0 < eps) (hW : 0 ≤ W)
    (Ψ : ℝ → ℝ) (hw : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ d : AngularStateData, N₀ ≤ d.N →
      0 < d.Q.side → d.a ≤ d.N → d.X.length = d.a → d.Y.length = d.a →
      d.v ≤ d.a+100*d.q → ∀ B : ℕ, ∀ δ : ℝ,
      RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ e ∈ d.retainedList d.a, k l e ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      d.energy k h Ψ ≠ ⊤ ∧
      (d.energy k h Ψ).toReal ≤ ((2:ℝ)^d.N)^(200*(d.q:ℝ)/d.N+12*d.lam+eps) := by
  let C := 4*W*(symbolDerivativeConstant K^K)^4*(sourceArcLength.real univ)^2
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed heps C
  refine ⟨max 1 N₁,by omega,?_⟩
  intro d hN hQ ha hX hY ht B δ hd k hk h hh hhb
  have hb := d.terminal_bound hd hQ ha hX hY ht K k hk h hh hhb Ψ hW hw hs
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hc := h₁ d.N (by omega)
  change C*(2:ℝ)^(200*(d.q:ℝ))*((2:ℝ)^d.N)^(12*d.lam) ≤ _
  calc
    _ ≤ ((2:ℝ)^d.N)^eps*(2:ℝ)^(200*(d.q:ℝ))*((2:ℝ)^d.N)^(12*d.lam) := by
      gcongr
    _ = _ := by
      rw [two_rpow_as_scale d.N (by omega),← Real.rpow_add (by positivity : 0 < (2:ℝ)^d.N),
        ← Real.rpow_add (by positivity : 0 < (2:ℝ)^d.N)]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularNearNeighbors
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped Classical
public def angularNear (Q₁ Q₂ : DyadicSquare) (p : ℕ)
    (row col : CellPath × CellPath) : Prop :=
  dist (Q₁.descendant row.1).center (Q₁.descendant col.1).center ≤ 20/(2:ℝ)^p ∧
  dist (Q₂.descendant row.2).center (Q₂.descendant col.2).center ≤ 20/(2:ℝ)^p
theorem angularNear_symm (Q₁ Q₂ : DyadicSquare) (p : ℕ) (row col : CellPath × CellPath) :
    angularNear Q₁ Q₂ p row col ↔ angularNear Q₁ Q₂ p col row := by
  simp only [angularNear,dist_comm]
theorem dyadic_twenty_neighbors (Q : DyadicSquare) (hQ : Q.side = 1)
    (p : ℕ) (x : Plane) :
    (((dyadicPaths p).filter (fun c => dist x (Q.descendant c).center ≤ 20/(2:ℝ)^p)).card : ℝ) ≤ 1936 := by
  classical
  have hpos : 0 < Q.side := by rw [hQ]; norm_num
  have hsub : (dyadicPaths p).filter (fun c => dist x (Q.descendant c).center ≤ 20/(2:ℝ)^p) ⊆
      cellsMeeting Q p x (21/(2:ℝ)^p) := by
    intro c hc
    obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hc,(Q.descendant c).center,
      (Q.descendant c).center_mem (Q.descendant_side_pos hpos c),?_⟩
    rw [mem_ball,dist_comm]
    exact hb.trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity))
  have hh := dyadic_scaled_ball_card_le Q hpos p x (C₀ := 21) (by norm_num)
    (r := 21/(2:ℝ)^p) (by rw [hQ]; ring_nf; exact le_rfl)
  norm_num at hh
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by exact_mod_cast hh)
theorem angularNear_degree (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (p : ℕ) (C : Finset (CellPath × CellPath))
    (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p)) (row : CellPath × CellPath) :
    ((C.filter (angularNear Q₁ Q₂ p row)).card : ℝ) ≤ 3748096 := by
  classical
  let S₁ := (dyadicPaths p).filter (fun c =>
    dist (Q₁.descendant row.1).center (Q₁.descendant c).center ≤ 20/(2:ℝ)^p)
  let S₂ := (dyadicPaths p).filter (fun c =>
    dist (Q₂.descendant row.2).center (Q₂.descendant c).center ≤ 20/(2:ℝ)^p)
  have hsub : C.filter (angularNear Q₁ Q₂ p row) ⊆ S₁ ×ˢ S₂ := by
    intro col hc
    obtain ⟨hc,hnear⟩ := Finset.mem_filter.mp hc
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (hC hc)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1,hnear.1⟩,
      Finset.mem_filter.mpr ⟨h2,hnear.2⟩⟩
  have h1 := dyadic_twenty_neighbors Q₁ hQ₁ p (Q₁.descendant row.1).center
  have h2 := dyadic_twenty_neighbors Q₂ hQ₂ p (Q₂.descendant row.2).center
  have hh := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
  rw [Finset.card_product,Nat.cast_mul] at hh
  exact hh.trans (by nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg S₂.card) (by norm_num : (0:ℝ) ≤ 1936)])
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularFarGeometry
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem dyadic_far_points (Q : DyadicSquare) (hQ : Q.side = 1)
    (p : ℕ) (P P' : CellPath) (hP : P.length = p) (hP' : P'.length = p)
    (hfar : 20/(2:ℝ)^p < dist (Q.descendant P).center (Q.descendant P').center)
    (x x' : Plane) (hx : x ∈ (Q.descendant P).carrier) (hx' : x' ∈ (Q.descendant P').carrier) :
    16/(2:ℝ)^p < dist x x' := by
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have h1 := (Q.descendant P).dist_le (Q.descendant_side_pos hQpos P).le
    ((Q.descendant P).center_mem (Q.descendant_side_pos hQpos P)) hx
  have h2 := (Q.descendant P').dist_le (Q.descendant_side_pos hQpos P').le hx'
    ((Q.descendant P').center_mem (Q.descendant_side_pos hQpos P'))
  rw [Q.descendant_side,hP,hQ,mul_one_div] at h1
  rw [Q.descendant_side,hP',hQ,mul_one_div] at h2
  have ht := (dist_triangle (Q.descendant P).center x (Q.descendant P').center).trans
    (add_le_add (le_refl _) (dist_triangle x x' (Q.descendant P').center))
  have he : 20/(2:ℝ)^p = 16/(2:ℝ)^p+2/(2:ℝ)^p+2/(2:ℝ)^p := by ring
  rw [he] at hfar
  linarith
theorem angular_far_displacement (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1) (p : ℕ) (row col : CellPath × CellPath)
    (hr : row ∈ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (hc : col ∈ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (hfar : ¬ angularNear Q₁ Q₂ p row col)
    (x x' y y' : Plane) (hx : x ∈ (Q₁.descendant row.1).carrier)
    (hx' : x' ∈ (Q₁.descendant col.1).carrier) (hy : y ∈ (Q₂.descendant row.2).carrier)
    (hy' : y' ∈ (Q₂.descendant col.2).carrier) :
    16/(2:ℝ)^p < dist x x' ∨ 16/(2:ℝ)^p < dist y y' := by
  simp only [Finset.mem_product,mem_dyadicPaths] at hr hc
  unfold angularNear at hfar
  by_cases h1 : dist (Q₁.descendant row.1).center (Q₁.descendant col.1).center ≤ 20/(2:ℝ)^p
  · exact Or.inr (dyadic_far_points Q₂ hQ₂ p row.2 col.2 hr.2 hc.2
      (lt_of_not_ge (fun h2 => hfar ⟨h1,h2⟩)) y y' hy hy')
  · exact Or.inl (dyadic_far_points Q₁ hQ₁ p row.1 col.1 hr.1 hc.1 (lt_of_not_ge h1) x x' hx hx')
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.DisplacementDepth
section
namespace OAI
namespace PlanarFalconer
open Set Metric
 theorem exists_displacement_depth {d : ℝ} (hd : 0 < d) :
    ∃ n : ℤ, (2:ℝ)^(-(n:ℝ)-1) < d ∧ d ≤ (2:ℝ)^(-(n:ℝ)) := by
  obtain ⟨m,hm⟩ := exists_mem_Ioc_zpow hd (by norm_num : (1:ℝ) < 2)
  refine ⟨-(m+1),?_,?_⟩
  · have he : -((-(m+1):ℤ):ℝ)-1 = (m:ℝ) := by push_cast; ring
    rw [he,Real.rpow_intCast]
    exact hm.1
  · have he : -((-(m+1):ℤ):ℝ) = ((m+1:ℤ):ℝ) := by push_cast; ring
    rw [he,Real.rpow_intCast]
    exact hm.2
 theorem comparable_displacement_depth {d₁ d₂ : ℝ} {a h : ℕ}
    (hupper : max d₁ d₂ ≤ 2*(2:ℝ)^(-(a:ℝ)))
    (hfar : 16*(2:ℝ)^(-(h:ℝ)) < max d₁ d₂)
    (hc₁ : max d₁ d₂ ≤ 2*d₁) (hc₂ : max d₁ d₂ ≤ 2*d₂) :
    ∃ b : ℕ, a+9 ≤ b ∧ b ≤ h+5 ∧
      (256*(2:ℝ)^(-(b:ℝ)) < d₁ ∧ d₁ ≤ 1024*(2:ℝ)^(-(b:ℝ))) ∧
      (256*(2:ℝ)^(-(b:ℝ)) < d₂ ∧ d₂ ≤ 1024*(2:ℝ)^(-(b:ℝ))) := by
  have hd : 0 < max d₁ d₂ := (by positivity : 0 < 16*(2:ℝ)^(-(h:ℝ))).trans hfar
  obtain ⟨n,hnlo,hnhi⟩ := exists_displacement_depth hd
  have haexp : (2:ℝ)^(-(n:ℝ)-1) < (2:ℝ)^(1-(a:ℝ)) := by
    have he : (2:ℝ)^(1-(a:ℝ)) = 2*(2:ℝ)^(-(a:ℝ)) := by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    rw [he]
    exact hnlo.trans_le hupper
  have haR := (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp haexp
  have hhExp : (2:ℝ)^(4-(h:ℝ)) < (2:ℝ)^(-(n:ℝ)) := by
    have he : (2:ℝ)^(4-(h:ℝ)) = 16*(2:ℝ)^(-(h:ℝ)) := by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [he]
    exact hfar.trans_le hnhi
  have hhR := (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hhExp
  have haZ : (a:ℤ)-2 < n := by exact_mod_cast (show (a:ℝ)-2 < (n:ℝ) by linarith)
  have hhZ : n < (h:ℤ)-4 := by exact_mod_cast (show (n:ℝ) < (h:ℝ)-4 by linarith)
  have hb0 : 0 ≤ n+10 := by omega
  let b := (n+10).toNat
  have hbZ : (b:ℤ) = n+10 := Int.toNat_of_nonneg hb0
  have hbR : (b:ℝ) = (n:ℝ)+10 := by exact_mod_cast hbZ
  have hpow : (2:ℝ)^(-(n:ℝ)) = 1024*(2:ℝ)^(-(b:ℝ)) := by
    rw [hbR,show -(n:ℝ) = 10+(-((n:ℝ)+10)) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  have hhalf : (2:ℝ)^(-(n:ℝ)-1) = 512*(2:ℝ)^(-(b:ℝ)) := by
    rw [hbR,show -(n:ℝ)-1 = 9+(-((n:ℝ)+10)) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [hpow] at hnhi
  rw [hhalf] at hnlo
  refine ⟨b,?_,?_,?_,?_⟩
  · omega
  · omega
  · exact ⟨by linarith, (le_max_left _ _).trans hnhi⟩
  · exact ⟨by linarith, (le_max_right _ _).trans hnhi⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualFarBuffer
section
namespace OAI
namespace PlanarFalconer
public noncomputable def sourceFarBuffer (N L : ℕ) (sig : ℝ) : ℕ :=
  max L ⌈10*sig*(N:ℝ)⌉₊
theorem sourceFarBuffer_ge_length (N L : ℕ) (sig : ℝ) : L ≤ sourceFarBuffer N L sig :=
  le_max_left _ _
theorem sourceFarBuffer_ge_slack (N L : ℕ) (sig : ℝ) :
    10*sig*(N:ℝ) ≤ (sourceFarBuffer N L sig:ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
theorem uniform_source_far_buffer {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L v a : ℕ,
      let L₀ := sourceFarBuffer N L sig
      let h := v-2*L₀
      a < h →
      let d := h-a
      a+d = h ∧ a+d+5 < v ∧
      (v:ℝ)-(a+d:ℕ) = 2*(L₀:ℝ) ∧ (L:ℝ) ≤ (L₀:ℝ) ∧
      10*sig*(N:ℝ) ≤ (L₀:ℝ) := by
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (1/sig)
  refine ⟨N₀,?_⟩
  intro N hN L v a
  dsimp only
  intro hah
  have hNs : 1/sig < (N:ℝ) := h₀.trans_le (Nat.cast_le.mpr hN)
  have hsigN : 1 < sig*(N:ℝ) := by
    have ht := (div_lt_iff₀ hsig).mp hNs
    linarith
  have hslack := sourceFarBuffer_ge_slack N L sig
  have hbuf : 5 < 2*sourceFarBuffer N L sig := by
    have hb : (5:ℝ) < 2*(sourceFarBuffer N L sig:ℝ) := by linarith
    exact_mod_cast hb
  have h2 : 2*sourceFarBuffer N L sig ≤ v := by omega
  have he : a+(v-2*sourceFarBuffer N L sig-a) = v-2*sourceFarBuffer N L sig := by omega
  refine ⟨he,by omega,?_,Nat.cast_le.mpr (sourceFarBuffer_ge_length N L sig),hslack⟩
  rw [he,Nat.cast_sub h2,Nat.cast_mul,Nat.cast_ofNat]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PrefixPolicyGeometry
section
namespace OAI
namespace PlanarFalconer
theorem prefix_policy_geometry (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) (htN : t ≤ N) (hw : a+100*q < t)
    (hpref : 2*policyDepth A N q a t ≤ a+t) :
    let p := policyDepth A N q a t
    a < p ∧ p ≤ t ∧ q ≤ p-a ∧ 2*(p-a) ≤ t-a ∧
      PolicyDescriptor.parallel a p ∈ policyDescriptorList A N q a t := by
  classical
  have hp := policyDepth_interior A hq (policyBlocks_nonempty hq htN hw)
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨(a,t),?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      le_rfl,le_rfl,hw⟩
  · change PolicyDescriptor.parallel a (policyDepth A N q a t) ∈ originDescriptors A N q a t
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨a,Finset.mem_Ico.mpr ⟨?_,by omega⟩,rfl⟩
    have he : min (policyDepth A N q a t-a) (t-policyDepth A N q a t) =
        policyDepth A N q a t-a := min_eq_left (by omega)
    rw [he]
    omega
theorem source_policy_block_lower (N : ℕ) (kap : ℝ) :
    kap*(N:ℝ) ≤ (sourcePolicyBlock N kap:ℝ) := Nat.le_ceil _
theorem prefix_policy_scales (A : ℕ → ℝ) {N q a t : ℕ}
    {sig kap v : ℝ} (hsig : 0 < sig) (hgap : 10*sig < kap)
    (hq : 0 < q) (hblock : kap*(N:ℝ) ≤ (q:ℝ))
    (htN : t ≤ N) (hw : a+100*q < t)
    (hpref : 2*policyDepth A N q a t ≤ a+t)
    (hv : (t:ℝ)-sig*N ≤ v) (hvt : v ≤ t) :
    let p := policyDepth A N q a t
    let n := p-a
    a+n = p ∧ a+n ≤ N ∧ kap*N ≤ (n:ℝ) ∧
      10*sig*N ≤ v-(a+n) ∧ (n:ℝ) ≤ v-(a+n)+2*sig*N ∧
      ((t-a)/2:ℕ) ≤ v-(a+n)+2*sig*N ∧ v-a ≤ N := by
  have hg := prefix_policy_geometry A hq htN hw hpref
  let p := policyDepth A N q a t
  have hap : a ≤ p := hg.1.le
  have he : a+(p-a) = p := Nat.add_sub_of_le hap
  have hn : ((p-a:ℕ):ℝ) = (p:ℝ)-a := Nat.cast_sub hap
  have hpR : 2*(p:ℝ) ≤ (a:ℝ)+t := by exact_mod_cast hpref
  have hwR : (a:ℝ)+100*(q:ℝ) < (t:ℝ) := by exact_mod_cast hw
  have hqR : (q:ℝ) ≤ ((p-a:ℕ):ℝ) := by exact_mod_cast hg.2.2.1
  have htR : (t:ℝ) ≤ N := by exact_mod_cast htN
  have hsigN : 0 ≤ sig*(N:ℝ) := mul_nonneg hsig.le (Nat.cast_nonneg _)
  have hgapN : 10*sig*(N:ℝ) ≤ kap*N :=
    mul_le_mul_of_nonneg_right hgap.le (Nat.cast_nonneg _)
  have hhalf : 2*(((t-a)/2:ℕ):ℝ) ≤ (t:ℝ)-(a:ℝ) := by
    have hh : a+2*((t-a)/2) ≤ t := by omega
    have hhR : (a:ℝ)+2*(((t-a)/2:ℕ):ℝ) ≤ t := by exact_mod_cast hh
    linarith
  dsimp only
  refine ⟨he,by omega,hblock.trans hqR,?_,?_,?_,?_⟩
  · change 10*sig*N ≤ v-((a:ℝ)+((p-a:ℕ):ℝ))
    rw [hn]
    nlinarith
  · change ((p-a:ℕ):ℝ) ≤ v-((a:ℝ)+((p-a:ℕ):ℝ))+2*sig*N
    rw [hn]
    linarith
  · change (((t-a)/2:ℕ):ℝ) ≤ v-((a:ℝ)+((p-a:ℕ):ℝ))+2*sig*N
    rw [hn]
    linarith
  · linarith [show (0:ℝ) ≤ (a:ℝ) from Nat.cast_nonneg a]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualDirectBuffer
section
namespace OAI
namespace PlanarFalconer
theorem uniform_source_ceiling_slack {sig kap : ℝ}
    (hsig : 0 < sig) (hgap : sig < kap/1000) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ⌈10*sig*(N:ℝ)⌉₊ < sourcePolicyBlock N kap ∧
      10*sig*(N:ℝ) ≤ (sourcePolicyBlock N kap:ℝ) ∧
      sig*(N:ℝ) ≤ (sourcePolicyBlock N kap:ℝ) := by
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (1/sig)
  refine ⟨max 1 N₀,by omega,?_⟩
  intro N hN
  have hNs : 1/sig < (N:ℝ) := h₀.trans_le (Nat.cast_le.mpr (by omega))
  have hsigN : 1 < sig*(N:ℝ) := by
    have := (div_lt_iff₀ hsig).mp hNs
    linarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 10*sig*(N:ℝ) by positivity)
  have hblock := source_policy_block_lower N kap
  have hgapN : 1000*sig*(N:ℝ) ≤ kap*N :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hlt : (⌈10*sig*(N:ℝ)⌉₊:ℝ) < (sourcePolicyBlock N kap:ℝ) := by linarith
  exact ⟨Nat.cast_lt.mp hlt,by linarith,by linarith⟩
theorem direct_buffer_eq_length {N L q a v : ℕ} {sig : ℝ}
    (hceil : ⌈10*sig*(N:ℝ)⌉₊ < q) (hw : a+100*q < v)
    (hdirect : v-2*sourceFarBuffer N L sig ≤ a) :
    sourceFarBuffer N L sig = L ∧ v ≤ a+2*L ∧ 0 < L := by
  have hv : v ≤ a+2*sourceFarBuffer N L sig := by omega
  have hL : ⌈10*sig*(N:ℝ)⌉₊ ≤ L := by
    by_contra h
    have he : sourceFarBuffer N L sig = ⌈10*sig*(N:ℝ)⌉₊ := max_eq_right (by omega)
    rw [he] at hv
    omega
  have he : sourceFarBuffer N L sig = L := max_eq_left hL
  rw [he] at hv
  exact ⟨he,hv,by omega⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ActualPolicyPayments
section
namespace OAI
namespace PlanarFalconer
theorem actual_prefix_policy_payment (A : ℕ → ℝ) {N q a t v : ℕ}
    (hq : 0 < q) (htN : t ≤ N) (hw : a+100*q < t)
    (hpref : 2*policyDepth A N q a t ≤ a+t) (hvt : v ≤ t) (hhigh : t-v ≤ q) :
    let p := policyDepth A N q a t
    p+10*q ≤ v ∧
      potential A a t (10*q)+height A a p ≤ potential A p v (10*q) := by
  have hg := prefix_policy_geometry A hq htN hw hpref
  obtain ⟨l,r,hl,hr,hlp,hpr,hinner⟩ := policy_interior_interval A hq htN hw
  have hwidth : policyDepth A N q a t+10*q ≤ v := by omega
  exact ⟨hwidth,policy_prefix_payment A hq hwidth hg.1.le hvt hlp hr hinner⟩
theorem actual_suffix_policy_payment (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) (htN : t ≤ N) (hw : a+100*q < t)
    (hsuffix : a+t < 2*policyDepth A N q a t) :
    let p := policyDepth A N q a t
    a+10*q ≤ p ∧
      potential A a t (10*q)+(A p-intervalMin A p t) ≤ potential A a p (10*q) := by
  have hp := policyDepth_interior A hq (policyBlocks_nonempty hq htN hw)
  obtain ⟨l,r,hl,hr,hlp,hpr,hinner⟩ := policy_interior_interval A hq htN hw
  have hwidth : a+10*q ≤ policyDepth A N q a t := by omega
  exact ⟨hwidth,policy_suffix_payment A hq hwidth (by omega) hl hpr hinner⟩
theorem actual_direct_policy_payment (A : ℕ → ℝ) {N q a v a₀ t₀ : ℕ}
    (hq : 0 < q) (hw : a+100*q < v) {d : PolicyDescriptor}
    (hd : d ∈ policyDescriptorList A N q a₀ t₀)
    (hap : a < descriptorAnchor d)
    (hdirect : v ≤ a+2*descriptorLength d)
    (hscale : 2*descriptorAnchor d ≤ a+v+2*q) :
    descriptorAnchor d+10*q ≤ v ∧
      potential A a v (10*q)+height A a (descriptorAnchor d) ≤
        potential A (descriptorAnchor d) v (10*q) := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,_,_,hzwide⟩ := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  have hp := originDescriptor_anchor A hd
  have hlength := originDescriptor_length A hq huN hzwide hd
  have hlengthp := originDescriptor_length_le_anchor A hd
  obtain ⟨l,r,hl,hr,hlp,hpr,hinner⟩ := policy_interior_interval A hq huN hzwide
  rw [← hp] at hlp hpr hinner
  have hwidth : descriptorAnchor d+10*q ≤ v := by omega
  refine ⟨hwidth,policy_direct_payment A hq hwidth hap.le hlp hpr hl hr ?_ hdirect hinner⟩
  omega
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.DirectPolicyWitness
section
namespace OAI
namespace PlanarFalconer
theorem remaining_descriptor_companion (A : ℕ → ℝ) {N q a₀ t₀ a : ℕ}
    (hq : 0 < q) {d : PolicyDescriptor}
    (hd : d ∈ remainingPolicyDescriptors A N q a₀ t₀ a) :
    PolicyDescriptor.parallel (max a (descriptorAnchor d-descriptorLength d))
      (descriptorAnchor d) ∈ remainingPolicyDescriptors A N q a₀ t₀ a := by
  classical
  obtain ⟨hd,hap⟩ := Finset.mem_filter.mp hd
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  have hz' := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz'.1).2)
  have hp := originDescriptor_anchor A hd
  have hl := originDescriptor_length A hq huN hz'.2.2.2 hd
  have hLp := originDescriptor_length_le_anchor A hd
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨z,hz,?_⟩,hap⟩
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  refine ⟨max a (descriptorAnchor d-descriptorLength d),Finset.mem_Ico.mpr ⟨?_,?_⟩,?_⟩
  · rw [← hp]
    omega
  · omega
  · rw [hp]
public structure DirectPolicyWitness (A : ℕ → ℝ) (N q a₀ t₀ a v : ℕ) (sig : ℝ)
    (d : PolicyDescriptor) : Prop where
  mem : d ∈ remainingPolicyDescriptors A N q a₀ t₀ a
  maximal : descriptorLength d = (remainingPolicyDescriptors A N q a₀ t₀ a).sup descriptorLength
  buffer : sourceFarBuffer N (descriptorLength d) sig = descriptorLength d
  direct_depth : v ≤ a+2*descriptorLength d
  anchor_gt : a < descriptorAnchor d
  anchor_lt : descriptorAnchor d < v
  width : descriptorAnchor d+10*q ≤ v
  companion : PolicyDescriptor.parallel (max a (descriptorAnchor d-descriptorLength d))
    (descriptorAnchor d) ∈ remainingPolicyDescriptors A N q a₀ t₀ a
  g_lt : max a (descriptorAnchor d-descriptorLength d) < descriptorAnchor d
  g_slack : ((max a (descriptorAnchor d-descriptorLength d):ℕ):ℝ)-a ≤ sig*N
  frequency_slack : 10*sig*N ≤ (v:ℝ)-descriptorAnchor d
  depth_scale : ((descriptorAnchor d-a:ℕ):ℝ) ≤ (v:ℝ)-descriptorAnchor d+2*sig*N
  length_scale : (descriptorLength d:ℝ) ≤ (v:ℝ)-descriptorAnchor d+2*sig*N
  midpoint : 2*descriptorAnchor d ≤ a+v+2*q
  shrinks : (remainingPolicyDescriptors A N q a₀ t₀ (descriptorAnchor d)).card <
    (remainingPolicyDescriptors A N q a₀ t₀ a).card
  payment : potential A a v (10*q)+height A a (descriptorAnchor d) ≤
    potential A (descriptorAnchor d) v (10*q)
theorem actual_direct_policy_witness (A : ℕ → ℝ) {N q a₀ t₀ a v : ℕ} {sig : ℝ}
    (hsig : 0 ≤ sig) (hq : 0 < q) (hceil : ⌈10*sig*(N:ℝ)⌉₊ < q)
    (hslack : sig*(N:ℝ) ≤ (q:ℝ)) (hslack10 : 10*sig*(N:ℝ) ≤ (q:ℝ))
    (ht : (t₀:ℝ) ≤ (v:ℝ)+sig*N) (hw : a+100*q < v)
    (hdirect : v-2*sourceFarBuffer N
      ((remainingPolicyDescriptors A N q a₀ t₀ a).sup descriptorLength) sig ≤ a) :
    ∃ d : PolicyDescriptor, DirectPolicyWitness A N q a₀ t₀ a v sig d := by
  classical
  let S := remainingPolicyDescriptors A N q a₀ t₀ a
  have hb := direct_buffer_eq_length hceil hw hdirect
  have hS : S.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hz : S.sup descriptorLength = 0 := by rw [he]; rfl
    exact (Nat.ne_of_gt hb.2.2) hz
  obtain ⟨d,hd,hmax⟩ := Finset.exists_mem_eq_sup S hS descriptorLength
  dsimp only [S] at hmax
  have hmax' := hmax.symm
  have hdir : v ≤ a+2*descriptorLength d := by simpa only [hmax] using hb.2.1
  have hmem := Finset.mem_filter.mp hd
  have hap : a < descriptorAnchor d := hmem.2
  obtain ⟨z,hz,hzd⟩ := Finset.mem_biUnion.mp hmem.1
  have hz' := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz'.1).2)
  have hl := originDescriptor_length A hq huN hz'.2.2.2 hzd
  have hLp := originDescriptor_length_le_anchor A hzd
  have hpt : descriptorAnchor d+descriptorLength d ≤ t₀ := hl.2.2.trans hz'.2.2.1
  have hptR : (descriptorAnchor d:ℝ)+(descriptorLength d:ℝ) ≤ (t₀:ℝ) := by exact_mod_cast hpt
  have hsigN : 0 ≤ sig*(N:ℝ) := mul_nonneg hsig (Nat.cast_nonneg _)
  have hdirR : (v:ℝ) ≤ (a:ℝ)+2*(descriptorLength d:ℝ) := by exact_mod_cast hdir
  have hmidR : 2*(descriptorAnchor d:ℝ) ≤ (a:ℝ)+v+2*q := by linarith
  have hmid : 2*descriptorAnchor d ≤ a+v+2*q := by exact_mod_cast hmidR
  have hwidth : descriptorAnchor d+10*q ≤ v := by omega
  have hwidthR : (descriptorAnchor d:ℝ)+10*(q:ℝ) ≤ (v:ℝ) := by exact_mod_cast hwidth
  have hn : ((descriptorAnchor d-a:ℕ):ℝ) = (descriptorAnchor d:ℝ)-a := Nat.cast_sub hap.le
  have hgs : ((descriptorAnchor d-descriptorLength d:ℕ):ℝ) =
      (descriptorAnchor d:ℝ)-descriptorLength d := Nat.cast_sub hLp
  refine ⟨d, {
    mem := hd
    maximal := hmax'
    buffer := ?_
    direct_depth := hdir
    anchor_gt := hap
    anchor_lt := by omega
    width := hwidth
    companion := remaining_descriptor_companion A hq hd
    g_lt := by omega
    g_slack := ?_
    frequency_slack := by linarith
    depth_scale := ?_
    length_scale := ?_
    midpoint := hmid
    shrinks := reached_anchor_strictly_reduces_list A N q a₀ t₀ hap.le hd le_rfl
    payment := (actual_direct_policy_payment A hq hw hmem.1 hap hdir hmid).2 }⟩
  · simpa only [← hmax] using hb.1
  · rw [Nat.cast_max,hgs,sub_le_iff_le_add]
    apply max_le <;> linarith [show 0 ≤ sig*(N:ℝ) by positivity]
  · rw [hn]
    linarith
  · have haR : (a:ℝ) < (descriptorAnchor d:ℝ) := Nat.cast_lt.mpr hap
    linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularNearProgress
section
namespace OAI
namespace PlanarFalconer
theorem remaining_maximum_preserved (A : ℕ → ℝ) {N q a₀ t₀ a p : ℕ}
    (hap : a ≤ p) {d : PolicyDescriptor}
    (hd : d ∈ remainingPolicyDescriptors A N q a₀ t₀ a)
    (hm : descriptorLength d = (remainingPolicyDescriptors A N q a₀ t₀ a).sup descriptorLength)
    (hanchor : p < descriptorAnchor d) :
    (remainingPolicyDescriptors A N q a₀ t₀ p).sup descriptorLength =
      (remainingPolicyDescriptors A N q a₀ t₀ a).sup descriptorLength := by
  apply le_antisymm
  · exact Finset.sup_mono (remainingPolicyDescriptors_mono A N q a₀ t₀ hap)
  · rw [← hm]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,hanchor⟩)
theorem actual_near_progress (A : ℕ → ℝ) {N q a₀ t₀ a v : ℕ} {sig : ℝ}
    (hq : 0 < q) (hceil : ⌈10*sig*(N:ℝ)⌉₊ < q)
    (hnear : a < v-2*sourceFarBuffer N
      ((remainingPolicyDescriptors A N q a₀ t₀ a).sup descriptorLength) sig) :
    let S := remainingPolicyDescriptors A N q a₀ t₀ a
    let L := S.sup descriptorLength
    let b := v-2*sourceFarBuffer N L sig
    v ≤ b+100*q ∨
      (∃ d ∈ S, descriptorLength d = L ∧ a < descriptorAnchor d ∧ descriptorAnchor d ≤ b ∧
        descriptorAnchor d ∈ policyRepresentatives A N q ∧
        (remainingPolicyDescriptors A N q a₀ t₀ b).card < S.card) ∨
      ((remainingPolicyDescriptors A N q a₀ t₀ b).sup descriptorLength = L ∧
        v-2*sourceFarBuffer N
          ((remainingPolicyDescriptors A N q a₀ t₀ b).sup descriptorLength) sig = b) := by
  classical
  dsimp only
  let S := remainingPolicyDescriptors A N q a₀ t₀ a
  let L := S.sup descriptorLength
  let b := v-2*sourceFarBuffer N L sig
  by_cases hterm : v ≤ b+100*q
  · exact Or.inl hterm
  apply Or.inr
  have hb := direct_buffer_eq_length hceil (by omega : b+100*q < v) (le_refl b)
  have hLpos : 0 < L := hb.2.2
  have hS : S.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hz : L = 0 := by simp [L,he]
    omega
  by_cases hpassed : ∃ d ∈ S, descriptorLength d = L ∧ descriptorAnchor d ≤ b
  · obtain ⟨d,hd,hm,hdb⟩ := hpassed
    have hap := (Finset.mem_filter.mp hd).2
    exact Or.inl ⟨d,hd,hm,hap,hdb,
      policyDescriptor_anchor_mem A hq (Finset.mem_filter.mp hd).1,
      reached_anchor_strictly_reduces_list A N q a₀ t₀ hnear.le hd hdb⟩
  · obtain ⟨d,hd,hm⟩ := Finset.exists_mem_eq_sup S hS descriptorLength
    have hdb : b < descriptorAnchor d := by
      by_contra h
      exact hpassed ⟨d,hd,hm.symm,by omega⟩
    have he := remaining_maximum_preserved A hnear.le hd hm.symm hdb
    exact Or.inr ⟨he,by rw [he]⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchRepresentativeCharges
section
namespace OAI
namespace PlanarFalconer
theorem branch_charges_injective {n : ℕ} (start charge : ℕ → ℕ)
    (C : Finset ℕ) (hC : C ⊆ Finset.range n)
    (hstart : MonotoneOn start (Set.Icc 0 n))
    (hcharge : ∀ j ∈ C, start j < charge j ∧ charge j ≤ start (j+1)) :
    Set.InjOn charge C := by
  intro i hi j hj he
  have hiN := Finset.mem_range.mp (hC hi)
  have hjN := Finset.mem_range.mp (hC hj)
  have hci := hcharge i hi
  have hcj := hcharge j hj
  rcases lt_trichotomy i j with hij | hij | hji
  · have hm := hstart (show i+1 ∈ Set.Icc 0 n by constructor <;> omega)
      (show j ∈ Set.Icc 0 n by constructor <;> omega) (by omega : i+1 ≤ j)
    omega
  · exact hij
  · have hm := hstart (show j+1 ∈ Set.Icc 0 n by constructor <;> omega)
      (show i ∈ Set.Icc 0 n by constructor <;> omega) (by omega : j+1 ≤ i)
    omega
theorem branch_representative_charges_bound (A : ℕ → ℝ) (N q n : ℕ)
    (start charge : ℕ → ℕ) (C : Finset ℕ) (hC : C ⊆ Finset.range n)
    (hstart : MonotoneOn start (Set.Icc 0 n))
    (hcharge : ∀ j ∈ C, start j < charge j ∧ charge j ≤ start (j+1))
    (hrep : ∀ j ∈ C, charge j ∈ policyRepresentatives A N q) :
    C.card ≤ (policyRepresentatives A N q).card ∧ C.card ≤ N/q+1 := by
  have hi := branch_charges_injective start charge C hC hstart hcharge
  have hc : C.card ≤ (policyRepresentatives A N q).card := by
    calc
      _ = (C.image charge).card := (Finset.card_image_of_injOn hi).symm
      _ ≤ _ := Finset.card_le_card (by
        intro p hp
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
        exact hrep j hj)
  exact ⟨hc,hc.trans (policy_representatives_card A N q)⟩
theorem source_representatives_real_bound (A : ℕ → ℝ) {N : ℕ}
    (hN : 0 < N) {kap : ℝ} (hkap : 0 < kap) (hkap1 : kap ≤ 1) :
    ((policyRepresentatives A N (sourcePolicyBlock N kap)).card:ℝ) ≤ 2/kap := by
  let q := sourcePolicyBlock N kap
  have hq : 0 < q := sourcePolicyBlock_pos hN hkap
  have hqR : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hc : ((policyRepresentatives A N q).card:ℝ) ≤ ((N/q:ℕ):ℝ)+1 := by
    exact_mod_cast policy_representatives_card A N q
  have hmul : ((N/q:ℕ):ℝ)*(q:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N q
  have hdiv : ((N/q:ℕ):ℝ) ≤ (N:ℝ)/(q:ℝ) := (le_div_iff₀ hqR).mpr hmul
  have hblock := source_policy_block_lower N kap
  have hrat : (N:ℝ)/(q:ℝ) ≤ 1/kap := (div_le_div_iff₀ hqR hkap).mpr (by
    change (N:ℝ)*kap ≤ 1*(sourcePolicyBlock N kap:ℝ)
    nlinarith)
  have hone : 1 ≤ 1/kap := (le_div_iff₀ hkap).mpr (by simpa using hkap1)
  change ((policyRepresentatives A N q).card:ℝ) ≤ 2/kap
  have he : 2/kap = 1/kap+1/kap := by ring
  rw [he]
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchTransitions
section
namespace OAI
namespace PlanarFalconer
public inductive BranchState where
  | D (a t i : ℕ)
  | H (a₀ t₀ a t i : ℕ)
  deriving DecidableEq
namespace BranchState
public def start : BranchState → ℕ
  | .D a _ _ | .H _ _ a _ _ => a
public def finish : BranchState → ℕ
  | .D _ t _ | .H _ _ _ t _ => t
public def index : BranchState → ℕ
  | .D _ _ i | .H _ _ _ _ i => i
public def angular : BranchState → ℕ
  | .D .. => 0
  | .H .. => 1
public def Valid (N : ℕ) (sig : ℝ) : BranchState → Prop
  | .D a t _ => a ≤ t ∧ t ≤ N
  | .H a₀ t₀ a t _ => a₀ ≤ a ∧ a ≤ t ∧ t ≤ t₀ ∧ t₀ ≤ N ∧ (t₀:ℝ) ≤ t+sig*N
public noncomputable def descriptors (A : ℕ → ℝ) (N q : ℕ) : BranchState → Finset PolicyDescriptor
  | .D a t _ => policyDescriptorList A N q a t
  | .H a₀ t₀ a _ _ => remainingPolicyDescriptors A N q a₀ t₀ a
public noncomputable def nearDepth (A : ℕ → ℝ) (N q : ℕ) (sig : ℝ) (s : BranchState) : ℕ :=
  s.finish-2*sourceFarBuffer N ((s.descriptors A N q).sup descriptorLength) sig
theorem valid_depths {N : ℕ} {sig : ℝ} {s : BranchState} (h : s.Valid N sig) :
    s.start ≤ s.finish ∧ s.finish ≤ N := by
  cases s <;> simp only [Valid,start,finish] at *
  · exact h
  · omega
end BranchState
public inductive BranchLabel where
  | suffix | low | high | near | far | direct
  deriving DecidableEq
public inductive BranchStep (A : ℕ → ℝ) (N q : ℕ) (sig : ℝ) :
    BranchState → BranchLabel → BranchState → Prop where
  | suffix {a t i : ℕ} (wide : a+100*q < t)
      (side : a+t < 2*policyDepth A N q a t) :
      BranchStep A N q sig (.D a t i) .suffix (.D a (policyDepth A N q a t) (i+1))
  | low {a t i v : ℕ} (wide : a+100*q < t)
      (mem : v ∈ Finset.Ioc a t) (gap : sig*N ≤ (t:ℝ)-v) :
      BranchStep A N q sig (.D a t i) .low (.D a v (i+1))
  | high {a t i v : ℕ} (wide : a+100*q < t)
      (side : 2*policyDepth A N q a t ≤ a+t)
      (mem : v ∈ Finset.Ioc a t) (gap : (t:ℝ)-v < sig*N) :
      BranchStep A N q sig (.D a t i) .high (.H a t (policyDepth A N q a t) v i)
  | near {a₀ t₀ a t i : ℕ} (wide : a+100*q < t)
      (side : a < (BranchState.H a₀ t₀ a t i).nearDepth A N q sig) :
      BranchStep A N q sig (.H a₀ t₀ a t i) .near
        (.H a₀ t₀ ((BranchState.H a₀ t₀ a t i).nearDepth A N q sig) t i)
  | far {a₀ t₀ a t i b : ℕ} (wide : a+100*q < t)
      (side : a < (BranchState.H a₀ t₀ a t i).nearDepth A N q sig)
      (mem : b ∈ Finset.Icc (a+9) ((BranchState.H a₀ t₀ a t i).nearDepth A N q sig+6)) :
      BranchStep A N q sig (.H a₀ t₀ a t i) .far (.D b t (i+1))
  | direct {a₀ t₀ a t i : ℕ} {e : PolicyDescriptor} (wide : a+100*q < t)
      (witness : DirectPolicyWitness A N q a₀ t₀ a t sig e) :
      BranchStep A N q sig (.H a₀ t₀ a t i) .direct (.H a₀ t₀ (descriptorAnchor e) t i)
namespace BranchStep
variable {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
variable {s u : BranchState} {label : BranchLabel}
theorem nonterminal (h : BranchStep A N q sig s label u) : s.start+100*q < s.finish := by
  cases h <;> assumption
theorem nested (h : BranchStep A N q sig s label u) (hq : 0 < q)
    (hv : s.Valid N sig) : s.start ≤ u.start ∧ u.finish ≤ s.finish := by
  cases h with
  | suffix hw _ =>
    have hp := policyDepth_interior A hq (policyBlocks_nonempty hq hv.2 hw)
    simp only [BranchState.start,BranchState.finish]
    omega
  | low _ hm _ =>
    have hm := Finset.mem_Ioc.mp hm
    exact ⟨le_rfl,hm.2⟩
  | high hw _ hm _ =>
    have hp := policyDepth_interior A hq (policyBlocks_nonempty hq hv.2 hw)
    have hm := Finset.mem_Ioc.mp hm
    exact ⟨by dsimp [BranchState.start]; omega,hm.2⟩
  | near _ hs => exact ⟨hs.le,le_rfl⟩
  | far _ _ hm =>
    have hm := Finset.mem_Icc.mp hm
    exact ⟨by dsimp [BranchState.start]; omega,le_rfl⟩
  | direct _ hw => exact ⟨hw.anchor_gt.le,le_rfl⟩
theorem index_change (h : BranchStep A N q sig s label u) :
    u.index = s.index + (if label = .suffix ∨ label = .low ∨ label = .far then 1 else 0) := by
  cases h <;> simp [BranchState.index]
theorem episode_balance (h : BranchStep A N q sig s label u) :
    u.angular + (if label = .far then 1 else 0) =
      s.angular + (if label = .high then 1 else 0) := by
  cases h <;> simp [BranchState.angular]
theorem suffix_decrease (h : BranchStep A N q sig s .suffix u) (hq : 0 < q)
    (hv : s.Valid N sig) : u.finish+q ≤ s.finish := by
  cases h with
  | suffix hw _ =>
    have hp := policyDepth_interior A hq (policyBlocks_nonempty hq hv.2 hw)
    dsimp only [BranchState.finish]
    omega
theorem low_decrease (h : BranchStep A N q sig s .low u) :
    (u.finish:ℝ)+sig*N ≤ s.finish := by
  cases h with
  | low _ _ hg => dsimp only [BranchState.finish]; linarith
theorem graph_charge (h : BranchStep A N q sig s label u) (hq : 0 < q)
    (hv : s.Valid N sig) (hg : label = .high ∨ label = .direct) :
    s.start < u.start ∧ u.start ∈ policyRepresentatives A N q := by
  cases h with
  | high hw _ _ _ =>
    have hn := policyBlocks_nonempty hq hv.2 hw
    have hp := policyDepth_interior A hq hn
    exact ⟨by dsimp [BranchState.start]; omega,policyDepth_mem_representatives A hn⟩
  | direct _ hw =>
    exact ⟨hw.anchor_gt,policyDescriptor_anchor_mem A hq (Finset.mem_filter.mp hw.mem).1⟩
  | _ => simp at hg
end BranchStep
public def ChargedNear (A : ℕ → ℝ) (N q : ℕ) (s u : BranchState) : Prop :=
  u.start+100*q < u.finish ∧ ∃ e ∈ s.descriptors A N q,
    descriptorLength e = (s.descriptors A N q).sup descriptorLength ∧
    s.start < descriptorAnchor e ∧ descriptorAnchor e ≤ u.start
theorem near_uncharged_next_direct {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
    (hq : 0 < q) (hceil : ⌈10*sig*(N:ℝ)⌉₊ < q)
    {s u w : BranchState} {label : BranchLabel}
    (h : BranchStep A N q sig s .near u) (hn : ¬ ChargedNear A N q s u)
    (hnext : BranchStep A N q sig u label w) : label = .direct := by
  have hw := hnext.nonterminal
  cases h with
  | near hwide hnear =>
    obtain ht | hp | he := actual_near_progress A hq hceil hnear
    · exact (not_lt_of_ge ht hw).elim
    · obtain ⟨e,hm,hL,ha,hb,_⟩ := hp
      exact (hn ⟨hw,e,hm,hL,ha,hb⟩).elim
    · simp only [BranchState.finish] at he
      cases hnext with
      | near _ hs =>
        simp only [BranchState.nearDepth,BranchState.finish,BranchState.descriptors] at hs
        rw [he.2] at hs
        exact (Nat.lt_irrefl _ hs).elim
      | far _ hs _ =>
        simp only [BranchState.nearDepth,BranchState.finish,BranchState.descriptors] at hs
        rw [he.2] at hs
        exact (Nat.lt_irrefl _ hs).elim
      | direct _ _ => rfl
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchCounts
section
namespace OAI
namespace PlanarFalconer
public def branchCount (label : ℕ → BranchLabel) (n : ℕ) (kind : BranchLabel) : ℕ :=
  ∑ j ∈ Finset.range n, if label j = kind then 1 else 0
theorem branchCount_card (label : ℕ → BranchLabel) (n : ℕ) (kind : BranchLabel) :
    branchCount label n kind = ((Finset.range n).filter fun j => label j = kind).card := by
  simp [branchCount]
theorem branchCount_succ (label : ℕ → BranchLabel) (n : ℕ) (kind : BranchLabel) :
    branchCount label (n+1) kind = branchCount label n kind + if label n = kind then 1 else 0 := by
  simp only [branchCount,Finset.sum_range_succ]
public structure PolicyBranch (A : ℕ → ℝ) (N q : ℕ) (sig : ℝ) (n : ℕ) where
  state : ℕ → BranchState
  label : ℕ → BranchLabel
  valid : ∀ j ≤ n, (state j).Valid N sig
  step : ∀ j < n, BranchStep A N q sig (state j) (label j) (state (j+1))
namespace PolicyBranch
variable {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ}
public def initialSegment (b : PolicyBranch A N q sig n) (m : ℕ) (hm : m ≤ n) : PolicyBranch A N q sig m :=
  ⟨b.state,b.label,fun j hj => b.valid j (hj.trans hm),fun j hj => b.step j (hj.trans_le hm)⟩
theorem nested (b : PolicyBranch A N q sig n) (hq : 0 < q) :
    MonotoneOn (fun j => (b.state j).start) (Set.Icc 0 n) ∧
    AntitoneOn (fun j => (b.state j).finish) (Set.Icc 0 n) := by
  have hpair : ∀ j k, j ≤ k → k ≤ n →
      (b.state j).start ≤ (b.state k).start ∧ (b.state k).finish ≤ (b.state j).finish := by
    intro j k hjk hkn
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k hjk ih =>
      have hp := ih (by omega)
      have hs := (b.step k (by omega)).nested hq (b.valid k (by omega))
      exact ⟨hp.1.trans hs.1,hs.2.trans hp.2⟩
  exact ⟨fun _ _ _ hk hjk => (hpair _ _ hjk hk.2).1,
    fun _ _ _ hk hjk => (hpair _ _ hjk hk.2).2⟩
public noncomputable def chargedNear (b : PolicyBranch A N q sig n) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => b.label j = .near ∧ ChargedNear A N q (b.state j) (b.state (j+1))
public noncomputable def charges (b : PolicyBranch A N q sig n) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => b.label j = .high ∨ b.label j = .direct ∨
    b.label j = .near ∧ ChargedNear A N q (b.state j) (b.state (j+1))
theorem charges_card (b : PolicyBranch A N q sig n) :
    b.charges.card = branchCount b.label n .high + branchCount b.label n .direct + b.chargedNear.card := by
  classical
  simp only [charges,chargedNear,Finset.card_filter,branchCount,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases b.label j <;> simp
theorem charges_have_representatives (b : PolicyBranch A N q sig n) (hq : 0 < q)
    {j : ℕ} (hj : j ∈ b.charges) :
    ∃ p ∈ policyRepresentatives A N q, (b.state j).start < p ∧ p ≤ (b.state (j+1)).start := by
  classical
  obtain ⟨hj,hlabel⟩ := Finset.mem_filter.mp hj
  have hjn := Finset.mem_range.mp hj
  rcases hlabel with hh | hd | ⟨hn,he⟩
  · have hg := (b.step j hjn).graph_charge hq (b.valid j hjn.le) (Or.inl hh)
    exact ⟨_,hg.2,hg.1,le_rfl⟩
  · have hg := (b.step j hjn).graph_charge hq (b.valid j hjn.le) (Or.inr hd)
    exact ⟨_,hg.2,hg.1,le_rfl⟩
  · obtain ⟨_,e,he,_,ha,hp⟩ := he
    have hr : descriptorAnchor e ∈ policyRepresentatives A N q := by
      cases hs : b.state j <;> rw [hs] at he
      · exact policyDescriptor_anchor_mem A hq he
      · exact policyDescriptor_anchor_mem A hq (Finset.mem_filter.mp he).1
    exact ⟨descriptorAnchor e,hr,ha,hp⟩
theorem representative_counts (b : PolicyBranch A N q sig n) (hq : 0 < q) :
    branchCount b.label n .high + branchCount b.label n .direct + b.chargedNear.card ≤
        (policyRepresentatives A N q).card ∧
      (policyRepresentatives A N q).card ≤ N/q+1 := by
  classical
  let charge := fun j => if hj : j ∈ b.charges then
    Classical.choose (b.charges_have_representatives hq hj) else 0
  have hspec (j : ℕ) (hj : j ∈ b.charges) :
      charge j ∈ policyRepresentatives A N q ∧
      (b.state j).start < charge j ∧ charge j ≤ (b.state (j+1)).start := by
    simpa only [charge,dif_pos hj] using Classical.choose_spec (b.charges_have_representatives hq hj)
  have hb := branch_representative_charges_bound A N q n (fun j => (b.state j).start)
    charge b.charges (Finset.filter_subset _ _) (b.nested hq).1
    (fun j hj => (hspec j hj).2) (fun j hj => (hspec j hj).1)
  exact ⟨by rw [← b.charges_card]; exact hb.1,policy_representatives_card A N q⟩
theorem near_count (b : PolicyBranch A N q sig n) (hq : 0 < q)
    (hceil : ⌈10*sig*(N:ℝ)⌉₊ < q) :
    branchCount b.label n .near ≤ b.chargedNear.card + branchCount b.label n .direct + 1 := by
  classical
  let U := (Finset.range n).filter fun j => b.label j = .near ∧
    ¬ ChargedNear A N q (b.state j) (b.state (j+1))
  have hpartition : branchCount b.label n .near = b.chargedNear.card+U.card := by
    simp only [chargedNear,U,Finset.card_filter,branchCount,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hl : b.label j = .near <;>
      by_cases hc : ChargedNear A N q (b.state j) (b.state (j+1)) <;> simp [hl,hc]
  have hu : U.card ≤ branchCount b.label n .direct+1 := by
    rw [branchCount_card]
    let D := ((Finset.range n).filter fun j => b.label j = .direct)
    have hmap : U.image Nat.succ ⊆ insert n D := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hjn,hn,hc⟩ := Finset.mem_filter.mp hj
      have hjn := Finset.mem_range.mp hjn
      by_cases he : j+1 = n
      · exact Finset.mem_insert.mpr (Or.inl he)
      · apply Finset.mem_insert.mpr
        apply Or.inr
        have hnext := near_uncharged_next_direct hq hceil
          (by simpa only [hn] using b.step j hjn) hc (b.step (j+1) (by omega))
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hnext⟩
    calc
      U.card = (U.image Nat.succ).card := (Finset.card_image_of_injective _ Nat.succ_injective).symm
      _ ≤ (insert n D).card := Finset.card_le_card hmap
      _ ≤ D.card+1 := Finset.card_insert_le _ _
  omega
theorem episode_identity (b : PolicyBranch A N q sig n) :
    (b.state n).angular + branchCount b.label n .far =
      (b.state 0).angular + branchCount b.label n .high := by
  induction n with
  | zero => simp [branchCount]
  | succ n ih =>
    have hp := ih (b.initialSegment n (by omega))
    have hs := (b.step n (by omega)).episode_balance
    dsimp only [initialSegment] at hp
    rw [branchCount_succ,branchCount_succ]
    omega
theorem far_count (b : PolicyBranch A N q sig n) :
    branchCount b.label n .far ≤ branchCount b.label n .high+1 := by
  have hi := b.episode_identity
  have hzero : (b.state 0).angular ≤ 1 := by cases b.state 0 <;> simp [BranchState.angular]
  omega
theorem suffix_total_decrease (b : PolicyBranch A N q sig n) (hq : 0 < q) :
    (b.state n).finish + branchCount b.label n .suffix*q ≤ (b.state 0).finish := by
  induction n with
  | zero => simp [branchCount]
  | succ n ih =>
    have hp := ih (b.initialSegment n (by omega))
    dsimp only [initialSegment] at hp
    have hs := (b.step n (by omega)).nested hq (b.valid n (by omega))
    rw [branchCount_succ,Nat.add_mul]
    by_cases hl : b.label n = .suffix
    · have hd := BranchStep.suffix_decrease (by simpa only [hl] using b.step n (by omega)) hq
        (b.valid n (by omega))
      simp only [hl,ite_true,one_mul]
      omega
    · simp only [hl,ite_false,zero_mul]
      omega
theorem low_total_decrease (b : PolicyBranch A N q sig n) (hq : 0 < q) :
    ((b.state n).finish:ℝ) + (branchCount b.label n .low:ℝ)*(sig*N) ≤ (b.state 0).finish := by
  induction n with
  | zero => simp [branchCount]
  | succ n ih =>
    have hp := ih (b.initialSegment n (by omega))
    dsimp only [initialSegment] at hp
    have hs := (b.step n (by omega)).nested hq (b.valid n (by omega))
    have hsR : ((b.state (n+1)).finish:ℝ) ≤ (b.state n).finish := Nat.cast_le.mpr hs.2
    rw [branchCount_succ]
    by_cases hl : b.label n = .low
    · have hd := BranchStep.low_decrease (by simpa only [hl] using b.step n (by omega))
      simp only [hl,ite_true,Nat.cast_add,Nat.cast_one]
      nlinarith
    · simp only [hl,ite_false,add_zero]
      linarith
theorem index_identity (b : PolicyBranch A N q sig n) :
    (b.state n).index = (b.state 0).index + branchCount b.label n .suffix +
      branchCount b.label n .low + branchCount b.label n .far := by
  induction n with
  | zero => simp [branchCount]
  | succ n ih =>
    have hp := ih (b.initialSegment n (by omega))
    dsimp only [initialSegment] at hp
    have hs := (b.step n (by omega)).index_change
    rw [branchCount_succ,branchCount_succ,branchCount_succ,hs,hp]
    cases b.label n <;> simp <;> omega
end PolicyBranch
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchValidity
section
namespace OAI
namespace PlanarFalconer
theorem high_depth_gap {N q t v : ℕ} {sig : ℝ} (hv : v ≤ t)
    (hgap : (t:ℝ)-v < sig*N) (hslack : sig*(N:ℝ) ≤ q) : t-v ≤ q := by
  have hcast : ((t-v:ℕ):ℝ) = (t:ℝ)-v := Nat.cast_sub hv
  exact Nat.cast_le.mp (by rw [hcast]; exact hgap.le.trans hslack)
theorem BranchStep.valid_successor {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
    (hq : 0 < q) (hslack : sig*(N:ℝ) ≤ q)
    (hbuffer : ∀ L t a : ℕ, a < t-2*sourceFarBuffer N L sig →
      t-2*sourceFarBuffer N L sig+5 < t)
    {s u : BranchState} {label : BranchLabel}
    (h : BranchStep A N q sig s label u) (hv : s.Valid N sig) : u.Valid N sig := by
  cases h with
  | suffix hw _ =>
    have hp := policyDepth_interior A hq (policyBlocks_nonempty hq hv.2 hw)
    dsimp only [BranchState.Valid] at *
    omega
  | low _ hm _ =>
    have hm := Finset.mem_Ioc.mp hm
    dsimp only [BranchState.Valid] at *
    omega
  | high hw hs hm hg =>
    have hm := Finset.mem_Ioc.mp hm
    have hgap := high_depth_gap hm.2 hg hslack
    have hp := actual_prefix_policy_payment A hq hv.2 hw hs hm.2 hgap
    have hi := policyDepth_interior A hq (policyBlocks_nonempty hq hv.2 hw)
    exact ⟨by omega,by omega,hm.2,hv.2,by linarith⟩
  | near _ hs =>
    dsimp only [BranchState.Valid,BranchState.nearDepth,BranchState.finish,BranchState.descriptors] at *
    exact ⟨by omega,Nat.sub_le _ _,hv.2.2⟩
  | far _ hs hm =>
    have hb := hbuffer _ _ _ hs
    have hm := Finset.mem_Icc.mp hm
    dsimp only [BranchState.Valid,BranchState.nearDepth,BranchState.finish,BranchState.descriptors] at *
    exact ⟨by omega,by omega⟩
  | direct _ hw =>
    exact ⟨hv.1.trans hw.anchor_gt.le,hw.anchor_lt.le,hv.2.2⟩
theorem uniform_branch_successor_validity {sig kap : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hgap : sig < kap/1000) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      ∀ s u : BranchState, ∀ label : BranchLabel,
      s.Valid N sig → BranchStep A N (sourcePolicyBlock N kap) sig s label u →
      u.Valid N sig ∧ s.start ≤ u.start ∧ u.finish ≤ s.finish := by
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_source_ceiling_slack hsig hgap
  obtain ⟨N₂,h₂⟩ := uniform_source_far_buffer hsig
  refine ⟨max N₁ N₂,by omega,?_⟩
  intro N hN A s u label hv h
  have hq := sourcePolicyBlock_pos (by omega : 0 < N) hkap
  have hb : ∀ L t a : ℕ, a < t-2*sourceFarBuffer N L sig →
      t-2*sourceFarBuffer N L sig+5 < t := by
    intro L t a ha
    have hh := h₂ N (by omega) L t a ha
    omega
  exact ⟨h.valid_successor hq (h₁ N (by omega)).2.2 hb hv,h.nested hq hv⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchPotential
section
namespace OAI
namespace PlanarFalconer
public noncomputable def branchCost (A : ℕ → ℝ) (s : BranchState) : BranchLabel → BranchState → ℝ
  | .suffix, u => A u.finish-intervalMin A u.finish s.finish
  | .high, u | .direct, u => height A s.start u.start
  | _, _ => 0
theorem BranchStep.cost_nonneg {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
    {s u : BranchState} {label : BranchLabel} (h : BranchStep A N q sig s label u)
    (hq : 0 < q) (hv : s.Valid N sig) : 0 ≤ branchCost A s label u := by
  have hn := h.nested hq hv
  cases h <;> simp only [branchCost]
  · exact sub_nonneg.mpr (intervalMin_le A le_rfl hn.2)
  · exact le_rfl
  · exact height_nonneg A hn.1
  · exact le_rfl
  · exact le_rfl
  · exact height_nonneg A hn.1
theorem BranchStep.paid_width {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
    {s u : BranchState} {label : BranchLabel} (h : BranchStep A N q sig s label u)
    (hq : 0 < q) (hv : s.Valid N sig) (hslack : sig*(N:ℝ) ≤ q)
    (hc : label = .suffix ∨ label = .high ∨ label = .direct) : u.start+10*q ≤ u.finish := by
  cases h with
  | suffix hw hs => exact (actual_suffix_policy_payment A hq hv.2 hw hs).1
  | high hw hs hm hg =>
    have hm := Finset.mem_Ioc.mp hm
    exact (actual_prefix_policy_payment A hq hv.2 hw hs hm.2 (high_depth_gap hm.2 hg hslack)).1
  | direct _ he => exact he.width
  | _ => simp at hc
theorem BranchStep.potential_payment {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
    {s u : BranchState} {label : BranchLabel} (h : BranchStep A N q sig s label u)
    (hq : 0 < q) (hv : s.Valid N sig) (hslack : sig*(N:ℝ) ≤ q)
    (hu : u.start+10*q ≤ u.finish) :
    potential A s.start s.finish (10*q)+branchCost A s label u ≤
      potential A u.start u.finish (10*q) := by
  have hn := h.nested hq hv
  have hm := potential_mono A (by omega : 0 < 10*q) hu hn.1 hn.2
  cases h with
  | suffix hw hs => exact (actual_suffix_policy_payment A hq hv.2 hw hs).2
  | high hw hs hmem hg =>
    have hmem := Finset.mem_Ioc.mp hmem
    exact (actual_prefix_policy_payment A hq hv.2 hw hs hmem.2 (high_depth_gap hmem.2 hg hslack)).2
  | direct _ he => exact he.payment
  | _ => simpa only [branchCost,add_zero] using hm
theorem BranchStep.short_cost_zero {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
    {s u : BranchState} {label : BranchLabel} (h : BranchStep A N q sig s label u)
    (hq : 0 < q) (hv : s.Valid N sig) (hslack : sig*(N:ℝ) ≤ q)
    (hu : u.finish < u.start+10*q) : branchCost A s label u = 0 := by
  have hc : ¬ (label = .suffix ∨ label = .high ∨ label = .direct) := by
    intro hl
    exact (not_le_of_gt hu) (h.paid_width hq hv hslack hl)
  cases label <;> simp_all [branchCost]
public def DiscreteProfileLipschitz (A : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i ≤ N, ∀ j ≤ N, |A i-A j| ≤ |(i:ℝ)-j|/(N:ℝ)
theorem potential_le_final_start {A : ℕ → ℝ} {N a t f Q : ℕ}
    (hN : 0 < N) (hA : DiscreteProfileLipschitz A N)
    (hQ : 0 < Q) (hw : a+Q ≤ t) (ht : t ≤ N) (haf : a ≤ f) (hft : f ≤ t) :
    potential A a t Q ≤ 2*A f+2*(Q:ℝ)/N := by
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hb := potential_near_final A hQ hw haf hft (e := (Q:ℝ)/N) ?_
  · simpa only [mul_div_assoc] using hb
  intro j _ hjt hjf hfj
  have hd : |(j:ℝ)-f| ≤ (Q:ℝ) := by
    have hjR : (j:ℝ) ≤ (f:ℝ)+Q := by exact_mod_cast hjf
    have hfR : (f:ℝ) ≤ (j:ℝ)+Q := by exact_mod_cast hfj
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := (hA j (hjt.trans ht) f (hft.trans ht)).trans (div_le_div_of_nonneg_right hd hNR.le)
  have hh' := (le_abs_self (A j-A f)).trans hh
  linarith
namespace PolicyBranch
variable {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ}
theorem costs_le_potential (b : PolicyBranch A N q sig n) (hq : 0 < q)
    (hslack : sig*(N:ℝ) ≤ q) (hfinal : (b.state n).start+10*q ≤ (b.state n).finish) :
    ∑ j ∈ Finset.range n, branchCost A (b.state j) (b.label j) (b.state (j+1)) ≤
      potential A (b.state n).start (b.state n).finish (10*q)-
        potential A (b.state 0).start (b.state 0).finish (10*q) := by
  apply branch_cost_bound (fun j => potential A (b.state j).start (b.state j).finish (10*q))
    (fun j => branchCost A (b.state j) (b.label j) (b.state (j+1))) n
  intro j hj
  apply (b.step j hj).potential_payment hq (b.valid j hj.le) hslack
  by_cases he : j+1 = n
  · simpa only [he] using hfinal
  · have hw := (b.step (j+1) (by omega)).nonterminal
    omega
theorem costs_le_final_start (b : PolicyBranch A N q sig n) (hN : 0 < N) (hq : 0 < q)
    (hslack : sig*(N:ℝ) ≤ q) (hA : DiscreteProfileLipschitz A N)
    (hinit : (b.state 0).start+10*q ≤ (b.state 0).finish) :
    ∑ j ∈ Finset.range n, branchCost A (b.state j) (b.label j) (b.state (j+1)) ≤
      2*A (b.state n).start+20*(q:ℝ)/N-potential A (b.state 0).start (b.state 0).finish (10*q) := by
  have hQ : 0 < 10*q := by omega
  have hfinal := BranchState.valid_depths (b.valid n le_rfl)
  by_cases hw : (b.state n).start+10*q ≤ (b.state n).finish
  · have hc := b.costs_le_potential hq hslack hw
    have hf := potential_le_final_start hN hA hQ hw hfinal.2 (le_refl _) hfinal.1
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hf
    linear_combination hc+hf
  · cases n with
    | zero => exact (hw hinit).elim
    | succ n =>
      have hs := b.step n (by omega)
      have hn := hs.nested hq (b.valid n (by omega))
      have hp := hs.nonterminal
      have hpwide : (b.state n).start+10*q ≤ (b.state n).finish := by omega
      have hd := BranchState.valid_depths (b.valid n (by omega))
      have hc := (b.initialSegment n (by omega)).costs_le_potential hq hslack hpwide
      dsimp only [initialSegment] at hc
      have hz := hs.short_cost_zero hq (b.valid n (by omega)) hslack (by omega)
      have hf := potential_le_final_start hN hA hQ hpwide hd.2 hn.1 (hfinal.1.trans hn.2)
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hf
      rw [Finset.sum_range_succ,hz,add_zero]
      linear_combination hc+hf
end PolicyBranch
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SourceBranchDepth
section
namespace OAI
namespace PlanarFalconer
public def branchNonlowCount (label : ℕ → BranchLabel) (n : ℕ) : ℕ :=
  branchCount label n .high + branchCount label n .direct + branchCount label n .near +
    branchCount label n .far + branchCount label n .suffix
theorem branch_count_total (label : ℕ → BranchLabel) (n : ℕ) :
    branchNonlowCount label n + branchCount label n .low = n := by
  induction n with
  | zero => simp [branchNonlowCount,branchCount]
  | succ n ih =>
    simp only [branchNonlowCount] at *
    simp only [branchCount_succ]
    cases h : label n <;> simp <;> omega
theorem source_branch_count_bounds {A : ℕ → ℝ} {N n : ℕ} {sig kap : ℝ}
    (hN : 0 < N) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hceil : ⌈10*sig*(N:ℝ)⌉₊ < sourcePolicyBlock N kap)
    (b : PolicyBranch A N (sourcePolicyBlock N kap) sig n) :
    (branchNonlowCount b.label n:ℝ) ≤ 20/kap ∧
      (branchCount b.label n .low:ℝ) ≤ 1/sig ∧ (n:ℝ) ≤ 20/kap+1/sig := by
  have hq := sourcePolicyBlock_pos hN hkap
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hstart := BranchState.valid_depths (b.valid 0 (Nat.zero_le _))
  have hS := b.suffix_total_decrease hq
  have hSR : (branchCount b.label n .suffix:ℝ)*(sourcePolicyBlock N kap:ℝ) ≤ N := by
    exact_mod_cast (show branchCount b.label n .suffix*sourcePolicyBlock N kap ≤ N by omega)
  have hblock := source_policy_block_lower N kap
  have hSb := mul_le_mul_of_nonneg_left hblock (Nat.cast_nonneg (branchCount b.label n .suffix))
  have hSbound : (branchCount b.label n .suffix:ℝ) ≤ 1/kap := by
    apply (le_div_iff₀ hkap).mpr
    apply (mul_le_mul_iff_left₀ hNR).mp
    nlinarith [hSb.trans hSR]
  have hL := b.low_total_decrease hq
  have hLR : ((b.state 0).finish:ℝ) ≤ N := Nat.cast_le.mpr hstart.2
  have hLbound : (branchCount b.label n .low:ℝ) ≤ 1/sig := by
    apply (le_div_iff₀ hsig).mpr
    apply (mul_le_mul_iff_left₀ hNR).mp
    nlinarith [show (0:ℝ) ≤ (b.state n).finish from Nat.cast_nonneg _]
  have hG := (b.representative_counts hq).1
  have hK := b.near_count hq hceil
  have hF := b.far_count
  have hB := source_representatives_real_bound A hN hkap hkap1
  have hnonlow : branchNonlowCount b.label n ≤
      2*(policyRepresentatives A N (sourcePolicyBlock N kap)).card + branchCount b.label n .suffix+2 := by
    dsimp only [branchNonlowCount]
    omega
  have hnonlowR : (branchNonlowCount b.label n:ℝ) ≤
      2*((policyRepresentatives A N (sourcePolicyBlock N kap)).card:ℝ) +
        (branchCount b.label n .suffix:ℝ)+2 := by exact_mod_cast hnonlow
  have hone : 1 ≤ 1/kap := (le_div_iff₀ hkap).mpr (by simpa using hkap1)
  have hbound : (branchNonlowCount b.label n:ℝ) ≤ 20/kap := by
    have he : 20/kap = 20*(1/kap) := by ring
    have he2 : 2/kap = 2*(1/kap) := by ring
    rw [he2] at hB
    rw [he]
    linarith
  refine ⟨hbound,hLbound,?_⟩
  have ht : (branchNonlowCount b.label n:ℝ)+(branchCount b.label n .low:ℝ) = n := by
    exact_mod_cast branch_count_total b.label n
  linarith
theorem source_smoothing_reserve {sig kap : ℝ} (hsig : 0 < sig) (hkap : 0 < kap) :
    1+20/kap+1/sig < (sourceSmoothingLevels sig kap:ℝ) := by
  have hceil : 100*(1/sig+1/kap)+100 ≤ (sourceSmoothingLevels sig kap:ℝ) := Nat.le_ceil _
  have he : 20/kap = 20*(1/kap) := by ring
  rw [he]
  have hk : 0 < 1/kap := by positivity
  have hs : 0 < 1/sig := by positivity
  linarith
theorem source_branch_index_bound {A : ℕ → ℝ} {N n : ℕ} {sig kap : ℝ}
    (hN : 0 < N) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hceil : ⌈10*sig*(N:ℝ)⌉₊ < sourcePolicyBlock N kap)
    (b : PolicyBranch A N (sourcePolicyBlock N kap) sig n) (hi : (b.state 0).index = 0)
    {j : ℕ} (hj : j ≤ n) :
    ((b.state j).index:ℝ)+1 ≤ 1+20/kap+1/sig ∧ (b.state j).index+1 < sourceSmoothingLevels sig kap := by
  let c := b.initialSegment j hj
  have hc := source_branch_count_bounds hN hsig hkap hkap1 hceil c
  have hind := c.index_identity
  change (b.state j).index = (b.state 0).index + branchCount b.label j .suffix +
    branchCount b.label j .low + branchCount b.label j .far at hind
  rw [hi] at hind
  have hn : (b.state j).index ≤ branchNonlowCount b.label j + branchCount b.label j .low := by
    dsimp only [branchNonlowCount]
    omega
  have hnR : ((b.state j).index:ℝ) ≤ (branchNonlowCount b.label j:ℝ)+(branchCount b.label j .low:ℝ) := by
    exact_mod_cast hn
  change (branchNonlowCount b.label j:ℝ) ≤ _ ∧ (branchCount b.label j .low:ℝ) ≤ _ ∧ _ at hc
  have hb : ((b.state j).index:ℝ)+1 ≤ 1+20/kap+1/sig := by linarith [hc.1,hc.2.1]
  refine ⟨hb,?_⟩
  have hh := hb.trans_lt (source_smoothing_reserve hsig hkap)
  exact_mod_cast hh
theorem uniform_source_branch_depth {sig kap : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1) (hgap : sig < kap/1000) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ, ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).index = 0 →
      (branchNonlowCount b.label n:ℝ) ≤ 20/kap ∧
      (branchCount b.label n .low:ℝ) ≤ 1/sig ∧ (n:ℝ) ≤ 20/kap+1/sig ∧
      ∀ j ≤ n, ((b.state j).index:ℝ)+1 ≤ 1+20/kap+1/sig ∧
        (b.state j).index+1 < sourceSmoothingLevels sig kap := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_source_ceiling_slack hsig hgap
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A n b hi
  have hNp : 0 < N := hN₀.trans_le hN
  have hc := source_branch_count_bounds hNp hsig hkap hkap1 (h₀ N hN).1 b
  exact ⟨hc.1,hc.2.1,hc.2.2,fun j hj => source_branch_index_bound
    hNp hsig hkap hkap1 (h₀ N hN).1 b hi hj⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchExponentAlgebra
section
namespace OAI
namespace PlanarFalconer
theorem branch_nonlow_indicator_sum (label : ℕ → BranchLabel) (n : ℕ) :
    (∑ j ∈ Finset.range n, if label j = .low then 0 else 1) = branchNonlowCount label n := by
  have htot := branch_count_total label n
  have hsum : branchCount label n .low +
      (∑ j ∈ Finset.range n, if label j = .low then 0 else 1) = n := by
    simp only [branchCount,← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ Finset.range n, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : label j = .low <;> simp [hj]
      _ = n := by simp
  omega
theorem branch_nonlow_loss_sum (label : ℕ → BranchLabel) (n : ℕ) (loss : ℝ) :
    (∑ j ∈ Finset.range n, if label j = .low then 0 else loss) =
      (branchNonlowCount label n:ℝ)*loss := by
  have hcast := congrArg (fun k : ℕ => (k:ℝ)) (branch_nonlow_indicator_sum label n)
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] at hcast
  calc
    _ = ∑ j ∈ Finset.range n, (if label j = .low then (0:ℝ) else 1)*loss := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : label j = .low <;> simp [hj]
    _ = _ := by rw [← Finset.sum_mul,hcast]
public noncomputable def branchExponent (A : ℕ → ℝ) (lam sig eps : ℝ)
    (s : BranchState) (label : BranchLabel) (u : BranchState) : ℝ :=
  -2*(A u.start-A s.start)+branchCost A s label u+
    (if label = .low then 0 else 4000*(lam+sig))+eps
theorem branch_exponent_sum (A : ℕ → ℝ) (lam sig eps : ℝ)
    (state : ℕ → BranchState) (label : ℕ → BranchLabel) (n : ℕ) :
    (∑ j ∈ Finset.range n, branchExponent A lam sig eps (state j) (label j) (state (j+1))) =
      2*A (state 0).start-2*A (state n).start+
      (∑ j ∈ Finset.range n, branchCost A (state j) (label j) (state (j+1)))+
      (branchNonlowCount label n:ℝ)*(4000*(lam+sig))+(n:ℝ)*eps := by
  simp only [branchExponent,Finset.sum_add_distrib]
  rw [profile_increments_telescope A (fun j => (state j).start) n,branch_nonlow_loss_sum]
  simp
theorem source_branch_exponent {A : ℕ → ℝ} {N n : ℕ} {lam sig kap eta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (heta : 0 < eta) (hceil : ⌈10*sig*(N:ℝ)⌉₊ < sourcePolicyBlock N kap)
    (hslack : sig*(N:ℝ) ≤ sourcePolicyBlock N kap)
    (hqratio : (sourcePolicyBlock N kap:ℝ)/(N:ℝ) ≤ 2*kap)
    (hA : DiscreteProfileLipschitz A N)
    (b : PolicyBranch A N (sourcePolicyBlock N kap) sig n)
    (hinit : (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish) :
    let eps := eta/(2*(1+20/kap+1/sig))
    (∑ j ∈ Finset.range n, branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1))) +
      (200*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*kap+10^6*(lam+sig)/kap+eta := by
  dsimp only
  have hq := sourcePolicyBlock_pos hN hkap
  have hc := b.costs_le_final_start hN hq hslack hA hinit
  have hb := source_branch_count_bounds hN hsig hkap hkap1 hceil b
  let D : ℝ := 1+20/kap+1/sig
  have hD : 0 < D := by dsimp [D]; positivity
  have heps : 0 ≤ eta/(2*D) := by positivity
  have htime : (n:ℝ)*(eta/(2*D)) ≤ eta/2 := by
    have hn : (n:ℝ) ≤ D := by dsimp [D]; linarith [hb.2.2]
    calc
      _ ≤ D*(eta/(2*D)) := mul_le_mul_of_nonneg_right hn heps
      _ = eta/2 := by field_simp
  have hloss : (branchNonlowCount b.label n:ℝ)*(4000*(lam+sig)) ≤ 80000*(lam+sig)/kap := by
    calc
      _ ≤ (20/kap)*(4000*(lam+sig)) := mul_le_mul_of_nonneg_right hb.1 (by positivity)
      _ = _ := by ring
  have hlamK : lam ≤ (lam+sig)/kap := by
    apply (le_div_iff₀ hkap).mpr
    have hh := mul_le_mul_of_nonneg_left hkap1 hlam
    linarith
  have hbudget : 0 ≤ (lam+sig)/kap := by positivity
  rw [branch_exponent_sum]
  dsimp only [D] at htime
  simp only [mul_div_assoc] at hc hloss ⊢
  nlinarith
theorem uniform_source_branch_exponent {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DiscreteProfileLipschitz A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish →
      (∑ j ∈ Finset.range n, branchExponent A lam sig (eta/(2*(1+20/kap+1/sig)))
        (b.state j) (b.label j) (b.state (j+1))) +
        (200*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*kap+10^6*(lam+sig)/kap+eta := by
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_source_ceiling_slack hsig hgap
  obtain ⟨N₂,hN₂⟩ := exists_nat_gt (1/kap)
  refine ⟨max N₁ N₂,by omega,?_⟩
  intro N hN A hA n b hi
  have hNp : 0 < N := by omega
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hNp
  have hkn : 1 < kap*(N:ℝ) := by
    have hh := (div_lt_iff₀ hkap).mp (hN₂.trans_le (Nat.cast_le.mpr (show N₂ ≤ N by omega)))
    linarith
  have hq : (sourcePolicyBlock N kap:ℝ) < kap*N+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hkap.le hNR.le)
  have hqr : (sourcePolicyBlock N kap:ℝ)/(N:ℝ) ≤ 2*kap :=
    (div_le_iff₀ hNR).mpr (by linarith)
  exact source_branch_exponent hNp hlam hsig hkap hkap1 heta
    (h₁ N (by omega)).1 (h₁ N (by omega)).2.2 hqr hA b hi
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchExponent
section
namespace OAI
namespace PlanarFalconer
theorem RegularizedProfileData.discrete_lipschitz {Q : DyadicSquare}
    {ρ : MeasureTheory.Measure Plane} {N B : ℕ} {δ lam : ℝ} {m : ℝ → ℝ}
    (h : RegularizedProfileData Q ρ N B δ lam m) :
    DiscreteProfileLipschitz (fun n => m n-(n:ℝ)/N) N := by
  intro i hi j hj
  exact h.adjusted j i (Nat.cast_nonneg _) (Nat.cast_le.mpr hj)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr hi)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStateSuccessor
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace AngularStateData
public def successor (d : AngularStateData) (p : ℕ) (row : CellPath × CellPath) : AngularStateData :=
  {d with a := p, X := row.1, Y := row.2}
theorem children_lengths (d : AngularStateData) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    {row : CellPath × CellPath} (hr : row ∈ d.children p) :
    row.1.length = p ∧ row.2.length = p := by
  have hd := sourceProductVertices_subset d.Q d.Q d.ρ d.ρ d.X d.Y d.a (p-d.a) hX hY hr
  have hl := Finset.mem_product.mp hd
  constructor
  · simpa only [Nat.add_sub_of_le hap] using (mem_dyadicPaths _ _).mp hl.1
  · simpa only [Nat.add_sub_of_le hap] using (mem_dyadicPaths _ _).mp hl.2
theorem remaining_energy_eq_child (d : AngularStateData) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (Ψ : ℝ → ℝ) {row : CellPath × CellPath} (hr : row ∈ d.children p) :
    remainingAngularEnergy (fun _ : Fin 2 => d.retainedList d.a) (fun _ => id) k
      (fun _ => d.Q) (fun _ => d.ρ) (fun _ => d.mass) d.N d.lam d.sig d.J d.i h
      (((2:ℝ)^d.N)^(-d.mass p)) (((2:ℝ)^d.N)^(-d.mass p)) p d.v Ψ row =
        d.childEnergy k h p Ψ row := by
  have hl := d.children_lengths hap hX hY hr
  simp only [remainingAngularEnergy,hl.1,hl.2,id_eq,childEnergy,cellEnergy,retainedList,
    remainingPolicyDescriptors_drop d.profile d.N d.q d.a₀ d.t₀ hap]
theorem remaining_maximum_eq_child (d : AngularStateData) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (Ψ : ℝ → ℝ) :
    finiteEnergyMaximum (d.children p)
      (remainingAngularEnergy (fun _ : Fin 2 => d.retainedList d.a) (fun _ => id) k
        (fun _ => d.Q) (fun _ => d.ρ) (fun _ => d.mass) d.N d.lam d.sig d.J d.i h
        (((2:ℝ)^d.N)^(-d.mass p)) (((2:ℝ)^d.N)^(-d.mass p)) p d.v Ψ) =
      d.childMaximum k h p Ψ := by
  unfold finiteEnergyMaximum childMaximum
  congr 1
  apply Finset.sup_congr rfl
  intro row hr
  rw [d.remaining_energy_eq_child hap hX hY k h Ψ hr]
theorem retained_length_le_N (d : AngularStateData) (hq : 0 < d.q) (htN : d.t₀ ≤ d.N)
    (a : ℕ) : (d.retainedList a).sup descriptorLength ≤ d.N := by
  apply Finset.sup_le
  intro b hb
  have ht := policyDescriptor_twice_length d.profile hq (Finset.mem_filter.mp hb).1
  omega
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularKernelIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularKernelIntegral (a v : ℝ) (Ψ : ℝ → ℝ)
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) : ℂ :=
  ((2:ℝ)^(2*(v-a))) • ∫ z, F z
    ∂((sourceAngularShellMeasure v Ψ).prod (sourceArcLength.prod sourceArcLength))
theorem angularKernelIntegral_original (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t) (hzero : ∀ t ≤ 0, Ψ t = 0)
    [IsFiniteMeasure (sourceAngularShellMeasure v Ψ)]
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) (hF : Measurable F)
    {C : ℝ} (hb : ∀ z, ‖F z‖ ≤ C) :
    angularKernelIntegral a v Ψ F = ((2:ℝ)^(2*(v-a))) • (((2:ℝ)^v)⁻¹ •
      ∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) • F (r,(u,w)) ∂sourceArcLength ∂sourceArcLength) := by
  have hi : Integrable F ((sourceAngularShellMeasure v Ψ).prod (sourceArcLength.prod sourceArcLength)) :=
    Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
  rw [angularKernelIntegral,integral_prod _ hi]
  have he (r : ℝ) := circle_pair_integral (fun z => F (r,z))
    (hF.comp (measurable_const.prodMk measurable_id)) (fun z => hb (r,z))
  simp_rw [he]
  rw [sourceAngularShellMeasure_integral v hΨ hpos hzero]
  simp only [integral_smul]
theorem angularKernelIntegral_add (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (sourceAngularShellMeasure v Ψ)]
    (F G : ℝ × (UnitCircle × UnitCircle) → ℂ) (hF : Measurable F) (hG : Measurable G)
    {C D : ℝ} (hbF : ∀ z, ‖F z‖ ≤ C) (hbG : ∀ z, ‖G z‖ ≤ D) :
    angularKernelIntegral a v Ψ (fun z => F z+G z) =
      angularKernelIntegral a v Ψ F + angularKernelIntegral a v Ψ G := by
  rw [angularKernelIntegral,integral_add
    (Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hbF))
    (Integrable.of_bound hG.aestronglyMeasurable D (Filter.Eventually.of_forall hbG)),smul_add]
  rfl
theorem angularKernelIntegral_smul (a v c : ℝ) (Ψ : ℝ → ℝ)
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) :
    angularKernelIntegral a v Ψ (fun z => c • F z) = c • angularKernelIntegral a v Ψ F := by
  simp only [angularKernelIntegral,integral_smul]
  exact smul_comm _ _ _
theorem angularKernelIntegral_outer (a p v c : ℝ) (hc : 0 ≤ c) (Ψ : ℝ → ℝ)
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) :
    ‖c • angularKernelIntegral a v Ψ F‖ =
      (2:ℝ)^(2*(p-a))*c*‖angularKernelIntegral p v Ψ F‖ := by
  rw [angularKernelIntegral,angularKernelIntegral,smul_comm c]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(2*(v-a))),
    abs_of_pos (by positivity : 0 < (2:ℝ)^(2*(v-p)))]
  have he : (2:ℝ)^(2*(v-a)) = (2:ℝ)^(2*(p-a))*(2:ℝ)^(2*(v-p)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  rw [he]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularNearSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
open scoped Classical
public noncomputable def angularPairTerm (U V : CellPath → ℂ) (row col : CellPath × CellPath) : ℂ :=
  (U row.1 * conj (U col.1)) * (V row.2 * conj (V col.2))
public noncomputable def angularRestrictedSum (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℂ) : ℂ :=
  ∑ row ∈ C, ∑ col ∈ C, if G row col then angularPairTerm U V row col else 0
theorem angularRestrictedSum_complement (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop) (U V : CellPath → ℂ) :
    angularRestrictedSum C G U V + angularRestrictedSum C (fun row col => ¬ G row col) U V =
      ∑ row ∈ C, ∑ col ∈ C, angularPairTerm U V row col := by
  simp only [angularRestrictedSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  by_cases h : G row col <;> simp [h]
theorem angularRestrictedSum_schur (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℂ) (d : ℝ)
    (hr : ∀ row ∈ C, ((C.filter (G row)).card : ℝ) ≤ d)
    (hc : ∀ col ∈ C, ((C.filter (fun row => G row col)).card : ℝ) ≤ d) :
    ‖angularRestrictedSum C G U V‖ ≤ d * ∑ row ∈ C, ‖U row.1‖^2*‖V row.2‖^2 := by
  classical
  have hh := finset_bipartite_schur C C G
    (fun row => ‖U row.1‖*‖V row.2‖) (fun row => ‖U row.1‖*‖V row.2‖) d hr hc
  have hn : ‖angularRestrictedSum C G U V‖ ≤
      ∑ row ∈ C, ∑ col ∈ C, if G row col then
        (‖U row.1‖*‖V row.2‖)*(‖U col.1‖*‖V col.2‖) else 0 := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro row _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro col _
    by_cases hg : G row col
    · simp only [hg,↓reduceIte,angularPairTerm,norm_mul,Complex.norm_conj]
      exact le_of_eq (by ring)
    · simp [hg]
  apply hn.trans (hh.trans_eq ?_)
  simp only [mul_pow]
  ring
theorem angularNearSum_bound (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (p : ℕ) (C : Finset (CellPath × CellPath))
    (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p)) (U V : CellPath → ℂ) :
    ‖angularRestrictedSum C (angularNear Q₁ Q₂ p) U V‖ ≤
      3748096 * ∑ row ∈ C, ‖U row.1‖^2*‖V row.2‖^2 := by
  apply angularRestrictedSum_schur
  · intro row _
    exact angularNear_degree Q₁ Q₂ hQ₁ hQ₂ p C hC row
  · intro col _
    simp_rw [angularNear_symm Q₁ Q₂ p _ col]
    exact angularNear_degree Q₁ Q₂ hQ₁ hQ₂ p C hC col
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularRestrictedKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
open scoped Classical
public noncomputable def angularRestrictedKernel (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℝ × UnitCircle → ℂ) (z : ℝ × (UnitCircle × UnitCircle)) : ℂ :=
  angularRestrictedSum C G (fun P => U P (z.1,z.2.1)) (fun Q => V Q (z.1,z.2.2))
theorem angularRestrictedKernel_measurable (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℝ × UnitCircle → ℂ)
    (hU : ∀ P, Measurable (U P)) (hV : ∀ Q, Measurable (V Q)) :
    Measurable (angularRestrictedKernel C G U V) := by
  unfold angularRestrictedKernel angularRestrictedSum angularPairTerm
  apply Finset.measurable_sum
  intro row _
  apply Finset.measurable_sum
  intro col _
  by_cases hg : G row col
  · simp only [hg,↓reduceIte]
    exact ((hU row.1).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (Complex.continuous_conj.measurable.comp ((hU col.1).comp (measurable_fst.prodMk measurable_snd.fst))) |>.mul
      (((hV row.2).comp (measurable_fst.prodMk measurable_snd.snd)).mul
      (Complex.continuous_conj.measurable.comp ((hV col.2).comp (measurable_fst.prodMk measurable_snd.snd))))
  · simp only [hg,↓reduceIte]
    exact measurable_const
theorem angularRestrictedKernel_bound (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℝ × UnitCircle → ℂ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbU : ∀ P z, ‖U P z‖ ≤ B) (hbV : ∀ Q z, ‖V Q z‖ ≤ D)
    (z : ℝ × (UnitCircle × UnitCircle)) :
    ‖angularRestrictedKernel C G U V z‖ ≤ (C.card:ℝ)^2*(B^2*D^2) := by
  have ht (row col : CellPath × CellPath) :
      ‖if G row col then angularPairTerm (fun P => U P (z.1,z.2.1))
        (fun Q => V Q (z.1,z.2.2)) row col else 0‖ ≤ B^2*D^2 := by
    by_cases hg : G row col
    · simp only [hg,↓reduceIte,angularPairTerm,norm_mul,Complex.norm_conj]
      simpa only [pow_two] using mul_le_mul
        (mul_le_mul (hbU row.1 _) (hbU col.1 _) (norm_nonneg _) hB)
        (mul_le_mul (hbV row.2 _) (hbV col.2 _) (norm_nonneg _) hD)
        (by positivity) (by positivity)
    · simp only [hg,↓reduceIte,norm_zero]
      positivity
  calc
    _ ≤ ∑ row ∈ C, ∑ col ∈ C, B^2*D^2 := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro row _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun col _ => ht row col))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
theorem angularRestrictedIntegral_complement (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (sourceAngularShellMeasure v Ψ)]
    (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℝ × UnitCircle → ℂ)
    (hU : ∀ P, Measurable (U P)) (hV : ∀ Q, Measurable (V Q))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbU : ∀ P z, ‖U P z‖ ≤ B) (hbV : ∀ Q z, ‖V Q z‖ ≤ D) :
    angularKernelIntegral a v Ψ (angularRestrictedKernel C G U V) +
      angularKernelIntegral a v Ψ (angularRestrictedKernel C (fun row col => ¬ G row col) U V) =
      angularKernelIntegral a v Ψ (fun z => ∑ row ∈ C, ∑ col ∈ C,
        angularPairTerm (fun P => U P (z.1,z.2.1)) (fun Q => V Q (z.1,z.2.2)) row col) := by
  rw [← angularKernelIntegral_add a v Ψ _ _
    (angularRestrictedKernel_measurable C G U V hU hV)
    (angularRestrictedKernel_measurable C _ U V hU hV)
    (angularRestrictedKernel_bound C G U V hB hD hbU hbV)
    (angularRestrictedKernel_bound C _ U V hB hD hbU hbV)]
  congr 1
  funext z
  exact angularRestrictedSum_complement C G _ _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularCellKernels
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularCellTransform (Q : DyadicSquare) (ρ : Measure Plane)
    (M : ℝ) (β : Plane → UnitCircle → ℂ) (P : CellPath) (z : ℝ × UnitCircle) : ℂ :=
  sourceAngularTransform ρ (Q.descendant P).carrier M β z.1 z.2
theorem angularCellTransform_measurable (Q : DyadicSquare) (ρ : Measure Plane)
    [IsFiniteMeasure ρ] (M : ℝ) (β : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2)) (P : CellPath) :
    Measurable (angularCellTransform Q ρ M β P) :=
  measurable_sourceAngularTransform ρ _ M β hβ
theorem sourceAngularTransform_global_bound (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (X : Set Plane) {M : ℝ} (hM : 0 < M) (β : Plane → UnitCircle → ℂ)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ x u, ‖β x u‖ ≤ D) (r : ℝ) (u : UnitCircle) :
    ‖sourceAngularTransform ρ X M β r u‖ ≤ D*(ρ univ).toReal/M := by
  apply (sourceAngularTransform_norm_le ρ X M hM β D (fun x _ => hb x) r u).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top ρ univ) (measure_mono (subset_univ X))) hD) hM.le
public noncomputable def angularCellContribution (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (n : ℕ) (a v : ℝ) (Ψ : ℝ → ℝ)
    (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (β γ : Plane → UnitCircle → ℂ)
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop) : ℂ :=
  ((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2) • angularKernelIntegral a v Ψ
    (angularRestrictedKernel (sourceProductVertices Q₁ Q₂ ρ ν A B n) G
      (angularCellTransform Q₁ ρ Mp₁ β) (angularCellTransform Q₂ ν Mp₂ γ))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularOccupiedPartition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem angular_pair_sum_product (S T : Finset CellPath) (U V : CellPath → ℂ) :
    (∑ row ∈ S ×ˢ T, ∑ col ∈ S ×ˢ T, angularPairTerm U V row col) =
      ((∑ P ∈ S, U P)*conj (∑ P ∈ S, U P))*
      ((∑ Q ∈ T, V Q)*conj (∑ Q ∈ T, V Q)) := by
  have ht (row col : CellPath × CellPath) :
      angularPairTerm U V row col = (U row.1*V row.2)*conj (U col.1*V col.2) := by
    simp only [angularPairTerm,map_mul]
    ring
  simp_rw [ht]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,← map_sum]
  simp only [Finset.sum_product,← Finset.mul_sum,← Finset.sum_mul,map_mul]
  ring
theorem sourceAngularTransform_split_absolute
    (Q : DyadicSquare) (hQ : 0 < Q.side) (A : CellPath)
    (ρ : Measure Plane) [IsFiniteMeasure ρ] (n : ℕ) (Ma Mp : ℝ) (hMp : Mp ≠ 0)
    (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2))
    (C : ℝ) (hC : ∀ x ω, ‖b x ω‖ ≤ C) (r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ (Q.descendant A).carrier Ma b r ω =
      (Mp / Ma) • ∑ P ∈ (occupiedAnchorPaths (Q.descendant A) ρ n).image (fun c => A++c),
        sourceAngularTransform ρ (Q.descendant P).carrier Mp b r ω := by
  classical
  rw [sourceAngularTransform_split (Q.descendant A) (Q.descendant_side_pos hQ A)
    ρ n Ma Mp hMp b hb C hC]
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ he => List.append_cancel_left he)]
  simp only [DyadicSquare.descendant_append]
theorem angular_parent_occupied_partition
    (Q₁ Q₂ : DyadicSquare) (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (A B : CellPath) (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (n : ℕ) (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMp₁ : Mp₁ ≠ 0) (hMp₂ : Mp₂ ≠ 0)
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    (D₁ D₂ : ℝ) (hbβ : ∀ x u, ‖β x u‖ ≤ D₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ D₂)
    (r : ℝ) (u w : UnitCircle) :
    let U := sourceAngularTransform ρ (Q₁.descendant A).carrier Ma₁ β r u
    let V := sourceAngularTransform ν (Q₂.descendant B).carrier Ma₂ γ r w
    let Uc := fun P => sourceAngularTransform ρ (Q₁.descendant P).carrier Mp₁ β r u
    let Vc := fun Q => sourceAngularTransform ν (Q₂.descendant Q).carrier Mp₂ γ r w
    (U*conj U)*(V*conj V) = ((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2) •
      ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, angularPairTerm Uc Vc row col := by
  dsimp only
  rw [sourceProductVertices,angular_pair_sum_product]
  rw [sourceAngularTransform_split_absolute Q₁ hQ₁ A ρ n Ma₁ Mp₁ hMp₁ β hβ D₁ hbβ,
    sourceAngularTransform_split_absolute Q₂ hQ₂ B ν n Ma₂ Mp₂ hMp₂ γ hγ D₂ hbγ]
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularParentNearFar
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem sourceAngularH_kernel (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    (U V : ℝ × UnitCircle → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hbU : ∀ z, ‖U z‖ ≤ C) (hbV : ∀ z, ‖V z‖ ≤ D) :
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    ((sourceAngularH a v Ψ U V).toReal : ℂ) = angularKernelIntegral a v Ψ
      (fun z => (U (z.1,z.2.1)*conj (U (z.1,z.2.1)))*(V (z.1,z.2.2)*conj (V (z.1,z.2.2)))) := by
  let := sourceAngularShellMeasure_finite v Ψ hW hw (fun t ht => by
    by_contra hn
    have := (hs t hn).2
    linarith)
  have hz : ∀ t ≤ 0, Ψ t = 0 := by
    intro t ht
    by_contra hn
    have := (hs t hn).1
    linarith
  have hm : Measurable (fun z : ℝ × (UnitCircle × UnitCircle) =>
      (U (z.1,z.2.1)*conj (U (z.1,z.2.1)))*(V (z.1,z.2.2)*conj (V (z.1,z.2.2)))) := by
    fun_prop
  have hb (z : ℝ × (UnitCircle × UnitCircle)) :
      ‖(U (z.1,z.2.1)*conj (U (z.1,z.2.1)))*(V (z.1,z.2.2)*conj (V (z.1,z.2.2)))‖ ≤ C^2*D^2 := by
    simp only [norm_mul,Complex.norm_conj,← pow_two]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbU _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hbV _) 2) (sq_nonneg _) (sq_nonneg _)
  rw [angularKernelIntegral_original a v hΨ hpos hz _ hm hb]
  exact sourceAngularH_complex_integral a v hΨ hpos hs hW hw U V hU hV hC hD hbU hbV
theorem angular_parent_near_far
    (Q₁ Q₂ : DyadicSquare) (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (A B : CellPath) (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (n : ℕ) (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    {Ma₁ Ma₂ Mp₁ Mp₂ : ℝ} (hMa₁ : 0 < Ma₁) (hMa₂ : 0 < Ma₂)
    (hMp₁ : 0 < Mp₁) (hMp₂ : 0 < Mp₂)
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hbβ : ∀ x u, ‖β x u‖ ≤ D₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ D₂)
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop) :
    let U := angularCellTransform Q₁ ρ Ma₁ β A
    let V := angularCellTransform Q₂ ν Ma₂ γ B
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    ((sourceAngularH a v Ψ U V).toReal : ℂ) =
      angularCellContribution Q₁ Q₂ ρ ν A B n a v Ψ Ma₁ Ma₂ Mp₁ Mp₂ β γ G +
      angularCellContribution Q₁ Q₂ ρ ν A B n a v Ψ Ma₁ Ma₂ Mp₁ Mp₂ β γ (fun row col => ¬ G row col) := by
  let := sourceAngularShellMeasure_finite v Ψ hW hw (fun t ht => by
    by_contra hn
    have := (hs t hn).2
    linarith)
  let U := angularCellTransform Q₁ ρ Ma₁ β A
  let V := angularCellTransform Q₂ ν Ma₂ γ B
  have hu := angularCellTransform_measurable Q₁ ρ Ma₁ β hβ A
  have hv := angularCellTransform_measurable Q₂ ν Ma₂ γ hγ B
  have hbu := fun z : ℝ × UnitCircle =>
    sourceAngularTransform_global_bound ρ (Q₁.descendant A).carrier hMa₁ β hD₁ hbβ z.1 z.2
  have hbv := fun z : ℝ × UnitCircle =>
    sourceAngularTransform_global_bound ν (Q₂.descendant B).carrier hMa₂ γ hD₂ hbγ z.1 z.2
  have hh := sourceAngularH_kernel a v hΨ hpos hs hW hw U V hu hv
    (C := D₁*(ρ univ).toReal/Ma₁) (D := D₂*(ν univ).toReal/Ma₂) (by positivity) (by positivity) hbu hbv
  refine ⟨hh.1,hh.2.trans ?_⟩
  let C := sourceProductVertices Q₁ Q₂ ρ ν A B n
  let Uc := angularCellTransform Q₁ ρ Mp₁ β
  let Vc := angularCellTransform Q₂ ν Mp₂ γ
  have hsplit := angularRestrictedIntegral_complement a v Ψ C G Uc Vc
    (angularCellTransform_measurable Q₁ ρ Mp₁ β hβ)
    (angularCellTransform_measurable Q₂ ν Mp₂ γ hγ)
    (B := D₁*(ρ univ).toReal/Mp₁) (D := D₂*(ν univ).toReal/Mp₂) (by positivity) (by positivity)
    (fun P z => sourceAngularTransform_global_bound ρ _ hMp₁ β hD₁ hbβ z.1 z.2)
    (fun P z => sourceAngularTransform_global_bound ν _ hMp₂ γ hD₂ hbγ z.1 z.2)
  unfold angularCellContribution
  rw [← smul_add,hsplit,← angularKernelIntegral_smul]
  congr 1
  funext z
  exact angular_parent_occupied_partition Q₁ Q₂ hQ₁ hQ₂ A B ρ ν n Ma₁ Ma₂ Mp₁ Mp₂
    hMp₁.ne' hMp₂.ne' β γ hβ hγ D₁ D₂ hbβ hbγ z.1 z.2.1 z.2.2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularNearIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem angularNearIntegral_bound
    (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (p : ℕ) (C : Finset (CellPath × CellPath))
    (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (U V : CellPath → ℝ × UnitCircle → ℂ)
    (hU : ∀ P, Measurable (U P)) (hV : ∀ Q, Measurable (V Q))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbU : ∀ P z, ‖U P z‖ ≤ B) (hbV : ∀ Q z, ‖V Q z‖ ≤ D)
    (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ‖angularKernelIntegral p v Ψ (angularRestrictedKernel C (angularNear Q₁ Q₂ p) U V)‖ ≤
      3748096 * ∑ row ∈ C, (sourceAngularH p v Ψ (U row.1) (V row.2)).toReal := by
  let := sourceAngularShellMeasure_finite v Ψ hW hw (fun t ht => by
    by_contra hn
    have := (hs t hn).2
    linarith)
  have hz : ∀ t ≤ 0, Ψ t = 0 := by
    intro t ht
    by_contra hn
    have := (hs t hn).1
    linarith
  rw [angularKernelIntegral_original p v hΨ hpos hz _
    (angularRestrictedKernel_measurable C _ U V hU hV)
    (angularRestrictedKernel_bound C _ U V hB hD hbU hbV)]
  apply original_product_schur_integral C (fun row => U row.1) (fun row => V row.2)
    (fun row _ => hU row.1) (fun row _ => hV row.2) (fun _ => B) (fun _ => D)
    (fun _ _ => hB) (fun _ _ => hD) (fun row _ => hbU row.1) (fun row _ => hbV row.2)
    _ (by norm_num) _ p v hΨ hpos hs hW hw
  intro r u w
  exact angularNearSum_bound Q₁ Q₂ hQ₁ hQ₂ p C hC _ _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularNearProfile
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
theorem angular_near_profile_factor (N : ℕ) (hN : 0 < N)
    (m₁ m₂ : ℝ → ℝ) (a p lam : ℝ) :
    (2:ℝ)^(2*(p-a))*
      ((((2:ℝ)^N)^(-m₁ p)/((2:ℝ)^N)^(-m₁ a))^2*
       (((2:ℝ)^N)^(-m₂ p)/((2:ℝ)^N)^(-m₂ a))^2) *
      3748096 * (4096*((2:ℝ)^N)^(m₁ p-m₁ a+(m₂ p-m₂ a)+12*lam)) =
      15352201216*((2:ℝ)^N)^(-(m₁ p-p/N-(m₁ a-a/N))-(m₂ p-p/N-(m₂ a-a/N))+12*lam) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  rw [two_rpow_as_scale N hN]
  simp only [← Real.rpow_sub hR,pow_two]
  have he (x y z t : ℝ) : x*(y*y*(z*z))*3748096*(4096*t) = 15352201216*(x*y*y*z*z*t) := by ring
  rw [he]
  simp only [← Real.rpow_add hR]
  congr 2
  ring
theorem angular_near_profile_sum_bound {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞)
    (N : ℕ) (hN : 0 < N) (m₁ m₂ : ℝ → ℝ) (a p lam : ℝ)
    (hcard : (S.card:ℝ) ≤ 4096*((2:ℝ)^N)^(m₁ p-m₁ a+(m₂ p-m₂ a)+12*lam)) :
    (2:ℝ)^(2*(p-a))*
      ((((2:ℝ)^N)^(-m₁ p)/((2:ℝ)^N)^(-m₁ a))^2*
       (((2:ℝ)^N)^(-m₂ p)/((2:ℝ)^N)^(-m₂ a))^2) *
      (3748096 * ∑ i ∈ S, (E i).toReal) ≤
      15352201216*((2:ℝ)^N)^(-(m₁ p-p/N-(m₁ a-a/N))-(m₂ p-p/N-(m₂ a-a/N))+12*lam)*
        finiteEnergyMaximum S E := by
  have hh := (sum_energy_le_maximum S E).trans
    (mul_le_mul_of_nonneg_right hcard (finiteEnergyMaximum_nonneg S E))
  calc
    _ ≤ (2:ℝ)^(2*(p-a))*
      ((((2:ℝ)^N)^(-m₁ p)/((2:ℝ)^N)^(-m₁ a))^2*
       (((2:ℝ)^N)^(-m₂ p)/((2:ℝ)^N)^(-m₂ a))^2) *
      (3748096 * ((4096*((2:ℝ)^N)^(m₁ p-m₁ a+(m₂ p-m₂ a)+12*lam))*finiteEnergyMaximum S E)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← mul_assoc,angular_near_profile_factor N hN]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RegularizedAngularNear
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem regularized_angular_near_bound
    (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (N B₀ : ℕ) (hN : 0 < N) (δ lam : ℝ) (m₁ m₂ : ℝ → ℝ)
    (hd₁ : RegularizedProfileData Q₁ ρ N B₀ δ lam m₁)
    (hd₂ : RegularizedProfileData Q₂ ν N B₀ δ lam m₂)
    (A B : CellPath) (a n : ℕ) (hA : A.length = a) (hB : B.length = a) (hp : a+n ≤ N)
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hbβ : ∀ x u, ‖β x u‖ ≤ D₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ D₂)
    (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    let R := (2:ℝ)^N
    let Uc := angularCellTransform Q₁ ρ (R^(-m₁ (a+n))) β
    let Vc := angularCellTransform Q₂ ν (R^(-m₂ (a+n))) γ
    ‖angularCellContribution Q₁ Q₂ ρ ν A B n a v Ψ
        (R^(-m₁ a)) (R^(-m₂ a)) (R^(-m₁ (a+n))) (R^(-m₂ (a+n)))
        β γ (angularNear Q₁ Q₂ (a+n))‖ ≤
      15352201216*R^(-(m₁ (a+n)-((a:ℝ)+n)/N-(m₁ a-(a:ℝ)/N))
        -(m₂ (a+n)-((a:ℝ)+n)/N-(m₂ a-(a:ℝ)/N))+12*lam)*
      finiteEnergyMaximum (sourceProductVertices Q₁ Q₂ ρ ν A B n)
        (fun row => sourceAngularH (a+n) v Ψ (Uc row.1) (Vc row.2)) := by
  let C := sourceProductVertices Q₁ Q₂ ρ ν A B n
  let Uc := angularCellTransform Q₁ ρ (((2:ℝ)^N)^(-m₁ (a+n))) β
  let Vc := angularCellTransform Q₂ ν (((2:ℝ)^N)^(-m₂ (a+n))) γ
  have h1 : 0 < ((2:ℝ)^N)^(-m₁ (a+n)) := by positivity
  have h2 : 0 < ((2:ℝ)^N)^(-m₂ (a+n)) := by positivity
  have hh := angularNearIntegral_bound Q₁ Q₂ hQ₁ hQ₂ (a+n) C
    (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a n hA hB) Uc Vc
    (angularCellTransform_measurable Q₁ ρ _ β hβ)
    (angularCellTransform_measurable Q₂ ν _ γ hγ)
    (B := D₁*(ρ univ).toReal/((2:ℝ)^N)^(-m₁ (a+n)))
    (D := D₂*(ν univ).toReal/((2:ℝ)^N)^(-m₂ (a+n))) (by positivity) (by positivity)
    (fun P z => sourceAngularTransform_global_bound ρ _ h1 β hD₁ hbβ z.1 z.2)
    (fun P z => sourceAngularTransform_global_bound ν _ h2 γ hD₂ hbγ z.1 z.2)
    v hΨ hpos hs hW hw
  simp only [Nat.cast_add] at hh
  have hc := sourceProductVertices_profile_count Q₁ Q₂ hQ₁ hQ₂ ρ ν N B₀ δ lam m₁ m₂ hd₁ hd₂ A B a n hA hB hp
  have hm := angular_near_profile_sum_bound C
    (fun row => sourceAngularH (a+n) v Ψ (Uc row.1) (Vc row.2)) N hN m₁ m₂ a (a+n) lam hc
  dsimp only
  unfold angularCellContribution
  rw [angularKernelIntegral_outer a (a+n) v _ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  simpa only [Nat.cast_add,C,Uc,Vc] using hm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngularNear
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem actual_angular_near_fixed
    {ι : Fin 2 → Type} (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (K : ℕ) (hK : ∀ l, (∑ t ∈ S l, k l t) ≤ K)
    (Q : Fin 2 → DyadicSquare) (hQ : ∀ l, (Q l).side = 1)
    (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (N B₀ : ℕ) (hN : 0 < N)
    (δ lam sig : ℝ) (hd : ∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam (mass l))
    (J i : ℕ) (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (A B : CellPath) (a n : ℕ) (hA : A.length = a) (hB : B.length = a) (hp : a+n ≤ N)
    (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    let R := (2:ℝ)^N
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l (p : ℝ) => R^(-mass l p)
    let U := angularCellTransform (Q 0) (ρ 0) (M 0 a) (β 0) A
    let V := angularCellTransform (Q 1) (ρ 1) (M 1 a) (β 1) B
    let E := fun row : CellPath × CellPath => sourceAngularH (a+n) v Ψ
      (angularCellTransform (Q 0) (ρ 0) (M 0 (a+n)) (β 0) row.1)
      (angularCellTransform (Q 1) (ρ 1) (M 1 (a+n)) (β 1) row.2)
    let near := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B n a v Ψ
      (M 0 a) (M 1 a) (M 0 (a+n)) (M 1 (a+n)) (β 0) (β 1) (angularNear (Q 0) (Q 1) (a+n))
    let far := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B n a v Ψ
      (M 0 a) (M 1 a) (M 0 (a+n)) (M 1 (a+n)) (β 0) (β 1)
      (fun row col => ¬ angularNear (Q 0) (Q 1) (a+n) row col)
    sourceAngularH a v Ψ U V ≠ ⊤ ∧ (∀ row, E row ≠ ⊤) ∧
      ((sourceAngularH a v Ψ U V).toReal : ℂ) = near+far ∧
      ‖near‖ ≤ 15352201216*R^(
        -(mass 0 (a+n)-((a:ℝ)+n)/N-(mass 0 a-(a:ℝ)/N))
        -(mass 1 (a+n)-((a:ℝ)+n)/N-(mass 1 a-(a:ℝ)/N))+12*lam)*
        finiteEnergyMaximum (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) E := by
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  have hQpos (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  have hm (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l) (hh l)
  let D := symbolDerivativeConstant K^K
  have hD : 0 ≤ D := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have hb (l : Fin 2) (x : Plane) (u : UnitCircle) : ‖β l x u‖ ≤ D :=
    inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQpos l) (ρ l) (mass l) N lam sig J i (h l)
      K (hK l) x (hhb l x) u
  obtain ⟨W,hW,hw⟩ := continuous_supported_bump_bound hΨ.continuous hs
  have hw' := fun t => (le_abs_self (Ψ t)).trans (hw t)
  have hparent := angular_parent_near_far (Q 0) (Q 1) (hQpos 0) (hQpos 1) A B (ρ 0) (ρ 1)
    n a v hΨ.continuous.measurable hpos hs hW hw'
    (Ma₁ := ((2:ℝ)^N)^(-mass 0 a)) (Ma₂ := ((2:ℝ)^N)^(-mass 1 a))
    (Mp₁ := ((2:ℝ)^N)^(-mass 0 (a+n))) (Mp₂ := ((2:ℝ)^N)^(-mass 1 (a+n)))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (β 0) (β 1) (hm 0) (hm 1) hD hD (hb 0) (hb 1) (angularNear (Q 0) (Q 1) (a+n))
  have hnear := regularized_angular_near_bound (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1)
    N B₀ hN δ lam (mass 0) (mass 1) (hd 0) (hd 1) A B a n hA hB hp
    (β 0) (β 1) (hm 0) (hm 1) hD hD (hb 0) (hb 1) v hΨ.continuous.measurable hpos hs hW hw'
  dsimp only
  refine ⟨hparent.1,?_,hparent.2,hnear⟩
  intro row
  exact inherited_product_energy_finite S d k K hK Q hQpos ρ mass N lam sig J i h hh hhb
    ((Q 0).descendant row.1).carrier ((Q 1).descendant row.2).carrier (a+n) v
    (by positivity) (by positivity) hΨ hpos hs
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngularNearDropping
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem actual_angular_near_dropped
    {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)] (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (K : ℕ) (hK : ∀ l, (∑ t ∈ S l, k l t) ≤ K)
    (Q : Fin 2 → DyadicSquare) (hQ : ∀ l, (Q l).side = 1)
    (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (N B₀ : ℕ) (hN : 0 < N)
    (δ lam sig : ℝ) (hd : ∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam (mass l))
    (J i : ℕ) (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (A B : CellPath) (a n : ℕ) (hA : A.length = a) (hB : B.length = a) (hp : a+n ≤ N)
    (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    let R := (2:ℝ)^N
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l (p : ℝ) => R^(-mass l p)
    let U := angularCellTransform (Q 0) (ρ 0) (M 0 a) (β 0) A
    let V := angularCellTransform (Q 1) (ρ 1) (M 1 a) (β 1) B
    let E := fun row : CellPath × CellPath => sourceAngularH (a+n) v Ψ
      (angularCellTransform (Q 0) (ρ 0) (M 0 (a+n)) (β 0) row.1)
      (angularCellTransform (Q 1) (ρ 1) (M 1 (a+n)) (β 1) row.2)
    let F := remainingAngularEnergy S d k Q ρ mass N lam sig J i h
      (M 0 (a+n)) (M 1 (a+n)) (a+n) v Ψ
    let near := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B n a v Ψ
      (M 0 a) (M 1 a) (M 0 (a+n)) (M 1 (a+n)) (β 0) (β 1) (angularNear (Q 0) (Q 1) (a+n))
    let far := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B n a v Ψ
      (M 0 a) (M 1 a) (M 0 (a+n)) (M 1 (a+n)) (β 0) (β 1)
      (fun row col => ¬ angularNear (Q 0) (Q 1) (a+n) row col)
    sourceAngularH a v Ψ U V ≠ ⊤ ∧ (∀ row, E row ≠ ⊤) ∧ (∀ row, F row ≠ ⊤) ∧
      ((sourceAngularH a v Ψ U V).toReal : ℂ) = near+far ∧
      ‖near‖ ≤ 15352201216*(symbolDerivativeConstant K^K)^4*R^(
        -(mass 0 (a+n)-((a:ℝ)+n)/N-(mass 0 a-(a:ℝ)/N))
        -(mass 1 (a+n)-((a:ℝ)+n)/N-(mass 1 a-(a:ℝ)/N))+12*lam)*
        finiteEnergyMaximum (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) F := by
  classical
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  have hQpos (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  have hk := actual_angular_near_fixed S d k K hK Q hQ ρ mass N B₀ hN δ lam sig hd
    J i h hh hhb A B a n hA hB hp v hΨ hpos hs
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  let M := fun l (p : ℝ) => ((2:ℝ)^N)^(-mass l p)
  let E := fun row : CellPath × CellPath => sourceAngularH (a+n) v Ψ
    (angularCellTransform (Q 0) (ρ 0) (M 0 (a+n)) (β 0) row.1)
    (angularCellTransform (Q 1) (ρ 1) (M 1 (a+n)) (β 1) row.2)
  let F := remainingAngularEnergy S d k Q ρ mass N lam sig J i h
    (M 0 (a+n)) (M 1 (a+n)) (a+n) v Ψ
  have hdrop (row : CellPath × CellPath) : F row ≠ ⊤ ∧
      (E row).toReal ≤ (symbolDerivativeConstant K^K)^4*(F row).toReal :=
    inherited_product_energy_drop_real S d k K hK Q hQpos ρ mass N lam sig J i h hh hhb row
      (a+n) v (by dsimp [M]; positivity) (by dsimp [M]; positivity) hΨ hpos hs
  have hmax := finiteEnergyMaximum_le_mul (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n)
    E F (by positivity : 0 ≤ (symbolDerivativeConstant K^K)^4) (fun row _ => (hdrop row).2)
  dsimp only at hk ⊢
  refine ⟨hk.1,hk.2.1,(fun row => (hdrop row).1),hk.2.2.1,hk.2.2.2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngularEquation23
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_angular_near_equation23 (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (_hK : ∀ l, (∑ t ∈ S l, k l t) ≤ K)
    (Q : Fin 2 → DyadicSquare) (_hQ : ∀ l, (Q l).side = 1)
    (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B₀ : ℕ)
    (δ lam sig : ℝ) (_hd : ∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam (mass l))
    (J i : ℕ) (h : Fin 2 → Plane → ℂ) (_hh : ∀ l, Measurable (h l)) (_hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (A B : CellPath) (a n : ℕ) (_hA : A.length = a) (_hB : B.length = a) (_hp : a+n ≤ N)
    (v : ℝ) {Ψ : ℝ → ℝ} (_hΨ : ContDiff ℝ ∞ Ψ) (_hpos : ∀ t, 0 ≤ Ψ t)
    (_hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4),
    let R := (2:ℝ)^N
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l (p : ℝ) => R^(-mass l p)
    let U := angularCellTransform (Q 0) (ρ 0) (M 0 a) (β 0) A
    let V := angularCellTransform (Q 1) (ρ 1) (M 1 a) (β 1) B
    let E := fun row : CellPath × CellPath => sourceAngularH (a+n) v Ψ
      (angularCellTransform (Q 0) (ρ 0) (M 0 (a+n)) (β 0) row.1)
      (angularCellTransform (Q 1) (ρ 1) (M 1 (a+n)) (β 1) row.2)
    let F := remainingAngularEnergy S d k Q ρ mass N lam sig J i h
      (M 0 (a+n)) (M 1 (a+n)) (a+n) v Ψ
    let near := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B n a v Ψ
      (M 0 a) (M 1 a) (M 0 (a+n)) (M 1 (a+n)) (β 0) (β 1) (angularNear (Q 0) (Q 1) (a+n))
    let far := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B n a v Ψ
      (M 0 a) (M 1 a) (M 0 (a+n)) (M 1 (a+n)) (β 0) (β 1)
      (fun row col => ¬ angularNear (Q 0) (Q 1) (a+n) row col)
    sourceAngularH a v Ψ U V ≠ ⊤ ∧ (∀ row, E row ≠ ⊤) ∧ (∀ row, F row ≠ ⊤) ∧
      ((sourceAngularH a v Ψ U V).toReal : ℂ) = near+far ∧
      ‖near‖ ≤ R^(
        -(mass 0 (a+n)-((a:ℝ)+n)/N-(mass 0 a-(a:ℝ)/N))
        -(mass 1 (a+n)-((a:ℝ)+n)/N-(mass 1 a-(a:ℝ)/N))+12*lam+η)*
        finiteEnergyMaximum (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) F := by
  obtain ⟨N₁,habs⟩ := fixed_constant_absorbed hη (15352201216*(symbolDerivativeConstant K^K)^4)
  refine ⟨max 1 N₁,?_⟩
  intro N hN ι inst S d k hK Q hQ ρ mass B₀ δ lam sig hd J i h hh hhb A B a n hA hB hp v Ψ hΨ hpos hs
  have hNpos : 0 < N := lt_of_lt_of_le (by omega : 0 < max 1 N₁) hN
  have hk := actual_angular_near_dropped S d k K hK Q hQ ρ mass N B₀ hNpos δ lam sig hd
    J i h hh hhb A B a n hA hB hp v hΨ hpos hs
  have hc := habs N ((le_max_right _ _).trans hN)
  dsimp only at hk ⊢
  refine ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (finiteEnergyMaximum_nonneg _ _)
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
  rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CommonProfileAngularNear
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_common_profile_angular_near_equation23 (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (_hK : ∀ l, (∑ t ∈ S l, k l t) ≤ K)
    (Q : Fin 2 → DyadicSquare) (_hQ : ∀ l, (Q l).side = 1)
    (ρ : Fin 2 → Measure Plane) (mass : ℝ → ℝ) (B₀ : ℕ)
    (δ lam sig : ℝ) (_hd : ∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam mass)
    (J i : ℕ) (h : Fin 2 → Plane → ℂ) (_hh : ∀ l, Measurable (h l)) (_hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (A B : CellPath) (a n : ℕ) (_hA : A.length = a) (_hB : B.length = a) (_hp : a+n ≤ N)
    (v : ℝ) {Ψ : ℝ → ℝ} (_hΨ : ContDiff ℝ ∞ Ψ) (_hpos : ∀ t, 0 ≤ Ψ t)
    (_hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4),
    let R := (2:ℝ)^N
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) mass N lam sig J i (h l)
    let M := fun (_l : Fin 2) (p : ℝ) => R^(-mass p)
    let U := angularCellTransform (Q 0) (ρ 0) (M 0 a) (β 0) A
    let V := angularCellTransform (Q 1) (ρ 1) (M 1 a) (β 1) B
    let E := fun row : CellPath × CellPath => sourceAngularH (a+n) v Ψ
      (angularCellTransform (Q 0) (ρ 0) (M 0 (a+n)) (β 0) row.1)
      (angularCellTransform (Q 1) (ρ 1) (M 1 (a+n)) (β 1) row.2)
    let F := remainingAngularEnergy S d k Q ρ (fun _ => mass) N lam sig J i h
      (M 0 (a+n)) (M 1 (a+n)) (a+n) v Ψ
    let near := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B n a v Ψ
      (M 0 a) (M 1 a) (M 0 (a+n)) (M 1 (a+n)) (β 0) (β 1) (angularNear (Q 0) (Q 1) (a+n))
    let far := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B n a v Ψ
      (M 0 a) (M 1 a) (M 0 (a+n)) (M 1 (a+n)) (β 0) (β 1)
      (fun row col => ¬ angularNear (Q 0) (Q 1) (a+n) row col)
    sourceAngularH a v Ψ U V ≠ ⊤ ∧ (∀ row, E row ≠ ⊤) ∧ (∀ row, F row ≠ ⊤) ∧
      ((sourceAngularH a v Ψ U V).toReal : ℂ) = near+far ∧
      ‖near‖ ≤ R^(
        -2*(mass (a+n)-((a:ℝ)+n)/N-(mass a-(a:ℝ)/N))+12*lam+η)*
        finiteEnergyMaximum (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) F := by
  obtain ⟨N₀,hmain⟩ := uniform_actual_angular_near_equation23 K hη
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k hK Q hQ ρ mass B₀ δ lam sig hd J i h hh hhb A B a n hA hB hp v Ψ hΨ hpos hs
  have he := hmain N hN S d k hK Q hQ ρ (fun _ => mass) B₀ δ lam sig hd J i h hh hhb
    A B a n hA hB hp v hΨ hpos hs
  dsimp only at he ⊢
  have hx (x : ℝ) : -x-x = -2*x := by ring
  simpa only [hx] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularFourSpatialIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceGraphFourTransform_original_spatial
    (ρ : Fin 4 → Measure Plane) [∀ i, IsFiniteMeasure (ρ i)]
    (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2))
    (hW : Measurable W) (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i) (hw : ∀ p, ‖W p‖ ≤ 1)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • sourceGraphFourTransform ρ X M b W r u v
      ∂sourceArcLength ∂sourceArcLength) =
      ((M 0*M 1)*(M 2*M 3))⁻¹ •
        (∫ x, R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • graphFourKernel b W x r u v
          ∂sourceArcLength ∂sourceArcLength)
          ∂Measure.pi (fun i => (ρ i).restrict (X i))) := by
  let μ := Measure.pi (fun i => (ρ i).restrict (X i))
  let c := ((M 0*M 1)*(M 2*M 3))⁻¹
  have he (r : ℝ) (u v : UnitCircle) :
      Ψ (r/R) • sourceGraphFourTransform ρ X M b W r u v =
        c • (∫ x, graphOriginalKernel b W Ψ R (r,(u,v)) x ∂μ) := by
    rw [sourceGraphFourTransform_endpoint_integral]
    change Ψ (r/R) • (c • (∫ x, graphFourKernel b W x r u v ∂μ)) = _
    rw [smul_comm]
    congr 1
    exact (integral_smul _ _).symm
  simp_rw [he, integral_smul]
  rw [smul_comm (R⁻¹) c]
  congr 1
  rw [graphOriginalKernel_spatial_swap μ b W hb hW B hB hbound hw hΨ hsupp hC hc hR]
  simp only [graphOriginalKernel, integral_smul, μ]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularCellSpatialIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def angularCellSpatialIntegral (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (row col : CellPath × CellPath) (v : ℝ) (Ψ : ℝ → ℝ) : ℂ :=
  ∫ x, ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
    graphFourKernel ![β,β,γ,γ] (fun _ => 1) x r u w
      ∂sourceArcLength ∂sourceArcLength)
    ∂Measure.pi (fun i => (![ρ,ρ,ν,ν] i).restrict
      (![ (Q₁.descendant row.1).carrier, (Q₁.descendant col.1).carrier,
          (Q₂.descendant row.2).carrier, (Q₂.descendant col.2).carrier] i))
theorem angular_pair_spatial_integral (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hbβ : ∀ x u, ‖β x u‖ ≤ D₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ D₂)
    (row col : CellPath × CellPath) (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    angularKernelIntegral a v Ψ (fun z => angularPairTerm
      (fun P => angularCellTransform Q₁ ρ M₁ β P (z.1,z.2.1))
      (fun Q => angularCellTransform Q₂ ν M₂ γ Q (z.1,z.2.2)) row col) =
      ((2:ℝ)^(2*(v-a))) • ((M₁^2*M₂^2)⁻¹ •
        angularCellSpatialIntegral Q₁ Q₂ ρ ν β γ row col v Ψ) := by
  let := sourceAngularShellMeasure_finite v Ψ hW hw (fun t ht => by
    by_contra hn
    have := (hs t hn).2
    linarith)
  have hz : ∀ t ≤ 0, Ψ t = 0 := by
    intro t ht
    by_contra hn
    have := (hs t hn).1
    linarith
  let U := angularCellTransform Q₁ ρ M₁ β
  let V := angularCellTransform Q₂ ν M₂ γ
  have hu := angularCellTransform_measurable Q₁ ρ M₁ β hβ
  have hv := angularCellTransform_measurable Q₂ ν M₂ γ hγ
  have hm : Measurable (fun z : ℝ × (UnitCircle × UnitCircle) =>
      angularPairTerm (fun P => U P (z.1,z.2.1)) (fun Q => V Q (z.1,z.2.2)) row col) := by
    unfold angularPairTerm
    fun_prop
  have hb : ∀ z : ℝ × (UnitCircle × UnitCircle),
      ‖angularPairTerm (fun P => U P (z.1,z.2.1)) (fun Q => V Q (z.1,z.2.2)) row col‖ ≤
        (D₁*(ρ univ).toReal/M₁)^2*(D₂*(ν univ).toReal/M₂)^2 := by
    intro z
    simp only [angularPairTerm,norm_mul,Complex.norm_conj,pow_two]
    apply mul_le_mul
      (mul_le_mul (sourceAngularTransform_global_bound ρ _ hM₁ β hD₁ hbβ _ _)
        (sourceAngularTransform_global_bound ρ _ hM₁ β hD₁ hbβ _ _) (norm_nonneg _) (by positivity))
      (mul_le_mul (sourceAngularTransform_global_bound ν _ hM₂ γ hD₂ hbγ _ _)
        (sourceAngularTransform_global_bound ν _ hM₂ γ hD₂ hbγ _ _) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
  rw [angularKernelIntegral_original a v hΨ hpos hz _ hm hb]
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let bs : Fin 4 → Plane → UnitCircle → ℂ := ![β,β,γ,γ]
  let Ds : Fin 4 → ℝ := ![D₁,D₁,D₂,D₂]
  let X : Fin 4 → Set Plane := ![(Q₁.descendant row.1).carrier, (Q₁.descendant col.1).carrier,
    (Q₂.descendant row.2).carrier, (Q₂.descendant col.2).carrier]
  let : ∀ index, IsFiniteMeasure (ρs index) := by
    intro index
    fin_cases index <;> dsimp [ρs] <;> infer_instance
  have he := sourceGraphFourTransform_original_spatial ρs X ![M₁,M₁,M₂,M₂] bs (fun _ => 1)
    (by intro l; fin_cases l <;> assumption) measurable_const Ds
    (by intro l; fin_cases l <;> assumption)
    (by intro l; fin_cases l <;> assumption) (by intro p; simp)
    hΨ hs hW (fun t => by rw [abs_of_nonneg (hpos t)]; exact hw t)
    (by positivity : (0:ℝ) < (2:ℝ)^v)
  congr 1
  simpa only [sourceGraphFourTransform,angularPairTerm,angularCellTransform,
    angularCellSpatialIntegral,ρs,bs,Ds,X,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
    one_mul,pow_two,U,V,angularCellTransform] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularRestrictedIntegralSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
open scoped Classical
theorem angularRestrictedIntegral_sum (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (sourceAngularShellMeasure v Ψ)]
    (C : Finset (CellPath × CellPath))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (U V : CellPath → ℝ × UnitCircle → ℂ)
    (hU : ∀ P, Measurable (U P)) (hV : ∀ Q, Measurable (V Q))
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbU : ∀ P z, ‖U P z‖ ≤ B) (hbV : ∀ Q z, ‖V Q z‖ ≤ D) :
    angularKernelIntegral a v Ψ (angularRestrictedKernel C G U V) =
      ∑ row ∈ C, ∑ col ∈ C, if G row col then
        angularKernelIntegral a v Ψ (fun z => angularPairTerm
          (fun P => U P (z.1,z.2.1)) (fun Q => V Q (z.1,z.2.2)) row col) else 0 := by
  let F := fun (row col : CellPath × CellPath) (z : ℝ × (UnitCircle × UnitCircle)) =>
    if G row col then angularPairTerm
      (fun P => U P (z.1,z.2.1)) (fun Q => V Q (z.1,z.2.2)) row col else 0
  have hi (row col : CellPath × CellPath) : Integrable (F row col)
      ((sourceAngularShellMeasure v Ψ).prod (sourceArcLength.prod sourceArcLength)) := by
    by_cases hg : G row col
    · have hm : Measurable (F row col) := by dsimp [F]; simp only [hg,↓reduceIte,angularPairTerm]; fun_prop
      apply Integrable.of_bound hm.aestronglyMeasurable (B^2*D^2)
      apply Filter.Eventually.of_forall
      intro z
      dsimp [F]
      simp only [hg,↓reduceIte,angularPairTerm,norm_mul,Complex.norm_conj,pow_two]
      exact mul_le_mul
        (mul_le_mul (hbU row.1 _) (hbU col.1 _) (norm_nonneg _) hB)
        (mul_le_mul (hbV row.2 _) (hbV col.2 _) (norm_nonneg _) hD)
        (by positivity) (by positivity)
    · simp only [F,hg,↓reduceIte]
      exact integrable_zero _ _ _
  change ((2:ℝ)^(2*(v-a))) • (∫ z, ∑ row ∈ C, ∑ col ∈ C, F row col z ∂_) = _
  rw [integral_finsetSum C (fun row _ => integrable_finsetSum C (fun col _ => hi row col))]
  simp_rw [integral_finsetSum C (fun col _ => hi _ col),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  by_cases hg : G row col <;> simp [F,hg,angularKernelIntegral]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularFarSpatialSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
theorem angular_contribution_spatial_sum (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (n : ℕ) (a v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    (Ma₁ Ma₂ : ℝ) {Mp₁ Mp₂ : ℝ} (hMp₁ : 0 < Mp₁) (hMp₂ : 0 < Mp₂)
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hbβ : ∀ x u, ‖β x u‖ ≤ D₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ D₂)
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop) :
    angularCellContribution Q₁ Q₂ ρ ν A B n a v Ψ Ma₁ Ma₂ Mp₁ Mp₂ β γ G =
      (((2:ℝ)^(2*(v-a)))/(Ma₁^2*Ma₂^2)) •
        ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
          ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
            if G row col then angularCellSpatialIntegral Q₁ Q₂ ρ ν β γ row col v Ψ else 0 := by
  let := sourceAngularShellMeasure_finite v Ψ hW hw (fun t ht => by
    by_contra hn
    have := (hs t hn).2
    linarith)
  unfold angularCellContribution
  rw [angularRestrictedIntegral_sum a v Ψ _ G _ _
    (angularCellTransform_measurable Q₁ ρ Mp₁ β hβ)
    (angularCellTransform_measurable Q₂ ν Mp₂ γ hγ)
    (B := D₁*(ρ univ).toReal/Mp₁) (D := D₂*(ν univ).toReal/Mp₂) (by positivity) (by positivity)
    (fun P z => sourceAngularTransform_global_bound ρ _ hMp₁ β hD₁ hbβ z.1 z.2)
    (fun P z => sourceAngularTransform_global_bound ν _ hMp₂ γ hD₂ hbγ z.1 z.2)]
  simp_rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro col _
  by_cases hg : G row col
  · simp only [hg,↓reduceIte]
    rw [angular_pair_spatial_integral Q₁ Q₂ ρ ν hMp₁ hMp₂ β γ hβ hγ hD₁ hD₂ hbβ hbγ
      row col a v hΨ hpos hs hW hw,smul_smul,smul_smul]
    congr 1
    simp only [mul_inv_rev,pow_two,div_eq_mul_inv]
    field_simp
  · simp [hg]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularLengthPartition
section
namespace OAI
namespace PlanarFalconer
open Set
public def angularLengthLeft : Set (Fin 4 → Plane) :=
  {x | 2*dist (x 2) (x 3) < dist (x 0) (x 1)}
public def angularLengthRight : Set (Fin 4 → Plane) :=
  {x | 2*dist (x 0) (x 1) < dist (x 2) (x 3)}
public def angularLengthComparable : Set (Fin 4 → Plane) :=
  {x | dist (x 0) (x 1) ≤ 2*dist (x 2) (x 3) ∧
    dist (x 2) (x 3) ≤ 2*dist (x 0) (x 1)}
public noncomputable def angularLengthShell (b : ℕ) : Set (Fin 4 → Plane) :=
  angularLengthComparable ∩ {x |
    512*(2:ℝ)^(-(b:ℝ)) < max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ∧
    max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 1024*(2:ℝ)^(-(b:ℝ))}
theorem measurable_angularLengthLeft : MeasurableSet angularLengthLeft := by
  unfold angularLengthLeft
  exact measurableSet_lt (by fun_prop) (by fun_prop)
theorem measurable_angularLengthRight : MeasurableSet angularLengthRight := by
  unfold angularLengthRight
  exact measurableSet_lt (by fun_prop) (by fun_prop)
theorem measurable_angularLengthComparable : MeasurableSet angularLengthComparable := by
  change MeasurableSet ({x : Fin 4 → Plane | dist (x 0) (x 1) ≤ 2*dist (x 2) (x 3)} ∩
    {x | dist (x 2) (x 3) ≤ 2*dist (x 0) (x 1)})
  apply MeasurableSet.inter <;> exact measurableSet_le (by fun_prop) (by fun_prop)
theorem measurable_angularLengthShell (b : ℕ) : MeasurableSet (angularLengthShell b) := by
  apply measurable_angularLengthComparable.inter
  change MeasurableSet ({x : Fin 4 → Plane |
    512*(2:ℝ)^(-(b:ℝ)) < max (dist (x 0) (x 1)) (dist (x 2) (x 3))} ∩
    {x | max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 1024*(2:ℝ)^(-(b:ℝ))})
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_le (by fun_prop) measurable_const
theorem angular_length_trichotomy (x : Fin 4 → Plane) :
    x ∈ angularLengthLeft ∨ x ∈ angularLengthRight ∨ x ∈ angularLengthComparable := by
  by_cases h1 : x ∈ angularLengthLeft
  · exact Or.inl h1
  by_cases h2 : x ∈ angularLengthRight
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr ⟨le_of_not_gt h1,le_of_not_gt h2⟩)
theorem angular_length_left_comparable_disjoint :
    Disjoint angularLengthLeft angularLengthComparable := by
  exact Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2.1 h1)
theorem angular_length_right_comparable_disjoint :
    Disjoint angularLengthRight angularLengthComparable := by
  exact Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2.2 h1)
theorem angularLengthShell_lengths (b : ℕ) {x : Fin 4 → Plane} (hx : x ∈ angularLengthShell b) :
    (256*(2:ℝ)^(-(b:ℝ)) < dist (x 0) (x 1) ∧
      dist (x 0) (x 1) ≤ 1024*(2:ℝ)^(-(b:ℝ))) ∧
    (256*(2:ℝ)^(-(b:ℝ)) < dist (x 2) (x 3) ∧
      dist (x 2) (x 3) ≤ 1024*(2:ℝ)^(-(b:ℝ))) := by
  have hc₁ : max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 2*dist (x 0) (x 1) :=
    max_le (by linarith [dist_nonneg (x := x 0) (y := x 1)]) hx.1.2
  have hc₂ : max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 2*dist (x 2) (x 3) :=
    max_le hx.1.1 (by linarith [dist_nonneg (x := x 2) (y := x 3)])
  exact ⟨⟨by linarith [hx.2.1],(le_max_left _ _).trans hx.2.2⟩,
    ⟨by linarith [hx.2.1],(le_max_right _ _).trans hx.2.2⟩⟩
theorem angularLengthShell_disjoint : Pairwise fun b c =>
    Disjoint (angularLengthShell b) (angularLengthShell c) := by
  have horder (b c : ℕ) (hbc : b < c) :
      1024*(2:ℝ)^(-(c:ℝ)) ≤ 512*(2:ℝ)^(-(b:ℝ)) := by
    have he : (10:ℝ)-(c:ℝ) ≤ 9-(b:ℝ) := by
      have hh : (b:ℝ)+1 ≤ (c:ℝ) := by exact_mod_cast hbc
      linarith
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
    rw [sub_eq_add_neg,sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_add (by norm_num : (0:ℝ) < 2)] at hh
    norm_num at hh
    simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] using hh
  intro b c hbc
  apply Set.disjoint_left.mpr
  intro x hb hc
  rcases lt_or_gt_of_ne hbc with h | h
  · exact not_lt_of_ge (hc.2.2.trans (horder b c h)) hb.2.1
  · exact not_lt_of_ge (hb.2.2.trans (horder c b h)) hc.2.1
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.AngularLengthShellCover
section
namespace OAI
namespace PlanarFalconer
open Set Metric
theorem angularLengthShell_cover {x : Fin 4 → Plane} {a h : ℕ}
    (hc : x ∈ angularLengthComparable)
    (hupper : max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 2*(2:ℝ)^(-(a:ℝ)))
    (hfar : 16*(2:ℝ)^(-(h:ℝ)) < max (dist (x 0) (x 1)) (dist (x 2) (x 3))) :
    ∃ b ∈ Finset.Icc (a+9) (h+5), x ∈ angularLengthShell b := by
  let d := max (dist (x 0) (x 1)) (dist (x 2) (x 3))
  have hd : 0 < d := (by positivity : 0 < 16*(2:ℝ)^(-(h:ℝ))).trans hfar
  obtain ⟨n,hnlo,hnhi⟩ := exists_displacement_depth hd
  have hpow (k : ℝ) : (2:ℝ)^(k-(n:ℝ)-10) = (2:ℝ)^k*(2:ℝ)^(-((n:ℝ)+10)) := by
    rw [show k-(n:ℝ)-10 = k+(-((n:ℝ)+10)) by ring,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have haexp : (2:ℝ)^(-(n:ℝ)-1) < (2:ℝ)^(1-(a:ℝ)) := by
    have he : (2:ℝ)^(1-(a:ℝ)) = 2*(2:ℝ)^(-(a:ℝ)) := by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    rw [he]
    exact hnlo.trans_le hupper
  have hhexp : (2:ℝ)^(4-(h:ℝ)) < (2:ℝ)^(-(n:ℝ)) := by
    have he : (2:ℝ)^(4-(h:ℝ)) = 16*(2:ℝ)^(-(h:ℝ)) := by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [he]
    exact hfar.trans_le hnhi
  have haR := (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp haexp
  have hhR := (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hhexp
  have haZ : (a:ℤ)-2 < n := by exact_mod_cast (show (a:ℝ)-2 < (n:ℝ) by linarith)
  have hhZ : n < (h:ℤ)-4 := by exact_mod_cast (show (n:ℝ) < (h:ℝ)-4 by linarith)
  have hb0 : 0 ≤ n+10 := by omega
  let b := (n+10).toNat
  have hbZ : (b:ℤ) = n+10 := Int.toNat_of_nonneg hb0
  have hbR : (b:ℝ) = (n:ℝ)+10 := by exact_mod_cast hbZ
  refine ⟨b,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hc,?_,?_⟩
  · have he : (2:ℝ)^(-(n:ℝ)-1) = 512*(2:ℝ)^(-(b:ℝ)) := by
      rw [hbR,show -(n:ℝ)-1 = 9-(n:ℝ)-10 by ring,hpow]
      norm_num
    rw [← he]
    exact hnlo
  · have he : (2:ℝ)^(-(n:ℝ)) = 1024*(2:ℝ)^(-(b:ℝ)) := by
      rw [hbR,show -(n:ℝ) = 10-(n:ℝ)-10 by ring,hpow]
      norm_num
    rw [← he]
    exact hnhi
theorem parent_cell_displacement_bound (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1) (a : ℕ) (A B : CellPath)
    (hA : A.length = a) (hB : B.length = a) (x : Fin 4 → Plane)
    (hx₀ : x 0 ∈ (Q₁.descendant A).carrier) (hx₁ : x 1 ∈ (Q₁.descendant A).carrier)
    (hx₂ : x 2 ∈ (Q₂.descendant B).carrier) (hx₃ : x 3 ∈ (Q₂.descendant B).carrier) :
    max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 2*(2:ℝ)^(-(a:ℝ)) := by
  have h1 := (Q₁.descendant A).dist_le
    (Q₁.descendant_side_pos (by rw [hQ₁]; norm_num) A).le hx₀ hx₁
  have h2 := (Q₂.descendant B).dist_le
    (Q₂.descendant_side_pos (by rw [hQ₂]; norm_num) B).le hx₂ hx₃
  rw [Q₁.descendant_side,hA,hQ₁] at h1
  rw [Q₂.descendant_side,hB,hQ₂] at h2
  simp only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,
    one_div] at *
  exact max_le h1 h2
theorem angular_far_max_displacement (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1) (h : ℕ) (row col : CellPath × CellPath)
    (hr : row ∈ (dyadicPaths h) ×ˢ (dyadicPaths h))
    (hc : col ∈ (dyadicPaths h) ×ˢ (dyadicPaths h))
    (hfar : ¬ angularNear Q₁ Q₂ h row col) (x : Fin 4 → Plane)
    (hx₀ : x 0 ∈ (Q₁.descendant row.1).carrier) (hx₁ : x 1 ∈ (Q₁.descendant col.1).carrier)
    (hx₂ : x 2 ∈ (Q₂.descendant row.2).carrier) (hx₃ : x 3 ∈ (Q₂.descendant col.2).carrier) :
    16*(2:ℝ)^(-(h:ℝ)) < max (dist (x 0) (x 1)) (dist (x 2) (x 3)) := by
  have hh := angular_far_displacement Q₁ Q₂ hQ₁ hQ₂ h row col hr hc hfar
    (x 0) (x 1) (x 2) (x 3) hx₀ hx₁ hx₂ hx₃
  simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,
    ← div_eq_mul_inv,lt_max_iff] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularLengthIntegralPartition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem angular_comparable_shell_union (S : Set (Fin 4 → Plane)) (a h : ℕ)
    (hu : ∀ x ∈ S, max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 2*(2:ℝ)^(-(a:ℝ)))
    (hf : ∀ x ∈ S, 16*(2:ℝ)^(-(h:ℝ)) < max (dist (x 0) (x 1)) (dist (x 2) (x 3))) :
    S ∩ angularLengthComparable = ⋃ b ∈ Finset.Icc (a+9) (h+5), S ∩ angularLengthShell b := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,hs⟩ := angularLengthShell_cover hx.2 (hu x hx.1) (hf x hx.1)
    exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,hx.1,hs⟩⟩
  · intro hx
    obtain ⟨b,hx⟩ := mem_iUnion.mp hx
    obtain ⟨_,hx⟩ := mem_iUnion.mp hx
    exact ⟨hx.1,hx.2.1⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularPairCircleIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def angularPairCircleIntegral (β : Plane → UnitCircle → ℂ)
    (x y : Plane) (r : ℝ) : ℂ :=
  ∫ u, sourcePlaneWave r u (x-y) * (β x u*conj (β y u)) ∂sourceArcLength
 theorem angular_four_kernel_pair_integral (β γ : Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (r : ℝ) :
    (∫ u, ∫ w, graphFourKernel ![β,β,γ,γ] (fun _ => 1) x r u w
      ∂sourceArcLength ∂sourceArcLength) =
      angularPairCircleIntegral β (x 0) (x 1) r * angularPairCircleIntegral γ (x 2) (x 3) r := by
  have he (u w : UnitCircle) : graphFourKernel ![β,β,γ,γ] (fun _ => 1) x r u w =
      (sourcePlaneWave r u (x 0-x 1)*(β (x 0) u*conj (β (x 1) u))) *
      (sourcePlaneWave r w (x 2-x 3)*(γ (x 2) w*conj (γ (x 3) w))) := by
    simp only [graphFourKernel,graphFourAmplitude,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    ring
  simp_rw [he,integral_const_mul,integral_mul_const]
  rfl
 theorem angularCellSpatialIntegral_pair (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (row col : CellPath × CellPath) (v : ℝ) (Ψ : ℝ → ℝ) :
    angularCellSpatialIntegral Q₁ Q₂ ρ ν β γ row col v Ψ =
      ∫ x, ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
        (angularPairCircleIntegral β (x 0) (x 1) r * angularPairCircleIntegral γ (x 2) (x 3) r))
      ∂Measure.pi (fun i => (![ρ,ρ,ν,ν] i).restrict
        (![ (Q₁.descendant row.1).carrier, (Q₁.descendant col.1).carrier,
            (Q₂.descendant row.2).carrier, (Q₂.descendant col.2).carrier] i)) := by
  simp only [angularCellSpatialIntegral,integral_smul,angular_four_kernel_pair_integral]
 theorem angularPairCircleIntegral_cosine (β : Plane → UnitCircle → ℂ)
    (hβ : ∀ x, Continuous (β x)) (x y : Plane) (r θ₀ : ℝ)
    (hangle : x-y = ‖x-y‖ • sourceDirection θ₀) :
    angularPairCircleIntegral β x y r =
      ∫ θ in (-Real.pi)..Real.pi, cosineOscillator (r*‖x-y‖) (θ-θ₀) *
        (β x (sourceUnitDirection θ)*conj (β y (sourceUnitDirection θ))) := by
  have hm : Measurable (fun u => sourcePlaneWave r u (x-y)*(β x u*conj (β y u))) := by
    apply Measurable.mul
    · exact ((sourcePlaneWave_continuous (x-y)).comp (continuous_const.prodMk continuous_id)).measurable
    · exact (hβ x).measurable.mul (Complex.continuous_conj.measurable.comp (hβ y).measurable)
  rw [angularPairCircleIntegral,sourceArcLength_integral_period hm.aestronglyMeasurable]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  congr 1
  have he : inner ℝ (sourceDirection θ) (x-y) = ‖x-y‖*Real.cos (θ-θ₀) := by
    calc
      _ = inner ℝ (sourceDirection θ) (‖x-y‖ • sourceDirection θ₀) :=
        congrArg (inner ℝ (sourceDirection θ)) hangle
      _ = _ := by rw [inner_smul_right,inner_sourceDirection]
  change Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (sourceDirection θ) (x-y):ℂ)) = _
  rw [he]
  simp only [cosineOscillator,Complex.ofReal_mul]
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularOriginalIntegrability
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularOriginalSpatialKernel (β γ : Plane → UnitCircle → ℂ)
    (v : ℝ) (Ψ : ℝ → ℝ) (x : Fin 4 → Plane) : ℂ :=
  ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
    (angularPairCircleIntegral β (x 0) (x 1) r *
     angularPairCircleIntegral γ (x 2) (x 3) r))
theorem angularOriginalSpatialKernel_integrable
    (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hbβ : ∀ x u, ‖β x u‖ ≤ D₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ D₂)
    (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) :
    Integrable (angularOriginalSpatialKernel β γ v Ψ) μ := by
  let bs : Fin 4 → Plane → UnitCircle → ℂ := ![β,β,γ,γ]
  let B : Fin 4 → ℝ := ![D₁,D₁,D₂,D₂]
  have hbs : ∀ i, Measurable (fun p : Plane × UnitCircle => bs i p.1 p.2) := by
    intro i; fin_cases i <;> assumption
  have hB : ∀ i, 0 ≤ B i := by intro i; fin_cases i <;> assumption
  have hb : ∀ i x u, ‖bs i x u‖ ≤ B i := by intro i; fin_cases i <;> assumption
  have hi := graphOriginalKernel_integrable μ bs (fun _ => 1) hbs measurable_const B hB hb
    (by intro p; simp) hΨ hs hC hc (by positivity : (0:ℝ) < (2:ℝ)^v)
  have hsli (x : Fin 4 → Plane) : Integrable
      (fun p => graphOriginalKernel bs (fun _ => 1) Ψ ((2:ℝ)^v) p x)
      (volume.prod (sourceArcLength.prod sourceArcLength)) := by
    have hh := graphOriginalKernel_integrable (Measure.dirac x) bs (fun _ => 1)
      hbs measurable_const B hB hb (by intro p; simp) hΨ hs hC hc
      (by positivity : (0:ℝ) < (2:ℝ)^v)
    simpa only [integral_dirac] using hh.integral_prod_left
  have he (x : Fin 4 → Plane) :
      (∫ p, graphOriginalKernel bs (fun _ => 1) Ψ ((2:ℝ)^v) p x
        ∂volume.prod (sourceArcLength.prod sourceArcLength)) =
      ∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
        (angularPairCircleIntegral β (x 0) (x 1) r *
         angularPairCircleIntegral γ (x 2) (x 3) r) := by
    rw [integral_prod _ (hsli x)]
    apply integral_congr_ae
    filter_upwards with r
    rw [circle_pair_integral (fun p => graphOriginalKernel bs (fun _ => 1) Ψ ((2:ℝ)^v) (r,p) x)
      ((graphOriginalKernel_measurable bs (fun _ => 1) hbs measurable_const hΨ _).comp
        (show Measurable (fun p : UnitCircle × UnitCircle => ((r,p),x)) from by fun_prop))
      (fun p => graphOriginalKernel_norm_le bs (fun _ => 1) B hB hb (by intro p; simp)
        hC hc _ (r,p) x)]
    simp only [graphOriginalKernel,integral_smul,bs,angular_four_kernel_pair_integral]
  have hh := hi.integral_prod_right.smul (((2:ℝ)^v)⁻¹)
  change Integrable (fun x => ((2:ℝ)^v)⁻¹ • (∫ p,
    graphOriginalKernel bs (fun _ => 1) Ψ ((2:ℝ)^v) p x
      ∂volume.prod (sourceArcLength.prod sourceArcLength))) μ at hh
  simp_rw [he] at hh
  exact hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularOriginalFarPartition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def angularFourCellMeasure (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (row col : CellPath × CellPath) : Measure (Fin 4 → Plane) :=
  Measure.pi (fun i => (![ρ,ρ,ν,ν] i).restrict
    (![(Q₁.descendant row.1).carrier,(Q₁.descendant col.1).carrier,
       (Q₂.descendant row.2).carrier,(Q₂.descendant col.2).carrier] i))
public noncomputable def angularSpatialPiece (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (β γ : Plane → UnitCircle → ℂ) (row col : CellPath × CellPath)
    (v : ℝ) (Ψ : ℝ → ℝ) (S : Set (Fin 4 → Plane)) : ℂ :=
  ∫ x in S, angularOriginalSpatialKernel β γ v Ψ x
    ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularOccupiedFarPartition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
theorem sourceProductVertices_parent (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side) (ρ ν : Measure Plane)
    (A B : CellPath) (n : ℕ) {row : CellPath × CellPath}
    (hr : row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n) :
    (Q₁.descendant row.1).carrier ⊆ (Q₁.descendant A).carrier ∧
    (Q₂.descendant row.2).carrier ⊆ (Q₂.descendant B).carrier := by
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hr
  obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h1
  obtain ⟨d,_,hd⟩ := Finset.mem_image.mp h2
  rw [← hc,← hd,DyadicSquare.descendant_append,DyadicSquare.descendant_append]
  exact ⟨(Q₁.descendant A).descendant_subset (Q₁.descendant_side_pos hQ₁ A) c,
    (Q₂.descendant B).descendant_subset (Q₂.descendant_side_pos hQ₂ B) d⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularFourCellMass
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public instance angularFourCellMeasure_finite (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (row col : CellPath × CellPath) :
    IsFiniteMeasure (angularFourCellMeasure Q₁ Q₂ ρ ν row col) := by
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  exact inferInstanceAs (IsFiniteMeasure (Measure.pi (fun i => (ρs i).restrict
    (![(Q₁.descendant row.1).carrier,(Q₁.descendant col.1).carrier,
       (Q₂.descendant row.2).carrier,(Q₂.descendant col.2).carrier] i))))
theorem angularFourCellMeasure_real (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (row col : CellPath × CellPath) :
    (angularFourCellMeasure Q₁ Q₂ ρ ν row col).real univ =
      ((ρ (Q₁.descendant row.1).carrier).toReal*(ν (Q₂.descendant row.2).carrier).toReal)*
      ((ρ (Q₁.descendant col.1).carrier).toReal*(ν (Q₂.descendant col.2).carrier).toReal) := by
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  change (Measure.pi (fun i => (ρs i).restrict _)).real univ = _
  simp only [Measure.real,Measure.pi_univ,Measure.restrict_apply_univ,ENNReal.toReal_mul,
    Fin.prod_univ_four,ρs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring
theorem occupied_absolute_mass_sum (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) [IsFiniteMeasure ρ] (A : CellPath) (n : ℕ) :
    (∑ P ∈ (occupiedAnchorPaths (Q.descendant A) ρ n).image (fun c => A++c),
      (ρ (Q.descendant P).carrier).toReal) = (ρ (Q.descendant A).carrier).toReal := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ he => List.append_cancel_left he)]
  simp only [DyadicSquare.descendant_append]
  simpa only [div_one] using (Q.descendant A).normalized_mass_split (Q.descendant_side_pos hQ A) ρ n 1
theorem angularFourCellMeasure_mass_sum (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (n : ℕ) :
    (∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        (angularFourCellMeasure Q₁ Q₂ ρ ν row col).real univ) =
      (ρ (Q₁.descendant A).carrier).toReal^2*(ν (Q₂.descendant B).carrier).toReal^2 := by
  simp_rw [angularFourCellMeasure_real,← Finset.mul_sum,← Finset.sum_mul]
  simp only [sourceProductVertices,Finset.sum_product,← Finset.mul_sum,← Finset.sum_mul]
  rw [occupied_absolute_mass_sum Q₁ hQ₁,occupied_absolute_mass_sum Q₂ hQ₂]
  ring
theorem angular_four_sum_error (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (n : ℕ) (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    [DecidableRel G] (F E : (CellPath × CellPath) → (CellPath × CellPath) → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
      ∀ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, G row col →
      ‖F row col-E row col‖ ≤ ε*(angularFourCellMeasure Q₁ Q₂ ρ ν row col).real univ) :
    ‖(∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, if G row col then F row col else 0) -
      (∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, if G row col then E row col else 0)‖ ≤
      ε*((ρ (Q₁.descendant A).carrier).toReal^2*(ν (Q₂.descendant B).carrier).toReal^2) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
          ε*(angularFourCellMeasure Q₁ Q₂ ρ ν row col).real univ := by
      apply Finset.sum_le_sum
      intro row hr
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro col hc
      by_cases hg : G row col
      · simpa only [hg,↓reduceIte] using he row hr col hc hg
      · simp only [hg,↓reduceIte,sub_self,norm_zero]
        positivity
    _ = _ := by simp only [← Finset.mul_sum,angularFourCellMeasure_mass_sum Q₁ Q₂ hQ₁ hQ₂]
theorem angular_four_sum_error_power (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (n N : ℕ) (lam U c Ma₁ Ma₂ : ℝ)
    (hc : 0 ≤ c) (hcR : c ≤ ((2:ℝ)^N)^2) (hM₁ : 0 < Ma₁) (hM₂ : 0 < Ma₂)
    (hm₁ : (ρ (Q₁.descendant A).carrier).toReal/Ma₁ ≤ ((2:ℝ)^N)^(3*lam))
    (hm₂ : (ν (Q₂.descendant B).carrier).toReal/Ma₂ ≤ ((2:ℝ)^N)^(3*lam))
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop) [DecidableRel G]
    (F E : (CellPath × CellPath) → (CellPath × CellPath) → ℂ)
    (he : ∀ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
      ∀ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, G row col →
      ‖F row col-E row col‖ ≤ ((2:ℝ)^N)^(-U)*(angularFourCellMeasure Q₁ Q₂ ρ ν row col).real univ) :
    ‖(c/(Ma₁^2*Ma₂^2)) •
      ((∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, if G row col then F row col else 0) -
      (∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, if G row col then E row col else 0))‖ ≤
      ((2:ℝ)^N)^(-U+12*lam+2) := by
  have hε : 0 ≤ ((2:ℝ)^N)^(-U) := by positivity
  have hp := angular_four_sum_error Q₁ Q₂ hQ₁ hQ₂ ρ ν A B n G F E hε he
  have hscale : 0 ≤ c/(Ma₁^2*Ma₂^2) := by positivity
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hscale]
  apply (mul_le_mul_of_nonneg_left hp hscale).trans
  calc
    _ = c*((2:ℝ)^N)^(-U)*
        (((ρ (Q₁.descendant A).carrier).toReal/Ma₁)^2*((ν (Q₂.descendant B).carrier).toReal/Ma₂)^2) := by
      field_simp
    _ ≤ ((2:ℝ)^N)^2*((2:ℝ)^N)^(-U)*
        ((((2:ℝ)^N)^(3*lam))^2*(((2:ℝ)^N)^(3*lam))^2) := by
      gcongr
    _ = _ := by
      simp only [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (2:ℝ)^N)]
      rw [← Real.rpow_natCast ((2:ℝ)^N) 2]
      simp only [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularComparableCarrier
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem angular_comparable_far_ae (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (h : ℕ) (row col : CellPath × CellPath)
    (hr : row ∈ (dyadicPaths h) ×ˢ (dyadicPaths h))
    (hc : col ∈ (dyadicPaths h) ×ˢ (dyadicPaths h))
    (hfar : ¬ angularNear Q₁ Q₂ h row col) :
    ∀ᵐ x ∂(angularFourCellMeasure Q₁ Q₂ ρ ν row col).restrict angularLengthComparable,
      4*(2:ℝ)^(-(h:ℝ)) ≤ ‖x 0-x 1‖ ∧ 4*(2:ℝ)^(-(h:ℝ)) ≤ ‖x 2-x 3‖ := by
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  let X : Fin 4 → Set Plane := ![(Q₁.descendant row.1).carrier,(Q₁.descendant col.1).carrier,
    (Q₂.descendant row.2).carrier,(Q₂.descendant col.2).carrier]
  have hae := graph_four_spatial_ae_carrier ρs X
    (by intro i; fin_cases i <;> exact DyadicSquare.measurable _)
  have haer : ∀ᵐ x ∂(angularFourCellMeasure Q₁ Q₂ ρ ν row col).restrict angularLengthComparable,
      ∀ i, x i ∈ X i := ae_restrict_of_ae hae
  filter_upwards [haer,ae_restrict_mem measurable_angularLengthComparable] with x hx hcmp
  have hf := angular_far_max_displacement Q₁ Q₂ hQ₁ hQ₂ h row col hr hc hfar x
    (hx 0) (hx 1) (hx 2) (hx 3)
  have h1 : max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 2*dist (x 0) (x 1) :=
    max_le (by simpa only [two_mul] using le_add_of_nonneg_right (dist_nonneg (x := x 0) (y := x 1))) hcmp.2
  have h2 : max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 2*dist (x 2) (x 3) :=
    max_le hcmp.1 (by simpa only [two_mul] using le_add_of_nonneg_right (dist_nonneg (x := x 2) (y := x 3)))
  rw [← dist_eq_norm,← dist_eq_norm]
  constructor <;> linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-(h:ℝ))]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStationaryRadialError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem angularPairCircleIntegral_norm_le (β : Plane → UnitCircle → ℂ)
    (x y : Plane) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ u, ‖β x u‖ ≤ C) (hy : ∀ u, ‖β y u‖ ≤ C) (r : ℝ) :
    ‖angularPairCircleIntegral β x y r‖ ≤ sourceArcLength.real univ*C^2 := by
  rw [mul_comm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with u
  simp only [norm_mul,sourcePlaneWave_norm,one_mul,Complex.norm_conj]
  simpa only [pow_two] using mul_le_mul (hx u) (hy u) (norm_nonneg _) hC
theorem angularPairCircleIntegral_measurable (β : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2)) (x y : Plane) :
    Measurable (angularPairCircleIntegral β x y) := by
  have hm : Measurable (fun p : ℝ × UnitCircle =>
      sourcePlaneWave p.1 p.2 (x-y)*(β x p.2*conj (β y p.2))) := by
    apply (sourcePlaneWave_continuous (x-y)).measurable.mul
    apply Measurable.mul
    · exact hβ.comp (measurable_const.prodMk measurable_snd)
    · exact Complex.continuous_conj.measurable.comp
        (hβ.comp (measurable_const.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable
theorem fullCircleStationaryExpansion_measurable (f : ℝ → ℂ) (n : ℕ) :
    Measurable (fun Λ => fullCircleStationaryExpansion Λ f n) := by
  unfold fullCircleStationaryExpansion fresnelCoefficient stationaryDerivativeExpansion
  fun_prop
theorem complex_product_replacement_bound (A B E F : ℂ) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C)
    (hE : ‖A-E‖ ≤ ε) (hF : ‖B-F‖ ≤ ε) :
    ‖A*B-E*F‖ ≤ ε*(2*C+ε) := by
  have he : ‖E‖ ≤ C+ε := by
    have ht := norm_add_le A (E-A)
    rw [add_sub_cancel,norm_sub_rev E A] at ht
    exact ht.trans (add_le_add hA hE)
  calc
    _ = ‖(A-E)*B+E*(B-F)‖ := by congr 1; ring
    _ ≤ ‖A-E‖*‖B‖+‖E‖*‖B-F‖ := by simpa only [norm_mul] using norm_add_le ((A-E)*B) (E*(B-F))
    _ ≤ ε*C+(C+ε)*ε := by gcongr
    _ = _ := by ring
theorem angular_radial_product_replacement (v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    (A B E F : ℝ → ℂ) (hmA : Measurable A) (hmB : Measurable B)
    (hmE : Measurable E) (hmF : Measurable F)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hA : ∀ r, ‖A r‖ ≤ C) (hB : ∀ r, ‖B r‖ ≤ C)
    (hE : ∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 → ‖A r-E r‖ ≤ ε)
    (hF : ∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 → ‖B r-F r‖ ≤ ε) :
    ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (A r*B r)) -
      ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (E r*F r))‖ ≤
      4*W*(ε*(2*C+ε)) := by
  have hz : ∀ t ≤ 0, Ψ t = 0 := by
    intro t ht
    by_contra hn
    have := (hs t hn).1
    linarith
  have hupper : ∀ t, 4 < t → Ψ t = 0 := by
    intro t ht
    by_contra hn
    exact (not_lt_of_ge (hs t hn).2.le) ht
  let μ := sourceAngularShellMeasure v Ψ
  let : IsFiniteMeasure μ := sourceAngularShellMeasure_finite v Ψ hW hw hupper
  have hae := sourceAngularShellMeasure_ae_nonzero v Ψ hΨ
  have he : ∀ᵐ r ∂μ, ‖E r‖ ≤ C+ε := by
    filter_upwards [hae] with r hr
    have ht := norm_add_le (A r) (E r-A r)
    rw [add_sub_cancel,norm_sub_rev (E r) (A r)] at ht
    exact ht.trans (add_le_add (hA r) (hE r hr))
  have hf : ∀ᵐ r ∂μ, ‖F r‖ ≤ C+ε := by
    filter_upwards [hae] with r hr
    have ht := norm_add_le (B r) (F r-B r)
    rw [add_sub_cancel,norm_sub_rev (F r) (B r)] at ht
    exact ht.trans (add_le_add (hB r) (hF r hr))
  have hiAB : Integrable (fun r => A r*B r) μ :=
    Integrable.of_bound (hmA.mul hmB).aestronglyMeasurable (C*C)
      (Filter.Eventually.of_forall (fun r => by rw [norm_mul]; exact mul_le_mul (hA r) (hB r) (norm_nonneg _) hC))
  have hiEF : Integrable (fun r => E r*F r) μ := by
    apply Integrable.of_bound (hmE.mul hmF).aestronglyMeasurable ((C+ε)*(C+ε))
    filter_upwards [he,hf] with r her hfr
    change ‖E r*F r‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul her hfr (norm_nonneg _) (add_nonneg hC hε)
  rw [← sourceAngularShellMeasure_integral v hΨ hpos hz,
    ← sourceAngularShellMeasure_integral v hΨ hpos hz,← integral_sub hiAB hiEF]
  apply (norm_integral_le_of_norm_le_const (show ∀ᵐ r ∂μ,
    ‖A r*B r-E r*F r‖ ≤ ε*(2*C+ε) from by
      filter_upwards [hae] with r hr
      exact complex_product_replacement_bound _ _ _ _ hC hε (hA r) (hB r) (hE r hr) (hF r hr))).trans
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right
    (sourceAngularShellMeasure_real_mass_le v Ψ hW hw hupper)
    (show 0 ≤ ε*(2*C+ε) by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.MeasurableAngularJets
section
namespace OAI
namespace PlanarFalconer
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
theorem measurable_angular_deriv {α : Type*} [MeasurableSpace α]
    (f : α → ℝ → ℂ) (hm : Measurable (fun p : α × ℝ => f p.1 p.2))
    (hd : ∀ x, Differentiable ℝ (f x)) :
    Measurable (fun p : α × ℝ => deriv (f p.1) p.2) := by
  let ε : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => show 0 < 1/((n:ℝ)+1) by positivity)⟩
  apply measurable_of_tendsto_metrizable
    (f := fun n => fun p : α × ℝ => (ε n)⁻¹ • (f p.1 (p.2+ε n)-f p.1 p.2))
  · intro n
    exact (show Measurable (fun _ : α × ℝ => (ε n)⁻¹) from measurable_const).smul
      ((hm.comp (measurable_fst.prodMk (measurable_snd.add_const (ε n)))).sub hm)
  · apply tendsto_pi_nhds.mpr
    intro p
    exact (hd p.1 p.2).hasDerivAt.tendsto_slope_zero_right.comp hε
theorem measurable_angular_iteratedDeriv {α : Type*} [MeasurableSpace α]
    (f : α → ℝ → ℂ) (hm : Measurable (fun p : α × ℝ => f p.1 p.2))
    (hd : ∀ x, ContDiff ℝ ∞ (f x)) (n : ℕ) :
    Measurable (fun p : α × ℝ => iteratedDeriv n (f p.1) p.2) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hm
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact measurable_angular_deriv (fun x => iteratedDeriv n (f x)) ih (fun x => (AngularDifferentialExpr.smooth_iteratedDeriv (f := f x) (hd x) n).differentiable (by simp))
theorem measurable_stationary_family {α : Type*} [MeasurableSpace α]
    (f : α → ℝ → ℂ) (hm : Measurable (fun p : α × ℝ => f p.1 p.2))
    (hd : ∀ x, ContDiff ℝ ∞ (f x)) (n : ℕ) :
    Measurable (fun p : α × ℝ => fullCircleStationaryExpansion p.2 (f p.1) n) := by
  have hjet (g : α → ℝ → ℂ)
      (hg : Measurable (fun p : α × ℝ => g p.1 p.2))
      (hgd : ∀ x, ContDiff ℝ ∞ (g x)) (k : ℕ) :
      Measurable (fun x => iteratedDeriv k (stationaryAmplitude (g x)) 0) := by
    have hma : Measurable (fun p : α × ℝ => stationaryAmplitude (g p.1) p.2) := by
      unfold stationaryAmplitude
      exact ((stationaryWeight_contDiff.continuous.measurable.comp measurable_snd).complex_ofReal).mul
        (hg.comp (measurable_fst.prodMk (extendedStationaryInverse_contDiff.continuous.measurable.comp measurable_snd)))
    exact (measurable_angular_iteratedDeriv _ hma (fun x => stationaryAmplitude_contDiff (hgd x)) k).comp
      (measurable_id.prodMk measurable_const)
  have hopp : Measurable (fun p : α × ℝ => conj (f p.1 (p.2+Real.pi))) :=
    Complex.continuous_conj.measurable.comp (hm.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
  have hdopp (x : α) : ContDiff ℝ ∞ (fun t => conj (f x (t+Real.pi))) :=
    Complex.conjCLE.contDiff.comp ((hd x).comp (contDiff_id.add contDiff_const))
  have h1 (k : ℕ) := (hjet f hm hd k).comp (measurable_fst : Measurable (Prod.fst : α × ℝ → α))
  have h2 (k : ℕ) := (hjet _ hopp hdopp k).comp (measurable_fst : Measurable (Prod.fst : α × ℝ → α))
  unfold fullCircleStationaryExpansion fresnelCoefficient stationaryDerivativeExpansion
  fun_prop
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStationarySpatial
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def angularPairAngle (x y : Plane) : ℝ :=
  sourceAngle (sourceRadialUnit y x)
theorem angularPairAngle_measurable :
    Measurable (fun z : Plane × Plane => angularPairAngle z.1 z.2) :=
  measurable_sourceAngle.comp (measurable_sourceRadialUnit_joint.comp measurable_swap)
theorem angularPairAngle_represents (x y : Plane) :
    x-y = ‖x-y‖ • sourceDirection (angularPairAngle x y) := by
  have he := congrArg (fun u : UnitCircle => (u:Plane))
    (sourceUnitDirection_sourceAngle (sourceRadialUnit y x))
  change sourceDirection (angularPairAngle x y) = sourceRadialVector y x at he
  rw [he]
  by_cases hx : x=y
  · simp [hx]
  · simp only [sourceRadialVector,hx,↓reduceIte,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)),one_smul]
public noncomputable def angularPairStationary (β : Plane → UnitCircle → ℂ)
    (n : ℕ) (x y : Plane) (r : ℝ) : ℂ :=
  fullCircleStationaryExpansion (r*‖x-y‖)
    (fun t => β x (sourceUnitDirection (t+angularPairAngle x y))*
      conj (β y (sourceUnitDirection (t+angularPairAngle x y)))) n
theorem angularPairStationary_measurable (β : Plane → UnitCircle → ℂ)
    (hm : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hd : ∀ x, ContDiff ℝ ∞ (fun t => β x (sourceUnitDirection t))) (n : ℕ) :
    Measurable (fun p : (Plane × Plane) × ℝ => angularPairStationary β n p.1.1 p.1.2 p.2) := by
  let f := fun z : Plane × Plane => fun t =>
    β z.1 (sourceUnitDirection (t+angularPairAngle z.1 z.2))*
      conj (β z.2 (sourceUnitDirection (t+angularPairAngle z.1 z.2)))
  have hf : Measurable (fun p : (Plane × Plane) × ℝ => f p.1 p.2) := by
    have ha := angularPairAngle_measurable.comp (measurable_fst : Measurable (Prod.fst : (Plane × Plane) × ℝ → _))
    have hu := continuous_sourceUnitDirection.measurable.comp (measurable_snd.add ha)
    exact (hm.comp ((measurable_fst.comp measurable_fst).prodMk hu)).mul
      (Complex.continuous_conj.measurable.comp (hm.comp ((measurable_snd.comp measurable_fst).prodMk hu)))
  have hdf (z : Plane × Plane) : ContDiff ℝ ∞ (f z) :=
    ((hd z.1).comp (contDiff_id.add contDiff_const)).mul
      (Complex.conjCLE.contDiff.comp ((hd z.2).comp (contDiff_id.add contDiff_const)))
  exact (measurable_stationary_family f hf hdf n).comp
    (show Measurable (fun p : (Plane × Plane) × ℝ => (p.1,p.2*‖p.1.1-p.1.2‖)) from by (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; have := @OAI.PlanarFalconer.measurable_sourceRadialUnit_joint; fun_prop))
public noncomputable def angularStationarySpatialKernel (β γ : Plane → UnitCircle → ℂ)
    (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ) (x : Fin 4 → Plane) : ℂ :=
  ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
    (angularPairStationary β n (x 0) (x 1) r * angularPairStationary γ n (x 2) (x 3) r))
theorem angularStationarySpatialKernel_measurable (β γ : Plane → UnitCircle → ℂ)
    (hmβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hmγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    (hdβ : ∀ x, ContDiff ℝ ∞ (fun t => β x (sourceUnitDirection t)))
    (hdγ : ∀ x, ContDiff ℝ ∞ (fun t => γ x (sourceUnitDirection t)))
    (n : ℕ) (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) :
    Measurable (angularStationarySpatialKernel β γ n v Ψ) := by
  have h1 := (angularPairStationary_measurable β hmβ hdβ n).comp
    (show Measurable (fun p : (Fin 4 → Plane) × ℝ => ((p.1 0,p.1 1),p.2)) from by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop))
  have h2 := (angularPairStationary_measurable γ hmγ hdγ n).comp
    (show Measurable (fun p : (Fin 4 → Plane) × ℝ => ((p.1 2,p.1 3),p.2)) from by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop))
  have hi : Measurable (fun p : (Fin 4 → Plane) × ℝ => Ψ (p.2/(2:ℝ)^v) •
      (angularPairStationary β n (p.1 0) (p.1 1) p.2 * angularPairStationary γ n (p.1 2) (p.1 3) p.2)) :=
    (hΨ.comp (by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop))).smul (h1.mul h2)
  exact (show Measurable (fun _ : Fin 4 → Plane => ((2:ℝ)^v)⁻¹) from measurable_const).smul
    (hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
theorem spatial_replacement_integral_bound_ae (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ]
    (S : Set (Fin 4 → Plane)) (F G : (Fin 4 → Plane) → ℂ)
    (hF : IntegrableOn F S μ) (hG : Measurable G) {ε : ℝ}
    (hb : ∀ᵐ x ∂μ.restrict S, ‖F x-G x‖ ≤ ε) :
    ‖(∫ x in S, F x ∂μ)-(∫ x in S, G x ∂μ)‖ ≤ ε*μ.real S := by
  have hi : Integrable G (μ.restrict S) := by
    apply (hF.norm.add (integrable_const ε)).mono' hG.aestronglyMeasurable
    filter_upwards [hb] with x hx
    have ht := norm_add_le (F x) (G x-F x)
    rw [add_sub_cancel,norm_sub_rev (G x) (F x)] at ht
    change ‖G x‖ ≤ ‖F x‖+ε
    exact ht.trans (add_le_add (le_refl _) hx)
  rw [← integral_sub hF hi]
  simpa only [Measure.real,Measure.restrict_apply_univ] using norm_integral_le_of_norm_le_const hb
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualFarCircleExpansion
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
 theorem uniform_actual_far_circle_expansion {sig T : ℝ} (hsig : 0 < sig) (K : ℕ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L ≤ N, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (hsp : Plane → ℂ) (x y : Plane),
    ‖hsp x‖ ≤ 1 → ‖hsp y‖ ≤ 1 →
    ∀ v h L₀ s θ₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    4*(2:ℝ)^(-h) ≤ ‖x-y‖ → 1/4 ≤ s → x-y = ‖x-y‖ • sourceDirection θ₀ →
    let β := inheritedCircleSymbol S b k Q ρ m N lam sig J i hsp
    let f := fun t => β x (sourceUnitDirection t)*conj (β y (sourceUnitDirection t))
    ‖angularPairCircleIntegral β x y ((2:ℝ)^v*s) -
      fullCircleStationaryExpansion ((2:ℝ)^v*s*‖x-y‖) (fun t => f (t+θ₀)) n‖ ≤
      ((2:ℝ)^v*s*‖x-y‖)^(-1/2:ℝ)*((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_actual_two_point_stationary (T := T) (by norm_num : (0:ℝ) < 18) hsig K
  refine ⟨n,N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp x y hx hy
    v h L₀ s θ₀ hv hLL₀ hL₀ hd hs hangle
  have hfreq := far_bump_frequency hv hd hs
  have hslack := actual_far_stationary_slack hsig.le N L hLL₀ hL₀ hfreq
  dsimp only
  rw [angularPairCircleIntegral_cosine _
    (fun z => inheritedCircleSymbol_continuous S b k Q hQ ρ m N lam sig J i hsp z)
    x y ((2:ℝ)^v*s) θ₀ hangle]
  exact h₀ N hN S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp x y hx hy
    θ₀ ((2:ℝ)^v*s*‖x-y‖) hslack.1 hslack.2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ActualFarRadialError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem uniform_actual_far_radial_error {sig T : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → ∀ x y : Fin 2 → Plane,
    (∀ l, ‖hsp l (x l)‖ ≤ 1) → (∀ l, ‖hsp l (y l)‖ ≤ 1) →
    ∀ v h L₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    (∀ l, 4*(2:ℝ)^(-h) ≤ ‖x l-y l‖) → ∀ θ : Fin 2 → ℝ,
    (∀ l, x l-y l = ‖x l-y l‖ • sourceDirection (θ l)) →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    let E := fun l r => fullCircleStationaryExpansion (r*‖x l-y l‖)
      (fun t => β l (x l) (sourceUnitDirection (t+θ l))*
        conj (β l (y l) (sourceUnitDirection (t+θ l)))) n
    ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
        (angularPairCircleIntegral (β 0) (x 0) (y 0) r *
         angularPairCircleIntegral (β 1) (x 1) (y 1) r)) -
      ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (E 0 r*E 1 r))‖ ≤
      ((2:ℝ)^N)^(-T) := by
  let C := sourceArcLength.real univ*(symbolDerivativeConstant K^K)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨n,N₁,h₁⟩ := uniform_actual_far_circle_expansion (T := max T 0+1) hsig K
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (4*W*(2*C+1))
  refine ⟨n,max N₁ N₂,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm x y hx hy
    v h L₀ hv hLL hL₀ hd θ hθ
  dsimp only
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N (lam l) sig (J l) (i l) (hsp l)
  let E := fun l r => fullCircleStationaryExpansion (r*‖x l-y l‖)
    (fun t => β l (x l) (sourceUnitDirection (t+θ l))*conj (β l (y l) (sourceUnitDirection (t+θ l)))) n
  let ε := ((2:ℝ)^N)^(-(max T 0+1))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have heone : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith [le_max_right T 0])
  have hβ (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ (hm l)
  have hb (l : Fin 2) (r : ℝ) : ‖angularPairCircleIntegral (β l) (x l) (y l) r‖ ≤ C :=
    angularPairCircleIntegral_norm_le (β l) (x l) (y l)
      (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K)
      (inheritedCircleSymbol_norm_le _ _ _ _ (hQ l) _ _ _ _ _ _ _ _ K (hK l) _ (hx l))
      (inheritedCircleSymbol_norm_le _ _ _ _ (hQ l) _ _ _ _ _ _ _ _ K (hK l) _ (hy l)) r
  have he (l : Fin 2) (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :
      ‖angularPairCircleIntegral (β l) (x l) (y l) r-E l r‖ ≤ ε := by
    have hrid : (2:ℝ)^v*(r/(2:ℝ)^v) = r := by field_simp
    have hexp := h₁ N ((le_max_left _ _).trans hN) (S l) (b l) (k l) (hcard l) (hK l)
      L hLN (hL l) (Q l) (hQ l) (ρ l) (m l) (lam l) (J l) (i l) (hsp l) (x l) (y l)
      (hx l) (hy l) v h L₀ (r/(2:ℝ)^v) (θ l) hv hLL hL₀ (hd l) (hs _ hr).1.le (hθ l)
    dsimp only at hexp
    rw [hrid] at hexp
    have hf := far_bump_frequency hv (hd l) (hs _ hr).1.le
    rw [hrid] at hf
    have hΛ : 1 ≤ r*‖x l-y l‖ :=
      (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
        (by linarith [mul_nonneg hsig.le (Nat.cast_nonneg N)] : 0 ≤ 2*L₀)).trans hf
    exact hexp.trans ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num : (-1/2:ℝ) ≤ 0)) hε).trans_eq (one_mul ε))
  have herr := angular_radial_product_replacement v hΨ hpos hs hW hw
    (angularPairCircleIntegral (β 0) (x 0) (y 0)) (angularPairCircleIntegral (β 1) (x 1) (y 1))
    (E 0) (E 1)
    (angularPairCircleIntegral_measurable _ (hβ 0) _ _)
    (angularPairCircleIntegral_measurable _ (hβ 1) _ _)
    ((fullCircleStationaryExpansion_measurable _ n).comp (by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)))
    ((fullCircleStationaryExpansion_measurable _ n).comp (by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)))
    hC hε (hb 0) (hb 1) (he 0) (he 1)
  apply herr.trans
  have hc : 4*W*(2*C+1) ≤ (2:ℝ)^N := by
    simpa using h₂ N ((le_max_right _ _).trans hN)
  calc
    _ ≤ (4*W*(2*C+1))*ε := by nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hW) hε]
    _ ≤ (2:ℝ)^N*ε := mul_le_mul_of_nonneg_right hc hε
    _ = ((2:ℝ)^N)^(-max T 0) := by
      dsimp [ε]
      nth_rw 1 [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg (le_max_left T 0))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualFarSpatialError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_far_spatial_error {sig T : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ v h L₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ∀ (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ],
    ∀ Z : Set (Fin 4 → Plane), MeasurableSet Z →
    (∀ᵐ x ∂μ.restrict Z, 4*(2:ℝ)^(-h) ≤ ‖x 0-x 1‖ ∧ 4*(2:ℝ)^(-h) ≤ ‖x 2-x 3‖) →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    ‖(∫ x in Z, angularOriginalSpatialKernel (β 0) (β 1) v Ψ x ∂μ) -
      (∫ x in Z, angularStationarySpatialKernel (β 0) (β 1) n v Ψ x ∂μ)‖ ≤
      ((2:ℝ)^N)^(-T)*μ.real Z := by
  obtain ⟨n,N₀,h₀⟩ := uniform_actual_far_radial_error (T := T) hsig K hΨ hpos hs hW hw
  refine ⟨n,N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm hb
    v h L₀ hv hLL hL₀ μ instμ Z hZ hgeom
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N (lam l) sig (J l) (i l) (hsp l)
  have hβ (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ (hm l)
  have hbd (l : Fin 2) (x : Plane) := inheritedCircleSymbol_norm_le
    (S l) (b l) (k l) (Q l) (hQ l) (ρ l) (m l) N (lam l) sig (J l) (i l) (hsp l) K (hK l) x (hb l x)
  have hD : 0 ≤ symbolDerivativeConstant K^K := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have hF := angularOriginalSpatialKernel_integrable μ (β 0) (β 1) (hβ 0) (hβ 1)
    hD hD (hbd 0) (hbd 1) v hΨ hs hW (fun t => by rw [abs_of_nonneg (hpos t)]; exact hw t)
  have hG := angularStationarySpatialKernel_measurable (β 0) (β 1) (hβ 0) (hβ 1)
    (inheritedCircleSymbol_contDiff _ _ _ _ (hQ 0) _ _ _ _ _ _ _ _)
    (inheritedCircleSymbol_contDiff _ _ _ _ (hQ 1) _ _ _ _ _ _ _ _) n v hΨ
  apply spatial_replacement_integral_bound_ae μ Z _ _ hF.integrableOn hG
  filter_upwards [hgeom] with z hz
  have he := h₀ N hN S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm
    ![z 0,z 2] ![z 1,z 3] (fun l => hb l _) (fun l => hb l _)
    v h L₀ hv hLL hL₀ (by
        intro l
        fin_cases l
        · exact hz.1
        · exact hz.2)
    ![angularPairAngle (z 0) (z 1),angularPairAngle (z 2) (z 3)]
    (by intro l; fin_cases l <;> exact angularPairAngle_represents _ _)
  exact he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualComparableFarError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
public noncomputable def angularComparableFarContribution (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) (A B : CellPath) (a d : ℕ) (v Ma₁ Ma₂ : ℝ)
    (F : (Fin 4 → Plane) → ℂ) : ℂ :=
  (((2:ℝ)^(2*(v-a)))/(Ma₁^2*Ma₂^2)) •
    ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
        if ¬ angularNear Q₁ Q₂ (a+d) row col then
          ∫ x in angularLengthComparable, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
        else 0
theorem uniform_actual_comparable_far_error {sig T lam : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (m l)) →
    ∀ (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ a ≤ N, ∀ A : Fin 2 → CellPath, (∀ l, (A l).length = a) →
    ∀ d : ℕ, ∀ v L₀ : ℝ, v ≤ N → v-(a+d:ℕ) = 2*L₀ →
    (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N lam sig (J l) (i l) (hsp l)
    let M := fun l => ((2:ℝ)^N)^(-m l a)
    ‖angularComparableFarContribution (Q 0) (Q 1) (ρ 0) (ρ 1) (A 0) (A 1) a d v (M 0) (M 1)
        (angularOriginalSpatialKernel (β 0) (β 1) v Ψ) -
      angularComparableFarContribution (Q 0) (Q 1) (ρ 0) (ρ 1) (A 0) (A 1) a d v (M 0) (M 1)
        (angularStationarySpatialKernel (β 0) (β 1) n v Ψ)‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_actual_far_spatial_error (T := T+12*lam+2) hsig K hΨ hpos hs hW hw
  refine ⟨n,N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m B δ hd J i hsp hm hb a ha A hA
    d v L₀ hvN hv hLL hL₀
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N lam sig (J l) (i l) (hsp l)
  let M := fun l => ((2:ℝ)^N)^(-m l a)
  have hQp (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  have hc : (2:ℝ)^(2*(v-a)) ≤ ((2:ℝ)^N)^2 := by
    rw [← Real.rpow_natCast ((2:ℝ)^N) 2,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0:ℝ) ≤ a := Nat.cast_nonneg a
    norm_num
    linarith
  have he := angular_four_sum_error_power (Q 0) (Q 1) (hQp 0) (hQp 1) (ρ 0) (ρ 1)
    (A 0) (A 1) d N lam (T+12*lam+2) ((2:ℝ)^(2*(v-a))) (M 0) (M 1)
    (by positivity) hc (by dsimp [M]; positivity) (by dsimp [M]; positivity)
    ((hd 0).normalized_cell_mass_le ha (hA 0)) ((hd 1).normalized_cell_mass_le ha (hA 1))
    (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col)
    (fun row col => ∫ x in angularLengthComparable, angularOriginalSpatialKernel (β 0) (β 1) v Ψ x
      ∂angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col)
    (fun row col => ∫ x in angularLengthComparable, angularStationarySpatialKernel (β 0) (β 1) n v Ψ x
      ∂angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col) (by
      intro row hr col hcol hfar
      have hp := h₀ N hN S b k hcard hK L hLN hL Q hQp ρ m (fun _ => lam) J i hsp hm hb
        v (a+d:ℕ) L₀ hv hLL hL₀ (angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col)
        angularLengthComparable measurable_angularLengthComparable
        (angular_comparable_far_ae (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1) (a+d) row col
          (sourceProductVertices_subset _ _ _ _ _ _ a d (hA 0) (hA 1) hr)
          (sourceProductVertices_subset _ _ _ _ _ _ a d (hA 0) (hA 1) hcol) hfar)
      apply hp.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _)))
  dsimp only [angularComparableFarContribution]
  rw [← smul_sub]
  convert he using 1
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularNoncomparableCarrier
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem angular_noncomparable_far_ae (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (h : ℕ) (row col : CellPath × CellPath)
    (hr : row ∈ (dyadicPaths h) ×ˢ (dyadicPaths h))
    (hc : col ∈ (dyadicPaths h) ×ˢ (dyadicPaths h))
    (hfar : ¬ angularNear Q₁ Q₂ h row col) :
    ∀ᵐ x ∂(angularFourCellMeasure Q₁ Q₂ ρ ν row col).restrict (angularLengthLeft ∪ angularLengthRight),
      (4*(2:ℝ)^(-(h:ℝ)) ≤ ‖x 0-x 1‖ ∧ 2*‖x 2-x 3‖ ≤ ‖x 0-x 1‖) ∨
      (4*(2:ℝ)^(-(h:ℝ)) ≤ ‖x 2-x 3‖ ∧ 2*‖x 0-x 1‖ ≤ ‖x 2-x 3‖) := by
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  let X : Fin 4 → Set Plane := ![(Q₁.descendant row.1).carrier,(Q₁.descendant col.1).carrier,
    (Q₂.descendant row.2).carrier,(Q₂.descendant col.2).carrier]
  have hae := graph_four_spatial_ae_carrier ρs X
    (by intro i; fin_cases i <;> exact DyadicSquare.measurable _)
  have haer : ∀ᵐ x ∂(angularFourCellMeasure Q₁ Q₂ ρ ν row col).restrict (angularLengthLeft ∪ angularLengthRight),
      ∀ i, x i ∈ X i := ae_restrict_of_ae hae
  filter_upwards [haer,ae_restrict_mem (measurable_angularLengthLeft.union measurable_angularLengthRight)] with x hx hnc
  have hf := angular_far_max_displacement Q₁ Q₂ hQ₁ hQ₂ h row col hr hc hfar x
    (hx 0) (hx 1) (hx 2) (hx 3)
  simp only [dist_eq_norm] at hf
  rcases hnc with hn | hn
  · change 2*dist (x 2) (x 3) < dist (x 0) (x 1) at hn
    simp only [dist_eq_norm] at hn
    have hmax : max ‖x 0-x 1‖ ‖x 2-x 3‖ = ‖x 0-x 1‖ := max_eq_left (by linarith [norm_nonneg (x 2-x 3)])
    rw [hmax] at hf
    exact Or.inl ⟨by linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-(h:ℝ))],hn.le⟩
  · change 2*dist (x 0) (x 1) < dist (x 2) (x 3) at hn
    simp only [dist_eq_norm] at hn
    have hmax : max ‖x 0-x 1‖ ‖x 2-x 3‖ = ‖x 2-x 3‖ := max_eq_right (by linarith [norm_nonneg (x 0-x 1)])
    rw [hmax] at hf
    exact Or.inr ⟨by linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-(h:ℝ))],hn.le⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.LinearRadialDecay
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
public noncomputable def radialPhaseIntegral (f : ℝ → ℂ) (xi : ℝ) : ℂ :=
  ∫ s : ℝ, Complex.exp (Complex.I*(xi:ℂ)*(s:ℂ))*f s
theorem radialPhaseIntegral_bound {f : ℝ → ℂ} {a b C xi : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc a b) (hab : a ≤ b)
    (hb : ∀ s, ‖f s‖ ≤ C) : ‖radialPhaseIntegral f xi‖ ≤ C*(b-a) := by
  obtain ⟨φ,hφ⟩ := compact_smooth_to_schwartz hs hf
  have hh := compact_derivative_integral_bound φ hab (by simpa [hφ] using hs) 0
    (by simpa only [iteratedDeriv_zero,hφ] using hb)
  simp only [iteratedDeriv_zero,hφ] at hh
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,sub_self,
    Real.exp_zero,one_mul] using hh
theorem radialPhaseIntegral_nonzero {f : ℝ → ℂ} {a b C xi : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc a b) (hab : a ≤ b)
    (hxi : xi ≠ 0) (n : ℕ) (hb : ∀ s, ‖iteratedDeriv n f s‖ ≤ C) :
    ‖radialPhaseIntegral f xi‖ ≤ C*(b-a)/|xi|^n := by
  have hp : (2:ℝ)*Real.pi ≠ 0 := by positivity
  have hh := compact_linear_phase_bound (ξ := -xi/(2*Real.pi)) (C := C) (D := 1)
    hf hs hab (div_ne_zero (neg_ne_zero.mpr hxi) hp) n (by simpa using hb)
  have he (s : ℝ) : -(2:ℂ)*(Real.pi:ℂ)*Complex.I*(s:ℂ)*((-xi/(2*Real.pi):ℝ):ℂ) =
      Complex.I*(xi:ℂ)*(s:ℂ) := by
    push_cast
    have hpc : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  simp_rw [he] at hh
  have hd : (2*Real.pi)^n*‖-xi/(2*Real.pi)‖^n = |xi|^n := by
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi),div_pow]
    field_simp
  simpa only [radialPhaseIntegral,one_pow,mul_one,hd] using hh
theorem radialPhaseIntegral_two_derivatives {f : ℝ → ℂ} {a b C xi : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc a b) (hab : a ≤ b) (hC : 0 ≤ C)
    (h0 : ∀ s, ‖f s‖ ≤ C) (h2 : ∀ s, ‖iteratedDeriv 2 f s‖ ≤ C) :
    ‖radialPhaseIntegral f xi‖ ≤ 4*C*(b-a)/(1+|xi|)^2 := by
  have hbase := radialPhaseIntegral_bound hf hs hab h0 (xi := xi)
  have ht : 0 ≤ C*(b-a) := mul_nonneg hC (sub_nonneg.mpr hab)
  have hden : 0 < (1+|xi|)^2 := by positivity
  apply (le_div_iff₀ hden).mpr
  by_cases hsmall : |xi| ≤ 1
  · have hsquare : (1+|xi|)^2 ≤ 4 := by nlinarith [abs_nonneg xi]
    nlinarith [mul_le_mul_of_nonneg_left hsquare (norm_nonneg (radialPhaseIntegral f xi))]
  · have hbig : 1 < |xi| := lt_of_not_ge hsmall
    have hxi : xi ≠ 0 := by intro hz; norm_num [hz] at hbig
    have hh := (le_div_iff₀ (pow_pos (abs_pos.mpr hxi) 2)).mp
      (radialPhaseIntegral_nonzero hf hs hab hxi 2 h2)
    have hsquare : (1+|xi|)^2 ≤ 4*|xi|^2 := by nlinarith [sq_nonneg (|xi|-1)]
    nlinarith [mul_le_mul_of_nonneg_left hsquare (norm_nonneg (radialPhaseIntegral f xi))]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularRadialKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem signed_distance_frequency {d₁ d₂ s₁ s₂ : ℝ} (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    |d₁-d₂| ≤ |s₁*d₁+s₂*d₂| := by
  have hh : |d₁-d₂| ≤ d₁+d₂ :=
    abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · simpa only [one_mul,abs_of_nonneg (add_nonneg h1 h2)] using hh
  · simp only [one_mul,neg_one_mul,← sub_eq_add_neg,le_refl]
  · rw [neg_one_mul,one_mul,show -d₁+d₂ = -(d₁-d₂) by ring,abs_neg]
  · rw [neg_one_mul,neg_one_mul,show -d₁+-d₂ = -(d₁+d₂) by ring,abs_neg,
      abs_of_nonneg (add_nonneg h1 h2)]
    exact hh
theorem noncomparable_radial_frequency {dlarge dsmall t s : ℝ}
    (hsep : 2*dsmall ≤ dlarge) (ht : |t| ≤ dsmall) (hs : s = 1 ∨ s = -1) :
    dlarge/2 ≤ |s*dlarge+t| := by
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  rcases hs with rfl | rfl
  · simp only [one_mul]
    linarith only [hsep, ht1, le_abs_self (dlarge+t)]
  · simp only [neg_one_mul]
    linarith only [hsep, ht2, neg_le_abs (-dlarge+t)]
theorem angular_radial_kernel_bound {f : ℝ → ℂ} {C S R d₁ d₂ s₁ s₂ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc (1/4:ℝ) 4)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hR : 0 ≤ R) (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (h0 : ∀ t, ‖f t‖ ≤ C*S) (hder : ∀ t, ‖iteratedDeriv 2 f t‖ ≤ C*S) :
    ‖radialPhaseIntegral f (R*(s₁*d₁+s₂*d₂))‖ ≤ 15*C*S/(1+R*|d₁-d₂|)^2 := by
  have hh := radialPhaseIntegral_two_derivatives hf hs (by norm_num) (mul_nonneg hC hS) h0 hder
    (xi := R*(s₁*d₁+s₂*d₂))
  have he : 4*(C*S)*((4:ℝ)-1/4) = 15*C*S := by ring
  rw [he] at hh
  apply hh.trans
  have hfreq : R*|d₁-d₂| ≤ |R*(s₁*d₁+s₂*d₂)| := by
    rw [abs_mul,abs_of_nonneg hR]
    exact mul_le_mul_of_nonneg_left (signed_distance_frequency h1 h2 hs₁ hs₂) hR
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right hfreq 1) 2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RadialStationaryProfile
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def radialStationaryProfile (Ψ : ℝ → ℝ) (p : ℝ) (s : ℝ) : ℂ :=
  (Ψ s * s^p : ℝ)
theorem radialStationaryProfile_contDiff {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) (p : ℝ) :
    ContDiff ℝ ∞ (radialStationaryProfile Ψ p) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hz : s = 0
  · subst s
    have he : radialStationaryProfile Ψ p =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)] with t ht
      have ht0 : Ψ t = 0 := by
        by_contra hn
        exact (not_lt_of_ge (hs t hn).1.le) ht
      simp [radialStationaryProfile,ht0]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp s
      (hΨ.contDiffAt.mul (contDiffAt_id.rpow_const_of_ne hz))
theorem radialStationaryProfile_tsupport {Ψ : ℝ → ℝ}
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) (p : ℝ) :
    tsupport (radialStationaryProfile Ψ p) ⊆ Icc (1/4:ℝ) 4 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hn : Ψ t ≠ 0 := by
    intro hz
    exact ht (by simp [radialStationaryProfile,hz])
  exact Ioo_subset_Icc_self (hs t hn)
theorem compact_complex_derivatives_bounded {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {K : Set ℝ} (hK : IsCompact K) (hs : tsupport f ⊆ K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ s, ‖iteratedDeriv j f s‖ ≤ C := by
  have hc (j : ℕ) : Continuous (iteratedDeriv j f) :=
    hf.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr (show (j:ℕ∞) ≤ ⊤ from le_top))
  choose C hC using fun j => hK.exists_bound_of_continuousOn (hc j).continuousOn
  let B := ∑ j ∈ Finset.range (n+1), max 0 (C j)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro j hj s
  by_cases hmem : s ∈ K
  · apply (hC j s hmem).trans
    apply (le_max_right 0 (C j)).trans
    exact Finset.single_le_sum (fun _ _ => le_max_left _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · have hz : iteratedDeriv j f s = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hmem (hs (complex_iteratedDeriv_tsupport f j ht)))
    simpa only [hz,norm_zero] using hB
theorem radialStationaryProfile_derivatives {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (p : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ s, ‖iteratedDeriv j (radialStationaryProfile Ψ p) s‖ ≤ C :=
  compact_complex_derivatives_bounded (radialStationaryProfile_contDiff hΨ hs p)
    isCompact_Icc (radialStationaryProfile_tsupport hs p) n
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.NormalizedStationaryJet
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def normalizedStationaryJet (j : ℕ) (f : ℝ → ℂ) (θ Λ : ℝ) : ℂ :=
  ((Λ⁻¹:ℝ):ℂ)^j * directStationaryOperator j f θ
theorem directStationaryOperator_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (j : ℕ) (θ : ℝ)
    (hb : ∀ k ≤ 2*j, ‖iteratedDeriv k f θ‖ ≤ C*D^k) :
    ‖directStationaryOperator j f θ‖ ≤ (directStationaryExpr j).cost*C*D^(2*j) := by
  have hh := (directStationaryExpr j).derivative_bound_of_order_le (directStationaryExpr_order j)
    hf hC hD 0 θ (by simpa only [zero_add] using hb)
  simpa only [iteratedDeriv_zero,zero_add,directStationaryExpr_apply,mul_assoc] using hh
theorem normalizedStationaryJet_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {C D Λ : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hΛ : 0 < Λ) (hscale : D^2 ≤ Λ)
    (j : ℕ) (θ : ℝ) (hb : ∀ k ≤ 2*j, ‖iteratedDeriv k f θ‖ ≤ C*D^k) :
    ‖normalizedStationaryJet j f θ Λ‖ ≤ (directStationaryExpr j).cost*C := by
  have hp : (D^2/Λ)^j ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hΛ).mpr hscale)
  have hcost := (directStationaryExpr j).cost_nonneg
  calc
    _ = (Λ⁻¹)^j*‖directStationaryOperator j f θ‖ := by
      simp only [normalizedStationaryJet,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hΛ)]
    _ ≤ (Λ⁻¹)^j*((directStationaryExpr j).cost*C*D^(2*j)) :=
      mul_le_mul_of_nonneg_left (directStationaryOperator_bound hf hC hD j θ hb) (by positivity)
    _ = ((directStationaryExpr j).cost*C)*(D^2/Λ)^j := by
      rw [div_pow,pow_mul]
      ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hp (mul_nonneg hcost hC)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SignedStationaryJet
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff ComplexConjugate
public noncomputable def signedStationaryJet (plus : Bool) (j : ℕ) (f : ℝ → ℂ) (θ Λ : ℝ) : ℂ :=
  if plus then normalizedStationaryJet j f θ Λ else
    conj (normalizedStationaryJet j (fun t => conj (f (t+Real.pi))) θ Λ)
 theorem signedStationaryJet_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {C D Λ : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (hΛ : 0 < Λ) (hscale : D^2 ≤ Λ)
    (plus : Bool) (j : ℕ) (θ : ℝ)
    (hb : ∀ k ≤ 2*j, ∀ t, ‖iteratedDeriv k f t‖ ≤ C*D^k) :
    ‖signedStationaryJet plus j f θ Λ‖ ≤ (directStationaryExpr j).cost*C := by
  cases plus
  · simp only [signedStationaryJet,Bool.false_eq_true,↓reduceIte,Complex.norm_conj]
    have hfs : ContDiff ℝ ∞ (fun t => f (t+Real.pi)) := hf.comp (contDiff_id.add contDiff_const)
    apply normalizedStationaryJet_bound (Complex.conjCLE.contDiff.comp hfs) hC hD hΛ hscale
    intro k hk
    change ‖iteratedDeriv k (fun t => conj (f (t+Real.pi))) θ‖ ≤ _
    rw [complex_iteratedDeriv_conj hfs,Complex.norm_conj,iteratedDeriv_comp_add_const]
    exact hb k hk _
  · simp only [signedStationaryJet,↓reduceIte]
    exact normalizedStationaryJet_bound hf hC hD hΛ hscale j θ (fun k hk => hb k hk θ)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SignedStationaryRadial
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def signedStationaryRadialCoefficient (Ψ : ℝ → ℝ) (plus₁ plus₂ : Bool)
    (j k : ℕ) (f g : ℝ → ℂ) (θ φ A B : ℝ) (s : ℝ) : ℂ :=
  (((A^(-1/2:ℝ)*B^(-1/2:ℝ):ℝ):ℂ) *
    (signedStationaryJet plus₁ j f θ A * signedStationaryJet plus₂ k g φ B)) *
      radialStationaryProfile Ψ (-((j:ℝ)+(k:ℝ)+1)) s
 theorem signedStationaryRadial_derivatives {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (j k n : ℕ) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ {f g : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ {C E D A B : ℝ}, 0 ≤ C → 0 ≤ E → 1 ≤ D → 0 < A → 0 < B →
    D^2 ≤ A → D^2 ≤ B → ∀ plus₁ plus₂ : Bool, ∀ θ φ : ℝ,
    (∀ l ≤ 2*j, ∀ t, ‖iteratedDeriv l f t‖ ≤ C*D^l) →
    (∀ l ≤ 2*k, ∀ t, ‖iteratedDeriv l g t‖ ≤ E*D^l) →
    ContDiff ℝ ∞ (signedStationaryRadialCoefficient Ψ plus₁ plus₂ j k f g θ φ A B) ∧
    tsupport (signedStationaryRadialCoefficient Ψ plus₁ plus₂ j k f g θ φ A B) ⊆ Icc (1/4:ℝ) 4 ∧
    ∀ l ≤ n, ∀ s, ‖iteratedDeriv l (signedStationaryRadialCoefficient Ψ plus₁ plus₂ j k f g θ φ A B) s‖ ≤
      H*C*E*(A^(-1/2:ℝ)*B^(-1/2:ℝ)) := by
  obtain ⟨P,hP,hp⟩ := radialStationaryProfile_derivatives hΨ hs (-((j:ℝ)+(k:ℝ)+1)) n
  let H := P*(directStationaryExpr j).cost*(directStationaryExpr k).cost
  have hj := (directStationaryExpr j).cost_nonneg
  have hk := (directStationaryExpr k).cost_nonneg
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  intro f g hf hg C E D A B hC hE hD hA hB hDA hDB plus₁ plus₂ θ φ hbf hbg
  refine ⟨contDiff_const.mul (radialStationaryProfile_contDiff hΨ hs _),
    tsupport_mul_subset_right.trans (radialStationaryProfile_tsupport hs _),?_⟩
  intro l hl s
  change ‖iteratedDeriv l (fun t =>
    (((A^(-1/2:ℝ)*B^(-1/2:ℝ):ℝ):ℂ) *
      (signedStationaryJet plus₁ j f θ A * signedStationaryJet plus₂ k g φ B)) *
        radialStationaryProfile Ψ (-((j:ℝ)+(k:ℝ)+1)) t) s‖ ≤ _
  rw [iteratedDeriv_const_mul_field]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hA _),abs_of_pos (Real.rpow_pos_of_pos hB _)]
  have hfj := signedStationaryJet_bound hf hC hD hA hDA plus₁ j θ hbf
  have hgk := signedStationaryJet_bound hg hE hD hB hDB plus₂ k φ hbg
  calc
    _ ≤ (A^(-1/2:ℝ)*B^(-1/2:ℝ))*
        (((directStationaryExpr j).cost*C)*((directStationaryExpr k).cost*E))*P := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul hfj hgk (norm_nonneg _) (mul_nonneg hj hC))
          (by positivity)) (hp l hl s) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [H]; ring
 theorem signedStationaryRadial_kernel {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (j k : ℕ) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ {f g : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ {C E D R d₁ d₂ : ℝ}, 0 ≤ C → 0 ≤ E → 1 ≤ D → 0 < R → 0 < d₁ → 0 < d₂ →
    D^2 ≤ R*d₁ → D^2 ≤ R*d₂ → ∀ plus₁ plus₂ : Bool, ∀ θ φ s₁ s₂ : ℝ,
    (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
    (∀ l ≤ 2*j, ∀ t, ‖iteratedDeriv l f t‖ ≤ C*D^l) →
    (∀ l ≤ 2*k, ∀ t, ‖iteratedDeriv l g t‖ ≤ E*D^l) →
    ‖radialPhaseIntegral (signedStationaryRadialCoefficient Ψ plus₁ plus₂ j k f g θ φ (R*d₁) (R*d₂))
      (R*(s₁*d₁+s₂*d₂))‖ ≤
      H*C*E*((R*d₁)^(-1/2:ℝ)*(R*d₂)^(-1/2:ℝ))/(1+R*|d₁-d₂|)^2 := by
  obtain ⟨H,hH,hh⟩ := signedStationaryRadial_derivatives hΨ hs j k 2
  refine ⟨15*H,by positivity,?_⟩
  intro f g hf hg C E D R d₁ d₂ hC hE hD hR h1 h2 hDA hDB plus₁ plus₂ θ φ s₁ s₂ hs1 hs2 hbf hbg
  obtain ⟨ha,hsa,hba⟩ := hh hf hg hC hE hD (mul_pos hR h1) (mul_pos hR h2)
    hDA hDB plus₁ plus₂ θ φ hbf hbg
  have hb0 := hba 0 (by omega)
  simp only [iteratedDeriv_zero] at hb0
  have hx := angular_radial_kernel_bound ha hsa (C := H*C*E)
    (by positivity) (by positivity) hR.le h1.le h2.le hs1 hs2 hb0 (hba 2 le_rfl)
  apply hx.trans_eq
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryPairGain
section
namespace OAI
namespace PlanarFalconer
 theorem stationary_pair_gain_le {R l d₁ d₂ : ℝ} (hR : 0 < R) (hl : 0 < l)
    (h1 : l ≤ d₁) (h2 : l ≤ d₂) :
    (R*d₁)^(-1/2:ℝ)*(R*d₂)^(-1/2:ℝ) ≤ (R*l)⁻¹ := by
  have hb₁ := Real.rpow_le_rpow_of_nonpos (mul_pos hR hl)
    (mul_le_mul_of_nonneg_left h1 hR.le) (by norm_num : (-1/2:ℝ) ≤ 0)
  have hb₂ := Real.rpow_le_rpow_of_nonpos (mul_pos hR hl)
    (mul_le_mul_of_nonneg_left h2 hR.le) (by norm_num : (-1/2:ℝ) ≤ 0)
  calc
    _ ≤ (R*l)^(-1/2:ℝ)*(R*l)^(-1/2:ℝ) :=
      mul_le_mul hb₁ hb₂ (Real.rpow_nonneg (mul_nonneg hR.le (hl.le.trans h2)) _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (mul_pos hR hl),show (-1/2:ℝ)+(-1/2) = -1 by norm_num,Real.rpow_neg_one]
 theorem stationary_pair_dyadic_gain {v b d₁ d₂ : ℝ}
    (h1 : (2:ℝ)^(-b) ≤ d₁) (h2 : (2:ℝ)^(-b) ≤ d₂) :
    ((2:ℝ)^v*d₁)^(-1/2:ℝ)*((2:ℝ)^v*d₂)^(-1/2:ℝ) ≤ (2:ℝ)^(-(v-b)) := by
  apply (stationary_pair_gain_le (by positivity : (0:ℝ) < (2:ℝ)^v)
    (by positivity : (0:ℝ) < (2:ℝ)^(-b)) h1 h2).trans_eq
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryRadialCoefficient
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def stationaryRadialCoefficient (Ψ : ℝ → ℝ) (j k : ℕ)
    (f g : ℝ → ℂ) (θ φ A B : ℝ) (s : ℝ) : ℂ :=
  (((A^(-1/2:ℝ)*B^(-1/2:ℝ):ℝ):ℂ) *
    (normalizedStationaryJet j f θ A * normalizedStationaryJet k g φ B)) *
      radialStationaryProfile Ψ (-((j:ℝ)+(k:ℝ)+1)) s
 theorem stationaryRadialCoefficient_derivatives {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (j k n : ℕ) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ {f g : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ {C E D A B : ℝ}, 0 ≤ C → 0 ≤ E → 1 ≤ D → 0 < A → 0 < B →
    D^2 ≤ A → D^2 ≤ B → ∀ θ φ : ℝ,
    (∀ l ≤ 2*j, ‖iteratedDeriv l f θ‖ ≤ C*D^l) →
    (∀ l ≤ 2*k, ‖iteratedDeriv l g φ‖ ≤ E*D^l) →
    ContDiff ℝ ∞ (stationaryRadialCoefficient Ψ j k f g θ φ A B) ∧
    tsupport (stationaryRadialCoefficient Ψ j k f g θ φ A B) ⊆ Icc (1/4:ℝ) 4 ∧
    ∀ l ≤ n, ∀ s, ‖iteratedDeriv l (stationaryRadialCoefficient Ψ j k f g θ φ A B) s‖ ≤
      H*C*E*(A^(-1/2:ℝ)*B^(-1/2:ℝ)) := by
  obtain ⟨P,hP,hp⟩ := radialStationaryProfile_derivatives hΨ hs (-((j:ℝ)+(k:ℝ)+1)) n
  let H := P*(directStationaryExpr j).cost*(directStationaryExpr k).cost
  have hj := (directStationaryExpr j).cost_nonneg
  have hk := (directStationaryExpr k).cost_nonneg
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  intro f g hf hg C E D A B hC hE hD hA hB hDA hDB θ φ hbf hbg
  refine ⟨contDiff_const.mul (radialStationaryProfile_contDiff hΨ hs _),
    tsupport_mul_subset_right.trans (radialStationaryProfile_tsupport hs _),?_⟩
  intro l hl s
  change ‖iteratedDeriv l (fun t =>
    (((A^(-1/2:ℝ)*B^(-1/2:ℝ):ℝ):ℂ) *
      (normalizedStationaryJet j f θ A * normalizedStationaryJet k g φ B)) *
        radialStationaryProfile Ψ (-((j:ℝ)+(k:ℝ)+1)) t) s‖ ≤ _
  rw [iteratedDeriv_const_mul_field]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hA _),abs_of_pos (Real.rpow_pos_of_pos hB _)]
  have hfj := normalizedStationaryJet_bound hf hC hD hA hDA j θ hbf
  have hgk := normalizedStationaryJet_bound hg hE hD hB hDB k φ hbg
  calc
    _ ≤ (A^(-1/2:ℝ)*B^(-1/2:ℝ))*
        (((directStationaryExpr j).cost*C)*((directStationaryExpr k).cost*E))*P := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul hfj hgk (norm_nonneg _) (mul_nonneg hj hC))
          (by positivity)) (hp l hl s) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [H]; ring
 theorem stationaryRadialCoefficient_kernel {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (j k : ℕ) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ {f g : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ {C E D R d₁ d₂ : ℝ}, 0 ≤ C → 0 ≤ E → 1 ≤ D → 0 < R → 0 < d₁ → 0 < d₂ →
    D^2 ≤ R*d₁ → D^2 ≤ R*d₂ → ∀ θ φ s₁ s₂ : ℝ,
    (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
    (∀ l ≤ 2*j, ‖iteratedDeriv l f θ‖ ≤ C*D^l) →
    (∀ l ≤ 2*k, ‖iteratedDeriv l g φ‖ ≤ E*D^l) →
    ‖radialPhaseIntegral (stationaryRadialCoefficient Ψ j k f g θ φ (R*d₁) (R*d₂))
      (R*(s₁*d₁+s₂*d₂))‖ ≤
      H*C*E*((R*d₁)^(-1/2:ℝ)*(R*d₂)^(-1/2:ℝ))/(1+R*|d₁-d₂|)^2 := by
  obtain ⟨H,hH,hh⟩ := stationaryRadialCoefficient_derivatives hΨ hs j k 2
  refine ⟨15*H,by positivity,?_⟩
  intro f g hf hg C E D R d₁ d₂ hC hE hD hR h1 h2 hDA hDB θ φ s₁ s₂ hs1 hs2 hbf hbg
  obtain ⟨ha,hsa,hba⟩ := hh hf hg hC hE hD (mul_pos hR h1) (mul_pos hR h2)
    hDA hDB θ φ hbf hbg
  have hb0 := hba 0 (by omega)
  simp only [iteratedDeriv_zero] at hb0
  have hx := angular_radial_kernel_bound ha hsa (C := H*C*E)
    (by positivity) (by positivity) hR.le h1.le h2.le hs1 hs2 hb0 (hba 2 le_rfl)
  apply hx.trans_eq
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryRadialScaling
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem stationary_radial_power (j k : ℕ) {s : ℝ} (hs : 0 < s) :
    (s^(-1/2:ℝ)*s^(-1/2:ℝ)) * ((s⁻¹)^j*(s⁻¹)^k) = s^(-((j:ℝ)+(k:ℝ)+1)) := by
  rw [← Real.rpow_add hs]
  have hj : (s⁻¹)^j = s^(-(j:ℝ)) := by rw [Real.rpow_neg hs.le,Real.rpow_natCast,inv_pow]
  have hk : (s⁻¹)^k = s^(-(k:ℝ)) := by rw [Real.rpow_neg hs.le,Real.rpow_natCast,inv_pow]
  rw [hj,hk,← Real.rpow_add hs,← Real.rpow_add hs]
  congr 1
  ring
 theorem stationaryRadialCoefficient_eq (Ψ : ℝ → ℝ) (j k : ℕ) (f g : ℝ → ℂ)
    (θ φ : ℝ) {A B s : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) :
    stationaryRadialCoefficient Ψ j k f g θ φ A B s =
      (Ψ s : ℂ) *
        (((A*s)^(-1/2:ℝ):ℝ):ℂ) * normalizedStationaryJet j f θ (A*s) *
        (((B*s)^(-1/2:ℝ):ℝ):ℂ) * normalizedStationaryJet k g φ (B*s) := by
  have hp := congrArg (fun t : ℝ => (t:ℂ)) (stationary_radial_power j k hs)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv] at hp
  simp only [stationaryRadialCoefficient,normalizedStationaryJet,radialStationaryProfile,
    Real.mul_rpow hA.le hs.le,Real.mul_rpow hB.le hs.le,Complex.ofReal_mul,
    mul_inv_rev,Complex.ofReal_inv,mul_pow]
  rw [← hp]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SignedStationaryExpansion
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff ComplexConjugate
public noncomputable def stationarySign (plus : Bool) : ℝ := if plus then 1 else -1
public noncomputable def signedStationaryTerm (plus : Bool) (j : ℕ) (f : ℝ → ℂ) (Λ : ℝ) : ℂ :=
  Complex.exp (Complex.I*((stationarySign plus*Λ:ℝ):ℂ)) *
    ((Λ^(-1/2:ℝ):ℝ):ℂ) * signedStationaryJet plus j f 0 Λ
 theorem fullCircleStationaryExpansion_signed {Λ : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    fullCircleStationaryExpansion Λ f n =
      (∑ j ∈ Finset.range (n+1), signedStationaryTerm true j f Λ) +
      (∑ j ∈ Finset.range (n+1), signedStationaryTerm false j f Λ) := by
  rw [fullCircleStationaryExpansion_operators hΛ hf]
  simp only [signedStationaryTerm,stationarySign,signedStationaryJet,normalizedStationaryJet,
    ↓reduceIte,Bool.false_eq_true,one_mul,neg_one_mul,
    map_mul,map_sum,map_pow,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,
    Complex.ofReal_neg,Finset.mul_sum,mul_assoc]
  simp [neg_mul,mul_neg]
 theorem signedStationaryJet_scale (plus : Bool) (j : ℕ) (f : ℝ → ℂ) (θ A s : ℝ) :
    signedStationaryJet plus j f θ (A*s) = ((s⁻¹:ℝ):ℂ)^j * signedStationaryJet plus j f θ A := by
  cases plus <;> simp only [signedStationaryJet,normalizedStationaryJet,↓reduceIte,
    Bool.false_eq_true,mul_inv_rev,Complex.ofReal_mul,mul_pow,map_mul,map_pow,Complex.conj_ofReal]
  all_goals ring
 theorem signedStationaryRadialCoefficient_eq (Ψ : ℝ → ℝ) (plus₁ plus₂ : Bool)
    (j k : ℕ) (f g : ℝ → ℂ) (θ φ : ℝ) {A B s : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) :
    signedStationaryRadialCoefficient Ψ plus₁ plus₂ j k f g θ φ A B s =
      (Ψ s : ℂ) * (((A*s)^(-1/2:ℝ):ℝ):ℂ) * signedStationaryJet plus₁ j f θ (A*s) *
        (((B*s)^(-1/2:ℝ):ℝ):ℂ) * signedStationaryJet plus₂ k g φ (B*s) := by
  have hp := congrArg (fun t : ℝ => (t:ℂ)) (stationary_radial_power j k hs)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv] at hp
  simp only [signedStationaryRadialCoefficient,radialStationaryProfile,
    signedStationaryJet_scale,Real.mul_rpow hA.le hs.le,Real.mul_rpow hB.le hs.le,
    Complex.ofReal_mul,Complex.ofReal_inv]
  rw [← hp]
  ring
 theorem signedStationaryTerm_product (Ψ : ℝ → ℝ) (plus₁ plus₂ : Bool)
    (j k : ℕ) (f g : ℝ → ℂ) {R d₁ d₂ s : ℝ}
    (hR : 0 < R) (h1 : 0 < d₁) (h2 : 0 < d₂) (hs : 0 < s) :
    (Ψ s : ℂ) * signedStationaryTerm plus₁ j f (R*d₁*s) *
      signedStationaryTerm plus₂ k g (R*d₂*s) =
      Complex.exp (Complex.I*((R*(stationarySign plus₁*d₁+stationarySign plus₂*d₂):ℝ):ℂ)*(s:ℂ)) *
        signedStationaryRadialCoefficient Ψ plus₁ plus₂ j k f g 0 0 (R*d₁) (R*d₂) s := by
  rw [signedStationaryRadialCoefficient_eq Ψ plus₁ plus₂ j k f g 0 0
    (mul_pos hR h1) (mul_pos hR h2) hs]
  have he : Complex.exp (Complex.I*((stationarySign plus₁*(R*d₁*s):ℝ):ℂ)) *
      Complex.exp (Complex.I*((stationarySign plus₂*(R*d₂*s):ℝ):ℂ)) =
      Complex.exp (Complex.I*((R*(stationarySign plus₁*d₁+stationarySign plus₂*d₂):ℝ):ℂ)*(s:ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold signedStationaryTerm
  rw [← he]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryProductIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def stationarySignedIndices (n : ℕ) : Finset (Bool × ℕ) :=
  Finset.univ ×ˢ Finset.range (n+1)
theorem fullCircleStationaryExpansion_sum {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) :
    fullCircleStationaryExpansion Λ f n =
      ∑ p ∈ stationarySignedIndices n, signedStationaryTerm p.1 p.2 f Λ := by
  rw [fullCircleStationaryExpansion_signed hΛ hf]
  simp [stationarySignedIndices,Finset.sum_product,add_comm]
theorem signedStationaryRadial_integrable {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (plus₁ plus₂ : Bool) (j k : ℕ) (f g : ℝ → ℂ) (θ φ A B ξ : ℝ) :
    Integrable (fun s : ℝ => Complex.exp (Complex.I*(ξ:ℂ)*(s:ℂ))*
      signedStationaryRadialCoefficient Ψ plus₁ plus₂ j k f g θ φ A B s) := by
  have hc : HasCompactSupport (radialStationaryProfile Ψ (-((j:ℝ)+(k:ℝ)+1))) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (radialStationaryProfile_tsupport hs _)
  have hcont : Continuous (signedStationaryRadialCoefficient Ψ plus₁ plus₂ j k f g θ φ A B) :=
    continuous_const.mul (radialStationaryProfile_contDiff hΨ hs _).continuous
  exact (((by fun_prop : Continuous (fun s : ℝ => Complex.exp (Complex.I*(ξ:ℂ)*(s:ℂ)))).mul hcont)).integrable_of_hasCompactSupport hc.mul_left.mul_left
theorem stationary_product_radial_integral {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) {R d₁ d₂ : ℝ} (hR : 0 < R) (h1 : 0 < d₁) (h2 : 0 < d₂) :
    R⁻¹ • (∫ r : ℝ, Ψ (r/R) •
      (fullCircleStationaryExpansion (r*d₁) f n * fullCircleStationaryExpansion (r*d₂) g n)) =
      ∑ p ∈ stationarySignedIndices n, ∑ q ∈ stationarySignedIndices n,
        radialPhaseIntegral (signedStationaryRadialCoefficient Ψ p.1 q.1 p.2 q.2 f g 0 0 (R*d₁) (R*d₂))
          (R*(stationarySign p.1*d₁+stationarySign q.1*d₂)) := by
  let H := fun (p q : Bool × ℕ) (s : ℝ) => Complex.exp
    (Complex.I*((R*(stationarySign p.1*d₁+stationarySign q.1*d₂):ℝ):ℂ)*(s:ℂ))*
      signedStationaryRadialCoefficient Ψ p.1 q.1 p.2 q.2 f g 0 0 (R*d₁) (R*d₂) s
  have he (s : ℝ) : Ψ s •
      (fullCircleStationaryExpansion (R*s*d₁) f n * fullCircleStationaryExpansion (R*s*d₂) g n) =
      ∑ p ∈ stationarySignedIndices n, ∑ q ∈ stationarySignedIndices n, H p q s := by
    by_cases hn : Ψ s = 0
    · simp [hn,H,signedStationaryRadialCoefficient,radialStationaryProfile]
    · have hsp : 0 < s := lt_trans (by norm_num : (0:ℝ) < 1/4) (hs s hn).1
      rw [fullCircleStationaryExpansion_sum hf (by positivity),
        fullCircleStationaryExpansion_sum hg (by positivity)]
      simp only [Complex.real_smul,Finset.mul_sum,Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      simpa only [H,mul_assoc,mul_right_comm R s] using
        signedStationaryTerm_product Ψ p.1 q.1 p.2 q.2 f g hR h1 h2 hsp
  have hi (p q : Bool × ℕ) : Integrable (H p q) :=
    signedStationaryRadial_integrable hΨ hs p.1 q.1 p.2 q.2 f g 0 0 (R*d₁) (R*d₂) _
  calc
    _ = ∫ s : ℝ, Ψ s •
        (fullCircleStationaryExpansion (R*s*d₁) f n * fullCircleStationaryExpansion (R*s*d₂) g n) := by
      have hh := Measure.integral_comp_mul_left
        (fun r : ℝ => Ψ (r/R) •
          (fullCircleStationaryExpansion (r*d₁) f n * fullCircleStationaryExpansion (r*d₂) g n)) R
      simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,abs_of_pos (inv_pos.mpr hR)] using hh.symm
    _ = ∫ s : ℝ, ∑ p ∈ stationarySignedIndices n, ∑ q ∈ stationarySignedIndices n, H p q s := by
      simp_rw [he]
    _ = _ := by
      rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hi p q))]
      apply Finset.sum_congr rfl
      intro p hp
      rw [integral_finsetSum _ (fun q _ => hi p q)]
      rfl
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryProductKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem stationary_product_radial_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) (n : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {f g : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ {C E D R d₁ d₂ : ℝ}, 0 ≤ C → 0 ≤ E → 1 ≤ D → 0 < R → 0 < d₁ → 0 < d₂ →
    D^2 ≤ R*d₁ → D^2 ≤ R*d₂ →
    (∀ l ≤ 2*n, ∀ t, ‖iteratedDeriv l f t‖ ≤ C*D^l) →
    (∀ l ≤ 2*n, ∀ t, ‖iteratedDeriv l g t‖ ≤ E*D^l) →
    ‖R⁻¹ • (∫ r : ℝ, Ψ (r/R) •
      (fullCircleStationaryExpansion (r*d₁) f n * fullCircleStationaryExpansion (r*d₂) g n))‖ ≤
      H*C*E*((R*d₁)^(-1/2:ℝ)*(R*d₂)^(-1/2:ℝ))/(1+R*|d₁-d₂|)^2 := by
  choose H hH hb using fun j k => signedStationaryRadial_kernel hΨ hs j k
  let Htot := ∑ p ∈ stationarySignedIndices n, ∑ q ∈ stationarySignedIndices n, H p.2 q.2
  refine ⟨Htot,Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ => hH p.2 q.2)),?_⟩
  intro f g hf hg C E D R d₁ d₂ hC hE hD hR h1 h2 hDA hDB hbf hbg
  rw [stationary_product_radial_integral hΨ hs hf hg n hR h1 h2]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ stationarySignedIndices n, ∑ q ∈ stationarySignedIndices n,
        H p.2 q.2*C*E*((R*d₁)^(-1/2:ℝ)*(R*d₂)^(-1/2:ℝ))/(1+R*|d₁-d₂|)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro q hq
      have hj : p.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
      have hk : q.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hq).2)
      exact hb p.2 q.2 hf hg hC hE hD hR h1 h2 hDA hDB p.1 q.1 0 0
        (stationarySign p.1) (stationarySign q.1)
        (by cases p.1 <;> simp [stationarySign]) (by cases q.1 <;> simp [stationarySign])
        (fun l hl => hbf l (hl.trans (Nat.mul_le_mul_left 2 hj)))
        (fun l hl => hbg l (hl.trans (Nat.mul_le_mul_left 2 hk)))
    _ = _ := by simp only [Htot,Finset.sum_mul,Finset.sum_div]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualStationaryProductKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem uniform_actual_stationary_product_kernel {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ) (x y : Fin 2 → Plane),
    (∀ l, ‖hsp l (x l)‖ ≤ 1) → (∀ l, ‖hsp l (y l)‖ ≤ 1) →
    ∀ v bdepth : ℝ, (∀ l, (2:ℝ)^(-bdepth) ≤ ‖x l-y l‖) →
    (∀ l, sourceSymbolScale N sig L^2 ≤ (2:ℝ)^v*‖x l-y l‖) →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    ‖angularStationarySpatialKernel (β 0) (β 1) n v Ψ ![x 0,y 0,x 1,y 1]‖ ≤
      H*(2:ℝ)^(-(v-bdepth))/(1+(2:ℝ)^v*|‖x 0-y 0‖-‖x 1-y 1‖|)^2 := by
  obtain ⟨H,hH,hkernel⟩ := stationary_product_radial_bound hΨ hs n
  obtain ⟨C,hC,N₀,h₀⟩ := uniform_actual_pair_derivatives hsig K (2*n)
  refine ⟨H*C*C,by positivity,N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i hsp x y hx hy v bdepth hd hD
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N (lam l) sig (J l) (i l) (hsp l)
  let f := fun l t => β l (x l) (sourceUnitDirection t)*conj (β l (y l) (sourceUnitDirection t))
  have hp (l : Fin 2) := h₀ N hN (S l) (b l) (k l) (hcard l) (hK l) L (hL l)
    (Q l) (hQ l) (ρ l) (m l) (lam l) (J l) (i l) (hsp l) (x l) (y l) (hx l) (hy l)
  have hfs (l : Fin 2) : ContDiff ℝ ∞ (fun t => f l (t+angularPairAngle (x l) (y l))) :=
    (hp l).1.comp (contDiff_id.add contDiff_const)
  have hbs (l : Fin 2) (j : ℕ) (hj : j ≤ 2*n) (t : ℝ) :
      ‖iteratedDeriv j (fun u => f l (u+angularPairAngle (x l) (y l))) t‖ ≤ C*sourceSymbolScale N sig L^j := by
    rw [iteratedDeriv_comp_add_const]
    exact (hp l).2 j hj _
  have hpos (l : Fin 2) : 0 < ‖x l-y l‖ := (by positivity : (0:ℝ) < (2:ℝ)^(-bdepth)).trans_le (hd l)
  have he := hkernel (hfs 0) (hfs 1) hC hC (sourceSymbolScale_one_le N hsig.le L)
    (by positivity : (0:ℝ) < (2:ℝ)^v) (hpos 0) (hpos 1) (hD 0) (hD 1) (hbs 0) (hbs 1)
  apply he.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (stationary_pair_dyadic_gain (hd 0) (hd 1)) (by positivity)
theorem sourceSymbolScale_far_frequency_le {sig : ℝ} (hsig : 0 ≤ sig)
    (N L : ℕ) {v h L₀ d : ℝ} (hv : v-h = 2*L₀)
    (hLL : (L:ℝ) ≤ L₀) (hL₀ : 10*sig*(N:ℝ) ≤ L₀)
    (hd : 4*(2:ℝ)^(-h) ≤ d) : sourceSymbolScale N sig L^2 ≤ (2:ℝ)^v*d := by
  have hfreq : (2:ℝ)^(2*L₀) ≤ (2:ℝ)^v*d := by
    simpa only [mul_one] using far_bump_frequency hv hd (by norm_num : (1/4:ℝ) ≤ 1)
  have hp : 0 < (2:ℝ)^v*d := (by positivity : (0:ℝ) < (2:ℝ)^(2*L₀)).trans_le hfreq
  have he := (actual_far_stationary_slack hsig N L hLL hL₀ hfreq).2
  have hpow : ((2:ℝ)^N)^(-18*sig) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
  simpa only [one_mul] using (div_le_iff₀ hp).mp (he.trans hpow)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SingleStationaryRadial
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def singleStationaryRadialCoefficient (Ψ : ℝ → ℝ) (plus : Bool)
    (j : ℕ) (f : ℝ → ℂ) (θ A : ℝ) (s : ℝ) : ℂ :=
  (((A^(-1/2:ℝ):ℝ):ℂ) * signedStationaryJet plus j f θ A) *
    radialStationaryProfile Ψ (-((j:ℝ)+1/2)) s
 theorem singleStationaryRadial_derivatives {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (j n : ℕ) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ {C D A : ℝ}, 0 ≤ C → 1 ≤ D → 0 < A →
    D^2 ≤ A → ∀ plus : Bool, ∀ θ : ℝ,
    (∀ l ≤ 2*j, ∀ t, ‖iteratedDeriv l f t‖ ≤ C*D^l) →
    ContDiff ℝ ∞ (singleStationaryRadialCoefficient Ψ plus j f θ A) ∧
    tsupport (singleStationaryRadialCoefficient Ψ plus j f θ A) ⊆ Icc (1/4:ℝ) 4 ∧
    ∀ l ≤ n, ∀ s, ‖iteratedDeriv l (singleStationaryRadialCoefficient Ψ plus j f θ A) s‖ ≤
      H*C*A^(-1/2:ℝ) := by
  obtain ⟨P,hP,hp⟩ := radialStationaryProfile_derivatives hΨ hs (-((j:ℝ)+1/2)) n
  have hj := (directStationaryExpr j).cost_nonneg
  refine ⟨P*(directStationaryExpr j).cost,by positivity,?_⟩
  intro f hf C D A hC hD hA hDA plus θ hb
  refine ⟨contDiff_const.mul (radialStationaryProfile_contDiff hΨ hs _),
    tsupport_mul_subset_right.trans (radialStationaryProfile_tsupport hs _),?_⟩
  intro l hl s
  change ‖iteratedDeriv l (fun t =>
    (((A^(-1/2:ℝ):ℝ):ℂ) * signedStationaryJet plus j f θ A) *
      radialStationaryProfile Ψ (-((j:ℝ)+1/2)) t) s‖ ≤ _
  rw [iteratedDeriv_const_mul_field]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hA _)]
  calc
    _ ≤ A^(-1/2:ℝ)*((directStationaryExpr j).cost*C)*P := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left (signedStationaryJet_bound hf hC hD hA hDA plus j θ hb)
          (by positivity)) (hp l hl s) (norm_nonneg _) (by positivity)
    _ = _ := by ring
 theorem singleStationaryRadial_noncomparable {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (j n : ℕ) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ {C D R large small t sign : ℝ},
    0 ≤ C → 1 ≤ D → 0 < R → 0 < large → 2*small ≤ large → |t| ≤ small →
    (sign = 1 ∨ sign = -1) → D^2 ≤ R*large → ∀ plus : Bool, ∀ θ : ℝ,
    (∀ l ≤ 2*j, ∀ u, ‖iteratedDeriv l f u‖ ≤ C*D^l) →
    ‖radialPhaseIntegral (singleStationaryRadialCoefficient Ψ plus j f θ (R*large))
      (R*(sign*large+t))‖ ≤ H*C*(R*large)^(-1/2:ℝ)/(R*large/2)^n := by
  obtain ⟨H,hH,hh⟩ := singleStationaryRadial_derivatives hΨ hs j n
  refine ⟨H*(15/4),by positivity,?_⟩
  intro f hf C D R large small t sign hC hD hR hl hsep ht hsign hDA plus θ hb
  obtain ⟨ha,hsa,hba⟩ := hh hf hC hD (mul_pos hR hl) hDA plus θ hb
  have hfreq : R*large/2 ≤ |R*(sign*large+t)| := by
    rw [abs_mul,abs_of_pos hR]
    have hx := mul_le_mul_of_nonneg_left (noncomparable_radial_frequency hsep ht hsign) hR.le
    linarith
  have hpos : 0 < R*large/2 := by positivity
  have hne : R*(sign*large+t) ≠ 0 := abs_pos.mp (hpos.trans_le hfreq)
  have hx := radialPhaseIntegral_nonzero ha hsa (by norm_num) hne n (hba n le_rfl)
  apply hx.trans
  have hnum : H*C*(R*large)^(-1/2:ℝ)*((4:ℝ)-1/4) =
      (H*(15/4))*C*(R*large)^(-1/2:ℝ) := by ring
  rw [hnum]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hpos n)
    (pow_le_pow_left₀ hpos.le hfreq n)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SingleStationaryIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem singleStationaryRadialCoefficient_eq (Ψ : ℝ → ℝ) (plus : Bool)
    (j : ℕ) (f : ℝ → ℂ) (θ : ℝ) {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    singleStationaryRadialCoefficient Ψ plus j f θ A s =
      (Ψ s : ℂ) * (((A*s)^(-1/2:ℝ):ℝ):ℂ) * signedStationaryJet plus j f θ (A*s) := by
  have hj : (s⁻¹)^j = s^(-(j:ℝ)) := by
    rw [Real.rpow_neg hs.le,Real.rpow_natCast,inv_pow]
  have hp : s^(-((j:ℝ)+1/2)) = s^(-1/2:ℝ)*(s⁻¹)^j := by
    rw [hj,← Real.rpow_add hs]
    congr 1
    ring
  simp only [singleStationaryRadialCoefficient,radialStationaryProfile,
    signedStationaryJet_scale,Real.mul_rpow hA.le hs.le,Complex.ofReal_mul,hp]
  push_cast
  ring
theorem singleStationaryRadial_integrable {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (plus : Bool) (j : ℕ) (f : ℝ → ℂ) (θ A ξ : ℝ) :
    Integrable (fun s : ℝ => Complex.exp (Complex.I*(ξ:ℂ)*(s:ℂ))*
      singleStationaryRadialCoefficient Ψ plus j f θ A s) := by
  have hc : HasCompactSupport (radialStationaryProfile Ψ (-((j:ℝ)+1/2))) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (radialStationaryProfile_tsupport hs _)
  have hcont : Continuous (singleStationaryRadialCoefficient Ψ plus j f θ A) :=
    continuous_const.mul (radialStationaryProfile_contDiff hΨ hs _).continuous
  exact ((by fun_prop : Continuous (fun s : ℝ => Complex.exp (Complex.I*(ξ:ℂ)*(s:ℂ)))).mul
    hcont).integrable_of_hasCompactSupport hc.mul_left.mul_left
theorem stationary_single_radial_integral {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) {R large : ℝ}
    (hR : 0 < R) (hl : 0 < large) (t : ℝ) :
    R⁻¹ • (∫ r : ℝ, Ψ (r/R) • (fullCircleStationaryExpansion (r*large) f n *
      Complex.exp (Complex.I*(r:ℂ)*(t:ℂ)))) =
    ∑ p ∈ stationarySignedIndices n,
      radialPhaseIntegral (singleStationaryRadialCoefficient Ψ p.1 p.2 f 0 (R*large))
        (R*(stationarySign p.1*large+t)) := by
  let H := fun (p : Bool × ℕ) (s : ℝ) =>
    Complex.exp (Complex.I*((R*(stationarySign p.1*large+t):ℝ):ℂ)*(s:ℂ))*
      singleStationaryRadialCoefficient Ψ p.1 p.2 f 0 (R*large) s
  have he (s : ℝ) : Ψ s • (fullCircleStationaryExpansion (R*s*large) f n *
      Complex.exp (Complex.I*((R*s:ℝ):ℂ)*(t:ℂ))) =
      ∑ p ∈ stationarySignedIndices n, H p s := by
    by_cases hn : Ψ s = 0
    · simp [hn,H,singleStationaryRadialCoefficient,radialStationaryProfile]
    · have hsp : 0 < s := lt_trans (by norm_num : (0:ℝ) < 1/4) (hs s hn).1
      rw [fullCircleStationaryExpansion_sum hf (by positivity)]
      simp only [Complex.real_smul,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [H]
      rw [singleStationaryRadialCoefficient_eq Ψ p.1 p.2 f 0 (mul_pos hR hl) hsp]
      have hex : Complex.exp (Complex.I*((stationarySign p.1*(R*s*large):ℝ):ℂ)) *
          Complex.exp (Complex.I*((R*s:ℝ):ℂ)*(t:ℂ)) =
          Complex.exp (Complex.I*((R*(stationarySign p.1*large+t):ℝ):ℂ)*(s:ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      unfold signedStationaryTerm
      rw [← hex]
      simp only [mul_assoc]
      ring_nf
  calc
    _ = ∫ s : ℝ, Ψ s • (fullCircleStationaryExpansion (R*s*large) f n *
        Complex.exp (Complex.I*((R*s:ℝ):ℂ)*(t:ℂ))) := by
      have hh := Measure.integral_comp_mul_left (fun r : ℝ => Ψ (r/R) •
        (fullCircleStationaryExpansion (r*large) f n * Complex.exp (Complex.I*(r:ℂ)*(t:ℂ)))) R
      simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,abs_of_pos (inv_pos.mpr hR)] using hh.symm
    _ = ∫ s : ℝ, ∑ p ∈ stationarySignedIndices n, H p s := by simp_rw [he]
    _ = _ := by
      rw [integral_finsetSum _ (fun p _ => singleStationaryRadial_integrable hΨ hs p.1 p.2 f 0 (R*large) _)]
      rfl
theorem stationary_single_radial_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) (n q : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {C D R large small t : ℝ}, 0 ≤ C → 1 ≤ D → 0 < R → 0 < large →
    2*small ≤ large → |t| ≤ small → D^2 ≤ R*large →
    (∀ l ≤ 2*n, ∀ u, ‖iteratedDeriv l f u‖ ≤ C*D^l) →
    ‖R⁻¹ • (∫ r : ℝ, Ψ (r/R) • (fullCircleStationaryExpansion (r*large) f n *
      Complex.exp (Complex.I*(r:ℂ)*(t:ℂ))))‖ ≤
      H*C*(R*large)^(-1/2:ℝ)/(R*large/2)^q := by
  choose H hH hb using fun j => singleStationaryRadial_noncomparable hΨ hs j q
  refine ⟨∑ p ∈ stationarySignedIndices n, H p.2,
    Finset.sum_nonneg (fun p _ => hH p.2),?_⟩
  intro f hf C D R large small t hC hD hR hl hsep ht hDA hbf
  rw [stationary_single_radial_integral hΨ hs hf n hR hl t]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ stationarySignedIndices n, H p.2*C*(R*large)^(-1/2:ℝ)/(R*large/2)^q := by
      apply Finset.sum_le_sum
      intro p hp
      have hj : p.2 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
      exact hb p.2 hf hC hD hR hl hsep ht
        (by cases p.1 <;> simp [stationarySign]) hDA p.1 0
        (fun l hl => hbf l (hl.trans (Nat.mul_le_mul_left 2 hj)))
    _ = _ := by simp only [Finset.sum_mul,Finset.sum_div]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SingleStationaryAngular
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem stationary_single_angular_integral {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) {R large : ℝ}
    (hR : 0 < R) (hl : 0 < large) (g : UnitCircle → ℂ)
    (hg : Measurable g) {E : ℝ} (hE : 0 ≤ E) (hb : ∀ u, ‖g u‖ ≤ E)
    (t : UnitCircle → ℝ) (ht : Measurable t) :
    R⁻¹ • (∫ r : ℝ, Ψ (r/R) • (fullCircleStationaryExpansion (r*large) f n *
      (∫ u, Complex.exp (Complex.I*(r:ℂ)*(t u:ℂ))*g u ∂sourceArcLength))) =
    ∫ u, (∑ p ∈ stationarySignedIndices n,
      radialPhaseIntegral (singleStationaryRadialCoefficient Ψ p.1 p.2 f 0 (R*large))
        (R*(stationarySign p.1*large+t u)))*g u ∂sourceArcLength := by
  let a := fun p : Bool × ℕ => singleStationaryRadialCoefficient Ψ p.1 p.2 f 0 (R*large)
  let H := fun (p : Bool × ℕ) (s : ℝ) (u : UnitCircle) =>
    (Complex.exp (Complex.I*((R*(stationarySign p.1*large+t u):ℝ):ℂ)*(s:ℂ))*a p s)*g u
  have ha (p : Bool × ℕ) : Continuous (a p) :=
    continuous_const.mul (radialStationaryProfile_contDiff hΨ hs _).continuous
  have hsa (p : Bool × ℕ) : tsupport (a p) ⊆ Icc (1/4:ℝ) 4 :=
    tsupport_mul_subset_right.trans (radialStationaryProfile_tsupport hs _)
  have hi (p : Bool × ℕ) : Integrable (fun z : ℝ × UnitCircle => H p z.1 z.2)
      (volume.prod sourceArcLength) := by
    have hc : HasCompactSupport (a p) := isCompact_Icc.of_isClosed_subset isClosed_closure (hsa p)
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous (ha p)
    apply compact_finite_spatial_integrable volume sourceArcLength measurableSet_Icc
      isCompact_Icc.measure_lt_top (by dsimp [H]; fun_prop)
      (mul_nonneg ((norm_nonneg (a p 0)).trans (hC 0)) hE)
    · intro z
      have hn : ‖Complex.exp (Complex.I*((R*(stationarySign p.1*large+t z.2):ℝ):ℂ)*(z.1:ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      dsimp [H]
      simp only [norm_mul,hn,one_mul]
      exact mul_le_mul (hC z.1) (hb z.2) (norm_nonneg _) ((norm_nonneg (a p 0)).trans (hC 0))
    · intro z hz
      apply hsa p
      apply subset_closure
      change a p z.1 ≠ 0
      intro he
      exact hz (by simp [H,he])
  have he (s : ℝ) (u : UnitCircle) :
      Ψ s • (fullCircleStationaryExpansion (R*s*large) f n *
        (Complex.exp (Complex.I*((R*s:ℝ):ℂ)*(t u:ℂ))*g u)) =
      ∑ p ∈ stationarySignedIndices n, H p s u := by
    by_cases hn : Ψ s = 0
    · simp [hn,H,a,singleStationaryRadialCoefficient,radialStationaryProfile]
    · have hsp : 0 < s := lt_trans (by norm_num : (0:ℝ) < 1/4) (hs s hn).1
      rw [fullCircleStationaryExpansion_sum hf (by positivity)]
      simp only [Complex.real_smul,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [H,a]
      rw [singleStationaryRadialCoefficient_eq Ψ p.1 p.2 f 0 (mul_pos hR hl) hsp]
      have hex : Complex.exp (Complex.I*((stationarySign p.1*(R*s*large):ℝ):ℂ)) *
          Complex.exp (Complex.I*((R*s:ℝ):ℂ)*(t u:ℂ)) =
          Complex.exp (Complex.I*((R*(stationarySign p.1*large+t u):ℝ):ℂ)*(s:ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      unfold signedStationaryTerm
      rw [← hex]
      simp only [mul_assoc]
      ring_nf
  calc
    _ = ∫ s : ℝ, Ψ s • (fullCircleStationaryExpansion (R*s*large) f n *
        (∫ u, Complex.exp (Complex.I*((R*s:ℝ):ℂ)*(t u:ℂ))*g u ∂sourceArcLength)) := by
      have hh := Measure.integral_comp_mul_left (fun r : ℝ => Ψ (r/R) •
        (fullCircleStationaryExpansion (r*large) f n *
          (∫ u, Complex.exp (Complex.I*(r:ℂ)*(t u:ℂ))*g u ∂sourceArcLength))) R
      simpa only [mul_div_cancel_left₀ _ hR.ne',abs_of_pos hR,abs_of_pos (inv_pos.mpr hR)] using hh.symm
    _ = ∫ s : ℝ, ∫ u, ∑ p ∈ stationarySignedIndices n, H p s u ∂sourceArcLength := by
      simp_rw [← he,integral_smul,integral_const_mul]
    _ = ∫ u, (∫ s : ℝ, ∑ p ∈ stationarySignedIndices n, H p s u) ∂sourceArcLength :=
      integral_integral_swap (integrable_finsetSum _ (fun p _ => hi p))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [integral_finsetSum _ (fun p _ =>
        (singleStationaryRadial_integrable hΨ hs p.1 p.2 f 0 (R*large) _).mul_const (g u))]
      simp only [H,integral_mul_const,Finset.sum_mul]
      rfl
theorem stationary_single_angular_bound {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) (n q : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {C D R large small : ℝ}, 0 ≤ C → 1 ≤ D → 0 < R → 0 < large →
    2*small ≤ large → D^2 ≤ R*large →
    (∀ l ≤ 2*n, ∀ u, ‖iteratedDeriv l f u‖ ≤ C*D^l) →
    ∀ (g : UnitCircle → ℂ), Measurable g → ∀ {E : ℝ}, 0 ≤ E → (∀ u, ‖g u‖ ≤ E) →
    ∀ (t : UnitCircle → ℝ), Measurable t → (∀ u, |t u| ≤ small) →
    ‖R⁻¹ • (∫ r : ℝ, Ψ (r/R) • (fullCircleStationaryExpansion (r*large) f n *
      (∫ u, Complex.exp (Complex.I*(r:ℂ)*(t u:ℂ))*g u ∂sourceArcLength)))‖ ≤
      H*C*E*(R*large)^(-1/2:ℝ)/(R*large/2)^q := by
  obtain ⟨H,hH,hb⟩ := stationary_single_radial_bound hΨ hs n q
  refine ⟨H*sourceArcLength.real univ,by positivity,?_⟩
  intro f hf C D R large small hC hD hR hl hsep hDA hbf g hg E hE hbg t ht hbt
  rw [stationary_single_angular_integral hΨ hs hf n hR hl g hg hE hbg t ht]
  have hbound (u : UnitCircle) :
      ‖(∑ p ∈ stationarySignedIndices n,
        radialPhaseIntegral (singleStationaryRadialCoefficient Ψ p.1 p.2 f 0 (R*large))
          (R*(stationarySign p.1*large+t u)))*g u‖ ≤
        (H*C*(R*large)^(-1/2:ℝ)/(R*large/2)^q)*E := by
    rw [norm_mul,← stationary_single_radial_integral hΨ hs hf n hR hl (t u)]
    exact mul_le_mul (hb hf hC hD hR hl hsep (hbt u) hDA hbf) (hbg u) (norm_nonneg _) (by positivity)
  have hh := norm_integral_le_of_norm_le_const (μ := sourceArcLength) (Filter.Eventually.of_forall hbound)
  apply hh.trans_eq
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualSingleStationaryKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
public noncomputable def angularSingleStationaryKernel (β γ : Plane → UnitCircle → ℂ)
    (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ) (x : Fin 4 → Plane) : ℂ :=
  ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
    (angularPairStationary β n (x 0) (x 1) r *
      angularPairCircleIntegral γ (x 2) (x 3) r))
theorem unit_direction_inner_bound (u : UnitCircle) (z : Plane) :
    |inner ℝ (u:Plane) z| ≤ ‖z‖ := by
  simpa only [u.property,one_mul] using abs_real_inner_le_norm (u:Plane) z
theorem uniform_actual_single_stationary_kernel {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {sig : ℝ} (hsig : 0 < sig) (K n q : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ) (x y : Fin 2 → Plane),
    (∀ l, ‖hsp l (x l)‖ ≤ 1) → (∀ l, ‖hsp l (y l)‖ ≤ 1) →
    ∀ v : ℝ, 0 < ‖x 0-y 0‖ → 2*‖x 1-y 1‖ ≤ ‖x 0-y 0‖ →
    sourceSymbolScale N sig L^2 ≤ (2:ℝ)^v*‖x 0-y 0‖ →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    ‖angularSingleStationaryKernel (β 0) (β 1) n v Ψ ![x 0,y 0,x 1,y 1]‖ ≤
      H*((2:ℝ)^v*‖x 0-y 0‖)^(-1/2:ℝ)/((2:ℝ)^v*‖x 0-y 0‖/2)^q := by
  obtain ⟨H,hH,hkernel⟩ := stationary_single_angular_bound hΨ hs n q
  obtain ⟨C,hC,N₀,h₀⟩ := uniform_actual_pair_derivatives hsig K (2*n)
  let B := symbolDerivativeConstant K^K
  have hB : 0 ≤ B := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  refine ⟨H*C*B^2,by positivity,N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i hsp x y hx hy v hl hsep hD
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N (lam l) sig (J l) (i l) (hsp l)
  let f := fun t => β 0 (x 0) (sourceUnitDirection t)*conj (β 0 (y 0) (sourceUnitDirection t))
  have hp := h₀ N hN (S 0) (b 0) (k 0) (hcard 0) (hK 0) L (hL 0)
    (Q 0) (hQ 0) (ρ 0) (m 0) (lam 0) (J 0) (i 0) (hsp 0) (x 0) (y 0) (hx 0) (hy 0)
  have hfs : ContDiff ℝ ∞ (fun t => f (t+angularPairAngle (x 0) (y 0))) :=
    hp.1.comp (contDiff_id.add contDiff_const)
  have hbs (j : ℕ) (hj : j ≤ 2*n) (t : ℝ) :
      ‖iteratedDeriv j (fun u => f (u+angularPairAngle (x 0) (y 0))) t‖ ≤ C*sourceSymbolScale N sig L^j := by
    rw [iteratedDeriv_comp_add_const]
    exact hp.2 j hj _
  let g := fun u => β 1 (x 1) u*conj (β 1 (y 1) u)
  have hg : Measurable g := by
    have hc (z : Plane) : Continuous (β 1 z) :=
      inheritedCircleSymbol_continuous _ _ _ _ (hQ 1) _ _ _ _ _ _ _ _ z
    exact ((hc (x 1)).mul (Complex.continuous_conj.comp (hc (y 1)))).measurable
  have hbg (u : UnitCircle) : ‖g u‖ ≤ B^2 := by
    have hbx := inheritedCircleSymbol_norm_le (S 1) (b 1) (k 1) (Q 1) (hQ 1)
      (ρ 1) (m 1) N (lam 1) sig (J 1) (i 1) (hsp 1) K (hK 1) (x 1) (hx 1) u
    have hby := inheritedCircleSymbol_norm_le (S 1) (b 1) (k 1) (Q 1) (hQ 1)
      (ρ 1) (m 1) N (lam 1) sig (J 1) (i 1) (hsp 1) K (hK 1) (y 1) (hy 1) u
    simpa only [g,norm_mul,Complex.norm_conj,pow_two] using
      mul_le_mul hbx hby (norm_nonneg _) hB
  exact hkernel hfs hC (sourceSymbolScale_one_le N hsig.le L)
    (by positivity : (0:ℝ) < (2:ℝ)^v) hl hsep hD hbs g hg (sq_nonneg B) hbg
    (fun u : UnitCircle => inner ℝ (u:Plane) (x 1-y 1)) (by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop))
    (fun u => unit_direction_inner_bound u _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NoncomparablePower
section
namespace OAI
namespace PlanarFalconer
theorem noncomparable_power_absorption {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ∃ q : ℕ, ∀ H : ℝ, 0 ≤ H → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ A : ℝ, ((2:ℝ)^N)^c ≤ A →
      H*A^(-1/2:ℝ)/(A/2)^q ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((T+1)/c)
  have hq' : T+1 < (q:ℝ)*c := (div_lt_iff₀ hc).mp hq
  refine ⟨q,?_⟩
  intro H hH
  obtain ⟨N₀,h₀⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (H*2^q)
  refine ⟨N₀,?_⟩
  intro N hN A hA
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hA1 : 1 ≤ A := (Real.one_le_rpow hR hc.le).trans hA
  have hAp : 0 < A := zero_lt_one.trans_le hA1
  have hconst : H*2^q ≤ (2:ℝ)^N := by simpa using h₀ N hN
  have hgain : A^(-1/2:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA1 (by norm_num)
  calc
    _ ≤ H/(A/2)^q := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa using mul_le_mul_of_nonneg_left hgain hH
    _ = (H*2^q)/A^q := by rw [div_pow,div_div_eq_mul_div]
    _ ≤ ((2:ℝ)^N)/(((2:ℝ)^N)^c)^q :=
      div_le_div₀ (by positivity) hconst (by positivity) (pow_le_pow_left₀ (by positivity) hA q)
    _ = ((2:ℝ)^N)^(1-c*(q:ℝ)) := by
      rw [← Real.rpow_mul_natCast hRp.le]
      nth_rw 1 [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_sub hRp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by nlinarith)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualNoncomparableMain
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem uniform_actual_noncomparable_main {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {sig T : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ) (x y : Fin 2 → Plane),
    (∀ l, ‖hsp l (x l)‖ ≤ 1) → (∀ l, ‖hsp l (y l)‖ ≤ 1) →
    ∀ v h L₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    4*(2:ℝ)^(-h) ≤ ‖x 0-y 0‖ → 2*‖x 1-y 1‖ ≤ ‖x 0-y 0‖ →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    ‖angularSingleStationaryKernel (β 0) (β 1) n v Ψ ![x 0,y 0,x 1,y 1]‖ ≤
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨q,hq⟩ := noncomparable_power_absorption (by positivity : 0 < 20*sig) T
  obtain ⟨H,hH,N₁,h₁⟩ := uniform_actual_single_stationary_kernel hΨ hs hsig K n q
  obtain ⟨N₂,h₂⟩ := hq H hH
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i hsp x y hx hy
    v h L₀ hv hLL hL₀ hd hsep
  have hpos : 0 < ‖x 0-y 0‖ := (by positivity : 0 < 4*(2:ℝ)^(-h)).trans_le hd
  have hD := sourceSymbolScale_far_frequency_le hsig.le N L hv hLL hL₀ hd
  have he := h₁ N ((le_max_left _ _).trans hN) S b k hcard hK L hL Q hQ
    ρ m lam J i hsp x y hx hy v hpos hsep hD
  apply he.trans
  apply h₂ N ((le_max_right _ _).trans hN)
  have hf : (2:ℝ)^(2*L₀) ≤ (2:ℝ)^v*‖x 0-y 0‖ := by
    simpa only [mul_one] using far_bump_frequency hv hd (by norm_num : (1/4:ℝ) ≤ 1)
  apply le_trans _ hf
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ActualSingleRadialError
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem uniform_actual_single_radial_error {sig T : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → ∀ x y : Fin 2 → Plane,
    (∀ l, ‖hsp l (x l)‖ ≤ 1) → (∀ l, ‖hsp l (y l)‖ ≤ 1) →
    ∀ v h L₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    (4*(2:ℝ)^(-h) ≤ ‖x 0-y 0‖) → ∀ θ : Fin 2 → ℝ,
    (∀ l, x l-y l = ‖x l-y l‖ • sourceDirection (θ l)) →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    let E := fun l r => fullCircleStationaryExpansion (r*‖x l-y l‖)
      (fun t => β l (x l) (sourceUnitDirection (t+θ l))*
        conj (β l (y l) (sourceUnitDirection (t+θ l)))) n
    ‖((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
        (angularPairCircleIntegral (β 0) (x 0) (y 0) r *
         angularPairCircleIntegral (β 1) (x 1) (y 1) r)) -
      ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • (E 0 r*angularPairCircleIntegral (β 1) (x 1) (y 1) r))‖ ≤
      ((2:ℝ)^N)^(-T) := by
  let C := sourceArcLength.real univ*(symbolDerivativeConstant K^K)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨n,N₁,h₁⟩ := uniform_actual_far_circle_expansion (T := max T 0+1) hsig K
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (4*W*(2*C+1))
  refine ⟨n,max N₁ N₂,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm x y hx hy
    v h L₀ hv hLL hL₀ hd θ hθ
  dsimp only
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N (lam l) sig (J l) (i l) (hsp l)
  let E := fun l r => fullCircleStationaryExpansion (r*‖x l-y l‖)
    (fun t => β l (x l) (sourceUnitDirection (t+θ l))*conj (β l (y l) (sourceUnitDirection (t+θ l)))) n
  let ε := ((2:ℝ)^N)^(-(max T 0+1))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have heone : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith [le_max_right T 0])
  have hβ (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ (hm l)
  have hb (l : Fin 2) (r : ℝ) : ‖angularPairCircleIntegral (β l) (x l) (y l) r‖ ≤ C :=
    angularPairCircleIntegral_norm_le (β l) (x l) (y l)
      (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K)
      (inheritedCircleSymbol_norm_le _ _ _ _ (hQ l) _ _ _ _ _ _ _ _ K (hK l) _ (hx l))
      (inheritedCircleSymbol_norm_le _ _ _ _ (hQ l) _ _ _ _ _ _ _ _ K (hK l) _ (hy l)) r
  have he (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :
      ‖angularPairCircleIntegral (β 0) (x 0) (y 0) r-E 0 r‖ ≤ ε := by
    have hrid : (2:ℝ)^v*(r/(2:ℝ)^v) = r := by field_simp
    have hexp := h₁ N ((le_max_left _ _).trans hN) (S 0) (b 0) (k 0) (hcard 0) (hK 0)
      L hLN (hL 0) (Q 0) (hQ 0) (ρ 0) (m 0) (lam 0) (J 0) (i 0) (hsp 0) (x 0) (y 0)
      (hx 0) (hy 0) v h L₀ (r/(2:ℝ)^v) (θ 0) hv hLL hL₀ hd (hs _ hr).1.le (hθ 0)
    dsimp only at hexp
    rw [hrid] at hexp
    have hf := far_bump_frequency hv hd (hs _ hr).1.le
    rw [hrid] at hf
    have hΛ : 1 ≤ r*‖x 0-y 0‖ :=
      (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2)
        (by linarith [mul_nonneg hsig.le (Nat.cast_nonneg N)] : 0 ≤ 2*L₀)).trans hf
    exact hexp.trans ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos hΛ (by norm_num : (-1/2:ℝ) ≤ 0)) hε).trans_eq (one_mul ε))
  have herr := angular_radial_product_replacement v hΨ hpos hs hW hw
    (angularPairCircleIntegral (β 0) (x 0) (y 0)) (angularPairCircleIntegral (β 1) (x 1) (y 1))
    (E 0) (angularPairCircleIntegral (β 1) (x 1) (y 1))
    (angularPairCircleIntegral_measurable _ (hβ 0) _ _)
    (angularPairCircleIntegral_measurable _ (hβ 1) _ _)
    ((fullCircleStationaryExpansion_measurable _ n).comp (by (have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop)))
    (angularPairCircleIntegral_measurable _ (hβ 1) _ _)
    hC hε (hb 0) (hb 1) he (fun r _ => by simpa using hε)
  apply herr.trans
  have hc : 4*W*(2*C+1) ≤ (2:ℝ)^N := by
    simpa using h₂ N ((le_max_right _ _).trans hN)
  calc
    _ ≤ (4*W*(2*C+1))*ε := by nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hW) hε]
    _ ≤ (2:ℝ)^N*ε := mul_le_mul_of_nonneg_right hc hε
    _ = ((2:ℝ)^N)^(-max T 0) := by
      dsimp [ε]
      nth_rw 1 [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg (le_max_left T 0))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ActualNoncomparableRadial
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem uniform_actual_noncomparable_radial {sig T : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → ∀ x y : Fin 2 → Plane,
    (∀ l, ‖hsp l (x l)‖ ≤ 1) → (∀ l, ‖hsp l (y l)‖ ≤ 1) →
    ∀ v h L₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    (4*(2:ℝ)^(-h) ≤ ‖x 0-y 0‖) → 2*‖x 1-y 1‖ ≤ ‖x 0-y 0‖ →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    ‖angularOriginalSpatialKernel (β 0) (β 1) v Ψ ![x 0,y 0,x 1,y 1]‖ ≤
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₁,h₁⟩ := uniform_actual_single_radial_error (T := T+1) hsig K
    hΨ.continuous.measurable hpos hs hW hw
  obtain ⟨N₂,h₂⟩ := uniform_actual_noncomparable_main (T := T+1) hΨ hs hsig K n
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm x y hx hy
    v h L₀ hv hLL hL₀ hd hsep
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N (lam l) sig (J l) (i l) (hsp l)
  let z : Fin 4 → Plane := ![x 0,y 0,x 1,y 1]
  have he := h₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) S b k hcard hK
    L hLN hL Q hQ ρ m lam J i hsp hm x y hx hy v h L₀ hv hLL hL₀ hd
    (fun l => angularPairAngle (x l) (y l)) (fun l => angularPairAngle_represents _ _)
  have hmterm := h₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) S b k hcard hK
    L hL Q hQ ρ m lam J i hsp x y hx hy v h L₀ hv hLL hL₀ hd hsep
  change ‖angularOriginalSpatialKernel (β 0) (β 1) v Ψ z -
    angularSingleStationaryKernel (β 0) (β 1) n v Ψ z‖ ≤ ((2:ℝ)^N)^(-(T+1)) at he
  have ht := norm_add_le
    (angularOriginalSpatialKernel (β 0) (β 1) v Ψ z-angularSingleStationaryKernel (β 0) (β 1) n v Ψ z)
    (angularSingleStationaryKernel (β 0) (β 1) n v Ψ z)
  rw [sub_add_cancel] at ht
  apply (ht.trans (add_le_add he hmterm)).trans
  have hR : (2:ℝ) ≤ (2:ℝ)^N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ((le_max_left _ _).trans hN)
  have hRp : 0 < (2:ℝ)^N := by positivity
  calc
    _ = 2*((2:ℝ)^N)^(-(T+1)) := by ring
    _ ≤ (2:ℝ)^N*((2:ℝ)^N)^(-(T+1)) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.NoncomparableRadialSymmetry
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem uniform_actual_noncomparable_radial_either {sig T : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → ∀ x y : Fin 2 → Plane,
    (∀ l, ‖hsp l (x l)‖ ≤ 1) → (∀ l, ‖hsp l (y l)‖ ≤ 1) →
    ∀ v h L₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ((4*(2:ℝ)^(-h) ≤ ‖x 0-y 0‖ ∧ 2*‖x 1-y 1‖ ≤ ‖x 0-y 0‖) ∨
      (4*(2:ℝ)^(-h) ≤ ‖x 1-y 1‖ ∧ 2*‖x 0-y 0‖ ≤ ‖x 1-y 1‖)) →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    ‖angularOriginalSpatialKernel (β 0) (β 1) v Ψ ![x 0,y 0,x 1,y 1]‖ ≤
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₀,h₀⟩ := uniform_actual_noncomparable_radial (T := T) hsig K hΨ hpos hs hW hw
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm x y hx hy
    v h L₀ hv hLL hL₀ hgeom
  rcases hgeom with hg | hg
  · exact h₀ N hN S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm x y hx hy
      v h L₀ hv hLL hL₀ hg.1 hg.2
  · let e : Fin 2 → Fin 2 := ![1,0]
    have he := h₀ N hN (fun l => S (e l)) (fun l => b (e l)) (fun l => k (e l))
      (fun l => hcard (e l)) (fun l => hK (e l)) L hLN (fun l => hL (e l))
      (fun l => Q (e l)) (fun l => hQ (e l)) (fun l => ρ (e l)) (fun l => m (e l))
      (fun l => lam (e l)) (fun l => J (e l)) (fun l => i (e l)) (fun l => hsp (e l))
      (fun l => hm (e l)) (fun l => x (e l)) (fun l => y (e l)) (fun l => hx (e l))
      (fun l => hy (e l)) v h L₀ hv hLL hL₀ hg.1 hg.2
    simpa only [angularOriginalSpatialKernel,e,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,mul_comm] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualNoncomparableSpatial
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_noncomparable_spatial {sig T : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ v h L₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ∀ (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ],
    ∀ Z : Set (Fin 4 → Plane), MeasurableSet Z →
    (∀ᵐ x ∂μ.restrict Z,
      (4*(2:ℝ)^(-h) ≤ ‖x 0-x 1‖ ∧ 2*‖x 2-x 3‖ ≤ ‖x 0-x 1‖) ∨
      (4*(2:ℝ)^(-h) ≤ ‖x 2-x 3‖ ∧ 2*‖x 0-x 1‖ ≤ ‖x 2-x 3‖)) →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    IntegrableOn (angularOriginalSpatialKernel (β 0) (β 1) v Ψ) Z μ ∧
    ‖∫ x in Z, angularOriginalSpatialKernel (β 0) (β 1) v Ψ x ∂μ‖ ≤
      ((2:ℝ)^N)^(-T)*μ.real Z := by
  obtain ⟨N₀,h₀⟩ := uniform_actual_noncomparable_radial_either (T := T) hsig K hΨ hpos hs hW hw
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm hb
    v h L₀ hv hLL hL₀ μ instμ Z hZ hgeom
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N (lam l) sig (J l) (i l) (hsp l)
  have hβ (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ (hm l)
  have hbd (l : Fin 2) (x : Plane) := inheritedCircleSymbol_norm_le
    (S l) (b l) (k l) (Q l) (hQ l) (ρ l) (m l) N (lam l) sig (J l) (i l) (hsp l) K (hK l) x (hb l x)
  have hD : 0 ≤ symbolDerivativeConstant K^K := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have hF := angularOriginalSpatialKernel_integrable μ (β 0) (β 1) (hβ 0) (hβ 1)
    hD hD (hbd 0) (hbd 1) v hΨ.continuous.measurable hs hW
    (fun t => by rw [abs_of_nonneg (hpos t)]; exact hw t)
  refine ⟨hF.integrableOn,?_⟩
  have he : ∀ᵐ z ∂μ.restrict Z, ‖angularOriginalSpatialKernel (β 0) (β 1) v Ψ z‖ ≤ ((2:ℝ)^N)^(-T) := by
    filter_upwards [hgeom] with z hz
    have hh := h₀ N hN S b k hcard hK L hLN hL Q hQ ρ m lam J i hsp hm
      ![z 0,z 2] ![z 1,z 3] (fun l => hb l _) (fun l => hb l _)
      v h L₀ hv hLL hL₀ hz
    have hzeta : (![z 0,z 1,z 2,z 3] : Fin 4 → Plane) = z := by
      funext l; fin_cases l <;> rfl
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,hzeta] using hh
  simpa only [Measure.real,Measure.restrict_apply_univ] using norm_integral_le_of_norm_le_const he
end PlanarFalconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_5 : Prop := ∀ (k : ℕ), 5 ≤ k + 5
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_5

def H2 : Prop := OAI.Falconer._falcMilestone_5 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
