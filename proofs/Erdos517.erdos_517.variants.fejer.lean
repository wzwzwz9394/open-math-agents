import FormalConjectures.ErdosProblems.«517»
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Asymptotic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

namespace OMA.E517
open Filter Polynomial Real
open scoped BigOperators Polynomial ComplexConjugate

noncomputable section

def peel (m : ℕ) (P : ℂ[X]) : ℂ[X] := P - C (m : ℂ)⁻¹ * (X * P.derivative)

lemma coeff_peel (m j : ℕ) (P : ℂ[X]) : (peel m P).coeff j = (1 - (j : ℂ) / m) * P.coeff j := by
  cases j with
  | zero => simp [peel]
  | succ j => simp only [peel, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; ring

lemma refl_id (a z : ℂ) : ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (‖a‖ ^ 2 - 1) * (‖z‖ ^ 2 - 1) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

lemma ext_deriv_ne {Q : ℂ[X]} (hdeg : 0 < Q.degree) (hroot : ∀ w : ℂ, 1 < ‖w‖ → Q.eval w ≠ 0) {z : ℂ} (hz : 1 < ‖z‖) :
    Q.derivative.eval z ≠ 0 := fun heval => by
  have hball : Q.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := fun w hw => by
    rw [mem_rootSet, coe_aeval_eq_eval] at hw; change dist w 0 ≤ 1; rw [dist_zero_right]
    exact le_of_not_gt fun hout => hroot w hout hw.2
  have hmem := convexHull_min hball (convex_closedBall (0 : ℂ) 1)
    (rootSet_derivative_subset_convexHull_rootSet hdeg (by rw [mem_rootSet, coe_aeval_eq_eval]; exact ⟨derivative_ne_zero.2 (natDegree_pos_iff_degree_pos.2 hdeg).ne', heval⟩))
  exact hz.not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hmem)

lemma mahler_mono_disk {P Q : ℂ[X]} (hQ : Q ≠ 0) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖Q.eval z‖) :
    P.mahlerMeasure ≤ Q.mahlerMeasure := by
  classical
  by_cases hP : P = 0; · simpa [hP] using Q.mahlerMeasure_nonneg
  have hf : {z | P.eval z = 0}.Finite := P.roots.toFinset.finite_toSet.subset fun z hz => by simpa [mem_roots hP, IsRoot] using hz
  let u := fun z : ℂ => log ‖P.eval z‖; let v := fun z : ℂ => log ‖Q.eval z‖; let t := fun z => min (u z) (v z)
  let S := Metric.sphere (0 : ℂ) |(1 : ℝ)|
  have heq : u =ᶠ[codiscreteWithin S] t := by
    filter_upwards [compl_finite_mem_codiscreteWithin (s := S) hf, self_mem_codiscreteWithin S] with z hz hS
    exact (min_eq_left (log_le_log (norm_pos_iff.2 hz) (h z (by simpa [S, Metric.mem_sphere] using hS)))).symm
  unfold Polynomial.mahlerMeasure; simp only [hQ, hP, ne_eq, not_false_eq_true, if_true]
  apply exp_le_exp.2; change circleAverage u 0 1 ≤ circleAverage v 0 1
  rw [circleAverage_congr_codiscreteWithin heq one_ne_zero]
  exact circleAverage_mono ((circleIntegrable_congr_codiscreteWithin heq).1 P.intervalIntegrable_mahlerMeasure)
    Q.intervalIntegrable_mahlerMeasure fun _ _ => min_le_right _ _

lemma mahler_eq_lead {P : ℂ[X]} (h : ∀ z : ℂ, 1 < ‖z‖ → P.eval z ≠ 0) : P.mahlerMeasure = ‖P.leadingCoeff‖ := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  suffices (P.roots.map fun a => max 1 ‖a‖).prod = 1 by rw [this, mul_one]
  exact Multiset.prod_eq_one fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx; exact max_eq_left (le_of_not_gt fun hout => h z hout (isRoot_of_mem_roots hz))

structure DiskCmp (P G : ℂ[X]) : Prop where
  nz : P ≠ 0
  nzG : G ≠ 0
  deg : G.natDegree = P.natDegree
  zf : ∀ z : ℂ, 1 < ‖z‖ → G.eval z ≠ 0
  dom : ∀ z : ℂ, 1 < ‖z‖ → ‖P.eval z‖ ≤ ‖G.eval z‖
  bdy : ∀ z : ℂ, ‖z‖ = 1 → ‖G.eval z‖ = ‖P.eval z‖

lemma DiskCmp.mul {P G Q H : ℂ[X]} (a : DiskCmp P G) (b : DiskCmp Q H) : DiskCmp (P * Q) (G * H) :=
  ⟨mul_ne_zero a.nz b.nz, mul_ne_zero a.nzG b.nzG, by rw [natDegree_mul a.nzG b.nzG, natDegree_mul a.nz b.nz, a.deg, b.deg],
   fun z hz => by simpa using mul_ne_zero (a.zf z hz) (b.zf z hz),
   fun z hz => by simpa only [eval_mul, norm_mul] using mul_le_mul (a.dom z hz) (b.dom z hz) (norm_nonneg _) (norm_nonneg _),
   fun z hz => by simp only [eval_mul, norm_mul, a.bdy z hz, b.bdy z hz]⟩

lemma mahler_reflect (d : ℕ) (P : ℂ[X]) (hd : P.natDegree ≤ d) : (P.reflect d).mahlerMeasure = P.mahlerMeasure := by
  by_cases hP : P = 0; · simp [hP, reflect_zero]
  have hH : P.reflect d ≠ 0 := mt reflect_eq_zero_iff.1 hP
  have hlog : (P.reflect d).logMahlerMeasure = P.logMahlerMeasure := by
    unfold Polynomial.logMahlerMeasure
    rw [← circleAverage_zero_one_congr_inv (f := fun z => log ‖(P.reflect d).eval z‖)]
    refine circleAverage_congr_sphere fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    let := invertibleOfNonzero (fun e => by simp [e] at hz1 : z ≠ 0)
    have hn := congrArg norm (eval₂_reflect_mul_pow (RingHom.id ℂ) z d P hd)
    simp only [invOf_eq_inv, eval₂_id, norm_mul, norm_pow, hz1, one_pow, mul_one] at hn; exact congrArg log hn
  simp [Polynomial.mahlerMeasure, hP, hH, hlog]

lemma mahler_deriv_le (P : ℂ[X]) : P.derivative.mahlerMeasure ≤ (P.natDegree : ℝ) * P.mahlerMeasure := by
  by_cases h0 : P.natDegree = 0; · rw [eq_C_of_natDegree_eq_zero h0]; simp
  have hP : P ≠ 0 := fun e => h0 (by simp [e])
  have ⟨G, hc⟩ : ∃ G, DiskCmp P G := by
    classical
    have cons : ∀ (c : ℂ), c ≠ 0 → DiskCmp (C c) (C c) := fun c hc => ⟨by simpa, by simpa, rfl, fun _ _ => by simpa, fun _ _ => le_rfl, fun _ _ => rfl⟩
    have fac : ∀ a : ℂ, ∃ G, DiskCmp (X - C a) G := fun a => by
      by_cases ha : ‖a‖ ≤ 1
      · exact ⟨_, X_sub_C_ne_zero a, X_sub_C_ne_zero a, rfl, fun z hz => by simpa [sub_ne_zero] using fun h : z = a => hz.not_ge (h ▸ ha), fun _ _ => le_rfl, fun _ _ => rfl⟩
      have ha1 := lt_of_not_ge ha
      have hca : conj a ≠ 0 := fun h => by have := congrArg norm h; simp at this; simp_all
      let G : ℂ[X] := C (-conj a) * (X - C (conj a)⁻¹)
      have hev (z : ℂ) : G.eval z = 1 - conj a * z := by simp [G]; field_simp; ring
      refine ⟨G, X_sub_C_ne_zero _, mul_ne_zero (by simpa using hca) (X_sub_C_ne_zero _),
        (natDegree_C_mul (neg_ne_zero.2 hca)).trans ((natDegree_X_sub_C _).trans (natDegree_X_sub_C a).symm),
        fun z hz => by simpa [G, hca, sub_ne_zero] using fun he : z = (conj a)⁻¹ => by rw [he, norm_inv, Complex.norm_conj] at hz; exact hz.not_ge (inv_le_one_of_one_le₀ ha1.le),
        fun z hz => by
          simpa only [hev, eval_sub, eval_X, eval_C] using le_of_sq_le_sq (by linarith [refl_id a z, mul_nonneg (by nlinarith [sq_nonneg (‖a‖ - 1)] : 0 ≤ ‖a‖ ^ 2 - 1) (by nlinarith [sq_nonneg (‖z‖ - 1)] : 0 ≤ ‖z‖ ^ 2 - 1)]) (norm_nonneg _),
        fun z hz => by simpa only [hev, eval_sub, eval_X, eval_C] using (by have := refl_id a z; rw [hz] at this; nlinarith [norm_nonneg (1 - conj a * z), norm_nonneg (z - a)] : ‖1 - conj a * z‖ = ‖z - a‖)⟩
    have factors : ∀ s : Multiset ℂ, ∃ G, DiskCmp ((s.map (X - C ·)).prod) G := fun s => by
      induction s using Multiset.induction_on with
      | empty => simpa using (⟨_, cons 1 one_ne_zero⟩ : ∃ G, DiskCmp (C (1 : ℂ)) G)
      | cons a s ih => obtain ⟨G, hG⟩ := ih; obtain ⟨H, hH⟩ := fac a; exact ⟨_, by simpa using hH.mul hG⟩
    obtain ⟨G, hG⟩ := factors P.roots
    have h := (cons P.leadingCoeff (leadingCoeff_ne_zero.2 hP)).mul hG
    rw [← (IsAlgClosed.splits P).eq_prod_roots] at h; exact ⟨_, h⟩
  have hm : G.mahlerMeasure = P.mahlerMeasure :=
    le_antisymm (mahler_mono_disk hP fun z hz => (hc.bdy z hz).le) (mahler_mono_disk hc.nzG fun z hz => (hc.bdy z hz).ge)
  have hlc : ‖P.leadingCoeff‖ ≤ ‖G.leadingCoeff‖ := by rw [← mahler_eq_lead hc.zf, hm]; exact P.leadingCoeff_le_mahlerMeasure
  have hgd : 0 < G.degree := natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero (hc.deg ▸ h0))
  have hfam : ∀ c : ℂ, 1 < ‖c‖ → 0 < (C c * G - P).degree := fun c hh =>
    natDegree_pos_iff_degree_pos.1 ((Nat.pos_of_ne_zero h0).trans_le (le_natDegree_of_ne_zero fun eqn => by
      rw [coeff_sub, coeff_C_mul, ← hc.deg, coeff_natDegree, hc.deg, coeff_natDegree] at eqn
      have bad := congrArg norm (sub_eq_zero.1 eqn); rw [norm_mul] at bad
      have hh' := mul_lt_mul_of_pos_right hh (norm_pos_iff.2 (leadingCoeff_ne_zero.2 hc.nzG))
      rw [one_mul, bad] at hh'; exact hlc.not_gt hh'))
  have outside : (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ {z | ‖P.derivative.eval z‖ ≤ ‖G.derivative.eval z‖} := fun z hz => by
    have hz1 : 1 < ‖z‖ := by simpa [Metric.mem_closedBall] using hz
    by_contra! hbad
    have hG' := ext_deriv_ne hgd hc.zf hz1
    let c : ℂ := P.derivative.eval z / G.derivative.eval z
    have hclt : 1 < ‖c‖ := by dsimp [c]; rw [norm_div, one_lt_div (norm_pos_iff.2 hG')]; exact lt_of_not_ge hbad
    refine ext_deriv_ne (hfam c hclt) (fun w hw heq => ?_) hz1 (by rw [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, sub_eq_zero]; exact div_mul_cancel₀ _ hG')
    rw [eval_sub, eval_mul, eval_C, sub_eq_zero] at heq
    have hlt : ‖G.eval w‖ < ‖c * G.eval w‖ := by rw [norm_mul]; simpa only [one_mul] using mul_lt_mul_of_pos_right hclt (norm_pos_iff.2 (hc.zf w hw))
    rw [heq] at hlt; exact (hc.dom w hw).not_gt hlt
  have hclosed := closure_minimal outside (isClosed_le P.derivative.continuous.norm G.derivative.continuous.norm)
  have hG' := derivative_ne_zero.2 (natDegree_pos_iff_degree_pos.2 hgd).ne'
  calc _ ≤ G.derivative.mahlerMeasure := mahler_mono_disk hG' fun z hz => hclosed (by rw [closure_compl, interior_closedBall (0 : ℂ) one_ne_zero]; simp [Metric.mem_ball, hz])
    _ = ‖G.leadingCoeff‖ * G.natDegree := by rw [mahler_eq_lead fun z hz => ext_deriv_ne hgd hc.zf hz, leadingCoeff_derivative, norm_mul, Complex.norm_natCast]
    _ = _ := by rw [← mahler_eq_lead hc.zf, hm, hc.deg, mul_comm]

lemma peel_contract (m : ℕ) (P : ℂ[X]) (hm : 0 < m) (hp : P.natDegree ≤ m) : (peel m P).mahlerMeasure ≤ P.mahlerMeasure := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hne : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hself : (peel (d + 1) P).coeff (d + 1) = 0 := by simp [coeff_peel, hne]
  have hdeg : (peel (d + 1) P).natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | he
    · exact hself
    · rw [coeff_peel, coeff_eq_zero_of_natDegree_lt (hp.trans_lt he), mul_zero]
  have hrefl : (P.reflect (d + 1)).derivative = C ((d + 1 : ℕ) : ℂ) * (peel (d + 1) P).reflect d := by
    ext j; rw [coeff_derivative, coeff_C_mul, coeff_reflect, coeff_reflect, coeff_peel]
    by_cases hj : j ≤ d
    · rw [revAt_le hj, revAt_le (Nat.succ_le_succ hj), Nat.succ_sub_succ_eq_sub]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hj]; field_simp; ring
    · have hj' : d < j := Nat.lt_of_not_ge hj
      rw [revAt_eq_self_of_lt hj', revAt_eq_self_of_lt (Nat.succ_lt_succ hj'), coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega)), zero_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj') with rfl | he
      · simp [hne]
      · simp [coeff_eq_zero_of_natDegree_lt (hp.trans_lt he)]
  have hH : (P.reflect (d + 1)).natDegree ≤ d + 1 := natDegree_reflect_le.trans (max_le le_rfl hp)
  have h := (mahler_deriv_le (P.reflect (d + 1))).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hH : ((P.reflect (d + 1)).natDegree : ℝ) ≤ (d + 1 : ℕ)) (P.reflect (d + 1)).mahlerMeasure_nonneg)
  rw [hrefl, mahlerMeasure_mul, mahlerMeasure_const, Complex.norm_natCast, mahler_reflect d _ hdeg, mahler_reflect _ P hp] at h
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (d + 1 : ℕ))).1 h

def trunc (a : ℕ → ℂ) (n : ℕ → ℕ) (w : ℂ) (r : ℝ) (N : ℕ) : ℂ[X] :=
  (∑ i ∈ Finset.range N, monomial (n i) (a i * (r : ℂ) ^ n i)) - C w

lemma trunc_lower {a : ℕ → ℂ} {n : ℕ → ℕ} (hn : HasFejerGaps n) (s N : ℕ)
    (hp : 0 < n s) (hN : s < N) (w : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ‖a s‖ / exp (((n s : ℝ) * (n s + 1)) * ∑' i, (n i : ℝ)⁻¹) * r ^ n s ≤ (trunc a n w r N).mahlerMeasure := by
  classical
  have hsparse : ∀ (ds : List ℕ) (P : ℂ[X]), ds.Pairwise (fun i j => j < i) → (∀ m ∈ ds, n s < m) →
      (∀ j, n s < j → j ∉ ds → P.coeff j = 0) → ‖P.coeff (n s)‖ * (ds.map fun m : ℕ => 1 - (n s : ℝ) / m).prod ≤ P.mahlerMeasure := by
    intro ds; induction ds with
    | nil =>
      intro P _ _ cover
      have hdeg : P.natDegree ≤ n s := natDegree_le_iff_coeff_eq_zero.2 fun j hj => cover j hj (by simp)
      simp only [List.map_nil, List.prod_nil, mul_one]
      rcases lt_or_eq_of_le hdeg with hlt | heq
      · simpa [coeff_eq_zero_of_natDegree_lt hlt] using P.mahlerMeasure_nonneg
      · simpa [← heq, coeff_natDegree] using P.leadingCoeff_le_mahlerMeasure
    | cons m ms ih =>
      intro P horder hgt cover
      obtain ⟨hmax, horder'⟩ := List.pairwise_cons.1 horder
      have hpm : n s < m := hgt m (by simp); have hm : 0 < m := hp.trans hpm
      have hdeg : P.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
        cover j (hpm.trans hj) (by rw [List.mem_cons, not_or]; exact ⟨hj.ne', fun h => (not_lt_of_ge hj.le) (hmax j h)⟩)
      have hr := ih (peel m P) horder' (fun j hj => hgt j (List.mem_cons_of_mem _ hj)) fun j hj hjms => by
        by_cases e : j = m
        · subst j; simp [coeff_peel, (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0)]
        · rw [coeff_peel, cover j hj (by simpa only [List.mem_cons, not_or] using And.intro e hjms), mul_zero]
      have hpos : 0 ≤ 1 - (n s : ℝ) / m := sub_nonneg.2 ((div_le_one (by exact_mod_cast hm)).2 (by exact_mod_cast hpm.le))
      rw [coeff_peel, norm_mul, ← show ((1 - (n s : ℝ) / m : ℝ) : ℂ) = 1 - (n s : ℂ) / m by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at hr
      simp only [List.map_cons, List.prod_cons]
      exact (le_of_eq (by ring)).trans (hr.trans (peel_contract m P hm hdeg))
  let I := Finset.Ioo s N; let L := I.sort (· ≥ ·); let P := trunc a n w r N; let F := fun i => 1 - (n s : ℝ) / n i
  have hi : ∀ i ∈ I, n s < n i := fun i h => hn.1 (Finset.mem_Ioo.1 h).1
  have hm : ∀ i, i ∈ L ↔ i ∈ I := fun i => Finset.mem_sort _
  have hmain := hsparse (L.map n) P (by rw [List.pairwise_map]; exact I.sortedGT_sort.pairwise.imp fun h => hn.1 h)
    (fun j hj => by obtain ⟨i, h, rfl⟩ := List.mem_map.1 hj; exact hi i ((hm i).1 h))
    (fun j hj hmiss => by
      simp only [P, trunc, coeff_sub, finsetSum_coeff, coeff_C, (hp.trans hj).ne', if_false, sub_zero]
      exact Finset.sum_eq_zero fun i hiN => by
        have hne : n i ≠ j := fun e => hmiss (List.mem_map.2 ⟨i, (hm i).2 (Finset.mem_Ioo.2 ⟨hn.1.lt_iff_lt.1 (e.symm ▸ hj), Finset.mem_range.1 hiN⟩), e⟩)
        simp [coeff_monomial, hne])
  have hcoeff : P.coeff (n s) = a s * (r : ℂ) ^ n s := by
    simp [P, trunc, finsetSum_coeff, coeff_monomial, hn.1.injective.eq_iff, coeff_C, hp.ne', Finset.mem_range.2 hN]
  have hprod : ((L.map n).map fun j : ℕ => 1 - (n s : ℝ) / j).prod = ∏ i ∈ I, F i := by
    rw [List.map_map]; exact ((I.sort_perm_toList (· ≥ ·)).map F).prod_eq.trans (I.prod_map_toList F)
  rw [hcoeff, hprod, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hmain
  have hF : ∀ i ∈ I, 0 < F i := fun i h => sub_pos.2 ((div_lt_one (by exact_mod_cast hp.trans (hi i h))).2 (by exact_mod_cast hi i h))
  let A : ℝ := (n s : ℝ) * ((n s : ℝ) + 1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrec : (∏ i ∈ I, F i)⁻¹ ≤ exp (A * ∑' i, (n i : ℝ)⁻¹) := by
    rw [← Finset.prod_inv_distrib]
    calc _ = ∏ i ∈ I, (n i : ℝ) / ((n i : ℝ) - n s) := Finset.prod_congr rfl fun i hiI => by
            have hi0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (hp.trans (hi i hiI)).ne'
            dsimp [F]; rw [show 1 - (n s : ℝ) / n i = ((n i : ℝ) - n s) / n i by rw [sub_div, div_self hi0], inv_div]
      _ ≤ ∏ i ∈ I, (1 + A * (n i : ℝ)⁻¹) := Finset.prod_le_prod (fun i h => div_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast (hi i h).le))) fun i h => by
            have hgap : (n s : ℝ) + 1 ≤ n i := by exact_mod_cast Nat.succ_le_of_lt (hi i h)
            have hd : 0 < (n i : ℝ) - n s := by linarith
            have hN' : 0 < (n i : ℝ) := by exact_mod_cast hp.trans (hi i h)
            have hfac : (n i : ℝ) ≤ ((n s : ℝ) + 1) * ((n i : ℝ) - n s) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n s)) (sub_nonneg.2 hgap)]
            have hp' : (n s : ℝ) / ((n i : ℝ) - n s) ≤ A / n i := (div_le_div_iff₀ hd hN').2 (by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α := ℝ) (n s))])
            rw [show (n i : ℝ) / ((n i : ℝ) - n s) = 1 + n s / ((n i : ℝ) - n s) by field_simp [hd.ne']; ring, ← div_eq_mul_inv]; linarith
      _ ≤ exp (∑ i ∈ I, A * (n i : ℝ)⁻¹) := prod_one_add_le_exp_sum I fun _ => mul_nonneg hA (by positivity)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (hn.2.sum_le_tsum I fun _ _ => by positivity) hA)
  have hfac : 1 / exp (A * ∑' i, (n i : ℝ)⁻¹) ≤ ∏ i ∈ I, F i :=
    (div_le_iff₀ (exp_pos _)).2 (by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ (Finset.prod_pos hF)).1 hrec)
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hfac (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))).trans hmain)

lemma disk_maj {a : ℕ → ℂ} {n : ℕ → ℕ} {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (r : ℝ) (hr : 0 ≤ r) :
    Summable fun k => ‖a k‖ * r ^ n k := by
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using summable_norm_iff.2 (hf (r : ℂ)).summable

lemma entire {a : ℕ → ℂ} {n : ℕ → ℕ} {f : ℂ → ℂ} (hf : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) : Differentiable ℂ f := fun z => by
  let r := ‖z‖ + 1
  rw [← (funext fun w => (hf w).tsum_eq : (fun w : ℂ => ∑' k, a k * w ^ n k) = f)]
  apply DifferentiableOn.differentiableAt _ (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, r] : z ∈ Metric.ball (0 : ℂ) r))
  exact Complex.differentiableOn_tsum_of_summable_norm (disk_maj hf r (by positivity)) (fun _ => by fun_prop) Metric.isOpen_ball
    fun k w hw => by rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by simpa [Metric.mem_ball] using hw : ‖w‖ < r).le _) (norm_nonneg _)

lemma main : type_of% @Erdos517.erdos_517.variants.fejer := fun {f n} hn {a} ha hf w => by
  by_contra hfin
  have hS : {x : ℂ | f x = w}.Finite := Classical.not_not.1 hfin
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  let g := fun z : ℂ => f z - w
  have hg : Differentiable ℂ g := (entire hf).sub (differentiable_const w)
  have hZ : {z | g z = 0}.Finite := by simpa [g, sub_eq_zero] using hS
  let M := fun r : ℝ => exp (circleAverage (fun z => log ‖g z‖) 0 r)
  have ⟨m, C, hupper⟩ : ∃ (m : ℕ) (C : ℝ), ∀ᶠ r : ℝ in atTop, M r ≤ C * r ^ m := by
    let D := MeromorphicOn.divisor g Set.univ
    have ha' : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
    have hs : D.support.Finite := hZ.subset fun z hz => by_contra fun hne => hz (by
      change MeromorphicOn.divisor g Set.univ z = 0
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha' (Set.mem_univ z), (hg.analyticAt z).analyticOrderAt_eq_zero.2 hne]; simp)
    obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.1 (Function.locallyFinsuppWithin.logCounting_isBigO_log_of_finite_support hs)
    obtain ⟨m, hm⟩ := exists_nat_gt K
    let b := log ‖meromorphicTrailingCoeffAt g 0‖
    refine ⟨m, exp b, ?_⟩
    filter_upwards [hK, eventually_ge_atTop (1 : ℝ)] with r hNr hr
    have hpos : 0 < r := zero_lt_one.trans_le hr
    have hj := Function.locallyFinsuppWithin.logCounting_divisor_eq_circleAverage_sub_const (f := g) (fun z => (hg.analyticAt z).meromorphicAt) hpos.ne'
    change Function.locallyFinsuppWithin.logCounting D r = circleAverage (fun z => log ‖g z‖) 0 r - b at hj
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hr)] at hNr
    have := (le_abs_self _).trans (hNr.trans (mul_le_mul_of_nonneg_right hm.le (log_nonneg hr)))
    calc M r ≤ exp (b + (m : ℝ) * log r) := exp_le_exp.2 (by linarith)
      _ = exp b * r ^ m := by rw [exp_add, ← log_pow, exp_log (pow_pos hpos _)]
  have hbig : m < n (m + 1) := (Nat.lt_succ_self m).trans_le (hn.1.id_le (m + 1))
  have hp : 0 < n (m + 1) := (Nat.zero_le m).trans_lt hbig
  let c := ‖a (m + 1)‖ / exp (((n (m + 1) : ℝ) * (n (m + 1) + 1)) * ∑' i, (n i : ℝ)⁻¹) / 2
  have hc : 0 < c := by dsimp [c]; exact div_pos (div_pos (norm_pos_iff.2 (ha (m + 1))) (exp_pos _)) two_pos
  have hlower : ∀ᶠ r : ℝ in atTop, c * r ^ n (m + 1) ≤ M r := by
    filter_upwards [eventually_gt_atTop (max R 0)] with r hr
    have hr0 := (le_max_right R 0).trans_lt hr
    have hgood : ∀ z : ℂ, ‖z‖ = r → f z ≠ w := fun z hz eqn => ((le_max_left R 0).trans_lt hr).not_ge (hz ▸ hR z eqn)
    have hup : ∀ᶠ N : ℕ in atTop, (trunc a n w r N).mahlerMeasure ≤ 2 * M r := by
      let G := fun z : ℂ => f ((r : ℂ) * z) - w
      let S := Metric.sphere (0 : ℂ) 1
      have hcont : Continuous G := ((entire hf).continuous.comp (continuous_const.mul continuous_id)).sub continuous_const
      have rnorm : ∀ {z : ℂ}, z ∈ S → ‖(r : ℂ) * z‖ = r := fun {z} hz => by simp [(by simpa [S, Metric.mem_sphere] using hz : ‖z‖ = 1), abs_of_pos hr0]
      have hnzG : ∀ z ∈ S, G z ≠ 0 := fun z hz => sub_ne_zero.2 (hgood _ (rnorm hz))
      obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.norm.continuousOn
      have hunif : TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, a k * z ^ n k) f atTop (Metric.closedBall 0 r) := by
        rw [← (funext fun z => (hf z).tsum_eq : (fun z : ℂ => ∑' k, a k * z ^ n k) = f)]
        exact tendstoUniformlyOn_tsum_nat (disk_maj hf r hr0.le) fun k z hz => by
          rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by simpa [Metric.mem_closedBall] using hz) _) (norm_nonneg _)
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ‖G z₀‖ (norm_pos_iff.2 (hnzG z₀ hz₀))] with N hN
      let P := trunc a n w r N
      have hdist : ∀ z ∈ S, dist (G z) (P.eval z) < ‖G z‖ := fun z hz => by
        have hev : P.eval z = (∑ i ∈ Finset.range N, a i * ((r : ℂ) * z) ^ n i) - w := by simp [P, trunc, eval_finsetSum, eval_monomial, mul_pow, mul_assoc]
        simpa only [G, hev, dist_sub_right] using (hN _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact (rnorm hz).le)).trans_le (isMinOn_iff.1 hmin z hz)
      have hpn : ∀ z ∈ S, P.eval z ≠ 0 := fun z hz eqn => by simpa [eqn] using hdist z hz
      have hP : P ≠ 0 := fun eqn => hpn z₀ hz₀ (by simp [eqn])
      have hint : CircleIntegrable (fun z => log ‖G z‖) 0 1 := ContinuousOn.circleIntegrable zero_le_one (hcont.norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (hnzG z hz))
      have hlm : P.logMahlerMeasure ≤ log 2 + circleAverage (fun z => log ‖G z‖) 0 1 := by
        rw [← circleAverage_const (log 2) 0 1, ← circleAverage_fun_add (circleIntegrable_const _ _ _) hint]
        refine circleAverage_mono P.intervalIntegrable_mahlerMeasure ((circleIntegrable_const _ _ _).add hint) fun z hz => ?_
        have hs : z ∈ S := by simpa [S] using hz
        have hh := norm_le_norm_add_const_of_dist_le (dist_comm (G z) (P.eval z) ▸ (hdist z hs).le)
        change log ‖P.eval z‖ ≤ log 2 + log ‖G z‖
        rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) (norm_ne_zero_iff.2 (hnzG z hs))]
        exact log_le_log (norm_pos_iff.2 (hpn z hs)) (by linarith)
      have hchg : circleAverage (fun z => log ‖G z‖) 0 1 = circleAverage (fun z => log ‖g z‖) 0 r := by
        rw [circleAverage_eq_circleAverage_zero_one (f := fun z => log ‖g z‖) (c := 0) (R := r)]; simp [G, g]
      change P.mahlerMeasure ≤ _; rw [Polynomial.mahlerMeasure, if_pos hP]
      convert exp_le_exp.2 hlm using 1; rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2), hchg]
    obtain ⟨N, hhigh, hupN⟩ := ((eventually_gt_atTop (m + 1)).and hup).exists
    have hlow := trunc_lower (a := a) hn (m + 1) N hp hhigh w r hr0.le
    have : 2 * c * r ^ n (m + 1) ≤ (trunc a n w r N).mahlerMeasure := by dsimp [c]; linarith
    linarith [this.trans hupN]
  have he : n (m + 1) = m + (n (m + 1) - (m + 1)) + 1 := by omega
  refine (show ∀ᶠ r : ℝ in atTop, False by
    filter_upwards [hupper, hlower, eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (C / c)] with r hU hL hr hrC
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hlarge : C * r ^ m < c * r ^ n (m + 1) :=
      calc C * r ^ m < (r * c) * r ^ m := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).1 hrC) (pow_pos hr0 _)
        _ ≤ ((r * c) * r ^ m) * r ^ (n (m + 1) - (m + 1)) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hr) (by positivity)
        _ = c * r ^ n (m + 1) := by
            conv_rhs => rw [he, pow_succ, pow_add]
            ring
    exact (hL.trans hU).not_gt hlarge).exists.elim fun _ h => h

end
end OMA.E517

theorem OMA.solution : type_of% @Erdos517.erdos_517.variants.fejer := OMA.E517.main
