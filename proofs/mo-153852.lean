import OMAStatements.S_mo_153852
open OMA.S_mo_153852
open Filter Topology OnePoint Set Metric
namespace OMA.Mo153852

noncomputable def chart (z : ℂ) : OnePoint ℂ :=
  if z = 0 then ∞ else (↑z⁻¹ : OnePoint ℂ)

lemma continuous_chart : Continuous chart := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst z
    have H := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at H
    have J := H.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))
    change Tendsto chart (𝓝 (0 : ℂ)) (𝓝 (chart 0))
    have hsplit : 𝓝[({0} : Set ℂ)ᶜ] (0 : ℂ) ⊔ 𝓝[({0} : Set ℂ)] (0 : ℂ) = 𝓝 (0 : ℂ) := by
      rw [← nhdsWithin_union, compl_union_self, nhdsWithin_univ]
    rw [show chart 0 = ∞ by simp [chart], ← hsplit, tendsto_sup]
    constructor
    · apply J.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [chart, show w ≠ 0 from hw]
    · rw [nhdsWithin_singleton]
      change Tendsto chart (pure (0 : ℂ)) (𝓝 (∞ : OnePoint ℂ))
      unfold Tendsto
      rw [Filter.map_pure, show chart 0 = ∞ by simp [chart]]
      exact pure_le_nhds _
  · apply (continuousAt_congr ?_).2 (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz))
    filter_upwards [continuousAt_id.eventually_ne hz] with w hw
    change w ≠ 0 at hw
    simp [chart, hw]

noncomputable def weight {ι : Type} [Encodable ι] (i : ι) : ℝ :=
  (1 / 2) ^ Encodable.encode i / 16

lemma weight_sum {ι : Type} [Encodable ι] :
    Summable (weight : ι → ℝ) ∧ (∑' i : ι, weight i) ≤ 1 / 8 := by
  let v : ℕ → ℝ := fun n => (1 / 2) ^ n / 16
  have hv : Summable v := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).div_const _
  refine ⟨hv.comp_injective Encodable.encode_injective, ?_⟩
  have h := hv.tsum_subtype_le v (range (Encodable.encode : ι → ℕ)) (fun n => by
    dsimp [v]
    positivity)
  rw [← (Equiv.ofInjective Encodable.encode Encodable.encode_injective).tsum_eq] at h
  change (∑' i : ι, weight i) ≤ ∑' n, v n at h
  have hv' : (∑' n, v n) = 1/8 := by
    change (∑' n : ℕ, (1/2:ℝ)^n / 16) = _
    rw [tsum_div_const, tsum_geometric_of_lt_one] <;> norm_num
  exact h.trans_eq hv'

lemma series_analytic {ι : Type} [Encodable ι] (d : ι → ℂ → ℂ)
    (hd : ∀ i z, AnalyticAt ℂ (d i) z) (U : Set ℂ) (hU : IsOpen U)
    (s : Set ι) [DecidablePred (· ∈ s)]
    (hb : ∀ i ∈ s, ∀ z ∈ U, d i z ≠ 0 ∧ ‖(d i z)⁻¹‖ ≤ weight i) :
    ∀ z ∈ U, AnalyticAt ℂ (fun w => ∑' i, if i ∈ s then (d i w)⁻¹ else 0) z := by
  have H := tendstoUniformlyOn_tsum (weight_sum (ι := ι)).1
    (f := fun i w => if i ∈ s then (d i w)⁻¹ else 0) (s := U) (by
      intro i w hw
      split_ifs with hi
      · exact (hb i hi w hw).2
      · simp only [norm_zero]
        unfold weight
        positivity)
  intro z hz
  apply (H.tendstoLocallyUniformlyOn.differentiableOn ?_ hU).analyticAt (hU.mem_nhds hz)
  exact Eventually.of_forall fun t => DifferentiableOn.fun_sum fun i _ w hw => by
    by_cases hi : i ∈ s
    · simp only [if_pos hi]
      exact (hd i w).differentiableAt.differentiableWithinAt.inv (hb i hi w hw).1
    · simp only [if_neg hi]
      exact differentiableWithinAt_const _

lemma series_bound {ι : Type} [Encodable ι] (v : ι → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ weight i) : ‖∑' i, v i‖ ≤ 1 / 8 := by
  have hs := (weight_sum (ι := ι)).1
  have ht := Summable.of_nonneg_of_le (fun i => norm_nonneg (v i)) hv hs
  exact (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hv hs).trans weight_sum.2)

lemma summable_single {ι : Type} [DecidableEq ι] (j : ι) (v : ℂ) :
    Summable (fun i => if i = j then v else 0) := by
  exact summable_of_ne_finset_zero (s := {j}) (by intro i hi; simp [show i ≠ j by simpa using hi])

open Classical in
lemma make_sphere {ι : Type} [Encodable ι] (d : ι → ℂ → ℂ)
    (hd : ∀ i z, AnalyticAt ℂ (d i) z)
    (hl : ∀ z : ℂ, ∃ U ∈ 𝓝 z, IsOpen U ∧ ∃ a : Option ι,
      ∀ i, Option.some i ≠ a → ∀ w ∈ U, d i w ≠ 0 ∧ ‖(d i w)⁻¹‖ ≤ weight i) :
    ∃ (f : ℂ → OnePoint ℂ), Continuous f ∧ IsMeromorphicSphere f ∧
      ∀ z, f z = if ∃ i, d i z = 0 then ∞ else (↑(∑' i, (d i z)⁻¹) : OnePoint ℂ) := by
  classical
  let f : ℂ → OnePoint ℂ := fun z =>
    if ∃ i, d i z = 0 then ∞ else (↑(∑' i, (d i z)⁻¹) : OnePoint ℂ)
  have H : ∀ z, ContinuousAt f z ∧
      (f z ≠ ∞ → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ ∀ᶠ w in 𝓝 z, f w = (h w : OnePoint ℂ)) ∧
      (f z = ∞ → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = 0 ∧
        ∀ᶠ w in 𝓝 z, (h w = 0 → f w = ∞) ∧ (h w ≠ 0 → f w = ((h w)⁻¹ : ℂ))) := by
    intro z
    obtain ⟨U, hU, ho, a, ha⟩ := hl z
    have hz := mem_of_mem_nhds hU
    let s : Set ι := {i | Option.some i ≠ a}
    let g : ℂ → ℂ := fun w => ∑' i, if i ∈ s then (d i w)⁻¹ else 0
    have hg : AnalyticAt ℂ g z := series_analytic d hd U ho s ha z hz
    have local_finite (h : ℂ → ℂ) (hh : AnalyticAt ℂ h z)
        (he : ∀ᶠ w in 𝓝 z, f w = (h w : OnePoint ℂ)) :
        ContinuousAt f z ∧
          (f z ≠ ∞ → ∃ k : ℂ → ℂ, AnalyticAt ℂ k z ∧ ∀ᶠ w in 𝓝 z, f w = (k w : OnePoint ℂ)) ∧
          (f z = ∞ → False) := by
      exact ⟨(continuousAt_congr he).2 (OnePoint.continuous_coe.continuousAt.comp hh.continuousAt),
        fun _ => ⟨h,hh,he⟩, fun h' => OnePoint.coe_ne_infty (h z) ((he.self_of_nhds).symm.trans h')⟩
    have step (h : ℂ → ℂ) (hh : AnalyticAt ℂ h z)
        (he : ∀ᶠ w in 𝓝 z, f w = (h w : OnePoint ℂ)) := local_finite h hh he
    cases a with
    | none =>
      obtain ⟨hc, hm, hn⟩ := step g hg (by
        filter_upwards [hU] with w hw
        have hn : ¬ ∃ i, d i w = 0 := fun ⟨i, hi⟩ => (ha i (by simp) w hw).1 hi
        simp [f, hn, g, s])
      exact ⟨hc, hm, fun he => (hn he).elim⟩
    | some j =>
      have he : ∀ w ∈ U, f w = if d j w = 0 then ∞ else
          (↑((d j w)⁻¹ + g w) : OnePoint ℂ) := by
        intro w hw
        have he : (∃ i, d i w = 0) ↔ d j w = 0 := by
          refine ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨j,h⟩⟩
          by_cases h : i = j
          · simpa [h] using hi
          exact ((ha i (by simpa using h) w hw).1 hi).elim
        have hs : Summable (fun i => if i = j then 0 else (d i w)⁻¹) :=
          weight_sum.1.of_norm_bounded (by
            intro i
            split_ifs with hi
            · simp only [norm_zero]
              unfold weight
              positivity
            · exact (ha i (by simpa using hi) w hw).2)
        have ht : Summable (fun i => (d i w)⁻¹) := by
          apply (summable_congr (g := fun i => (if i = j then (d j w)⁻¹ else 0) +
            (if i = j then 0 else (d i w)⁻¹)) (fun i => by split_ifs with hi <;> simp [hi])).2
          exact (summable_single j _).add hs
        simp only [f, he, ht.tsum_eq_add_tsum_ite j]
        congr 3
        apply tsum_congr
        intro i
        by_cases hi : i = j <;> simp [s,hi]
      by_cases hj : d j z = 0
      · let k : ℂ → ℂ := fun w => d j w / (1 + d j w * g w)
        have hk : AnalyticAt ℂ k z := (hd j z).div
          (analyticAt_const.add ((hd j z).mul hg)) (by simp [hj])
        have hkz : k z = 0 := by simp [k,hj]
        have hn := (analyticAt_const.add ((hd j z).mul hg) :
          AnalyticAt ℂ (fun w => 1 + d j w * g w) z).continuousAt.eventually_ne
            (show 1 + d j z * g z ≠ 0 by simp [hj])
        have he' : f =ᶠ[𝓝 z] (chart ∘ k) := by
          filter_upwards [hU, hn] with w hw h
          change 1 + d j w * g w ≠ 0 at h
          rw [he w hw]
          by_cases hwz : d j w = 0
          · simp [chart,k,hwz]
          · simp [chart,k,hwz,h]
            field_simp
        have hfz : f z = ∞ := by simp [he z hz, hj]
        refine ⟨(continuousAt_congr he').2 (continuous_chart.continuousAt.comp hk.continuousAt),
          fun h => (h hfz).elim, fun _ => ⟨k,hk,hkz,?_⟩⟩
        filter_upwards [he'] with w hw
        exact ⟨fun h => by simpa [chart, h] using hw, fun h => by simpa [chart,h] using hw⟩
      · obtain ⟨hc, hm, hn⟩ := step _ (((hd j z).inv hj).add hg) (by
          filter_upwards [hU, (hd j z).continuousAt.eventually_ne hj] with w hw hw'
          simp [he w hw, hw'])
        exact ⟨hc, hm, fun hev => (hn hev).elim⟩
  exact ⟨f, continuous_iff_continuousAt.mpr fun z => (H z).1, fun z => (H z).2, fun _ => rfl⟩
abbrev Site := ℕ × ℤ × ℤ
abbrev Color := Fin 6 × Fin 20 × Fin 20

def color (i : Site) : Color :=
  (⟨i.1 % 6, Nat.mod_lt _ (by decide)⟩,
   ⟨(i.2.1 % 20).toNat, by omega⟩, ⟨(i.2.2 % 20).toNat, by omega⟩)

def center (r : ℕ → ℝ) (i : Site) : ℂ :=
  ⟨r i.1 * i.2.1, r i.1 * i.2.2⟩

lemma grid_cover (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (z : ℂ) (n : ℕ) :
    ∃ i : Site, i.1 = n ∧ dist z (center r i) ≤ 2 * r n := by
  let k := ⌊z.re / r n⌋
  let l := ⌊z.im / r n⌋
  refine ⟨(n,k,l),rfl,?_⟩
  have H (x : ℝ) : |x - r n * (⌊x / r n⌋ : ℝ)| ≤ r n := by
    have h := (le_div_iff₀ (hr n)).1 (Int.floor_le (x / r n))
    have h' := (div_lt_iff₀ (hr n)).1 (Int.lt_floor_add_one (x / r n))
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    change |z.re - r n * ↑k| + |z.im - r n * ↑l| ≤ _
    exact (add_le_add (H _) (H _)).trans_eq (by ring))

lemma grid_sep (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr' : ∀ n, r n ≤ 1/100)
    (i j : Site) (hc : color i = color j) (hij : i ≠ j)
    (hi : (i.1 : ℝ)-1 ≤ ‖center r i‖ ∧ ‖center r i‖ ≤ i.1+2)
    (hj : (j.1 : ℝ)-1 ≤ ‖center r j‖ ∧ ‖center r j‖ ≤ j.1+2) :
    9*r i.1 + 9*r j.1 < dist (center r i) (center r j) := by
  have hn := congrArg (fun c : Color => c.1.val) hc
  change i.1 % 6 = j.1 % 6 at hn
  by_cases e : i.1 = j.1
  · have hxy : i.2.1 ≠ j.2.1 ∨ i.2.2 ≠ j.2.2 := by
      by_contra! h
      exact hij (Prod.ext e (Prod.ext h.1 h.2))
    have bound (a b : ℤ) (h : a ≠ b) (hm : (a % 20).toNat = (b % 20).toNat) :
        20 * r i.1 ≤ |r i.1 * (a : ℝ) - r j.1 * (b : ℝ)| := by
      have hh : 20 ≤ |a-b| := by
        have hm' : a % 20 = b % 20 := by omega
        have ha := Int.emod_add_mul_ediv a 20
        have hb := Int.emod_add_mul_ediv b 20
        rcases lt_or_gt_of_ne h with h' | h'
        · rw [abs_of_nonpos (by omega)]
          omega
        · rw [abs_of_nonneg (by omega)]
          omega
      have hR : (20 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast hh
      rw [← e, ← mul_sub, abs_mul, abs_of_pos (hr _)]
      nlinarith [mul_le_mul_of_nonneg_left hR (hr i.1).le]
    have hD : 20*r i.1 ≤ dist (center r i) (center r j) := by
      rw [dist_eq_norm]
      rcases hxy with h | h
      · exact (bound _ _ h (congrArg (fun c : Color => c.2.1.val) hc)).trans
          (Complex.abs_re_le_norm (center r i - center r j))
      · exact (bound _ _ h (congrArg (fun c : Color => c.2.2.val) hc)).trans
          (Complex.abs_im_le_norm (center r i - center r j))
    rw [← e]
    linarith [hr i.1]
  · have h : i.1 + 6 ≤ j.1 ∨ j.1 + 6 ≤ i.1 := by omega
    rw [dist_eq_norm]
    rcases h with h | h
    · have hR : (i.1 : ℝ) + 6 ≤ j.1 := by exact_mod_cast h
      linarith [hr' i.1, hr' j.1, norm_sub_norm_le (center r j) (center r i),
        norm_sub_rev (center r j) (center r i), hi.2, hj.1]
    · have hR : (j.1 : ℝ) + 6 ≤ i.1 := by exact_mod_cast h
      linarith [hr' i.1, hr' j.1, norm_sub_norm_le (center r i) (center r j), hi.1, hj.2]

open Classical in
lemma sphere_disks {ι : Type} [Encodable ι] (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i)
    (hl : ∀ z : ℂ, ∃ U ∈ 𝓝 z, IsOpen U ∧ ∃ a : Option ι,
      ∀ i, Option.some i ≠ a → ∀ w ∈ U, 8*r i ≤ dist w (c i))
    (hsep : ∀ i j, i ≠ j → 9*r i + 9*r j < dist (c i) (c j)) :
    ∃ (f : ℂ → OnePoint ℂ), Continuous f ∧ IsMeromorphicSphere f ∧
      (∀ z, (∀ i, 8*r i ≤ dist z (c i)) → f z ∈ OnePoint.some '' closedBall (0:ℂ) (1/8)) ∧
      (∀ z i, dist z (c i) ≤ 2*r i → f z ∉ OnePoint.some '' ball (0:ℂ) (1/2)) := by
  classical
  have hm : ∀ i : ι, ∃ n : ℕ, (1/2:ℝ)^n ≤ weight i := by
    intro i
    have hp : 0 < weight i := by unfold weight; positivity
    obtain ⟨n, hn⟩ := eventually_atTop.1
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).eventually (gt_mem_nhds hp))
    exact ⟨n,(hn n le_rfl).le⟩
  choose m hm using hm
  let d : ι → ℂ → ℂ := fun i z => ((z-c i) / ((4*r i : ℝ) : ℂ)) ^ m i
  have hn (i : ι) (z : ℂ) : ‖d i z‖ = (dist z (c i)/(4*r i))^m i := by
    simp [d, norm_pow, Complex.norm_real, abs_of_pos (hr i), dist_eq_norm]
  have hb (i : ι) (z : ℂ) (h : 8*r i ≤ dist z (c i)) :
      d i z ≠ 0 ∧ ‖(d i z)⁻¹‖ ≤ weight i := by
    have hp : 0 < 4*r i := by linarith [hr i]
    have hh : (2:ℝ) ≤ dist z (c i)/(4*r i) := (le_div_iff₀ hp).2 (by linarith)
    have hq : (2:ℝ)^m i ≤ ‖d i z‖ := by rw [hn]; exact pow_le_pow_left₀ (by norm_num) hh _
    have hpos : 0 < (2:ℝ)^m i := by positivity
    refine ⟨by intro h'; rw [h',norm_zero] at hq; linarith, ?_⟩
    rw [norm_inv]
    apply le_trans (inv_anti₀ hpos hq)
    simpa [inv_pow] using hm i
  obtain ⟨f,hf,hmf,he⟩ := make_sphere d (by intro i z; fun_prop) (by
    intro z
    obtain ⟨U,hU,ho,a,ha⟩ := hl z
    exact ⟨U,hU,ho,a,fun i hi w hw => hb i w (ha i hi w hw)⟩)
  refine ⟨f,hf,hmf,?_,?_⟩
  · intro z hz
    rw [he, if_neg (by rintro ⟨i,hi⟩; exact (hb i z (hz i)).1 hi)]
    exact ⟨_, by simpa [mem_closedBall, dist_zero_right] using
      series_bound (fun i => (d i z)⁻¹) (fun i => (hb i z (hz i)).2), rfl⟩
  · intro z i hzi
    rw [he]
    split_ifs with hp
    · rintro ⟨w, hw, hEq⟩
      exact OnePoint.coe_ne_infty w hEq
    · have hh (j : ι) (hj : j ≠ i) : ‖(d j z)⁻¹‖ ≤ weight j := by
        apply (hb j z ?_).2
        linarith [hsep j i hj, dist_triangle (c j) z (c i), dist_comm (c j) z, hr i, hr j]
      let v : ι → ℂ := fun j => if j = i then 0 else (d j z)⁻¹
      have hv : ∀ j, ‖v j‖ ≤ weight j := by
        intro j
        by_cases hj : j = i
        · simp only [v, if_pos hj, norm_zero]
          unfold weight
          positivity
        · simpa [v,hj] using hh j hj
      have hs := weight_sum.1.of_norm_bounded hv
      have ht : Summable (fun j => (d j z)⁻¹) := by
        apply (summable_congr (g := fun j => (if j = i then (d i z)⁻¹ else 0) + v j)
          (fun j => by by_cases h : j = i <;> simp [v,h])).2
        exact (summable_single i _).add hs
      have big : 1 ≤ ‖(d i z)⁻¹‖ := by
        have hnorm : ‖d i z‖ ≤ 1 := by
          rw [hn, ← one_pow (m i)]
          apply pow_le_pow_left₀ (div_nonneg dist_nonneg (by linarith [hr i]))
          apply (div_le_iff₀ (by linarith [hr i])).2
          linarith [hr i]
        rw [norm_inv]
        simpa using inv_anti₀ (norm_pos_iff.mpr (fun h => hp ⟨i,h⟩)) hnorm
      have hsum : ‖∑' j, (d j z)⁻¹‖ ≥ 7/8 := by
        rw [ht.tsum_eq_add_tsum_ite i]
        have h := norm_sub_norm_le ((d i z)⁻¹) (-(∑' j, v j))
        rw [norm_neg, sub_neg_eq_add] at h
        linarith [series_bound v hv]
      rintro ⟨w, hw, heq⟩
      have hEq := OnePoint.coe_injective heq
      rw [hEq] at hw
      rw [mem_ball, dist_zero_right] at hw
      linarith
lemma grid_local {ι : Type} (site : ι → Site) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hr' : ∀ n, r n ≤ 1/100)
    (hb : ∀ i, ((site i).1 : ℝ)-1 ≤ ‖center r (site i)‖)
    (hs : ∀ i j, i ≠ j → 9*r (site i).1 + 9*r (site j).1 <
      dist (center r (site i)) (center r (site j))) :
    ∀ z : ℂ, ∃ U ∈ 𝓝 z, IsOpen U ∧ ∃ a : Option ι,
      ∀ i, Option.some i ≠ a → ∀ w ∈ U, 8*r (site i).1 ≤ dist w (center r (site i)) := by
  intro z
  obtain ⟨N,hN⟩ := exists_nat_gt (‖z‖+3)
  obtain ⟨n, -, hn⟩ := Finset.exists_min_image (Finset.range (N+1)) r (by simp)
  let ε := min 1 (r n)
  have he : 0 < ε := lt_min (by norm_num) (hr n)
  have H (i : ι) (w : ℂ) (hw : w ∈ ball z ε)
      (hi : dist w (center r (site i)) < 8*r (site i).1) :
      dist z (center r (site i)) < 9*r (site i).1 := by
    have hw' := mem_ball.mp hw
    have hD := dist_triangle z w (center r (site i))
    rw [dist_comm z w] at hD
    have hB := norm_sub_norm_le (center r (site i)) z
    rw [← dist_eq_norm, dist_comm] at hB
    have hN' : (site i).1 < N+1 := by
      have hh : ((site i).1 : ℝ) < N := by
        linarith [min_le_left 1 (r n), hb i, hr' (site i).1]
      exact Nat.lt_succ_of_lt (by exact_mod_cast hh)
    have hmin := hn _ (Finset.mem_range.mpr hN')
    linarith [min_le_right 1 (r n)]
  refine ⟨ball z ε,ball_mem_nhds z he,isOpen_ball,?_⟩
  by_cases h : ∃ i, dist z (center r (site i)) < 9*r (site i).1
  · obtain ⟨j,hj⟩ := h
    refine ⟨Option.some j,fun i hi w hw => le_of_not_gt fun h' => ?_⟩
    have hij : i ≠ j := fun e => hi (congrArg Option.some e)
    linarith [H i w hw h', hs i j hij, dist_triangle (center r (site i)) z (center r (site j)),
      dist_comm (center r (site i)) z]
  · exact ⟨none, fun i _ w hw => le_of_not_gt fun h' => h ⟨i,H i w hw h'⟩⟩

lemma dense_part {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {u : X → Y}
    (hu : DenseRange u) {V : Set Y} (hV : IsOpen V) {p : Y} (hp : p ∈ V) :
    p ∈ closure (u '' (u ⁻¹' V)) := by
  apply mem_closure_iff_nhds.mpr
  intro T hT
  obtain ⟨W,hWT,ho,hpW⟩ := mem_nhds_iff.mp hT
  obtain ⟨_,⟨⟨hw,hv⟩,x,rfl⟩⟩ := hu.inter_open_nonempty (W ∩ V) (ho.inter hV)
    ⟨p,hpW,hp⟩
  exact ⟨u x,hWT hw,x,hv,rfl⟩

end OMA.Mo153852

open OMA.Mo153852

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_153852.main := by
  classical
  intro p q hpq
  obtain ⟨G,hGp,hGq,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := p)) (isClosed_singleton (x := q))
    (by simpa using hpq)
  let g : ℂ → ℝ := G ∘ stoneCechUnit
  have hg : Continuous g := G.continuous.comp continuous_stoneCechUnit
  have hp0 : G p = 0 := hGp (mem_singleton p)
  have hq1 : G q = 1 := hGq (mem_singleton q)
  let A : Set ℂ := {z | g z < 1/3}
  let B : Set ℂ := {z | 2/3 < g z}
  have hpA : p ∈ closure (stoneCechUnit '' A) :=
    dense_part denseRange_stoneCechUnit (isOpen_lt G.continuous continuous_const) (by
      change G p < 1/3
      rw [hp0]
      norm_num)
  have hqB : q ∈ closure (stoneCechUnit '' B) :=
    dense_part denseRange_stoneCechUnit (isOpen_lt continuous_const G.continuous) (by
      change 2/3 < G q
      rw [hq1]
      norm_num)
  have hδ (n : ℕ) := (Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) (n+3)).uniformContinuousOn_of_continuous hg.continuousOn))
      (1/3) (by norm_num)
  choose δ hδ0 hδ using hδ
  let r (n : ℕ) := min (1/100) (δ n / 20)
  have hr (n : ℕ) : 0 < r n := lt_min (by norm_num) (by have := hδ0 n; positivity)
  have hr' (n : ℕ) : r n ≤ 1/100 := min_le_left _ _
  have hrδ (n : ℕ) : r n ≤ δ n / 20 := min_le_right _ _
  let I (a : Color) := {i : Site // color i = a ∧
    ((i.1 : ℝ)-1 ≤ ‖center r i‖ ∧ ‖center r i‖ ≤ i.1+2) ∧
    ∃ z ∈ A, dist z (center r i) ≤ 2*r i.1}
  let E (a : Color) : Set ℂ := {z | ∃ i : I a, dist z (center r i.val) ≤ 2*r i.val.1}
  have cover : A ⊆ ⋃ a, E a := by
    intro z hz
    let n := ⌊‖z‖⌋.toNat
    have he : (n : ℤ) = ⌊‖z‖⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (norm_nonneg _))
    have h₁ : (n : ℝ) ≤ ‖z‖ := by exact_mod_cast (show ((n : ℤ) : ℝ) ≤ ‖z‖ by rw [he]; exact Int.floor_le _)
    have h₂ : ‖z‖ < (n : ℝ)+1 := by exact_mod_cast (show ‖z‖ < ((n : ℤ) : ℝ)+1 by rw [he]; exact Int.lt_floor_add_one _)
    obtain ⟨i,hi,hd⟩ := grid_cover r hr z n
    have hnorm₁ := norm_sub_norm_le z (center r i)
    have hnorm₂ := norm_sub_norm_le (center r i) z
    rw [← dist_eq_norm] at hnorm₁ hnorm₂
    rw [dist_comm (center r i) z] at hnorm₂
    have hb : ((i.1 : ℝ)-1 ≤ ‖center r i‖ ∧ ‖center r i‖ ≤ i.1+2) := by
      rw [hi]
      constructor <;> linarith [hr' n]
    have hd' : dist z (center r i) ≤ 2*r i.1 := by rw [hi]; exact hd
    exact mem_iUnion.mpr ⟨color i,⟨⟨i,rfl,hb,z,hz,hd'⟩,hd'⟩⟩
  have hpE : p ∈ ⋃ a, closure (stoneCechUnit '' E a) := by
    rw [← closure_iUnion_of_finite]
    apply closure_mono _ hpA
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp (cover hz)
    exact mem_iUnion.mpr ⟨a,z,ha,rfl⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hpE
  have hs : ∀ i j : I a, i ≠ j → 9*r i.val.1 + 9*r j.val.1 <
      dist (center r i.val) (center r j.val) := by
    intro i j hij
    exact grid_sep r hr hr' i.val j.val (i.property.1.trans j.property.1.symm)
      (fun h => hij (Subtype.ext h)) i.property.2.1 j.property.2.1
  have hb (z : ℂ) (hz : z ∈ B) (i : I a) : 8*r i.val.1 ≤ dist z (center r i.val) := by
    by_contra! h
    obtain ⟨w,hw,hd⟩ := i.property.2.2
    have H := i.property.2.1.2
    have hz' : z ∈ closedBall (0:ℂ) (i.val.1+3) := by
      rw [mem_closedBall,dist_zero_right]
      linarith [hr' i.val.1, norm_sub_norm_le z (center r i.val), dist_eq_norm z (center r i.val)]
    have hw' : w ∈ closedBall (0:ℂ) (i.val.1+3) := by
      rw [mem_closedBall,dist_zero_right]
      linarith [hr' i.val.1, norm_sub_norm_le w (center r i.val), dist_eq_norm w (center r i.val)]
    have hd' : dist z w < δ i.val.1 := by
      linarith [dist_triangle z (center r i.val) w, dist_comm (center r i.val) w,
        hrδ i.val.1, hδ0 i.val.1]
    have hG := hδ i.val.1 z hz' w hw' hd'
    change g w < 1/3 at hw
    change 2/3 < g z at hz
    rw [Real.dist_eq, abs_of_pos (by linarith)] at hG
    linarith
  obtain ⟨f,hf,hm,hfB,hfE⟩ := sphere_disks
    (fun i : I a => center r i.val) (fun i : I a => r i.val.1)
    (fun _ => hr _) (grid_local Subtype.val r hr hr' (fun i : I a => i.property.2.1.1) hs) hs
  refine ⟨f,hf,hm,?_⟩
  let K := OnePoint.some '' closedBall (0 : ℂ) (1/8)
  let L := OnePoint.some '' ball (0 : ℂ) (1/2)
  have hK : IsClosed K := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hL : IsOpen L := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hKL : K ⊆ L := image_mono (closedBall_subset_ball (by norm_num))
  have hEq (z : ℂ) : stoneCechExtend hf (stoneCechUnit z) = f z :=
    congrFun (stoneCechExtend_extends hf) z
  have hqK : stoneCechExtend hf q ∈ K := (hK.preimage (continuous_stoneCechExtend hf)).closure_subset_iff.mpr
    (by rintro _ ⟨z,hz,rfl⟩; rw [mem_preimage,hEq]; exact hfB z (hb z hz)) hqB
  have hpL : stoneCechExtend hf p ∈ Lᶜ := (hL.isClosed_compl.preimage (continuous_stoneCechExtend hf)).closure_subset_iff.mpr
    (by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨i,hi⟩ := hz
      rw [mem_preimage,hEq]
      exact hfE z i hi) ha
  intro h
  exact hpL (h ▸ hKL hqK)
