import OMAStatements.S_mo_179573

-- Reduction mo-179573.R1 of DEF vs DIFF for projective bundles over $\mathbb{P}^3$
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_179573_R1

/-!
Reduce deformation equivalence to decreasing the number of distinct zeros
of a holomorphic section on one fixed line. We allow the zero section.
The well-founded measure takes values in the extended natural numbers,
so the first decrease may pass from infinitely many zeros to finitely many.

Nonvanishing on a single projective line is enough. Make the continuous
section constant near this line without changing any of its zero germs.
In each affine plane through the line, the common zero set becomes compact.
The first two lemmas imply that it is empty. Thus the original section
defines a lifted holomorphic projective direction. The third lemma handles
this case by changing frames and deforming triangular matrices.

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
-/

open OMA.S_mo_179573 Set Filter Topology

/-- A compact subset locally given by two analytic equations in complex two-space is finite. -/
def H1 : Prop :=
  ∀ Z : Set (Space 2), IsCompact Z →
    (∀ x ∈ Z, ∃ f g : Space 2 → ℂ, AnalyticAt ℂ f x ∧ AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Z ↔ f y = 0 ∧ g y = 0) → Z.Finite

/-- The local complex zero indices cannot sum to zero unless the finite zero set is empty. -/
def H2 : Prop :=
  ∀ f : Space 2 → Space 2, Continuous f → ∀ c : Space 2, c ≠ 0 →
    (∀ᶠ x in cocompact (Space 2), f x = c) → {x | f x = 0}.Finite →
    (∀ x, f x = 0 → ∃ (T : Space 2 → Frame) (U : Set (Space 2)), U ∈ 𝓝 x ∧
      ContinuousOn T U ∧ (∀ y ∈ U, (T y).det ≠ 0) ∧
      AnalyticAt ℂ (fun y => (T y).mulVec (f y)) x) →
    ∀ x, f x ≠ 0

/-- A continuous lift of a holomorphic projective direction gives a deformation to the product. -/
def H3 : Prop :=
  ∀ (B F : Type) [TopologicalSpace B] [TopologicalSpace F]
    (u : B → Space 4) (v : F → Space 2), Projective v →
    ∀ (U : B → OpenPartialHomeomorph B (Space 3)) (T : B → B → Frame) (A : Atlas (B × F)),
    BundleFrames U T → Projectivizes u v T U A →
    ∀ s : B → Space 2, Continuous s → (∀ x, s x ≠ 0) →
    (∀ i x, x ∈ (U i).source → ∀ a b : Fin 2, (T i x).mulVec (s x) b ≠ 0 →
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T i y).mulVec (s y) a / (T i y).mulVec (s y) b) (U i x)) →
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
      Relation.EqvGen Direct A A₀

/-- Decrease the number of distinct section zeros on the line. The section may change. -/
def H4 : Prop :=
  ∀ (B F : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [TopologicalSpace F] [T2Space F] [CompactSpace F]
    (u : B → Space 4) (v : F → Space 2), Projective u → Projective v →
    ∀ (U : B → OpenPartialHomeomorph B (Space 3)) (T : B → B → Frame) (A : Atlas (B × F)),
    BundleFrames U T → Projectivizes u v T U A →
    ∀ s : B → Space 2, Continuous s →
    (∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x)) →
    (∃ x, u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0) →
    ∃ (S : B → B → Frame) (A' : Atlas (B × F)) (s' : B → Space 2),
      BundleFrames U S ∧ Projectivizes u v S U A' ∧ Relation.EqvGen Direct A A' ∧
      Continuous s' ∧ (∀ i x, x ∈ (U i).source → AnalyticAt ℂ
        (fun z => let y := (U i).symm z
          (S i y).mulVec (s' y)) (U i x)) ∧
      {x | u x 0 = 0 ∧ u x 1 = 0 ∧ s' x = 0}.encard <
        {x | u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0}.encard

namespace ProjectiveDeformation
variable {X : Type} [TopologicalSpace X]

lemma normalize {n : ℕ} (u : Space (n+1)) (i : Fin (n+1)) (hi : u i ≠ 0) :
    (i.insertNth (α := fun _ => ℂ) 1 (ratios u i)) = (u i)⁻¹ • u := by
  funext a
  induction a using Fin.succAboveCases i with
  | x => simp [hi]
  | p j => simp [ratios,div_eq_inv_mul]

lemma scale_ratios {n : ℕ} (u : Space (n+1)) (i : Fin (n+1)) {t : ℂ} (ht : t ≠ 0) :
    ratios (t • u) i = ratios u i := by
  funext j
  simp [ratios,mul_div_mul_left _ _ ht]

lemma represent {n : ℕ} {v : X → Space (n+1)} (hv : Projective v)
    (w : Space (n+1)) (hw : w ≠ 0) :
    ∃ x, ∃ t : ℂ, t ≠ 0 ∧ v x = t • w := by
  have h : ∃ j, w j ≠ 0 := by
    by_contra! e
    exact hw (funext e)
  obtain ⟨i,hi⟩ := h
  obtain ⟨f,hs,ht,hf⟩ := hv.2 i
  let x := f.symm (ratios w i)
  have he : ratios w i ∈ f.target := by rw [ht];trivial
  have hx : x ∈ f.source := f.map_target he
  have hx' : v x i ≠ 0 := by rwa [hs] at hx
  have eq : ratios (v x) i = ratios w i := (hf _ hx).symm.trans (f.right_inv he)
  have hh := normalize _ _ hx'
  rw [eq,normalize _ _ hi] at hh
  refine ⟨x,v x i * (w i)⁻¹,mul_ne_zero hx' (inv_ne_zero hi),?_⟩
  rw [mul_smul,hh,smul_inv_smul₀ hx']

lemma uniqueness {n : ℕ} {v : X → Space (n+1)} (hv : Projective v)
    (x y : X) {c : ℂ} (hc : c ≠ 0) (h : v x = c • v y) : x = y := by
  have he : ∃ i, v y i ≠ 0 := by
    by_contra! e
    exact hv.1 y (funext e)
  obtain ⟨i,hi⟩ := he
  obtain ⟨f,hs,_,hf⟩ := hv.2 i
  have hx : x ∈ f.source := by
    rw [hs]
    change v x i ≠ 0
    rw [h,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hc hi
  have hy : y ∈ f.source := by rwa [hs]
  apply f.injOn hx hy
  rw [hf _ hx,hf _ hy,h,scale_ratios _ _ hc]

end ProjectiveDeformation

namespace ProjectivePlane
open ProjectiveDeformation
variable {X : Type} [TopologicalSpace X]

lemma coordinate {n : ℕ} (i : Fin n) (z : Space n) :
    AnalyticAt ℂ (fun w : Space n => w i) z :=
  (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).analyticAt z

lemma insert_analytic {n : ℕ} (i : Fin (n+1)) (z : Space n) :
    AnalyticAt ℂ (fun w : Space n =>
      (i.insertNth (α := fun _ => ℂ) 1 w : Space (n+1))) z := by
  rw [analyticAt_pi_iff]
  intro j
  induction j using Fin.succAboveCases i with
  | x => simp only [Fin.insertNth_apply_same];exact analyticAt_const
  | p j => simp only [Fin.insertNth_apply_succAbove];exact coordinate j _

lemma ratios_analytic {n : ℕ} (v : Space (n+1)) (i : Fin (n+1)) (hi : v i ≠ 0) :
    AnalyticAt ℂ (fun w : Space (n+1) => ratios w i) v := by
  unfold ratios
  rw [analyticAt_pi_iff]
  intro j
  exact (coordinate (i.succAbove j) v).div (coordinate i v) hi

lemma analytic_change {n : ℕ} {v : X → Space (n+1)}
    {i j : Fin (n+1)} {e f : OpenPartialHomeomorph X (Space n)}
    (he : ∀ x ∈ e.source, v x i ≠ 0 ∧ e x = ratios (v x) i)
    (hf : ∀ x ∈ f.source, v x j ≠ 0 ∧ f x = ratios (v x) j)
    (x : X) (h : x ∈ e.source) (h' : x ∈ f.source) :
    AnalyticAt ℂ (fun z => f (e.symm z)) (e x) := by
  let u := fun z : Space n => i.insertNth (α := fun _ => ℂ) 1 z
  have eu (a) (ha : a ∈ e.source) : u (e a) = (v a i)⁻¹ • v a := by
    rw [(he a ha).2]
    exact normalize _ _ (he a ha).1
  have hn : u (e x) j ≠ 0 := by
    rw [eu _ h, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (he _ h).1) (hf _ h').1
  have hd := (ratios_analytic _ j hn).comp (insert_analytic i (e x))
  apply hd.congr
  symm
  have ht := e.map_source h
  have hc := e.continuousAt_symm ht
  filter_upwards [e.open_target.mem_nhds ht, hc.preimage_mem_nhds
    (f.open_source.mem_nhds (show e.symm (e x) ∈ f.source by rwa [e.left_inv h]))] with z hz hz'
  change f (e.symm z) = ratios (u z) j
  rw [(hf _ hz').2,show u z = _ from
    (congrArg u (e.right_inv hz).symm).trans (eu _ (e.map_target hz))]
  exact (scale_ratios _ j (inv_ne_zero (he _ (e.map_target hz)).1)).symm

end ProjectivePlane

/-!
# Making a section constant near a projective line

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.

A continuous map from the complex line into complex two-space admits a
uniform approximation whose image misses a given real line. Smooth the
map and translate by a small vector outside a set of Hausdorff dimension
at most three. Apply this on one coordinate patch of the line at infinity.
Cutoffs give a global modification of a nonvanishing boundary value to a
constant on a neighborhood of that line. All zeros and their germs are
preserved.
-/

namespace ProjectiveInfinity
open OMA.S_mo_179573 Set Filter Topology
variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]

lemma cutoff {K U : Set B} (hk : IsClosed K) (hu : IsOpen U) (h : K ⊆ U) :
    ∃ b : B → ℝ, Continuous b ∧ (∀ x, b x ∈ Icc 0 1) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, b y = 1) ∧ ∀ x ∉ U, ∀ᶠ y in 𝓝 x, b y = 0 := by
  obtain ⟨V,hv,hk',hU⟩ := normal_exists_closure_subset hk hu h
  obtain ⟨W,hw,hv',hw'⟩ := normal_exists_closure_subset isClosed_closure hu hU
  obtain ⟨b,hb,hb',hc⟩ := exists_continuous_zero_one_of_isClosed hw.isClosed_compl
    isClosed_closure (disjoint_left.mpr fun _ h₁ h₂ => h₁ (hv' h₂))
  refine ⟨b,b.continuous,hc,?_,?_⟩
  · intro x hx
    filter_upwards [hv.mem_nhds (hk' hx)] with y hy
    exact hb' (subset_closure hy)
  intro x hx
  have hh : x ∈ (closure W)ᶜ := fun h' => hx (hw' h')
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hh] with y hy
  exact hb (fun h' => hy (subset_closure h'))

lemma approximation (f : ℂ → Space 2) (hf : Continuous f) (v : Space 2) {r : ℝ} (hr : 0 < r) :
    ∃ g : ℂ → Space 2, Continuous g ∧ (∀ z, dist (g z) (f z) < r) ∧
      ∀ z (t : ℝ), g z ≠ t • v := by
  obtain ⟨h,hh,hd,_⟩ := hf.exists_contDiff_approx 1 continuous_const (fun _ => half_pos hr)
  let M := fun p : ℂ × ℝ => p.2 • v - h p.1
  have hm : ContDiff ℝ 1 M := by
    have h₁ : ContDiff ℝ 1 h := hh
    unfold M
    fun_prop
  have ht : Dense (range M)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply (hm.dimH_range_le).trans_lt
    norm_num [Space,Module.finrank_pi_fintype,Module.finrank_prod,Complex.finrank_real_complex]
  obtain ⟨a,ha,h₁⟩ := ht.exists_dist_lt 0 (half_pos hr)
  refine ⟨fun z => h z + a,hh.continuous.add continuous_const,?_,?_⟩
  · intro z
    have he : dist (h z + a) (h z) < r/2 := by
      simpa [dist_comm] using h₁
    exact (dist_triangle _ (h z) _).trans_lt ((add_lt_add he (hd z)).trans_eq (add_halves _))
  intro z t he
  exact ha ⟨(z,t),by change t • v - h z = a;rw [← he,add_sub_cancel_left]⟩

lemma blend_bound (x y : Space 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    dist (x + t • (y-x)) x ≤ dist y x := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

lemma near_value (x y : Space 2) (h : dist x y < ‖y‖) (t : ℝ) (ht : t ∈ Icc 0 1) :
    x + t • (y-x) ≠ 0 := by
  intro he
  have hh := blend_bound y x (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [show y + (1-t) • (x-y) = x + t • (y-x) by
    rw [sub_smul,one_smul,← neg_sub y x,smul_neg]
    abel,he,dist_zero_left] at hh
  exact h.not_ge hh

lemma off_line (x y : Space 2) (hy : y ≠ 0) (h : ∀ t : ℝ, x ≠ t • y)
    (t : ℝ) (_ht : t ∈ Icc 0 1) : x + t • (y-x) ≠ 0 := by
  intro he
  by_cases he' : t = 1
  · exact hy (by simpa [he'] using he)
  have hn : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm he')
  have hh : (1-t) • x = (-t) • y := by
    rw [sub_smul,one_smul,neg_smul]
    rw [smul_sub] at he
    exact eq_neg_of_add_eq_zero_left (by rw [← he];abel)
  apply h ((1-t)⁻¹ * -t)
  rw [mul_smul,← hh,inv_smul_smul₀ hn]

theorem flatten {L : Set B} (hl : IsClosed L) (s : B → Space 2) (hs : Continuous s)
    (c : Space 2) (hn : ∀ x ∈ L, ∀ t : ℝ, t ∈ Icc 0 1 → s x + t • (c - s x) ≠ 0) :
    ∃ g : B → Space 2, Continuous g ∧ (∀ x ∈ L, ∀ᶠ y in 𝓝 x, g y = c) ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ ∀ x, s x = 0 → g =ᶠ[𝓝 x] s := by
  let h := fun p : B × ℝ => s p.1 + p.2 • (c - s p.1)
  have hc : Continuous h := by unfold h;fun_prop
  obtain ⟨U,V,hu,_,hL,hV,he⟩ := generalized_tube_lemma hl.isCompact (isCompact_Icc (a := 0) (b := (1:ℝ)))
    (isOpen_ne_fun hc continuous_const) (fun p hp => hn _ hp.1 _ hp.2)
  obtain ⟨b,hb,ht,h₁,h₀⟩ := cutoff hl hu hL
  let g := fun x => s x + b x • (c - s x)
  have he' (x : B) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc 0 1) : s x + t • (c - s x) ≠ 0 :=
    he (show (x,t) ∈ U ×ˢ V from ⟨hx,hV ht⟩)
  have hg (x : B) (hx : x ∉ U) : g =ᶠ[𝓝 x] s := by
    filter_upwards [h₀ x hx] with y hy
    simp [g,hy]
  have hz (x : B) (hx : x ∈ U) : s x ≠ 0 := by simpa using he' x hx 0 (by simp)
  refine ⟨g,by unfold g;fun_prop,?_,?_,fun x hx => hg x (fun h => hz x h hx)⟩
  · intro x hx
    filter_upwards [h₁ x hx] with y hy
    simp [g,hy]
  intro x
  by_cases hx : x ∈ U
  · exact iff_of_false (he' x hx _ (ht x)) (hz x hx)
  rw [(hg x hx).self_of_nhds]

lemma prepare {L : Set B} (hl : IsClosed L) (s : B → Space 2) (hs : Continuous s)
    (c : Space 2) (hc : c ≠ 0) (hn : ∀ x ∈ L, s x ≠ 0)
    (U : Set B) (hu : IsOpen U)
    (hk : ∀ x ∈ L, x ∉ U → s x = c)
    (a : B → ℂ) (ha : ContinuousOn a U)
    (f : ℂ → Space 2) (hf : Continuous f) (he : ∀ x ∈ L, x ∈ U → f (a x) = s x) :
    ∃ g : B → Space 2, Continuous g ∧
      (∀ x ∈ L, ∀ t : ℝ, t ∈ Icc 0 1 → g x + t • (c - g x) ≠ 0) ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ ∀ x, s x = 0 → g =ᶠ[𝓝 x] s := by
  have hp := norm_pos_iff.mpr hc
  let K := L ∩ {x | ‖c‖/2 ≤ dist (s x) c}
  have hK : IsClosed K := hl.inter (isClosed_le continuous_const (hs.dist continuous_const))
  have hKU : K ⊆ U := by
    intro x hx
    by_contra h
    have hh : ‖c‖/2 ≤ dist (s x) c := hx.2
    rw [hk _ hx.1 h,dist_self] at hh
    exact (half_pos hp).not_ge hh
  have hm : (0 : Space 2) ∉ s '' L := by rintro ⟨x,hx,hh⟩;exact hn x hx hh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((hl.isCompact.image hs).isClosed.isOpen_compl.mem_nhds hm)
  have hmin (x : B) (hx : x ∈ L) : r ≤ ‖s x‖ := by
    by_contra! h
    exact hr' (show s x ∈ Metric.ball 0 r by simpa using h) ⟨x,hx,rfl⟩
  let ε := min r (‖c‖/2)
  have hε : 0 < ε := lt_min hr (half_pos hp)
  obtain ⟨q,hq,hq',hne⟩ := approximation f hf c hε
  let v := fun x => q (a x)
  have hv : ContinuousOn v U := hq.comp_continuousOn ha
  let V := U ∩ {x | dist (v x) (s x) < ε ∧ dist (v x) (s x) < ‖s x‖}
  have ho : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h := hu.mem_nhds hx.1
    have hd := (hv.continuousAt h).dist (hs.continuousAt (x := x))
    filter_upwards [h,hd.eventually (gt_mem_nhds hx.2.1),
      hd.eventually_lt hs.norm.continuousAt hx.2.2] with y hy h₁ h₂
    exact ⟨hy,h₁,h₂⟩
  have hkv : K ⊆ V := by
    intro x hx
    have he' := hq' (a x)
    rw [he x hx.1 (hKU hx)] at he'
    exact ⟨hKU hx,he',he'.trans_le ((min_le_left _ _).trans (hmin x hx.1))⟩
  obtain ⟨b,hb,ht,h₁,h₀⟩ := cutoff hK ho hkv
  let g := fun x => s x + b x • (v x - s x)
  have hg (x : B) (hx : x ∉ V) : g =ᶠ[𝓝 x] s := by
    filter_upwards [h₀ x hx] with y hy
    simp [g,hy]
  have hbd (x : B) (hx : x ∈ V) : dist (g x) (s x) ≤ dist (v x) (s x) :=
    blend_bound _ _ _ (ht x)
  have hz (x : B) (hx : x ∈ V) : s x ≠ 0 := norm_pos_iff.mp
    ((dist_nonneg (x := v x) (y := s x)).trans_lt hx.2.2)
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,?_,?_,fun x h => hg x (fun hx => hz x hx h)⟩
  · intro x
    by_cases hx : x ∈ V
    · exact hs.continuousAt.add (hb.continuousAt.smul
        ((hv.continuousAt (hu.mem_nhds hx.1)).sub hs.continuousAt))
    exact hs.continuousAt.congr (hg x hx).symm
  · intro x hx
    by_cases he' : x ∈ K
    · have hh : g x = v x := by simp [g,(h₁ x he').self_of_nhds]
      rw [hh]
      exact off_line _ c hc (hne _)
    have h₁ : dist (s x) c < ‖c‖/2 := lt_of_not_ge fun h => he' ⟨hx,h⟩
    have h₂ : dist (g x) (s x) < ‖c‖/2 := by
      by_cases hx' : x ∈ V
      · exact (hbd x hx').trans_lt (hx'.2.1.trans_le (min_le_right _ _))
      rw [(hg x hx').self_of_nhds,dist_self]
      exact half_pos hp
    exact near_value _ _ ((dist_triangle _ _ _).trans_lt
      ((add_lt_add h₂ h₁).trans_eq (add_halves _)))
  intro x
  by_cases hx : x ∈ V
  · exact iff_of_false (fun he => by
      have hl := (hbd x hx).trans_lt hx.2.2
      rw [he,dist_zero_left] at hl
      exact lt_irrefl _ hl) (hz x hx)
  rw [(hg x hx).self_of_nhds]

theorem constant_near {L : Set B} (hl : IsClosed L) (s : B → Space 2) (hs : Continuous s)
    (c : Space 2) (hc : c ≠ 0) (hn : ∀ x ∈ L, s x ≠ 0)
    (U : Set B) (hu : IsOpen U)
    (hk : ∀ x ∈ L, x ∉ U → s x = c)
    (a : B → ℂ) (ha : ContinuousOn a U)
    (f : ℂ → Space 2) (hf : Continuous f) (he : ∀ x ∈ L, x ∈ U → f (a x) = s x) :
    ∃ g : B → Space 2, Continuous g ∧ (∀ x ∈ L, ∀ᶠ y in 𝓝 x, g y = c) ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ ∀ x, s x = 0 → g =ᶠ[𝓝 x] s := by
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := prepare hl s hs c hc hn U hu hk a ha f hf he
  obtain ⟨g,hg,hg',hg₀,hug⟩ := flatten hl u h₁ c h₂
  exact ⟨g,hg,hg',fun x => (hg₀ x).trans (h₃ x),fun x hx =>
    (hug x ((h₃ x).mpr hx)).trans (h₄ x hx)⟩

end ProjectiveInfinity

/-! # Testing a section on one projective line -/
namespace ProjectiveLine
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectivePlane ProjectiveInfinity Filter Topology
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

theorem affine (hfinite : H1) (hzero : H2) (f : Space 2 → Space 2) (hf : Continuous f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (h : ∀ x, f x = 0 → ∃ (T : Space 2 → Frame) (U : Set (Space 2)), U ∈ 𝓝 x ∧
      ContinuousOn T U ∧ (∀ y ∈ U, (T y).det ≠ 0) ∧
      AnalyticAt ℂ (fun y => (T y).mulVec (f y)) x)
    (x : Space 2) : f x ≠ 0 := by
  refine hzero f hf c hc hfc ?_ h x
  have hk : IsCompact {z | f z = 0} := by
    obtain ⟨K,hK,he⟩ := mem_cocompact.mp hfc
    apply hK.of_isClosed_subset (isClosed_eq hf continuous_const)
    intro z hz
    by_contra h'
    exact hc ((show f z = c from he h').symm.trans hz)
  apply hfinite _ hk
  intro y hy
  obtain ⟨M,U,hU,_,hn,ha⟩ := h y hy
  let g := fun z => (M z).mulVec (f z)
  have h₁ (i : Fin 2) : AnalyticAt ℂ (fun z => g z i) y :=
    (coordinate i _).comp (f := g) ha
  refine ⟨_,_,h₁ 0,h₁ 1,?_⟩
  filter_upwards [hU] with z hz
  constructor
  · intro h'
    simp only [g,show f z = 0 from h',Matrix.mulVec_zero,Pi.zero_apply,and_self]
  intro h'
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hn z hz))
  apply Matrix.mulVec_injective_of_isUnit hi
  rw [Matrix.mulVec_zero]
  ext i
  fin_cases i
  · exact h'.1
  · exact h'.2

lemma closed_eq (hu : Projective u) (i j : Fin 4) (a : ℂ) :
    IsClosed {x | u x i = a * u x j} := by
  rw [isClosed_iff_frequently]
  intro x hx
  have hk : ∃ k, u x k ≠ 0 := by
    by_contra! h
    exact (hu.1 x) (funext h)
  obtain ⟨k,hk⟩ := hk
  obtain ⟨e,hs,_,he⟩ := hu.2 k
  have hv : x ∈ e.source := by rwa [hs]
  let w := fun y => k.insertNth (α := fun _ => ℂ) 1 (e y)
  have hw : ContinuousAt w x :=
    (insert_analytic k (e x)).continuousAt.comp (e.continuousAt hv)
  have hh (y : B) (hy : y ∈ e.source) : w y i = a * w y j ↔ u y i = a * u y j := by
    unfold w
    rw [he y hy]
    rw [hs] at hy
    have hn : u y k ≠ 0 := hy
    rw [normalize _ _ hn,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm a]
    exact mul_right_inj' (inv_ne_zero hn)
  apply (hh x hv).mp
  by_contra h
  apply hx
  have h₁ := (continuous_apply i).continuousAt.comp hw
  have h₂ := (continuous_const (y := a)).continuousAt.mul
    ((continuous_apply j).continuousAt.comp hw)
  filter_upwards [e.open_source.mem_nhds hv,(h₁.sub h₂).eventually_ne (sub_ne_zero.mpr h)] with y hy hy'
  exact fun heq => hy' (sub_eq_zero.mpr ((hh y hy).mpr heq))

lemma closed_zero (hu : Projective u) (i : Fin 4) : IsClosed {x | u x i = 0} := by
  simpa only [zero_mul] using closed_eq hu i i 0

lemma line_cut [T2Space B] [CompactSpace B] (hu : Projective u) (s : B → Space 2)
    (hs : Continuous s) (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) :
    ∃ (c : Space 2) (g : B → Space 2), c ≠ 0 ∧ Continuous g ∧
      (∀ x, u x 0 = 0 → u x 1 = 0 → ∀ᶠ y in 𝓝 x, g y = c) ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ ∀ x, s x = 0 → g =ᶠ[𝓝 x] s := by
  obtain ⟨p,t,ht,et⟩ := represent hu ![0,0,0,1]
    (fun h => one_ne_zero (congrFun h 3 : (1 : ℂ) = 0))
  let L := {x | u x 0 = 0} ∩ {x | u x 1 = 0}
  have hl : IsClosed L := (closed_zero hu _).inter (closed_zero hu _)
  have hp : p ∈ L := by simp [L,et]
  have hc := hn p hp.1 hp.2
  obtain ⟨e,h₁,h₂,h₃⟩ := hu.2 2
  have he : Continuous e.symm := continuousOn_univ.mp (h₂ ▸ e.symm.continuousOn)
  let a := fun x => e x 2
  let f := fun z : ℂ => s (e.symm ![0,0,z])
  have ha : ContinuousOn a e.source := (continuous_apply _).comp_continuousOn e.continuousOn
  have hf : Continuous f := by
    unfold f
    apply hs.comp
    apply he.comp
    apply continuous_pi
    intro i
    fin_cases i <;> first | exact continuous_const | exact continuous_id
  have hk (x : B) (hx : x ∈ L) (he : x ∉ e.source) : s x = s p := by
    have h : u x 2 = 0 := by simpa [h₁] using he
    have hw : u x = u x 3 • (![0,0,0,1] : Space 4) := by
      ext i
      fin_cases i <;> simp [show u x 0 = 0 from hx.1,show u x 1 = 0 from hx.2,h]
    have hh : u x 3 ≠ 0 := fun hz => hu.1 x (hw.trans (by rw [hz,zero_smul]))
    apply congrArg s
    apply uniqueness hu x p (mul_ne_zero hh (inv_ne_zero ht))
    rw [et,mul_smul,inv_smul_smul₀ ht]
    exact hw
  have eq (x : B) (hx : x ∈ L) (hy : x ∈ e.source) : f (a x) = s x := by
    have hz : (![0,0,a x] : Space 3) = e x := by
      ext i
      fin_cases i
      · change 0 = e x 0
        rw [h₃ _ hy]
        change 0 = u x 0 / u x 2
        rw [hx.1,zero_div]
      · change 0 = e x 1
        rw [h₃ _ hy]
        change 0 = u x 1 / u x 2
        rw [hx.2,zero_div]
      · rfl
    unfold f
    rw [hz,e.left_inv hy]
  obtain ⟨g,hg,hg',hg₀,heq⟩ := constant_near hl s hs _ hc (fun x h => hn x h.1 h.2)
    _ e.open_source hk a ha f hf eq
  exact ⟨s p,g,hc,hg,fun x h h' => hg' x ⟨h,h'⟩,hg₀,heq⟩

lemma plane_limit [CompactSpace B] (hu : Projective u)
    (e : OpenPartialHomeomorph B (Space 3)) (k : Fin 4)
    (hs : e.source = {x | u x k ≠ 0}) (ht : e.target = univ)
    (he : ∀ x ∈ e.source, e x = ratios (u x) k)
    (a : ℂ) (g : B → Space 2) (c : Space 2)
    (h : ∀ x, u x k = 0 → u x (k.succAbove 0) = 0 → ∀ᶠ y in 𝓝 x, g y = c) :
    ∀ᶠ z : Space 2 in cocompact (Space 2), g (e.symm ![a,z 0,z 1]) = c := by
  let V := {x | ∀ᶠ y in 𝓝 x, g y = c}
  have hv : IsOpen V := isOpen_setOfPred_eventually_nhds
  let Z := {x | u x (k.succAbove 0) = a * u x k}
  have hz : IsClosed Z := closed_eq hu _ _ a
  have hZ : Z \ V ⊆ e.source := by
    intro x hx
    rw [hs]
    intro hn
    exact hx.2 (h x hn ((show u x (k.succAbove 0) = _ from hx.1).trans
      (by rw [show u x k = 0 from hn,mul_zero])))
  let r := fun x => ![e x 1,e x 2]
  have hr : ContinuousOn r (Z \ V) := by
    intro x hx
    apply (ContinuousAt.continuousWithinAt)
    have hy := e.continuousAt (hZ hx)
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact (continuous_apply (1 : Fin 3)).continuousAt.comp (f := ⇑e) hy
    · exact (continuous_apply (2 : Fin 3)).continuousAt.comp (f := ⇑e) hy
  have hc := (hz.isCompact.diff hv).image_of_continuousOn hr
  filter_upwards [hc.compl_mem_cocompact] with z hz'
  let w : Space 3 := ![a,z 0,z 1]
  have hw : w ∈ e.target := ht.symm ▸ mem_univ _
  have hx := e.map_target hw
  have hy : e.symm w ∈ Z := by
    have h' : u (e.symm w) k ≠ 0 := by rwa [hs] at hx
    have h₁ := (he _ hx).symm.trans (e.right_inv hw)
    exact (div_eq_iff h').mp (congrFun h₁ 0)
  have hin : e.symm w ∈ V := by
    by_contra h'
    apply hz'
    refine ⟨_,⟨hy,h'⟩,?_⟩
    unfold r
    rw [e.right_inv hw]
    ext i
    fin_cases i <;> rfl
  exact (show ∀ᶠ y in 𝓝 (e.symm w), g y = c from hin).self_of_nhds

theorem chart_nonzero (hfinite : H1) (hzero : H2) [CompactSpace B] (hu : Projective u)
    (ht : BundleFrames U T)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (g : B → Space 2) (hg : Continuous g)
    (ha : ∀ i, g i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (g y)) (U i i))
    (c : Space 2) (hc : c ≠ 0) (k : Fin 4)
    (h : ∀ x, u x k = 0 → u x (k.succAbove 0) = 0 → ∀ᶠ y in 𝓝 x, g y = c)
    (x : B) (hx : u x k ≠ 0) : g x ≠ 0 := by
  obtain ⟨e,hs,he,eq⟩ := hu.2 k
  have hx' : x ∈ e.source := by rwa [hs]
  let a := e x 0
  let z₀ := (![e x 1,e x 2] : Space 2)
  let v := fun z : Space 2 => (![a,z 0,z 1] : Space 3)
  let l := e.symm ∘ v
  have hv (z : Space 2) : AnalyticAt ℂ v z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact coordinate 0 _
    · exact coordinate 1 _
  have hl : Continuous l := (continuousOn_univ.mp (he ▸ e.symm.continuousOn)).comp
    (continuous_iff_continuousAt.mpr fun z => (hv z).continuousAt)
  have h₁ : v z₀ = e x := by ext i;fin_cases i <;> rfl
  have h₂ : l z₀ = x := by unfold l;rw [Function.comp_apply,h₁,e.left_inv hx']
  suffices hn : (g ∘ l) z₀ ≠ 0 by simpa only [Function.comp_apply,h₂] using hn
  refine affine hfinite hzero (g ∘ l) (hg.comp hl) c hc (plane_limit hu e k hs he eq a g c h) ?_ z₀
  intro z hz
  let i := l z
  have hi : l z ∈ (U i).source := (ht.1 i).1
  let w := l ⁻¹' (U i).source
  have hw : w ∈ 𝓝 z := (hl.continuousAt.preimage_mem_nhds ((U i).open_source.mem_nhds hi))
  refine ⟨fun p => T i (l p),w,hw,(ht.1 i).2.1.comp hl.continuousOn (fun _ h => h),
    fun y hy => (ht.1 i).2.2 _ hy,?_⟩
  have hev : v z ∈ e.target := he.symm ▸ mem_univ _
  obtain ⟨j,hj⟩ := hU i
  have h₃ := analytic_change (v := u) (i := k) (e := e)
    (fun y hy => ⟨by rwa [hs] at hy,eq y hy⟩) hj (e.symm (v z)) (e.map_target hev) hi
  rw [e.right_inv hev] at h₃
  have h₄ : AnalyticAt ℂ (fun p => U i (l p)) z := h₃.comp (hv z)
  apply ((ha i hz).comp (f := fun p => U i (l p)) (x := z) h₄).congr
  filter_upwards [hw] with y hy
  simp only [Function.comp_apply,(U i).left_inv (show l y ∈ (U i).source from hy)]

theorem line_test (hfinite : H1) (hzero : H2) [T2Space B] [CompactSpace B] (hu : Projective u)
    (ht : BundleFrames U T)
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (s : B → Space 2) (hs : Continuous s)
    (ha : ∀ i, s i = 0 → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i i))
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) (x : B) : s x ≠ 0 := by
  obtain ⟨c,g,hc,hg,h,he,he'⟩ := line_cut hu s hs hn
  have ht' (i : B) (hi : g i = 0) : AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (g y)) (U i i) := by
    have hi' := (he i).mp hi
    apply (ha i hi').congr
    have ht := (ht.1 i).1
    have h' : Tendsto (U i).symm (𝓝 (U i i)) (𝓝 i) := by
      simpa only [(U i).left_inv ht] using ((U i).continuousAt_symm ((U i).map_source ht)).tendsto
    filter_upwards [h'.eventually (he' i hi')] with z hz
    simp only [hz]
  by_cases hx : u x 0 = 0
  · by_cases hy : u x 1 = 0
    · exact hn x hx hy
    exact fun hz => chart_nonzero hfinite hzero hu ht hU g hg ht' c hc 1 (fun y h₁ h₀ => h y h₀ h₁)
      x hy ((he x).mpr hz)
  exact fun hz => chart_nonzero hfinite hzero hu ht hU g hg ht' c hc 0 (fun y h₀ h₁ => h y h₀ h₁)
    x hx ((he x).mpr hz)

theorem by_line (hfinite : H1) (hzero : H2) (h₃ : H3) [T2Space B] [CompactSpace B] (hu : Projective u) (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (s : B → Space 2) (hs : Continuous s)
    (hd : ∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (T i y).mulVec (s y)) (U i x))
    (hn : ∀ x, u x 0 = 0 → u x 1 = 0 → s x ≠ 0) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  have hh := line_test hfinite hzero hu ht hA.2.1 s hs (fun i _ => hd i i (ht.1 i).1) hn
  refine h₃ B F u v hv U T A ht hA s hs hh ?_
  intro i x hx a b hb
  let f := fun z => (T i ((U i).symm z)).mulVec (s ((U i).symm z))
  have hf (j : Fin 2) : AnalyticAt ℂ (fun z => f z j) (U i x) :=
    (coordinate j _).comp (f := f) (hd i x hx)
  have he : f (U i x) b ≠ 0 := by unfold f;rwa [(U i).left_inv hx]
  exact ((hf a).div (hf b) he).differentiableAt

end ProjectiveLine

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_179573.main := by
  intro h₁ h₂ h₃ h₄ B F _ _ _ _ _ _ u v hu hv U T A ht hA
  let sizes : Set ENat := {n | ∃ (S : B → B → Frame) (A' : Atlas (B × F)) (s : B → Space 2),
    BundleFrames U S ∧ Projectivizes u v S U A' ∧ Relation.EqvGen Direct A A' ∧
    Continuous s ∧ (∀ i x, x ∈ (U i).source → AnalyticAt ℂ
      (fun z => let y := (U i).symm z
        (S i y).mulVec (s y)) (U i x)) ∧
    n = {x | u x 0 = 0 ∧ u x 1 = 0 ∧ s x = 0}.encard}
  have hne : sizes.Nonempty := by
    refine ⟨_,T,A,fun _ => 0,ht,hA,.refl _,continuous_const,?_,rfl⟩
    intro i x hx
    simp only [Matrix.mulVec_zero]
    exact analyticAt_const
  obtain ⟨n,⟨S,A',s,hS,hA',ha,hs,hd,he⟩,hm⟩ := wellFounded_lt.has_min sizes hne
  have hn (x : B) (hx : u x 0 = 0) (hy : u x 1 = 0) : s x ≠ 0 := by
    intro hz
    obtain ⟨R,W,w,hR,hW,hw,hc,hf,hl⟩ :=
      h₄ B F u v hu hv U S A' hS hA' s hs hd ⟨x,hx,hy,hz⟩
    exact hm _ ⟨R,W,w,hR,hW,.trans _ _ _ ha hw,hc,hf,rfl⟩ (he.symm ▸ hl)
  obtain ⟨A₀,h₀,hh⟩ := ProjectiveLine.by_line h₁ h₂ h₃ hu hv hS hA' s hs hd hn
  exact ⟨A₀,h₀,.trans _ _ _ ha hh⟩

end OMA.R_mo_179573_R1
