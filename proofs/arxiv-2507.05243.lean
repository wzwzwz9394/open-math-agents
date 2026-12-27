import OMAStatements.S_arxiv_2507_05243

/-
Choi and Ghandehari, Conjecture 1.2.
The lower bound follows Runde's argument. For the converse we use the same
commutator average twice. On the kernel side its moments are odd powers
of a contraction. On the regular side its eigenvalues in the localized
matrix model give the ranks that control projective tensor cost.
-/
open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_arxiv_2507_05243

universe u

open scoped InnerProductSpace ComplexConjugate ComplexOrder

/- First take a pointwise limit of kernels obtained from bounded
approximate diagonals. All finite positive semidefinite constraints are
closed, and the two diagonal blocks control the entries by Cauchy–Schwarz. -/
open Filter Topology Set
abbrev Kern (H : Type u) := (H × Bool) → (H × Bool) → ℂ
def KM {H : Type u} (K : Kern H) {n : ℕ} (p : Fin n → H × Bool) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => K (p i) (p j)

variable {H : Type u} [Group H]
def Valid (K : Kern H) : Prop :=
  (∀ (g : H) (x y : H × Bool), K (g * x.1,x.2) (g * y.1,y.2) = K x y) ∧
  ∀ n (p : Fin n → H × Bool), (KM K p).PosSemidef

def Cert (f : H → ℂ) (c : ℝ≥0∞) : Prop :=
  ∃ K : Kern H, Valid K ∧ (∀ x, K (1,false) (x,true) = f x) ∧ ∀ p q, ‖K p q‖ₑ ≤ c

lemma Valid.original {K : Kern H} (h : Valid K) : PositiveInvariantKernel K := by
  refine ⟨?_,h.1,?_⟩
  · intro x y
    exact (congrFun (congrFun (h.2 2 ![x,y]).isHermitian 0) 1).symm
  · intro n p a
    have hq := (Complex.nonneg_iff.mp ((h.2 n p).dotProduct_mulVec_nonneg a)).1
    simpa [dotProduct,Matrix.mulVec,KM,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using hq

lemma Cert.le {f : H → ℂ} {c : ℝ≥0∞} (h : Cert f c) (hc : c < ⊤) :
    stieltjesNorm f ≤ c := by
  obtain ⟨K,hK,hf,hb⟩ := h
  refine sInf_le (s := {r : ℝ≥0∞ | _}) ⟨hc,K,hK.original,hf,fun i => ?_⟩
  exact (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans (by
    simpa [ofReal_norm] using hb (1,i) (1,i))

lemma Cert.add {f g : H → ℂ} {c d : ℝ≥0∞} (hf : Cert f c) (hg : Cert g d) :
    Cert (fun x => f x + g x) (c+d) := by
  obtain ⟨K,hK,ef,bf⟩ := hf
  obtain ⟨L,hL,eg,bg⟩ := hg
  refine ⟨K + L, ⟨?_,fun n p => (hK.2 n p).add (hL.2 n p)⟩,?_,?_⟩
  · intro a x y
    simp only [Pi.add_apply, hK.1 a x y, hL.1 a x y]
  · intro x
    simp only [Pi.add_apply, ef, eg]
  · exact fun p q => (enorm_add_le _ _).trans (add_le_add (bf p q) (bg p q))

lemma Cert.tensor {f g : H → ℂ} {c d : ℝ≥0∞} (hf : Cert f c) (hg : Cert g d) :
    Cert (fun x : H × H => f x.1 * g x.2⁻¹) (c*d) := by
  obtain ⟨K,hK,ef,bf⟩ := hf
  obtain ⟨L,hL,eg,bg⟩ := hg
  let l (x : (H × H) × Bool) := (x.1.1,x.2)
  let r (x : (H × H) × Bool) := (x.1.2,!x.2)
  refine ⟨fun p q => K (l p) (l q) * L (r q) (r p), ⟨?_,?_⟩,?_,?_⟩
  · intro a x y
    exact congrArg₂ (· * ·) (hK.1 a.1 (l x) (l y)) (hL.1 a.2 (r y) (r x))
  · intro n p
    exact (hK.2 n (l ∘ p)).hadamard (hL.2 n (r ∘ p)).transpose
  · intro x
    change K (1,false) (x.1,true) * L (x.2,false) (1,true) = _
    rw [ef, ← hL.1 x.2⁻¹ (x.2,false) (1,true)]
    simp [eg]
  · intro p q
    rw [enorm_mul]
    exact mul_le_mul' (bf _ _) (bg _ _)

lemma Cert.sum {ι : Type*} (s : Finset ι) (f : ι → H → ℂ) (c : ι → ℝ≥0∞)
    (h : ∀ i, Cert (f i) (c i)) :
    Cert (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,⟨fun _ _ _ => rfl, fun _ _ => Matrix.PosSemidef.zero⟩,?_,?_⟩ <;> simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih


lemma valid_closed : IsClosed {K : Kern H | Valid K} := by
  unfold Valid
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun g => isClosed_iInter fun x =>
    isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)) ?_
  refine isClosed_iInter fun n => isClosed_iInter fun p => ?_
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
    ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ ?_
  · have ex : ∀ a b : Matrix (Fin n) (Fin n) ℂ, a = b ↔ ∀ i j, a i j = b i j := fun a b => ⟨fun e _ _ => by rw [e],fun h => Matrix.ext h⟩
    simp only [ex, ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    simp only [Matrix.conjTranspose_apply, KM, Matrix.of_apply]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · refine isClosed_iInter fun x => ?_
    simp only [Complex.nonneg_iff,ofPred_and,dotProduct,Matrix.mulVec,KM,Matrix.of_apply]
    exact IsClosed.inter (isClosed_le continuous_const (by fun_prop))
      (isClosed_eq continuous_const (by fun_prop))

lemma compact_kernels (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    IsCompact {K : Kern H | Valid K ∧ ∀ p q, ‖K p q‖ₑ ≤ c} := by
  have h : IsCompact {K : Kern H | ∀ p q, ‖K p q‖ₑ ≤ c} := by
    have t : ∀ x : ℂ, ‖x‖ₑ ≤ c ↔ x ∈ Metric.closedBall (0:ℂ) c.toReal := by
      intro x
      rw [Metric.mem_closedBall,dist_zero_right,← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hc]
    simp_rw [t]
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_closedBall _ _
  exact t_of h
where
  t_of (h : IsCompact {K : Kern H | ∀ p q, ‖K p q‖ₑ ≤ c}) :
      IsCompact {K : Kern H | Valid K ∧ ∀ p q, ‖K p q‖ₑ ≤ c} :=
    h.inter_left valid_closed

lemma cert_closed (c : ℝ≥0∞) (hc : c ≠ ⊤) : IsClosed {f : H → ℂ | Cert f c} := by
  let F : Kern H → (H → ℂ) := fun K x => K (1,false) (x,true)
  have hf : Continuous F := by unfold F; fun_prop
  convert ((compact_kernels (H:=H) c hc).image hf).isClosed using 1
  ext f
  simp only [Cert, mem_ofPred_eq,mem_image, F, funext_iff]
  grind

lemma Cert.mono {f : H → ℂ} {c d : ℝ≥0∞} (h : Cert f c) (hle : c ≤ d) : Cert f d := by
  obtain ⟨K,hK,ef,bf⟩ := h
  exact ⟨K,hK,ef,fun x y => (bf x y).trans hle⟩

lemma cert_inf {f : H → ℂ} (s : Set ℝ≥0∞) (hc : sInf s < ⊤) (h : ∀ c ∈ s, Cert f c) :
    Cert f (sInf s) := by
  have hs : s.Nonempty := by
    by_contra! he
    simp [he] at hc
  obtain ⟨c,hc',hct⟩ := exists_lt_of_csInf_lt hs hc
  let t (r : ℝ≥0∞) := {K : Kern H | (∀ x, K (1,false) (x,true) = f x) ∧ ∀ p q, ‖K p q‖ₑ ≤ r}
  have cl (r) : IsClosed (t r) := by
    simp only [t, ofPred_and,ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)
  classical
  have ex := (compact_kernels (H:=H) c hct.ne).inter_iInter_nonempty (fun i : s => t i)
    (fun i => cl i)
  have aux (u : Finset s) : ∃ m ∈ s, m ≤ c ∧ ∀ i ∈ u, m ≤ (i : ℝ≥0∞) := by
    let v := insert c (u.image Subtype.val)
    have hv : v.Nonempty := ⟨c,by simp [v]⟩
    have hin := v.min'_mem hv
    refine ⟨v.min' hv,?_,v.min'_le _ (by simp [v]),fun i hi => v.min'_le _ ?_⟩
    · simp only [v,Finset.mem_insert,Finset.mem_image] at hin
      rcases hin with h|⟨i,_,h⟩
      · exact h.symm ▸ hc'
      · exact h ▸ i.property
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
  have hw := ex (by
    intro u
    obtain ⟨m,hm,hmc,hmu⟩ := aux u
    obtain ⟨K,hK,ef,bf⟩ := h m hm
    refine ⟨K,⟨hK,fun p q => (bf p q).trans hmc⟩,?_⟩
    exact mem_iInter₂.mpr fun i hi => ⟨ef,fun p q => (bf p q).trans (hmu i hi)⟩)
  obtain ⟨K,⟨hK,_⟩,ht⟩ := hw
  exact ⟨K,hK,(mem_iInter.mp ht ⟨c,hc'⟩).1, fun p q =>
    le_sInf fun a ha => (mem_iInter.mp ht ⟨a,ha⟩).2 p q⟩


section
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]

noncomputable def mv {a : G → ℂ} (ha : MemLp a 2 μ) (s : G) : Lp ℂ 2 μ :=
  (ha.comp_measurePreserving (measurePreserving_mul_left μ s⁻¹)).toLp _

lemma norm_mv {a : G → ℂ} (ha : MemLp a 2 μ) (s : G) :
    ‖mv ha s‖ = (eLpNorm a 2 μ).toReal := by
  rw [mv,Lp.norm_toLp,eLpNorm_comp_measurePreserving ha.aestronglyMeasurable
    (measurePreserving_mul_left μ _)]

lemma inner_mv {a b : G → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (s t : G) :
    ⟪mv ha s, mv hb t⟫_ℂ = ∫ x, b (t⁻¹*x) * conj (a (s⁻¹*x)) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ha.comp_measurePreserving (measurePreserving_mul_left μ s⁻¹)).coeFn_toLp,
    (hb.comp_measurePreserving (measurePreserving_mul_left μ t⁻¹)).coeFn_toLp] with x hx hy
  simp only [mv, hx, hy, Function.comp_apply,RCLike.inner_apply]

lemma invariant_mv {a b : G → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (s t g : G) :
    ⟪mv ha (g*s), mv hb (g*t)⟫_ℂ = ⟪mv ha s, mv hb t⟫_ℂ := by
  rw [inner_mv, inner_mv]
  simpa only [mul_inv_rev, mul_assoc] using
    (integral_mul_left_eq_self (μ:=μ) (fun x => b (t⁻¹*x) * conj (a (s⁻¹*x))) g⁻¹)

lemma inner_scale {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪NormedSpace.normalize x, NormedSpace.normalize y⟫_ℂ * (‖x‖:ℂ) * (‖y‖:ℂ) =
      ⟪x,y⟫_ℂ := by
  conv_rhs =>
    rw [← NormedSpace.norm_smul_normalize x, ← NormedSpace.norm_smul_normalize y]
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  ring

lemma normed_inner {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪NormedSpace.normalize x, NormedSpace.normalize y⟫_ℂ =
      (↑‖x‖:ℂ)⁻¹ * ((↑‖y‖:ℂ)⁻¹ * ⟪x,y⟫_ℂ) := by
  unfold NormedSpace.normalize
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_inv]

lemma norm_unit {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖NormedSpace.normalize x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (NormedSpace.norm_normalize h).le

lemma regular_cert {a b : G → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Cert (regularCoefficient μ a b) (eLpNorm a 2 μ * eLpNorm b 2 μ) := by
  let g : Bool → G → ℂ := fun z => if z then a else star b
  have hg (z) : MemLp (g z) 2 μ := by cases z; exact hb.star; exact ha
  let W (p : G × Bool) := mv (hg p.2) p.1
  let X (p : G × Bool) := NormedSpace.normalize (W p)
  let c := eLpNorm a 2 μ * eLpNorm b 2 μ
  let r := c.toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  refine ⟨fun p q => (r:ℂ) * ⟪X p,X q⟫_ℂ,⟨?_,?_⟩,?_,?_⟩
  · intro k p q
    apply congrArg ((r:ℂ) * ·)
    refine (normed_inner (mv (hg p.2) (k*p.1)) (mv (hg q.2) (k*q.1))).trans ?_
    refine Eq.trans ?_ (normed_inner (mv (hg p.2) p.1) (mv (hg q.2) q.1)).symm
    rw [invariant_mv,norm_mv,norm_mv,norm_mv,norm_mv]
  · intro n p
    exact (Matrix.posSemidef_gram ℂ (X ∘ p)).smul
      (show 0 ≤ (r:ℂ) by exact Complex.nonneg_iff.mpr ⟨hr,rfl⟩)
  · intro s
    have h := inner_scale (mv hb.star (1:G)) (mv ha s)
    rw [norm_mv,norm_mv,eLpNorm_star,inner_mv] at h
    simp only [Pi.star_apply,Complex.star_def, inv_one,one_mul,starRingEnd_self_apply] at h
    change (r:ℂ) * ⟪NormedSpace.normalize (mv hb.star (1:G)),
      NormedSpace.normalize (mv ha s)⟫_ℂ = _
    unfold regularCoefficient
    rw [←h]
    simp only [r,c,ENNReal.toReal_mul,Complex.ofReal_mul]
    ring!
  · intro p q
    have h : ‖⟪X p,X q⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans
      ((mul_le_mul (norm_unit _) (norm_unit _) (norm_nonneg _) zero_le_one).trans (by simp))
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hr h)) ?_
    exact ENNReal.ofReal_toReal_le
end


section
variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]

lemma fourier_cert {a : G → ℂ} (ha : fourierNorm μ a < ⊤) :
    Cert a (fourierNorm μ a) := by
  unfold fourierNorm at *
  refine cert_inf _ ha ?_
  rintro _ ⟨u,v,hu,hv,rfl,rfl⟩
  exact regular_cert hu hv

lemma proj_cert {D : G → G → ℂ} (hD : projectiveNorm μ D < ⊤) :
    Cert (fun t : G × G => D t.1 t.2⁻¹) (projectiveNorm μ D) := by
  unfold projectiveNorm at *
  refine cert_inf _ hD ?_
  rintro _ ⟨k,a,b,h,he,rfl⟩
  simp_rw [he]
  exact Cert.sum _ (fun i (t : G × G) => a i t.1 * b i t.2⁻¹) _
    fun i => (fourier_cert (h i).1).tensor (fourier_cert (h i).2)

lemma fourier_eval (a : G → ℂ) (x : G) : ‖a x‖ₑ ≤ fourierNorm μ a := by
  by_cases h : fourierNorm μ a < ⊤
  · obtain ⟨K,_,he,b⟩ := fourier_cert h
    rw [← he]
    exact b _ _
  · exact le_trans le_top (not_lt.mp h)

lemma proj_eval (D : G → G → ℂ) (x y : G) : ‖D x y‖ₑ ≤ projectiveNorm μ D := by
  by_cases h : projectiveNorm μ D < ⊤
  · obtain ⟨K,_,he,b⟩ := proj_cert h
    specialize he (x,y⁻¹)
    simp only [inv_inv] at he
    rw [← he]
    exact b _ _
  · rw [top_le_iff.mp (not_lt.mp h)]
    exact le_top

end
section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]

omit [MeasurableSpace G] [BorelSpace G] in
lemma neighborhood (x y : G) :
    ∃ K ∈ 𝓝 (1:G), IsCompact K ∧ (x ≠ y → ∀ a ∈ K, ∀ b ∈ K, x*a ≠ y*b) := by
  by_cases h : x = y
  · obtain ⟨K,hK,ho⟩ := exists_compact_mem_nhds (1:G)
    exact ⟨K,ho,hK,fun e => (e h).elim⟩
  obtain ⟨S,T,hs,ht,hx,hy,hd⟩ := t2_separation h
  have he : IsOpen ((fun z => x*z) ⁻¹' S ∩ (fun z => y*z) ⁻¹' T) :=
    (hs.preimage (continuous_const.mul continuous_id)).inter
      (ht.preimage (continuous_const.mul continuous_id))
  obtain ⟨K,hK,ho,hsub⟩ := exists_compact_subset (x:=(1:G)) he (by simp [hx,hy])
  exact ⟨K,mem_interior_iff_mem_nhds.mp ho,hK,fun _ a ha b hb eq =>
    disjoint_left.mp hd (hsub ha).1 (by change x*a ∈ T; rw [eq]; exact (hsub hb).2)⟩

lemma separate (x y : G) :
    ∃ a : G → ℂ, fourierNorm μ a < ⊤ ∧ a x ≠ 0 ∧ (x ≠ y → a y = 0) := by
  obtain ⟨K,h1,hK,hd⟩ := neighborhood x y
  let u := K.indicator (fun _ => (1:ℂ))
  let v := u ∘ (fun t => x⁻¹*t)
  have hu : MemLp u 2 μ := memLp_indicator_const 2 hK.measurableSet _
    (Or.inr (hK.measure_lt_top (μ:=μ)).ne)
  have hv : MemLp v 2 μ := hu.comp_measurePreserving (measurePreserving_mul_left μ x⁻¹)
  refine ⟨regularCoefficient μ u v, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (sInf_le ⟨u,v,hu,hv,rfl,rfl⟩)
      (ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top)
  · have he : regularCoefficient μ u v x = μ.real K • (1:ℂ) := by
      unfold regularCoefficient
      have eq : ∀ t, u (x⁻¹ * t) * v t = u (x⁻¹ * t) := by
        intro t
        by_cases h : x⁻¹*t ∈ K <;> simp [v,u,h]
      simp_rw [eq]
      rw [integral_mul_left_eq_self]
      exact integral_indicator_const _ hK.measurableSet
    rw [he]
    exact smul_ne_zero (ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds h1).ne'
      hK.measure_lt_top.ne).ne' one_ne_zero
  · intro h
    have eq : ∀ t, u (y⁻¹ * t) * v t = 0 := by
      intro t
      by_cases a : y⁻¹*t ∈ K
      · have b : x⁻¹*t ∉ K := fun b => hd h _ b _ a (by group)
        simp [v,u,b]
      · simp [u,a]
    simp [regularCoefficient,eq]
end

section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]

omit [T2Space G] [LocallyCompactSpace G] in
lemma one_test (p : G × G) (a : G → ℂ)
    (hn : a p.1 ≠ 0) (hz : p.1 ≠ p.2⁻¹ → a p.2⁻¹ = 0)
    (D : G → G → ℂ) (δ ε : ℝ≥0∞)
    (he : ε < δ * ‖a p.1‖ₑ)
    (h : projectiveNorm μ (fun x y => a x * D x y - D x y * a y) < ε ∧
      fourierNorm μ (fun x => a x * D x x - a x) < ε) :
    ‖D p.1 p.2⁻¹ - antiDiagonalIndicator p‖ₑ < δ := by
  rw [← ENNReal.mul_lt_mul_iff_left (show ‖a p.1‖ₑ ≠ 0 from mt enorm_eq_zero.mp hn)
    (enorm_ne_top : ‖a p.1‖ₑ ≠ ⊤),← enorm_mul]
  refine lt_trans ?_ he
  by_cases hp : p.2 = p.1⁻¹
  · rw [antiDiagonalIndicator,if_pos hp,hp,inv_inv,sub_mul,one_mul,mul_comm]
    exact lt_of_le_of_lt (fourier_eval (μ:=μ) _ p.1) h.2
  · have hz' := hz (by intro hh; exact hp (by rw [hh,inv_inv]))
    have hb := lt_of_le_of_lt (proj_eval (μ:=μ) _ p.1 p.2⁻¹) h.1
    rw [antiDiagonalIndicator,if_neg hp,sub_zero,mul_comm]
    simpa only [hz',mul_zero,sub_zero] using hb

lemma diagonal_cert {c : ℝ≥0∞} (hc : ApproximateDiagonalBound μ c) :
    Cert (antiDiagonalIndicator (G:=G)) c := by
  classical
  apply (cert_closed c hc.1.ne).closure_subset
  refine mem_closure_iff_nhds.mpr ?_
  intro s hs
  rw [nhds_pi,Filter.mem_pi] at hs
  obtain ⟨I,hI,t,ht,sub⟩ := hs
  choose r hr hrt using fun i => Metric.mem_nhds_iff.mp (ht i)
  choose a ha hn hz using fun p : G × G => separate μ p.1 p.2⁻¹
  have hl : ∀ i ∈ I, ∀ᶠ ε : ℝ≥0∞ in 𝓝[>] 0,
      ε < ENNReal.ofReal (r i) * ‖a i i.1‖ₑ := by
    intro i _
    have pos := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hr i)).ne'
      (mt enorm_eq_zero.mp (hn i))
    exact (eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ ε : ℝ≥0∞ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,he,he'⟩ := (pos.and ((Filter.eventually_all_finite hI).mpr hl)).exists
  obtain ⟨D,hd,h⟩ := hc.2 (hI.toFinset.image a) (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact ha i) ε he
  refine ⟨_,sub ?_, (proj_cert (hd.trans_lt hc.1)).mono hd⟩
  intro i hi
  have htest := one_test μ i (a i) (hn i) (hz i) D _ _ (he' i hi)
    (h _ (Finset.mem_image_of_mem a (hI.mem_toFinset.mpr hi)))
  apply hrt
  rw [Metric.mem_ball, dist_eq_norm]
  rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (hr i)] at htest
  exact htest

/-- Runde's lower bound, proved directly with the definitions of the question. -/
theorem runde :
    stieltjesNorm (antiDiagonalIndicator (G:=G)) ≤ amenabilityConstant μ := by
  refine le_sInf ?_
  intro c hc
  exact (diagonal_cert μ hc).le hc.1
end

end OMA.S_arxiv_2507_05243
namespace OMA.S_arxiv_2507_05243

/- The formal linear span of kernel vectors has a positive semidefinite
real form. Approximate projection and packing arguments work here even
before taking a quotient by the null space. -/
namespace Gram
noncomputable section
open Finsupp
variable {X : Type u} [Group X] {K : (X × Bool) → (X × Bool) → ℂ}
abbrev V (X : Type u) := (X × Bool) →₀ ℝ
def e (x : X × Bool) : V X := single x 1
def B (K : (X × Bool) → (X × Bool) → ℂ) : V X →ₗ[ℝ] V X →ₗ[ℝ] ℝ :=
  linearCombination ℝ (fun i => linearCombination ℝ (fun j => (K i j).re))

def U (g : X) : V X →ₗ[ℝ] V X := lmapDomain ℝ ℝ (fun i => (g * i.1, i.2))

@[simp] theorem Ue (g : X) (i : X × Bool) : U g (e i) = e (g * i.1, i.2) := by
  simp [e, U, lmapDomain_apply]

omit [Group X] in
@[simp] theorem Be (i j : X × Bool) : B K (e i) (e j) = (K i j).re := by
  simp [B, e]

theorem sym (h : PositiveInvariantKernel K) (x y : V X) : B K x y = B K y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih ik => simp [ih, ik]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih ik => simp [ih, ik]
    | single j b =>
      simp [B, h.1 i j]
      ring

theorem unitary (h : PositiveInvariantKernel K) (g : X) (x y : V X) :
    B K (U g x) (U g y) = B K x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih ik => simp [ih, ik]
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih ik => simp [ih, ik]
    | single j b =>
      simp [B, U, lmapDomain_apply, h.2.1 g i j]

theorem pos (h : PositiveInvariantKernel K) (x : V X) : 0 ≤ B K x x := by
  classical
  let s := x.support
  let E := s.equivFin.symm
  let F (i j : X × Bool) := x i * (x j * (K i j).re)
  have hsum (f : X × Bool → ℝ) : ∑ i, f (E i) = ∑ i ∈ s, f i :=
    (Equiv.sum_comp E (fun i => f i.val)).trans (Finset.sum_coe_sort s f)
  have hp := h.2.2 s.card (fun i => E i) (fun i => (x (E i) : ℂ))
  simp only [Complex.re_sum, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc] at hp
  change 0 ≤ ∑ i, ∑ j, F (E i) (E j) at hp
  simp_rw [hsum] at hp
  rw [hsum (fun i => ∑ j ∈ s, F i j)] at hp
  simpa only [B, linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, s, F] using hp

def W (X : Type u) := Submodule.span ℝ (Set.range (fun x : X => e (x,true)))

omit [Group X] in
theorem memW (x : X) : e (x,true) ∈ W X := Submodule.subset_span ⟨x,rfl⟩

theorem stable {v : V X} (hv : v ∈ W X) (g : X) : U g v ∈ W X := by
  induction hv using Submodule.span_induction with
  | mem _ hi => obtain ⟨i,rfl⟩ := hi; rw [Ue]; exact memW _
  | zero => rw [map_zero]; exact (W X).zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact (W X).add_mem hx hy
  | smul a _ _ hx => rw [map_smul]; exact (W X).smul_mem a hx

theorem fin {v : V X} (hv : v ∈ W X) (K : (X × Bool) → (X × Bool) → ℂ) :
    ∃ S : Finset X, ∀ g : X, (∀ s ∈ S, (K (1,false) (g * s,true)).re = 0) →
      B K (e (1,false)) (U g v) = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    exact ⟨{i}, fun g hg => by simpa using hg i (by simp)⟩
  | zero => exact ⟨∅, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨A,hA⟩ := hx
    obtain ⟨D,hD⟩ := hy
    refine ⟨A ∪ D, fun g hg => ?_⟩
    rw [map_add, map_add, hA g (fun i hi => hg i (Finset.mem_union_left _ hi)),
      hD g (fun i hi => hg i (Finset.mem_union_right _ hi)), zero_add]
  | smul a _ _ hx =>
    obtain ⟨A,hA⟩ := hx
    exact ⟨A, fun g hg => by rw [map_smul, map_smul, hA g hg, smul_zero]⟩

theorem proj (h : PositiveInvariantKernel K) (p : V X) {C δ : ℝ}
    (hp : B K p p ≤ C) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ v ∈ W X, B K v v ≤ 4 * C + 2 ∧
      ∀ w ∈ W X, B K w w ≤ 4 * C + 2 →
        B K (p-v) w ≤ δ * (4 * C + 3) := by
  let S : Set ℝ := {r | ∃ v ∈ W X, B K (p-v) (p-v) = r}
  have h0 : B K p p ∈ S := ⟨0, (W X).zero_mem, by simp⟩
  have hb : BddBelow S := ⟨0, by rintro _ ⟨x,_,rfl⟩; exact pos h _⟩
  obtain ⟨_,⟨v,hv,rfl⟩,hs⟩ := exists_lt_of_csInf_lt (s := S) ⟨_, h0⟩
    (lt_add_of_pos_right (sInf S) (show 0 < δ^2 by positivity))
  have hr : B K (p-v) (p-v) ≤ C + 1 := hs.le.trans (add_le_add ((csInf_le hb h0).trans hp) ((sq_le_one_iff₀ hd.le).mpr hd'))
  refine ⟨v,hv,?_,?_⟩
  · have hn := pos h (p+p-v)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hr hn
    linarith
  · intro w hw hw'
    have hw0 : B K (p-v) (p-v) < B K (p-v-δ • w) (p-v-δ • w) + δ^2 := by
      refine hs.trans_le (add_le_add_left ?_ _)
      exact csInf_le hb ⟨v + δ • w, (W X).add_mem hv ((W X).smul_mem _ hw), by rw [sub_add_eq_sub_sub]⟩
    have ht : B K (p-v) (p-v) < B K (p-v) (p-v) - 2 * δ * B K (p-v) w +
        δ^2 * B K w w + δ^2 := by
      generalize p - v = u at hw0 ⊢
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        sym h w u] at hw0
      linarith
    apply le_of_mul_le_mul_left _ hd
    linarith only [ht,sq_nonneg δ,mul_le_mul_of_nonneg_left hw' (sq_nonneg δ),
      mul_nonneg (sq_nonneg δ) ((pos h p).trans hp)]

theorem UU (g t : X) (v : V X) : U g (U t v) = U (g*t) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx,hy]
  | single i a => simp [U,lmapDomain_apply,mul_assoc]

theorem U1 (v : V X) : U 1 v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx,hy]
  | single i a => simp [U,lmapDomain_apply]

theorem shift (h : PositiveInvariantKernel K) (g : X) (x y : V X) :
    B K (U g x) y = B K x (U g⁻¹ y) := by
  simpa only [UU, mul_inv_cancel, U1] using (unitary h g x (U g⁻¹ y))

theorem small (h : PositiveInvariantKernel K) {C δ : ℝ}
    {v : V X} (hap : ∀ w ∈ W X, B K w w ≤ 4 * C + 2 →
        B K (e (1,false) - v) w ≤ δ * (4 * C + 3))
    (g : X) {w : V X} (hw : w ∈ W X) (hc : B K w w ≤ 4 * C + 2) :
    B K (e (g,false)) w - B K (U g v) w ≤ δ * (4 * C + 3) := by
  have hi := hap _ (stable hw g⁻¹) (by rw [unitary h]; exact hc)
  rw [← shift h g, map_sub, Ue, mul_one, map_sub, LinearMap.sub_apply] at hi
  exact hi

open Finset
theorem packing (h : PositiveInvariantKernel K) {C t : ℝ} (hC : 1 ≤ C)
    {n : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) (htn : n * t ≤ 1)
    (a : Fin n → V X) (q : V X) (hq : B K q q ≤ C)
    (ha : ∀ i, B K (a i) (a i) ≤ 4*C+2)
    (had : ∀ i j, i ≠ j → B K (a i) (a j) ≤ t)
    (haq : ∀ i, 1 - B K (a i) q ≤ t) :
    (n : ℝ) ≤ (4*C+4)^2 * C := by
  let u := ∑ i, a i
  have hb (i : Fin n) : B K (a i) u ≤ 4*C+3 := by
    unfold u
    rw [map_sum]
    calc
      _ ≤ ∑ j : Fin n, ((if j=i then 4*C+2 else 0) + t) := by
        refine sum_le_sum fun j _ => ?_
        split_ifs with he
        · subst j; exact (ha i).trans (le_add_of_nonneg_right ht)
        · simpa only [zero_add] using had i j (Ne.symm he)
      _ ≤ 4*C+3 := by rw [sum_add_distrib, Finset.sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  have huu : B K u u ≤ n * (4*C+3) := by
    calc
      _ = ∑ i, B K (a i) u := by
        exact congrArg (fun z : V X →ₗ[ℝ] ℝ => z u) (map_sum (B K) a univ) |>.trans (LinearMap.sum_apply _ _ _)
      _ ≤ ∑ _ : Fin n, (4*C+3) := sum_le_sum fun i _ => hb i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have huq : n * (3/4 : ℝ) ≤ B K u q := by
    unfold u
    rw [map_sum, LinearMap.sum_apply]
    simpa using (sum_le_sum (s := (univ : Finset (Fin n))) (f := fun _ => (3/4 : ℝ))
      (g := fun i => B K (a i) q) fun i _ => by linarith [haq i])
  let M := 4*C+4
  have hM : 0 ≤ M := by unfold M; linarith
  have hq' := mul_le_mul_of_nonneg_left hq (sq_nonneg M)
  have huq' := mul_le_mul_of_nonneg_left huq hM
  have hx := pos h (u-M • q)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, sym h q u] at hx
  unfold M at hq' huq' hx
  linarith [mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) n)]
end
end Gram

/- Let H be the subgroup of elements with finite conjugacy class.
Packing bounds the index of H. If H has no abelian subgroup of finite
index, independent noncommuting pairs give arbitrarily large triangular
matrices with uniformly bounded Gram factorizations. Bisecting their
columns repeatedly contradicts positivity. -/
namespace Almost
open Subgroup
open scoped Pointwise
variable {G : Type u} [Group G]

def fc (G : Type u) [Group G] : Subgroup G where
  carrier := {g | (centralizer ({g} : Set G)).FiniteIndex}
  one_mem' := by
    change (centralizer ({1} : Set G)).FiniteIndex
    apply finiteIndex_of_le (H := ⊤)
    intro g _
    simp [mem_centralizer_singleton_iff]
  mul_mem' := by
    intro x y hx hy
    have : (centralizer ({x} : Set G)).FiniteIndex := hx
    have : (centralizer ({y} : Set G)).FiniteIndex := hy
    apply finiteIndex_of_le (H := centralizer ({x} : Set G) ⊓ centralizer ({y} : Set G))
    intro g hg
    have h1 := mem_centralizer_singleton_iff.mp hg.1
    have h2 := mem_centralizer_singleton_iff.mp hg.2
    rw [mem_centralizer_singleton_iff, ← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  inv_mem' := by
    intro x hx
    have : (centralizer ({x} : Set G)).FiniteIndex := hx
    apply finiteIndex_of_le (H := centralizer ({x} : Set G))
    intro g hg
    exact mem_centralizer_singleton_iff.mpr (Commute.inv_right
      (show Commute g x from mem_centralizer_singleton_iff.mp hg))

theorem avoid {I : Type*} [Fintype I] (c d : I → G)
    (hc : ∀ i, c i ∉ fc G) : ∃ t : G, ∀ i, t * c i * t⁻¹ ≠ d i := by
  classical
  by_contra! he
  have rep (i : I) : ∃ y : G, ∀ t : G, t * c i * t⁻¹ = d i →
      t ∈ y • (↑(centralizer ({c i} : Set G)) : Set G) := by
    by_cases h : ∃ y : G, y * c i * y⁻¹ = d i
    · obtain ⟨y,hy⟩ := h
      refine ⟨y,fun t ht => Set.mem_smul_set.mpr ⟨y⁻¹*t,?_,mul_inv_cancel_left y t⟩⟩
      apply mem_centralizer_singleton_iff.mpr
      calc
        _ = y⁻¹ * (t * c i * t⁻¹) * t := by group
        _ = y⁻¹ * (y * c i * y⁻¹) * t := by rw [ht,hy]
        _ = _ := by group
    · exact ⟨1,fun t ht => False.elim (h ⟨t,ht⟩)⟩
  choose y hy using rep
  have hcvr : (⋃ i ∈ Finset.univ, y i • (↑(centralizer ({c i} : Set G)) : Set G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨i,hi⟩ := he t
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hy i t hi⟩
  obtain ⟨i,_,hi⟩ := exists_finiteIndex_of_leftCoset_cover hcvr
  exact hc i hi

theorem config [Infinite (G ⧸ fc G)] (n : ℕ) (S : Finset (G × G)) :
    ∃ (g : Fin n → G × G) (y : G × G),
      (∀ i, antiDiagonalIndicator ((g i)⁻¹ * y) = 1) ∧
      ∀ i j, i ≠ j → ∀ s ∈ S, antiDiagonalIndicator ((g i)⁻¹ * g j * s) = 0 := by
  classical
  let t := Infinite.natEmbedding (G ⧸ fc G)
  choose r hr using (QuotientGroup.mk_surjective (s := fc G))
  let a (i : Fin n) := (r (t i.val))⁻¹
  have hd (i j : Fin n) (hij : i ≠ j) : a i * (a j)⁻¹ ∉ fc G := by
    intro hc
    simp only [a, inv_inv] at hc
    have he := QuotientGroup.eq.mpr hc
    rw [hr,hr] at he
    exact hij (Fin.ext (t.injective he))
  let I := {p : Fin n × Fin n // p.1 ≠ p.2} × ↥S
  let c (i : I) := a i.1.val.1 * (a i.1.val.2)⁻¹
  let d (i : I) := ((a i.1.val.1)⁻¹ * a i.1.val.2 * i.2.val.1)⁻¹ * i.2.val.2⁻¹
  obtain ⟨b,hb⟩ := avoid c d (fun i => hd _ _ i.1.property)
  refine ⟨fun i => (a i,(a i)⁻¹*b⁻¹), (b⁻¹,1),?_,?_⟩
  · intro i
    simp [antiDiagonalIndicator]
  · intro i j hij s hs
    unfold antiDiagonalIndicator
    apply if_neg
    simp only [Prod.snd_mul,Prod.fst_mul,Prod.snd_inv,Prod.fst_inv,mul_inv_rev,inv_inv]
    intro he
    apply hb (⟨(i,j),hij⟩,⟨s,hs⟩)
    change b * (a i * (a j)⁻¹) * b⁻¹ = ((a i)⁻¹ * a j * s.1)⁻¹ * s.2⁻¹
    rw [← eq_mul_inv_iff_mul_eq] at he
    simpa only [mul_assoc, mul_inv_rev, inv_inv] using he

open Gram
variable {K : ((G × G) × Bool) → ((G × G) × Bool) → ℂ}

theorem diagonal (h : PositiveInvariantKernel K)
    (g : G × G) (i : Bool) :
    B K (e (g,i)) (e (g,i)) = (K (1,i) (1,i)).re := by
  rw [Be]
  simpa using congrArg Complex.re (h.2.1 g (1,i) (1,i))

theorem cross (h : PositiveInvariantKernel K)
    (hk : ∀ x, K (1,false) (x,true) = antiDiagonalIndicator x) (g y : G × G) :
    B K (e (g,false)) (e (y,true)) = (antiDiagonalIndicator (g⁻¹ * y)).re := by
  rw [Be, ← hk]
  simpa using congrArg Complex.re (h.2.1 g⁻¹ (g,false) (y,true)).symm

theorem finite_fc (h : PositiveInvariantKernel K)
    (hk : ∀ x, K (1,false) (x,true) = antiDiagonalIndicator x)
    {C : ℝ} (hC : 1 ≤ C) (hb : ∀ i : Bool, (K (1,i) (1,i)).re ≤ C) :
    (fc G).FiniteIndex := by
  classical
  rw [finiteIndex_iff_finite_quotient]
  by_contra hnf
  have : Infinite (G ⧸ fc G) := ⟨hnf⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((4*C+4)^2 * C)
  let t : ℝ := 1 / (n+4 : ℝ)
  let δ := t / (4*C+3)
  have hp : 0 < 4*C+3 := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/4 := by unfold t; exact one_div_le_one_div_of_le (by norm_num) (by simp)
  have htn : n * t ≤ 1 := by
    rw [show t = 1 / (n+4 : ℝ) from rfl, ← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hd : 0 < δ := div_pos ht hp
  have hd' : δ ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hdt : δ * (4*C+3) = t := div_mul_cancel₀ _ hp.ne'
  obtain ⟨v,hv,hr,hap⟩ := proj h (e (1,false)) ((diagonal h _ _).le.trans (hb false)) hd hd'
  obtain ⟨S,hS⟩ := Gram.fin hv K
  obtain ⟨g,y,hg,ho⟩ := config n S
  have hs (i j : Fin n) (hij : i ≠ j) : B K (e (g i,false)) (U (g j) v) = 0 := by
    have hh := hS ((g i)⁻¹ * g j) (by intro s hs; rw [hk,ho i j hij s hs,Complex.zero_re])
    rw [← UU, ← shift h, Ue,mul_one] at hh
    exact hh
  apply hn.not_ge
  refine packing h hC ht.le ht' htn (fun i => U (g i) v) (e (y,true))
    ((diagonal h _ _).le.trans (hb true)) (fun i => (unitary h _ _ _).le.trans hr) ?_ ?_
  · intro i j hij
    have ht0 := small h hap (g i) ((W _).neg_mem (stable hv (g j))) (by
      simp only [map_neg, LinearMap.neg_apply, neg_neg, unitary h]; exact hr)
    simpa only [map_neg, hs i j hij, neg_zero, zero_sub, neg_neg, hdt] using ht0
  · intro i
    have ht0 := small h hap (g i) (memW y) (by rw [diagonal h]; linarith [hb true])
    simpa only [cross h hk, hg, Complex.one_re, hdt] using ht0


def VA (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x

theorem more (hf : (fc G).FiniteIndex) (hn : ¬VA G) {n : ℕ}
    {a b : ℕ → G} (ha : ∀ i < n, a i ∈ fc G) (hb : ∀ i < n, b i ∈ fc G) :
    ∃ x ∈ fc G, ∃ d ∈ fc G, x*d ≠ d*x ∧ ∀ i < n, x*b i = b i*x ∧ d*a i = a i*d := by
  let A := ⨅ i : Fin n, centralizer ({a i} : Set G)
  let D := ⨅ i : Fin n, centralizer ({b i} : Set G)
  have : A.FiniteIndex := finiteIndex_iInf (fun i => ha i i.isLt)
  have : D.FiniteIndex := finiteIndex_iInf (fun i => hb i i.isLt)
  let H := fc G ⊓ A ⊓ D
  have hne : ¬ ∀ x ∈ H, ∀ y ∈ H, x*y = y*x := fun h => hn ⟨H,by unfold H; infer_instance,h⟩
  push Not at hne
  obtain ⟨x,hx,d,hd,hxd⟩ := hne
  refine ⟨x,hx.1.1,d,hd.1.1,hxd,fun i hi => ?_⟩
  exact ⟨mem_centralizer_singleton_iff.mp (mem_iInf.mp hx.2 ⟨i,hi⟩),
    mem_centralizer_singleton_iff.mp (mem_iInf.mp hd.1.2 ⟨i,hi⟩)⟩

theorem triangle (hf : (fc G).FiniteIndex) (hn : ¬VA G) (n : ℕ) :
    ∃ a b : ℕ → G, (∀ i < n, a i ∈ fc G) ∧ (∀ j < n, b j ∈ fc G) ∧
      ∀ i < n, ∀ j < n, a i * b j = b j * a i ↔ j < i := by
  induction n with
  | zero => exact ⟨1,1,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,ht⟩ := ih
    obtain ⟨x,hx,d,hd,hne,hc⟩ := more hf hn ha hb
    let f : ℕ → G := fun i => Nat.casesOn i x a
    let l : ℕ → G := fun j => Nat.casesOn j d (fun k => d*b k)
    refine ⟨f,l,?_,?_,?_⟩
    · rintro (_|i) hi
      · exact hx
      · exact ha i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_|j) hj
      · exact hd
      · exact (fc G).mul_mem hd (hb j (Nat.lt_of_succ_lt_succ hj))
    · rintro (_|i) hi (_|j) hj
      · exact iff_of_false hne (Nat.lt_irrefl 0)
      · change x * (d * b j) = d * b j * x ↔ j.succ < 0
        rw [← mul_assoc, mul_assoc d, ← (hc j (Nat.lt_of_succ_lt_succ hj)).1,
          ← mul_assoc, mul_left_inj]
        exact iff_of_false hne (Nat.not_lt_zero _)
      · exact iff_of_true (hc i (Nat.lt_of_succ_lt_succ hi)).2.symm (Nat.succ_pos _)
      · change a i * (d*b j) = (d*b j)*a i ↔ j.succ < i.succ
        rw [← mul_assoc, ← (hc i (Nat.lt_of_succ_lt_succ hi)).2,
          mul_assoc, mul_assoc d (b j), mul_right_inj, Nat.succ_lt_succ_iff]
        exact ht i (Nat.lt_of_succ_lt_succ hi) j (Nat.lt_of_succ_lt_succ hj)

open scoped Classical
theorem marked (h : PositiveInvariantKernel K)
    (hk : ∀ x, K (1,false) (x,true) = antiDiagonalIndicator x) (x y : G) :
    B K (e ((x,x⁻¹),false)) (e ((y,y⁻¹),true)) =
      if x * y = y * x then (1:ℝ) else 0 := by
  classical
  have he : x * y⁻¹ = y⁻¹ * x ↔ x * y = y * x :=
    ⟨fun w => by simpa using (show Commute x y⁻¹ from w).inv_right.eq,
      fun w => (show Commute x y from w).inv_right.eq⟩
  rw [cross h hk]
  simp only [antiDiagonalIndicator,Prod.snd_mul,Prod.fst_mul,Prod.snd_inv,Prod.fst_inv,
    inv_inv,mul_inv_rev,he]
  split <;> simp

section
variable {X : Type u} [Group X] {L : (X × Bool) → (X × Bool) → ℂ} {C : ℝ}
theorem split_cost (h : PositiveInvariantKernel L) (hC : 1 ≤ C)
    {p v w : V X} (hp : B L p p ≤ C) (hv : B L p v = 1) (hw : B L p w = 0) :
    1 ≤ C * B L (v-w) (v-w) := by
  have hd : B L p (v-w) = 1 := by rw [map_sub,hv,hw,sub_zero]
  generalize v-w = a at hd ⊢
  have hnn := pos h (C • a - p)
  simp only [map_sub,map_smul, LinearMap.smul_apply, LinearMap.sub_apply,smul_eq_mul,
    sym h a p,hd] at hnn
  apply le_of_mul_le_mul_left _ (show 0 < C by linarith)
  linarith

theorem dyadic (h : PositiveInvariantKernel L) (hC : 1 ≤ C)
    (p q : ℕ → V X) (hp : ∀ i, B L (p i) (p i) ≤ C) (hq : ∀ j, B L (q j) (q j) ≤ C)
    {n : ℕ} (ht : ∀ i < n, ∀ j < n, B L (p i) (q j) = if j < i then 1 else 0)
    (k a : ℕ) (ha : a + 2^k ≤ n) :
    ∃ v : V X, 4*C*B L v v ≤ 4*C^2 - k ∧
      (∀ i < n, i ≤ a → B L (p i) v = 0) ∧ (∀ i < n, a+2^k ≤ i → B L (p i) v = 1) := by
  induction k generalizing a with
  | zero =>
    have ha' : a < n := by simpa using ha
    refine ⟨q a,?_,?_,?_⟩
    · push_cast
      linarith only [mul_le_mul_of_nonneg_left (hq a) (show 0 ≤ C by linarith)]
    · intro i hi hia; rw [ht i hi a ha',if_neg (not_lt.mpr hia)]
    · intro i hi hia; rw [ht i hi a ha',if_pos (by simpa using hia)]
  | succ k ih =>
    rw [pow_succ] at ha
    have hpow : 0 < 2^k := by positivity
    have hm : a+2^k < n := by omega
    obtain ⟨v,hv,hv₀,hv₁⟩ := ih a hm.le
    obtain ⟨w,hw,hw₀,hw₁⟩ := ih (a+2^k) (by omega)
    have ht' := split_cost h hC (hp _) (hv₁ _ hm le_rfl) (hw₀ _ hm le_rfl)
    refine ⟨(2⁻¹ : ℝ) • (v+w),?_,?_,?_⟩
    · simp only [map_sub, map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.sub_apply, smul_eq_mul,Nat.cast_succ] at ht' ⊢
      linarith
    · intro i hi hia
      rw [map_smul,map_add,hv₀ i hi hia,hw₀ i hi (by omega),zero_add,smul_zero]
    · intro i hi hia
      rw [pow_succ] at hia
      rw [map_smul,map_add,hv₁ i hi (by omega),hw₁ i hi (by omega),smul_eq_mul]
      norm_num
end

theorem va_kernel (h : PositiveInvariantKernel K)
    (hk : ∀ x, K (1,false) (x,true) = antiDiagonalIndicator x)
    {C : ℝ} (hC : 1 ≤ C) (hb : ∀ i : Bool, (K (1,i) (1,i)).re ≤ C) :
    VA G := by
  by_contra hn
  obtain ⟨k,hk'⟩ := exists_nat_gt (4*C^2)
  obtain ⟨a,b,_,_,ht⟩ := triangle (finite_fc h hk hC hb) hn (2^k)
  let p := fun i => e ((a i,(a i)⁻¹),false)
  let q := fun j => e ((b j,(b j)⁻¹),true)
  have ha (i : ℕ) : B K (p i) (p i) ≤ C := (diagonal h _ _).le.trans (hb false)
  have hd (i : ℕ) : B K (q i) (q i) ≤ C := (diagonal h _ _).le.trans (hb true)
  have he (i : ℕ) (hi : i < 2^k) (j : ℕ) (hj : j < 2^k) :
      B K (p i) (q j) = if j < i then 1 else 0 := by
    unfold p q
    rw [marked h hk]
    simp only [ht i hi j hj]
  obtain ⟨v,hv,_⟩ := dyadic h hC p q ha hd he k 0 (by simp)
  exact (not_lt.mpr ((mul_nonneg (by linarith : 0 ≤ 4*C) (pos h v)).trans hv))
    (sub_neg.mpr hk')

theorem va (h : stieltjesNorm (antiDiagonalIndicator (G := G)) < ⊤) : VA G := by
  unfold stieltjesNorm at h
  obtain ⟨r,⟨hr,K,hK,hk,hb⟩,_⟩ := sInf_lt_iff.mp h
  apply va_kernel hK hk (le_max_left 1 r.toReal)
  intro i
  apply le_max_of_le_right
  have hi := ENNReal.toReal_mono hr.ne (hb i)
  rw [ENNReal.toReal_ofReal (by simpa using pos hK (e (1,i)))] at hi
  exact hi

end Almost
end OMA.S_arxiv_2507_05243

namespace OMA.S_arxiv_2507_05243.Approx
open Polynomial Filter Topology
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℝ A]
def advance (P : ℝ[X]) := C (2⁻¹:ℝ) * (C 3 * P - X * P^3)
def sequence : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => advance (sequence n)

lemma aeval_advance (x : A) (P : ℝ[X]) :
    aeval x (advance P) = (2⁻¹:ℝ) • ((3:ℝ) • aeval x P - x * aeval x P^3) := by
  simp only [advance,map_mul,map_sub,map_pow,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul]

lemma on_proj (x p : A) {w : ℝ} (h : x*p = w • p) (P : ℝ[X]) :
    (aeval x P)*p = P.eval w • p := by
  have hh (n : ℕ) : x^n*p = w^n • p := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,ih,mul_smul_comm,h,smul_smul,pow_succ]
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add,add_mul,a,b,eval_add,add_smul]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul,smul_mul_assoc,hh,smul_smul,eval_mul,eval_C,eval_pow,eval_X]

lemma preserve {x y : A} (h : Commute x y) (P : ℝ[X]) : Commute (aeval x P) y := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add];exact a.add_left b
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
    exact Commute.mul_left (Algebra.commutes _ _) (h.pow_left _)

lemma comparison {B : Type*} [Ring B] [Algebra ℝ B] (x : A) (y : B)
    (f : A →ₗ[ℝ] ℝ) (g : B →ₗ[ℝ] ℝ)
    (h : ∀ n : ℕ, f (x^n) = g (y^n)) (P : ℝ[X]) :
    f (aeval x P) = g (aeval y P) := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add,map_add,map_add,map_add,a,b]
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,
      Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,h]

lemma advance_apply (x : A) (P : ℝ[X]) :
    aeval (x^2) (advance P) * x =
      (2⁻¹:ℝ) • ((3:ℝ) • (aeval (x^2) P * x) - (aeval (x^2) P * x)^3) := by
  have hc := preserve ((Commute.refl x).pow_left 2) P
  rw [aeval_advance,smul_mul_assoc,sub_mul,smul_mul_assoc,hc.mul_pow,
    (hc.pow_left 3 |>.pow_right 2).symm.eq,mul_assoc,pow_succ x 2]

def Fits (m : ℕ) (P : ℝ[X]) :=
  ∀ n : ℕ, 0 < n → n ≤ m → (n : ℝ) ≤ P.eval (((n : ℝ)⁻¹)^2)

lemma atom_value {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {P : ℝ[X]} (hf : Fits m P)
    (hle : n ≤ m) (x p : A) (h : (n:ℝ)^2 • (x*p) = (m:ℝ)^2 • p) :
    ∃ c : ℝ, (n:ℝ) ≤ c ∧ aeval (((m:ℝ)^2)⁻¹ • x) P * p = c • p := by
  refine ⟨_,hf n hn hle,on_proj _ _ ?_ P⟩
  rw [smul_mul_assoc]
  have he := congrArg (fun z : A => (((m:ℝ)^2)⁻¹*((n:ℝ)^2)⁻¹) • z) h
  rw [inv_pow]
  rw [smul_smul,smul_smul] at he
  convert he using 2 <;> field_simp

lemma real_add {x : ℝ} (P : ℝ[X]) (ε : ℝ) :
    (P + C ε).eval x = P.eval x + ε := by simp
end
end OMA.S_arxiv_2507_05243.Approx
namespace OMA.S_arxiv_2507_05243


/- Pass to a real Hilbert space model of the kernel. Average a
representation over coset lifts, symmetrize, and take a weak limit along
a filter escaping conjugacy constraints outside H. -/
namespace Hmodel
open UniformSpace Gram
open scoped RealInnerProductSpace
structure Model (X : Type u) [Group X] (K : (X × Bool) → (X × Bool) → ℂ) where
  E : Type u
  [normed : NormedAddCommGroup E]
  [ip : InnerProductSpace ℝ E]
  [complete : CompleteSpace E]
  action : X → E →L[ℝ] E
  one_ : ∀ v, action 1 v = v
  mul_ : ∀ g t v, action g (action t v) = action (g*t) v
  isom : ∀ g v, ‖action g v‖ = ‖v‖
  pair : ∀ g v w, ⟪action g v,action g w⟫ = ⟪v,w⟫
  vec : Bool → E
  kernel : ∀ x i j, ⟪vec i,action x (vec j)⟫ = (K (1,i) (x,j)).re

instance {X : Type u} [Group X] {K : (X × Bool) → (X × Bool) → ℂ} (M : Model X K) :
    NormedAddCommGroup M.E := M.normed
instance {X : Type u} [Group X] {K : (X × Bool) → (X × Bool) → ℂ} (M : Model X K) :
    InnerProductSpace ℝ M.E := M.ip
instance {X : Type u} [Group X] {K : (X × Bool) → (X × Bool) → ℂ} (M : Model X K) :
    CompleteSpace M.E := M.complete

variable {X : Type u} [Group X] {K : (X × Bool) → (X × Bool) → ℂ}
theorem existence (h : PositiveInvariantKernel K) : Nonempty (Model X K) := by
  let c : PreInnerProductSpace.Core ℝ (V X) := {
    inner := fun x y => B K x y
    conj_inner_symm := fun x y => sym h y x
    re_inner_nonneg := pos h
    add_left := fun x y z => by simp
    smul_left := fun x y r => by simp
  }
  let : SeminormedAddCommGroup (V X) := InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)
  let : InnerProductSpace ℝ (V X) := InnerProductSpace.ofCore c
  have ii (v w : V X) : ⟪v,w⟫ = B K v w := rfl
  have iso (g : X) (v : V X) : ‖U g v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ii, ii, unitary h]
  let A (g : X) := (U g).mkContinuous 1 (fun v => (iso g v).le.trans (by rw [one_mul]))
  let L (g : X) := (A g).completion
  have coeL (g : X) (v : V X) : L g (v : Completion (V X)) = ↑(U g v) := by
    unfold L
    rw [ContinuousLinearMap.completion_apply_coe]
    rfl
  refine ⟨⟨Completion (V X), L, ?_, ?_, ?_, ?_, fun i => ↑(e ((1:X),i)), ?_⟩⟩
  · intro v
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (L 1).continuous continuous_id
    | ih w => rw [coeL, U1]
  · intro g t v
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq ((L g).continuous.comp (L t).continuous) (L _).continuous
    | ih w => rw [coeL,coeL,coeL,UU]
  · intro g v
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (L g).continuous.norm continuous_norm
    | ih w => rw [coeL,Completion.norm_coe,Completion.norm_coe,iso]
  · intro g v w
    induction v, w using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b => rw [coeL,coeL,Completion.inner_coe,Completion.inner_coe,ii,ii,unitary h]
  · intro g i j
    rw [coeL,Ue,mul_one,Completion.inner_coe,ii,Be]
open Filter Topology
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def Good (T : E →ₗ[ℝ] E) : Prop :=
  (∀ v, ‖T v‖ ≤ ‖v‖) ∧ ∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫

theorem weak {ι : Type*} (l : Ultrafilter ι) (L : ι → E →ₗ[ℝ] E) (hL : ∀ i, Good (L i)) :
    ∃ T : E →ₗ[ℝ] E, Good T ∧ ∀ v w : E, Tendsto (fun i => ⟪L i v,w⟫) (l : Filter ι) (𝓝 ⟪T v,w⟫) := by
  have ex (v w : E) : ∃ r : ℝ, ‖r‖ ≤ ‖v‖*‖w‖ ∧
      Tendsto (fun i => ⟪L i v,w⟫) (l : Filter ι) (𝓝 r) := by
    obtain ⟨r,hr,ht⟩ := (isCompact_closedBall (0:ℝ) (‖v‖*‖w‖)).ultrafilter_le_nhds'
      (l.map (fun i => ⟪L i v,w⟫)) (by
        change ∀ᶠ i in (l : Filter ι), ⟪L i v,w⟫ ∈ Metric.closedBall (0:ℝ) (‖v‖*‖w‖)
        filter_upwards with i
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hL i).1 v) (norm_nonneg w)))
    exact ⟨r,by simpa [Metric.mem_closedBall] using hr,ht⟩
  choose b bn bt using ex
  let F (v : E) : E →ₗ[ℝ] ℝ := {
    toFun := b v
    map_add' := fun w z => tendsto_nhds_unique (bt v (w+z))
      (by simpa only [inner_add_right] using (bt v w).add (bt v z))
    map_smul' := fun a w => tendsto_nhds_unique (bt v (a • w))
      (by simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using
        (bt v w).const_mul a)
  }
  let f v := (F v).mkContinuous ‖v‖ (bn v)
  let t v : E := (InnerProductSpace.toDual ℝ E).symm (f v)
  have tb (v w : E) : ⟪t v,w⟫ = b v w := InnerProductSpace.toDual_symm_apply
  have st (v w : E) : ⟪t v,w⟫ = ⟪v,t w⟫ := by
    rw [real_inner_comm (t w) v, tb, tb]
    exact tendsto_nhds_unique (bt v w) ((bt w v).congr'
      (Eventually.of_forall fun i => (real_inner_comm _ _).trans ((hL i).2 v w).symm))
  let T : E →ₗ[ℝ] E := {
    toFun := t
    map_add' := fun v w => by
      apply ext_inner_right ℝ
      intro z
      rw [st, inner_add_left, inner_add_left,st v,st w]
    map_smul' := fun r v => by
      apply ext_inner_right ℝ
      intro z
      rw [st, inner_smul_left, RingHom.id_apply,inner_smul_left,st v]
  }
  refine ⟨T,⟨?_,st⟩,?_⟩
  · intro v
    change ‖t v‖ ≤ ‖v‖
    unfold t
    rw [LinearIsometryEquiv.norm_map]
    exact (f v).opNorm_le_bound (norm_nonneg _) (bn v)
  · intro v w
    change Tendsto _ _ (𝓝 ⟪t v,w⟫)
    rw [tb]
    exact bt v w
end

section
variable {G : Type u} [Group G] {κ : ((G × G) × Bool) → ((G × G) × Bool) → ℂ}
  (M : Model (G × G) κ) {I : Type*} [Fintype I] [Nonempty I]
noncomputable section
def av (f : I → ℝ) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, f i
def av2 (g : I → G) (f : G → ℝ) : ℝ := (av (fun i => f (g i)) + av (fun i => f (g i)⁻¹))/2
def elm (g : G) : M.E →ₗ[ℝ] M.E := (M.action (g,g⁻¹)).toLinearMap
def avg (g : I → G) : M.E →ₗ[ℝ] M.E := (2⁻¹ : ℝ) •
  ((Fintype.card I : ℝ)⁻¹ • (∑ i, elm M (g i)) +
    (Fintype.card I : ℝ)⁻¹ • (∑ i, elm M (g i)⁻¹))
omit [Nonempty I] in
theorem avg_apply (g : I → G) (v : M.E) : avg M g v =
    (2⁻¹ : ℝ) • ((Fintype.card I : ℝ)⁻¹ • (∑ i, M.action (g i,(g i)⁻¹) v) +
       (Fintype.card I : ℝ)⁻¹ • (∑ i, M.action ((g i)⁻¹,g i) v)) := by
  simp [avg,elm,LinearMap.sum_apply]
theorem adj (x : X) (M : Model X K) (v w : M.E) : ⟪M.action x v,w⟫ = ⟪v,M.action x⁻¹ w⟫ := by
  simpa only [M.mul_,mul_inv_cancel,M.one_] using (M.pair x v (M.action x⁻¹ w))
theorem good_avg (g : I → G) : Good (avg M g) := by
  constructor
  · intro v
    have hn (a : I → G × G) :
        ‖(Fintype.card I : ℝ)⁻¹ • (∑ i, M.action (a i) v)‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹),
        inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card I : ℝ))]
      refine (norm_sum_le _ _).trans ?_
      simp only [M.isom,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl]
    rw [avg_apply,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : 0 ≤ (2:ℝ)⁻¹)).trans
    linarith [hn (fun i => (g i,(g i)⁻¹)),hn (fun i => ((g i)⁻¹,g i))]
  · intro v w
    simp only [avg_apply,real_inner_smul_left, real_inner_smul_right,inner_add_left,inner_add_right,
      sum_inner,inner_sum,adj, Prod.inv_mk, inv_inv]
    ring

omit [Nonempty I] in
theorem eval_avg (g : I → G) (v w : M.E) : ⟪avg M g v,w⟫ =
    av2 g (fun a => ⟪M.action (a,a⁻¹) v,w⟫) := by
  simp only [avg_apply,av2,av,real_inner_smul_left,inner_add_left,sum_inner,inv_inv]
  ring
end
end
section
variable {G : Type u} [Group G] {κ : ((G × G) × Bool) → ((G × G) × Bool) → ℂ}
  (M : Model (G × G) κ) {I : Type*} [Fintype I] [Nonempty I]
noncomputable def val (p v : M.E) (x y : G) := ⟪M.action (x,y) v,p⟫

theorem limits {J : Type*} (l : Ultrafilter J) (g : J → I → G) :
    ∃ T : M.E →ₗ[ℝ] M.E, Good T ∧ ∀ (p v : M.E) (x y : G),
      Tendsto (fun j => av2 (g j) (fun a => val M p v (x*a) (y*a⁻¹))) (l : Filter J)
        (𝓝 (val M p (T v) x y)) := by
  obtain ⟨T,hT,ht⟩ := weak l (fun i => avg M (g i)) (fun i => good_avg _ _)
  refine ⟨T,hT,fun p v x y => ?_⟩
  have e (j : J) : av2 (g j) (fun a => val M p v (x*a) (y*a⁻¹)) =
      ⟪avg M (g j) v,M.action (x,y)⁻¹ p⟫ := by
    rw [eval_avg]
    simp only [val,← adj (x,y),M.mul_,Prod.mk_mul_mk]
  simp_rw [e]
  unfold val
  rw [adj]
  exact ht _ _
end
end Hmodel
namespace Hmodel
open Filter Almost Subgroup
variable {G : Type u} [Group G] {I : Type*} [Fintype I]

instance fc_normal : (fc G).Normal where
  conj_mem x hx g := by
    let A := centralizer ({x} : Set G)
    let B := A.map ((MulAut.conj g) : G →* G)
    have h : A.FiniteIndex := hx
    have : B.FiniteIndex := by
      unfold B
      rw [finiteIndex_iff, index_map_equiv]
      exact finiteIndex_iff.mp h
    apply finiteIndex_of_le (H := B)
    simpa using map_centralizer_le_centralizer_image ({x} : Set G) ((MulAut.conj g) : G →* G)

abbrev Z (G : Type u) [Group G] := centralizer (fc G : Set G)
theorem central {z a : G} (hz : z ∈ Z G) (ha : a ∈ fc G) : z*a = a*z :=
  (hz a ha).symm

theorem large (hn : VA G) : (Z G).FiniteIndex := by
  classical
  obtain ⟨A,ha,hcomm⟩ := hn
  have hle : A ≤ fc G := by
    intro x hx
    apply finiteIndex_of_le (H := A)
    exact fun y hy => mem_centralizer_singleton_iff.mpr (hcomm y hy x hx)
  have : Finite (G ⧸ A) := finiteIndex_iff_finite_quotient.mp ha
  let I := {q : G ⧸ A // q.out ∈ fc G}
  let B := ⨅ q : I, centralizer ({q.val.out} : Set G)
  have : B.FiniteIndex := finiteIndex_iInf (fun i => i.property)
  apply finiteIndex_of_le (H := B ⊓ A)
  intro z hz x hx
  let q : G ⧸ A := QuotientGroup.mk x
  have hax : q.out⁻¹ * x ∈ A := QuotientGroup.eq.mp q.out_eq
  have hq : q.out ∈ fc G := by
    simpa using (fc G).mul_mem hx ((fc G).inv_mem (hle hax))
  have h1 : z*q.out = q.out*z := mem_centralizer_singleton_iff.mp
    (mem_iInf.mp hz.1 (⟨q,hq⟩ : I))
  have h2 := hcomm z hz.2 _ hax
  calc
    x*z = (q.out * (q.out⁻¹*x))*z := by group
    _ = z*x := by rw [mul_assoc, ← h2, ← mul_assoc, ← h1]; group

theorem small_center [hf : (fc G).FiniteIndex] : Z G ≤ fc G := by
  intro z hz
  apply finiteIndex_of_le (H := fc G)
  intro g hg
  exact mem_centralizer_singleton_iff.mpr (central hz hg).symm

theorem escaping (G : Type u) [Group G] :
    ∃ l : Ultrafilter G, ∀ a ∉ fc G, ∀ b : G, ∀ᶠ t in (l : Filter G), t * a * t⁻¹ ≠ b := by
  classical
  let P := {a : G // a ∉ fc G} × G
  have ex (s : Finset P) : ∃ t : G, ∀ i : ↥s, t * i.val.1.val * t⁻¹ ≠ i.val.2 :=
    avoid _ _ (fun i => i.val.1.property)
  choose f hf using ex
  refine ⟨(Ultrafilter.of (atTop : Filter (Finset P))).map f, fun a ha b => ?_⟩
  change ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset P)) : Filter (Finset P)), f s * a * (f s)⁻¹ ≠ b
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  let i : P := (⟨a,ha⟩,b)
  exact eventually_atTop.mpr ⟨{i},fun s hs => hf s ⟨i,hs (Finset.mem_singleton_self _)⟩⟩
open scoped Classical
def Esc (l : Ultrafilter G) : Prop :=
  ∀ a ∉ fc G, ∀ b : G, ∀ᶠ t in (l : Filter G), t * a * t⁻¹ ≠ b

def Stable (f : G → ℝ) : Prop := ∀ a b : G, a⁻¹*b ∈ Z G → f a = f b

def Sift (l : Ultrafilter G) (f g : G → ℝ) : Prop :=
  Stable g ∧ ∀ a : G, ∀ᶠ t in (l : Filter G),
    f (a*t) = g (a*t) ∧ f (a*t)⁻¹ = g (a*t)⁻¹

variable {l : Ultrafilter G} {f g f' g' : G → ℝ}
theorem Stable.sift (h : Stable f) : Sift l f f :=
  ⟨h, fun _ => Eventually.of_forall (by simp)⟩

theorem Sift.mul (h : Sift l f g) (h' : Sift l f' g') :
    Sift l (fun x => f x * f' x) (fun x => g x * g' x) := by
  constructor
  · exact fun a b hab => congrArg₂ _ (h.1 a b hab) (h'.1 a b hab)
  · intro a
    filter_upwards [h.2 a,h'.2 a] with t ht ht'
    exact ⟨congrArg₂ _ ht.1 ht'.1,congrArg₂ _ ht.2 ht'.2⟩

theorem av_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : av f = av g := congrArg av (funext h)

theorem Sift.sum {f g : I → G → ℝ} (h : ∀ i, Sift l (f i) (g i)) :
    Sift l (fun x => av (fun i => f i x)) (fun x => av (fun i => g i x)) := by
  constructor
  · exact fun a b hab => av_congr fun i => (h i).1 a b hab
  · intro a
    filter_upwards [eventually_all.mpr (fun i => (h i).2 a)] with t ht
    exact ⟨av_congr (fun i => (ht i).1),av_congr (fun i => (ht i).2)⟩

theorem fcnorm (a b : G) : a * b * a⁻¹ ∈ fc G ↔ b ∈ fc G := by
  have h := (inferInstance : (fc G).Normal)
  exact ⟨fun hb => by simpa [mul_assoc] using h.conj_mem _ hb a⁻¹,fun hb => h.conj_mem _ hb a⟩

noncomputable def hit (x : G) : ℝ := if x = 1 then 1 else 0
noncomputable def keep (x : G) : ℝ := if x ∈ fc G then 1 else 0

theorem sift_conj (h : Esc l) (x y : G) :
    Sift l (fun a => hit (x * (a * y * a⁻¹))) (fun a => keep y * hit (x * (a * y * a⁻¹))) := by
  by_cases hy : y ∈ fc G
  · simp only [keep,if_pos hy,one_mul]
    apply Stable.sift
    intro a b hab
    have he := central hab hy
    have hd : a * y * a⁻¹ = b * y * b⁻¹ := by
      calc
        _ = a * (y * (a⁻¹*b)) * b⁻¹ := by group
        _ = _ := by rw [← he]; group
    simp only [hd]
  · simp only [keep,if_neg hy,zero_mul]
    refine ⟨fun _ _ _ => rfl, fun a => ?_⟩
    have rev : ∀ᶠ t in (l : Filter G), t * x⁻¹ * t⁻¹ ≠ a⁻¹ * y * a := by
      by_cases hx : x⁻¹ ∈ fc G
      · filter_upwards with t he
        have hu := (fcnorm t _).mpr hx
        rw [he] at hu
        exact hy ((fcnorm a⁻¹ y).mp (by simpa using hu))
      exact h _ hx _
    filter_upwards [h y hy (a⁻¹ * x⁻¹ * a),rev] with t ht hr
    constructor
    · apply if_neg
      intro he
      have hx := eq_inv_of_mul_eq_one_right he
      apply ht
      rw [← hx]; group
    · apply if_neg
      intro he
      have hx := eq_inv_of_mul_eq_one_right he
      apply hr
      rw [← hx]; group
abbrev Q (G : Type u) [Group G] := G ⧸ (Z G)
noncomputable abbrev piZ (G : Type u) [Group G] := QuotientGroup.mk' (Z G)

noncomputable def rep (i : Q G) : G := i.out
@[simp] theorem rep_proj (i : Q G) : piZ G (rep i) = i := i.out_eq
theorem eq_rep {a b : G} : piZ G a = piZ G b ↔ a⁻¹*b ∈ Z G := QuotientGroup.eq

section
variable [Fintype (Q G)]
theorem Stable.reindex (h : Stable f) (a : Q G → G) (e : Equiv.Perm (Q G))
    (he : ∀ i, piZ G (a i) = e i) :
    av (fun i => f (a i)) = av (fun i : Q G => f (rep i)) := by
  unfold av
  congr 1
  exact Fintype.sum_equiv e _ _ (fun i => h _ _ (eq_rep.mp (by rw [he, rep_proj])))

theorem selected (h : Sift l f g) :
    ∀ᶠ t in (l : Filter G), av2 (fun i : Q G => rep i * t) f = av (fun i : Q G => g (rep i)) := by
  filter_upwards [eventually_all.mpr (fun i : Q G => h.2 (rep i))] with t ht
  unfold av2
  rw [av_congr (fun i => (ht i).1), av_congr (fun i => (ht i).2),
    h.1.reindex (fun i => rep i * t) (Equiv.mulRight (piZ G t)) (by intro i; simp only [map_mul,rep_proj];rfl),
    h.1.reindex (fun i => (rep i * t)⁻¹) ((Equiv.mulRight (piZ G t)).trans (Equiv.inv _))
      (by intro i; simp only [map_mul,map_inv,rep_proj];rfl)]
  ring
end
theorem keep_inv (x : G) : keep x⁻¹ = keep x := by simp [keep]
theorem keep_swap (x y : G) : keep (x*y) = keep (y*x) := by
  have hx : x*y ∈ fc G ↔ y*x ∈ fc G := by simpa [mul_assoc] using fcnorm x (y*x)
  simp only [keep,hx]
theorem hit_swap (x y : G) : hit (x*y) = hit (y*x) := by simp only [hit,mul_eq_one_comm (a:=x) (b:=y)]
theorem keep_stable [hf : (fc G).FiniteIndex] : Stable (keep (G:=G)) := by
  intro a b hab
  have hz := small_center hab
  have he : a ∈ fc G ↔ b ∈ fc G := by
    constructor
    · intro ha; simpa using (fc G).mul_mem ha hz
    · intro hb; simpa using (fc G).mul_mem hb ((fc G).inv_mem hz)
  simp only [keep,he]
theorem gate_stable [hf : (fc G).FiniteIndex] (y : G) :
    Stable (fun g : G => keep (y*g⁻¹)) := by
  intro a b hab
  change keep (y*a⁻¹) = keep (y*b⁻¹)
  rw [keep_swap y,keep_swap y b⁻¹,← keep_inv (a⁻¹*y),← keep_inv (b⁻¹*y),mul_inv_rev,
    mul_inv_rev,inv_inv,inv_inv]
  apply keep_stable
  simpa [mul_assoc] using hab
noncomputable def mark (x u v : G) := keep u * (keep v * hit (x * (u*v*u⁻¹*v⁻¹)))
theorem mark_stable [hf : (fc G).FiniteIndex] (x u : G) :
    Stable (mark x u) := by
  intro a b hab
  unfold mark
  rw [keep_stable a b hab]
  by_cases hu : u ∈ fc G
  · have he := central hab ((fc G).inv_mem hu)
    have hq : u*a*u⁻¹*a⁻¹ = u*b*u⁻¹*b⁻¹ := by
      calc
        _ = u*a*(u⁻¹*(a⁻¹*b))*b⁻¹ := by group
        _ = _ := by rw [← he]; group
    rw [hq]
  · simp [keep,hu]
theorem mark_eq (x y g k : G) :
    keep (y*g⁻¹) * (keep (k*y) * hit ((k⁻¹*x)*(g*(k*y)*g⁻¹))) =
      mark (x*y) (y⁻¹*g) (k*y) := by
  unfold mark
  rw [keep_swap y,← keep_inv (g⁻¹*y),mul_inv_rev,inv_inv]
  have he : (k⁻¹*x)*(g*(k*y)*g⁻¹) = k⁻¹ * (x*g*(k*y)*g⁻¹) := by group
  rw [he,hit_swap k⁻¹]
  congr 3
  group

section
variable [Fintype (Q G)]
noncomputable def first (x y : G) :=
  av (fun i : Q G => keep y * hit (x*(rep i*y*(rep i)⁻¹)))
noncomputable def second (x y g : G) :=
  av (fun i : Q G => mark (x*y) (y⁻¹*g) (rep i*y))
noncomputable def sq (x : G) :=
  av (fun i : Q G => av (fun j : Q G => mark x (rep i) (rep j)))

theorem pass1 (hl : Esc l) (x y : G) :
    ∀ᶠ t in (l : Filter G), av2 (fun i : Q G => rep i * t)
      (fun g => hit (x*g*(y*g⁻¹))) = first x y := by
  simpa only [mul_assoc, first] using selected (sift_conj hl x y)

variable [hf : (fc G).FiniteIndex]
theorem sift2 (hl : Esc l) (x y : G) :
    Sift l (fun g => first (x*g) (y*g⁻¹)) (second x y) := by
  unfold first second
  refine Sift.sum (f := fun i : Q G => fun g => keep (y*g⁻¹) *
    hit (x*g*(rep i*(y*g⁻¹)*(rep i)⁻¹)))
    (g := fun i : Q G => fun g => mark (x*y) (y⁻¹*g) (rep i*y)) ?_
  intro i
  have hs := (gate_stable y).sift.mul (sift_conj hl ((rep i)⁻¹*x) (rep i*y))
  simp only [mark_eq] at hs
  have he (g : G) : hit ((rep i)⁻¹*x*(g*(rep i*y)*g⁻¹)) =
      hit (x*g*(rep i*(y*g⁻¹)*(rep i)⁻¹)) := by
    rw [mul_assoc (rep i)⁻¹ x,hit_swap]
    simp only [mul_assoc]
  simpa only [he] using hs

theorem pass2 (hl : Esc l) (x y : G) :
    ∀ᶠ t in (l : Filter G), av2 (fun i : Q G => rep i * t)
      (fun g => first (x*g) (y*g⁻¹)) = sq (x*y) := by
  filter_upwards [selected (sift2 hl x y)] with t ht
  rw [ht, ← (sift2 hl x y).1.reindex (fun i => y * rep i) (Equiv.mulLeft (piZ G y))
    (by intro i; simp only [map_mul,rep_proj]; rfl)]
  unfold sq
  refine av_congr fun i => ?_
  unfold second
  simp only [inv_mul_cancel_left]
  exact (mark_stable _ _).reindex (fun j => rep j * y) (Equiv.mulRight (piZ G y))
    (by intro j; simp only [map_mul,rep_proj]; rfl)
end
open scoped RealInnerProductSpace
section
variable [Fintype (Q G)] {κ : ((G × G) × Bool) → ((G × G) × Bool) → ℂ}
  (M : Model (G × G) κ)
noncomputable section
def comm (i j : Q G) := rep i * rep j * (rep i)⁻¹ * (rep j)⁻¹
def mix (f : G → ℝ) (x : G) :=
  av (fun i : Q G => av (fun j : Q G =>
    keep (rep i) * (keep (rep j) * f (comm i j * x))))
def comb (p : M.E) : M.E :=
  (Fintype.card (Q G) : ℝ)⁻¹ • ∑ i : Q G, ((Fintype.card (Q G) : ℝ)⁻¹ •
    ∑ j : Q G, keep (rep i) • (keep (rep j) • M.action ((comm i j)⁻¹,1) p))

theorem val_comb (p v : M.E) (x y : G) :
    val M (comb M p) v x y = mix (fun z => val M p v z y) x := by
  simp only [comb,mix,av,val,real_inner_smul_right,inner_sum]
  have he (c : G) : ⟪M.action (x,y) v,M.action (c⁻¹,1) p⟫ =
      ⟪M.action (c*x,y) v,p⟫ := by
    simpa [M.mul_, show ((1:G),(1:G)) = (1:G × G) from rfl, M.one_] using (M.pair (c,1) (M.action (x,y) v) (M.action (c⁻¹,1) p)).symm
  simp only [he]

theorem mix_hit (x y : G) : mix (fun z => hit (z*y)) x = sq (x*y) := by
  unfold mix sq
  refine av_congr fun i => av_congr fun j => ?_
  dsimp only
  rw [mul_assoc (comm i j) x, hit_swap (comm i j) (x*y)]; rfl

def moments : ℕ → G → ℝ
  | 0 => hit
  | n+1 => mix (moments n)


/- The first application of the contraction detects the identity at
(x,1). Each two further applications insert a commutator, normalized by
the square of the index of Z, the centralizer of H. -/
theorem powers [hf : (fc G).FiniteIndex] (p q : M.E)
    (h : ∀ x y, val M p q x y = hit (x*y)) :
    ∃ T : M.E →ₗ[ℝ] M.E, Good T ∧ ∀ (j : ℕ) (x : G),
      val M p ((T ^ (2*j+1)) q) x 1 = moments j x := by
  obtain ⟨l,hl⟩ := escaping G
  obtain ⟨T,hT,ht⟩ := limits M l (fun t (i : Q G) => rep i * t)
  have h1 (x y : G) : val M p (T q) x y = first x y := by
    refine tendsto_nhds_unique (ht p q x y) (tendsto_const_nhds.congr' ?_)
    filter_upwards [pass1 hl x y] with t hh
    simp only [h]
    exact hh.symm
  have h2 (x y : G) : val M p (T (T q)) x y = val M (comb M p) q x y := by
    rw [val_comb]
    simp only [h,mix_hit]
    refine tendsto_nhds_unique (ht p (T q) x y) (tendsto_const_nhds.congr' ?_)
    filter_upwards [pass2 hl x y] with t hh
    simp only [h1]
    exact hh.symm
  have hk (n : ℕ) (x y : G) :
      val M p ((T^(n+2)) q) x y = val M (comb M p) ((T^n) q) x y := by
    induction n generalizing x y with
    | zero => simpa only [Nat.zero_add,pow_zero,pow_two,Module.End.one_apply,Module.End.mul_apply] using h2 x y
    | succ n ih =>
      rw [show n.succ+2=n+2+1 by omega,pow_succ',pow_succ' T n,Module.End.mul_apply,Module.End.mul_apply]
      exact tendsto_nhds_unique (ht _ _ _ _) ((ht _ _ _ _).congr (fun t => by simp only [ih]))
  refine ⟨T,hT,fun j x => ?_⟩
  induction j generalizing x with
  | zero =>
    simp only [mul_zero,zero_add,pow_one,h1,first,keep,one_mem,ite_true,one_mul,mul_one,
      mul_inv_cancel,moments,av,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (by positivity : (Fintype.card (Q G) : ℝ) ≠ 0)]
  | succ j ih =>
    rw [show 2*j.succ+1=2*j+1+2 by omega,hk,val_comb,moments]
    simp only [ih]
end
end
open Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Type*} [Fintype I]
def step (x : ℝ) := (3*x-x^3)/2
def newton (T : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := (2⁻¹ : ℝ) • ((3 : ℝ) • T - T ^ 3)
lemma newton_apply (T : E →ₗ[ℝ] E) (v : E) :
    newton T v = (2⁻¹ : ℝ) • ((3 : ℝ) • T v - T (T (T v))) := by
  simp [newton,pow_succ',Module.End.mul_apply]

theorem Good.next {T : E →ₗ[ℝ] E} (h : Good T) : Good (newton T) := by
  constructor
  · intro v
    let r := v - T (T v)
    have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h.1 r)
    have hn := sq_nonneg ‖r‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    unfold r at hb hn
    simp only [← real_inner_self_eq_norm_sq,newton_apply,map_sub,real_inner_smul_left,
      real_inner_smul_right,inner_sub_right,inner_sub_left,h.2] at hb hn ⊢
    linarith
  · intro v w
    simp only [newton_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,h.2]

lemma step_bounds {t : ℝ} (h : 0 < t) (h' : t ≤ 1) : t ≤ step t ∧ step t ≤ 1 := by
  unfold step
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1 - t^2 by nlinarith) h.le]
  · nlinarith [mul_nonneg (sq_nonneg (1-t)) h.le, sq_nonneg (1-t)]

def iter (t : ℝ) : ℕ → ℝ
  | 0 => t
  | n+1 => step (iter t n)

theorem iter_tendsto {t : ℝ} (h : 0 < t) (h' : t ≤ 1) :
    Tendsto (iter t) atTop (𝓝 1) := by
  have hb (n : ℕ) : t ≤ iter t n ∧ iter t n ≤ 1 := by
    induction n with
    | zero => exact ⟨le_rfl,h'⟩
    | succ n ih =>
      obtain ⟨a,b⟩ := step_bounds (h.trans_le ih.1) ih.2
      exact ⟨ih.1.trans a,b⟩
  have hm : Monotone (iter t) :=
    monotone_nat_of_le_succ (fun n => (step_bounds (h.trans_le (hb n).1) (hb n).2).1)
  let u := ⨆ n, iter t n
  have hu : Tendsto (iter t) atTop (𝓝 u) :=
    tendsto_atTop_ciSup hm ⟨1,by rintro _ ⟨n,rfl⟩; exact (hb n).2⟩
  have hp : 0 < u := h.trans_le (ge_of_tendsto hu (Eventually.of_forall fun n => (hb n).1))
  have he : step u = u := by
    have hc : Continuous step := by unfold step; fun_prop
    exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hu)
      ((tendsto_add_atTop_iff_nat 1).mpr hu)
  unfold step at he
  have h1 : u^2 = 1 := by apply mul_left_cancel₀ hp.ne'; linarith
  have hu1 : u = 1 := by nlinarith
  exact hu1 ▸ hu
end
section
variable [Fintype (Q G)]
abbrev D (G : Type u) [Group G] := ⁅fc G,fc G⁆
variable [hf : (fc G).FiniteIndex]
omit [Fintype (Q G)] hf in
theorem comm_rep_right (x y : G) (hx : x ∈ fc G) :
    x * rep (piZ G y) * x⁻¹ * (rep (piZ G y))⁻¹ = x*y*x⁻¹*y⁻¹ := by
  let b := rep (piZ G y)
  have h : y⁻¹*b ∈ Z G := eq_rep.mp (rep_proj _).symm
  have he := central h ((fc G).inv_mem hx)
  symm
  calc
    _ = x*y*(x⁻¹*(y⁻¹*b))*b⁻¹ := by group
    _ = _ := by rw [← he]; change _ = x*b*x⁻¹*b⁻¹; group

omit [Fintype (Q G)] in
theorem comm_rep (x y : G) (hx : x ∈ fc G) (hy : y ∈ fc G) :
    comm (piZ G x) (piZ G y) = x*y*x⁻¹*y⁻¹ := by
  have hz : x⁻¹ * rep (piZ G x) ∈ Z G := eq_rep.mp (rep_proj _).symm
  have hb : rep (piZ G x) ∈ fc G := by simpa using (fc G).mul_mem hx (small_center hz)
  unfold comm
  rw [comm_rep_right _ _ hb]
  simpa only [mul_inv_rev, inv_inv, ← mul_assoc] using
    congrArg Inv.inv (comm_rep_right y x hy)

theorem df : Finite (D G) := by
  have h : Finite (commutatorSet (fc G)) := by
    have hs : (commutatorSet (fc G)) ⊆ (fc G).subtype ⁻¹'
        Set.range (fun t : Q G × Q G => comm t.1 t.2) := by
      rintro _ ⟨x,y,rfl⟩
      exact ⟨(piZ G x,piZ G y),comm_rep _ _ x.property y.property⟩
    exact ((Set.finite_range _).preimage (fc G).subtype_injective.injOn |>.subset hs).to_subtype
  unfold D
  rw [← map_subtype_commutator]
  have hD : Finite (_root_.commutator (fc G)) := inferInstance
  let f : _root_.commutator (fc G) → ((_root_.commutator (fc G)).map (fc G).subtype) :=
    fun x => ⟨x.val.val, mem_map_of_mem _ x.property⟩
  apply Finite.of_surjective f
  rintro ⟨_,⟨z,hz,rfl⟩⟩
  exact ⟨⟨z,hz⟩,rfl⟩

end
end Hmodel
end OMA.S_arxiv_2507_05243

/- The odd Newton iterates t P(t²) remain contractions. For a fixed
finite range of ranks n, P(1/n²) approaches n simultaneously. This
transfers an upper bound on moments to a bound on tensor cost. -/
namespace OMA.S_arxiv_2507_05243.Hmodel
open Approx Polynomial Filter Topology
noncomputable section

lemma iter_poly (t : ℝ) (n : ℕ) : iter t n = (Approx.sequence n).eval (t^2)*t := by
  induction n with
  | zero => simp [iter,Approx.sequence]
  | succ n ih =>
    rw [iter,ih,Approx.sequence]
    simp only [step,Approx.advance,eval_mul,eval_C,eval_sub,eval_X,eval_pow]
    ring

lemma fit_exists (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n, Fits m (Approx.sequence n + C ε) := by
  have ht (d : Fin (m+1)) : ∀ᶠ n in atTop, 0 < d.val →
      (d.val:ℝ) ≤ (Approx.sequence n + C ε).eval (((d.val:ℝ)⁻¹)^2) := by
    by_cases hd : 0 < d.val
    · have hp : 0 < (d.val:ℝ) := by positivity
      have ht := (iter_tendsto (inv_pos.mpr hp)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hd))).mul_const (d.val:ℝ)
      rw [one_mul] at ht
      filter_upwards [ht.eventually (Ioi_mem_nhds (show (d.val:ℝ)-ε < (d.val:ℝ) by linarith))]
        with n hn
      intro _
      change (d.val:ℝ)-ε < iter (d.val:ℝ)⁻¹ n * d.val at hn
      rw [iter_poly,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one] at hn
      rw [real_add]
      linarith
    exact Eventually.of_forall fun _ hh => (hd hh).elim
  obtain ⟨n,hn⟩ := (eventually_all.mpr ht).exists
  exact ⟨n,fun d hd hm => hn ⟨d,Nat.lt_succ_of_le hm⟩ hd⟩

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace
lemma good_poly {T : E →ₗ[ℝ] E} (h : Good T) (n : ℕ) :
    Good (aeval (T^2) (Approx.sequence n) * T) := by
  induction n with
  | zero => simpa [Approx.sequence] using h
  | succ n ih => rw [Approx.sequence,advance_apply]; exact ih.next

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Type*} [Ring A] [Algebra ℝ A]
open scoped RealInnerProductSpace
lemma bound_poly {T : E →ₗ[ℝ] E} (h : Good T) (p q : E)
    (x : A) (f : A →ₗ[ℝ] ℝ) (hm : ∀ j : ℕ, f (x^j) = ⟪(T^(2*j+1)) q,p⟫)
    (n : ℕ) : f (aeval x (Approx.sequence n)) ≤ ‖q‖ * ‖p‖ := by
  let g : (E →ₗ[ℝ] E) →ₗ[ℝ] ℝ := {
    toFun := fun S => ⟪(S*T) q,p⟫
    map_add' := by intro X Y; rw [add_mul,LinearMap.add_apply,inner_add_left]
    map_smul' := by intro c X; rw [smul_mul_assoc,LinearMap.smul_apply,real_inner_smul_left]; rfl
  }
  have hg (j : ℕ) : f (x^j) = g ((T^2)^j) := by
    rw [hm,pow_succ,pow_mul]; rfl
  rw [comparison x _ f g hg]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((good_poly h n).1 q) (norm_nonneg _))
end
end
end OMA.S_arxiv_2507_05243.Hmodel

/- The problem defines Fourier norm using a single scalar coefficient.
Compress a coefficient of an amplified representation to one scalar
coefficient with arbitrarily small slack in the norm product. -/
namespace OMA.S_arxiv_2507_05243.Combine
open ContinuousLinearMap Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

def step (A : Op E) : Op E := CFC.sqrt (1 + star A * A)

theorem positive (A : Op E) : 1 ≤ step A := by
  have h : 1 ≤ 1 + star A * A := le_add_of_nonneg_right (star_mul_self_nonneg _)
  simpa [step] using CFC.sqrt_le_sqrt _ _ h

theorem invertible (A : Op E) : IsUnit (step A) :=
  (isStrictlyPositive_one.of_le (positive A)).isUnit

theorem comm {A U : Op E} (hA : Commute A U) (hA' : Commute (star A) U) : Commute (step A) U := by
  unfold step
  rw [CFC.sqrt_eq_cfc]
  exact ((Commute.one_left U).add_left (hA'.mul_left hA)).cfc_nnreal _

theorem sum_norm (A : Op E) (x : E) :
    ‖step A x‖ ^ 2 = ‖x‖ ^ 2 + ‖A x‖ ^ 2 := by
  have h0 : 0 ≤ 1 + star A * A := zero_le_one.trans (le_add_of_nonneg_right (star_mul_self_nonneg _))
  have h1 : star (step A) * step A = 1 + star A * A := by
    rw [(IsSelfAdjoint.of_nonneg (zero_le_one.trans (positive A))).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ h0
  have h2 := congrArg (fun T : Op E => ⟪T x,x⟫) h1
  simp only [mul_apply_eq_comp,add_apply,show (1 : Op E) x = x from rfl,star_eq_adjoint,
    adjoint_inner_left,inner_add_left,inner_self_eq_norm_sq_to_K] at h2
  exact_mod_cast h2

theorem close (A : Op E) (x : E) : ‖step A x - x‖ ≤ ‖A x‖ := by
  have h1 := ((ContinuousLinearMap.le_def _ _).mp (positive A)).re_inner_nonneg_left x
  simp only [sub_apply,show (1 : Op E) x = x from rfl,inner_sub_left,inner_self_eq_norm_sq_to_K,
    map_sub,← RCLike.ofReal_pow,RCLike.ofReal_re] at h1
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),sum_norm]
  linarith

variable {X : Type*}
def Central (L : X → Op E) (A : Op E) := ∀ x, Commute A (L x) ∧ Commute (star A) (L x)
theorem Central.mul {L : X → Op E} {A B : Op E} (ha : Central L A) (hb : Central L B) :
    Central L (A*B) := by
  intro x
  rw [star_mul]
  exact ⟨(ha x).1.mul_left (hb x).1, (hb x).2.mul_left (ha x).2⟩

theorem Central.step {L : X → Op E} {A : Op E} (ha : Central L A) :
    Central L (Combine.step A) := by
  intro x
  rw [(IsSelfAdjoint.of_nonneg (zero_le_one.trans (positive A))).star_eq]
  exact ⟨comm (ha x).1 (ha x).2,comm (ha x).1 (ha x).2⟩

theorem Central.inv {L : X → Op E} {A : (Op E)ˣ} (ha : Central L A) :
    Central L (↑A⁻¹ : Op E) := by
  intro x
  exact ⟨(ha x).1.units_inv_left, (show Commute (↑(star A) : Op E) _ from (ha x).2).units_inv_left⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (L : X → Op E) (S : X → Op F)
def Rich (K : Submodule ℂ F) (u : E) : Prop :=
  ∀ z ∈ K, ∀ δ : ℝ, 0 < δ → ∃ (w : F) (A : Op E),
    w ∈ K ∧ ‖w-z‖ ≤ δ ∧ Central L A ∧ ‖A u‖ ^ 2 = ‖w‖ ∧
      ∀ x, ‖S x w‖ ^ 2 = ‖w‖ * ‖L x (A u)‖ ^ 2

def Dom (z : F) (u : E) : Prop := ∀ x, ‖S x z‖ ≤ ‖u‖ * ‖L x u‖
variable {L S} {K : Submodule ℂ F}
theorem Rich.next {u : E} {A : Op E} (h : Rich L S K u) (ha : Central L A) :
    Rich L S K (step A u) := by
  intro z hz δ hd
  obtain ⟨w,T,hm,hw,ht,hn,he⟩ := h z hz δ hd
  obtain ⟨a,ha'⟩ := invertible A
  have hc : Central L (a : Op E) := ha' ▸ ha.step
  refine ⟨w,T*(↑a⁻¹ : Op E),hm,hw,ht.mul hc.inv,?_,?_⟩
  · rwa [← ha',← mul_apply_eq_comp,mul_assoc,Units.inv_mul, mul_one]
  · rw [← ha',← mul_apply_eq_comp,mul_assoc,Units.inv_mul, mul_one]
    exact he

theorem Dom.add {z w : F} {u : E} {A : Op E} (h : Dom L S z u) (ha : Central L A)
    (hn : ‖A u‖ ^ 2 = ‖w‖) (he : ∀ x, ‖S x w‖ ^ 2 = ‖w‖ * ‖L x (A u)‖ ^ 2) :
    Dom L S (z+w) (step A u) := by
  intro x
  have hv : L x (step A u) = step A (L x u) := DFunLike.congr_fun (ha.step x).1.eq.symm u
  have hw : ‖S x w‖ = ‖A u‖ * ‖A (L x u)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [he,mul_pow,hn,show A (L x u) = L x (A u) from DFunLike.congr_fun (ha x).1.eq u]
  rw [map_add,hv]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (h x) _).trans
  rw [hw]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sum_norm,sum_norm]
  linarith [sq_nonneg (‖u‖ * ‖A (L x u)‖ - ‖A u‖ * ‖L x u‖)]
theorem advance {u : E} {v : F} (h : Rich L S K u) (h0 : Dom L S v u)
    (hv : v ∈ K) (z : F) (hz : z ∈ K) {δ : ℝ} (hd : 0 < δ) :
    ∃ (u' : E) (v' : F), Rich L S K u' ∧ Dom L S v' u' ∧ v' ∈ K ∧ ‖v'-z‖ ≤ δ ∧
      ‖u'‖^2 ≤ ‖u‖^2 + (δ + ‖v-z‖) ∧ ‖u'-u‖^2 ≤ δ + ‖v-z‖ := by
  obtain ⟨w,A,hm,hw,ha,hn,he⟩ := h (z-v) (K.sub_mem hz hv) δ hd
  have hh : ‖w‖ ≤ δ + ‖v-z‖ := by
    rw [norm_sub_rev v z]
    exact (norm_le_norm_sub_add w (z-v)).trans (add_le_add_left hw _)
  exact ⟨step A u,v+w,h.next ha,h0.add ha hn he,K.add_mem hv hm,
    by rwa [show v+w-z = w-(z-v) by abel],
    by rw [sum_norm,hn]; exact add_le_add_right hh _,
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (close A u)).trans (hn.le.trans hh)⟩

theorem dominate {ε : ℝ} (he : 0 < ε) {u : E}
    (hu : ‖u‖^2 ≤ ε/4) (h : Rich L S K u) (z : F) (hzK : z ∈ K) :
    ∃ y : E, ‖y‖^2 ≤ ‖z‖ + ε ∧ Dom L S z y := by
  let r (n : ℕ) := ε/4 * (1/4 : ℝ)^n
  have rp (n : ℕ) : 0 < r n := by unfold r; positivity
  have rs (n : ℕ) : r (n+1) = r n / 4 := by unfold r; rw [pow_succ]; ring
  let P (n : ℕ) (x : E) (v : F) := Rich L S K x ∧ Dom L S v x ∧ v ∈ K ∧
    ‖v-z‖ ≤ r n ∧ ‖x‖^2 + 2*r n ≤ ‖z‖+ε
  let R (n : ℕ) := {p : E × F // P n p.1 p.2}
  have init : Nonempty (R 0) := by
    have hd : Dom L S 0 u := by intro x; rw [map_zero,norm_zero]; positivity
    obtain ⟨a,b,ha,hb,hmem,hbz,han,_⟩ := advance h hd K.zero_mem z hzK (rp 0)
    refine ⟨⟨(a,b),ha,hb,hmem,hbz,?_⟩⟩
    simp only [r,pow_zero,mul_one,zero_sub,norm_neg] at han ⊢
    linarith
  have inc (n : ℕ) (p : R n) : ∃ q : R (n+1), ‖q.val.1 - p.val.1‖^2 ≤ 2*r n := by
    obtain ⟨ha,hb,hmem,hbz,han⟩ := p.property
    obtain ⟨a,b,h1,h2,hmem2,h3,h4,h5⟩ := advance ha hb hmem z hzK (rp (n+1))
    refine ⟨⟨(a,b),h1,h2,hmem2,h3,?_⟩,?_⟩ <;> dsimp only <;> linarith [rs n,rp n]
  choose f hf using inc
  let seq : ∀ n, R n := Nat.rec (Classical.choice init) f
  let a n := (seq n).val.1
  let b n := (seq n).val.2
  have hp (n : ℕ) : P n (a n) (b n) := (seq n).property
  have hc : CauchySeq a := by
    apply cauchySeq_of_le_geometric (1/2 : ℝ) (Real.sqrt ε) (by norm_num)
    intro n
    rw [dist_eq_norm,norm_sub_rev]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hq : ‖a (n+1)-a n‖^2 ≤ 2*r n := hf n (seq n)
    rw [mul_pow,Real.sq_sqrt he.le,← pow_mul,mul_comm n 2,pow_mul,show (1/2 : ℝ)^2=1/4 by norm_num]
    unfold r at hq
    linarith [mul_pos he (show 0 < (1/4:ℝ)^n by positivity)]
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto b atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hr : Tendsto r atTop (𝓝 0) := by
      simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul (ε/4)
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => by rw [dist_eq_norm]; exact (hp n).2.2.2.1) hr
  refine ⟨y,le_of_tendsto (hy.norm.pow 2) (Eventually.of_forall fun n => ?_),fun x => ?_⟩
  · linarith [(hp n).2.2.2.2,rp n]
  exact le_of_tendsto_of_tendsto' (((S x).continuous.tendsto z |>.comp hz).norm)
    (hy.norm.mul ((L x).continuous.tendsto y |>.comp hy).norm) (fun n => (hp n).2.1 x)

section
variable [AddCommGroup X] [Module ℂ X]
theorem represent (A : X →ₗ[ℂ] E) (B : X →ₗ[ℂ] ℂ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, ‖B x‖ ≤ C * ‖A x‖) :
    ∃ q : E, ‖q‖ ≤ C ∧ ∀ x, ⟪q,A x⟫ = B x := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have he (v : LinearMap.range A) : A (g v) = v.val :=
    congrArg Subtype.val (DFunLike.congr_fun hg v)
  have hn (v : LinearMap.range A) : ‖B.comp g v‖ ≤ C * ‖v‖ := by
    have ht := h (g v)
    rw [he] at ht
    exact ht
  let f := (B.comp g).mkContinuous C hn
  obtain ⟨J,hJ,hJn⟩ := exists_extension_norm_eq (LinearMap.range A) f
  refine ⟨(InnerProductSpace.toDual ℂ E).symm J,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map,hJn]
    exact f.opNorm_le_bound hc hn
  · intro x
    rw [InnerProductSpace.toDual_symm_apply]
    refine (hJ (A.rangeRestrict x)).trans ?_
    change B (g (A.rangeRestrict x)) = B x
    have hh := h (g (A.rangeRestrict x) - x)
    rw [map_sub, map_sub,he,show (A.rangeRestrict x).val = A x from rfl,sub_self,norm_zero,mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

theorem compress (U : X →ₗ[ℂ] Op E) (V : X →ₗ[ℂ] Op F)
    (z p : F) (h : ∀ ε : ℝ, 0 < ε → ∃ (K : Submodule ℂ F) (u : E), z ∈ K ∧ ‖u‖^2 ≤ ε ∧ Rich U V K u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ y q : E, ‖y‖*‖q‖ ≤ (‖z‖+ε)*‖p‖ ∧ ∀ x, ⟪q,U x y⟫ = ⟪p,V x z⟫ := by
  obtain ⟨K,u,hzK,hu,hr⟩ := h (ε/4) (by positivity)
  obtain ⟨y,hyn,hy⟩ := dominate he hu hr z hzK
  let A : X →ₗ[ℂ] E := {
    toFun := fun x => U x y
    map_add' := by intros; simp
    map_smul' := by intros; simp
  }
  let B : X →ₗ[ℂ] ℂ := {
    toFun := fun x => ⟪p,V x z⟫
    map_add' := by intros; simp
    map_smul' := by intros; simp
  }
  have hb (x : X) : ‖B x‖ ≤ ‖p‖*‖y‖*‖A x‖ := by
    rw [mul_assoc]
    exact (norm_inner_le_norm p (V x z)).trans (mul_le_mul_of_nonneg_left (hy x) (norm_nonneg _))
  obtain ⟨q,hq,hqa⟩ := represent A B (by positivity) hb
  exact ⟨y,q,(mul_le_mul_of_nonneg_left hq (norm_nonneg _)).trans
    (by linarith [mul_le_mul_of_nonneg_right hyn (norm_nonneg p)]),hqa⟩

end

variable {I : Type*} [Fintype I]
def square (A : I → Op E) : Op E := ∑ i, star (A i) * A i

lemma nonneg (A : I → Op E) : 0 ≤ square A :=
  Finset.sum_nonneg (fun _ _ => star_mul_self_nonneg _)

lemma row_comm {A : I → Op E} (ha : ∀ i, Central L (A i)) :
    Central L (CFC.sqrt (square A)) := by
  have h0 : 0 ≤ CFC.sqrt (square A) := CFC.sqrt_nonneg _
  intro x
  have hs : Commute (square A) (L x) := by
    show square A * L x = L x * square A
    unfold square
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ((ha i x).2.mul_left (ha i x).1).eq
  rw [(IsSelfAdjoint.of_nonneg h0).star_eq, CFC.sqrt_eq_cfc]
  exact ⟨hs.cfc_nnreal _,hs.cfc_nnreal _⟩

theorem row_norm (A : I → Op E) (v : E) :
    ‖(CFC.sqrt (square A)) v‖ ^ 2 = ∑ i, ‖A i v‖ ^ 2 := by
  have h0 : 0 ≤ CFC.sqrt (square A) := CFC.sqrt_nonneg _
  have he : star (CFC.sqrt (square A)) * CFC.sqrt (square A) = square A := by
    rw [(IsSelfAdjoint.of_nonneg h0).star_eq,CFC.sqrt_mul_sqrt_self _ (nonneg A)]
  have h2 := congrArg (fun T : Op E => ⟪T v,v⟫) he
  simp only [square,sum_apply, mul_apply_eq_comp,star_eq_adjoint,
    adjoint_inner_left,sum_inner,inner_self_eq_norm_sq_to_K] at h2
  exact_mod_cast h2

theorem Central.scale {T : Op E} (hT : Central L T) (r : ℂ) : Central L (r • T) := by
  intro x
  constructor
  · show (r • T) * L x = L x * (r • T)
    rw [smul_mul_assoc,mul_smul_comm,(hT x).1.eq]
  · rw [star_smul]
    show (star r • star T) * L x = L x * (star r • star T)
    rw [smul_mul_assoc,mul_smul_comm,(hT x).2.eq]

def Column (L : X → Op E) (S : X → Op F) (u : E) (w : F) :=
  ∃ (n : ℕ) (A : Fin n → Op E), (∀ i, Central L (A i)) ∧
    ‖w‖^2 = ∑ i, ‖A i u‖^2 ∧ ∀ x, ‖S x w‖^2 = ∑ i, ‖L x (A i u)‖^2

theorem normalize {u : E} {w : F} (h : Column L S u w) :
    ∃ A : Op E, Central L A ∧ ‖A u‖ ^ 2 = ‖w‖ ∧
      ∀ x, ‖S x w‖ ^ 2 = ‖w‖ * ‖L x (A u)‖ ^ 2 := by
  obtain ⟨n,a,ha,hn,he⟩ := h
  let P := CFC.sqrt (square a)
  let r : ℂ := ↑(Real.sqrt ‖w‖)⁻¹
  have hr : ‖r‖^2 = ‖w‖⁻¹ := by
    simp only [r,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt ‖w‖)⁻¹),
      inv_pow,Real.sq_sqrt (norm_nonneg _)]
  have hc : Central L P := row_comm ha
  refine ⟨r • P,hc.scale r,?_,?_⟩
  · rw [smul_apply,norm_smul,mul_pow,hr,row_norm,← hn,sq]
    by_cases hw : ‖w‖ = 0
    · simp [hw]
    exact inv_mul_cancel_left₀ hw _
  · intro x
    by_cases hw : w = 0
    · simp [hw]
    have hh (i) : a i (L x u) = L x (a i u) := DFunLike.congr_fun (ha i x).1.eq u
    have hh' : L x (P u) = P (L x u) := DFunLike.congr_fun (hc x).1.eq.symm u
    rw [smul_apply,map_smul,norm_smul,mul_pow,hr,hh',mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hw),
      row_norm,he]
    simp only [hh]

theorem of_dense {u : E}
    (h : ∀ z ∈ K, ∀ δ : ℝ, 0 < δ → ∃ w ∈ K, ‖w-z‖ ≤ δ ∧ Column L S u w) :
    Rich L S K u := by
  intro z hz δ hd
  obtain ⟨w,hw,hz',hc⟩ := h z hz δ hd
  obtain ⟨A,ha,hn,he⟩ := normalize hc
  exact ⟨w,A,hw,hz',ha,hn,he⟩

theorem Central.add {L : X → Op E} {A B : Op E} (ha : Central L A) (hb : Central L B) :
    Central L (A+B) := by
  intro x
  rw [star_add]
  exact ⟨(ha x).1.add_left (hb x).1, (ha x).2.add_left (hb x).2⟩

theorem cone (L : X → Op E) : Central L 1 := by
  intro x
  rw [star_one]
  exact ⟨Commute.one_left _,Commute.one_left _⟩

def image (L : X → Op E) (u : E) : Submodule ℂ E where
  carrier := {v | ∃ A : Op E, Central L A ∧ A u = v}
  zero_mem' := ⟨0,by intro x; simp [Commute,SemiconjBy],rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,ha,rfl⟩ ⟨B,hb,rfl⟩
    exact ⟨A+B,ha.add hb,rfl⟩
  smul_mem' := by
    rintro c _ ⟨A,ha,rfl⟩
    exact ⟨c • A,ha.scale c,rfl⟩

def reach (L : X → Op E) (u : E) : Submodule ℂ E := (image L u).topologicalClosure

variable {L : X → Op E} {u v : E}
theorem obtained {A : Op E} (ha : Central L A) : A u ∈ reach L u :=
  (image L u).le_topologicalClosure ⟨A,ha,rfl⟩

theorem approx (h : v ∈ reach L u) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Op E, Central L A ∧ dist v (A u) < ε := by
  obtain ⟨_,⟨A,ha,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp
    (show v ∈ closure (image L u : Set E) from h) ε he
  exact ⟨A,ha,hd⟩

theorem reach_le {A : Op E} (ha : Central L A) (u : E) :
    reach L (A u) ≤ reach L u := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨B,hb,rfl⟩
  exact ⟨B*A,hb.mul ha,rfl⟩

def Local (L : X → Op E) (K : Submodule ℂ E) : Prop :=
  ∀ u ∈ K, ∃ P : Op E, Central L P ∧ P u = u ∧
    ∀ v ∈ K, P v ∈ K ∧ P (P v) = P v ∧ P v ∈ reach L u

variable {K : Submodule ℂ E}
theorem perturb (h : Local L K) (hu : u ∈ K) (hv : v ∈ K) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ K, dist y u < r ∧ v ∈ reach L y := by
  obtain ⟨P,hP,hPu,hh⟩ := h _ hu
  obtain ⟨hm,he,hq⟩ := hh _ hv
  let w := v - P v
  obtain ⟨t,ht,htr⟩ := exists_pos_mul_lt hr ‖w‖
  let y := u + (t:ℂ) • w
  have hp : P y = u := by simp [y,w,hPu,he]
  refine ⟨y,K.add_mem hu (K.smul_mem _ (K.sub_mem hv hm)),?_,?_⟩
  · simpa [dist_eq_norm,y,norm_smul,abs_of_pos ht,mul_comm] using htr
  · have hm' : P v ∈ reach L y := reach_le hP y (by rwa [hp])
    have hy' : y ∈ reach L y := obtained (u:=y) (cone L)
    have hu' : u ∈ reach L y := hp ▸ obtained (u:=y) hP
    have hw := (reach L y).smul_mem (t:ℂ)⁻¹ ((reach L y).sub_mem hy' hu')
    have hw' : w ∈ reach L y := by simpa only [y,add_sub_cancel_left,inv_smul_smul₀ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0)] using hw
    simpa [w] using (reach L y).add_mem hw' hm'

theorem common {I : Type*} [Countable I] (h : Local L K) (hk : IsClosed (K : Set E))
    (a : I → E) (ha : ∀ i, a i ∈ K) {ε : ℝ} (he : 0 < ε) :
    ∃ u : E, ‖u‖^2 ≤ ε ∧ ∀ i, a i ∈ reach L u := by
  let U (i : I × ℕ) : Set K := {x | ∃ T : Op E, Central L T ∧
    dist (a i.1) (T x) < 1 / ((i.2:ℝ)+1)}
  have ho (i) : IsOpen (U i) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨T,hT,hx⟩
    exact ⟨{z : K | dist (a i.1) (T z) < 1 / ((i.2:ℝ)+1)}, fun z hz => ⟨T,hT,hz⟩,
      isOpen_lt (continuous_const.dist (T.continuous.comp continuous_subtype_val)) continuous_const, hx⟩
  have hd (i) : Dense (U i) := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨y,hy,hy',hat⟩ := perturb h x.property (ha i.1) hr
    exact ⟨⟨y,hy⟩,hy',approx hat (by positivity)⟩
  have : CompleteSpace K := hk.completeSpace_coe
  obtain ⟨x,hx,hε⟩ := (dense_iInter_of_isOpen ho hd).exists_mem_open (U:=Metric.ball (0:K)
    (Real.sqrt ε)) Metric.isOpen_ball (Metric.nonempty_ball.mpr (by positivity))
  refine ⟨x.val,?_,fun i => ?_⟩
  · rw [Metric.mem_ball,dist_zero_right] at hε
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg ε)).mpr hε.le).trans
      (Real.sq_sqrt he.le).le
  · change a i ∈ closure (image L x.val : Set E)
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨T,hT,ht⟩ := Set.mem_iInter.mp hx (i,n)
    exact ⟨T x.val,⟨T,hT,rfl⟩,ht.trans hn⟩

variable [CompleteSpace F]
def inter (L : X → Op E) (S : X → Op F) (T : E →L[ℂ] F) :=
  ∀ x v, T (L x v) = S x (T v)
def copies (L : X → Op E) (S : X → Op F) (u : E) : Submodule ℂ F where
  carrier := {v | ∃ T : E →L[ℂ] F, inter L S T ∧ T u = v}
  zero_mem' := ⟨0, by intro x v; simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,ha,rfl⟩ ⟨B,hb,rfl⟩
    exact ⟨A+B, by intro x v; simp [ha x,hb x],rfl⟩
  smul_mem' := by
    rintro c _ ⟨A,ha,rfl⟩
    exact ⟨c • A,by intro x v; simp [ha x],rfl⟩

theorem inter.adj {T : E →L[ℂ] F} (ht : inter L S T)
    (hs : ∀ x, ∃ y, star (L x) = L y ∧ star (S x) = S y) : inter S L (adjoint T) := by
  intro x w
  obtain ⟨y,h1,h2⟩ := hs x
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left,← adjoint_inner_right,← star_eq_adjoint,h2,
    ← ht,← h1,star_eq_adjoint,← adjoint_inner_left T,adjoint_inner_right]

theorem inter.column {T : E →L[ℂ] F} (ht : inter L S T)
    (hs : ∀ x, ∃ y, star (L x) = L y ∧ star (S x) = S y) (u : E) :
    Column L S u (T u) := by
  let P := (adjoint T).comp T
  have hp : 0 ≤ P := by
    apply (nonneg_iff_isPositive P).mpr
    exact T.isPositive_adjoint_comp_self
  have hn (v : E) : ‖CFC.sqrt P v‖^2 = ‖T v‖^2 := by
    have hh : star (CFC.sqrt P) * CFC.sqrt P = P := by
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,CFC.sqrt_mul_sqrt_self _ hp]
    have h2 := congrArg (fun A : Op E => ⟪A v,v⟫) hh
    simp only [P, mul_apply_eq_comp, comp_apply,star_eq_adjoint,
      adjoint_inner_left,inner_self_eq_norm_sq_to_K] at h2
    exact_mod_cast h2
  have hc : Central L (CFC.sqrt P) := by
    intro x
    have hx : Commute P (L x) := by
      show P * L x = L x * P
      apply ContinuousLinearMap.ext
      intro v
      change adjoint T (T (L x v)) = L x (adjoint T (T v))
      rw [ht,ht.adj hs]
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,CFC.sqrt_eq_cfc]
    exact ⟨hx.cfc_nnreal _,hx.cfc_nnreal _⟩
  refine ⟨1,fun _ => CFC.sqrt P,fun _ => hc, by simp [hn],fun x => ?_⟩
  have hx : L x (CFC.sqrt P u) = CFC.sqrt P (L x u) := DFunLike.congr_fun (hc x).1.eq.symm u
  simp [hx, hn,ht x]

theorem copies_rich (hs : ∀ x, ∃ y, star (L x) = L y ∧ star (S x) = S y) (u : E) :
    Rich L S (copies L S u).topologicalClosure u := by
  apply of_dense
  intro v hv δ hd
  obtain ⟨w,hw,hvw⟩ := Metric.mem_closure_iff.mp
    (show v ∈ closure (copies L S u : Set F) from hv) δ hd
  refine ⟨w,(copies L S u).le_topologicalClosure hw,by rw [norm_sub_rev,← dist_eq_norm]; exact hvw.le,?_⟩
  obtain ⟨T,hT,rfl⟩ := hw
  exact hT.column hs u

def enough (L : X → Op E) (S : X → Op F) : Submodule ℂ F where
  carrier := {v | ∃ s : Set E, s.Countable ∧ ∀ u, s ⊆ reach L u → v ∈ (copies L S u).topologicalClosure}
  zero_mem' := ⟨∅,Set.countable_empty,fun _ _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,he⟩ ⟨t,ht,hf⟩
    exact ⟨s ∪ t,hs.union ht,fun u h => Submodule.add_mem _
      (he u (Set.subset_union_left.trans h)) (hf u (Set.subset_union_right.trans h))⟩
  smul_mem' := by
    rintro c _ ⟨s,hs,he⟩
    exact ⟨s,hs,fun u h => Submodule.smul_mem _ c (he _ h)⟩

omit [CompleteSpace F] in
theorem enough_closed (L : X → Op E) (S : X → Op F) : IsClosed (enough L S : Set F) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a y ha hy
  change ∀ n, ∃ s : Set E, s.Countable ∧
    ∀ u, s ⊆ reach L u → a n ∈ (copies L S u).topologicalClosure at ha
  choose s hs hh using ha
  refine ⟨⋃ n, s n, Set.countable_iUnion hs,fun u hu => ?_⟩
  exact (copies L S u).isClosed_topologicalClosure.mem_of_tendsto hy
    (Eventually.of_forall fun n => hh n u ((Set.subset_iUnion s n).trans hu))

omit [CompleteSpace F] in
theorem of_inter {T : E →L[ℂ] F} (ht : inter L S T) (v : E) : T v ∈ enough L S := by
  refine ⟨{v},Set.countable_singleton _,fun u hu => ?_⟩
  have hl : image L u ≤ ((copies L S u).topologicalClosure).comap T.toLinearMap := by
    rintro _ ⟨A,ha,rfl⟩
    apply (copies L S u).le_topologicalClosure
    refine ⟨T.comp A,?_,rfl⟩
    intro x w
    change T (A (L x w)) = S x (T (A w))
    rw [← ht, show A (L x w) = L x (A w) from DFunLike.congr_fun (ha x).1.eq w]
  exact (image L u).topologicalClosure_minimal hl
    ((copies L S u).isClosed_topologicalClosure.preimage T.continuous) (hu (Set.mem_singleton _))

open Submodule

theorem preserve {W : Submodule ℂ E} [W.HasOrthogonalProjection] (A : Op E)
    (h : ∀ x ∈ W, A x ∈ W) (h' : ∀ x ∈ W, (star A : Op E) x ∈ W) :
    Commute W.starProjection A := by
  show W.starProjection * A = A * W.starProjection
  apply ContinuousLinearMap.ext
  intro x
  have hx := W.sub_starProjection_mem_orthogonal x
  have hm : A (x-W.starProjection x) ∈ Wᗮ := by
    rw [mem_orthogonal]
    intro v hv
    have hh := (W.mem_orthogonal _).mp hx _ (h' v hv)
    rwa [star_eq_adjoint, adjoint_inner_left] at hh
  have hz := W.starProjection_apply_eq_zero_iff.mpr hm
  rw [map_sub,map_sub,starProjection_eq_self_iff.mpr (h _ (W.starProjection_apply_mem x))] at hz
  exact sub_eq_zero.mp hz

theorem starP (W : Submodule ℂ E) [W.HasOrthogonalProjection] :
    star W.starProjection = W.starProjection := by
  ext x
  apply ext_inner_right ℂ
  intro z
  rw [star_eq_adjoint,adjoint_inner_left, W.inner_starProjection_left_eq_right]

omit [CompleteSpace E] in
theorem span_to {J : Type*} {a : J → E} {W : Submodule ℂ E} (hc : IsClosed (W : Set E))
    (T : Op E) (h : ∀ j, T (a j) ∈ W) (x : E)
    (hx : x ∈ (span ℂ (Set.range a)).topologicalClosure) : T x ∈ W := by
  have hl : span ℂ (Set.range a) ≤ W.comap T.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  exact (span ℂ (Set.range a)).topologicalClosure_minimal hl (hc.preimage T.continuous) hx

theorem build {G : Type*} [Group G] (U : G → Op E)
    (ho : ∀ x, U 1 x = x) (hm : ∀ g t x, U g (U t x) = U (g*t) x)
    (hi : ∀ g, star (U g) = U g⁻¹)
    [K.HasOrthogonalProjection]
    (hs : ∀ x ∈ K, ∀ g, K.starProjection (U g x) = 0 ∨
      K.starProjection (U g x) = U g x ∧ U g x ∈ reach U x) : Local U K := by
  intro x hx
  let W := (span ℂ (Set.range (fun g => U g x))).topologicalClosure
  have hw : IsClosed (W : Set E) := isClosed_topologicalClosure _
  have : CompleteSpace W := hw.completeSpace_coe
  have hu (g) : U g x ∈ W := le_topologicalClosure _ (subset_span ⟨g,rfl⟩)
  have hv (g) (v) (hv : v ∈ W) : U g v ∈ W :=
    span_to hw (U g) (fun t => by rw [hm]; exact hu _) _ hv
  have hc (g) : Commute W.starProjection (U g) :=
    preserve (U g) (hv g) (by rw [hi]; exact hv _)
  have hpk (v) (hv : v ∈ W) : K.starProjection v ∈ W := by
    refine span_to hw K.starProjection (a := fun g => U g x) ?_ v hv
    intro g
    rcases hs x hx g with hg|hg
    · simp [hg]
    · simpa [hg.1] using hu g
  have hcomm := preserve (W := W) K.starProjection hpk (by rw [starP]; exact hpk)
  refine ⟨W.starProjection,fun g => ⟨hc g, by rw [starP];exact hc g⟩,
    starProjection_eq_self_iff.mpr (by simpa [ho] using hu 1), fun v hv => ?_⟩
  have he : K.starProjection (W.starProjection v) = W.starProjection v := by
    have he' : W.starProjection (K.starProjection v) = K.starProjection (W.starProjection v) :=
      DFunLike.congr_fun hcomm.eq v
    rwa [starProjection_eq_self_iff.mpr hv,eq_comm] at he'
  refine ⟨starProjection_eq_self_iff.mp he,starProjection_eq_self_iff.mpr
    (W.starProjection_apply_mem v),?_⟩
  rw [← he]
  apply span_to (a := fun g => U g x) (isClosed_topologicalClosure _) K.starProjection _
    _ (W.starProjection_apply_mem v)
  intro g
  rcases hs x hx g with hg|hg
  · simp [hg]
  · simpa [hg.1,reach] using hg.2

theorem reach_closed (L : X → Op E) (u : E) :
    IsClosed (reach L u : Set E) := isClosed_topologicalClosure _

theorem apply_central {T : Op E} (hT : Central L T) (hv : v ∈ reach L u) :
    T v ∈ reach L u := by
  have hl : image L u ≤ (reach L u).comap T.toLinearMap := by
    rintro _ ⟨A,ha,rfl⟩
    exact obtained (u:=u) (hT.mul ha)
  exact (image L u).topologicalClosure_minimal hl ((reach_closed L u).preimage T.continuous) hv
end
end OMA.S_arxiv_2507_05243.Combine

/- An open normal abelian subgroup of finite index gives unimodularity.
Right translations and Baire category provide the common vectors needed
for compression, even when the full regular space is nonseparable. -/
namespace OMA.S_arxiv_2507_05243.Reg
open MeasureTheory Measure Topology Filter Subgroup
open scoped ENNReal ComplexInnerProductSpace
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

omit [T2Space G] in
theorem right (g : G) : μ.map (· * g) = modularCharacter g • μ := by
  have : (μ.map (· * g)).Regular :=
    Measure.Regular.map (μ:=μ) (Homeomorph.mulRight g)
  change μ.map (· * g) = modularCharacterFun g • μ
  rw [modularCharacterFun_eq_haarScalarFactor μ g]
  exact isMulLeftInvariant_eq_smul_of_regular _ μ

theorem unimod (A : Subgroup G) [A.Normal] [A.FiniteIndex]
    (ho : IsOpen (A : Set G)) (ha : ∀ x ∈ A, ∀ y ∈ A, x*y = y*x) :
    μ.IsMulRightInvariant := by
  obtain ⟨K,hc,hK,hsub⟩ := exists_compact_subset (x:=(1:G)) ho (A.one_mem)
  have hn := measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.mp hK)
  have he (x : G) (hx : x ∈ A) : modularCharacter x = 1 := by
    have hm : μ.map (· * x) K = μ K := by
      have hp : (fun y => y*x) ⁻¹' K = (fun y => x*y) ⁻¹' K := by
        ext y
        change y*x ∈ K ↔ x*y ∈ K
        by_cases hy : y ∈ A
        · rw [ha x hx y hy]
        exact iff_of_false (fun h => hy (by simpa using A.mul_mem (hsub h) (A.inv_mem hx)))
          (fun h => hy (by simpa using A.mul_mem (A.inv_mem hx) (hsub h)))
      rw [Measure.map_apply (measurable_mul_const x) hc.measurableSet,hp,
        ← Measure.map_apply (measurable_const_mul x) hc.measurableSet, map_mul_left_eq_self]
    rw [right, Measure.smul_apply,ENNReal.smul_def,smul_eq_mul] at hm
    have hh := (ENNReal.mul_left_inj hn.ne' (hc.measure_lt_top.ne)).mp
      (hm.trans (one_mul (μ K)).symm)
    exact_mod_cast hh
  refine ⟨fun g => ?_⟩
  have hw := he _ (A.pow_index_mem g)
  rw [map_pow] at hw
  have hv := (pow_left_inj₀ (show 0 ≤ modularCharacter g by positivity) zero_le_one
    (finiteIndex_iff.mp (inferInstance : A.FiniteIndex))).mp (hw.trans (one_pow _).symm)
  rw [right,hv,one_smul]

section
variable {H : Type u} [Group H] [MeasurableSpace H] [MeasurableMul H]
noncomputable abbrev V {H : Type u} [MeasurableSpace H] (ν : Measure H) := Lp ℂ 2 ν
variable (ν : Measure H) [ν.IsMulLeftInvariant]
noncomputable def U (g : H) : V ν →L[ℂ] V ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left ν g⁻¹)).toContinuousLinearMap

lemma U_ae (g : H) (f : V ν) : ∀ᵐ x ∂ν, U ν g f x = f (g⁻¹*x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left ν g⁻¹)

lemma U_one (f : V ν) : U ν 1 f = f := by
  apply Lp.ext
  filter_upwards [U_ae ν 1 f] with x hx
  simpa using hx

lemma U_mul (g h : H) (f : V ν) : U ν g (U ν h f) = U ν (g*h) f := by
  apply Lp.ext
  filter_upwards [U_ae ν g (U ν h f),U_ae ν (g*h) f,
    (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae (U_ae ν h f)] with x hx hy hz
  change U ν h f (g⁻¹*x) = f (h⁻¹*(g⁻¹*x)) at hz
  rw [hx,hy,hz,mul_inv_rev,mul_assoc]

lemma U_star (g : H) : star (U ν g) = U ν g⁻¹ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  have hi : ⟪U ν g (U ν g⁻¹ x), U ν g y⟫ = ⟪U ν g⁻¹ x,y⟫ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left ν g⁻¹) : V ν →ₗᵢ[ℂ] V ν).inner_map_map (U ν g⁻¹ x) y
  rwa [U_mul,mul_inv_cancel,U_one] at hi

variable [ν.IsMulRightInvariant]
noncomputable def R (g : H) : V ν →L[ℂ] V ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_right ν g)).toContinuousLinearMap

omit [ν.IsMulLeftInvariant] in
lemma R_ae (g : H) (f : V ν) : ∀ᵐ x ∂ν, R ν g f x = f (x*g) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right ν g)

omit [ν.IsMulLeftInvariant] in
lemma R_one (f : V ν) : R ν 1 f = f := by
  apply Lp.ext
  filter_upwards [R_ae ν 1 f] with x hx
  simpa using hx

omit [ν.IsMulLeftInvariant] in
lemma R_mul (g h : H) (f : V ν) : R ν g (R ν h f) = R ν (g*h) f := by
  apply Lp.ext
  filter_upwards [R_ae ν g (R ν h f),R_ae ν (g*h) f,
    (measurePreserving_mul_right ν g).quasiMeasurePreserving.ae (R_ae ν h f)] with x hx hy hz
  change R ν h f (x*g) = f (x*g*h) at hz
  rw [hx,hy,hz,mul_assoc]

omit [ν.IsMulLeftInvariant] in
lemma R_star (g : H) : star (R ν g) = R ν g⁻¹ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  have hi : ⟪R ν g (R ν g⁻¹ x), R ν g y⟫ = ⟪R ν g⁻¹ x,y⟫ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_right ν g) : V ν →ₗᵢ[ℂ] V ν).inner_map_map (R ν g⁻¹ x) y
  rwa [R_mul,mul_inv_cancel,R_one] at hi

lemma R_comm (g h : H) : Commute (R ν g) (U ν h) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [R_ae ν g (U ν h f),U_ae ν h (R ν g f),
    (measurePreserving_mul_right ν g).quasiMeasurePreserving.ae (U_ae ν h f),
    (measurePreserving_mul_left ν h⁻¹).quasiMeasurePreserving.ae (R_ae ν g f)]
    with x hx hy hz hw
  change U ν h f (x*g) = f (h⁻¹*(x*g)) at hz
  change R ν g f (h⁻¹*x) = f (h⁻¹*x*g) at hw
  change R ν g (U ν h f) x = U ν h (R ν g f) x
  rw [hx,hy,hz,hw,mul_assoc]
end
section
variable {H : Type u} [MeasurableSpace H] (ν : Measure H)
    {s : Set H} (hs : MeasurableSet s)
noncomputable def cut (f : V ν) : V ν :=
  ((Lp.memLp f).indicator hs).toLp _
lemma cut_ae (f : V ν) : ∀ᵐ x ∂ν, cut ν hs f x = s.indicator f x :=
  MemLp.coeFn_toLp _
noncomputable def mask : V ν →L[ℂ] V ν :=
  LinearMap.mkContinuous ({
    toFun := cut ν hs
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [cut_ae ν hs (f+g),Lp.coeFn_add (cut ν hs f) (cut ν hs g),
        Lp.coeFn_add f g,cut_ae ν hs f,cut_ae ν hs g] with x h1 h2 h3 h4 h5
      change cut ν hs (f+g) x = (cut ν hs f + cut ν hs g) x
      rw [h1,h2,Pi.add_apply,h4,h5]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx,h3,Pi.add_apply,Set.indicator_of_mem hx,Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,zero_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [cut_ae ν hs (c • f),Lp.coeFn_smul c (cut ν hs f),
        Lp.coeFn_smul c f,cut_ae ν hs f] with x h1 h2 h3 h4
      by_cases hx : x ∈ s <;> simp [h1,h2,h3,h4,Set.indicator,hx]
    } : V ν →ₗ[ℂ] V ν) 1 (by
      intro f
      rw [one_mul]
      change ‖cut ν hs f‖ ≤ ‖f‖
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [cut_ae ν hs f] with x hx
      rw [hx]
      by_cases h : x ∈ s <;> simp [Set.indicator,h])
lemma mask_ae (f : V ν) : ∀ᵐ x ∂ν, mask ν hs f x = s.indicator f x := cut_ae ν hs f
lemma mask_mask (f : V ν) : mask ν hs (mask ν hs f) = mask ν hs f := by
  apply Lp.ext
  filter_upwards [mask_ae ν hs (mask ν hs f),mask_ae ν hs f] with x h1 h2
  by_cases h : x ∈ s <;> simp [h1,h2,h,Set.indicator]
lemma mask_pair (f g : V ν) : ⟪mask ν hs f,g⟫ = ⟪f,mask ν hs g⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_ae ν hs f,mask_ae ν hs g] with x h1 h2
  by_cases h : x ∈ s <;> simp [h1,h2,h,Set.indicator]

noncomputable def inside := (mask ν hs - (1 : V ν →L[ℂ] V ν)).ker
lemma mem_inside {f : V ν} : f ∈ inside ν hs ↔ mask ν hs f = f := by
  change mask ν hs f - f = 0 ↔ _
  exact sub_eq_zero
instance inside_complete : CompleteSpace (inside ν hs) :=
  (show IsClosed (inside ν hs : Set (V ν)) from ContinuousLinearMap.isClosed_ker _).completeSpace_coe
lemma mask_proj : (inside ν hs).starProjection = mask ν hs := by
  apply ContinuousLinearMap.ext
  intro f
  have hm := (mem_inside ν hs).mpr (mask_mask ν hs f)
  have hv : f-mask ν hs f ∈ (inside ν hs)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v h
    rw [inner_sub_right,← mask_pair,(mem_inside ν hs).mp h,sub_self]
  have he := (inside ν hs).starProjection_apply_eq_zero_iff.mpr hv
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hm] at he
  exact sub_eq_zero.mp he
end

section
variable {H : Type u} [Group H] [MeasurableSpace H] [MeasurableMul H]
    (ν : Measure H) [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    {A : Subgroup H} (hs : MeasurableSet (A : Set H))
    (ha : ∀ x ∈ A, ∀ y ∈ A, x*y = y*x)

omit [MeasurableMul H] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] in
lemma supported {f : V ν} (hf : f ∈ inside ν hs) :
    ∀ᵐ x ∂ν, x ∉ A → f x = 0 := by
  filter_upwards [mask_ae ν hs f] with x hx
  rw [(mem_inside _ _).mp hf] at hx
  intro h
  exact hx.trans (Set.indicator_of_notMem h _)

omit [ν.IsMulRightInvariant] in
lemma disjoint {f : V ν} (hf : f ∈ inside ν hs) {g : H} (hg : g ∉ A) :
    mask ν hs (U ν g f) = 0 := by
  apply Lp.ext
  filter_upwards [mask_ae ν hs (U ν g f),U_ae ν g f,Lp.coeFn_zero ℂ 2 ν,
      (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae (supported ν hs hf)]
    with x hx hy hz hw
  rw [hx,hz]
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h,hy]
    apply hw
    intro H'
    change g⁻¹*x ∈ A at H'
    exact hg (by simpa using A.mul_mem h (A.inv_mem H'))
  exact Set.indicator_of_notMem h _

omit [ν.IsMulRightInvariant] in
lemma same {f : V ν} (hf : f ∈ inside ν hs) {g : H} (hg : g ∈ A) :
    mask ν hs (U ν g f) = U ν g f := by
  apply Lp.ext
  filter_upwards [mask_ae ν hs (U ν g f),U_ae ν g f,
      (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae (supported ν hs hf)]
    with x hx hy hw
  rw [hx]
  by_cases h : x ∈ A
  · exact Set.indicator_of_mem h _
  rw [Set.indicator_of_notMem h, hy]
  symm
  apply hw
  intro H'
  change g⁻¹*x ∈ A at H'
  exact h (by simpa using A.mul_mem hg H')

include ha in
lemma shift {f : V ν} (hf : f ∈ inside ν hs) {g : H} (hg : g ∈ A) :
    U ν g f = R ν g⁻¹ f := by
  apply Lp.ext
  filter_upwards [U_ae ν g f,R_ae ν g⁻¹ f,
      (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae (supported ν hs hf),
      (measurePreserving_mul_right ν g⁻¹).quasiMeasurePreserving.ae (supported ν hs hf)]
    with x hx hy hw hz
  rw [hx,hy]
  by_cases h : x ∈ A
  · rw [ha _ (A.inv_mem hg) x h]
  change g⁻¹*x ∉ A → f (g⁻¹*x) = 0 at hw
  change x*g⁻¹ ∉ A → f (x*g⁻¹) = 0 at hz
  rw [hw (fun hm => h (by simpa using A.mul_mem hg hm)),
    hz (fun hm => h (by simpa using A.mul_mem hm hg))]

omit [ν.IsMulLeftInvariant] in
lemma split [Fintype (H ⧸ A)] (f : V ν) :
    ∑ i : H ⧸ A, R ν i.out (mask ν hs (R ν i.out⁻¹ f)) = f := by
  classical
  let a (i : H ⧸ A) := R ν i.out (mask ν hs (R ν i.out⁻¹ f))
  have hi (i : H ⧸ A) : ∀ᵐ x ∂ν, a i x =
      if QuotientGroup.mk x⁻¹ = i then f x else 0 := by
    filter_upwards [R_ae ν i.out (mask ν hs (R ν i.out⁻¹ f)),
      (measurePreserving_mul_right ν i.out).quasiMeasurePreserving.ae
        (mask_ae ν hs (R ν i.out⁻¹ f)),
      (measurePreserving_mul_right ν i.out).quasiMeasurePreserving.ae
        (R_ae ν i.out⁻¹ f)] with x hx hy hz
    have ht : QuotientGroup.mk x⁻¹ = i ↔ x*i.out ∈ A := by
      have ht := QuotientGroup.eq (a:=x⁻¹) (b:=i.out) (s:=A)
      rw [inv_inv,show QuotientGroup.mk i.out = i from i.out_eq] at ht
      exact ht
    change mask ν hs (R ν i.out⁻¹ f) (x*i.out) = (A : Set H).indicator (R ν i.out⁻¹ f) (x*i.out) at hy
    change R ν i.out⁻¹ f (x*i.out) = f (x*i.out*i.out⁻¹) at hz
    unfold a
    rw [hx,hy]
    split_ifs with he
    · rw [Set.indicator_of_mem (ht.mp he),hz,mul_inv_cancel_right]
    · rw [Set.indicator_of_notMem (mt ht.mpr he)]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ a,eventually_all.mpr hi] with x hx hh
  change (∑ i, a i) x = f x
  rw [hx]
  simp [hh]
end
end OMA.S_arxiv_2507_05243.Reg

namespace OMA.S_arxiv_2507_05243.Reg
open MeasureTheory Measure Filter Topology Combine
open scoped ComplexInnerProductSpace ENNReal
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

lemma central_R (g : G) : Central (U μ) (R μ g) :=
  fun h => ⟨R_comm μ g h,by rw [R_star]; exact R_comm μ _ _⟩

theorem common_U (A : Subgroup G) [A.FiniteIndex] (hs : MeasurableSet (A : Set G))
    (ha : ∀ x ∈ A, ∀ y ∈ A, x*y = y*x)
    {I : Type*} [Countable I] (a : I → V μ) {ε : ℝ} (he : 0 < ε) :
    ∃ u : V μ, ‖u‖^2 ≤ ε ∧ ∀ i, a i ∈ reach (U μ) u := by
  classical
  let K := inside μ hs
  have hl : Local (U μ) K := by
    refine build (U μ) (U_one μ) (U_mul μ) (U_star μ) ?_
    intro x hx g
    unfold K
    rw [mask_proj]
    by_cases hg : g ∈ A
    · exact Or.inr ⟨same μ hs hx hg,by rw [shift μ hs ha hx hg]; exact obtained (central_R μ _)⟩
    exact Or.inl (disjoint μ hs hx hg)
  have : Finite (G ⧸ A) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let := Fintype.ofFinite (G ⧸ A)
  let b (p : I × (G ⧸ A)) := mask μ hs (R μ p.2.out⁻¹ (a p.1))
  obtain ⟨u,hu,h⟩ := common hl (ContinuousLinearMap.isClosed_ker _) b
    (fun p => (mem_inside _ _).mpr (mask_mask _ _ _)) he
  refine ⟨u,hu,fun i => ?_⟩
  rw [← split μ hs (a i)]
  exact (reach (U μ) u).sum_mem (fun j _ => apply_central (central_R μ _) (h (i,j)))

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
noncomputable def linearize {X : Type*} (T : X → Op E) := Finsupp.linearCombination ℂ T
theorem central_lin {X : Type*} {T : X → Op E} {P : Op E} (h : Central T P) :
    Central (linearize T) P := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; simp [Commute,SemiconjBy]
  | add _ _ a b => rw [map_add]; exact ⟨a.1.add_right b.1,a.2.add_right b.2⟩
  | single i a =>
    rw [linearize,Finsupp.linearCombination_single]
    constructor <;> unfold Commute SemiconjBy <;>
      rw [smul_mul_assoc,mul_smul_comm]
    · rw [(h i).1.eq]
    · rw [(h i).2.eq]
end
end OMA.S_arxiv_2507_05243.Reg
namespace OMA.S_arxiv_2507_05243.Reg
open MeasureTheory Measure Filter Topology Combine
open scoped ComplexInnerProductSpace ENNReal ComplexConjugate
variable {G : Type*} [Group G]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {T : G → Op E} {S : G → Op F}

omit [Group G] in
lemma lin_inter {A : E →L[ℂ] F} (h : inter T S A) :
    inter (linearize T) (linearize S) A := by
  intro x v
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a,b]
  | single i c => simp [linearize,h i]

variable [CompleteSpace E] [CompleteSpace F]
lemma lin_star (hT : ∀ g, star (T g) = T g⁻¹) (hS : ∀ g, star (S g) = S g⁻¹)
    (x : G →₀ ℂ) : ∃ y, star (linearize T x) = linearize T y ∧
                              star (linearize S x) = linearize S y := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add _ _ a b =>
    obtain ⟨v,hv,hv'⟩ := a
    obtain ⟨w,hw,hw'⟩ := b
    exact ⟨v+w,by simp [hv,hw,hv',hw']⟩
  | single i c => exact ⟨Finsupp.single i⁻¹ (star c),by simp [linearize,star_smul,hT,hS]⟩

variable [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
omit [CompleteSpace E] [CompleteSpace F] in
theorem lin_reach (u : V μ) : reach (U μ) u ≤ reach (linearize (U μ)) u := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨A,central_lin hA,rfl⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem vec_norm (u v : V μ) :
    fourierNorm μ (fun g => ⟪v,U μ g u⟫) ≤ ENNReal.ofReal (‖u‖ * ‖v‖) := by
  have hb : MemLp (fun x => conj (v x)) 2 μ := by
    exact (Lp.memLp v).star
  have he (g : G) : ⟪v,U μ g u⟫ = regularCoefficient μ u (fun x => conj (v x)) g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [U_ae μ g u] with x hx
    simp only [hx,RCLike.inner_apply]
  apply sInf_le
  refine ⟨u,_,Lp.memLp u,hb,funext he,?_⟩
  rw [ENNReal.ofReal_mul (norm_nonneg _),Lp.norm_def,Lp.norm_def,ENNReal.ofReal_toReal
    (Lp.memLp u).eLpNorm_ne_top,ENNReal.ofReal_toReal (Lp.memLp v).eLpNorm_ne_top]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards with x
  simp

variable [μ.IsMulRightInvariant]
theorem amplified (A : Subgroup G) [A.FiniteIndex] (hs : MeasurableSet (A : Set G))
    (ha : ∀ x ∈ A, ∀ y ∈ A, x*y = y*x)
    (hS : ∀ g, star (S g) = S g⁻¹)
    {z : F} (hz : z ∈ enough (linearize (U μ)) (linearize S)) (p : F) :
    fourierNorm μ (fun g => ⟪p,S g z⟫) ≤ ENNReal.ofReal (‖z‖*‖p‖) := by
  have hc (ε : ℝ) (he : 0 < ε) : ∃ (K : Submodule ℂ F) (u : V μ),
      z ∈ K ∧ ‖u‖^2 ≤ ε ∧ Rich (linearize (U μ)) (linearize S) K u := by
    obtain ⟨s,hsc,hsz⟩ := hz
    have : Countable s := hsc.to_subtype
    obtain ⟨u,hu,hr⟩ := common_U μ A hs ha (fun x : s => x.val) he
    exact ⟨_,u,hsz u (fun x hx => lin_reach μ u (hr ⟨x,hx⟩)),hu,
      copies_rich (lin_star (U_star μ) hS) u⟩
  have hh (ε : ℝ) (he : 0 < ε) : fourierNorm μ (fun g => ⟪p,S g z⟫) ≤
      ENNReal.ofReal ((‖z‖+ε)*‖p‖) := by
    obtain ⟨u,v,hu,hv⟩ := compress (linearize (U μ)) (linearize S) z p hc he
    have hfun : (fun g => ⟪p,S g z⟫) = fun g => ⟪v,U μ g u⟫ := by
      funext g
      simpa [linearize] using (hv (Finsupp.single g 1)).symm
    rw [hfun]
    exact (vec_norm μ u v).trans (ENNReal.ofReal_le_ofReal hu)
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ((‖z‖+ε)*‖p‖)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (‖z‖*‖p‖))) := by
    simpa using ((show Continuous (fun ε : ℝ => ENNReal.ofReal ((‖z‖+ε)*‖p‖)) by
      exact ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun t : ℝ => (‖z‖+t)*‖p‖))).continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono hh)
end OMA.S_arxiv_2507_05243.Reg

namespace OMA.S_arxiv_2507_05243.Reg
open MeasureTheory Measure Filter Topology Combine
open scoped ComplexInnerProductSpace ENNReal ComplexConjugate
variable {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul H]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ν : Measure H) [ν.IsMulLeftInvariant]

noncomputable def W (g : H) : Lp F 2 ν →L[ℂ] Lp F 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left ν g⁻¹)).toContinuousLinearMap

omit [CompleteSpace F] in
lemma W_ae (g : H) (f : Lp F 2 ν) : ∀ᵐ x ∂ν, W ν g f x = f (g⁻¹*x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left ν g⁻¹)

omit [CompleteSpace F] in
lemma W_one (f : Lp F 2 ν) : W ν 1 f = f := by
  apply Lp.ext
  filter_upwards [W_ae ν 1 f] with x hx
  simpa using hx

omit [CompleteSpace F] in
lemma W_mul (g h : H) (f : Lp F 2 ν) : W ν g (W ν h f) = W ν (g*h) f := by
  apply Lp.ext
  filter_upwards [W_ae ν g (W ν h f),W_ae ν (g*h) f,
    (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae (W_ae ν h f)] with x hx hy hz
  change W ν h f (g⁻¹*x) = f (h⁻¹*(g⁻¹*x)) at hz
  rw [hx,hy,hz,mul_inv_rev,mul_assoc]

lemma W_star (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (g : H) : star (W (F:=F) ν g) = W ν g⁻¹ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  have hi : ⟪W ν g (W ν g⁻¹ x), W ν g y⟫ = ⟪W ν g⁻¹ x,y⟫ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left ν g⁻¹) : Lp F 2 ν →ₗᵢ[ℂ] Lp F 2 ν).inner_map_map (W ν g⁻¹ x) y
  rwa [W_mul,mul_inv_cancel,W_one] at hi


noncomputable def tens (b : F) : V ν →L[ℂ] Lp F 2 ν :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) b).compLpL 2 ν
omit [Group H] [MeasurableMul H] [CompleteSpace F] [ν.IsMulLeftInvariant] in
lemma tens_ae (b : F) (a : V ν) : ∀ᵐ x ∂ν, tens ν b a x = a x • b :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) b).coeFn_compLp a

omit [CompleteSpace F] in
lemma tens_inter (b : F) : inter (U ν) (W ν) (tens ν b) := by
  intro g v
  apply Lp.ext
  filter_upwards [tens_ae ν b (U ν g v),U_ae ν g v,W_ae ν g (tens ν b v),
    (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae (tens_ae ν b v)] with x hx hy hz hw
  rw [hx,hy,hz]
  exact hw.symm

omit [CompleteSpace F] in
lemma total (z : Lp F 2 ν) : z ∈ enough (linearize (U ν)) (linearize (W ν)) := by
  let K := enough (linearize (U ν)) (linearize (W (F:=F) ν))
  refine Lp.induction (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (fun a : Lp F 2 ν => a ∈ K) ?_
    (fun _ _ _ _ _ ha hb => K.add_mem ha hb) (enough_closed _ _) z
  intro c s hs hμs
  let a : V ν := indicatorConstLp 2 hs hμs.ne (1:ℂ)
  have he : (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp F 2 ν) = tens ν c a := by
    rw [Lp.simpleFunc.coe_indicatorConst]
    apply Lp.ext
    have h1 : ∀ᵐ x ∂ν, a x = s.indicator (fun _ => (1:ℂ)) x := indicatorConstLp_coeFn
    have h2 : ∀ᵐ x ∂ν, indicatorConstLp 2 hs hμs.ne c x = s.indicator (fun _ => c) x :=
      indicatorConstLp_coeFn
    filter_upwards [h1,h2,tens_ae ν c a] with x h1' h2' h3'
    rw [h3',h1',h2']
    by_cases h : x ∈ s <;> simp [Set.indicator,h]
  rw [he]
  exact of_inter (lin_inter (tens_inter ν c)) a

variable [ν.IsMulRightInvariant]
theorem vector (A : Subgroup H) [A.FiniteIndex] (hs : MeasurableSet (A : Set H))
    (ha : ∀ x ∈ A, ∀ y ∈ A, x*y = y*x) (z p : Lp F 2 ν) :
    fourierNorm ν (fun g => ⟪p,W ν g z⟫) ≤ ENNReal.ofReal (‖z‖*‖p‖) :=
  amplified ν A hs ha (W_star ν F) (total ν z) p
end OMA.S_arxiv_2507_05243.Reg
namespace OMA.S_arxiv_2507_05243

/- Finite tensors are encoded by pairs of families of vectors. The
first factor uses the regular representation. Keeping the second action
general allows the same estimates after absorption of a test function. -/
namespace Reg
open MeasureTheory Filter Topology
open scoped ComplexInnerProductSpace ENNReal ComplexConjugate

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
noncomputable def coeff (p q : V μ) (s : G) := ⟪q,U μ s p⟫
lemma import_coeff {a b : G → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∃ u v : V μ, regularCoefficient μ a b = coeff μ u v ∧
      eLpNorm a 2 μ * eLpNorm b 2 μ = ENNReal.ofReal (‖u‖*‖v‖) := by
  refine ⟨ha.toLp _,hb.star.toLp _,?_,?_⟩
  · funext g
    unfold coeff regularCoefficient
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [U_ae μ g (ha.toLp _),hb.star.coeFn_toLp,
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae ha.coeFn_toLp]
      with x h1 h2 h3
    change ha.toLp _ (g⁻¹*x) = a (g⁻¹*x) at h3
    simp only [h1,h2,h3,RCLike.inner_apply,Pi.star_apply,Complex.star_def,starRingEnd_self_apply]
  · rw [ENNReal.ofReal_mul (norm_nonneg _),Lp.norm_toLp,Lp.norm_toLp,eLpNorm_star,
      ENNReal.ofReal_toReal ha.eLpNorm_ne_top,ENNReal.ofReal_toReal hb.eLpNorm_ne_top]

lemma le_fn_mul {f : G → ℂ} (hf : fourierNorm μ f < ⊤) {r c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ x y, f = coeff μ x y → r ≤ ENNReal.ofReal (‖x‖*‖y‖) * c) :
    r ≤ fourierNorm μ f * c := by
  let D := {t : ℝ≥0∞ | ∃ x y : G → ℂ, MemLp x 2 μ ∧ MemLp y 2 μ ∧
    f = regularCoefficient μ x y ∧ t = eLpNorm x 2 μ * eLpNorm y 2 μ}
  have hn : D.Nonempty := by
    obtain ⟨t,ht,_⟩ := sInf_lt_iff.mp hf
    exact ⟨t,ht⟩
  have : Nonempty (↥D) := hn.to_subtype
  change r ≤ sInf D * c
  rw [sInf_eq_iInf',ENNReal.iInf_mul (by simp [hc])]
  refine le_iInf fun t => ?_
  obtain ⟨t,a,b,ha,hb,hf',rfl⟩ := t
  obtain ⟨x,y,h1,h2⟩ := import_coeff μ ha hb
  change r ≤ eLpNorm a 2 μ * eLpNorm b 2 μ * c
  rw [h2]
  exact h x y (hf'.trans h1)

noncomputable section
def cross (a b : G → ℂ) := fun x y => a x * b y

lemma p_triangle (D F : G → G → ℂ) :
    projectiveNorm μ (D+F) ≤ projectiveNorm μ D + projectiveNorm μ F := by
  unfold projectiveNorm
  rw [ENNReal.sInf_add]
  refine le_iInf₂ fun x hx => ?_
  rw [add_comm x,ENNReal.sInf_add]
  refine le_iInf₂ fun y hy => ?_
  obtain ⟨k,a,b,hab,he,rfl⟩ := hx
  obtain ⟨l,c,d,hcd,hf,rfl⟩ := hy
  refine sInf_le ⟨l+k,Fin.append c a,Fin.append d b,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hcd j
    · simpa using hab j
  · intro p q
    rw [Fin.sum_univ_add]
    simp [he,hf,add_comm]
  · rw [Fin.sum_univ_add]
    simp

lemma p_zero : projectiveNorm μ 0 = 0 := by
  apply nonpos_iff_eq_zero.mp
  exact sInf_le ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp,by simp⟩

lemma p_sum {I : Type*} (s : Finset I) (D : I → G → G → ℂ) :
    projectiveNorm μ (∑ i ∈ s, D i) ≤ ∑ i ∈ s, projectiveNorm μ (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (p_triangle μ _ _).trans (add_le_add le_rfl ih)

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
lemma p_cross {a b : G → ℂ} (ha : fourierNorm μ a < ⊤) (hb : fourierNorm μ b < ⊤) :
    projectiveNorm μ (cross a b) ≤ fourierNorm μ a * fourierNorm μ b :=
  sInf_le ⟨1,fun _ => a,fun _ => b,fun _ => ⟨ha,hb⟩,by simp [cross],by simp⟩

variable {I J : Type*} [Fintype I] [Fintype J]
class Aux (μ : Measure G) (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] where
  action : G → Y →L[ℂ] Y
  one : ∀ x, action 1 x = x
  cost : ∀ x y, fourierNorm μ (fun g => ⟪y,action g x⟫) ≤ ENNReal.ofReal (‖x‖*‖y‖)

instance scalarAux : Aux μ (V μ) where
  action := U μ
  one := U_one μ
  cost := vec_norm μ

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [Aux μ Y]

def auxCoeff (x y : Y) (g : G) := ⟪y,Aux.action μ g x⟫
def joint (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) : G → G → ℂ :=
  ∑ i, ∑ j, cross (coeff μ (a i) (c j)) (auxCoeff μ (b i) (d j))
lemma joint_apply (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) (x y : G) :
    joint μ a b c d x y = ∑ i, ∑ j, ⟪c j,U μ x (a i)⟫ * ⟪d j,Aux.action μ y (b i)⟫ := by
  simp [joint,Finset.sum_apply,cross,coeff,auxCoeff]

lemma p_joint (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    projectiveNorm μ (joint μ a b c d) ≤ ENNReal.ofReal
      ((∑ i, ‖a i‖*‖b i‖)*(∑ j, ‖c j‖*‖d j‖)) := by
  unfold joint
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine (p_sum μ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine (p_sum μ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h := vec_norm μ (a i) (c j)
  have k := Aux.cost (μ:=μ) (b i) (d j)
  refine (p_cross μ (h.trans_lt ENNReal.ofReal_lt_top) (k.trans_lt ENNReal.ofReal_lt_top)).trans ?_
  rw [mul_mul_mul_comm, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' h k

abbrev Bop (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E
def mass (a : I → V μ) (b : I → Y) := ∑ i, ‖a i‖*‖b i‖
def pc (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) := (projectiveNorm μ (joint μ a b c d)).toReal
def evalQ (L : Bop (V μ)) (a : I → V μ) (b : I → Y) :=
    (joint μ (L ∘ a) b a b 1 1).re
def loss (L : Bop (V μ)) (a : I → V μ) (b : I → Y) := pc μ a b a b - evalQ μ L a b

lemma j_fin (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) : projectiveNorm μ (joint μ a b c d) ≠ ⊤ :=
  (lt_of_le_of_lt (p_joint μ a b c d) ENNReal.ofReal_lt_top).ne
lemma pc_bound (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    pc μ a b c d ≤ mass μ a b * mass μ c d :=
  ENNReal.toReal_le_of_le_ofReal (by unfold mass; positivity) (p_joint μ a b c d)

lemma evalQ_apply (L : Bop (V μ)) (a : I → V μ) (b : I → Y) : evalQ μ L a b =
    (∑ i, ∑ j, ⟪a j,L (a i)⟫ * ⟪b j,b i⟫).re := by
  simp only [evalQ,joint_apply,U_one,Aux.one,Function.comp_apply]

lemma joint_eval_bound (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    ‖joint μ a b c d 1 1‖ ≤ mass μ a b * mass μ c d := by
  simp only [joint_apply,U_one,Aux.one,mass]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul,mul_mul_mul_comm ‖a i‖,mul_comm ‖a i‖,mul_comm ‖b i‖]
  exact mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)

lemma joint_push (L : Bop (V μ)) (hl : ∀ x, Commute L (U μ x))
    (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    joint μ a b (L ∘ c) d = joint μ ((star L : Bop (V μ)) ∘ a) b c d := by
  funext x y
  have h : Commute (star L) (U μ x) := by
    have he := congrArg star (hl x⁻¹).eq
    rw [star_mul,star_mul,U_star,inv_inv] at he
    exact he.symm
  have hx (u : V μ) : star L (U μ x u) = U μ x (star L u) := DFunLike.congr_fun h.eq u
  simp only [joint_apply,Function.comp_apply,← hx]
  simp only [ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

lemma joint_add (a a' : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    joint μ (a+a') b c d = joint μ a b c d + joint μ a' b c d := by
  funext x y
  simp only [joint_apply,Pi.add_apply,map_add,inner_add_right,add_mul,Finset.sum_add_distrib]
lemma joint_sub (a a' : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    joint μ (a-a') b c d = joint μ a b c d - joint μ a' b c d := by
  funext x y
  simp only [joint_apply,Pi.sub_apply,map_sub,inner_sub_right,sub_mul,Finset.sum_sub_distrib]
lemma joint_sub' (a : I → V μ) (b : I → Y) (c c' : J → V μ) (d : J → Y) :
    joint μ a b (c-c') d = joint μ a b c d - joint μ a b c' d := by
  funext x y
  simp only [joint_apply,Pi.sub_apply,inner_sub_left,sub_mul,Finset.sum_sub_distrib]

lemma pc_add (a a' : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    pc μ (a+a') b c d ≤ pc μ a b c d + pc μ a' b c d := by
  unfold pc
  rw [joint_add]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨j_fin μ _ _ _ _,j_fin μ _ _ _ _⟩)
    (p_triangle μ _ _)).trans ENNReal.toReal_add_le

lemma pc_approx (a a' : I → V μ) (b : I → Y) (c c' : J → V μ) (d : J → Y) :
    pc μ a b c d ≤ pc μ a' b c' d + mass μ (a-a') b * mass μ c d +
      mass μ a' b * mass μ (c-c') d := by
  have h : joint μ a b c d = joint μ a' b c' d + joint μ (a-a') b c d +
      joint μ a' b (c-c') d := by
    rw [joint_sub,joint_sub']; abel
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (pc_bound μ _ _ _ _)) (pc_bound μ _ _ _ _))
  unfold pc
  rw [h]
  have hl := (p_triangle μ (joint μ a' b c' d + joint μ (a-a') b c d)
    (joint μ a' b (c-c') d)).trans (add_le_add (p_triangle μ _ _) le_rfl)
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨j_fin μ _ _ _ _,j_fin μ _ _ _ _⟩,j_fin μ _ _ _ _⟩) hl).trans
    (ENNReal.toReal_add_le.trans (add_le_add ENNReal.toReal_add_le le_rfl))

lemma fn_scale (z : ℂ) {a : G → ℂ} (ha : fourierNorm μ a < ⊤) :
    fourierNorm μ (z • a) ≤ ENNReal.ofReal ‖z‖ * fourierNorm μ a := by
  rw [mul_comm]
  apply le_fn_mul μ ha ENNReal.ofReal_ne_top
  rintro x y rfl
  have he : z • coeff μ x y = coeff μ (z • x) y := by
    funext g; simp only [coeff,Pi.smul_apply,map_smul,inner_smul_right,smul_eq_mul]
  rw [he,← ENNReal.ofReal_mul (by positivity),mul_comm _ ‖z‖,← mul_assoc,← norm_smul]
  exact vec_norm μ _ _

lemma p_scale (z : ℂ) {D : G → G → ℂ} (hd : projectiveNorm μ D ≠ ⊤) :
    projectiveNorm μ (z • D) ≤ ENNReal.ofReal ‖z‖ * projectiveNorm μ D := by
  let S := {c : ℝ≥0∞ | ∃ (k : ℕ) (a b : Fin k → G → ℂ),
    (∀ i, fourierNorm μ (a i) < ⊤ ∧ fourierNorm μ (b i) < ⊤) ∧
    (∀ x y, D x y = ∑ i, a i x * b i y) ∧ c = ∑ i, fourierNorm μ (a i) * fourierNorm μ (b i)}
  have : Nonempty (↥S) := by
    obtain ⟨t,ht,_⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr hd)
    exact ⟨⟨t,ht⟩⟩
  change _ ≤ _ * sInf S
  rw [sInf_eq_iInf',ENNReal.mul_iInf (by simp)]
  refine le_iInf fun t => ?_
  obtain ⟨t,k,a,b,h,he,rfl⟩ := t
  change _ ≤ _ * ∑ i, fourierNorm μ (a i) * fourierNorm μ (b i)
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ i, fourierNorm μ (z • a i)*fourierNorm μ (b i))
    (sInf_le ⟨k,fun i => z • a i,b,?_,?_,rfl⟩) ?_
  · intro i
    exact ⟨(fn_scale μ z (h i).1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h i).1),(h i).2⟩
  · intro x y
    simp [he,Finset.mul_sum,mul_assoc]
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul' (fn_scale μ _ (h i).1) le_rfl

lemma p_scale_real (z : ℂ) {D : G → G → ℂ} (hd : projectiveNorm μ D ≠ ⊤) :
    (projectiveNorm μ (z • D)).toReal = ‖z‖ * (projectiveNorm μ D).toReal := by
  by_cases hz : z = 0
  · simp [hz,p_zero]
  have ht := p_scale μ z hd
  have hf : ENNReal.ofReal ‖z‖ * projectiveNorm μ D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd
  have he := p_scale μ z⁻¹ (ne_top_of_le_ne_top hf ht)
  rw [inv_smul_smul₀ hz] at he
  have hu := ENNReal.toReal_mono hf ht
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top hf ht)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _)] at hu hl
  rw [norm_inv,inv_mul_eq_div,le_div_iff₀ (norm_pos_iff.mpr hz),mul_comm] at hl
  exact le_antisymm hu hl

lemma joint_smul (z : ℂ) (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    joint μ (z • a) b c d = z • joint μ a b c d := by
  funext x y
  simp only [joint_apply,Pi.smul_apply,map_smul,inner_smul_right,smul_eq_mul,
    Finset.mul_sum,mul_assoc]
lemma joint_smul' (z : ℂ) (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    joint μ a b (z • c) d = conj z • joint μ a b c d := by
  funext x y
  simp only [joint_apply,Pi.smul_apply,inner_smul_left,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma loss_scale (L : Bop (V μ)) (a : I → V μ) (b : I → Y) (z : ℂ) :
    loss μ L (z • a) b = ‖z‖^2 * loss μ L a b := by
  have he : (L ∘ (z • a)) = z • (L ∘ a) := by funext i; simp
  unfold loss pc evalQ
  rw [he,joint_smul,joint_smul',joint_smul,joint_smul',smul_smul,smul_smul,
    p_scale_real μ _ (j_fin μ _ _ _ _),norm_mul,Complex.norm_conj,Complex.mul_conj,← Complex.sq_norm,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  ring

lemma joint_branch (A : Bop (V μ)) (ha : ∀ x, Commute A (U μ x))
    (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    joint μ (A ∘ a) b (A ∘ c) d = joint μ ((star A*A) ∘ a) b c d := by
  rw [joint_push μ A ha]
  rfl

lemma joint_split (A B : Bop (V μ)) (ha : ∀ x, Commute A (U μ x))
    (hb : ∀ x, Commute B (U μ x)) (r : ℂ) (he : star A*A+star B*B=r • 1)
    (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    joint μ (A ∘ a) b (A ∘ c) d + joint μ (B ∘ a) b (B ∘ c) d =
      r • joint μ a b c d := by
  rw [joint_branch μ A ha,joint_branch μ B hb,← joint_add,← joint_smul]
  congr 1
  funext i
  exact DFunLike.congr_fun he (a i)

lemma loss_split (L A B : Bop (V μ)) (ha : ∀ x, Commute A (U μ x))
    (hb : ∀ x, Commute B (U μ x)) (hL : Commute L A) (hL' : Commute L B)
    (r : ℝ) (hr : 0 ≤ r) (he : star A*A+star B*B=(r:ℂ) • 1) (a : I → V μ) (b : I → Y) :
    r * loss μ L a b ≤ loss μ L (A ∘ a) b + loss μ L (B ∘ a) b := by
  have hp := p_triangle μ (joint μ (A ∘ a) b (A ∘ a) b) (joint μ (B ∘ a) b (B ∘ a) b)
  have hq := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨j_fin μ _ _ _ _,j_fin μ _ _ _ _⟩) hp).trans
    ENNReal.toReal_add_le
  rw [joint_split μ A B ha hb _ he,p_scale_real μ _ (j_fin μ _ _ _ _),Complex.norm_of_nonneg hr] at hq
  have he' := congrArg (fun D => (D (1:G) 1 : ℂ).re) (joint_split μ A B ha hb _ he (L ∘ a) b a b)
  have he1 : A ∘ (L ∘ a) = L ∘ (A ∘ a) := funext fun i => DFunLike.congr_fun hL.eq.symm (a i)
  have he2 : B ∘ (L ∘ a) = L ∘ (B ∘ a) := funext fun i => DFunLike.congr_fun hL'.eq.symm (a i)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,he1,he2] at he'
  unfold loss pc evalQ
  linarith only [hq,he']

lemma joint_reframe (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) {K : Type*} [Fintype K]
    (u : K → V μ) (r : I → K → ℂ) (h : ∀ i, a i = ∑ k, r i k • u k) :
    joint μ a b c d = joint μ u (fun k => ∑ i, r i k • b i) c d := by
  funext x y
  simp only [joint_apply,h,map_sum,map_smul,inner_sum,inner_smul_right,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simp only [mul_left_comm,mul_assoc,mul_comm]

lemma joint_reframe' (a : I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) {K : Type*} [Fintype K]
    (u : K → V μ) (r : J → K → ℂ) (h : ∀ j, c j = ∑ k, r j k • u k) :
    joint μ a b c d = joint μ a b u (fun k => ∑ j, r j k • d j) := by
  funext x y
  simp only [joint_apply,h,sum_inner,inner_smul_left,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [mul_left_comm,mul_assoc,mul_comm]

lemma ortho_estimate (a : I → V μ) (b : I → Y) (h : Orthonormal ℂ a) :
    0 ≤ (joint μ a b a b 1 1).re ∧ pc μ a b a b ≤
      Fintype.card I * (joint μ a b a b 1 1).re := by
  classical
  have he : (joint μ a b a b 1 1).re = ∑ i, ‖b i‖^2 := by
    simp [joint_apply,U_one,Aux.one,orthonormal_iff_ite.mp h,ite_mul,inner_self_eq_norm_sq_to_K]
    simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [he]
  constructor
  · positivity
  apply (pc_bound μ a b a b).trans
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
    (fun i => ‖a i‖) (fun i => ‖b i‖)
  simpa [mass,h.1,pow_two] using h1

lemma rank_bound (a : I → V μ) (b : I → Y) (W : Submodule ℂ (V μ)) [FiniteDimensional ℂ W]
    (h : ∀ i, a i ∈ W) :
    0 ≤ (joint μ a b a b 1 1).re ∧ pc μ a b a b ≤
      Module.finrank ℂ W * (joint μ a b a b 1 1).re := by
  let e := stdOrthonormalBasis ℂ W
  let r i := e.repr ⟨a i,h i⟩
  let u j := (e j).val
  have hr (i) : a i = ∑ j, r i j • u j := by
    have he := congrArg W.subtype (e.sum_repr (⟨a i,h i⟩ : W))
    rw [map_sum] at he
    exact he.symm
  unfold pc
  rw [joint_reframe μ a b _ _ u (fun i j => r i j) hr,
    joint_reframe' μ _ _ a b u (fun i j => r i j) hr]
  have hu : Orthonormal ℂ u := e.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  simpa only [Fintype.card_fin,pc] using ortho_estimate μ u (fun j => ∑ i, r i j • b i) hu

lemma j_sum {K : Type*} [Fintype K] (a : K → I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    joint μ (∑ k, a k) b c d = ∑ k, joint μ (a k) b c d := by
  funext x y
  simp only [Finset.sum_apply,joint_apply,map_sum,inner_sum,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma pc_sum {K : Type*} [Fintype K] (a : K → I → V μ) (b : I → Y) (c : J → V μ) (d : J → Y) :
    pc μ (∑ k, a k) b c d ≤ ∑ k, pc μ (a k) b c d := by
  unfold pc
  rw [j_sum]
  have ht (k : K) (_ : k ∈ Finset.univ) := j_fin μ (a k) b c d
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr ht) (p_sum μ _ _)).trans
    (ENNReal.toReal_sum ht).le

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [InnerProductSpace ℂ Y] [Aux μ Y] in
lemma mass_pos (a : I → V μ) (b : I → Y) : 0 ≤ mass μ a b := by unfold mass; positivity

lemma loss_bound (L : Bop (V μ)) (a : I → V μ) (b : I → Y) :
    loss μ L a b ≤ (1+‖L‖)*mass μ a b ^2 := by
  have hl : mass μ (L ∘ a) b ≤ ‖L‖*mass μ a b := by
    unfold mass; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _; rw [← mul_assoc]
    exact
        mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)
  have hh := (Complex.abs_re_le_norm (joint μ (L ∘ a) b a b 1 1)).trans
    ((joint_eval_bound μ _ _ _ _).trans (mul_le_mul_of_nonneg_right hl (mass_pos μ a b)))
  unfold loss evalQ
  nlinarith only [pc_bound μ a b a b,(abs_le.mp hh).1]

lemma loss_cont (L : Bop (V μ)) (b : I → Y) : Continuous (fun a => loss μ L a b) := by
  have hc : Continuous (fun a : I → V μ => mass μ a b) := by unfold mass; fun_prop
  have hp : Continuous (fun a => pc μ a b a b) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have ht := hc.continuousAt (x:=a)
    have hs : Tendsto (fun x => mass μ (x-a) b) (𝓝 a) (𝓝 0) := by
      simpa [Function.comp_def,mass] using (hc.tendsto _).comp
        ((tendsto_id (x:=𝓝 a)).sub (tendsto_const_nhds (x:=a)))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht' := (hs.mul ht).add ((hs.const_mul (mass μ a b)))
    rw [zero_mul,mul_zero,add_zero] at ht'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) ht'
    have hn : mass μ (a-x) b = mass μ (x-a) b := by simp [mass,norm_sub_rev]
    have hk := pc_approx μ a x b a x b
    rw [hn] at hk
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [pc_approx μ x a b x a b,hk]
  unfold loss
  refine hp.sub ?_
  simp only [evalQ_apply]
  fun_prop

def pn (D : G → G → ℂ) := (projectiveNorm μ D).toReal
abbrev OK (D : G → G → ℂ) := projectiveNorm μ D ≠ ⊤
lemma OK.add {D F : G → G → ℂ} (h : OK μ D) (k : OK μ F) : OK μ (D+F) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h,k⟩) (p_triangle μ _ _)
lemma OK.smul {D : G → G → ℂ} (h : OK μ D) (z : ℂ) : OK μ (z • D) :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) (p_scale μ _ h)
lemma OK.sub {D F : G → G → ℂ} (h : OK μ D) (k : OK μ F) : OK μ (D-F) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using OK.add μ h (OK.smul μ k (-1))

lemma pn_add {D F : G → G → ℂ} (h : OK μ D) (k : OK μ F) :
    pn μ (D+F) ≤ pn μ D + pn μ F :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h,k⟩) (p_triangle μ _ _)).trans ENNReal.toReal_add_le

lemma pn_sub {D F : G → G → ℂ} (h : OK μ D) (k : OK μ F) :
    pn μ (D-F) ≤ pn μ D + pn μ F := by
  have hh := pn_add μ h (OK.smul μ k (-1))
  unfold pn at *
  rw [p_scale_real μ _ k,neg_one_smul,← sub_eq_add_neg,norm_neg,norm_one,one_mul] at hh
  exact hh
def energy (a : I → V μ) (b : I → Y) := (joint μ a b a b 1 1).re
def Cheap (m : ℝ) (a : I → V μ) (b : I → Y) :=
  pc μ a b a b ≤ m * energy μ a b

lemma polar_formula (a : I → V μ) (b c : I → Y) :
    let D := fun d : I → Y => joint μ a d a d
    (4:ℂ) • joint μ a b a c =
      (D (b+c) - D (b-c)) + Complex.I • (D (b+Complex.I • c) - D (b-Complex.I • c)) := by
  intro D
  funext x y
  simp only [D,joint_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,map_add,map_sub,map_smul,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_I,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  simp [Complex.I_sq]
  ring

lemma energy_pair (a : I → V μ) (b c : I → Y) :
    energy μ a (b+c) + energy μ a (b-c) = 2*(energy μ a b + energy μ a c) := by
  simp only [energy,joint_apply,Pi.add_apply,Pi.sub_apply,map_add,map_sub,
    inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,Complex.re_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring
lemma energy_smul (a : I → V μ) (b : I → Y) (c : ℂ) :
    energy μ a (c • b) = ‖c‖^2 * energy μ a b := by
  have hh : joint μ a (c • b) a (c • b) = (c*conj c) • joint μ a b a b := by
    funext x y
    simp only [joint_apply,Pi.smul_apply,map_smul,inner_smul_left,inner_smul_right,
      smul_eq_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  rw [energy,hh,Complex.mul_conj,← Complex.sq_norm,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,Complex.re_ofReal_mul]
  rfl

lemma cheap_pair (a : I → V μ) (b c : I → Y) {m : ℝ}
    (hc : ∀ d : I → Y, Cheap μ m a d) : pc μ a b a c ≤ m * (energy μ a b + energy μ a c) := by
  let D := fun d : I → Y => joint μ a d a d
  have h (d) : OK μ (D d) := j_fin μ _ _ _ _
  have hp := pn_add μ (OK.sub μ (h (b+c)) (h (b-c)))
    (OK.smul μ (OK.sub μ (h (b+Complex.I • c)) (h (b-Complex.I • c))) Complex.I)
  rw [← show (4:ℂ) • joint μ a b a c =
    (D (b+c) - D (b-c)) + Complex.I • (D (b+Complex.I • c) - D (b-Complex.I • c)) from
      polar_formula μ a b c] at hp
  unfold pn at hp
  rw [p_scale_real μ _ (j_fin μ _ _ _ _),p_scale_real μ _
    (OK.sub μ (h _) (h _)),Complex.norm_I,one_mul] at hp
  have hn : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [hn] at hp
  have h1 := (pn_sub μ (h (b+c)) (h (b-c))).trans (add_le_add (hc _) (hc _))
  have h2 := (pn_sub μ (h (b+Complex.I • c)) (h (b-Complex.I • c))).trans (add_le_add (hc _) (hc _))
  rw [← mul_add,energy_pair] at h1 h2
  rw [energy_smul,Complex.norm_I,one_pow,one_mul] at h2
  unfold pc
  unfold pn at h1 h2
  linarith only [h1,h2,hp]

lemma cheap_scaled (a : I → V μ) (b c : I → Y) {m : ℝ}
    (hc : ∀ d : I → Y, Cheap μ m a d) {t : ℝ} (ht : 0 < t) :
    t*pc μ a b a c ≤ m*(energy μ a b + t^2*energy μ a c) ∧
    t*pc μ a c a b ≤ m*(energy μ a b + t^2*energy μ a c) := by
  have h1 := cheap_pair μ a b ((t:ℂ) • c) hc
  have h2 := cheap_pair μ a ((t:ℂ) • c) b hc
  have e1 : joint μ a b a ((t:ℂ) • c) = (t:ℂ) • joint μ a b a c := by
    funext x y
    simp only [joint_apply,Pi.smul_apply,inner_smul_left,Complex.conj_ofReal,
      smul_eq_mul,Finset.mul_sum,mul_left_comm]
  have e2 : joint μ a ((t:ℂ) • c) a b = (t:ℂ) • joint μ a c a b := by
    funext x y
    simp only [joint_apply,Pi.smul_apply,map_smul,inner_smul_right,smul_eq_mul,Finset.mul_sum,mul_left_comm]
  unfold pc at *
  rw [e1,p_scale_real μ _ (j_fin μ _ _ _ _),energy_smul,Complex.norm_of_nonneg ht.le] at h1
  rw [e2,p_scale_real μ _ (j_fin μ _ _ _ _),energy_smul,Complex.norm_of_nonneg ht.le,add_comm] at h2
  exact ⟨h1,h2⟩

lemma cheap_compare (a : I → V μ) (b c d e : I → Y) {m t M : ℝ}
    (hc : ∀ v : I → Y, Cheap μ m a v) (hm : 0 ≤ m) (ht : 0 < t)
    (hb : energy μ a (b-d) ≤ t^2) (he : energy μ a (c-e) ≤ t^2)
    (hd : energy μ a d ≤ M) (hc' : energy μ a c ≤ M) :
    pn μ (joint μ a b a c - joint μ a d a e) ≤ 2*m*t*(1+M) := by
  have h : joint μ a b a c - joint μ a d a e =
      joint μ a (b-d) a c + joint μ a d a (c-e) := by
    funext x y
    simp only [joint_apply,Pi.sub_apply,Pi.add_apply,map_sub,inner_sub_left,inner_sub_right,
      mul_sub,Finset.sum_sub_distrib]
    abel
  rw [h]
  refine (pn_add μ (j_fin μ _ _ _ _) (j_fin μ _ _ _ _)).trans ?_
  have h1 := (cheap_scaled μ a (b-d) c hc ht).1.trans
    (mul_le_mul_of_nonneg_left (add_le_add hb (mul_le_mul_of_nonneg_left hc' (sq_nonneg t))) hm)
  have h2 := (cheap_scaled μ a (c-e) d hc ht).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add he (mul_le_mul_of_nonneg_left hd (sq_nonneg t))) hm)
  apply le_of_mul_le_mul_left _ ht
  unfold pc at h1 h2
  unfold pn
  linarith only [h1,h2]
end
end Reg
end OMA.S_arxiv_2507_05243
namespace OMA.S_arxiv_2507_05243.Reg
open MeasureTheory Measure Topology Filter Subgroup
open scoped ENNReal ComplexInnerProductSpace
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]


omit [T2Space G] in
theorem cont (f : V μ) : Continuous (fun x : G => U μ x f) := by
  let L : G → C(G,G) := fun x => ⟨fun t => x⁻¹*t, by fun_prop⟩
  have hL : Continuous L := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.inv).mul continuous_snd
  exact (continuous_const (y:=f)).compMeasurePreservingLp hL
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
open scoped NNReal
open TopologicalSpace
omit [T2Space G] [LocallyCompactSpace G] [μ.IsHaarMeasure] in
theorem ae_compacts (a : V μ) : ∃ K : ℕ → ℕ → Set G, (∀ n m, IsCompact (K n m)) ∧
    ∀ᵐ x ∂μ, a x ≠ 0 → x ∈ ⋃ n, ⋃ m, K n m := by
  let t (n : ℕ) : ℝ≥0 := 1 / ((n:ℝ≥0)+1)
  let s n := {x | t n ≤ ‖a x‖₊}
  have hs (n) : MeasurableSet (s n) :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable a).measurable.nnnorm
  have hf (n) : μ (s n) ≠ ⊤ :=
    ((Lp.memLp a).meas_ge_lt_top (by norm_num) (by norm_num)
      (show t n ≠ 0 by unfold t; positivity)).ne
  let ε (n : ℕ) := ENNReal.ofReal ((1/2:ℝ)^n)
  have he (n) : ε n ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (1/2:ℝ)^n)).ne'
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
  choose K _ hk _ hm using fun n m => (hs n).exists_isCompact_isClosed_sdiff_lt (hf n) (he m)
  have ha (n) : ∀ᵐ x ∂μ, x ∈ s n → x ∈ ⋃ m, K n m := by
    rw [ae_iff]
    exact le_bot_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun m =>
      (measure_mono (fun x hx => (show x ∈ s n \ K n m from by
        push Not at hx; exact ⟨hx.1,fun h => hx.2 (Set.mem_iUnion.mpr ⟨m,h⟩)⟩))).trans (hm n m).le))
  refine ⟨K,hk,?_⟩
  filter_upwards [ae_all_iff.mpr ha] with x hx hn
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (nnnorm_pos.mpr hn)
  exact Set.mem_iUnion.mpr ⟨n,hx n hn'.le⟩

omit [LocallyCompactSpace G] [μ.IsHaarMeasure] in
theorem weighted (a : V μ) {f : G → F} (h : Continuous f) :
    AEStronglyMeasurable (fun x => a x • f x) μ := by
  borelize F
  obtain ⟨K,hK,ha⟩ := ae_compacts μ a
  let s := ⋃ n, ⋃ m, K n m
  have hs : MeasurableSet s :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => (hK n m).measurableSet
  have hsep : IsSeparable (f '' s) := by
    simp only [s, Set.image_iUnion]
    exact IsSeparable.iUnion fun n => IsSeparable.iUnion fun m => ((hK n m).image h).isSeparable
  have hh : StronglyMeasurable (s.indicator f) := by
    refine stronglyMeasurable_iff_measurable_separable.mpr ⟨h.measurable.indicator hs,?_⟩
    apply ((Set.countable_singleton (0:F)).isSeparable.union hsep).mono
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact Set.mem_union_right _ (Set.mem_image_of_mem _ hx)
    · simp [hx]
  apply ((Lp.aestronglyMeasurable a).smul hh.aestronglyMeasurable).congr
  filter_upwards [ha] with x hx
  by_cases ha' : a x = 0
  · simp [ha']
  change a x • s.indicator f x = _
  rw [Set.indicator_of_mem (show x ∈ s from hx ha')]
lemma weighted_lp (a : V μ) {f : G → F} (hf : Continuous f)
    {M : ℝ} (hm : ∀ x, ‖f x‖ ≤ M) :
    MemLp (fun x => a x • f x) 2 μ ∧
    eLpNorm (fun x => a x • f x) 2 μ ≤ ENNReal.ofReal M * eLpNorm a 2 μ := by
  have he : ∀ᵐ x ∂μ, ‖a x • f x‖ ≤ M * ‖a x‖ :=
    Eventually.of_forall (fun x => by rw [norm_smul,mul_comm];gcongr;exact hm x)
  exact ⟨(Lp.memLp a).of_le_mul (weighted μ a hf) he,eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2⟩
omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
theorem U_isom (a : V μ) (g : G) : ‖U μ g a‖ = ‖a‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g⁻¹) :
    V μ →ₗᵢ[ℂ] V μ).norm_map a
theorem abs_mem (a b : V μ) : MemLp (fun x => a x • U μ x⁻¹ b) 2 μ :=
  (weighted_lp μ a ((cont μ b).comp continuous_inv) (M:=‖b‖) (fun x => (U_isom μ b x⁻¹).le)).1
noncomputable def absV (a b : V μ) := (abs_mem μ a b).toLp _
lemma absV_ae (a b : V μ) : ∀ᵐ x ∂μ, absV μ a b x = a x • U μ x⁻¹ b :=
  (abs_mem μ a b).coeFn_toLp
lemma abs_coeff (a b p q : V μ) (g : G) :
    ⟪absV μ b q, W μ g (absV μ a p)⟫ = ⟪b,U μ g a⟫ * ⟪q,U μ g p⟫ := by
  rw [L2.inner_def,L2.inner_def b,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [absV_ae μ b q,W_ae μ g (absV μ a p),U_ae μ g a,
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (absV_ae μ a p)]
    with x hx hy hz hw
  change absV μ a p (g⁻¹*x) = a (g⁻¹*x) • U μ (g⁻¹*x)⁻¹ p at hw
  rw [hx,hy,hz,hw,mul_inv_rev,inv_inv,← U_mul,inner_smul_left,inner_smul_right]
  have hi : ⟪U μ x⁻¹ q,U μ x⁻¹ (U μ g p)⟫ = ⟪q,U μ g p⟫ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ (x⁻¹)⁻¹) :
      V μ →ₗᵢ[ℂ] V μ).inner_map_map q (U μ g p)
  rw [hi,RCLike.inner_apply]
  ring

lemma abs_norm (a p : V μ) : ‖absV μ a p‖ = ‖a‖*‖p‖ := by
  have he := abs_coeff μ a a p p 1
  rw [W_one,U_one,U_one,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact_mod_cast he
open scoped ComplexConjugate
def VB (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  ∀ z p : Lp F 2 μ, fourierNorm μ (fun g => ⟪p,W μ g z⟫) ≤ ENNReal.ofReal (‖z‖*‖p‖)


abbrev Pair := EuclideanSpace ℂ (Fin 2)
noncomputable def pair (a b : V μ) : Lp Pair 2 μ :=
  let C := (ContinuousLinearMap.id ℂ ℂ)
  (C.smulRight (EuclideanSpace.single (0 : Fin 2) (1:ℂ))).compLpL 2 μ a +
    (C.smulRight (EuclideanSpace.single (1 : Fin 2) (1:ℂ))).compLpL 2 μ b

lemma pair_ae (a b : V μ) : ∀ᵐ x ∂μ, pair μ a b x =
    a x • EuclideanSpace.single (0 : Fin 2) (1:ℂ) +
    b x • EuclideanSpace.single (1 : Fin 2) (1:ℂ) := by
  let c (i : Fin 2) := (ContinuousLinearMap.id ℂ ℂ).smulRight
    (EuclideanSpace.single i (1:ℂ))
  filter_upwards [Lp.coeFn_add ((c 0).compLpL 2 μ a) ((c 1).compLpL 2 μ b),
    (c 0).coeFn_compLp a,(c 1).coeFn_compLp b] with x h1 h2 h3
  change ((c 0).compLpL 2 μ a + (c 1).compLpL 2 μ b) x = _
  rw [h1,Pi.add_apply]
  exact congrArg₂ (·+·) h2 h3

lemma pair_coeff (a b p q : V μ) (g : G) :
    ⟪pair μ b q,W μ g (pair μ a p)⟫ = coeff μ a b g + coeff μ p q g := by
  unfold coeff
  rw [L2.inner_def,L2.inner_def b,L2.inner_def q, ← integral_add]
  · apply integral_congr_ae
    filter_upwards [pair_ae μ b q,W_ae μ g (pair μ a p),U_ae μ g a,U_ae μ g p,
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (pair_ae μ a p)]
      with x hx hy hz hp hw
    rw [hx,hy,hz,hp]
    rw [hw]
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, RCLike.inner_apply,mul_comm]
  · exact L2.integrable_inner _ _
  · exact L2.integrable_inner _ _

lemma pair_sq (a b : V μ) : ‖pair μ a b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  have he := pair_coeff μ a a b b 1
  unfold coeff at he
  rw [W_one,U_one,U_one,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at he
  exact_mod_cast he

lemma balance (a b : V μ) : ∃ x y, coeff μ x y = coeff μ a b ∧
    ‖x‖^2 = ‖a‖ * ‖b‖ ∧ ‖y‖^2 = ‖a‖*‖b‖ := by
  by_cases ha : a = 0
  · exact ⟨0,0,by simp [ha,coeff,funext_iff]⟩
  by_cases hb : b = 0
  · exact ⟨0,0,by simp [hb,coeff,funext_iff]⟩
  let c := Real.sqrt (‖b‖/‖a‖)
  have pc : 0 < c := by unfold c; positivity
  have hs : c^2 = ‖b‖/‖a‖ := Real.sq_sqrt (by positivity)
  refine ⟨(c:ℂ) • a, (c:ℂ)⁻¹ • b,?_,?_,?_⟩
  · funext g
    simp only [coeff,map_smul,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal]
    rw [mul_inv_cancel_left₀ (by exact_mod_cast pc.ne' : (c:ℂ) ≠ 0)]
  · rw [norm_smul,Complex.norm_of_nonneg pc.le,mul_pow,hs]
    field_simp
  · rw [norm_smul,norm_inv,Complex.norm_of_nonneg pc.le,mul_pow,inv_pow,hs]
    field_simp

lemma coeff_add (hv : VB μ Pair) (a b p q : V μ) :
    fourierNorm μ (coeff μ a b + coeff μ p q) ≤
      ENNReal.ofReal (‖a‖*‖b‖) + ENNReal.ofReal (‖p‖*‖q‖) := by
  obtain ⟨x,y,hxy,hx,hy⟩ := balance μ a b
  obtain ⟨u,v,huv,hu,hh⟩ := balance μ p q
  have he : (coeff μ a b + coeff μ p q) =
      fun g => ⟪pair μ y v,W μ g (pair μ x u)⟫ := by
    funext g
    rw [Pi.add_apply,pair_coeff,hxy,huv]
  rw [he,← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (hv _ _).trans
  apply ENNReal.ofReal_le_ofReal
  have hn : ‖pair μ x u‖ = ‖pair μ y v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [pair_sq,pair_sq,hx,hy,hu,hh])
  rw [← hn,← sq,pair_sq,hx,hu]

lemma fadd (hv : VB μ Pair) (f g : G → ℂ) :
    fourierNorm μ (f+g) ≤ fourierNorm μ f + fourierNorm μ g := by
  unfold fourierNorm
  rw [ENNReal.sInf_add]
  refine le_iInf₂ fun x hx => ?_
  rw [add_comm x,ENNReal.sInf_add]
  refine le_iInf₂ fun y hy => ?_
  obtain ⟨a,b,ha,hb,rfl,rfl⟩ := hx
  obtain ⟨p,q,hp,hq,rfl,rfl⟩ := hy
  obtain ⟨u,v,h1,h2⟩ := import_coeff μ ha hb
  obtain ⟨r,s,h3,h4⟩ := import_coeff μ hp hq
  rw [h1,h2,h3,h4,add_comm (ENNReal.ofReal _)]
  exact coeff_add μ hv _ _ _ _

lemma fmul (hv : VB μ (V μ)) {f g : G → ℂ} (hf : fourierNorm μ f < ⊤)
    (hg : fourierNorm μ g < ⊤) :
    fourierNorm μ (f*g) ≤ fourierNorm μ f * fourierNorm μ g := by
  apply le_fn_mul μ hf hg.ne
  rintro a b rfl
  rw [mul_comm (ENNReal.ofReal _)]
  apply le_fn_mul μ hg ENNReal.ofReal_ne_top
  rintro p q rfl
  have he : (coeff μ a b * coeff μ p q) =
      fun x => ⟪absV μ b q,W μ x (absV μ a p)⟫ := by
    funext x
    exact (abs_coeff μ a b p q x).symm
  rw [he,← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖p‖*‖q‖)]
  apply (hv _ _).trans
  rw [abs_norm,abs_norm,show ‖a‖*‖p‖*(‖b‖*‖q‖) = ‖p‖*‖q‖*(‖a‖*‖b‖) by ring]
variable (A : Subgroup G) [A.FiniteIndex] (hs : MeasurableSet (A : Set G))
    (ha : ∀ x ∈ A, ∀ y ∈ A, x*y = y*x)
include hs ha
omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
lemma vb [μ.IsMulRightInvariant] (Y : Type*) [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] : VB μ Y :=
  vector μ A hs ha

lemma triangle [μ.IsMulRightInvariant] (f g : G → ℂ) :
    fourierNorm μ (f+g) ≤ fourierNorm μ f + fourierNorm μ g := by
  exact fadd μ (vb μ A hs ha Pair) f g
lemma product [μ.IsMulRightInvariant] {f g : G → ℂ}
    (hf : fourierNorm μ f < ⊤) (hg : fourierNorm μ g < ⊤) :
    fourierNorm μ (f*g) ≤ fourierNorm μ f * fourierNorm μ g :=
  fmul μ (vb μ A hs ha (V μ)) hf hg
end OMA.S_arxiv_2507_05243.Reg

/- For a hypothetical positive excess over a quadratic bound, reward
large correlations with finitely many commuting unitaries. Two splittings,
with phases 1 and i, force every correlation to approach modulus one on
a maximizing family. This yields approximate simultaneous eigenvectors. -/
namespace OMA.S_arxiv_2507_05243.Localize
open scoped ComplexInnerProductSpace ComplexConjugate
open Filter Topology Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E
def corr (T : Op E) (x : E) := ⟪x,T x⟫
def gain (T : Op E) (x : E) := ‖corr T x‖^2 / ‖x‖^2

lemma scale (T : Op E) (x : E) (a : ℂ) : corr T (a • x) = (‖a‖^2 : ℝ) • corr T x := by
  simp only [corr,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.mul_conj,← Complex.sq_norm,
    Complex.real_smul,Complex.ofReal_pow]
lemma gain_scale (T : Op E) (x : E) (a : ℂ) : gain T (a • x) = ‖a‖^2 * gain T x := by
  by_cases ha : a = 0
  · simp [ha,gain,corr]
  unfold gain
  rw [scale,norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_pow,mul_pow]
  rw [mul_div_assoc', sq (‖a‖^2),mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]

lemma gain_aux (a b t : ℂ) (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hab : a+b=4*t) (hnm : n+m=4) (ha : n=0 → a=0) (hb : m=0 → b=0) :
    ‖a - n • t‖^2 ≤ ‖a‖^2/n + ‖b‖^2/m - 4*‖t‖^2 := by
  have h1 : ‖a‖^2/n*n=‖a‖^2 := by
    by_cases h : n=0
    · simp [h,ha h]
    exact div_mul_cancel₀ _ h
  have h2 : ‖b‖^2/m*m=‖b‖^2 := by
    by_cases h : m=0
    · simp [h,hb h]
    exact div_mul_cancel₀ _ h
  have he : (‖a‖^2/n + ‖b‖^2/m - 4*‖t‖^2)*(n*m) = 4*‖a-n • t‖^2 := by
    rw [show (‖a‖^2/n + ‖b‖^2/m - 4*‖t‖^2)*(n*m) =
      ‖a‖^2/n*n*m + ‖b‖^2/m*m*n - 4*‖t‖^2*(n*m) by ring,h1,h2,
      show b = 4*t-a by linear_combination hab, show m = 4-n by linarith]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im, Complex.re_ofNat,Complex.im_ofNat,Complex.real_smul,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  have h0 : 0 ≤ ‖a‖^2/n + ‖b‖^2/m - 4*‖t‖^2 := by
    rcases hn.eq_or_lt with h|h
    · rw [← h,show m=4 by linarith, show b=4*t by simpa [ha h.symm] using hab]
      norm_num [norm_mul]; linarith
    rcases hm.eq_or_lt with h'|h'
    · rw [← h',show n=4 by linarith, show a=4*t by simpa [hb h'.symm] using hab]
      norm_num [norm_mul]; linarith
    exact nonneg_of_mul_nonneg_left (he.symm ▸ (by positivity : 0 ≤ 4*‖a-n • t‖^2)) (by positivity)
  linarith only [he, mul_nonneg h0 (show 0 ≤ 4-n*m by linarith only [sq_nonneg (n-m),congrArg (· ^ 2) hnm])]

def delta (T : Op E) (x : E) (c : ℂ) :=
  corr T (x+c • T x) - ‖x+c • T x‖^2 • corr T x

structure Action (U : I → Op E) : Prop where
  iso : ∀ i x y, ⟪U i x, U i y⟫ = ⟪x,y⟫
  com : ∀ i j x, U i (U j x) = U j (U i x)

variable {U : I → Op E}
theorem Action.norm (h : Action U) (i : I) (x : E) : ‖U i x‖=‖x‖ := by
  have he := h.iso i x x
  simp only [inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact_mod_cast he

theorem Action.plus (h : Action U) (i j : I) (x : E) (c : ℂ) (hc : ‖c‖=1) :
    corr (U j) (x+c • U i x) + corr (U j) (x-c • U i x) = 4*corr (U j) x := by
  have he : corr (U j) (c • U i x) = corr (U j) x := by
    rw [scale,hc,one_pow,one_smul,corr,corr,h.com j i,h.iso]
  unfold corr at he ⊢
  rw [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
    inner_add_right,inner_sub_right,he]
  ring

theorem Action.both (h : Action U) (i : I) (x : E) (hx : ‖x‖=1) :
    delta (U i) x 1 + Complex.I * delta (U i) x Complex.I =
      2*(1-(‖corr (U i) x‖^2:ℝ):ℂ) := by
  have hn (z : E) : ((‖z‖^2:ℝ) : ℂ) = ⟪z,z⟫ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have he := inner_conj_symm (U i x) x (𝕜:=ℂ)
  simp only [delta,one_smul,Complex.real_smul,hn,corr,map_add,map_smul,inner_add_left,
    inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_I,h.iso i,← he,← hn x,hx,
    Complex.sq_norm,← Complex.mul_conj]
  ring_nf
  simp [Complex.I_sq]
  ring

def bonus (U : I → Op E) (s : Finset I) (x : E) := ∑ j ∈ s, gain (U j) x

lemma Action.bound (h : Action U) (s : Finset I) (x : E) (hx : ‖x‖ = 1) :
    0 ≤ bonus U s x ∧ bonus U s x ≤ s.card := by
  constructor
  · unfold bonus gain; positivity
  · calc
      _ ≤ ∑ _j ∈ s, (1:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        have ht : ‖corr (U j) x‖ ≤ 1 := by simpa [corr,h.norm,hx] using norm_inner_le_norm x (U j x)
        rw [gain,hx,one_pow,div_one]
        exact (sq_le_one_iff₀ (norm_nonneg _)).mpr ht
      _ = _ := by simp

lemma Action.inc (h : Action U) {s : Finset I} {i : I} (hi : i ∈ s)
    {x : E} (hx : ‖x‖=1) {c : ℂ} (hc : ‖c‖=1) :
    ‖delta (U i) x c‖^2 ≤ bonus U s (x+c • U i x) + bonus U s (x-c • U i x) - 4*bonus U s x := by
  have hn : ‖x+c • U i x‖^2+‖x-c • U i x‖^2=4 := by
    rw [parallelogram_law_with_norm ℂ,norm_smul,h.norm,hc,hx]; norm_num
  let D j := gain (U j) (x+c • U i x) + gain (U j) (x-c • U i x) - 4*gain (U j) x
  have hd (j : I) : ‖corr (U j) (x+c • U i x) - ‖x+c • U i x‖^2 • corr (U j) x‖^2 ≤ D j := by
    unfold D gain
    rw [hx,one_pow,div_one]
    apply gain_aux _ _ _ _ _ (sq_nonneg _) (sq_nonneg _) (h.plus i j x c hc) hn <;>
      intro he <;> rw [norm_eq_zero.mp (sq_eq_zero_iff.mp he)] <;> simp [corr]
  refine (hd i).trans ?_
  have hl := single_le_sum (f:=D) (fun j _ => (sq_nonneg _).trans (hd j)) hi
  simpa only [D,bonus,sum_add_distrib,sum_sub_distrib,Finset.mul_sum] using hl

structure Split (U : I → Op E) (K : Submodule ℂ E) (v : E → ℝ) : Prop extends Action U where
  maps : ∀ i x, x ∈ K → U i x ∈ K
  scale : ∀ c : ℂ, ∀ x ∈ K, v (c • x) = ‖c‖^2 * v x
  bounded : ∃ C : ℝ, ∀ x ∈ K, ‖x‖ = 1 → v x ≤ C
  cut : ∀ i (c : ℂ), ‖c‖=1 → ∀ x ∈ K, 4*v x ≤ v (x+c • U i x) + v (x-c • U i x)

variable {K : Submodule ℂ E} {v : E → ℝ}

lemma norm_upper {f : E → ℝ} {B : ℝ}
    (hs : ∀ c : ℂ, ∀ x ∈ K, f (c • x) = ‖c‖^2*f x)
    (hb : ∀ x ∈ K, ‖x‖=1 → f x ≤ B) (x : E) (hx : x ∈ K) : f x ≤ B*‖x‖^2 := by
  by_cases hz : x = 0
  · simpa [hz] using (hs 0 x hx).le
  let c : ℂ := (‖x‖:ℂ)⁻¹
  have hn : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  have ht := hb _ (K.smul_mem c hx) (by rw [norm_smul,hn,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])
  rw [hs _ _ hx,hn,inv_pow,inv_mul_eq_div] at ht
  exact (div_le_iff₀ (by positivity)).mp ht

theorem Split.near (h : Split U K v) {y : E} (hy : y ∈ K) (hn : ‖y‖=1) (hp : 0 < v y)
    (s : Finset I) {ε : ℝ} (he : 0 < ε) :
    ∃ x ∈ K, ‖x‖=1 ∧ v y/2 ≤ v x ∧ ∀ i ∈ s, ∀ c : ℂ, ‖c‖ = 1 → ‖delta (U i) x c‖^2 < ε := by
  obtain ⟨a,ha,hs⟩ := exists_pos_mul_lt (show 0 < v y/4 by positivity) (s.card : ℝ)
  let f (x : E) := v x + a * bonus U s x
  let L := {r : ℝ | ∃ x ∈ K, ‖x‖=1 ∧ f x = r}
  have ly : f y ∈ L := ⟨y,hy,hn,rfl⟩
  obtain ⟨C,hC⟩ := h.bounded
  have hb : BddAbove L := by
    refine ⟨C+a*s.card,?_⟩
    rintro _ ⟨x,hx,hx',rfl⟩
    exact add_le_add (hC x hx hx') (mul_le_mul_of_nonneg_left (h.bound s x hx').2 ha.le)
  have ht (x : E) (hx : x ∈ K) : f x ≤ sSup L * ‖x‖^2 := by
    apply norm_upper _ _ x hx
    · intro c x hx
      simp only [f,h.scale c x hx,bonus,gain_scale,← Finset.mul_sum]
      ring
    · intro z hz hz'
      exact le_csSup hb ⟨z,hz,hz',rfl⟩
  have hz : 0 < min (v y/4) (a*ε/4) := by positivity
  obtain ⟨_,⟨x,hx,hx',rfl⟩,hu⟩ :=
    exists_lt_of_lt_csSup (show L.Nonempty from ⟨_,ly⟩) (sub_lt_self (sSup L) hz)
  have h1 := (sub_le_sub_left (min_le_left (v y/4) (a*ε/4)) (sSup L)).trans_lt hu
  have h2 := (sub_le_sub_left (min_le_right (v y/4) (a*ε/4)) (sSup L)).trans_lt hu
  refine ⟨x,hx,hx',?_,?_⟩
  · have hy' := le_csSup hb ly
    unfold f at hy' h1
    linarith [mul_nonneg ha.le (h.bound s y hn).1,
      mul_le_mul_of_nonneg_left (h.bound s x hx').2 ha.le]
  intro i hi c hc
  have hk := K.smul_mem c (h.maps i x hx)
  have ht' := add_le_add (ht _ (K.add_mem hx hk)) (ht _ (K.sub_mem hx hk))
  rw [← mul_add,parallelogram_law_with_norm ℂ,norm_smul,h.norm,hc,hx'] at ht'
  unfold f at ht' h2
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith [h.cut i c hc x hx, mul_le_mul_of_nonneg_left (h.inc hi hx' hc) ha.le]

theorem Split.limit (h : Split U K v) {y : E} (hy : y ∈ K) (hn : ‖y‖=1) (hp : 0 < v y) :
    ∃ l : Ultrafilter E, (∀ᶠ x in (l : Filter E), x ∈ K ∧ ‖x‖=1 ∧ v y/2 ≤ v x) ∧
    ∀ i, ∃ c : ℂ, ‖c‖=1 ∧ Tendsto (fun x => U i x - c • x) (l : Filter E) (𝓝 0) := by
  classical
  let B := Finset I × ℕ
  choose f hf hg hk hb using fun s : B =>
    h.near hy hn hp s.1 (show (0 : ℝ) < 1/(s.2+1:ℝ) by positivity)
  let l := (Ultrafilter.of (atTop : Filter B)).map f
  have hl : ∀ᶠ x in (l : Filter E), x ∈ K ∧ ‖x‖=1 ∧ v y/2 ≤ v x :=
    (show ∀ᶠ s in (Ultrafilter.of (atTop : Filter B) : Filter B),
      f s ∈ K ∧ ‖f s‖=1 ∧ v y/2 ≤ v (f s) from Eventually.of_forall fun s => ⟨hf s,hg s,hk s⟩)
  refine ⟨l,hl,fun i => ?_⟩
  have ht (a : ℂ) (ha : ‖a‖=1) :
      Tendsto (fun x => delta (U i) x a) (l : Filter E) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (show 0 < ε^2 by positivity)
    change ∀ᶠ s in (Ultrafilter.of (atTop : Filter B) : Filter B), dist (delta (U i) (f s) a) 0 < ε
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    refine eventually_atTop.mpr ⟨({i},n),fun s hs => ?_⟩
    rw [dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) he.le]
    refine (hb s i (hs.1 (mem_singleton_self _)) a ha).trans_le (le_trans ?_ hn'.le)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact hs.2)
  obtain ⟨c,_,htc⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds'
    (l.map (corr (U i))) (by
      change ∀ᶠ x in (l : Filter E), corr (U i) x ∈ Metric.closedBall (0:ℂ) 1
      filter_upwards [hl] with x hx
      rw [Metric.mem_closedBall,dist_zero_right]
      simpa [corr,h.norm,hx.2.1] using norm_inner_le_norm x (U i x))
  have ht' : Tendsto (corr (U i)) (l : Filter E) (𝓝 c) := htc
  have h1 := (ht 1 norm_one).add ((ht Complex.I Complex.norm_I).const_mul Complex.I)
  have h2 := ((tendsto_const_nhds (x:=(1:ℂ))).sub ((ht'.norm.pow 2).ofReal)).const_mul (2:ℂ)
  have he := tendsto_nhds_unique (h1.congr' (hl.mono fun x hx => h.both i x hx.2.1)) h2
  have hc : ‖c‖=1 := by
    simp only [mul_zero,add_zero] at he
    have he' := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))
    have ht'' : ‖c‖^2=1 := by exact_mod_cast he'.symm
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (ht''.trans (one_pow 2).symm)
  refine ⟨c,hc,?_⟩
  have heq (x : E) (hx : ‖x‖=1) :
      (‖U i x - c • x‖^2 : ℝ) = 2-2*(conj c * corr (U i) x).re := by
    rw [norm_sub_sq (𝕜 := ℂ),norm_smul,h.norm,hx,hc]
    rw [show RCLike.re (⟪U i x,c • x⟫) = (⟪U i x,c • x⟫).re from rfl,← Complex.conj_re (⟪U i x,c • x⟫), inner_conj_symm,inner_smul_left]
    unfold corr
    simp; ring
  have hr := (Complex.continuous_re.tendsto _).comp (ht'.const_mul (conj c))
  have ht0 : Tendsto (fun x => ‖U i x - c • x‖^2) (l : Filter E) (𝓝 0) := by
    have hm : (2:ℝ)-2*(conj c*c).re = 0 := by
      rw [mul_comm (conj c),Complex.mul_conj,← Complex.sq_norm,hc]; norm_num
    rw [← hm]
    exact ((tendsto_const_nhds.sub (hr.const_mul 2))).congr' (hl.mono fun x hx => (heq x hx.2.1).symm)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using ht0.sqrt
end
end OMA.S_arxiv_2507_05243.Localize

/- In the finite matrix model the nonzero translations form a trace
orthogonal basis of their span. Compress to a minimal projection of rank n
and apply trace orthogonality twice. The normalized commutator average
then acts as the scalar 1/n² on its range. -/
namespace OMA.S_arxiv_2507_05243.Frame
open Matrix Finset
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
abbrev M (J : Type*) := Matrix J J ℂ

def avg (R V : I → M J) (X : M J) : M J := ∑ i, R i * X * V i
def commSum (R V : I → M J) : M J := ∑ i, ∑ j, R j * R i * V j * V i

omit [DecidableEq J] in
lemma adjoint_trace (R V : I → M J) (p X : M J) :
    trace (p * avg R V X) = trace (avg V R p * X) := by
  unfold avg
  rw [Matrix.mul_sum,Matrix.sum_mul,trace_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,Matrix.trace_mul_comm _ (V i),← mul_assoc,← mul_assoc]

theorem corner_identity (R V : I → M J) (p : M J) (n m : ℂ)
    (hp : p * p = p)
    (frame₁ : ∑ i, trace (p * R i) • V i = m • p)
    (frame₂ : ∑ i, trace (avg V R p * R i) • V i = m • avg V R p)
    (central₁ : ∀ i, avg R V (R i) * p = p * avg R V (R i))
    (central₂ : ∀ i, avg R V (R i) * V i = V i * avg R V (R i))
    (corner₁ : ∀ i, n • (p * R i * p) = trace (p * R i) • p)
    (corner₂ : ∀ i, n • (p * avg R V (R i) * p) = trace (p * avg R V (R i)) • p) :
    (n^2) • (commSum R V * p) = (m^2) • p := by
  have aux (i : I) : n • (avg R V (R i) * V i * p) =
      (trace (avg V R p * R i) • V i) * p := by
    have he : p * avg R V (R i) * p = avg R V (R i) * p := by
      rw [← central₁, mul_assoc,hp]
    rw [central₂,mul_assoc,← he,← Matrix.mul_smul,corner₂,← adjoint_trace,
      Matrix.mul_smul,Matrix.smul_mul]
  have h1 : n • (commSum R V * p) = m • (avg V R p * p) := by
    calc
      _ = ∑ i, n • (avg R V (R i) * V i * p) := by
        simp only [commSum,avg,Matrix.sum_mul,Finset.smul_sum]
      _ = _ := by simp_rw [aux]; rw [← Matrix.sum_mul,frame₂,Matrix.smul_mul]
  have h2 : n • (avg V R p * p) = m • p := by
    calc
      _ = ∑ i, V i * (n • (p * R i * p)) := by
        simp only [avg,Matrix.sum_mul,Finset.smul_sum,Matrix.mul_smul,mul_assoc]
      _ = ∑ i, (trace (p * R i) • V i) * p := by
        simp only [corner₁,Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by rw [← Matrix.sum_mul,frame₁,Matrix.smul_mul,hp]
  rw [sq,sq,mul_smul,h1,smul_comm n m,h2,mul_smul]

def Proj (A : Submodule ℂ (M J)) (p : M J) := p ∈ A ∧ star p = p ∧ p*p = p
def Atom (A : Submodule ℂ (M J)) (p : M J) :=
  Proj A p ∧ p ≠ 0 ∧ ∀ q, Proj A q → p*q=q → q*p=q → q ≠ 0 → q=p

variable {A : Submodule ℂ (M J)} {p : M J}

theorem atom_herm (hp : Atom A p)
    (hm : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) {X : M J} (hx : X ∈ A)
    (hl : p * X = X) (hr : X * p = X) (hh : X.IsHermitian) : ∃ c : ℂ, X = c • p := by
  classical
  let L := Unitary.conjStarAlgAut ℂ (M J) hh.eigenvectorUnitary
  let d : J → ℂ := RCLike.ofReal ∘ hh.eigenvalues
  let F := L.toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℂ (n:=J) (α:=ℂ))
  have h : X = F d := hh.spectral_theorem
  by_cases hz : X = 0
  · exact ⟨0,by rw [hz,zero_smul]⟩
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! he
    exact hz (h.trans (by rw [show d = 0 from funext he,map_zero]))
  let t := d i
  have cut (s : Finset J) : ∃ x : J → ℂ, F x ∈ A ∧ p * F x = F x ∧ F x * p = F x ∧
      (∀ j, d j = t → x j = 1) ∧ (∀ j ∈ s, d j ≠ t → x j = 0) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨t⁻¹ • d,?_,?_,?_,?_,by simp⟩
      · rw [map_smul,← h]; exact A.smul_mem _ hx
      · rw [map_smul,← h,Matrix.mul_smul,hl]
      · rw [map_smul,← h,Matrix.smul_mul,hr]
      · intro j hj; rw [Pi.smul_apply,smul_eq_mul,hj,inv_mul_cancel₀ hi]
    | @insert k s _ ih =>
      obtain ⟨x,hx',hy,hz',ha,hb⟩ := ih
      by_cases hk : d k = t
      · exact ⟨x,hx',hy,hz',ha,fun j hj hne => hb j
          ((mem_insert.mp hj).resolve_left (fun he => hne (he.symm ▸ hk))) hne⟩
      let y := (t-d k)⁻¹ • (d*x - d k • x)
      have he : F y = (t-d k)⁻¹ • (X * F x - d k • F x) := by
        unfold y; rw [map_smul,map_sub,map_mul,map_smul,← h]
      refine ⟨y,?_,?_,?_,?_,?_⟩
      · rw [he]; exact A.smul_mem _ (A.sub_mem (hm X hx _ hx') (A.smul_mem _ hx'))
      · rw [he,Matrix.mul_smul,mul_sub,← mul_assoc,hl,Matrix.mul_smul,hy]
      · rw [he,Matrix.smul_mul,sub_mul,mul_assoc,hz',Matrix.smul_mul,hz']
      · intro j hj
        simp only [y,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,hj,ha j hj,mul_one]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hk))
      · intro j hj hn
        rcases mem_insert.mp hj with rfl|hj
        · simp [y]
        · simp [y,hb j hj hn]
  obtain ⟨x,hx',hy,hz',ha,hb⟩ := cut univ
  have casesX (j : J) : (x j = 0) ∨ (x j = 1 ∧ d j = t) :=
    if he : d j = t then Or.inr ⟨ha _ he,he⟩ else Or.inl (hb j (mem_univ _) he)
  have hp' : F x = p := by
    apply hp.2.2 _ ⟨hx',?_,?_⟩ hy hz'
    · intro he
      have hz'' : diagonal x = (0 : M J) := L.injective (by rw [map_zero]; exact he)
      have hz''' := diagonal_injective (hz''.trans (diagonal_zero.symm))
      simpa [ha i rfl] using congrFun hz''' i
    · change star (L (diagonal x)) = L (diagonal x)
      rw [← map_star]
      congr 1
      ext j k
      by_cases hj : j=k
      · subst k
        rcases casesX j with hq|⟨hq,_⟩ <;> simp [Matrix.star_apply,hq]
      · simp [Matrix.star_apply,diagonal_apply_ne _ hj,diagonal_apply_ne _ (Ne.symm hj)]
    · rw [← map_mul]
      congr 1
      funext j
      rcases casesX j with hq|⟨hq,_⟩ <;> simp [hq]
  refine ⟨t,?_⟩
  have hdx : d*x = t • x := by
    funext j
    rcases casesX j with hq|⟨hq,he⟩
    · simp [hq]
    · simp [hq,he]
  have hh' := congrArg F hdx
  rw [map_mul,map_smul,← h,hp',hr] at hh'
  exact hh'
abbrev lin (J : Type*) [Fintype J] [DecidableEq J] :=
  Matrix.toLinAlgEquiv (EuclideanSpace.basisFun J ℂ).toBasis

def size (p : M J) := Module.finrank ℂ (LinearMap.range (lin J p))

theorem trace_size (h : p*p = p) : trace p = (size p : ℂ) := by
  have hp : IsIdempotentElem (lin J p) := by
    show lin J p * lin J p = _
    rw [← map_mul,h]
  refine Eq.trans ?_ (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun J ℂ).toBasis]
  exact congrArg Matrix.trace (LinearMap.toMatrixAlgEquiv_toLinAlgEquiv _ p).symm

theorem size_pos (h : p*p = p) (hn : p ≠ 0) : 0 < size p := by
  have hp : IsIdempotentElem (lin J p) := by
    show lin J p * lin J p = _
    rw [← map_mul,h]
  by_contra! hz
  apply hn
  apply (lin J).injective
  rw [map_zero,← LinearMap.IsIdempotentElem.trace_eq_zero_iff hp,(LinearMap.IsIdempotentElem.isProj_range _ hp).trace]
  simp [show Module.finrank ℂ (LinearMap.range (lin J p)) = 0 from Nat.eq_zero_of_le_zero hz]

theorem size_le (p : M J) : size p ≤ Fintype.card J := by
  simpa [size] using Submodule.finrank_le (LinearMap.range (lin J p))

structure Closed (A : Submodule ℂ (M J)) : Prop where
  mul : ∀ X ∈ A, ∀ Y ∈ A, X*Y ∈ A
  star_mem : ∀ X ∈ A, star X ∈ A

theorem atom_corner (hp : Atom A p) (hm : Closed A) {Y : M J} (hy : Y ∈ A) :
    (size p : ℂ) • (p*Y*p) = trace (p*Y) • p := by
  obtain ⟨ha,hs,he⟩ := hp.1
  have hc (X : M J) (hx : X ∈ A) (hh : star X = X) :
      trace p • (p*X*p) = trace (p*X) • p := by
    have hk := hm.mul _ (hm.mul _ ha _ hx) _ ha
    obtain ⟨c,hc⟩ := atom_herm hp hm.mul hk (by rw [← mul_assoc,← mul_assoc,he])
      (by rw [mul_assoc,he]) (by change star (p*X*p) = _; rw [star_mul,star_mul,hh,hs,mul_assoc])
    have ht : trace (p*X) = c * trace p := by
      have ht := congrArg trace hc
      rwa [trace_mul_comm,← mul_assoc,he,trace_smul,smul_eq_mul] at ht
    rw [hc,ht,smul_smul,mul_comm]
  have hs' := hm.star_mem Y hy
  have h1 := hc (Y + star Y) (A.add_mem hy hs') (by simp [add_comm])
  have h2 := hc (Complex.I • Y + star (Complex.I • Y))
    (A.add_mem (A.smul_mem _ hy) (hm.star_mem _ (A.smul_mem _ hy))) (by simp [add_comm])
  simp only [star_smul,Complex.star_def,Complex.conj_I,neg_smul,← sub_eq_add_neg,
    mul_add,add_mul,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    trace_add,trace_sub,trace_smul,smul_eq_mul,smul_add,smul_sub,add_smul,sub_smul,
    smul_comm (trace p) Complex.I, mul_smul] at h1 h2
  rw [← trace_size he]
  rw [← smul_sub Complex.I,← smul_sub Complex.I] at h2
  have h3 := smul_right_injective _ Complex.I_ne_zero h2
  linear_combination (norm := module) (1/2 : ℂ) • h1 + (1/2 : ℂ) • h3

theorem decompose {p : M J} (hp : Proj A p) :
    ∃ k : ℕ, ∃ e : Fin k → M J, (∀ i, Atom A (e i)) ∧ ∑ i, e i = p := by
  by_cases hz : p = 0
  · exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,by simp [hz]⟩
  by_cases ha : Atom A p
  · exact ⟨1,fun _ => p,fun _ => ha,by simp⟩
  have hn : ¬∀ q, Proj A q → p*q=q → q*p=q → q ≠ 0 → q=p :=
    fun h => ha ⟨hp,hz,h⟩
  push Not at hn
  obtain ⟨q,hq,hl,hr,hne,hne'⟩ := hn
  have hd : Proj A (p-q) :=
    ⟨A.sub_mem hp.1 hq.1,by rw [star_sub,hp.2.1,hq.2.1],
      by rw [sub_mul,mul_sub,mul_sub,hp.2.2,hl,hr,hq.2.2,sub_self,sub_zero]⟩
  have hs : size p = size q + size (p-q) := by
    apply Nat.cast_injective (R:=ℂ)
    rw [Nat.cast_add,← trace_size hp.2.2,← trace_size hq.2.2,← trace_size hd.2.2,trace_sub]
    ring
  have hq' := size_pos hq.2.2 hne
  have hd' := size_pos hd.2.2 (sub_ne_zero.mpr (Ne.symm hne'))
  obtain ⟨k,e,he,he'⟩ := decompose hq
  obtain ⟨l,f,hf,hf'⟩ := decompose hd
  refine ⟨k+l,Fin.append e f,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using he j
    · simpa using hf j
  · rw [Fin.sum_univ_add]
    simp [he',hf']
termination_by size p
decreasing_by all_goals omega

def space (V : I → M J) := Submodule.span ℂ (Set.range V)
omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma generator (V : I → M J) (i : I) : V i ∈ space V :=
  Submodule.subset_span ⟨i,rfl⟩

theorem frame_exp {R V : I → M J}
    (ho : ∀ i, V i = 0 ∨ trace (V i * R i) = Fintype.card J)
    (hd : ∀ i j, j ≠ i → trace (V i * R j) = 0) {X : M J} (hx : X ∈ space V) :
    ∑ i, trace (X * R i) • V i = (Fintype.card J : ℂ) • X := by
  classical
  induction hx using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [sum_eq_single i (fun j _ hn => by rw [hd i j hn,zero_smul]) (by simp)]
    rcases ho i with h|h <;> simp [h]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [add_mul,trace_add,add_smul,sum_add_distrib,ha,hb,smul_add]
  | smul a _ _ ha =>
    simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,mul_smul,← Finset.smul_sum,ha]
    rw [smul_comm]

variable [Group I] {R V : I → M J}

structure Family (R V : I → M J) : Prop where
  unit : (1 : M J) ∈ space R
  adj : ∀ i, star (R i) = V i
  inv : ∀ i, V i ∈ space R
  prod : ∀ i j, R i * R j ∈ space R
  cyc : ∀ k i (X : M J), R k * (R i * X * V i) = R (k*i) * X * V (k*i) * R k
  orth : ∀ i, V i = 0 ∨ trace (V i * R i) = Fintype.card J
  off : ∀ i j, j ≠ i → trace (V i * R j) = 0

lemma Family.closed (f : Family R V) : Closed (space R) := by
  constructor
  · intro X hx Y hy
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i,rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem _ hy => obtain ⟨j,rfl⟩ := hy; exact f.prod _ _
      | zero => simp
      | add _ _ _ _ ha hb => rw [mul_add]; exact (space R).add_mem ha hb
      | smul a _ _ ha => rw [Matrix.mul_smul]; exact (space R).smul_mem _ ha
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_mul]; exact (space R).add_mem ha hb
    | smul a _ _ ha => rw [Matrix.smul_mul]; exact (space R).smul_mem _ ha
  · intro X hx
    induction hx using Submodule.span_induction with
    | mem _ hx => obtain ⟨i,rfl⟩ := hx; rw [f.adj]; exact f.inv i
    | zero => simp
    | add _ _ _ _ ha hb => rw [star_add]; exact (space R).add_mem ha hb
    | smul a _ _ ha => rw [star_smul]; exact (space R).smul_mem _ ha

lemma Family.expand (f : Family R V) {X : M J} (hx : X ∈ space R) :
    ∑ i, trace (X * R i) • V i = (Fintype.card J : ℂ) • X := by
  apply frame_exp f.orth f.off
  suffices ∀ Y ∈ space R, star Y ∈ space V by
    simpa only [star_star] using this (star X) (f.closed.star_mem _ hx)
  intro Y hy
  induction hy using Submodule.span_induction with
  | mem _ hy => obtain ⟨i,rfl⟩ := hy; rw [f.adj]; exact generator _ _
  | zero => simp
  | add _ _ _ _ ha hb => rw [star_add]; exact (space V).add_mem ha hb
  | smul a _ _ ha => rw [star_smul]; exact (space V).smul_mem _ ha

lemma Family.central (f : Family R V) {Y : M J} (hy : Y ∈ space R) (X : M J) :
    avg R V X * Y = Y * avg R V X := by
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨k,rfl⟩ := hy
    rw [avg,Matrix.sum_mul,Matrix.mul_sum]
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ (fun i => f.cyc k i X)
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add,add_mul,ha,hb]
  | smul a _ _ ha => rw [Matrix.mul_smul,Matrix.smul_mul,ha]

theorem Family.rank (f : Family R V) (hp : Atom (space R) p) :
    (size p : ℂ)^2 • (commSum R V * p) = (Fintype.card J : ℂ)^2 • p := by
  have h := hp.1.1
  have h' : avg V R p ∈ space R := (space R).sum_mem
    fun i _ => f.closed.mul _ (f.closed.mul _ (f.inv i) _ h) _ (generator _ _)
  refine corner_identity _ _ _ _ _ hp.1.2.2 (f.expand h) (f.expand h')
    (fun i => f.central h _) (fun i => f.central (f.inv i) _)
    (fun i => atom_corner hp f.closed (generator R i)) ?_
  intro i
  apply atom_corner hp f.closed
  exact (space R).sum_mem fun j _ => f.closed.mul _ (f.prod j i) _ (f.inv j)


section
variable {G : Type*} [Group G] {H : Subgroup G} {π : G →* I} {F : G → M J}

structure Twisted (π : G →* I) (H : Subgroup G) (F : G → M J) : Prop where
  one : F 1 = 1
  active : ∀ x ∉ H, F x = 0
  mul : ∀ x ∈ H, ∀ y, F (x*y) = F x * F y
  adj : ∀ x, F x⁻¹ = star (F x)
  ker : ∀ x, π x = 1 → x ∈ H ∧ ∃ c : ℂ, F x = c • (1 : M J)
  trace0 : ∀ x, π x ≠ 1 → trace (F x) = 0

lemma Twisted.prop (t : Twisted π H F) {x y : G} (he : π x = π y) :
    ∃ c : ℂ, F x = c • F y := by
  obtain ⟨hm,c,hc⟩ := t.ker (x*y⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have h := t.mul _ hm y
  rw [inv_mul_cancel_right,hc,Matrix.smul_mul,one_mul] at h
  exact ⟨c,h⟩

lemma Twisted.ad (t : Twisted π H F) {x y : G} (he : π x = π y) (X : M J) :
    F x * X * F x⁻¹ = F y * X * F y⁻¹ := by
  by_cases hy : y ∈ H
  · obtain ⟨c,hc⟩ := t.prop he
    have hx : x ∈ H := by
      have hm := (t.ker (x*y⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])).1
      simpa using H.mul_mem hm hy
    have hu : F y⁻¹ * F y = 1 := by rw [← t.mul _ (H.inv_mem hy),inv_mul_cancel,t.one]
    have hu' : F x * F x⁻¹ = 1 := by rw [← t.mul _ hx,mul_inv_cancel,t.one]
    have hh : F y⁻¹ = c • F x⁻¹ := by
      calc
        _ = F y⁻¹ * (F x * F x⁻¹) := by rw [hu',mul_one]
        _ = _ := by rw [← mul_assoc,hc,Matrix.mul_smul,hu,Matrix.smul_mul,one_mul]
    rw [hc,hh,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
  obtain ⟨c,hc⟩ := t.prop he
  simp [hc,t.active _ hy]

theorem Twisted.family (t : Twisted π H F) {r : I → G} (hr : ∀ i, π (r i) = i) :
    Family (fun i => F (r i)) (fun i => F (r i)⁻¹) := by
  have hm (g : G) : F g ∈ space (fun i => F (r i)) := by
    obtain ⟨c,hc⟩ := t.prop (hr (π g)).symm
    rw [hc]
    exact (space _).smul_mem c (generator (fun i => F (r i)) (π g))
  refine ⟨t.one ▸ hm 1,fun i => (t.adj _).symm,fun i => hm _,?_,?_,?_,?_⟩
  · intro i j
    by_cases hi : r i ∈ H
    · rw [← t.mul _ hi]; exact hm _
    · rw [t.active _ hi,zero_mul]; exact (space _).zero_mem
  · intro k i X
    by_cases hk : r k ∈ H
    · rw [← t.ad (x := r k * r i) (y := r (k*i)) (by simp [hr])]
      by_cases hi : r i ∈ H
      · rw [_root_.mul_inv_rev,t.mul _ hk,t.mul _ (H.inv_mem hi)]
        simp only [mul_assoc,← t.mul _ (H.inv_mem hk),inv_mul_cancel,t.one,mul_one]
      · simp [t.mul _ hk,t.active _ hi]
    · simp [t.active _ hk]
  · intro i
    by_cases hi : (r i)⁻¹ ∈ H
    · right; rw [← t.mul _ hi,inv_mul_cancel,t.one,trace_one]
    exact Or.inl (t.active _ hi)
  · intro i j hn
    by_cases hi : (r i)⁻¹ ∈ H
    · rw [← t.mul _ hi]
      exact t.trace0 _ (by rw [map_mul,map_inv,hr,hr,Ne,inv_mul_eq_one]; exact Ne.symm hn)
    simp [t.active _ hi]
end
section
open scoped ComplexInnerProductSpace ComplexConjugate
open Filter Topology
abbrev Vec (J : Type*) := EuclideanSpace ℂ J
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} {l : Filter ι} {B : ι → J → E}

def put (b : J → E) : Vec J →ₗ[ℂ] E where
  toFun v := ∑ j, v j • b j
  map_add' := by intro x y; simp [add_smul,sum_add_distrib]
  map_smul' := by intro c v; simp [Finset.smul_sum,smul_smul]

lemma put_single (b : J → E) (j : J) (a : ℂ) :
    put b (EuclideanSpace.single j a) = a • b j := by
  simp [put,PiLp.single_apply,ite_smul]

lemma put_inner {b : J → E} (hb : Orthonormal ℂ b) (u v : Vec J) :
    ⟪put b u, put b v⟫ = ⟪u,v⟫ := by
  change ⟪∑ j, u j • b j,∑ j, v j • b j⟫ = _
  rw [sum_inner,PiLp.inner_apply]
  exact sum_congr rfl fun j _ => by
    rw [inner_smul_left,hb.inner_right_fintype,RCLike.inner_apply,mul_comm]

lemma put_norm {b : J → E} (hb : Orthonormal ℂ b) (v : Vec J) : ‖put b v‖=‖v‖ := by
  have ht := put_inner hb v v
  simp only [inner_self_eq_norm_sq_to_K] at ht
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact_mod_cast ht

def Tracks (l : Filter ι) (B : ι → J → E) (f : ι → E) (v : Vec J) :=
  Tendsto (fun x => f x - put (B x) v) l (𝓝 0)
variable {f g : ι → E} {v w : Vec J}
lemma Tracks.add (h : Tracks l B f v) (k : Tracks l B g w) :
    Tracks l B (fun x => f x+g x) (v+w) := by
  unfold Tracks at *
  simpa only [map_add,add_sub_add_comm,add_zero] using h.add k

lemma Tracks.smul (h : Tracks l B f v) (c : ℂ) :
    Tracks l B (fun x => c • f x) (c • v) := by
  unfold Tracks at *
  simpa only [map_smul,smul_sub,smul_zero] using h.const_smul c

lemma Tracks.sum {X : Type*} {s : Finset X} {a : X → ι → E} {b : X → Vec J}
    (h : ∀ j ∈ s, Tracks l B (a j) (b j)) :
    Tracks l B (fun x => ∑ j ∈ s, a j x) (∑ j ∈ s, b j) := by
  unfold Tracks at *
  simpa only [map_sum,Finset.sum_sub_distrib,Finset.sum_const_zero] using tendsto_finsetSum s h

lemma Tracks.norm (h : Tracks l B f v) (ho : ∀ᶠ x in l, Orthonormal ℂ (B x)) :
    Tendsto (fun x => ‖f x‖) l (𝓝 ‖v‖) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp h)
  filter_upwards [ho] with x hx
  rw [← put_norm hx v]
  exact abs_norm_sub_norm_le _ _

lemma small_inner (f g : ι → E) (a : ℝ) (hf : Tendsto (fun x => ‖f x‖) l (𝓝 a))
    (hg : Tendsto g l (𝓝 0)) : Tendsto (fun x => ⟪f x,g x⟫) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_inner_le_norm _ _)
    (by simpa using hf.mul hg.norm)

lemma Tracks.inner (h : Tracks l B f v) (k : Tracks l B g w)
    (ho : ∀ᶠ x in l, Orthonormal ℂ (B x)) :
    Tendsto (fun x => ⟪f x,g x⟫) l (𝓝 ⟪v,w⟫) := by
  have h1 := small_inner f _ _ (h.norm ho) k
  have h2 := small_inner (fun x => put (B x) w) _ ‖w‖
    (tendsto_const_nhds.congr' (ho.mono fun x hx => (put_norm hx w).symm)) h
  have h3 := (continuous_star.tendsto _).comp h2
  have ht := (h1.add h3).add (tendsto_const_nhds (x:=⟪v,w⟫))
  rw [star_zero,zero_add,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [ho] with x hx
  simp only [Function.comp_apply,Complex.star_def,map_sub,inner_conj_symm,inner_sub_left,inner_sub_right,
    put_inner hx]
  ring

def Acts (l : Filter ι) (B : ι → J → E) (T : E →L[ℂ] E) (A : M J) :=
  ∀ v : Vec J, Tracks l B (fun x => T (put (B x) v)) (lin J A v)

variable {A C : M J} {T S : E →L[ℂ] E}

lemma Acts.apply (h : Acts l B T A) (k : Tracks l B f v) :
    Tracks l B (fun x => T (f x)) (lin J A v) := by
  have ht := (T.continuous.tendsto _).comp k
  rw [map_zero] at ht
  simpa only [Tracks,Function.comp_apply,map_sub,sub_add_sub_cancel,zero_add] using ht.add (h v)

lemma Acts.zero : Acts l B 0 0 := by
  intro v; simp [Tracks,tendsto_const_nhds]
lemma Acts.one : Acts l B 1 1 := by
  intro v; simp [Tracks,tendsto_const_nhds]
lemma Acts.mul (h : Acts l B T A) (k : Acts l B S C) : Acts l B (T*S) (A*C) := by
  intro v
  rw [map_mul]
  exact h.apply (k v)
lemma Acts.add (h : Acts l B T A) (k : Acts l B S C) : Acts l B (T+S) (A+C) := by
  intro v
  rw [map_add]
  exact (h v).add (k v)
lemma Acts.smul (h : Acts l B T A) (c : ℂ) : Acts l B (c • T) (c • A) := by
  intro v
  rw [map_smul]
  exact (h v).smul c
lemma Acts.sum {X : Type*} {s : Finset X} {a : X → (E →L[ℂ] E)} {b : X → M J}
    (h : ∀ j ∈ s, Acts l B (a j) (b j)) : Acts l B (∑ j ∈ s, a j) (∑ j ∈ s, b j) := by
  intro v
  simp only [map_sum,LinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  exact Tracks.sum fun j hj => h j hj v

lemma col (A : M J) (j : J) :
    lin J A (EuclideanSpace.single j 1) = WithLp.toLp 2 (fun i => A i j) := by
  change WithLp.toLp 2 (A *ᵥ ⇑(EuclideanSpace.single j (1:ℂ))) = _
  congr 1
  funext i
  simp [mulVec,dotProduct,PiLp.single_apply,mul_ite]

lemma Acts.basis (h : Acts l B T A) (j : J) :
    Tracks l B (fun x => T (B x j)) (WithLp.toLp 2 (fun i => A i j)) := by
  simpa only [put_single,one_smul,col] using h (EuclideanSpace.single j 1)

lemma Acts.entry (h : Acts l B T A) (ho : ∀ᶠ x in l, Orthonormal ℂ (B x)) (i j : J) :
    Tendsto (fun x => ⟪B x i,T (B x j)⟫) l (𝓝 (A i j)) := by
  have ht : Tracks l B (fun x => B x i) (EuclideanSpace.single i 1) := by simp [Tracks,put_single,tendsto_const_nhds]
  simpa [EuclideanSpace.inner_single_left] using ht.inner (h.basis j) ho

lemma Acts.ext [l.NeBot] (ho : ∀ᶠ x in l, Orthonormal ℂ (B x))
    (h : Acts l B T A) (k : Acts l B T C) : A=C := by
  ext i j
  exact tendsto_nhds_unique (h.entry ho i j) (k.entry ho i j)

lemma Acts.adj [CompleteSpace E] [l.NeBot] (ho : ∀ᶠ x in l, Orthonormal ℂ (B x))
    (h : Acts l B T A) (k : Acts l B (star T) C) : C=star A := by
  ext i j
  rw [Matrix.star_apply]
  refine tendsto_nhds_unique (k.entry ho i j) (((continuous_star.tendsto _).comp (h.entry ho j i)).congr' ?_)
  filter_upwards with x
  simp only [Function.comp_apply,Complex.star_def,inner_conj_symm,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
lemma Acts.of_basis
    (h : ∀ j, Tracks l B (fun x => T (B x j)) (WithLp.toLp 2 (fun i => A i j))) :
    Acts l B T A := by
  intro v
  have he : lin J A v = ∑ j, v j • WithLp.toLp 2 (fun i => A i j) := by
    change WithLp.toLp 2 (A *ᵥ ⇑v) = _
    apply PiLp.ext
    intro i
    simp [mulVec,dotProduct,mul_comm]
  rw [he]
  have ht : (fun x => T (put (B x) v)) = (fun x => ∑ j, v j • T (B x j)) := by
    funext x; simp [put,map_sum]
  rw [ht]
  exact Tracks.sum fun j _ => (h j).smul (v j)
lemma Tracks.congr (h : Tracks l B f v) (he : f =ᶠ[l] g) : Tracks l B g v :=
  Tendsto.congr' (he.mono fun x hx => by change f x - _ = g x - _; rw [hx]) h

lemma Tracks.op (h : Tracks l B f v) (A : E →L[ℂ] E) :
    Tracks l (fun x j => A (B x j)) (fun x => A (f x)) v := by
  have ht := (A.continuous.tendsto _).comp h
  simpa [Tracks,Function.comp_def,put,map_sum] using ht
end
end
end OMA.S_arxiv_2507_05243.Frame

/- Transfer the matrix calculation back to the regular space using
coset translates of a unit vector supported in Z. On a rank n projection
the cost of the positive coefficient is at most n times the squared norm.
Cyclic subspace projections extend the estimate to arbitrary vectors. -/
namespace OMA.S_arxiv_2507_05243.Reg
open MeasureTheory Filter Topology
open scoped ComplexInnerProductSpace
open OMA.S_arxiv_2507_05243.Frame
noncomputable section
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {ι : Type*} {l : Filter ι} {B : ι → J → V μ}

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [Aux μ Y]
def matVal (μ : Measure G) (v w : I → Vec J) (b : I → Y) :=
  (∑ i, ∑ j, ⟪w j,v i⟫ * ⟪b j,b i⟫).re

def pack (B : ι → J → V μ) (v : I → Vec J) (x : ι) := fun i => put (B x) (v i)

def Match (l : Filter ι) (B : ι → J → V μ) (a : ι → I → V μ) (v : I → Vec J) :=
  ∀ i, Tracks l B (fun x => a x i) (v i)
variable {a c : ι → I → V μ} {v w : I → Vec J}

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [Fintype I] [DecidableEq J] in
lemma match_pack (v : I → Vec J) : Match μ l B (pack μ B v) v := by
  intro i; simp [pack,Tracks,tendsto_const_nhds]
lemma Match.apply {T : Bop (V μ)} {A : M J} (h : Match μ l B a v) (ht : Acts l B T A) :
    Match μ l B (fun x => T ∘ a x) (lin J A ∘ v) := fun i => ht.apply (h i)

lemma Match.mass (h : Match μ l B a v) (ho : ∀ᶠ x in l, Orthonormal ℂ (B x)) (b : I → Y) :
    Tendsto (fun x => Reg.mass μ (a x) b) l (𝓝 (∑ i, ‖v i‖*‖b i‖)) :=
  tendsto_finsetSum _ fun i _ => ((h i).norm ho).mul_const _

lemma Match.diff (h : Match μ l B a v) (k : Match μ l B c v) (b : I → Y) :
    Tendsto (fun x => Reg.mass μ (a x-c x) b) l (𝓝 0) := by
  have ht (i) : Tendsto (fun x => ‖(a x-c x) i‖*‖b i‖) l (𝓝 0) := by
    have he := (Tendsto.sub (h i) (k i)).norm.mul_const ‖b i‖
    simpa only [sub_sub_sub_cancel_right,sub_self,norm_zero,zero_mul,Pi.sub_apply] using he
  simpa [Reg.mass] using tendsto_finsetSum (Finset.univ : Finset I) (fun i _ => ht i)

lemma Match.eval (h : Match μ l B a v) (k : Match μ l B c w)
    (ho : ∀ᶠ x in l, Orthonormal ℂ (B x)) (b : I → Y) :
    Tendsto (fun x => (joint μ (a x) b (c x) b 1 1).re) l (𝓝 (matVal μ v w b)) := by
  simp only [joint_apply,U_one,Aux.one,matVal]
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (((k j).inner (h i) ho).mul_const _))

lemma Match.upper (h : Match μ l B a v) (k : Match μ l B c w)
    (ho : ∀ᶠ x in l, Orthonormal ℂ (B x)) (b : I → Y) :
    ∃ err : ι → ℝ, Tendsto err l (𝓝 0) ∧ ∀ x, pc μ (a x) b (c x) b ≤
      pc μ (pack μ B v x) b (pack μ B w x) b + err x := by
  have hp := match_pack μ (B:=B) (l:=l) v
  have hq := match_pack μ (B:=B) (l:=l) w
  have ht := ((Match.diff μ h hp b).mul (Match.mass μ k ho b)).add
    ((Match.mass μ hp ho b).mul (Match.diff μ k hq b))
  rw [zero_mul,mul_zero,add_zero] at ht
  refine ⟨_,ht,fun x => ?_⟩
  exact (pc_approx μ _ _ _ _ _ _).trans_eq (add_assoc _ _ _)

lemma pack_rank (v : I → Vec J) (p : M J) (b : I → Y) (x : ι) (ho : Orthonormal ℂ (B x))
    {r : ℝ} (hr : size p ≤ r) :
    let w := lin J p ∘ v
    pc μ (pack μ B w x) b (pack μ B w x) b ≤ r * matVal μ w w b := by
  intro w
  let W := LinearMap.range (lin J p)
  let Y := W.map (put (B x))
  have hy (i) : pack μ B w x i ∈ Y := ⟨w i,⟨v i,rfl⟩,rfl⟩
  obtain ⟨hn,hc⟩ := rank_bound μ _ b Y hy
  have hl : (Module.finrank ℂ Y : ℝ) ≤ r := le_trans
    (Nat.cast_le.mpr (Submodule.finrank_map_le _ W)) hr
  refine (hc.trans (mul_le_mul_of_nonneg_right hl hn)).trans_eq ?_
  simp only [joint_apply,pack,U_one,Aux.one,put_inner ho,matVal]

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [Aux μ Y] in
lemma mat_sum {K : Type*} [Fintype K] (p : K → M J) (v : I → Vec J) (b : I → Y)
    (r : K → ℝ) (hp : ∀ k, star (p k)*p k = p k) {A : M J}
    (ha : A = ∑ k, (r k:ℂ) • p k) :
    matVal μ (lin J A ∘ v) v b = ∑ k, r k * matVal μ (lin J (p k) ∘ v) (lin J (p k) ∘ v) b := by
  have hd (k : K) (x y : Vec J) :
      ⟪lin J (p k) x,lin J (p k) y⟫ = ⟪x, lin J (p k) y⟫ := by
    have he : (lin J (p k)).adjoint = lin J (star (p k)) :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint _).symm
    rw [← LinearMap.adjoint_inner_right,he]
    have h : lin J (star (p k)) (lin J (p k) y) = lin J (p k) y := by
      rw [← Module.End.mul_apply,← map_mul,hp]
    rw [h]
  unfold matVal
  rw [ha]
  simp only [Function.comp_apply,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    inner_sum,inner_smul_right,Finset.sum_mul,hd,Complex.re_sum,mul_assoc,Complex.re_ofReal_mul,
    Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

variable {K : Type*} [Fintype K]

lemma pcsplit (T : K → Bop (V μ)) (ht : ∀ k g, Commute (T k) (U μ g)) (a : I → V μ) (b : I → Y) :
    let S := ∑ k, star (T k)*T k
    pc μ a b a b ≤ (∑ k, pc μ (T k ∘ a) b (T k ∘ a) b) +
      mass μ (a-S ∘ a) b * mass μ a b := by
  intro S
  have he : S ∘ a = ∑ k, ((star (T k)*T k) ∘ a) := by
    funext i
    simp [S,ContinuousLinearMap.sum_apply]
  have hl := pc_add μ (S ∘ a) (a-S ∘ a) b a b
  rw [add_sub_cancel] at hl
  refine hl.trans (add_le_add ?_ (pc_bound μ _ _ _ _))
  rw [he]
  refine (pc_sum μ _ b a b).trans ?_
  apply Finset.sum_le_sum
  intro k _
  unfold pc
  rw [joint_branch μ (T k) (ht k)]

theorem matrix_bound [l.NeBot] (ho : ∀ᶠ x in l, Orthonormal ℂ (B x)) (h : Match μ l B a v)
    (b : I → Y) (p : K → M J) (T : K → Bop (V μ))
    (hp : ∀ k, star (p k)*p k = p k) (he : ∑ k, p k = 1)
    (ht : ∀ k g, Commute (T k) (U μ g)) (htm : ∀ k, Acts l B (T k) (p k))
    (hta : ∀ k, Acts l B (star (T k)) (star (p k)))
    (r : K → ℝ) (hr : ∀ k, (size (p k) : ℝ) ≤ r k)
    {L : Bop (V μ)} (hm : Acts l B L (∑ k, (r k:ℂ) • p k))
    {δ : ℝ} (hd : ∀ᶠ x in l, δ ≤ loss μ L (a x) b) : δ ≤ 0 := by
  let S := ∑ k, star (T k)*T k
  have hs : Acts l B S 1 := by
    have ht' := Acts.sum (s:=Finset.univ) (fun k _ => (hta k).mul (htm k))
    simpa only [hp,he] using ht'
  have h' : Match μ l B (fun x => S ∘ a x) v := by
    simpa only [map_one,Function.comp_def,Module.End.one_apply] using Match.apply μ h hs
  have hz := (Match.diff μ h h' b).mul (Match.mass μ h ho b)
  rw [zero_mul] at hz
  choose e hlim herr using fun k => Match.upper μ (Match.apply μ h (htm k))
    (Match.apply μ h (htm k)) ho b
  have hm' := Match.eval μ (Match.apply μ h hm) h ho b
  let R := ∑ k, r k * matVal μ (lin J (p k) ∘ v) (lin J (p k) ∘ v) b
  rw [mat_sum μ p v b r hp rfl] at hm'
  have htend := (((tendsto_const_nhds (x:=R)).add
    (tendsto_finsetSum Finset.univ (fun k _ => hlim k))).add hz).sub hm'
  change Tendsto _ l (𝓝 (R + (∑ _k : K, (0:ℝ)) + 0 - R)) at htend
  rw [Finset.sum_const_zero,add_zero,add_zero,sub_self] at htend
  refine ge_of_tendsto htend ?_
  filter_upwards [hd,ho] with x hx hox
  apply hx.trans
  apply sub_le_sub _ le_rfl
  refine (pcsplit μ T ht (a x) b).trans (add_le_add ?_ le_rfl)
  unfold R
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (herr k x).trans (add_le_add (pack_rank μ v (p k) b x hox (hr k)) le_rfl)
end

open OMA.S_arxiv_2507_05243.Frame
noncomputable section
variable {G I : Type*} [Group G] [Group I] [Fintype I] [DecidableEq I]
  [MeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Z H : Subgroup G} {π : G →* I} {r : I → G} {l : Filter (V μ)}

structure QuotData (π : G →* I) (r : I → G) (Z H : Subgroup G) : Prop where
  ker : ∀ x, π x = 1 ↔ x ∈ Z
  rep : ∀ i, π (r i) = i
  sub : Z ≤ H
  cent : ∀ z ∈ Z, ∀ h ∈ H, z*h = h*z

def basis (r : I → G) (x : V μ) (i : I) := U μ (r i) x

omit [μ.IsMulRightInvariant] in
theorem U_pair (g : G) (x y : V μ) : ⟪U μ g x, y⟫ = ⟪x,U μ g⁻¹ y⟫ := by
  rw [← U_star,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem U_unit (g : G) (x y : V μ) : ⟪U μ g x, U μ g y⟫ = ⟪x,y⟫ := by
  rw [U_pair,U_mul,inv_mul_cancel,U_one]

omit [μ.IsMulLeftInvariant] in
theorem R_isom (g : G) (x y : V μ) : ⟪R μ g x, R μ g y⟫ = ⟪x,y⟫ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_right μ g) : V μ →ₗᵢ[ℂ] V μ).inner_map_map _ _

variable (d : QuotData π r Z H) (hs : MeasurableSet (Z : Set G))
include d
omit [Fintype I] in
theorem basis_ortho {x : V μ} (hx : x ∈ inside μ hs) (hn : ‖x‖=1) :
    Orthonormal ℂ (basis μ r x) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold basis
  split_ifs with h
  · subst j
    rw [U_unit,inner_self_eq_norm_sq_to_K,hn]; simp
  have hne : (r i)⁻¹*r j ∉ Z := by
    rw [← d.ker,map_mul,map_inv,d.rep,d.rep,inv_mul_eq_one]
    exact h
  rw [U_pair,U_mul]
  have ht := mask_pair μ hs x (U μ ((r i)⁻¹*r j) x)
  rwa [(mem_inside _ _).mp hx,disjoint μ hs hx hne,inner_zero_right] at ht

omit [Fintype I] [DecidableEq I] in
theorem R_to_U {x : V μ} (hx : x ∈ inside μ hs) {g : G} (hg : g ∈ H) :
    R μ g x = U μ g⁻¹ x := by
  apply Lp.ext
  filter_upwards [U_ae μ g⁻¹ x,R_ae μ g x,
      (measurePreserving_mul_left μ g).quasiMeasurePreserving.ae (supported μ hs hx),
      (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae (supported μ hs hx)]
    with y ha hb hc hd
  change g*y ∉ Z → x (g*y) = 0 at hc
  change y*g ∉ Z → x (y*g) = 0 at hd
  rw [ha,hb,inv_inv]
  by_cases hv : g*y ∈ Z
  · have he := d.cent _ hv g hg
    rw [mul_assoc] at he
    rw [mul_left_cancel he]
  by_cases hw : y*g ∈ Z
  · have he := d.cent _ hw g hg
    rw [← mul_assoc g] at he
    rw [mul_right_cancel he]
  rw [hc hv,hd hw]

structure Localized (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hs : MeasurableSet (Z : Set G)) (l : Filter (V μ)) : Prop where
  unit : ∀ᶠ x in l, x ∈ inside μ hs ∧ ‖x‖=1
  eigen : ∀ z ∈ Z, ∃ c : ℂ, Tendsto (fun x => R μ z x - c • x) l (𝓝 0)

theorem tracksU (t : Localized μ hs l) (g : G) :
    ∃ c : ℂ, Tracks l (basis μ r) (fun x => U μ g x) (EuclideanSpace.single (π g) c) := by
  let z := g⁻¹ * r (π g)
  have hz : z ∈ Z := by rw [← d.ker]; simp [z,d.rep]
  obtain ⟨c,hc⟩ := t.eigen z hz
  refine ⟨c,?_⟩
  have ht := ((U μ (r (π g))).continuous.tendsto _).comp hc
  rw [map_zero] at ht
  refine ht.congr' ?_
  filter_upwards [t.unit] with x hx
  simp only [Function.comp_apply,map_sub,map_smul,put_single,basis,
    R_to_U μ d hs hx.1 (d.sub hz),U_mul]
  rw [show r (π g)*z⁻¹=g by unfold z; group]

open scoped Classical in
def cutR (H : Subgroup G) (g : G) : V μ →L[ℂ] V μ := if g ∈ H then R μ g else 0

theorem cut_model (t : Localized μ hs l) (g : G) :
    ∃ A : M I, Acts l (basis μ r) (cutR μ H g) A ∧ (π g ≠ 1 → A.trace = 0) := by
  classical
  unfold cutR
  split_ifs with hg
  · choose c hc using fun j => tracksU μ d hs t (r j*g⁻¹)
    let A : M I := Matrix.of fun i j => EuclideanSpace.single (π (r j*g⁻¹)) (c j) i
    refine ⟨A,Acts.of_basis ?_,?_⟩
    · intro j
      refine (hc j).congr ?_
      filter_upwards [t.unit] with x hx
      change U μ _ x = R μ g (U μ (r j) x)
      have he : R μ g (U μ (r j) x) = U μ (r j) (R μ g x) :=
        DFunLike.congr_fun (R_comm μ g (r j)).eq x
      rw [he,R_to_U μ d hs hx.1 hg,U_mul]
    · intro hn
      apply Finset.sum_eq_zero
      intro j _
      change EuclideanSpace.single (π (r j*g⁻¹)) (c j) j = 0
      have he : π (r j*g⁻¹) ≠ j := by simp [map_mul,d.rep,hn]
      simp only [PiLp.single_apply,if_neg he,if_neg (Ne.symm he)]
  exact ⟨0,Acts.zero,by simp⟩

theorem realize [l.NeBot] (t : Localized μ hs l) :
    ∃ F : G → M I, Twisted π H F ∧ ∀ g, Acts l (basis μ r) (cutR μ H g) (F g) := by
  classical
  choose F hf ht using cut_model μ d hs t
  have ho : ∀ᶠ x in l, Orthonormal ℂ (basis μ r x) :=
    t.unit.mono (fun x hx => basis_ortho μ d hs hx.1 hx.2)
  refine ⟨F,⟨?_,?_,?_,?_,?_,ht⟩,hf⟩
  · apply Acts.ext ho (hf 1)
    have he : cutR μ H 1 = 1 := by
      simp [cutR]
      exact ContinuousLinearMap.ext (R_one μ)
    rw [he]; exact Acts.one
  · intro g hg
    apply Acts.ext ho (hf g)
    rw [show cutR μ H g = 0 by simp [cutR,hg]]
    exact Acts.zero
  · intro g hg b
    apply Acts.ext ho (hf _)
    have he : cutR μ H (g*b) = cutR μ H g * cutR μ H b := by
      by_cases hb : b ∈ H
      · simp only [cutR,hg,hb,H.mul_mem hg hb,if_true]
        exact ContinuousLinearMap.ext fun x => (R_mul μ g b x).symm
      have hc : g*b ∉ H := fun h => hb (by simpa using H.mul_mem (H.inv_mem hg) h)
      simp [cutR,hb,hc]
    rw [he]; exact (hf g).mul (hf b)
  · intro g
    apply Acts.adj ho (hf g)
    have he : star (cutR μ H g) = cutR μ H g⁻¹ := by
      by_cases hg : g ∈ H <;> simp [cutR,hg,R_star]
    rw [he]; exact hf _
  · intro z hz
    have hm := (d.ker z).mp hz
    obtain ⟨c,hc⟩ := t.eigen z hm
    refine ⟨d.sub hm,c,Acts.ext ho (hf z) (Acts.of_basis ?_)⟩
    intro j
    have ht := ((U μ (r j)).continuous.tendsto _).comp hc
    rw [map_zero] at ht
    refine ht.congr' ?_
    filter_upwards with x
    have he : R μ z (U μ (r j) x) = U μ (r j) (R μ z x) :=
      DFunLike.congr_fun (R_comm μ z (r j)).eq x
    have hj : WithLp.toLp 2 (fun i => (c • (1 : M I)) i j) =
        EuclideanSpace.single j c := by
      apply PiLp.ext
      intro i
      simp [Matrix.one_apply,PiLp.single_apply,eq_comm]
    simp only [hj,put_single,basis,cutR,d.sub hm,if_true,he,Function.comp_apply,map_sub,map_smul]

open Localize
omit d in
lemma lift_matrix {F : G → M I} (t : Twisted π H F) (hf : ∀ g, Acts l (basis μ r) (cutR μ H g) (F g))
    {p : M I} (hp : p ∈ space (fun i => F (r i))) :
    ∃ T : Bop (V μ), (∀ g, Commute T (U μ g)) ∧ Acts l (basis μ r) T p ∧
      Acts l (basis μ r) (star T) (star p) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    refine ⟨cutR μ H (r i),?_,hf _,?_⟩
    · intro g
      unfold cutR
      split
      · exact R_comm μ _ _
      exact Commute.zero_left _
    · have he : star (cutR μ H (r i)) = cutR μ H (r i)⁻¹ := by
        by_cases hi : r i ∈ H <;> simp [cutR,hi,R_star]
      rw [he,← t.adj]
      exact hf _
  | zero => exact ⟨0,fun g => Commute.zero_left _,Acts.zero,by rw [star_zero,star_zero]; exact Acts.zero⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨T,hT,hx,hx'⟩ := hx
    obtain ⟨S,hS,hy,hy'⟩ := hy
    exact ⟨T+S,fun g => (hT g).add_left (hS g),hx.add hy,by rw [star_add,star_add]; exact hx'.add hy'⟩
  | smul a _ _ hx =>
    obtain ⟨T,hT,hx,hx'⟩ := hx
    refine ⟨a • T,?_,hx.smul a,by rw [star_smul,star_smul]; exact hx'.smul _⟩
    intro g
    show _ * _ = _ * _
    rw [smul_mul_assoc,mul_smul_comm,(hT g).eq]

structure Control (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (π : G →* I) (r : I → G) (H : Subgroup G) (L : Bop (V μ)) : Prop where
  com : ∀ g ∈ H, Commute L (R μ g)
  mat : ∀ (l : Filter (V μ)) (F : G → M I), Twisted π H F →
    (∀ g, Acts l (basis μ r) (cutR μ H g) (F g)) →
    ∃ A : M I, Acts l (basis μ r) L A ∧
      ∀ p, Atom (space (fun i => F (r i))) p →
        ∃ c : ℝ, (size p:ℝ) ≤ c ∧ A * p = (c:ℂ) • p

variable {J : Type*} [Fintype J] {L : Bop (V μ)}
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [Aux μ Y]
theorem localized_bound [l.NeBot] (hc : Control μ π r H L) (t : Localized μ hs l)
    {a : V μ → J → V μ} {v : J → Vec I} (hv : Match μ l (basis μ r) a v)
    (b : J → Y) {δ : ℝ} (hd : ∀ᶠ x in l, δ ≤ loss μ L (a x) b) : δ ≤ 0 := by
  obtain ⟨F,hf,hm⟩ := realize μ d hs t
  have h := hf.family d.rep
  obtain ⟨A,hA,he⟩ := hc.mat l F hf hm
  obtain ⟨k,p,hp,h1⟩ := decompose (show Proj (space (fun i => F (r i))) 1 from
    ⟨h.unit,star_one _,one_mul _⟩)
  choose T ht hu hw using fun i => lift_matrix μ hf hm (hp i).1.1
  choose c hle hh using fun i => he (p i) (hp i)
  have hsum : A = ∑ i, (c i:ℂ) • p i := by
    simp_rw [← hh]
    rw [← Matrix.mul_sum,h1,mul_one]
  rw [hsum] at hA
  have ho : ∀ᶠ x in l, Orthonormal ℂ (basis μ r x) :=
    t.unit.mono fun x hx => basis_ortho μ d hs hx.1 hx.2
  exact matrix_bound μ ho hv b p T (fun i => by rw [(hp i).1.2.1,(hp i).1.2.2])
    h1 ht hu hw c hle hA hd

def actZ (Z : Subgroup G) (z : Z) := R μ z.val

omit [Fintype I] [DecidableEq I] in
theorem actsZ :
    Localize.Action (actZ μ Z) := by
  constructor
  · intro i; exact R_isom μ _
  · intro i j x
    unfold actZ
    rw [R_mul,R_mul,d.cent i i.property j (d.sub j.property)]
omit [Fintype I] [DecidableEq I] in
theorem staysZ (z : Z) {x : V μ} (hx : x ∈ inside μ hs) :
    actZ μ Z z x ∈ inside μ hs := by
  rw [actZ,R_to_U μ d hs hx (d.sub z.property)]
  exact (mem_inside μ hs).mpr (same μ hs hx (Z.inv_mem z.property))

lemma span_track (t : Localized μ hs l) {T : Bop (V μ)}
    (h : T ∈ Submodule.span ℂ (Set.range (U μ))) :
    ∃ v, Tracks l (basis μ r) (fun x => T x) v := by
  induction h using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨g,rfl⟩ := ht
    obtain ⟨c,ht⟩ := tracksU μ d hs t g
    exact ⟨_,ht⟩
  | zero => exact ⟨0,by simp [Tracks,tendsto_const_nhds]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨_,hv.add hw⟩
  | smul a _ _ hx =>
    obtain ⟨v,hv⟩ := hx
    exact ⟨_,hv.smul a⟩

omit d in
lemma span_comm {T : Bop (V μ)} (h : T ∈ Submodule.span ℂ (Set.range (U μ))) (g : G) :
    Commute T (R μ g) := by
  induction h using Submodule.span_induction with
  | mem _ ht => obtain ⟨s,rfl⟩ := ht; exact (R_comm μ g s).symm
  | zero => exact Commute.zero_left _
  | add _ _ _ _ hx hy => exact hx.add_left hy
  | smul a _ _ hx =>
    show _ * _ = _ * _
    rw [smul_mul_assoc,mul_smul_comm,hx.eq]
open scoped ComplexConjugate
def app (T : J → Bop (V μ)) (x : V μ) := fun i => T i x

theorem splittable (hc : Control μ π r H L)
    {T : J → Bop (V μ)} (ht : ∀ i, T i ∈ Submodule.span ℂ (Set.range (U μ))) (b : J → Y) :
    Localize.Split (actZ μ Z) (inside μ hs) (fun x => loss μ L (app μ T x) b) := by
  refine ⟨actsZ μ d,fun i x hx => staysZ μ d hs i hx,?_,?_,?_⟩
  · intro c x _
    rw [show app μ T (c • x) = c • app μ T x by funext i; simp [app]]
    exact loss_scale μ _ _ _ _
  · refine ⟨(1+‖L‖)*(∑ i, ‖T i‖*‖b i‖)^2,fun x hx hn => ?_⟩
    apply (loss_bound μ _ _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (mass_pos μ _ _)
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by simpa [hn,app] using (T i).le_opNorm x) (norm_nonneg _)
  intro z c hn x hx
  let P := c • R μ z.val
  have hp : star P * P = 1 := by
    have he : R μ z.val⁻¹ * R μ z.val = 1 := by
      apply ContinuousLinearMap.ext
      intro y
      change R μ _ (R μ _ y) = y
      rw [R_mul,inv_mul_cancel,R_one]
    unfold P
    rw [star_smul,R_star,smul_mul_assoc,mul_smul_comm,he,smul_smul,Complex.star_def,
      mul_comm (conj c),Complex.mul_conj,← Complex.sq_norm,hn,one_pow,Complex.ofReal_one,one_smul]
  have hm (A : Bop (V μ)) (h : Commute (R μ z.val) A) : Commute P A := by
    show P*A=A*P
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,h.eq]
  have hu (g) := hm _ (R_comm μ z.val g)
  have hl := (hm _ (hc.com z (d.sub z.property)).symm).symm
  have he : star (1+P)*(1+P) + star (1-P)*(1-P) = ((4:ℝ):ℂ) • (1 : Bop (V μ)) := by
    rw [star_add,star_sub,star_one,add_mul,sub_mul,one_mul,one_mul,mul_add,mul_sub,mul_one,hp]
    norm_num
    module
  have hh (i : J) : T i (c • actZ μ Z z x) = P (T i x) := by
    rw [map_smul,actZ]
    exact congrArg (c • ·) (DFunLike.congr_fun (span_comm μ (ht i) z).eq x)
  have h1 : app μ T (x+c • actZ μ Z z x) = (1+P : Bop (V μ)) ∘ app μ T x := by
    funext i; change T i _ = T i x + P (T i x); rw [map_add,hh]
  have h2 : app μ T (x-c • actZ μ Z z x) = (1-P : Bop (V μ)) ∘ app μ T x := by
    funext i; change T i _ = T i x - P (T i x); rw [map_sub,hh]
  rw [h1,h2]
  exact loss_split μ L (1+P) (1-P) (fun g => (Commute.one_left _).add_left (hu g))
    (fun g => (Commute.one_left _).sub_left (hu g)) ((Commute.one_right _).add_right hl)
    ((Commute.one_right _).sub_right hl) 4 (by norm_num) he _ _

theorem span_bound (hc : Control μ π r H L)
    {T : J → Bop (V μ)} (ht : ∀ i, T i ∈ Submodule.span ℂ (Set.range (U μ))) (b : J → Y)
    {x : V μ} (hx : x ∈ inside μ hs) : loss μ L (app μ T x) b ≤ 0 := by
  let f y := loss μ L (app μ T y) b
  have h := splittable μ d hs hc ht b
  rw [← zero_mul (‖x‖^2)]
  refine Localize.norm_upper (f:=f) h.scale ?_ x hx
  intro y hy hn
  change f y ≤ 0
  by_contra! hp
  obtain ⟨u,hu,he⟩ := h.limit hy hn hp
  let l : Filter (V μ) := u
  have hloc : Localized μ hs l := by
    refine ⟨hu.mono fun z hz => ⟨hz.1,hz.2.1⟩,fun z hz => ?_⟩
    obtain ⟨c,_,hc⟩ := he ⟨z,hz⟩
    exact ⟨c,hc⟩
  choose v hv using fun i => span_track μ d hs hloc (ht i)
  have hm : Match μ l (basis μ r) (app μ T) v := hv
  have hh := localized_bound μ d hs hc hloc hm b (δ:=f y/2) (hu.mono fun z hz => hz.2.2)
  exact (not_lt.mpr hh) (by positivity)

open Submodule
def orbit (x : V μ) := (span ℂ (Set.range (fun g => U μ g x))).topologicalClosure
theorem orbit_bound (hc : Control μ π r H L)
    {x : V μ} (hx : x ∈ inside μ hs) (a : J → V μ) (b : J → Y)
    (ha : ∀ i, a i ∈ orbit μ x) : loss μ L a b ≤ 0 := by
  let W := span ℂ (Set.range (fun g => U μ g x))
  have hl : a ∈ closure (Set.pi Set.univ (fun _ : J => (W : Set (V μ)))) := by
    rw [closure_pi_set]
    exact fun i _ => ha i
  have hh (y : V μ) (hy : y ∈ W) :
      ∃ T ∈ span ℂ (Set.range (U μ)), T x = y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g,rfl⟩ := hy
      exact ⟨U μ g,subset_span ⟨g,rfl⟩,rfl⟩
    | zero => exact ⟨0,Submodule.zero_mem _,rfl⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨T,ht,rfl⟩ := hu
      obtain ⟨S,hs,rfl⟩ := hv
      exact ⟨T+S,Submodule.add_mem _ ht hs,rfl⟩
    | smul c _ _ hu =>
      obtain ⟨T,ht,rfl⟩ := hu
      exact ⟨c • T,Submodule.smul_mem _ _ ht,rfl⟩
  refine closure_minimal (t:={a | loss μ L a b ≤ 0}) ?_
    (isClosed_le (loss_cont μ L b) continuous_const) hl
  intro z hz
  choose T ht he using fun i => hh _ (hz i (Set.mem_univ _))
  change loss μ L z b ≤ 0
  rw [show z = app μ T x from (funext he).symm]
  exact span_bound μ d hs hc ht b hx

open Combine

omit [Fintype I] [DecidableEq I] in
theorem projection {x : V μ} (hx : x ∈ inside μ hs) :
    ∃ P : Bop (V μ), star P = P ∧ P*P=P ∧ P x = x ∧
      (∀ v, P v ∈ orbit μ x) ∧ Commute P (mask μ hs) ∧
      (∀ g, Commute P (U μ g)) ∧ (∀ g ∈ H, Commute P (R μ g)) := by
  let W := orbit μ x
  have hw : IsClosed (W : Set (V μ)) := isClosed_topologicalClosure _
  have : CompleteSpace W := hw.completeSpace_coe
  have hu (g) : U μ g x ∈ W := le_topologicalClosure _ (subset_span ⟨g,rfl⟩)
  have hv (g) (v) (hv : v ∈ W) : U μ g v ∈ W :=
    span_to hw (U μ g) (fun t => by rw [U_mul]; exact hu _) _ hv
  have hr (g) (hg : g ∈ H) (v) (hv : v ∈ W) : R μ g v ∈ W := by
    refine span_to hw (R μ g) (a:=fun t => U μ t x) ?_ v hv
    intro t
    have he : R μ g (U μ t x) = U μ t (R μ g x) := DFunLike.congr_fun (R_comm μ g t).eq _
    rw [he,R_to_U μ d hs hx hg,U_mul]
    exact hu _
  have hk (v) (hv : v ∈ W) : mask μ hs v ∈ W := by
    refine span_to hw (mask μ hs) (a:=fun t => U μ t x) ?_ v hv
    intro g
    by_cases hg : g ∈ Z
    · rw [same μ hs hx hg]; exact hu _
    rw [disjoint μ hs hx hg]; exact W.zero_mem
  refine ⟨W.starProjection,starP W,?_,starProjection_eq_self_iff.mpr (by simpa [U_one] using hu 1),
    W.starProjection_apply_mem,?_,?_,?_⟩
  · exact ContinuousLinearMap.ext fun v => starProjection_eq_self_iff.mpr (W.starProjection_apply_mem v)
  · exact preserve (mask μ hs) hk (by rw [← mask_proj,starP,mask_proj]; exact hk)
  · intro g; exact preserve _ (hv g) (by rw [U_star]; exact hv _)
  · intro g hg; exact preserve _ (hr g hg) (by rw [R_star]; exact hr _ (H.inv_mem hg))

omit [DecidableEq I] [μ.IsMulRightInvariant] in
theorem vanish {a : V μ} (ha : ∀ i, mask μ hs (U μ (r i)⁻¹ a) = 0) : a = 0 := by
  have he (i : I) : ∀ᵐ y ∂μ, π y = i → a y = 0 := by
    have he' : ∀ᵐ t ∂μ, t ∈ Z → a (r i*t) = 0 := by
      filter_upwards [mask_ae μ hs (U μ (r i)⁻¹ a), U_ae μ (r i)⁻¹ a,Lp.coeFn_zero ℂ 2 μ]
        with t ht hu hz
      intro hm
      rw [ha i,hz,Set.indicator_of_mem hm,hu,inv_inv] at ht
      exact ht.symm
    filter_upwards [(measurePreserving_mul_left μ (r i)⁻¹).quasiMeasurePreserving.ae he'] with y hy
    intro hm
    have hw : (r i)⁻¹*y ∈ Z := by rw [← d.ker,map_mul,map_inv,d.rep,hm,inv_mul_cancel]
    simpa using hy hw
  apply Lp.ext
  filter_upwards [eventually_all.mpr he,Lp.coeFn_zero ℂ 2 μ] with y hy hz
  exact (hy _ rfl).trans hz.symm
include hs

theorem whole_bound (hc : Control μ π r H L)
    (hl : ∀ P : Bop (V μ), (∀ g ∈ H, Commute P (R μ g)) → Commute L P)
    (a : J → V μ) (b : J → Y) : pc μ a b a b ≤ evalQ μ L a b := by
  classical
  suffices ∀ s : Finset (J × I), ∀ a : J → V μ, (∀ j i, (j,i) ∉ s →
      mask μ hs (U μ (r i)⁻¹ (a j)) = 0) → loss μ L a b ≤ 0 from
    sub_nonpos.mp (this Finset.univ a (by simp))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    have he : a = 0 := funext fun j => vanish μ d hs (fun i => ha j i (by simp))
    rw [he]
    exact (loss_bound μ L _ _).trans (by simp [mass])
  | @insert p s hp ih =>
    intro a ha
    let x := mask μ hs (U μ (r p.2)⁻¹ (a p.1))
    have hx : x ∈ inside μ hs := (mem_inside _ _).mpr (mask_mask _ _ _)
    obtain ⟨P,hp1,hp2,hpx,ho,hk,hu,hr⟩ := projection μ d hs hx
    have h1 := orbit_bound μ d hs hc hx (P ∘ a) b (fun i => ho _)
    let Q : Bop (V μ) := 1-P
    have hq (g : G) : Commute Q (U μ g) := (Commute.one_left _).sub_left (hu g)
    have hk' : Commute Q (mask μ hs) := (Commute.one_left _).sub_left hk
    have h2 : loss μ L (Q ∘ a) b ≤ 0 := by
      apply ih
      intro j i hi
      change mask μ hs (U μ _ (Q (a j))) = 0
      rw [show U μ (r i)⁻¹ (Q (a j)) = Q (U μ (r i)⁻¹ (a j)) from
        DFunLike.congr_fun (hq _).eq.symm _,show mask μ hs (Q (U μ (r i)⁻¹ (a j))) = Q (mask μ hs (U μ (r i)⁻¹ (a j))) from
        DFunLike.congr_fun hk'.eq.symm _]
      by_cases he : (j,i) = p
      · subst p
        change Q x = 0
        simp [Q,hpx]
      rw [ha j i (by simp [he,hi]),map_zero]
    have hs' : star P * P + star Q * Q = ((1:ℝ):ℂ) • 1 := by
      unfold Q
      rw [star_sub,star_one,hp1,hp2,sub_mul,one_mul,mul_sub,mul_one,hp2,sub_self,sub_zero,
        add_sub_cancel,Complex.ofReal_one,one_smul]
    have hh := loss_split μ L P Q hu hq (hl _ hr) ((Commute.one_right _).sub_right (hl _ hr))
      1 zero_le_one hs' a b
    linarith only [h1,h2,hh]
end
end OMA.S_arxiv_2507_05243.Reg
namespace OMA.S_arxiv_2507_05243.Frame
open Filter
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} {l : Filter ι} {B : ι → J → E} {T : E →L[ℂ] E} {A : M J}

open Approx Polynomial
lemma Acts.rsmul {A : M J} (h : Acts l B T A) (c : ℝ) :
    Acts l B (c • T) (c • A) := by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  exact h.smul _

lemma Acts.pow' (h : Acts l B T A) (n : ℕ) : Acts l B (T^n) (A^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Acts.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Acts.poly (h : Acts l B T A) (P : ℝ[X]) : Acts l B (aeval T P) (aeval A P) := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add,map_add]; exact a.add b
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,
      Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact (h.pow' n).rsmul c

end
end OMA.S_arxiv_2507_05243.Frame

/- Only lifts in H contribute to the commutator sum. The normalization
still counts all pairs in G/Z. A constant polynomial gives a uniform
bound for estimating errors, and the Newton polynomials give sharp costs. -/
namespace OMA.S_arxiv_2507_05243.Reg
open OMA.S_arxiv_2507_05243.Frame Approx Polynomial Filter MeasureTheory
noncomputable section

variable {G I : Type*} [Group G] [Group I] [Fintype I] [DecidableEq I]
  [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Z H : Subgroup G} {π : G →* I} {r : I → G}

def word (H : Subgroup G) (x y : G) :=
  cutR μ H x * cutR μ H y * cutR μ H x⁻¹ * cutR μ H y⁻¹
def raw (H : Subgroup G) (r : I → G) := ∑ i, ∑ j, word μ H (r j) (r i)
def avOp (H : Subgroup G) (r : I → G) := (((Fintype.card I:ℝ)^2)⁻¹) • raw μ H r

omit [μ.IsMulLeftInvariant] in
lemma word_active (x y : G) (hx : x ∈ H) (hy : y ∈ H) :
    word μ H x y = R μ (x*y*x⁻¹*y⁻¹) := by
  simp only [word,cutR,hx,hy,H.inv_mem hx,H.inv_mem hy,if_true]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.mul_apply,R_mul,mul_assoc]

omit [μ.IsMulLeftInvariant] in
lemma word_inactive (x y : G) (h : ¬ (x ∈ H ∧ y ∈ H)) : word μ H x y = 0 := by
  by_cases hx : x ∈ H
  · simp [word,cutR,show y ∉ H from fun hy => h ⟨hx,hy⟩]
  simp [word,cutR,hx]

omit [Group I] [DecidableEq I] [μ.IsMulLeftInvariant] in
lemma avOp_commute {P : Bop (V μ)} (h : ∀ g ∈ H, Commute P (R μ g)) :
    Commute (avOp μ H r) P := by
  have ht : Commute (raw μ H r) P := by
    apply Commute.sum_left
    intro i _
    apply Commute.sum_left
    intro j _
    have hh (x : G) : Commute (cutR μ H x) P := by
      unfold cutR; split
      · exact (h x (by assumption)).symm
      exact Commute.zero_left _
    exact (((hh _).mul_left (hh _)).mul_left (hh _)).mul_left (hh _)
  show avOp μ H r * P = P * avOp μ H r
  rw [avOp,smul_mul_assoc,mul_smul_comm,ht.eq]

omit [Fintype I] [DecidableEq I] in
lemma word_same (d : QuotData π r Z H) {x y a b : G} (h1 : π x = π a) (h2 : π y = π b) :
    word μ H x y = word μ H a b := by
  have hz {x a} (h : π x = π a) : x⁻¹*a ∈ Z := by rw [← d.ker,map_mul,map_inv,h,inv_mul_cancel]
  have he {x a} (h : π x = π a) : x ∈ H → a ∈ H :=
    fun hx => by simpa using H.mul_mem hx (d.sub (hz h))
  by_cases h : x ∈ H ∧ y ∈ H
  · obtain ⟨hx,hy⟩ := h
    rw [word_active μ _ _ hx hy,word_active μ _ _ (he h1 hx) (he h2 hy)]
    have eq {x a y : G} (h : π x = π a) (hy : y ∈ H) : x*y*x⁻¹=a*y*a⁻¹ := by
      calc
        _ = x*(y*(x⁻¹*a))*a⁻¹ := by group
        _ = _ := by rw [← d.cent _ (hz h) y hy]; group
    rw [eq h1 hy]
    congr 1
    calc
      _ = a*(y*a⁻¹*y⁻¹) := by group
      _ = _ := by rw [eq h2 (H.inv_mem (he h1 hx))]; group
  rw [word_inactive μ _ _ h,word_inactive μ _ _ (fun ha =>
    h ⟨he h1.symm ha.1,he h2.symm ha.2⟩)]

theorem avOp_central (d : QuotData π r Z H) (g : G) (hg : g ∈ H) :
    Commute (avOp μ H r) (R μ g) := by
  let e := ((MulAut.conj (π g)).toEquiv : Equiv.Perm I)
  have he (i) : π (g * r i * g⁻¹) = π (r (e i)) := by
    rw [map_mul,map_mul,map_inv,d.rep,d.rep]
    rfl
  have hmem (x : G) : g*x*g⁻¹ ∈ H ↔ x ∈ H := by
    rw [H.mul_mem_cancel_right (H.inv_mem hg),H.mul_mem_cancel_left hg]
  have hw (i j : I) :
      R μ g * word μ H (r j) (r i) = word μ H (r (e j)) (r (e i)) * R μ g := by
    rw [← word_same μ d (he j) (he i)]
    by_cases h : r j ∈ H ∧ r i ∈ H
    · rw [word_active μ _ _ h.1 h.2,word_active μ _ _ ((hmem _).mpr h.1) ((hmem _).mpr h.2)]
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.mul_apply,R_mul]
      congr 2
      group
    · rw [word_inactive μ _ _ h,word_inactive μ _ _ (by simpa only [hmem] using h),mul_zero,zero_mul]
  show _ * _ = _ * _
  rw [avOp,smul_mul_assoc,mul_smul_comm]
  congr 1
  unfold raw
  simp only [Finset.mul_sum,Finset.sum_mul]
  symm
  exact Fintype.sum_equiv e _ _ (fun i => Fintype.sum_equiv e _ _ (fun j => hw i j))

theorem avOp_control (d : QuotData π r Z H) (P : ℝ[X]) (h : Fits (Fintype.card I) P) :
    Control μ π r H (aeval (avOp μ H r) P) := by
  refine ⟨fun g hg => Approx.preserve (avOp_central μ d g hg) P,?_⟩
  intro l F t ht
  let R' i := F (r i)
  let V' i := F (r i)⁻¹
  have h1 : Acts l (basis μ r) (raw μ H r) (commSum R' V') := by
    refine Acts.sum fun i _ => Acts.sum fun j _ => ?_
    exact (((ht _).mul (ht _)).mul (ht _)).mul (ht _)
  have h2 := (h1.rsmul (((Fintype.card I:ℝ)^2)⁻¹)).poly P
  refine ⟨_,h2,fun p hp => ?_⟩
  have hr := (t.family d.rep).rank hp
  have hn := size_pos hp.1.2.2 hp.2.1
  have he : (size p:ℝ)^2 • (commSum R' V' * p) = (Fintype.card I:ℝ)^2 • p := by
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ), RCLike.ofReal_pow,RCLike.ofReal_natCast]
    exact hr
  obtain ⟨c,hc,hv⟩ := atom_value (Fintype.card_pos (α:=I)) hn h (size_le p) _ _ he
  exact ⟨c,hc,hv.trans (RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _)⟩
variable (d : QuotData π r Z H) (hs : MeasurableSet (Z : Set G))
variable {J : Type*} [Fintype J] {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [Aux μ Y]
include d

open Polynomial Approx OMA.S_arxiv_2507_05243.Frame
include hs
theorem poly_estimate (P : ℝ[X]) (h : Fits (Fintype.card I) P)
    (a : J → V μ) (b : J → Y) :
    pc μ a b a b ≤ evalQ μ (aeval (avOp μ H r) P) a b :=
  whole_bound μ d hs (avOp_control μ d P h)
    (fun _ ht => Approx.preserve (avOp_commute μ ht) _) a b

theorem crude (a : J → V μ) (b : J → Y) :
    pc μ a b a b ≤ (Fintype.card I:ℝ) * (joint μ a b a b 1 1).re := by
  have he : Fits (Fintype.card I) (C (Fintype.card I:ℝ)) := by
    intro n _ hn
    rw [eval_C]
    exact_mod_cast hn
  have hp := poly_estimate μ d hs _ he a b
  rw [aeval_C,Algebra.algebraMap_eq_smul_one] at hp
  have ht : ⇑((Fintype.card I:ℝ) • (1 : Bop (V μ))) ∘ a = ((Fintype.card I:ℝ):ℂ) • a := by
    funext i
    simp only [Function.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      RCLike.real_smul_eq_coe_smul (K:=ℂ),Pi.smul_apply]
    all_goals rfl
  rwa [evalQ,ht,joint_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul] at hp
end
end OMA.S_arxiv_2507_05243.Reg
namespace OMA.S_arxiv_2507_05243.Reg
open Filter Topology MeasureTheory
open scoped ComplexInnerProductSpace ENNReal
noncomputable section
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
variable {I : Type*} [Fintype I] {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [Aux μ Y]

omit [MeasurableMul G] [μ.IsMulLeftInvariant] in
lemma p_flip (D : G → G → ℂ) : projectiveNorm μ (Function.swap D) ≤ projectiveNorm μ D := by
  unfold projectiveNorm
  refine le_sInf ?_
  rintro _ ⟨k,a,b,h,he,rfl⟩
  exact sInf_le ⟨k,b,a,fun i => (h i).symm,fun x y => by simp [Function.swap,he,mul_comm],by
    simp [mul_comm]⟩

lemma orth_energy (a : I → V μ) (b : I → Y)
    (h : ∀ i j, i ≠ j → ⟪a j,a i⟫ = 0 ∨ ⟪b j,b i⟫ = 0) :
    energy μ a b = ∑ i, ‖a i‖^2 * ‖b i‖^2 := by
  classical
  simp only [energy,joint_apply,U_one,Aux.one,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [inner_self_eq_norm_sq_to_K]
    change (((‖a i‖:ℂ)^2) * ((‖b i‖:ℂ)^2)).re = _
    simp only [← Complex.ofReal_pow]
    simp only [
      ← Complex.ofReal_mul,Complex.ofReal_re]
  · intro j _ hj
    rcases h i j (Ne.symm hj) with hh|hh <;> simp [hh]
  · simp

def Apart (a : I → V μ) := ∀ i j, i ≠ j → ∀ᵐ x ∂μ, a i x = 0 ∨ a j x = 0

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
def Over (a : I → V μ) (u : I → Lp F 2 μ) :=
  ∀ i, ∀ᵐ x ∂μ, a i x = 0 → u i x = 0

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [Fintype I] [InnerProductSpace ℂ F] in
lemma Over.sub {a : I → V μ} {v w : I → Lp F 2 μ} (hv : Over μ a v) (hw : Over μ a w) :
    Over μ a (v-w) := by
  intro i
  filter_upwards [hv i,hw i,Lp.coeFn_sub (v i) (w i)] with x hx hy hz
  intro h
  rw [Pi.sub_apply,hz,Pi.sub_apply,hx h,hy h,sub_self]

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] in
lemma disjoint_inner (u v : Lp F 2 μ) (h : ∀ᵐ x ∂μ, u x = 0 ∨ v x = 0) :
    ⟪v,u⟫ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with x hx
  rcases hx with hx|hx <;> simp [hx]

omit [Fintype I] in
lemma Apart.orth {a : I → V μ} (ha : Apart μ a) (i j) (hne : i ≠ j) :
    ⟪a j,a i⟫ = 0 := disjoint_inner μ _ _ (ha i j hne)

omit [Fintype I] in
lemma Over.orth {a : I → V μ} {v : I → Lp F 2 μ} (hv : Over μ a v)
    (ha : Apart μ a) (i j) (hne : i ≠ j) : ⟪v j,v i⟫ = 0 := by
  apply disjoint_inner
  filter_upwards [ha i j hne,hv i,hv j] with x hh hi hj
  exact hh.imp hi hj

omit [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [InnerProductSpace ℂ F] in
lemma norm_vle (v : Lp F 2 μ) (a : V μ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ t*‖a x‖) : ‖v‖ ≤ t*‖a‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.memLp a).eLpNorm_ne_top) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h 2)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht] at he
end

lemma energy_unit (a b : I → V μ) (ha : Apart μ a) (hb : ∀ i, ‖b i‖=1)
    (hn : ∑ i, ‖a i‖^2 = 1) : energy μ a b = 1 := by
  rw [orth_energy μ _ _ (fun i j h => Or.inl (Apart.orth μ ha i j h))]
  simpa [hb] using hn

lemma energy_right (a : I → V μ) (ha : Apart μ a) (hn : ∑ i, ‖a i‖^2 = 1)
    (b : I → Y) {t : ℝ} (hb : ∀ i, ‖b i‖ ≤ t) : energy μ a b ≤ t^2 := by
  rw [orth_energy μ _ _ (fun i j h => Or.inl (Apart.orth μ ha i j h))]
  calc
    _ ≤ ∑ i, ‖a i‖^2*t^2 :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2) (sq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul,hn,one_mul]

lemma energy_left {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [Aux μ (Lp F 2 μ)] (a b : I → V μ) (ha : Apart μ a) (hb : ∀ i, ‖b i‖=1)
    (hn : ∑ i, ‖a i‖^2 = 1) {u : I → Lp F 2 μ} (hu : Over μ a u)
    {t : ℝ} (ht : ∀ i, ‖u i‖ ≤ t*‖a i‖) : energy μ b u ≤ t^2 := by
  rw [orth_energy μ _ _ (fun i j h => Or.inr (Over.orth μ hu ha i j h))]
  calc
    _ ≤ ∑ i, t^2*‖a i‖^2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hb,one_pow,one_mul,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ht i) 2
    _ = _ := by rw [← Finset.mul_sum,hn,mul_one]
end
end OMA.S_arxiv_2507_05243.Reg

/- Control the two errors separately. For centrality freeze the extra
test vectors at each representative, so that the intermediate coefficient
is the same on both sides. On the diagonal use the absorption identity. -/
namespace OMA.S_arxiv_2507_05243.Reg
open MeasureTheory Measure Topology Filter Subgroup
open scoped ENNReal ComplexInnerProductSpace
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

noncomputable section
abbrev Ampl (μ : Measure G) := Lp (V μ) 2 μ

abbrev ampAux (h : VB μ (V μ)) : Aux μ (Ampl μ) where
  action := W μ
  one := W_one μ
  cost := h

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
lemma tens_coeff (a b p q : V μ) (g : G) :
    ⟪tens μ q b,W μ g (tens μ p a)⟫ = ⟪b,U μ g a⟫ * ⟪q,p⟫ := by
  rw [L2.inner_def,L2.inner_def b,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [tens_ae μ q b,W_ae μ g (tens μ p a),U_ae μ g a,
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (tens_ae μ p a)]
    with x hx hy hz hw
  change tens μ p a (g⁻¹*x) = a (g⁻¹*x) • p at hw
  rw [hx,hy,hz,hw,inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

lemma tens_norm (a p : V μ) : ‖tens μ p a‖ = ‖a‖*‖p‖ := by
  have he := tens_coeff μ a a p p 1
  rw [W_one,U_one,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact_mod_cast he

variable {I : Type*} [Fintype I]
def attach (a : I → V μ) (p : V μ) := fun i => absV μ (a i) p
def constant (a : I → V μ) (s : I → G) (p : V μ) := fun i => tens μ (U μ (s i)⁻¹ p) (a i)

omit [Fintype I] in
lemma attach_over (a : I → V μ) (p : V μ) : Over μ a (attach μ a p) := by
  intro i
  filter_upwards [absV_ae μ (a i) p] with x hx
  intro he
  simp [attach,hx,he]
omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] [Fintype I] in
lemma constant_over (a : I → V μ) (s : I → G) (p : V μ) : Over μ a (constant μ a s p) := by
  intro i
  filter_upwards [tens_ae μ (U μ (s i)⁻¹ p) (a i)] with x hx
  intro he
  simp [constant,hx,he]

def Near (a : I → V μ) (s : I → G) (p : V μ) (t : ℝ) :=
  ∀ i, ∀ᵐ x ∂μ, a i x ≠ 0 → ‖U μ x⁻¹ p - U μ (s i)⁻¹ p‖ ≤ t

lemma abs_diff (a : V μ) (p q : V μ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᵐ x ∂μ, a x ≠ 0 → ‖U μ x⁻¹ p - q‖ ≤ t) :
    ‖absV μ a p - tens μ q a‖ ≤ t*‖a‖ := by
  apply norm_vle μ _ _ _ ht
  filter_upwards [h,absV_ae μ a p,tens_ae μ q a,Lp.coeFn_sub (absV μ a p) (tens μ q a)]
    with x hx ha hb hc
  rw [hc,Pi.sub_apply,ha,hb,← smul_sub,norm_smul]
  by_cases he : a x = 0
  · simp [he]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hx he) (norm_nonneg _)

omit [Fintype I] in
lemma near_diff (a : I → V μ) (s : I → G) (p : V μ) {t : ℝ} (ht : 0 ≤ t)
    (h : Near μ a s p t) (i : I) :
    ‖(attach μ a p - constant μ a s p) i‖ ≤ t*‖a i‖ :=
  abs_diff μ (a i) p (U μ (s i)⁻¹ p) ht (h i)

section
variable [Aux μ (Ampl μ)] (hw : ∀ g, (Aux.action μ g : Bop (Ampl μ)) = W μ g)
    (a b : I → V μ) (s : I → G) (p q : V μ)
include hw

lemma swap_attach :
    Function.swap (joint μ b (attach μ a p) b (attach μ a q)) =
      fun x y => coeff μ p q x * joint μ a b a b x y := by
  funext x y
  change joint μ b _ b _ y x = _
  have hu (g : G) : (Aux.action μ g : Bop (V μ)) = U μ g := rfl
  simp only [joint_apply,hw,hu,attach,abs_coeff,coeff,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
lemma same_attach :
    joint μ a (attach μ b p) a (attach μ b q) =
      fun x y => joint μ a b a b x y * coeff μ p q y := by
  funext x y
  have hu (g : G) : (Aux.action μ g : Bop (V μ)) = U μ g := rfl
  simp only [joint_apply,hw,hu,attach,abs_coeff,coeff,Finset.sum_mul,mul_assoc]
lemma same_constant :
    Function.swap (joint μ b (constant μ a s p) b (constant μ a s q)) =
      joint μ a (constant μ b s p) a (constant μ b s q) := by
  funext x y
  unfold Function.swap
  simp only [joint_apply,hw,constant,tens_coeff]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
end

def between (f : G → ℂ) (D : G → G → ℂ) := fun x y => f x * D x y - D x y * f y

theorem central_bound [Aux μ (Ampl μ)] (hw : ∀ g, (Aux.action μ g : Bop (Ampl μ)) = W μ g)
    (a b : I → V μ) (s : I → G) {m t : ℝ} (hm : 0 ≤ m) (ht : 0 < t)
    (hc : ∀ a : I → V μ, ∀ u : I → Ampl μ, Cheap μ m a u)
    (ha : Apart μ a) (hb : ∀ i, ‖b i‖=1) (hn : ∑ i, ‖a i‖^2 = 1)
    (p q : V μ) (h1 : Near μ a s p t) (h2 : Near μ a s q t)
    (h3 : Near μ b s p t) (h4 : Near μ b s q t) :
    projectiveNorm μ (between (coeff μ p q) (joint μ a b a b)) ≤
      ENNReal.ofReal (4*m*t*(1+(‖p‖^2+‖q‖^2))) := by
  let M := ‖p‖^2+‖q‖^2
  let X := joint μ b (attach μ a p) b (attach μ a q) -
    joint μ b (constant μ a s p) b (constant μ a s q)
  let Y := joint μ a (attach μ b p) a (attach μ b q) -
    joint μ a (constant μ b s p) a (constant μ b s q)
  have hx : OK μ X := OK.sub μ (j_fin μ _ _ _ _) (j_fin μ _ _ _ _)
  have hy : OK μ Y := OK.sub μ (j_fin μ _ _ _ _) (j_fin μ _ _ _ _)
  have hx' : pn μ X ≤ 2*m*t*(1+M) := by
    refine cheap_compare μ b _ _ _ _ (hc b) hm ht ?_ ?_ ?_ ?_
    · exact energy_left μ a b ha hb hn (Over.sub μ (attach_over μ a p) (constant_over μ a s p))
        (near_diff μ a s p ht.le h1)
    · exact energy_left μ a b ha hb hn (Over.sub μ (attach_over μ a q) (constant_over μ a s q))
        (near_diff μ a s q ht.le h2)
    · exact (energy_left μ a b ha hb hn (constant_over μ a s p) (t:=‖p‖)
        (by intro i; simp [constant,tens_norm,U_isom,mul_comm])).trans
          (le_add_of_nonneg_right (sq_nonneg _))
    · exact (energy_left μ a b ha hb hn (attach_over μ a q) (t:=‖q‖)
        (by intro i; simp [attach,abs_norm,mul_comm])).trans
          (le_add_of_nonneg_left (sq_nonneg _))
  have hy' : pn μ Y ≤ 2*m*t*(1+M) := by
    refine cheap_compare μ a _ _ _ _ (hc a) hm ht ?_ ?_ ?_ ?_
    · exact energy_right μ a ha hn _ fun i => by simpa only [hb,mul_one] using near_diff μ b s p ht.le h3 i
    · exact energy_right μ a ha hn _ fun i => by simpa only [hb,mul_one] using near_diff μ b s q ht.le h4 i
    · exact (energy_right μ a ha hn _ (t:=‖p‖)
        (by intro i; simp [constant,tens_norm,U_isom,hb])).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact (energy_right μ a ha hn _ (t:=‖q‖)
        (by intro i; simp [attach,abs_norm,hb])).trans (le_add_of_nonneg_left (sq_nonneg _))
  have he : between (coeff μ p q) (joint μ a b a b) = Function.swap X - Y := by
    have e1 := swap_attach μ hw a b p q
    have e2 := same_attach μ hw a b p q
    have e3 := same_constant μ hw a b s p q
    funext x y
    have ha' := congrFun (congrFun e1 x) y
    have hb' := congrFun (congrFun e2 x) y
    have hc' := congrFun (congrFun e3 x) y
    simp only [Function.swap] at ha' hc'
    simp only [between,Function.swap,X,Y,Pi.sub_apply,ha',hb',hc']
    abel
  have hf : OK μ (Function.swap X) := ne_top_of_le_ne_top hx (p_flip μ X)
  rw [he, ENNReal.le_ofReal_iff_toReal_le (OK.sub μ hf hy) (by positivity)]
  refine (pn_sub μ hf hy).trans ?_
  have hl : pn μ (Function.swap X) ≤ pn μ X := ENNReal.toReal_mono hx (p_flip μ X)
  unfold M at hx' hy'
  linarith only [hx',hy',hl]

def diagVec (a b : I → V μ) := ∑ i, absV μ (a i) (b i)
lemma diag_coef (a b : I → V μ) (g : G) :
    ⟪diagVec μ a b,W μ g (diagVec μ a b)⟫ = joint μ a b a b g g := by
  have hu : (Aux.action μ g : Bop (V μ)) = U μ g := rfl
  simp only [diagVec,_root_.map_sum,inner_sum,sum_inner,abs_coeff,joint_apply,hu]
lemma diag_norm (a b : I → V μ) (ha : Apart μ a) (hb : ∀ i, ‖b i‖=1)
    (hn : ∑ i, ‖a i‖^2 = 1) : ‖diagVec μ a b‖ = 1 := by
  have ht := energy_unit μ _ _ ha hb hn
  rw [energy,← diag_coef,W_one,inner_self_eq_norm_sq_to_K] at ht
  change (((‖diagVec μ a b‖:ℂ)^2)).re = 1 at ht
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at ht
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (ht.trans (one_pow 2).symm)

def Fine (a b : I → V μ) (g : V μ) (t : ℝ) :=
  ∀ i, ∀ᵐ x ∂μ, a i x ≠ 0 → ‖U μ x⁻¹ (b i) - g‖ ≤ t

lemma norm_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : I → E) (h : ∀ i j, i ≠ j → ⟪u j,u i⟫ = 0) :
    ‖∑ i, u i‖^2 = ∑ i, ‖u i‖^2 := by
  classical
  have he : ⟪∑ i, u i,∑ i, u i⟫ = ∑ i, ⟪u i,u i⟫ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner,Finset.sum_eq_single i (fun j _ hj => h i j (Ne.symm hj)) (by simp)]
  simp only [inner_self_eq_norm_sq_to_K] at he
  exact_mod_cast he

lemma diag_dist (a b : I → V μ) (ha : Apart μ a)
    (hn : ∑ i, ‖a i‖^2 = 1) (g : V μ) {t : ℝ} (ht : 0 ≤ t)
    (hf : Fine μ a b g t) :
    ‖diagVec μ a b - tens μ g (∑ i, a i)‖ ≤ t := by
  let u i := absV μ (a i) (b i) - tens μ g (a i)
  have hu : Over μ a u := by
    refine Over.sub μ (v:=fun i => absV μ (a i) (b i)) (w:=fun i => tens μ g (a i)) ?_ ?_
    · intro i
      filter_upwards [absV_ae μ (a i) (b i)] with x hx
      intro hh; simp [hx,hh]
    intro i
    filter_upwards [tens_ae μ g (a i)] with x hx
    intro hh; simp [hx,hh]
  rw [diagVec,_root_.map_sum,← Finset.sum_sub_distrib]
  apply (sq_le_sq₀ (norm_nonneg _) ht).mp
  rw [norm_sum_sq u (Over.orth μ hu ha)]
  calc
    _ ≤ ∑ i, t^2*‖a i‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (abs_diff μ _ _ _ ht (hf i)) 2
    _ = _ := by rw [← Finset.mul_sum,hn,mul_one]

def Tri := ∀ f g : G → ℂ, fourierNorm μ (f+g) ≤ fourierNorm μ f + fourierNorm μ g

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
lemma w_diff (hv : VB μ (V μ)) (h : Tri μ) (a b c d : Ampl μ) :
    fourierNorm μ (fun x => ⟪b,W μ x a⟫ - ⟪d,W μ x c⟫) ≤
      ENNReal.ofReal (‖a-c‖*‖b‖+‖c‖*‖b-d‖) := by
  have he : (fun x => ⟪b,W μ x a⟫ - ⟪d,W μ x c⟫) =
      (fun x => ⟪b,W μ x (a-c)⟫) + (fun x => ⟪b-d,W μ x c⟫) := by
    funext x; simp only [Pi.add_apply,map_sub,inner_sub_left,inner_sub_right]; abel
  rw [he,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (h _ _).trans (add_le_add (hv _ _) (hv _ _))

lemma diag_fourier (hv : VB μ (V μ)) (h : Tri μ) (a b : I → V μ) (ha : Apart μ a)
    (hb : ∀ i, ‖b i‖=1) (hn : ∑ i, ‖a i‖^2 = 1)
    (g : V μ) (hg : ‖g‖=1) {t : ℝ} (ht : 0 ≤ t) (hf : Fine μ a b g t) :
    let f := ∑ i, a i
    fourierNorm μ (fun x => joint μ a b a b x x - coeff μ f f x) ≤ ENNReal.ofReal (2*t) := by
  intro f
  have he : ‖f‖=1 := by
    have he := (norm_sum_sq a (Apart.orth μ ha)).trans hn
    change ‖f‖^2 = 1 at he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)
  have he' (x : G) : ⟪tens μ g f,W μ x (tens μ g f)⟫ = coeff μ f f x := by
    rw [tens_coeff,inner_self_eq_norm_sq_to_K,hg]
    simp [coeff]
  simp only [← diag_coef,← he']
  refine (w_diff μ hv h _ _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [tens_norm,he,hg,diag_norm μ a b ha hb hn]
  change ‖diagVec μ a b - tens μ g f‖*1 + 1*1*‖diagVec μ a b - tens μ g f‖ ≤ _
  have hq : ‖diagVec μ a b - tens μ g f‖ ≤ t := diag_dist μ _ _ ha hn _ ht hf
  linarith

def Supported (a : V μ) (s : Set G) := ∀ᵐ x ∂μ, a x ≠ 0 → x ∈ s
def Cs : Submodule ℂ (V μ) where
  carrier := {a | ∃ s, IsCompact s ∧ Supported μ a s}
  zero_mem' := by
    refine ⟨∅,isCompact_empty,?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    simp [hx]
  add_mem' := by
    rintro a b ⟨s,hs,ha⟩ ⟨t,ht,hb⟩
    refine ⟨s ∪ t,hs.union ht,?_⟩
    filter_upwards [ha,hb,Lp.coeFn_add a b] with x hx hy hz
    intro hn
    by_cases h : a x = 0
    · exact Or.inr (hy (by simpa only [hz,Pi.add_apply,h,zero_add] using hn))
    exact Or.inl (hx h)
  smul_mem' := by
    rintro c a ⟨s,hs,ha⟩
    refine ⟨s,hs,?_⟩
    filter_upwards [ha,Lp.coeFn_smul c a] with x hx hy
    exact fun hn => hx (fun h => hn (by simp [hy,h]))

omit [LocallyCompactSpace G] in
theorem tight (a : V μ) {ε : ℝ} (he : 0 < ε) :
    ∃ b : V μ, ∃ K : Set G, IsCompact K ∧ Supported μ b K ∧ ‖a-b‖ ≤ ε := by
  have h : a ∈ (Cs μ).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro v hv
    have hh (s : Set G) (hs : IsCompact s) : ∀ᵐ x ∂μ, x ∈ s → v x = 0 := by
      have hm : mask μ hs.measurableSet v ∈ Cs μ := by
        refine ⟨s,hs,?_⟩
        filter_upwards [mask_ae μ hs.measurableSet v] with x hx
        intro hn
        exact Classical.byContradiction fun h => hn (hx.trans (Set.indicator_of_notMem h _))
      have hz : mask μ hs.measurableSet v = 0 := by
        apply (inner_self_eq_zero (𝕜:=ℂ)).mp
        rw [← mask_pair,mask_mask]
        exact ((Cs μ).mem_orthogonal _).mp hv _ hm
      filter_upwards [mask_ae μ hs.measurableSet v,Lp.coeFn_zero ℂ 2 μ] with x hx hx'
      intro h
      rwa [hz,hx',Set.indicator_of_mem h,eq_comm] at hx
    obtain ⟨K,hk,hs⟩ := ae_compacts μ v
    have hz : v = 0 := by
      apply Lp.ext
      filter_upwards [hs,ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun m => hh _ (hk n m))),
        Lp.coeFn_zero ℂ 2 μ] with x hx hy hx'
      rw [hx']
      by_contra hn
      obtain ⟨n,h⟩ := Set.mem_iUnion.mp (hx hn)
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
      exact hn (hy n m hm)
    rw [hz,inner_zero_left]
  obtain ⟨b,⟨K,hk,hs⟩,hd⟩ := Metric.mem_closure_iff.mp (show a ∈ closure (Cs μ : Set (V μ)) from h) ε he
  exact ⟨b,K,hk,hs,by rw [← dist_eq_norm]; exact hd.le⟩

lemma absorb_dist (a b f : V μ) : ‖absV μ a f - absV μ b f‖ = ‖a-b‖ * ‖f‖ := by
  rw [← abs_norm]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (absV μ a f) (absV μ b f),absV_ae μ a f,absV_ae μ b f,
      absV_ae μ (a-b) f,Lp.coeFn_sub a b] with x h1 h2 h3 h4 h5
  simp only [h1,h2,h3,h4,h5,Pi.sub_apply,sub_smul]

def SmallOn (K : Set G) (f : V μ) (t : ℝ) := ∀ x ∈ K, ‖U μ x⁻¹ f - f‖ ≤ t

theorem for_test (a : V μ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set G, IsCompact K ∧ ∃ t : ℝ, 0 < t ∧ ∀ f : V μ, ‖f‖ = 1 →
      SmallOn μ K f t → ‖absV μ a f - tens μ f a‖ ≤ ε := by
  obtain ⟨b,K,hK,hb,hd⟩ := tight μ a (show 0 < ε/4 by positivity)
  obtain ⟨t,ht,ht'⟩ := exists_pos_mul_lt (show 0 < ε/2 by positivity) ‖b‖
  refine ⟨K,hK,t,ht,fun f hf hv => ?_⟩
  have h1 : ‖absV μ b f - tens μ f b‖ ≤ t * ‖b‖ :=
    abs_diff μ b f f ht.le (hb.mono (fun x hx hn => hv x (hx hn)))
  have h2 : ‖absV μ a f - absV μ b f‖ ≤ ε/4 := by rwa [absorb_dist,hf,mul_one]
  have h3 : ‖tens μ f b - tens μ f a‖ ≤ ε/4 := by
    rwa [← map_sub,tens_norm,hf,mul_one,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (absV μ b f) _).trans ?_
  linarith only [h1,h2,h3,ht',norm_sub_le_norm_sub_add_norm_sub
    (absV μ b f) (tens μ f b) (tens μ f a)]

def Multi := ∀ f g : G → ℂ, fourierNorm μ f < ⊤ → fourierNorm μ g < ⊤ →
  fourierNorm μ (f*g) ≤ fourierNorm μ f * fourierNorm μ g

lemma diag_test (h : Tri μ) (hm : Multi μ) (hv : VB μ (V μ))
    (f p q : V μ) (hf : ‖f‖=1) {t : ℝ} (ht : 0 ≤ t)
    (hp : ‖absV μ p f - tens μ f p‖ ≤ t) (hq : ‖absV μ q f - tens μ f q‖ ≤ t)
    (D : G → G → ℂ)
    (hd : fourierNorm μ (fun x => D x x - coeff μ f f x) ≤ ENNReal.ofReal (2*t)) :
    fourierNorm μ (fun x => coeff μ p q x * D x x - coeff μ p q x) ≤
      ENNReal.ofReal (t * (2*‖p‖*‖q‖ + ‖q‖ + ‖p‖)) := by
  let F := fun x => D x x - coeff μ f f x
  let E := fun x => coeff μ p q x * coeff μ f f x - coeff μ p q x
  have he : E = fun x => ⟪absV μ q f,W μ x (absV μ p f)⟫ -
        ⟪tens μ f q,W μ x (tens μ f p)⟫ := by
    funext x
    simp [abs_coeff,tens_coeff,inner_self_eq_norm_sq_to_K,hf,E,coeff]
  have hb : fourierNorm μ E ≤ ENNReal.ofReal (t*‖q‖+‖p‖*t) := by
    rw [he]
    refine (w_diff μ hv h _ _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_norm,tens_norm,hf,mul_one,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  have hc := vec_norm μ p q
  have ha := (hm (coeff μ p q) F (hc.trans_lt ENNReal.ofReal_lt_top)
    (hd.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul' hc hd)
  have hl := (h _ _).trans (add_le_add ha hb)
  have he' : (fun x => coeff μ p q x * D x x - coeff μ p q x) = coeff μ p q * F + E := by
    funext x
    simp only [F,E,Pi.add_apply,Pi.mul_apply]
    ring
  rw [he']
  refine hl.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))
end
end OMA.S_arxiv_2507_05243.Reg

/- Finite products of translates of a compact neighborhood in the
abelian subgroup grow at most polynomially. A pair of successive sets of
nearly equal measure yields a compactly supported unit Reiter vector. -/
namespace OMA.S_arxiv_2507_05243.Fol
open Filter Topology MeasureTheory
open scoped ENNReal IsMulCommutative
noncomputable section
lemma slow (f : ℕ → ℝ) (h0 : 0 < f 0)
    (C : ℝ) (k : ℕ) (hf : ∀ n, f n ≤ C * ((n:ℝ)+1)^k) {t : ℝ} (ht : 1 < t) :
    ∃ n, f (n+1) ≤ t * f n := by
  by_contra! hn
  have hi (n : ℕ) : f 0 * t^n ≤ f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_comm]
      exact (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ t)).trans (hn n).le
  have hl := (((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_const_div_const_pow_of_one_lt k ht)).const_mul (C*t))
  rw [mul_zero] at hl
  apply h0.not_ge
  refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
  simp only [Nat.cast_add,Nat.cast_one,← mul_div_assoc,pow_succ]
  have ht0 : 0 < t := by linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right ((hi n).trans (hf n)) (by linarith : 0 ≤ t)]

variable {G I J : Type*} [Group G] [Fintype I] [Fintype J]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {Z : Subgroup G} [IsMulCommutative Z]

def tr (g : G) (B : Set G) : Set G := (fun x => g*x) '' B
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma tr_mem {g x : G} {B : Set G} : x ∈ tr g B ↔ g⁻¹*x ∈ B := by
  constructor
  · rintro ⟨y,hy,rfl⟩; simpa
  · intro hx; exact ⟨_,hx,mul_inv_cancel_left _ _⟩

lemma tr_meas (g : G) (B : Set G) : μ (tr g B) = μ B := by
  rw [show tr g B = (fun x => g⁻¹*x) ⁻¹' B by ext; exact tr_mem]
  exact measure_preimage_mul _ _ _

def cube (z : J → Z) (n : ℕ) (d : J → Fin (n+1)) : Z := ∏ j, (z j) ^ (d j).val
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma cube_step (z : J → Z) (n : ℕ) (d : J → Fin (n+1)) (j : J) :
    ∃ e : J → Fin (n+2), z j * cube z n d = cube z (n+1) e := by
  classical
  let e (i : J) : Fin (n+2) := ⟨(if i = j then 1 else 0)+(d i).val,by split <;> omega⟩
  refine ⟨e,?_⟩
  unfold cube
  simp only [e,pow_add,Finset.prod_mul_distrib]
  conv_rhs => arg 1; rw [Finset.prod_eq_single j (by intro i _ hi; simp [hi]) (by simp)]
  simp
def box (r : I → G) (z : J → Z) (B : Set G) (n : ℕ) :=
  ⋃ i, ⋃ d : J → Fin (n+1), tr (r i*(cube z n d : G)) B

omit [MeasurableSpace G] [BorelSpace G] in
lemma box_compact {B : Set G} (h : IsCompact B) (r : I → G) (z : J → Z) (n : ℕ) :
    IsCompact (box r z B n) := by
  exact isCompact_iUnion (fun i => isCompact_iUnion fun d =>
    h.image (continuous_const.mul continuous_id))

lemma box_meas (r : I → G) (z : J → Z) (B : Set G) (n : ℕ) :
    μ.real (box r z B n) ≤ (Fintype.card I : ℝ)*μ.real B * ((n:ℝ)+1)^(Fintype.card J) := by
  classical
  unfold box
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => measureReal_iUnion_fintype_le _)).trans ?_)
  simp [measureReal_def,tr_meas,Fintype.card_fun]
  ring_nf; exact le_rfl

omit [Fintype I] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
lemma box_step (r : I → G) (z : J → Z) {B : Set G} (hb : B ⊆ Z) {K : Set G}
    (hk : ∀ x ∈ K, ∀ i, ∀ b ∈ B, ∃ j k, x*(r i*b) ∈ tr (r j*z k) B)
    (n : ℕ) (x : G) (hx : x ∈ K) : ∀ y ∈ box r z B n, x*y ∈ box r z B (n+1) := by
  intro y hy
  obtain ⟨i,hy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨d,b,hb',rfl⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j,k,c,hc,he⟩ := hk x hx i b hb'
  obtain ⟨e,hd⟩ := cube_step z n d k
  refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨e,c,hc,?_⟩⟩
  change r j * (cube z (n+1) e : G) * c = x * (r i * (cube z n d : G) * b)
  change r j * (z k:G) * c = _ at he
  have hcomm (u : G) (hu : u ∈ Z) :
      (cube z n d : G)*u = u*(cube z n d : G) :=
    congrArg Subtype.val (mul_comm (cube z n d) (⟨u,hu⟩:Z))
  rw [← hd,Subgroup.coe_mul,mul_assoc (r j),mul_assoc (z k:G),hcomm c (hb hc),← mul_assoc (z k:G),
    ← mul_assoc (r j),← mul_assoc (r j),he,mul_assoc (r i),hcomm b (hb hb')]
  group

omit [MeasurableSpace G] [BorelSpace G] [IsMulCommutative Z] in
lemma cover (r : I → G) (hr : ∀ x : G, ∃ i, (r i)⁻¹*x ∈ Z)
    {K B : Set G} (hk : IsCompact K) (hb : IsCompact B) (ho : (1:G) ∈ interior B) :
    ∃ s : Finset (I × Z),
      ∀ x ∈ K, ∀ i, ∀ b ∈ B, ∃ j, ∃ k : s, x*(r i*b) ∈ tr (r j*k.val.2) B := by
  let U (a : I × Z) := tr (r a.1 * a.2) (interior B)
  have hu (a) : IsOpen (U a) :=
    (Homeomorph.mulLeft (r a.1 * a.2)).isOpenMap _ isOpen_interior
  have hc (x : G) : x ∈ ⋃ a, U a := by
    obtain ⟨i,hi⟩ := hr x
    exact Set.mem_iUnion.mpr ⟨(i,⟨_,hi⟩),1,ho,by simp⟩
  let W := ⋃ i, (fun y : G × G => y.1*(r i*y.2)) '' (K ×ˢ B)
  have hw : IsCompact W := isCompact_iUnion fun i => (hk.prod hb).image (by fun_prop)
  obtain ⟨s,hs⟩ := hw.elim_finite_subcover U hu (fun x _ => hc x)
  refine ⟨s,fun x hx i b hb' => ?_⟩
  have hy : x*(r i*b) ∈ W := Set.mem_iUnion.mpr ⟨i,(x,b),⟨hx,hb'⟩,rfl⟩
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨h,v,hv,he⟩ := Set.mem_iUnion.mp ha
  exact ⟨a.1,⟨a,h⟩,v,interior_subset hv,he⟩

variable [T2Space G]

omit [T2Space G] in
theorem sets (r : I → G) (hr : ∀ x : G, ∃ i, (r i)⁻¹*x ∈ Z)
    {K B : Set G} (hk : IsCompact K) (hone : (1:G) ∈ K)
    (hb : IsCompact B) (ho : (1:G) ∈ interior B) (hs : B ⊆ Z)
    {t : ℝ} (ht : 1 < t) :
    ∃ S T : Set G, IsCompact S ∧ IsCompact T ∧ 0 < μ.real S ∧
      μ.real T ≤ t*μ.real S ∧ ∀ x ∈ K, tr x S ⊆ T := by
  classical
  obtain ⟨s,hf⟩ := cover r hr hk hb ho
  let z (k : s) := k.val.2
  let A := box r z B
  have ha (n) : IsCompact (A n) := box_compact hb _ _ _
  obtain ⟨i,_⟩ := hr 1
  let d := (fun _ : s => (0:Fin (0+1)))
  have he : tr (r i*(cube z 0 d : G)) B ⊆ A 0 :=
    fun _ hx => Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨d,hx⟩⟩
  have hp : 0 < μ.real (A 0) := by
    have h := measure_mono (μ:=μ) he
    rw [tr_meas] at h
    exact ENNReal.toReal_pos (ne_of_gt ((Measure.measure_pos_of_mem_nhds μ
      (mem_interior_iff_mem_nhds.mp ho)).trans_le h)) (ha 0).measure_lt_top.ne
  obtain ⟨n,hn⟩ := slow (fun n => μ.real (A n)) hp _ _ (box_meas μ r z B) ht
  refine ⟨A n,A (n+1),ha n,ha _,?_,hn,?_⟩
  · have hsub : A 0 ⊆ A n := by
      clear hn
      induction n with
      | zero => exact Set.Subset.rfl
      | succ n ih =>
        intro x hx
        simpa using box_step r z hs hf n 1 hone x (ih hx)
    exact hp.trans_le (measureReal_mono hsub (ha _).measure_lt_top.ne)
  · rintro x hx _ ⟨y,hy,rfl⟩
    exact box_step r z hs hf n x hx y hy
end
end OMA.S_arxiv_2507_05243.Fol
namespace OMA.S_arxiv_2507_05243.Reg
open Filter Topology MeasureTheory Fol
open scoped ENNReal ComplexInnerProductSpace IsMulCommutative
universe u

noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {S T : Set G}

def ind (h : IsCompact S) : V μ := indicatorConstLp 2 h.measurableSet h.measure_lt_top.ne (1:ℂ)
omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
lemma ind_ae (h : IsCompact S) :
    ∀ᵐ x ∂μ, ind μ h x = S.indicator (fun _ => (1:ℂ)) x := indicatorConstLp_coeFn
omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
lemma ind_sq (h : IsCompact S) : ‖ind μ h‖^2 = μ.real S := by
  have he : ⟪ind μ h,ind μ h⟫ = (μ.real (S ∩ S) : ℂ) :=
    L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _ _ _
  rw [inner_self_eq_norm_sq_to_K,Set.inter_self] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]; exact he
lemma ind_dist (h : IsCompact S) (h' : IsCompact T) (hs : S ⊆ T) :
    ‖ind μ h - ind μ h'‖^2 = μ.real T - μ.real S := by
  have he : ⟪ind μ h,ind μ h'⟫ = (μ.real (S ∩ T) : ℂ) :=
    L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _ _ _
  rw [norm_sub_sq (𝕜:=ℂ),he,ind_sq,ind_sq,Set.inter_eq_self_of_subset_left hs]
  change _ - 2 * (↑(μ.real S) : ℂ).re + _ = _
  rw [Complex.ofReal_re]; ring
lemma ind_translate (h : IsCompact S) (g : G) (h' : IsCompact (tr g S)) :
    U μ g (ind μ h) = ind μ h' := by
  apply Lp.ext
  filter_upwards [U_ae μ g (ind μ h),ind_ae μ h',
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (ind_ae μ h)]
    with x hx hy hz
  rw [hx,hy,hz]
  by_cases hv : x ∈ tr g S
  · rw [Set.indicator_of_mem hv,Set.indicator_of_mem (tr_mem.mp hv)]
  rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem (mt tr_mem.mpr hv)]

def unit (h : IsCompact S) := (‖ind μ h‖:ℂ)⁻¹ • ind μ h
lemma unit_norm (h : IsCompact S) (hp : 0 < μ.real S) : ‖unit μ h‖=1 := by
  have he : ‖ind μ h‖ ≠ 0 := by rw [← ind_sq μ h] at hp; exact fun he => hp.ne' (by rw [he];norm_num)
  simp [unit,norm_smul,inv_mul_cancel₀ he]
lemma unit_ae (h : IsCompact S) : ∀ᵐ x ∂μ, unit μ h x ≠ 0 → x ∈ S := by
  filter_upwards [Lp.coeFn_smul (‖ind μ h‖:ℂ)⁻¹ (ind μ h),ind_ae μ h] with x hx hy
  intro hn
  by_contra hh
  exact hn (by rw [unit,hx,Pi.smul_apply,hy,Set.indicator_of_notMem hh,smul_zero])

lemma unit_almost (hs : IsCompact S) (ht : IsCompact T) (hp : 0 < μ.real S)
    {ε : ℝ} (he : 0 < ε) (hm : μ.real T ≤ (1+(ε/2)^2)*μ.real S)
    (hi : S ⊆ T) {g : G} (hg : tr g S ⊆ T) : ‖U μ g (unit μ hs) - unit μ hs‖ ≤ ε := by
  have hv : IsCompact (tr g S) := hs.image (continuous_const.mul continuous_id)
  have h1 : ‖ind μ hs - ind μ ht‖ ≤ ε/2*‖ind μ hs‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),ind_dist μ hs ht hi,mul_pow,ind_sq]
    linarith
  have h2 : ‖ind μ hv - ind μ ht‖ ≤ ε/2*‖ind μ hs‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),ind_dist μ hv ht hg,mul_pow,ind_sq,
      show μ.real (tr g S) = μ.real S by rw [measureReal_def,tr_meas]; rfl]
    linarith
  have he' : 0 < ‖ind μ hs‖ := by
    rw [← ind_sq μ hs] at hp; exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hp; simp at hp)
  rw [unit,map_smul,← smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_eq_div,div_le_iff₀ he',ind_translate μ hs g hv]
  have hh := norm_sub_le_norm_sub_add_norm_sub (ind μ hv) (ind μ ht) (ind μ hs)
  rw [norm_sub_rev (ind μ ht)] at hh
  linarith

variable {I : Type*} [Fintype I] {Z : Subgroup G}
theorem reiter [IsMulCommutative Z] (r : I → G) (hr : ∀ x : G, ∃ i, (r i)⁻¹*x ∈ Z)
    (ho : IsOpen (Z : Set G)) {K : Set G} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ f : V μ, ‖f‖=1 ∧ (∃ S, IsCompact S ∧ ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ S) ∧
      ∀ x ∈ K, ‖U μ x⁻¹ f - f‖ ≤ ε := by
  obtain ⟨B,hb,hi,hz⟩ := exists_compact_subset (x:=(1:G)) ho Z.one_mem
  obtain ⟨S,T,hs,ht,hp,hm,h⟩ := sets μ r hr ((hk.image continuous_inv).insert (1:G))
    (Set.mem_insert _ _) hb hi hz (show 1 < 1+(ε/2)^2 by exact lt_add_of_pos_right _ (by positivity))
  have hi' : S ⊆ T := by
    intro x hx
    exact h 1 (Set.mem_insert _ _) ⟨x,hx,one_mul x⟩
  refine ⟨unit μ hs,unit_norm μ hs hp,⟨S,hs,unit_ae μ hs⟩,fun x hx =>
    unit_almost μ hs ht hp he hm hi' (h x⁻¹ (Set.mem_insert_of_mem _ ⟨x,hx,rfl⟩))⟩
end
end OMA.S_arxiv_2507_05243.Reg

/- Cut the Reiter vector into finitely many disjoint pieces. Attach
a translate of one small bump to each piece. The resulting tensor is
orthogonal to all its nontrivial first-variable translates by elements
of the finite derived subgroup of H. -/
namespace OMA.S_arxiv_2507_05243.Reg
open MeasureTheory Filter Topology Fol
universe u
open scoped ComplexInnerProductSpace ENNReal
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

noncomputable section
variable {I : Type*} [Fintype I]

def InPieces (a : I → V μ) (s : I → G) (W : Set G) :=
  ∀ i, ∀ᵐ x ∂μ, a i x ≠ 0 → (s i)⁻¹*x ∈ W

omit [T2Space G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.Regular] in
lemma partition {f : V μ} {S : Set G} (hs : IsCompact S) (hf : Supported μ f S)
    {W : Set G} (hw : W ∈ 𝓝 (1:G)) :
    ∃ n : ℕ, ∃ (s : Fin n → G) (a : Fin n → V μ),
      Apart μ a ∧ (∑ i, a i) = f ∧ InPieces μ a s W := by
  classical
  let B (g : G) := tr g (interior W)
  have ho (g : G) : IsOpen (B g) := (Homeomorph.mulLeft g).isOpenMap _ isOpen_interior
  have hc : S ⊆ ⋃ g, B g := fun x _ =>
    Set.mem_iUnion.mpr ⟨x,1,mem_interior_iff_mem_nhds.mpr hw,mul_one x⟩
  obtain ⟨C,hC⟩ := hs.elim_finite_subcover B ho hc
  let s := fun i : Fin (Fintype.card C) => ((Fintype.equivFin C).symm i).val
  let A := B ∘ s
  have hU : S ⊆ ⋃ i, disjointed A i := by
    rw [iUnion_disjointed]
    intro x hx
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (hC hx)
    obtain ⟨h,he⟩ := Set.mem_iUnion.mp hg
    exact Set.mem_iUnion.mpr ⟨Fintype.equivFin C ⟨g,h⟩,by simpa [A,s]⟩
  have hm (i) : MeasurableSet (disjointed A i) :=
    by
      rw [disjointed_eq_inter_compl]
      exact (ho _).measurableSet.inter (MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => (ho _).measurableSet.compl)
  let a i := mask μ (hm i) f
  have ha (i) : ∀ᵐ x ∂μ, a i x = (disjointed A i).indicator f x := mask_ae μ (hm i) f
  refine ⟨_,s,a,?_,?_,?_⟩
  · intro i j hn
    filter_upwards [ha i,ha j] with x hi hj
    by_cases hx : x ∈ disjointed A i
    · exact Or.inr (hj.trans (Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_disjointed A hn) hx) _))
    exact Or.inl (hi.trans (Set.indicator_of_notMem hx _))
  · apply Lp.ext
    filter_upwards [hf,Lp.coeFn_fun_finsetSum Finset.univ a,eventually_all.mpr ha] with x hx he hy
    rw [he]
    by_cases hn : f x = 0
    · simp [hy,Set.indicator,hn]
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hU (hx hn))
    rw [Finset.sum_eq_single i]
    · exact (hy i).trans (Set.indicator_of_mem hi _)
    · intro j _ hj
      exact (hy j).trans (Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_disjointed A (Ne.symm hj)) hi) _)
    · simp
  · intro i
    filter_upwards [ha i] with x hx
    intro hn
    have hm : x ∈ disjointed A i :=
      Classical.byContradiction fun h => hn (hx.trans (Set.indicator_of_notMem h _))
    exact interior_subset (tr_mem.mp (disjointed_subset A i hm))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma little {N : Set G} (hn : N ∈ 𝓝 (1:G)) (f : G → G → G)
    (hc : Continuous (Function.uncurry f)) (he : f 1 1 = 1) :
    ∃ W ∈ 𝓝 (1:G), ∀ x ∈ W, ∀ y ∈ W, f x y ∈ N := by
  have h : (Function.uncurry f) ⁻¹' N ∈ 𝓝 ((1:G), (1:G)) := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa only [Function.uncurry_apply_pair,he] using hn
  obtain ⟨A,hA,B,hB,hs⟩ := mem_nhds_prod_iff.mp h
  exact ⟨A ∩ B,inter_mem hA hB,fun x hx y hy => hs (a:=(x,y)) ⟨hx.1,hy.2⟩⟩

omit [T2Space G] in
lemma rsmall (v : V μ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ w in 𝓝 (1:G), ‖U μ w⁻¹ v - v‖ ≤ t := by
  have h := ((cont μ v).comp continuous_inv).tendsto (1:G)
  simp only [Function.comp_apply,inv_one,U_one] at h
  filter_upwards [Metric.tendsto_nhds.mp h t ht] with x hx
  rw [← dist_eq_norm]
  exact hx.le

variable {Z : Subgroup G} {J : Type*} [Fintype J]

omit [T2Space G] in
lemma uniform_near (r : J → G) (hr : ∀ x : G, ∃ i, (r i)⁻¹*x ∈ Z)
    (ho : IsOpen (Z : Set G)) (ha : ∀ x ∈ Z, ∀ y ∈ Z, x*y=y*x)
    (p : V μ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ w in 𝓝 (1:G), ∀ s : G, ‖U μ (s*w)⁻¹ p - U μ s⁻¹ p‖ ≤ t := by
  have hu (i : J) : ∀ᶠ w in 𝓝 (1:G), ‖U μ (r i*w*(r i)⁻¹)⁻¹ p - p‖ ≤ t := by
    have h : Tendsto (fun w => r i*w*(r i)⁻¹) (𝓝 (1:G)) (𝓝 (1:G)) := by
      simpa using (show Continuous (fun w => r i*w*(r i)⁻¹) by fun_prop).tendsto (1:G)
    exact h.eventually (rsmall μ p ht)
  filter_upwards [eventually_all.mpr hu, ho.mem_nhds Z.one_mem] with w hw hz
  intro s
  obtain ⟨i,hi⟩ := hr s
  have he : r i*w*(r i)⁻¹=s*w*s⁻¹ := by
    calc
      _ = r i*(w*((r i)⁻¹*s))*s⁻¹ := by group
      _ = _ := by rw [ha _ hz _ hi]; group
  have hh := hw i
  rw [he] at hh
  rw [← U_isom μ _ s, map_sub,U_mul,U_mul,mul_inv_cancel,U_one,
    show s*(s*w)⁻¹=(s*w*s⁻¹)⁻¹ by group]
  exact hh

def Separate [μ.IsMulRightInvariant] (D : Subgroup G) (a b : I → V μ) :=
  ∀ d ∈ D, d ≠ 1 → ∀ i j, ⟪a j,R μ d (a i)⟫ = 0 ∨ ⟪b j,b i⟫ = 0

omit [Fintype I] [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
lemma in_sep [μ.IsMulRightInvariant] {D : Subgroup G} {a b : I → V μ} {s : I → G}
    {W V' N : Set G} (ha : InPieces μ a s W) (hb : InPieces μ b s V')
    (h : ∀ w ∈ W, ∀ v ∈ V', w⁻¹*v ∈ N)
    (hd : ∀ u ∈ N, ∀ v ∈ N, u*v⁻¹ ∈ D → u*v⁻¹ = 1) :
    Separate μ D a b := by
  intro d hm hn i j
  by_cases h1 : ∃ y : G, (s i)⁻¹*y ∈ V' ∧ (s j)⁻¹*y ∈ V'
  · obtain ⟨y,hi,hj⟩ := h1
    left
    apply disjoint_inner
    filter_upwards [ha j,R_ae μ d (a i),
      (measurePreserving_mul_right μ d).quasiMeasurePreserving.ae (ha i)] with x hx he hx'
    rw [he]
    by_contra! h2
    have hu := h _ (hx h2.2) _ hj
    have hv := h _ (hx' h2.1) _ hi
    have he' : ((s j)⁻¹*x)⁻¹*((s j)⁻¹*y) * (((s i)⁻¹*(x*d))⁻¹*((s i)⁻¹*y))⁻¹ = d := by group
    apply hn
    exact he'.symm.trans (hd _ hu _ hv (he'.symm ▸ hm))
  · right
    apply disjoint_inner
    filter_upwards [hb i,hb j] with y hy hy'
    by_contra! h2
    exact h1 ⟨y,hy h2.1,hy' h2.2⟩

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma avoid_small (D : Subgroup G) [Finite D] :
    ∃ N ∈ 𝓝 (1:G), ∀ u ∈ N, ∀ v ∈ N, u*v⁻¹ ∈ D → u*v⁻¹ = 1 := by
  let A := (D : Set G) \ {1}
  have hc : IsClosed A := ((Set.toFinite (D : Set G)).subset (show A ⊆ D from Set.diff_subset)).isClosed
  obtain ⟨N,hN,h⟩ := little (hc.isOpen_compl.mem_nhds (x:=(1:G)) (by simp [A]))
    (fun x y => x*y⁻¹) (by unfold Function.uncurry; fun_prop) (by simp)
  exact ⟨N,hN,fun u hu v hv hd => Classical.byContradiction fun hn => h u hu v hv ⟨hd,hn⟩⟩

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] [Fintype I] in
lemma near_piece {a : I → V μ} {s : I → G} {W : Set G}
    (ha : InPieces μ a s W) {p : V μ} {t : ℝ}
    (h : ∀ w ∈ W, ∀ g : G, ‖U μ (g*w)⁻¹ p - U μ g⁻¹ p‖ ≤ t) :
    Near μ a s p t := by
  intro i
  filter_upwards [ha i] with x hx
  intro hn
  simpa only [mul_inv_cancel_left] using h _ (hx hn) (s i)

omit [μ.Regular] in
lemma bump {O : Set G} (ho : O ∈ 𝓝 (1:G)) :
    ∃ g : V μ, ‖g‖=1 ∧ Supported μ g O := by
  obtain ⟨K,hk,h1,hsub⟩ := exists_compact_subset (x:=(1:G)) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr ho)
  have hp : 0 < μ.real K := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.mp h1)).ne' hk.measure_lt_top.ne
  exact ⟨unit μ hk,unit_norm μ hk hp,(unit_ae μ hk).mono fun x hx hn =>
    interior_subset (hsub (hx hn))⟩

variable {K : Type*} [Fintype K]

theorem make_pieces [μ.IsMulRightInvariant] (D : Subgroup G) [Finite D]
    (r : J → G) (hr : ∀ x : G, ∃ i, (r i)⁻¹*x ∈ Z)
    (ho : IsOpen (Z : Set G)) (ha : ∀ x ∈ Z, ∀ y ∈ Z, x*y=y*x)
    (p : K → V μ) {t : ℝ} (ht : 0 < t)
    (f : V μ) {S : Set G} (hs : IsCompact S) (hf : Supported μ f S) :
    ∃ n : ℕ, ∃ (s : Fin n → G) (a b : Fin n → V μ) (g : V μ),
      Apart μ a ∧ (∑ i, a i) = f ∧ (∀ i, ‖b i‖=1) ∧ ‖g‖=1 ∧
      Separate μ D a b ∧ Fine μ a b g t ∧
      (∀ i, Near μ a s (p i) t) ∧ (∀ i, Near μ b s (p i) t) := by
  classical
  obtain ⟨N,hN,hD⟩ := avoid_small D
  obtain ⟨W,hW,hW'⟩ := little hN (fun x y => x⁻¹*y) (by unfold Function.uncurry; fun_prop) (by simp)
  let P := {w : G | ∀ i, ∀ g : G, ‖U μ (g*w)⁻¹ (p i) - U μ g⁻¹ (p i)‖ ≤ t}
  have hP : P ∈ 𝓝 (1:G) := eventually_all.mpr fun i => uniform_near μ r hr ho ha (p i) ht
  obtain ⟨g,hg,hg'⟩ := bump μ (inter_mem hW hP)
  let T := {w : G | ‖U μ w⁻¹ g - g‖ ≤ t}
  have hT : T ∈ 𝓝 (1:G) := rsmall μ g ht
  obtain ⟨n,s,a,h1,h2,h3⟩ := partition μ hs hf (inter_mem (inter_mem hW hP) hT)
  let b i := U μ (s i) g
  have h4 : InPieces μ b s (W ∩ P) := by
    intro i
    filter_upwards [U_ae μ (s i) g,
      (measurePreserving_mul_left μ (s i)⁻¹).quasiMeasurePreserving.ae hg'] with x hx hy
    exact fun hn => hy (fun h => hn (hx.trans h))
  refine ⟨n,s,a,b,g,h1,h2,fun i => (U_isom μ g _).trans hg,hg,?_,?_,?_,?_⟩
  · exact in_sep μ h3 h4 (fun w hw v hv => hW' _ hw.1.1 _ hv.1) hD
  · intro i
    filter_upwards [h3 i] with x hx
    intro hn
    have hh := (hx hn).2
    change ‖U μ ((s i)⁻¹*x)⁻¹ g - g‖ ≤ t at hh
    unfold b
    rw [U_mul]
    simpa only [mul_inv_rev,inv_inv] using hh
  · exact fun i => near_piece μ h3 (fun w hw => hw.1.2 i)
  · exact fun i => near_piece μ h4 (fun w hw => hw.2 i)
end
end OMA.S_arxiv_2507_05243.Reg


/- Separation identifies the tensor moments with the identity moments
of the commutator average. Compare them with the odd kernel moments and
let the slack in the polynomial estimate decrease to zero. -/
namespace OMA.S_arxiv_2507_05243.Reg
open Almost Hmodel MeasureTheory Filter Topology Polynomial Approx
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant]
  {I : Type*} [Fintype I]

def test (a b : I → V μ) : (Bop (V μ)) →ₗ[ℝ] ℝ where
  toFun L := evalQ μ L a b
  map_add' L T := by
    simp only [evalQ_apply,ContinuousLinearMap.add_apply,inner_add_right,add_mul,
      Finset.sum_add_distrib,Complex.add_re]
  map_smul' r L := by
    simp only [evalQ_apply,ContinuousLinearMap.smul_apply,RCLike.real_smul_eq_coe_smul (K:=ℂ),
      inner_smul_right,mul_assoc,← Finset.mul_sum,
      Complex.re_ofReal_mul,RingHom.id_apply,smul_eq_mul]
    exact Complex.re_ofReal_mul _ _

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
lemma test_hit (a b : I → V μ) (he : energy μ a b = 1)
    (hs : Separate μ (D G) a b) (x : G) (hx : x ∈ D G) :
    test μ a b (R μ x) = hit x := by
  classical
  change evalQ μ _ _ _ = _
  unfold hit
  split_ifs with h
  · subst x
    rw [evalQ,show (R μ 1) ∘ a = a from funext fun i => R_one μ _]
    exact he
  rw [evalQ_apply]
  suffices (∑ i, ∑ j, ⟪a j,R μ x (a i)⟫ * ⟪b j,b i⟫) = 0 by rw [this,Complex.zero_re]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    mul_eq_zero.mpr (hs x hx h i j)

variable [Fintype (Q G)]

def COp := avOp μ (fc G) (rep (G:=G))

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
lemma op_moment (f : Bop (V μ) →ₗ[ℝ] ℝ) (he : ∀ x ∈ D G, f (R μ x) = hit x)
    (n : ℕ) (x : G) (hx : x ∈ D G) :
    f (COp μ ^ n * R μ x) = moments n x := by
  induction n generalizing x with
  | zero => rw [pow_zero,one_mul,he _ hx,moments]
  | succ n ih =>
    rw [pow_succ,moments]
    conv_lhs => arg 2; lhs; rhs; unfold COp avOp raw
    rw [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]
    simp only [Finset.mul_sum,Finset.sum_mul,map_sum]
    unfold mix av
    rw [Finset.sum_comm,← Finset.mul_sum,← mul_assoc,← pow_two,inv_pow]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    congr 1
    by_cases h : rep i ∈ fc G ∧ rep j ∈ fc G
    · obtain ⟨hi,hj⟩ := h
      rw [word_active μ _ _ hi hj,mul_assoc]
      have hc : comm i j ∈ D G := Subgroup.commutator_mem_commutator hi hj
      have hh : R μ (comm i j) * R μ x = R μ (comm i j*x) :=
        ContinuousLinearMap.ext (fun v => R_mul μ _ _ _)
      change f (COp μ^n * (R μ (comm i j)*R μ x)) = _
      rw [hh,ih _ ((D G).mul_mem hc hx)]
      simp [keep,hi,hj]
    rw [word_inactive μ _ _ h,mul_zero,zero_mul,map_zero]
    by_cases hi : rep i ∈ fc G
    · simp [keep,show rep j ∉ fc G from fun hj => h ⟨hi,hj⟩]
    simp [keep,hi]

lemma test_pow (a b : I → V μ) (he : energy μ a b = 1) (hs : Separate μ (D G) a b) (n : ℕ) :
    test μ a b (COp μ ^ n) = moments n (1:G) := by
  have hh := op_moment μ (test μ a b) (test_hit μ a b he hs) n 1 (D G).one_mem
  rwa [show R μ 1 = 1 from ContinuousLinearMap.ext (R_one μ),mul_one] at hh

theorem sharp [hf : (fc G).FiniteIndex] [DecidableEq (Q G)]
    (d : QuotData (piZ G) rep (Z G) (fc G)) (hz : MeasurableSet (Z G : Set G))
    (a b : I → V μ) (he : energy μ a b = 1) (hs : Separate μ (D G) a b) :
    projectiveNorm μ (joint μ a b a b) ≤ stieltjesNorm (antiDiagonalIndicator (G:=G)) := by
  apply le_sInf
  rintro C' ⟨hC,K,hK,hk,hb⟩
  obtain ⟨M⟩ := existence hK
  let p := M.vec false
  let q := M.vec true
  have hv (x y : G) : val M p q x y = hit (x*y) := by
    unfold val p q
    rw [real_inner_comm, M.kernel,hk]
    have hh : x*y = 1 ↔ y = x⁻¹ := by rw [mul_eq_one_iff_inv_eq,eq_comm]
    by_cases h : y = x⁻¹ <;> simp [antiDiagonalIndicator,hit,hh,h]
  obtain ⟨T,hT,hpow⟩ := powers M p q hv
  have hp (i : Bool) : ‖M.vec i‖ ^ 2 ≤ C'.toReal := by
    rw [← real_inner_self_eq_norm_sq,← M.one_ (M.vec i)]
    conv => lhs; lhs; rw [M.one_]
    rw [M.kernel]
    exact (ENNReal.ofReal_le_iff_le_toReal hC.ne).mp (hb i)
  let f := test μ a b
  have hm (j : ℕ) : f (COp μ ^ j) = inner ℝ ((T^(2*j+1)) q) p := by
    rw [show f = test μ a b from rfl,test_pow μ a b he hs,← hpow]
    unfold val
    rw [show ((1:G),(1:G)) = (1:G × G) from rfl,M.one_]
  rw [← ENNReal.toReal_le_toReal (j_fin μ a b a b) hC.ne]
  change pc μ a b a b ≤ _
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  obtain ⟨n,hn⟩ := fit_exists (Fintype.card (Q G)) hε
  have h := poly_estimate μ d hz _ hn a b
  change pc μ a b a b ≤ f (aeval (COp μ) (Approx.sequence n + Polynomial.C ε)) at h
  rw [map_add,aeval_C,Algebra.algebraMap_eq_smul_one,map_add,map_smul,smul_eq_mul] at h
  have h1 : f 1 = 1 := by simpa [f,hit,moments] using test_pow μ a b he hs 0
  rw [h1,mul_one] at h
  refine h.trans (add_le_add ((bound_poly hT p q (COp μ) f hm n).trans ?_) le_rfl)
  unfold p q
  linarith only [hp true,hp false,sq_nonneg (‖M.vec true‖ - ‖M.vec false‖)]
end
end OMA.S_arxiv_2507_05243.Reg


/- Choose the tolerances simultaneously for all test coefficients in
a given finite set. The same tensor meets both error requirements and its
projective norm is bounded by the discrete anti-diagonal norm. -/
namespace OMA.S_arxiv_2507_05243.Reg
open Almost Hmodel Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular] in
lemma finite_tests {I : Type*} [Finite I] (p q : I → V μ) (m : ℝ)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ i,
      ENNReal.ofReal (4*m*t*(1+(‖p i‖^2+‖q i‖^2))) < ε ∧
      ENNReal.ofReal (t * (2*‖p i‖*‖q i‖ + ‖q i‖ + ‖p i‖)) < ε := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i,
      ENNReal.ofReal (4*m*t*(1+(‖p i‖^2+‖q i‖^2))) < ε ∧
      ENNReal.ofReal (t * (2*‖p i‖*‖q i‖ + ‖q i‖ + ‖p i‖)) < ε := by
    apply eventually_all.mpr
    intro i
    have h₁ : Continuous (fun t : ℝ => ENNReal.ofReal (4*m*t*(1+(‖p i‖^2+‖q i‖^2)))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h₂ : Continuous (fun t : ℝ =>
        ENNReal.ofReal (t * (2*‖p i‖*‖q i‖ + ‖q i‖ + ‖p i‖))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact (h₁.continuousAt.eventually (gt_mem_nhds (by simpa using he))).and
      (h₂.continuousAt.eventually (gt_mem_nhds (by simpa using he)))
  have h' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (h'.and (h.filter_mono nhdsWithin_le_nhds)).exists

lemma prepare [Fintype (Q G)] [IsMulCommutative (Z G)] [μ.IsMulRightInvariant]
    (hr : ∀ x : G, ∃ i, (rep i)⁻¹*x ∈ Z G) (hz : IsOpen (Z G : Set G))
    {I : Type*} [Finite I] (p : I → V μ) {t : ℝ} (ht : 0 < t) :
    ∃ f : V μ, ‖f‖ = 1 ∧ (∃ S, IsCompact S ∧ Supported μ f S) ∧
      ∀ i, ‖absV μ (p i) f - tens μ f (p i)‖ ≤ t := by
  choose K hK δ hδ hp using fun i => for_test μ (p i) ht
  have h : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i, x < δ i := eventually_all.mpr fun i => gt_mem_nhds (hδ i)
  have h' : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx'⟩ := (h'.and (h.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨f,hf,hs,hk⟩ := reiter μ rep hr hz (isCompact_iUnion hK) hx
  exact ⟨f,hf,hs,fun i => hp i f hf fun y hy =>
    (hk y (Set.mem_iUnion.mpr ⟨i,hy⟩)).trans (hx' i).le⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma finite_fc (h : VA G) : (fc G).FiniteIndex := by
  obtain ⟨A,ha,hcomm⟩ := h
  apply Subgroup.finiteIndex_of_le (H := A)
  intro x hx
  apply Subgroup.finiteIndex_of_le (H := A)
  exact fun y hy => Subgroup.mem_centralizer_singleton_iff.mpr (hcomm y hy x hx)

set_option maxHeartbeats 1600000 in
lemma diagonal (h : stieltjesNorm (antiDiagonalIndicator (G:=G)) < ⊤) :
    ApproximateDiagonalBound μ (stieltjesNorm (antiDiagonalIndicator (G:=G))) := by
  classical
  have hVA := Almost.va h
  have : (fc G).FiniteIndex := finite_fc hVA
  have : (Z G).FiniteIndex := large hVA
  have hz : IsOpen (Z G : Set G) :=
    (Z G).isOpen_of_isClosed_of_finiteIndex (Set.isClosed_centralizer _)
  have ha : ∀ x ∈ Z G, ∀ y ∈ Z G, x*y=y*x :=
    fun _ hx _ hy => central hx (small_center hy)
  have : IsMulCommutative (Z G) :=
    ⟨⟨fun x y => Subtype.ext (ha x x.property y y.property)⟩⟩
  have : μ.IsMulRightInvariant := unimod μ (Z G) hz ha
  have : Finite (Q G) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let _ := Fintype.ofFinite (Q G)
  have : Finite (D G) := df
  have d : QuotData (piZ G) rep (Z G) (fc G) :=
    ⟨fun x => QuotientGroup.eq_one_iff x,rep_proj,small_center,fun _ hx _ hy => central hx hy⟩
  have hr : ∀ x : G, ∃ i, (rep i)⁻¹*x ∈ Z G :=
    fun x => ⟨piZ G x,eq_rep.mp (rep_proj _)⟩
  have hv : VB μ (V μ) := vb μ (Z G) hz.measurableSet ha _
  have hT : Tri μ := triangle μ (Z G) hz.measurableSet ha
  have hM : Multi μ := fun _ _ hf hg => product μ (Z G) hz.measurableSet ha hf hg
  refine ⟨h,?_⟩
  intro S hS ε hε
  have hc (i : S) : ∃ p q : V μ, i.val = coeff μ p q := by
    obtain ⟨_,⟨a,b,ha,hb,he,_⟩,_⟩ := sInf_lt_iff.mp (hS _ i.property)
    obtain ⟨p,q,hpq,_⟩ := import_coeff μ ha hb
    exact ⟨p,q,he.trans hpq⟩
  choose p q he using hc
  let m : ℝ := Fintype.card (Q G)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨t,ht,ht'⟩ := finite_tests μ p q m hε
  let u : S × Bool → V μ := fun i => if i.2 then p i.1 else q i.1
  obtain ⟨f,hf,⟨K,hK,hs⟩,hu⟩ := prepare μ hr hz u ht
  obtain ⟨n,s,a,b,g,ha',hsum,hb,hg,hsep,hfine,hnearA,hnearB⟩ :=
    make_pieces μ (D G) rep hr hz ha u ht f hK hs
  have hn : ∑ i, ‖a i‖^2 = 1 := by
    rw [← norm_sum_sq a (Apart.orth μ ha'),hsum,hf,one_pow]
  have hd := diag_fourier μ hv hT a b ha' hb hn g hg ht.le hfine
  dsimp only at hd
  rw [hsum] at hd
  refine ⟨joint μ a b a b,sharp μ d hz.measurableSet a b (energy_unit μ a b ha' hb hn) hsep,?_⟩
  intro c hc'
  let i : S := ⟨c,hc'⟩
  rw [show c = coeff μ (p i) (q i) from he i]
  constructor
  · let _ : Aux μ (Ampl μ) := ampAux μ hv
    exact (central_bound μ (fun _ => rfl) a b s hm ht
      (fun x y => crude μ d hz.measurableSet x y) ha' hb hn (p i) (q i)
      (hnearA (i,true)) (hnearA (i,false)) (hnearB (i,true)) (hnearB (i,false))).trans_lt (ht' i).1
  · exact (diag_test μ hT hM hv f (p i) (q i) hf ht.le
      (hu (i,true)) (hu (i,false)) (joint μ a b a b) hd).trans_lt (ht' i).2

theorem equality : amenabilityConstant μ = stieltjesNorm (antiDiagonalIndicator (G:=G)) := by
  refine le_antisymm ?_ (runde μ)
  rcases lt_or_eq_of_le (le_top : stieltjesNorm (antiDiagonalIndicator (G:=G)) ≤ ⊤) with h|h
  · exact sInf_le (diagonal μ h)
  · rw [h]; exact le_top
end
end OMA.S_arxiv_2507_05243.Reg

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_05243.main := by
  intro G _ _ _ _ _ _ _ μ hμ hr
  exact OMA.S_arxiv_2507_05243.Reg.equality μ
