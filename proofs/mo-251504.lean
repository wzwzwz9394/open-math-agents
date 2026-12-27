import OMAStatements.S_mo_251504

-- Problem: Hypersurface containing nondegenerate subvariety of same degree and large dimension
-- Source: https://mathoverflow.net/questions/251504
-- Credit: @PythonProgrammer77

/-!
# No smooth containing hypersurface of the same degree

A projection with a base point has strictly smaller degree. Otherwise
the unique relation of degree d, evaluated at a suitable vector, would
remain nonzero. Moving the projection to take this direction at the
base point forces a relation which vanishes at that vector.

Consequently equations in degrees below d span the generic conormal
space. A missing direction would give k+2 independent tests, and by
nondegeneracy they would remain independent on the linear forms through
a suitable point. The projected equation contradicts this independence.

If the hypersurface were smooth, multiplication by its partial derivatives
would surject in high degree. Use the lower degree equations to perturb
this surjection in a pencil with algebraically independent coefficients
at the generic point. Nakayama over their polynomial algebra gives the
contradiction. All arguments work even when the subvariety is singular.

Thanks to Harry-Jing for the conormal motivation in the problem notes.
-/


/-! Homogeneous powers of spaces of linear forms and their asymptotic sizes. -/
open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι : Type} {A : Type} [CommRing A] [Algebra ℂ A] {k d m : ℕ}

def lin (y : ι → A) : Submodule ℂ A := Submodule.span ℂ (Set.range y)

lemma powers (y : ι → A) (m : ℕ) :
    (homogeneousSubmodule ι ℂ m).map (aeval y).toLinearMap = lin y ^ m := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span, ← Set.range_comp]
  simp [lin, Function.comp_def]

lemma hsize [Fintype ι] (m : ℕ) :
    finrank ℂ (homogeneousSubmodule ι ℂ m) = (Fintype.card ι + m - 1).choose m := by
  classical
  let f : Sym ι m → ι →₀ ℕ := fun p => (Sym.equivNatSum ι m p).1
  have hi : Function.Injective f := Subtype.val_injective.comp (Sym.equivNatSum ι m).injective
  have eq : homogeneousSubmodule ι ℂ m =
      Submodule.span ℂ (Set.range ((basisMonomials ι ℂ) ∘ f)) := by
    rw [coe_basisMonomials]
    apply le_antisymm
    · intro p hp
      rw [mem_homogeneousSubmodule] at hp
      rw [p.as_sum]
      apply Submodule.sum_mem
      intro a ha
      have e : Finsupp.degree a = m := by rw [Finsupp.degree_apply, ← hp.degree_eq_sum_deg_support ha]
      have h : monomial a (1 : ℂ) ∈ Submodule.span ℂ
          (Set.range ((fun s => monomial s (1 : ℂ)) ∘ f)) := by
        apply Submodule.subset_span
        exact ⟨(Sym.equivNatSum ι m).symm ⟨a,e⟩,by simp [f]⟩
      simpa [smul_monomial] using Submodule.smul_mem _ (coeff a p) h
    · rw [Submodule.span_le]
      rintro _ ⟨a,rfl⟩
      exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ (Sym.equivNatSum ι m a).2)
  rw [eq, finrank_span_eq_card ((basisMonomials ι ℂ).linearIndependent.comp f hi),
    Sym.card_sym_eq_choose]

lemma hsize' [Fintype ι] (hk : Fintype.card ι = k + 1) (m : ℕ) :
    finrank ℂ (homogeneousSubmodule ι ℂ m) = (m+k).choose k := by
  rw [hsize, hk, show k+1+m-1 = m+k by omega, Nat.choose_symm_add]

lemma finmap {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (V : Submodule ℂ M) :
    (f.comp V.subtype).range = V.map f := by
  rw [LinearMap.range_comp, Submodule.range_subtype]

lemma finiteH [Fintype ι] (m : ℕ) : Module.Finite ℂ (homogeneousSubmodule ι ℂ m) := by
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, Module.Finite.iff_fg]
  exact (Submodule.fg_span (Set.finite_range _)).pow _

lemma lin_size [Fintype ι] (y : ι → A) (hk : Fintype.card ι = k+1) (m : ℕ) :
    finrank ℂ (lin y ^ m : Submodule ℂ A) ≤ (m+k).choose k := by
  rw [← powers, ← finmap, ← hsize' hk]
  have := finiteH (ι := ι) m
  exact LinearMap.finrank_range_le _

lemma lin_eq [Fintype ι] {y : ι → A} (hy : AlgebraicIndependent ℂ y)
    (hk : Fintype.card ι = k+1) (m : ℕ) :
    finrank ℂ (lin y ^ m : Submodule ℂ A) = (m+k).choose k := by
  rw [← powers, ← finmap, ← hsize' hk]
  exact LinearMap.finrank_range_of_inj (fun a b e => Subtype.ext (hy e))

lemma asymp (k : ℕ) :
    Tendsto (fun m : ℕ => ((m+k).choose k : ℝ) / (m:ℝ)^k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) * ((n:ℝ)⁻¹)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)).symm
  have l := (ProbabilityTheory.tendsto_choose_mul_pow_atTop k h).comp
    (tendsto_add_atTop_nat k)
  have b := (h.add ((tendsto_const_nhds (x := (k:ℝ))).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))).pow k
  simp only [mul_zero,add_zero,one_pow] at b l
  simpa only [mul_one] using (l.mul b).congr' (f₂ := fun m : ℕ =>
    ((m+k).choose k : ℝ) / (m:ℝ)^k) (by
      filter_upwards [eventually_gt_atTop 0] with m hm
      simp only [Function.comp_apply,Nat.cast_add]
      rw [← add_mul, mul_pow, ← mul_assoc, mul_assoc _ _ (((m:ℝ)+k)^k), ← mul_pow,
        inv_mul_cancel₀ (by positivity), one_pow, mul_one, inv_pow, div_eq_mul_inv])

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone

lemma height_over_zero {R : Type} [CommRing R] [IsDomain R]
    (P : Ideal (Polynomial R)) [P.IsPrime]
    (hp : ∀ a, Polynomial.C a ∈ P → a = 0) : P.height ≤ 1 := by
  let F := FractionRing R
  let M := (nonZeroDivisors R).map (Polynomial.C : R →+* Polynomial R)
  have hd : Disjoint (M : Set (Polynomial R)) (P : Set _) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (hp a h)
  let : Algebra (Polynomial R) (Polynomial F) := Polynomial.algebra R F
  have : IsLocalization M (Polynomial F) := Polynomial.isLocalization (nonZeroDivisors R) F
  have hi := IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial F) P inferInstance hd
  have le := Ideal.height_le_ringKrullDim_of_isPrime (I := P.map (algebraMap _ (Polynomial F)))
  rw [IsLocalization.height_map_of_disjoint M _ hd] at le
  have e : ringKrullDim (Polynomial F) ≤ 1 := by
    simp
  exact WithBot.coe_le_coe.mp (le.trans e)

variable {ι A : Type} [CommRing A] [Algebra ℂ A]
lemma projected_principal [IsDomain A] [Fintype ι] (y : Option ι → A)
    (hy : AlgebraicIndependent ℂ (y ∘ some)) :
    ∃ G : MvPolynomial (Option ι) ℂ, ∀ p, aeval y p = 0 ↔ G ∣ p := by
  let I := RingHom.ker (aeval (R := ℂ) y).toRingHom
  have hi : I.IsPrime := RingHom.ker_isPrime _
  let e := (optionEquivLeft ℂ ι).symm
  have hl : I.height ≤ 1 := by
    rw [← e.toRingEquiv.height_comap]
    apply height_over_zero
    intro p hp
    have h : ((aeval y).comp (e.toAlgHom.comp (Polynomial.CAlgHom (R := ℂ) (A := MvPolynomial ι ℂ)))) =
        aeval (R := ℂ) (y ∘ some) := by
      ext i
      change aeval y (e (Polynomial.C (X i))) = aeval (y ∘ some) (X i)
      simp [e]
    apply hy
    rw [map_zero, ← h]
    exact hp
  have hp : I.IsPrincipal := by
    rcases eq_or_ne I ⊥ with he|he
    · rw [he]; infer_instance
    apply UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    exact le_antisymm hl (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp he))
  obtain ⟨G,hG⟩ := Submodule.IsPrincipal.principal I
  refine ⟨G,fun p => ?_⟩
  change p ∈ I ↔ _
  rw [hG,Ideal.submodule_span_eq,Ideal.mem_span_singleton]

def Graded (y : ι → A) : Prop :=
  ∀ p : MvPolynomial ι ℂ, aeval y p = 0 → ∀ i, aeval y (homogeneousComponent i p) = 0

lemma graded_generator (y : ι → A) (hy : Graded y) {G : MvPolynomial ι ℂ}
    (hg : ∀ p, aeval y p = 0 ↔ G ∣ p) :
    G.IsHomogeneous G.totalDegree := by
  have eg := (hg G).mpr dvd_rfl
  have z (i : ℕ) (hi : i ≠ G.totalDegree) : homogeneousComponent i G = 0 := by
    by_cases h : G.totalDegree < i
    · exact homogeneousComponent_eq_zero _ _ h
    by_contra he
    obtain ⟨q,hq⟩ := (hg _).mp (hy _ eg i)
    have h₁ : G ≠ 0 := by rintro rfl; exact he (map_zero _)
    have h₂ : q ≠ 0 := by rintro rfl; simp [hq] at he
    have e := (homogeneousComponent_isHomogeneous i G).totalDegree he
    rw [hq, totalDegree_mul_of_isDomain h₁ h₂] at e
    omega
  have e := sum_homogeneousComponent G
  rw [Finset.sum_eq_single_of_mem G.totalDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
    (fun i _ hi => z i hi)] at e
  have h := homogeneousComponent_isHomogeneous G.totalDegree G
  rwa [e] at h

lemma homogeneous_quotient {G q : MvPolynomial ι ℂ} {e m : ℕ}
    (hg : G.IsHomogeneous e) (h : (G*q).IsHomogeneous (m+e)) :
    G*q = G * homogeneousComponent m q := by
  have eq : homogeneousComponent (m+e) (G*q) = G * homogeneousComponent m q := by
    by_cases hm : q.totalDegree < m
    · rw [homogeneousComponent_eq_zero _ _ hm,mul_zero]
      apply homogeneousComponent_eq_zero
      by_cases hz : G = 0
      · simp only [hz,zero_mul,totalDegree_zero]; omega
      have hle := totalDegree_mul G q
      rw [hg.totalDegree hz] at hle
      omega
    calc
      _ = homogeneousComponent (m+e)
          (G * ∑ i ∈ Finset.range (q.totalDegree+1), homogeneousComponent i q) :=
        by rw [sum_homogeneousComponent]
      _ = _ := by
        rw [Finset.mul_sum,map_sum]
        rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
        · exact homogeneousComponent_eq_self (by rw [add_comm];exact hg.mul (homogeneousComponent_isHomogeneous m q))
        · intro j _ hj
          rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
            (hg.mul (homogeneousComponent_isHomogeneous j q))), if_neg (by omega)]
  rwa [homogeneousComponent_eq_self h] at eq

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι A : Type} [CommRing A] [Algebra ℂ A] {k d m e : ℕ}

def Growth (V : Submodule ℂ A) (k d : ℕ) :=
  Tendsto (fun m : ℕ => (finrank ℂ (V^m : Submodule ℂ A) : ℝ) / (m:ℝ)^k)
    atTop (𝓝 ((d:ℝ) / (k.factorial:ℝ)))

lemma shifted {h : ℕ → ℕ} {a : ℝ}
    (hh : Tendsto (fun n : ℕ => (h n:ℝ) / (n:ℝ)^k) atTop (𝓝 a)) (e : ℕ) :
    Tendsto (fun n : ℕ => (h (n+e):ℝ) / (n:ℝ)^k) atTop (𝓝 a) := by
  have hr : Tendsto (fun n : ℕ => ((n+e : ℕ) : ℝ) / (n:ℝ)) atTop (𝓝 1) := by
    have b := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := (e:ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    rw [mul_zero,add_zero] at b
    apply b.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,Nat.cast_add]
    field_simp
  have h := (hh.comp (tendsto_add_atTop_nat e)).mul (hr.pow k)
  rw [one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,div_pow]
  field_simp

lemma compare {V : Submodule ℂ A} (g : Growth V k d)
    (low : ∀ m : ℕ, e * (m+k).choose k ≤ finrank ℂ (V^(m+e) : Submodule ℂ A)) :
    e ≤ d := by
  have b := (tendsto_const_nhds (x := (e:ℝ))).mul (asymp k)
  have h : (e:ℝ) * (1 / k.factorial) ≤ d / (k.factorial:ℝ) :=
    le_of_tendsto_of_tendsto b (shifted g e) (Eventually.of_forall fun m => by
      dsimp only
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast low m) (by positivity))
  rw [← mul_div_assoc, mul_one] at h
  exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < k.factorial)).mp h

lemma choose_gap (k m e : ℕ) :
    (m+(k+1)).choose (k+1) + e*(m+k).choose k ≤ (m+e+(k+1)).choose (k+1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.succ_mul, show m+e.succ+(k+1) = (m+e+(k+1)).succ by omega,
      Nat.choose_succ_succ]
    have h : (m+k).choose k ≤ (m+e+(k+1)).choose k := Nat.choose_le_choose k (by omega)
    rw [Nat.succ_eq_add_one k]
    omega

lemma projection_size [Fintype ι] (hι : Fintype.card ι = k+2) (y : ι → A)
    (G : MvPolynomial ι ℂ) (hG : G.IsHomogeneous e)
    (gen : ∀ p, aeval y p = 0 → G ∣ p) (m : ℕ) :
    e * (m+k).choose k ≤ finrank ℂ (lin y ^ (m+e) : Submodule ℂ A) := by
  let H := homogeneousSubmodule ι ℂ (m+e)
  have : Module.Finite ℂ H := finiteH _
  have : Module.Finite ℂ (homogeneousSubmodule ι ℂ m) := finiteH _
  let f := (aeval y).toLinearMap.comp H.subtype
  let g := LinearMap.mulLeft ℂ G
  have hle : f.ker.map H.subtype ≤ (homogeneousSubmodule ι ℂ m).map g := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq⟩ := gen p hp
    have hm := (mem_homogeneousSubmodule _ _).mp p.property
    rw [hq] at hm
    refine ⟨_,homogeneousComponent_mem m q,?_⟩
    change G * homogeneousComponent m q = p.val
    rw [hq,← homogeneous_quotient hG hm]
  have h := (Submodule.finrank_mono hle).trans
    (Submodule.finrank_map_le g (homogeneousSubmodule ι ℂ m))
  rw [← finmap,LinearMap.finrank_range_of_inj (f := H.subtype.comp f.ker.subtype)
    (fun a b e => Subtype.ext (Subtype.ext e)),hsize' (k := k+1) hι] at h
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have he : f.range = lin y ^ (m+e) := by unfold f;rw [finmap];exact powers _ _
  rw [he, show finrank ℂ H = (m+e+(k+1)).choose (k+1) from hsize' hι (m+e)] at hr
  have := choose_gap k m e
  omega

variable {V : Submodule ℂ A}
lemma degree_bound [Fintype ι] (hv : V.FG) (g : Growth V k d)
    (hι : Fintype.card ι = k+2) (y : ι → A) (hy : ∀ i, y i ∈ V)
    (G : MvPolynomial ι ℂ) (hG : G.IsHomogeneous e)
    (gen : ∀ p, aeval y p = 0 → G ∣ p) : e ≤ d := by
  apply compare g
  intro m
  have : Module.Finite ℂ (V^(m+e) : Submodule ℂ A) := Module.Finite.iff_fg.mpr (hv.pow _)
  have hs : lin y ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr hy)
  apply (projection_size hι y G hG gen m).trans
  apply Submodule.finrank_mono
  exact pow_le_pow_left' hs _

lemma projected_equation [IsDomain A] [Fintype ι] (hv : V.FG) (g : Growth V k d)
    (hι : Fintype.card ι = k+1) (y : Option ι → A) (hy : ∀ i, y i ∈ V)
    (hi : AlgebraicIndependent ℂ (y ∘ some)) (hg : Graded y) :
    ∃ G : MvPolynomial (Option ι) ℂ, G ≠ 0 ∧ G.IsHomogeneous G.totalDegree ∧
      G.totalDegree ≤ d ∧ ∀ p, aeval y p = 0 ↔ G ∣ p := by
  obtain ⟨G,hG⟩ := projected_principal y hi
  have h := graded_generator y hg hG
  have hb := fun {e} (he : G.IsHomogeneous e) =>
    degree_bound hv g (by rw [Fintype.card_option,hι]) y hy G he (fun p => (hG p).mp)
  refine ⟨G,?_,h,hb h,hG⟩
  rintro rfl
  exact Nat.not_succ_le_self d (hb (isHomogeneous_zero _ _ _))

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι A : Type} [CommRing A] [Algebra ℂ A]

lemma poly_entry (y z : ι → A) (p : MvPolynomial ι ℂ) (L : A →ₗ[ℂ] ℂ) :
    ∃ q : Polynomial ℂ, ∀ t, q.eval t = L (aeval (fun i => y i + t • z i) p) := by
  induction p using MvPolynomial.induction_on generalizing L with
  | C a => exact ⟨Polynomial.C (L (algebraMap ℂ A a)), fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp L
    obtain ⟨Q,hQ⟩ := hq L
    exact ⟨P+Q,fun t => by simp [hP,hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp (L.comp (LinearMap.mulRight ℂ (y i)))
    obtain ⟨Q,hQ⟩ := hp (L.comp (LinearMap.mulRight ℂ (z i)))
    exact ⟨P+Polynomial.X*Q,fun t => by
      simp [hP,hQ,mul_add]⟩

lemma moving_injective {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (f : ℂ → E →ₗ[ℂ] A) (h : Function.Injective (f 0))
    (hp : ∀ x (L : A →ₗ[ℂ] ℂ), ∃ q : Polynomial ℂ, ∀ t, q.eval t = L (f t x)) :
    ∀ᶠ t in cofinite, Function.Injective (f t) := by
  classical
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (f 0) (LinearMap.ker_eq_bot.mpr h)
  let b := finBasis ℂ E
  choose q hq using fun i j => hp (b j) ((b.coord i).comp g)
  let M := Matrix.of q
  have eq (t : ℂ) : Polynomial.eval t M.det = LinearMap.det (g.comp (f t)) := by
    change Polynomial.evalRingHom t M.det = _
    rw [RingHom.map_det,← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact hq i j t
  have hn : M.det ≠ 0 := by
    intro he
    have h := eq 0
    simp [he,hg] at h
  have : ∀ᶠ t in cofinite, M.det.eval t ≠ 0 := by
    rw [eventually_cofinite]
    simpa [Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hn
  filter_upwards [this] with t ht
  rw [eq] at ht
  intro x y e
  exact
    (show Function.Injective (g.comp (f t)) from LinearMap.ker_eq_bot.mp <|
      (LinearMap.isUnit_iff_ker_eq_bot _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr ht))) (congrArg g e)

lemma moving_kernel (y z : ι → A) (U : Submodule ℂ (MvPolynomial ι ℂ))
    [FiniteDimensional ℂ U] (hi : ∀ p ∈ U, aeval y p = 0 → p = 0) :
    ∀ᶠ t : ℂ in cofinite, ∀ p ∈ U, aeval (fun i => y i + t • z i) p = 0 → p = 0 := by
  let f := fun (t : ℂ) => (aeval (fun i => y i + t • z i)).toLinearMap.comp U.subtype
  have h : Function.Injective (f 0) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p he
    apply Subtype.ext
    exact hi p p.property (by simpa [f] using he)
  filter_upwards [moving_injective f h (fun x => poly_entry y z x)] with t ht
  exact fun p hp e => congrArg Subtype.val ((injective_iff_map_eq_zero _).mp ht ⟨p,hp⟩ e)

lemma cc_forall {p : ℂ → ℕ → Prop} (h : ∀ n, ∀ᶠ t in cocountable, p t n) :
    ∀ᶠ t in cocountable, ∀ n, p t n := by
  simp only [Filter.Eventually, mem_cocountable] at h ⊢
  apply (Set.countable_iUnion h).mono
  intro t ht
  exact Set.mem_iUnion.mpr (not_forall.mp ht)

lemma cc_exists {p : ℂ → Prop} (h : ∀ᶠ t in cocountable, p t) : ∃ t, p t := by
  by_contra! hn
  rw [Filter.Eventually,mem_cocountable] at h
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  apply Set.not_countable_univ (α := ℂ)
  simpa [hn] using h

lemma moving_independent [Fintype ι] (y z : ι → A) (hi : AlgebraicIndependent ℂ y) :
    ∀ᶠ t : ℂ in cocountable, AlgebraicIndependent ℂ (fun i => y i + t • z i) := by
  have h : ∀ᶠ t : ℂ in cocountable, ∀ m : ℕ, ∀ p ∈ restrictTotalDegree ι ℂ m,
      aeval (fun i => y i + t • z i) p = 0 → p = 0 := by
    apply cc_forall
    intro m
    rw [Filter.Eventually,mem_cocountable]
    exact (eventually_cofinite.mp (moving_kernel y z (restrictTotalDegree ι ℂ m)
      (fun p _ => algebraicIndependent_iff.mp hi p))).countable
  filter_upwards [h] with t ht
  exact algebraicIndependent_iff.mpr fun p => ht _ p ((mem_restrictTotalDegree _ _ _).mpr le_rfl)

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι A : Type} [CommRing A] [Algebra ℂ A] {k d m : ℕ}
lemma eval_scale {p : MvPolynomial ι ℂ} (hp : p.IsHomogeneous m) (x : ι → ℂ) (t : ℂ) :
    eval (t • x) p = t^m * eval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ h k => rw [map_add,h,k,map_add,mul_add]
  | monomial d c hc =>
    have he : d.degree = m := by rw [Finsupp.degree_eq_weight_one];exact hc
    simp only [eval_monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finsupp.prod,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← he,Finsupp.degree_apply]
    ring

def ConePoint (V : Submodule ℂ A) (L : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ {σ : Type} (u : σ → A), (∀ i, u i ∈ V) →
    ∀ p : MvPolynomial σ ℂ, aeval u p = 0 → eval (L ∘ u) p = 0

def ConeGraded (V : Submodule ℂ A) : Prop :=
  ∀ {σ : Type} (u : σ → A), (∀ i, u i ∈ V) → Graded u

lemma unique_full (y : ι → A) {G : MvPolynomial ι ℂ} (hG : G ≠ 0)
    (he : G.totalDegree = d) (gen : ∀ p, aeval y p = 0 → G ∣ p)
    (a : ι → ℂ) (ha : eval a G ≠ 0)
    {p : MvPolynomial ι ℂ} (hp : p.IsHomogeneous d) (hz : eval a p = 0)
    (h : aeval y p = 0) : p = 0 := by
  by_contra hn
  obtain ⟨q,rfl⟩ := gen p h
  have hq : q ≠ 0 := right_ne_zero_of_mul hn
  have e := hp.totalDegree hn
  rw [totalDegree_mul_of_isDomain hG hq,he] at e
  rw [map_mul,mul_eq_zero] at hz
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
  have hz' := hz.resolve_left ha
  rw [hc,eval_C] at hz'
  exact hq (hc.trans (by rw [hz',map_zero]))

variable [Fintype ι] [IsDomain A] {V : Submodule ℂ A}
theorem inner_degree (hv : V.FG) (g : Growth V k d) (hgr : ConeGraded V)
    (hι : Fintype.card ι = k+1) (y : Option ι → A) (hy : ∀ i, y i ∈ V)
    (hi : AlgebraicIndependent ℂ (y ∘ some))
    {L : A →ₗ[ℂ] ℂ} (hl : ConePoint V L) {w : A} (hw : w ∈ V) (hw1 : L w = 1)
    (hbase : ∀ i, L (y i) = 0) :
    ∃ G : MvPolynomial (Option ι) ℂ, G ≠ 0 ∧ G.IsHomogeneous G.totalDegree ∧
      G.totalDegree < d ∧ ∀ p, aeval y p = 0 ↔ G ∣ p := by
  obtain ⟨G,hG,hh,hd,gen⟩ := projected_equation hv g hι y hy hi (hgr y hy)
  refine ⟨G,hG,hh,lt_of_le_of_ne hd ?_,gen⟩
  intro he
  obtain ⟨a,ha⟩ : ∃ a, eval a G ≠ 0 := by
    by_contra! h
    exact hG (MvPolynomial.funext fun x => by rw [h,map_zero])
  let z := fun i => a i • w
  let H := homogeneousSubmodule (Option ι) ℂ d
  let U := H ⊓ LinearMap.ker (aeval a).toLinearMap
  have : Module.Finite ℂ H := finiteH _
  have : Module.Finite ℂ U := Submodule.finiteDimensional_of_le (show U ≤ H from inf_le_left)
  have inj := moving_kernel y z U (fun p hp =>
    unique_full y hG he (fun p => (gen p).mp) a ha
      ((mem_homogeneousSubmodule _ _).mp hp.1) (by simpa using hp.2))
  have inj' : ∀ᶠ t : ℂ in cocountable, t ≠ 0 ∧
      ∀ p ∈ U, aeval (fun i => y i + t • z i) p = 0 → p = 0 := by
    rw [Filter.Eventually,mem_cocountable]
    exact (eventually_cofinite.mp ((eventually_cofinite_ne (0:ℂ)).and inj)).countable
  obtain ⟨t,⟨ht,hker⟩,hind⟩ := cc_exists (inj'.and (moving_independent (y ∘ some) (z ∘ some) hi))
  let u := fun i => y i + t • z i
  have hu (i) : u i ∈ V := V.add_mem (hy i) (V.smul_mem t (V.smul_mem _ hw))
  obtain ⟨P,hP,hph,hpd,hgen⟩ := projected_equation hv g hι u hu hind (hgr u hu)
  let Q := P * X none ^ (d-P.totalDegree)
  have hq : Q.IsHomogeneous d := by
    simpa [Nat.add_sub_of_le hpd] using hph.mul (isHomogeneous_X_pow (R := ℂ) none (d-P.totalDegree))
  have hz : aeval u Q = 0 := (hgen Q).mpr (dvd_mul_right ..)
  have eb : L ∘ u = t • a := by ext i; simp [u,z,hbase,hw1]
  have ez := hl u hu Q hz
  rw [eb,eval_scale hq,mul_eq_zero] at ez
  apply mul_ne_zero hP (pow_ne_zero _ (X_ne_zero none))
  apply hker Q _ hz
  exact ⟨(mem_homogeneousSubmodule _ _).mpr hq, by
    exact ez.resolve_left (pow_ne_zero _ ht)⟩

end LargeCone
end


/-! Linear Noether normalization via minimal reductions of the space of generators. -/
open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι A : Type} [CommRing A] [Algebra ℂ A] {r m k d : ℕ} {U V W : Submodule ℂ A}

lemma aeval_line {p : MvPolynomial ι ℂ} (hp : p.IsHomogeneous m) (a : ι → ℂ) (w : A) :
    aeval (fun i => a i • w) p = eval a p • w^m := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ h k => rw [map_add,h,k,map_add,add_smul]
  | monomial d c hc =>
    have he : d.degree = m := by rw [Finsupp.degree_eq_weight_one];exact hc
    simp only [aeval_monomial,eval_monomial,mul_pow,Finsupp.prod,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,← he,Finsupp.degree_apply,Algebra.smul_def, map_mul,map_prod,map_pow]
    ring

lemma subst_mem {y : ι → A} (hy : ∀ i, y i ∈ W)
    {p : MvPolynomial ι ℂ} (hp : p ∈ homogeneousSubmodule ι ℂ m) :
    aeval y p ∈ (W^m : Submodule ℂ A) := by
  have h : lin y ≤ W := Submodule.span_le.mpr (Set.range_subset_iff.mpr hy)
  apply (show (lin y)^m ≤ W^m from pow_le_pow_left' h _)
  rw [← powers]
  exact ⟨p,hp,rfl⟩

lemma subst_diff {y z : ι → A} (hy : ∀ i, y i ∈ W) (hz : ∀ i, z i ∈ W)
    (hd : ∀ i, y i - z i ∈ U)
    {p : MvPolynomial ι ℂ} (hp : p ∈ homogeneousSubmodule ι ℂ (m+1)) :
    aeval y p - aeval z p ∈ (U * W^m : Submodule ℂ A) := by
  induction m generalizing p with
  | zero =>
    rw [pow_zero,mul_one]
    rw [zero_add,homogeneousSubmodule_one_eq_span_X] at hp
    induction hp using Submodule.span_induction with
    | mem _ hx => obtain ⟨i,rfl⟩ := hx;simpa using hd i
    | zero => simp
    | add p q _ _ h k => rw [map_add,map_add,add_sub_add_comm]; exact U.add_mem h k
    | smul a x _ h => rw [map_smul,map_smul,← smul_sub]; exact U.smul_mem a h
  | succ m ih =>
    rw [← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx v hv
      have h : aeval y v - aeval z v ∈ U := by
        rw [homogeneousSubmodule_one_eq_span_X] at hv
        induction hv using Submodule.span_induction with
        | mem _ he => obtain ⟨i,rfl⟩ := he;simpa using hd i
        | zero => simp
        | add p q _ _ h k => rw [map_add,map_add,add_sub_add_comm]; exact U.add_mem h k
        | smul a x _ h => rw [map_smul,map_smul,← smul_sub]; exact U.smul_mem a h
      rw [map_mul,map_mul,show aeval y x * aeval y v - aeval z x * aeval z v =
        (aeval y v - aeval z v) * aeval y x + (aeval y x - aeval z x) * aeval z v by ring]
      refine Submodule.add_mem _ (Submodule.mul_mem_mul h (subst_mem hy hx)) ?_
      rw [pow_succ,← mul_assoc]
      exact Submodule.mul_mem_mul (ih hx) (by simpa using subst_mem hz hv)
    · intro x v h k;rw [map_add,map_add,add_sub_add_comm];exact Submodule.add_mem _ h k

lemma basis_lin (b : Basis ι ℂ W) : lin (W.subtype ∘ b) = W := by
  unfold lin
  rw [Set.range_comp,← Submodule.map_span,b.span_eq, Submodule.map_subtype_top]

lemma drop [Nontrivial A] (b : Basis ι ℂ W) {p : MvPolynomial ι ℂ}
    (hp : p.IsHomogeneous m) (hp0 : p ≠ 0) (he : aeval (W.subtype ∘ b) p = 0) :
    ∃ (U : Submodule ℂ A) (j : ℕ), U < W ∧ W^(j+1) ≤ U * W^j := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, eval a p ≠ 0 := by
    by_contra! h
    exact hp0 (MvPolynomial.funext fun x => by rw [h,map_zero])
  cases m with
  | zero =>
    have h := totalDegree_eq_zero_iff_eq_C.mp (hp.totalDegree hp0)
    rw [h,aeval_C] at he
    have hc : coeff 0 p = 0 := (algebraMap ℂ A).injective (he.trans (map_zero _).symm)
    exact (hp0 (h.trans (by rw [hc,map_zero]))).elim
  | succ j =>
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      apply ha
      have he' := eval_scale hp a 0
      rw [show (0:ℂ) • a = a by ext i; simp [h],zero_pow (by omega),zero_mul] at he'
      exact he'
    let L := b.constr ℂ a
    let w : W := (a i)⁻¹ • b i
    have hw : L w = 1 := by simp [w,L,hi]
    let U := L.ker.map W.subtype
    have hu : U < W := by
      have hl : L.ker < ⊤ := lt_top_iff_ne_top.mpr (fun h => by
        have hz : w ∈ L.ker := h.symm ▸ Submodule.mem_top
        exact one_ne_zero (hw.symm.trans hz))
      simpa using (Submodule.map_lt_map_iff_of_injective W.subtype_injective).mpr hl
    refine ⟨U,j,hu,?_⟩
    let y := W.subtype ∘ b
    let z := fun i => a i • (w:A)
    have hy (i) : y i ∈ W := (b i).property
    have hz (i) : z i ∈ W := W.smul_mem _ w.property
    have hdiff (i) : y i - z i ∈ U := by
      refine ⟨b i - a i • w,?_,rfl⟩
      change L (b i - a i • w) = 0;rw [map_sub,map_smul,hw]
      simp [L]
    have hpow : (w:A)^(j+1) ∈ U * W^j := by
      have ht := subst_diff hy hz hdiff ((mem_homogeneousSubmodule _ _).mpr hp)
      change aeval y p - aeval (fun i => a i • (w:A)) p ∈ _ at ht
      rw [aeval_line hp,show aeval y p = 0 from he,zero_sub,Submodule.neg_mem_iff] at ht
      simpa [smul_smul,ha] using (U * W^j).smul_mem (eval a p)⁻¹ ht
    intro x hx
    have hx' : x ∈ (lin y)^(j+1) := by rw [show lin y = W from basis_lin b];exact hx
    rw [← powers] at hx'
    obtain ⟨q,hq,rfl⟩ := hx'
    have hd := subst_diff hy hz hdiff hq
    have hs := (U * W^j).smul_mem (eval a q) hpow
    rw [← aeval_line ((mem_homogeneousSubmodule _ _).mp hq)] at hs
    exact (sub_add_cancel (aeval y q) (aeval z q)) ▸ (U * W^j).add_mem hd hs

def Reduces (W V : Submodule ℂ A) : Prop :=
  W ≤ V ∧ ∃ t : ℕ, V^(t+1) ≤ W * V^t

lemma reductions_bound {t : ℕ} (ht : V^(t+1) ≤ W * V^t) (m : ℕ) :
    V^(m+t) ≤ W^m * V^t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' W, mul_assoc, show m.succ+t = m+(t+1) by omega, pow_add]
    calc
      _ ≤ V^m * (W * V^t) := mul_le_mul_right ht _
      _ = W * V^(m+t) := by rw [pow_add,mul_left_comm]
      _ ≤ _ := mul_le_mul_right ih _

lemma Reduces.step (h : Reduces W V)
    (hu : U ≤ W) (hj : W^(m+1) ≤ U * W^m) : Reduces U V := by
  obtain ⟨t,ht⟩ := h.2
  refine ⟨hu.trans h.1,m+t,?_⟩
  rw [show m+t+1 = (m+1)+t by omega]
  refine (reductions_bound ht _).trans ?_
  rw [pow_add V m]
  exact (mul_le_mul_left hj (V^t)).trans (by rw [mul_assoc];exact mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' h.1 m) _) _)


theorem linear_normalization [Nontrivial A] (hv : V.FG) (hg : ConeGraded V) :
    ∃ (s : ℕ) (y : Fin s → A), Reduces (lin y) V ∧ AlgebraicIndependent ℂ y := by
  classical
  have hex : ∃ r, ∃ W, Reduces W V ∧ finrank ℂ W = r :=
    ⟨_,V,⟨le_rfl,0,by simp⟩,rfl⟩
  obtain ⟨W,hw,hw'⟩ := Nat.find_spec hex
  have : Module.Finite ℂ W := Module.Finite.iff_fg.mpr (hv.of_le hw.1)
  let b := finBasis ℂ W
  let y := W.subtype ∘ b
  refine ⟨_,y,by rw [show lin y = W from basis_lin b];exact hw,algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  have hz (i : ℕ) : homogeneousComponent i p = 0 := by
    by_contra hn
    obtain ⟨U,j,hu,hj⟩ := drop b (homogeneousComponent_isHomogeneous i p) hn
      (hg y (fun i => hw.1 (b i).property) p hp i)
    have hlt := Submodule.finrank_lt_finrank_of_lt hu
    rw [hw'] at hlt
    exact Nat.not_lt_of_le (Nat.find_min' hex ⟨U,hw.step hu.le hj,rfl⟩) hlt
  rw [← sum_homogeneousComponent p]
  simp [hz]

open scoped Pointwise in
lemma product_rank (U W : Submodule ℂ A) [Module.Finite ℂ U] [Module.Finite ℂ W] :
    finrank ℂ (U*W : Submodule ℂ A) ≤ finrank ℂ U * finrank ℂ W := by
  let f := U.subtype ∘ finBasis ℂ U
  let g := W.subtype ∘ finBasis ℂ W
  let h := fun i : Fin (finrank ℂ U) × Fin (finrank ℂ W) => f i.1 * g i.2
  have he : lin h = U * W := by
    have hs : range h = range f * range g := (Set.range_smul_range f g).symm
    rw [lin,hs,← Submodule.span_mul_span]
    exact congrArg₂ (· * ·) (basis_lin (finBasis ℂ U)) (basis_lin (finBasis ℂ W))
  rw [← he]
  have hh := finrank_range_le_card (R := ℂ) h
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact hh

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι A : Type} [CommRing A] [Algebra ℂ A] {k d m : ℕ} {V : Submodule ℂ A}

lemma finite_lin [Fintype ι] (y : ι → A) : (lin y).FG :=
  Submodule.fg_span (Set.finite_range _)

lemma small_rank [Fintype ι] (y : ι → A) (hc : Fintype.card ι ≤ k+1) (m : ℕ) :
    finrank ℂ (lin y ^ m : Submodule ℂ A) ≤ (m+k).choose k := by
  have := finiteH (ι := ι) m
  rw [← powers]
  refine (Submodule.finrank_map_le _ _).trans ?_
  rw [hsize, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose _ (by omega)

lemma reduced_card [Fintype ι] (hv : V.FG) (g : Growth V (k+1) d) (hd : 0 < d)
    {y : ι → A} (hy : Reduces (lin y) V) : k + 2 ≤ Fintype.card ι := by
  by_contra! hl
  obtain ⟨t,ht⟩ := hy.2
  have : Module.Finite ℂ (V^t : Submodule ℂ A) := Module.Finite.iff_fg.mpr (hv.pow t)
  let C := finrank ℂ (V^t : Submodule ℂ A)
  have ub (m : ℕ) : finrank ℂ (V^(m+t) : Submodule ℂ A) ≤ (m+k).choose k * C := by
    have : Module.Finite ℂ (lin y^m : Submodule ℂ A) :=
      Module.Finite.iff_fg.mpr ((finite_lin y).pow m)
    have : Module.Finite ℂ (lin y^m * V^t : Submodule ℂ A) :=
      Module.Finite.iff_fg.mpr (((finite_lin y).pow m).mul (hv.pow t))
    exact (Submodule.finrank_mono (reductions_bound ht m)).trans
      ((product_rank _ _).trans (Nat.mul_le_mul_right _ (small_rank y (by omega) m)))
  have h := ((asymp k).mul (tendsto_const_nhds (x := (C:ℝ)))).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  have hx : (d : ℝ) / (k+1).factorial ≤ 0 := by
    apply le_of_tendsto_of_tendsto (shifted g t) h
    filter_upwards with m
    dsimp only [Function.comp_apply]
    rw [pow_succ, ← div_div,← div_eq_mul_inv,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast ub m) (by positivity)) (by positivity)
  exact (not_lt_of_ge hx) (by positivity)

theorem cone_coordinates [Nontrivial A] (hv : V.FG) (g : Growth V k d) (hd : 0 < d)
    (hk : 0 < k) (hg : ConeGraded V) :
    ∃ y : Fin (k+1) → A, (∀ i, y i ∈ V) ∧ AlgebraicIndependent ℂ y := by
  obtain ⟨s,y,hy,hi⟩ := linear_normalization hv hg
  have hl : k+1 ≤ s := by
    cases k with
    | zero => omega
    | succ k => simpa only [Fintype.card_fin] using reduced_card hv g hd hy
  refine ⟨y ∘ Fin.castLE hl,?_,hi.comp _ (Fin.castLE_injective hl)⟩
  exact fun i => hy.1 (Submodule.subset_span ⟨_,rfl⟩)

theorem no_extra [Fintype ι] (hv : V.FG) (g : Growth V k d) (hc : Fintype.card ι = k+2)
    (y : ι → A) (hy : ∀ i, y i ∈ V) : ¬ AlgebraicIndependent ℂ y := by
  intro hi
  apply Nat.not_succ_le_self d
  refine degree_bound hv g hc y hy 0 (isHomogeneous_zero _ _ _) ?_
  intro p he
  rw [algebraicIndependent_iff.mp hi p he]

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι K : Type} [Field K] [Algebra ℂ K]

lemma smooth_lift {B D : Type} [CommRing B] [CommRing D] [Algebra ℂ B] [Algebra ℂ D]
    [Algebra B K] [IsScalarTower ℂ B K] [Algebra.FormallySmooth B K]
    (π : D →ₐ[ℂ] K) (hs : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π.toRingHom))
    (φ : B →ₐ[ℂ] D) (he : ∀ x, π (φ x) = algebraMap B K x) :
    ∃ f : K →ₐ[ℂ] D, (∀ x, π (f x) = x) ∧ ∀ b, f (algebraMap B K b) = φ b := by
  let _ : Algebra B D := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ B D := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  let g : D →ₐ[B] K := { π.toRingHom with commutes' := he }
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B K) g hs hn
  exact ⟨l.restrictScalars ℂ,fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply _ g hs hn x, fun b => l.commutes b⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma lift_tuple [Algebra.EssFiniteType ℂ K]
    {D : Type} [CommRing D] [Algebra ℂ D]
    (π : D →ₐ[ℂ] K) (hs : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π.toRingHom))
    {x : ι → K} (hi : AlgebraicIndependent ℂ x) (y : ι → D) (hy : ∀ i, π (y i) = x i) :
    ∃ f : K →ₐ[ℂ] D, (∀ t, π (f t) = t) ∧ ∀ i, f (x i) = y i := by
  let B := Algebra.adjoin ℂ (range x)
  let E := IntermediateField.adjoin ℂ (range x)
  have : Algebra.EssFiniteType E K := .of_comp ℂ _ _
  have : Algebra.FormallySmooth B E := .of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallySmooth B K := .comp B E K
  let e := hi.aevalEquiv
  let φ : B →ₐ[ℂ] D := (aeval y).comp e.symm.toAlgHom
  have he : π.comp (aeval y) = aeval (R := ℂ) x := by ext i; simp [hy]
  have he' (p : MvPolynomial ι ℂ) : algebraMap B K (e p) = aeval x p := rfl
  have eq (p : MvPolynomial ι ℂ) : φ (e p) = aeval y p := by simp [φ]
  obtain ⟨f,hf,h⟩ := smooth_lift π hs hn φ (fun b => by
    obtain ⟨p,rfl⟩ := e.surjective b
    rw [eq,he']
    exact AlgHom.congr_fun he p)
  refine ⟨f,hf,fun i => ?_⟩
  have hh := h (e (X i))
  rwa [he',eq,aeval_X,aeval_X] at hh

open TrivSqZeroExt in
lemma arbitrary_derivation [Algebra.EssFiniteType ℂ K]
    {x : ι → K} (hi : AlgebraicIndependent ℂ x) (u : ι → K) :
    ∃ D : Derivation ℂ K K, ∀ i, D (x i) = u i := by
  let π := fstHom ℂ K K
  let y := fun i => (inl (M := K) (x i) + inr (u i) : TrivSqZeroExt K K)
  have hn : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2,kerIdeal_sq K K⟩
  obtain ⟨f,hf,h⟩ := lift_tuple π (fun x => ⟨inl x,rfl⟩) hn hi y (by simp [π,y])
  change ∀ t, (f t).fst = t at hf
  let D : Derivation ℂ K K :=
    { toLinearMap := ((sndHom K K).restrictScalars ℂ).comp f.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := by
        intro a b
        change (f (a*b)).snd = a • (f b).snd + b • (f a).snd
        rw [map_mul,snd_mul,hf,hf]
        simp [mul_comm] }
  refine ⟨D,fun i => ?_⟩
  change (f (x i)).snd = u i
  simp [h,y]

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι σ K : Type} [Field K] [Algebra ℂ K] {m r d : ℕ}

def grad (x : ι → K) (p : MvPolynomial ι ℂ) : ι → K :=
  fun i => aeval x (pderiv i p)

lemma grad_C (x : ι → K) (a : ℂ) : grad x (C a) = 0 := by ext; simp [grad]
lemma grad_X [DecidableEq ι] (x : ι → K) (i : ι) :
    grad x (X i) = Pi.single i 1 := by
  ext j
  by_cases h : i = j
  · subst j;simp [grad]
  simp [grad,pderiv_X_of_ne h,Pi.single_eq_of_ne (Ne.symm h)]

lemma grad_add (x : ι → K) (p q : MvPolynomial ι ℂ) :
    grad x (p+q) = grad x p + grad x q := by ext; simp [grad]

lemma grad_mul (x : ι → K) (p q : MvPolynomial ι ℂ) :
    grad x (p*q) = aeval x p • grad x q + aeval x q • grad x p := by
  ext; simp [grad]

lemma chain {M : Type} [AddCommGroup M] [Module K M] [Fintype ι] (x : ι → K)
    (f : MvPolynomial ι ℂ → M) (hc : ∀ c, f (C c) = 0) (ha : ∀ a b, f (a+b) = f a + f b)
    (hm : ∀ a b, f (a*b) = aeval x a • f b + aeval x b • f a)
    (p : MvPolynomial ι ℂ) :
    Fintype.linearCombination K (fun i => f (X i)) (grad x p) = f p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => rw [hc,grad_C,map_zero]
  | add p q hp hq => rw [ha,grad_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [hm,grad_mul,map_add,map_smul,map_smul,hp,grad_X]
    simp [Fintype.linearCombination_apply,Pi.single_apply]
lemma nested (x : σ → K) (Y : ι → MvPolynomial σ ℂ) (p : MvPolynomial ι ℂ) :
    aeval x (aeval Y p) = aeval (fun i => aeval x (Y i)) p := aeval_bind₁ x Y p


lemma chain_rule [Fintype ι] (x : σ → K) (Y : ι → MvPolynomial σ ℂ)
    (p : MvPolynomial ι ℂ) :
    Fintype.linearCombination K (fun i => grad x (Y i))
      (grad (fun i => aeval x (Y i)) p) = grad x (aeval Y p) := by
  have h := chain (fun i => aeval x (Y i)) (fun q => grad x (aeval Y q))
    (fun c => by simp [grad_C]) (fun a b => by rw [map_add,grad_add])
    (fun a b => by rw [map_mul,grad_mul,nested,nested]) p
  simpa only [aeval_X] using h

lemma chain_D [Fintype ι] (x : ι → K) (D : Derivation ℂ K K) (p : MvPolynomial ι ℂ) :
    Fintype.linearCombination K (fun i => D (x i)) (grad x p) = D (aeval x p) := by
  have h := chain x (fun q => D (aeval x q)) (fun c => by simp)
    (fun a b => by rw [map_add,map_add]) (fun a b => by rw [map_mul,D.leibniz]) p
  simpa only [aeval_X] using h

lemma grad_ne [Fintype ι] {x : ι → K} {P : MvPolynomial ι ℂ} (hp : P ≠ 0)
    (hh : P.IsHomogeneous P.totalDegree) (hz : aeval x P = 0)
    (hmin : ∀ q : MvPolynomial ι ℂ, q.IsHomogeneous q.totalDegree → q ≠ 0 →
      aeval x q = 0 → P.totalDegree ≤ q.totalDegree) : grad x P ≠ 0 := by
  intro h
  have hn : P.totalDegree ≠ 0 := by
    intro he
    have hc := totalDegree_eq_zero_iff_eq_C.mp he
    rw [hc,aeval_C] at hz
    have h' : coeff 0 P = 0 := (algebraMap ℂ K).injective (hz.trans (map_zero _).symm)
    exact hp (hc.trans (by rw [h',map_zero]))
  have hall (i : ι) : pderiv i P = 0 := by
    by_contra hi
    have hq := hh.pderiv (i := i)
    have ht := hq.totalDegree hi
    have := hmin _ (ht.symm ▸ hq) hi (congrFun h i)
    omega
  have he := hh.sum_X_mul_pderiv
  simp [hall,nsmul_eq_mul,hn,hp] at he

lemma relation [Fintype ι] {x : ι → K} (hg : Graded x)
    (hn : ¬ AlgebraicIndependent ℂ x) :
    ∃ p : MvPolynomial ι ℂ, aeval x p = 0 ∧ grad x p ≠ 0 := by
  classical
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨p,hp,hne⟩ := hn
  have hex : ∃ m, ∃ q : MvPolynomial ι ℂ, q.IsHomogeneous m ∧ q ≠ 0 ∧ aeval x q = 0 := by
    by_contra! h
    apply hne
    rw [← sum_homogeneousComponent p]
    exact Finset.sum_eq_zero (fun i _ => by
      by_contra hq
      exact h i _ (homogeneousComponent_isHomogeneous i p) hq (hg p hp i))
  obtain ⟨q,hq,h0,he⟩ := Nat.find_spec hex
  have ht := hq.totalDegree h0
  refine ⟨q,he,grad_ne h0 (ht.symm ▸ hq) he (fun r hr hn hx => ?_)⟩
  exact ht.le.trans (Nat.find_min' hex ⟨r,hr,hn,hx⟩)

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {σ K M : Type} [Field K] [AddCommGroup M] [Module K M] {b : ℕ}

/-- Add one functional to a surjective test if its kernel is too large. -/
lemma enlarge (T : M →ₗ[K] (Fin b → K)) (hs : Function.Surjective T)
    (U : Submodule K M) (h : ¬ T.ker ≤ U) :
    ∃ f : M →ₗ[K] K, U ≤ f.ker ∧ Function.Surjective (f.prod T) := by
  obtain ⟨v,hv,hn⟩ := SetLike.not_le_iff_exists.mp h
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨f,?_,?_⟩
  · intro x hx
    change f x = 0
    have hfx : f x ∈ U.map f := ⟨x,hx,rfl⟩
    rwa [he,Submodule.mem_bot] at hfx
  · rintro ⟨a,z⟩
    obtain ⟨w,hw⟩ := hs z
    refine ⟨w + ((a-f w)/f v) • v,?_⟩
    change T v = 0 at hv
    ext <;> simp [hw,hv,div_mul_cancel₀ _ hf]

lemma choose_span_basis {α : Type} {S : Set α} (T : α → M)
    (hs : Submodule.span K (T '' S) = ⊤) (hc : finrank K M = b) [Module.Finite K M] :
    ∃ y : Fin b → α, (∀ i, y i ∈ S) ∧ LinearIndependent K (T ∘ y) ∧
      Submodule.span K (range (T ∘ y)) = ⊤ := by
  have h := Submodule.exists_fun_fin_finrank_span_eq K (T '' S)
  rw [hs,finrank_top,hc] at h
  obtain ⟨f,hf,he,hi⟩ := h
  choose y hy hfy using hf
  have eq : T ∘ y = f := funext hfy
  exact ⟨y,hy,by rw [eq];exact hi, by rw [eq];exact he⟩

lemma pick_projection {α : Type} {S : Set α} (T : α → K × (Fin b → K))
    (hs : Submodule.span K (T '' S) = ⊤) :
    ∃ y : Option (Fin b) → α, (∀ i, y i ∈ S) ∧
      LinearIndependent K (fun i => (T (y (some i))).2) ∧ LinearIndependent K (T ∘ y) := by
  let g := LinearMap.snd K K (Fin b → K)
  have hh : Submodule.span K ((g ∘ T) '' S) = ⊤ := by
    rw [Set.image_comp,← Submodule.map_span,hs,Submodule.map_top,LinearMap.range_eq_top]
    exact fun x => ⟨(0,x),rfl⟩
  obtain ⟨f,hf,hi,_⟩ := choose_span_basis _ hh (show finrank K (Fin b → K) = b by simp)
  have hl : ¬ Submodule.span K (T '' S) ≤ Submodule.span K (range (T ∘ f)) := by
    rw [hs]
    intro h
    have hm := finrank_range_le_card (R := K) (T ∘ f)
    rw [Set.finrank,top_unique h,finrank_top,finrank_prod] at hm
    simp at hm
  rw [Submodule.span_le] at hl
  obtain ⟨_,⟨z,hz,rfl⟩,hn⟩ := Set.not_subset.mp hl
  exact ⟨fun i => i.elim z f,by rintro (_|i);exact hz;exact hf i,hi,
    linearIndependent_option.mpr ⟨LinearIndependent.of_comp g hi, hn⟩⟩

lemma sum_coords [Fintype σ] [DecidableEq σ] (L : (σ → K) →ₗ[K] M) (v : σ → K) :
    (∑ i, v i • L (Pi.single i 1)) = L v := by
  simpa [Pi.basisFun_apply] using
    congrArg L ((Pi.basisFun K σ).sum_repr v)

lemma span_hyperplane [Fintype σ] [DecidableEq σ] [Algebra ℂ K]
    (x : σ → K) (L : K →ₗ[ℂ] ℂ) (B : (σ → K) →ₗ[K] M) (hs : Function.Surjective B)
    (v : σ → K) (hv : B v = 0)
    (hp : (∑ i, v i * algebraMap ℂ K (L (x i))) ≠ 0)
    (w : MvPolynomial σ ℂ) (hw : w.IsHomogeneous 1) (hl : L (aeval x w) = 1) :
    Submodule.span K ((fun p => B (grad x p)) ''
      {p : MvPolynomial σ ℂ | p.IsHomogeneous 1 ∧ L (aeval x p) = 0}) = ⊤ := by
  let U := Submodule.span K ((fun p => B (grad x p)) ''
      {p : MvPolynomial σ ℂ | p.IsHomogeneous 1 ∧ L (aeval x p) = 0})
  have h (i : σ) :
      B (Pi.single i 1) - algebraMap ℂ K (L (x i)) • B (grad x w) ∈ U := by
    let a := L (x i)
    let p := X i + C (-a) * w
    have he : L (aeval x p) = 0 := by
      simp only [p,map_add,map_mul,aeval_X,aeval_C,← Algebra.smul_def,map_smul,hl]
      simp [a]
    have h' : B (grad x p) ∈ U := Submodule.subset_span ⟨p,⟨(isHomogeneous_X _ _).add
      (hw.C_mul _),he⟩,rfl⟩
    unfold p at h'
    rw [grad_add,grad_mul,grad_C,grad_X] at h'
    rw [aeval_C,smul_zero,add_zero,map_add,map_smul,map_neg,neg_smul,← sub_eq_add_neg] at h'
    exact h'
  have h' : B (grad x w) ∈ U := by
    have ht := U.sum_mem (t := Finset.univ) (fun i _ => U.smul_mem (v i) (h i))
    simp only [smul_sub,smul_smul,Finset.sum_sub_distrib,sum_coords, hv,zero_sub,
      ← Finset.sum_smul,Submodule.neg_mem_iff] at ht
    simpa [smul_smul,hp] using U.smul_mem (∑ i, v i * algebraMap ℂ K (L (x i)))⁻¹ ht
  apply top_unique
  intro a _
  obtain ⟨u,rfl⟩ := hs a
  rw [← sum_coords B u]
  apply U.sum_mem
  intro i _
  apply U.smul_mem
  simpa only [sub_add_cancel] using U.add_mem (h i) (U.smul_mem (algebraMap ℂ K (L (x i))) h')

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {σ ι K : Type} [Field K] [Algebra ℂ K] {k d m : ℕ}

def Perp (x : σ → K) (d : ℕ) : Submodule K (σ → K) :=
  Submodule.span K {v | ∃ p : MvPolynomial σ ℂ, p.IsHomogeneous p.totalDegree ∧
    p.totalDegree < d ∧ aeval x p = 0 ∧ grad x p = v}

def Rich (x : σ → K) [Fintype σ] : Prop :=
  ∀ v : σ → K, v ≠ 0 →
    ∃ (L : K →ₗ[ℂ] ℂ) (w : MvPolynomial σ ℂ), ConePoint (lin x) L ∧
      (∑ i, v i * algebraMap ℂ K (L (x i))) ≠ 0 ∧
      w.IsHomogeneous 1 ∧ L (aeval x w) = 1

lemma lin_eval {y : MvPolynomial σ ℂ} (h : y.IsHomogeneous 1) (x : σ → K) :
    aeval x y ∈ lin x := by
  simpa using subst_mem (y := x) (W := lin x) (fun i => Submodule.subset_span (mem_range_self i))
    ((mem_homogeneousSubmodule _ _).mpr h)

variable [Fintype σ] {x : σ → K}

def testD (x : σ → K) (D : ι → Derivation ℂ K K) : (σ → K) →ₗ[K] (ι → K) :=
  LinearMap.pi fun i => Fintype.linearCombination K (fun j => D i (x j))

lemma test_grad (x : σ → K) (D : ι → Derivation ℂ K K) (p : MvPolynomial σ ℂ) :
    testD x D (grad x p) = fun i => D i (aeval x p) := by
  ext i;exact chain_D x (D i) p

lemma low_le (x : σ → K) (D : ι → Derivation ℂ K K) (d : ℕ) :
    Perp x d ≤ (testD x D).ker := by
  rw [Perp,Submodule.span_le]
  rintro _ ⟨p,_,_,hp,rfl⟩
  change testD x D (grad x p) = 0
  simp [test_grad,hp]
  rfl

lemma test_surj [Algebra.EssFiniteType ℂ K] (g : Growth (lin x) k d) (hk : 0 < k)
    (hd : 0 < d) (hg : ConeGraded (lin x)) :
    ∃ D : Fin (k+1) → Derivation ℂ K K, Function.Surjective (testD x D) := by
  classical
  obtain ⟨y,hy,hi⟩ := cone_coordinates (finite_lin x) g hd hk hg
  choose D hD using fun i => arbitrary_derivation hi (Pi.single i 1)
  refine ⟨D,LinearMap.range_eq_top.mp ?_⟩
  have hb : Submodule.span K (range (Pi.basisFun K (Fin (k+1)))) = ⊤ := (Pi.basisFun _ _).span_eq
  apply top_unique
  rw [← hb,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  have hm : y j ∈ (lin x)^1 := by simpa using hy j
  rw [← powers] at hm
  obtain ⟨p,_,he⟩ := hm
  change aeval x p = y j at he
  refine ⟨grad x p,?_⟩
  rw [test_grad,he,Pi.basisFun_apply]
  ext i
  simp [hD,Pi.single_apply,eq_comm]

lemma test_independent [Fintype ι] {D : Fin (k+1) → Derivation ℂ K K}
    (hg : ConeGraded (lin x)) {y : ι → MvPolynomial σ ℂ} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hi : LinearIndependent K (fun i => testD x D (grad x (y i)))) :
    AlgebraicIndependent ℂ (fun i => aeval x (y i)) := by
  by_contra hn
  obtain ⟨p,hp,hp'⟩ := relation (hg _ (fun i => lin_eval (hy i) x)) hn
  apply hp'
  apply hi.fintypeLinearCombination_injective
  rw [map_zero,Fintype.linearCombination_apply]
  have h := congrArg (testD x D) (chain_rule x y p)
  rw [Fintype.linearCombination_apply,map_sum,test_grad,nested,hp] at h
  simpa only [map_smul,map_zero,Pi.zero_def] using h

lemma proj_impossible [Fintype ι] (hc : Fintype.card ι = k+1)
    (hg : ConeGraded (lin x)) (g : Growth (lin x) k d)
    {L : K →ₗ[ℂ] ℂ} (hl : ConePoint (lin x) L)
    {w : MvPolynomial σ ℂ} (hw : w.IsHomogeneous 1) (hw1 : L (aeval x w) = 1)
    {y : Option ι → MvPolynomial σ ℂ} (hy : ∀ i, (y i).IsHomogeneous 1)
    (he : ∀ i, L (aeval x (y i)) = 0)
    (hi : AlgebraicIndependent ℂ (fun i => aeval x (y (some i))))
    {M : Type} [AddCommGroup M] [Module K M] (B : (σ → K) →ₗ[K] M)
    (hb : Perp x d ≤ B.ker) (hi' : LinearIndependent K (fun i => B (grad x (y i)))) :
    False := by
  let z := fun i => aeval x (y i)
  obtain ⟨P,hP,hph,hpd,gen⟩ := inner_degree (finite_lin x) g hg hc z
    (fun i => lin_eval (hy i) x) hi hl (lin_eval hw x) hw1 he
  have hp := (gen P).mpr dvd_rfl
  have hn : grad z P ≠ 0 := by
    apply grad_ne hP hph hp
    intro q _ hq heq
    obtain ⟨u,rfl⟩ := (gen q).mp heq
    rw [totalDegree_mul_of_isDomain hP (right_ne_zero_of_mul hq)]
    omega
  apply hn
  have hmem : grad x (aeval y P) ∈ Perp x d := by
    by_cases h : aeval y P = 0
    · rw [h, show grad x 0 = 0 by ext;simp [grad]]
      exact Submodule.zero_mem _
    have hh : (aeval y P).IsHomogeneous P.totalDegree := by simpa using hph.aeval y hy
    have eq := hh.totalDegree h
    refine Submodule.subset_span ⟨_,?_,eq.trans_lt hpd,?_,rfl⟩
    · rw [eq];exact hh
    · rw [nested];exact hp
  apply hi'.fintypeLinearCombination_injective
  rw [← chain_rule] at hmem
  have hz := hb hmem
  rw [LinearMap.mem_ker,Fintype.linearCombination_apply,map_sum] at hz
  rw [map_zero,Fintype.linearCombination_apply]
  simpa only [map_smul] using hz

theorem conormal [Algebra.EssFiniteType ℂ K] (g : Growth (lin x) k d)
    (hk : 0 < k) (hd : 0 < d) (hg : ConeGraded (lin x)) (hr : Rich x)
    (hc : k+2 < Fintype.card σ) :
    finrank K (Perp x d) + (k+1) = Fintype.card σ ∧
    ∀ p : MvPolynomial σ ℂ, aeval x p = 0 → grad x p ∈ Perp x d := by
  classical
  obtain ⟨D,hs⟩ := test_surj g hk hd hg
  let T := testD x D
  have ht : T.ker ≤ Perp x d := by
    by_contra h
    obtain ⟨f,hf,hb⟩ := enlarge T hs (Perp x d) h
    let B := f.prod T
    have hne : B.ker ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [finrank_prod,finrank_self,finrank_pi,finrank_pi,Fintype.card_fin];omega
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨L,w,hL,he,hw,hw1⟩ := hr v hn
    obtain ⟨y,hy,h₁,h₂⟩ := pick_projection _ (span_hyperplane x L B hb v hv he w hw hw1)
    have hi := test_independent (D := D) (y := y ∘ some) hg (fun i => (hy _).1) h₁
    apply proj_impossible (Fintype.card_fin (k+1)) hg g hL hw hw1 (y := y)
      (fun i => (hy i).1) (fun i => (hy i).2) hi B _ h₂
    intro u hu
    change (f u, T u) = (0,0)
    exact Prod.ext (hf hu) (low_le x D d hu)
  rw [show Perp x d = T.ker from le_antisymm (low_le x D d) ht]
  constructor
  · have h := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin] at h
    omega
  · intro p hp
    change testD x D (grad x p) = 0
    simp [test_grad,hp]
    rfl

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {ι K : Type} [Field K] [Algebra ℂ K]

lemma moving_surjective {E H : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup H]
    [Module ℂ H] [FiniteDimensional ℂ H] (f g : E →ₗ[ℂ] H) (hf : Function.Surjective f) :
    ∀ᶠ t : ℂ in cofinite, Function.Surjective (f + t • g) := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf)
  let F := fun t : ℂ => (f+t • g).comp r
  have h : ∀ᶠ t in cofinite, Function.Injective (F t) := by
    let b := finBasis ℂ H
    let e := b.equivFun.toLinearMap
    have hi : Function.Injective e := b.equivFun.injective
    have h0 : Function.Injective (e.comp (F 0)) := by simpa [F,hr] using hi
    have ht := moving_injective (fun t => e.comp (F t)) h0 (fun x L =>
      ⟨Polynomial.C (L (e (f (r x)))) + Polynomial.X * Polynomial.C (L (e (g (r x)))),
        fun t => by simp [F];ring⟩)
    filter_upwards [ht] with t h
    exact fun x y hxy => h (congrArg e hxy)
  filter_upwards [h] with t ht
  intro y
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective ht y
  exact ⟨r x,hx⟩

lemma not_self [Fintype ι] {a : ι → K} (ha : AlgebraicIndependent ℂ a)
    (H : Submodule ℂ K) (hfg : H.FG) (hne : ∃ x ∈ H, x ≠ 0)
    (h : ∀ x ∈ H, ∃ y : ι → K, (∀ i, y i ∈ H) ∧ ∑ i, a i * y i = x) : False := by
  let R := Algebra.adjoin ℂ (range a)
  let u : ι → R := fun i => ⟨a i,Algebra.subset_adjoin (mem_range_self i)⟩
  let I := Ideal.span (range u)
  let N := Submodule.span R (H : Set K)
  have hn : N.FG := by
    obtain ⟨s,hs⟩ := hfg
    unfold N
    rw [← hs,Submodule.span_span_of_tower]
    exact ⟨s,rfl⟩
  have hs : N ≤ I • N := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y,hy,he⟩ := h x hx
    rw [← he]
    apply Submodule.sum_mem
    intro i _
    change u i • y i ∈ I • N
    exact Submodule.smul_mem_smul (Ideal.subset_span (mem_range_self i))
      (Submodule.subset_span (hy i))
  obtain ⟨r,hr,he⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I N hn hs
  obtain ⟨x,hx,hx'⟩ := hne
  have hone : r = 1 := by
    have h' : r.val*x = x := he x (Submodule.subset_span hx)
    exact Subtype.ext (mul_right_cancel₀ hx' (h'.trans (one_mul x).symm))
  let φ : R →ₐ[ℂ] ℂ := (aeval (fun _ : ι => (0:ℂ))).comp ha.aevalEquiv.symm.toAlgHom
  have hle : I ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he' : u i = ha.aevalEquiv (X i) := by
      apply Subtype.ext
      change a i = aeval a (X i)
      simp
    change φ (u i) = 0
    simp [he',φ]
  have hz : φ r = 0 := hle hr
  simp [hone] at hz


theorem obstruct [Fintype ι] {E : Type} [AddCommGroup E] [Module ℂ E]
    {w : ι → K} (hw : AlgebraicIndependent ℂ w) (b : ι → K)
    (H : Submodule ℂ K) (hfg : H.FG) (hne : ∃ x ∈ H, x ≠ 0)
    (f g : E →ₗ[ℂ] H) (hs : Function.Surjective f)
    (h : ∀ e, ∃ u : ι → K, (∀ i, u i ∈ H) ∧
      ∑ i, b i * u i = (f e : K) ∧ ∑ i, w i * u i = (g e : K)) : False := by
  have : Module.Finite ℂ H := Module.Finite.iff_fg.mpr hfg
  have ht : ∀ᶠ s : ℂ in cocountable, Function.Surjective (f + s⁻¹ • g) ∧ s ≠ 0 := by
    rw [Filter.Eventually,mem_cocountable]
    exact (eventually_cofinite.mp (((inv_injective.tendsto_cofinite.eventually
      (moving_surjective f g hs))).and (eventually_cofinite_ne (0 : ℂ)))).countable
  obtain ⟨s,⟨hs',hne'⟩,hi⟩ := cc_exists (ht.and (moving_independent w b hw))
  apply not_self hi H hfg hne
  intro x hx
  obtain ⟨e,he⟩ := hs' ⟨x,hx⟩
  obtain ⟨u,hu,hb,hw'⟩ := h e
  refine ⟨fun i => s⁻¹ • u i,fun i => H.smul_mem _ (hu i),?_⟩
  change (∑ i, (w i + s • b i) * (s⁻¹ • u i)) = x
  have he' : (f e : K) + s⁻¹ • (g e : K) = x := congrArg Subtype.val he
  rw [← he', ← hb, ← hw', Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Algebra.smul_def,map_inv₀]
  have hs0 : algebraMap ℂ K s ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hne'
  field_simp
  ring

lemma clear_ratio (p : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (P : MvPolynomial (Option ι) ℂ), ∀ z : Option ι → K, z none ≠ 0 →
      aeval z P = z none ^ m * aeval (fun i => z (some i)/z none) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hP⟩ := hp
    obtain ⟨n,Q,hQ⟩ := hq
    refine ⟨m+n,X none ^ n * P + X none ^ m * Q,fun z hz => ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,hP z hz,hQ z hz,pow_add,map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hP⟩ := hp
    refine ⟨m+1,P * X (some i),fun z hz => ?_⟩
    rw [map_mul,hP z hz,aeval_X,map_mul,aeval_X,pow_succ]
    field_simp

lemma ratio_independent {z : Option ι → K} (hi : AlgebraicIndependent ℂ z)
    (hz : z none ≠ 0) :
    AlgebraicIndependent ℂ (fun i => z (some i)/z none) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  obtain ⟨n,P,hP⟩ := clear_ratio (K := K) p
  have h0 : P = 0 := algebraicIndependent_iff.mp hi P (by rw [hP z hz,hp,mul_zero])
  apply MvPolynomial.funext
  intro a
  have h := hP (fun i => i.elim 1 (fun j => algebraMap ℂ K (a j))) one_ne_zero
  have he : aeval (fun j => algebraMap ℂ K (a j)) p = algebraMap ℂ K (eval a p) := by
    have he : aeval (R := ℂ) (fun j => algebraMap ℂ K (a j)) =
        (IsScalarTower.toAlgHom ℂ ℂ K).comp (aeval a) := by ext;simp
    exact AlgHom.congr_fun he p
  simp only [h0,map_zero,Option.elim_none,Option.elim_some,one_pow,div_one,one_mul,he] at h
  rw [map_zero]
  exact (algebraMap ℂ K).injective (h.symm.trans (map_zero _).symm)

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {σ K : Type} [Field K]  {m k d : ℕ}

lemma weighted_sum [Fintype σ] {ι : Type} [Fintype ι] (q : σ → K) (a : ι → K) (B : ι → σ → K) :
    ∑ i, a i * ∑ j, q j * B i j = ∑ j, q j * ∑ i, a i * B i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm ..

variable [Algebra ℂ K]

lemma piece_mul {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous m) (k : ℕ)
    (q : MvPolynomial σ ℂ) :
    homogeneousComponent (k + m) (q * p) = homogeneousComponent k q * p := by
  rw [← sum_homogeneousComponent q,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := homogeneousComponent_isHomogeneous i q
  simp only [homogeneousComponent_of_mem (hh.mul hp),homogeneousComponent_of_mem hh,
    Nat.add_right_cancel_iff]
  split <;> simp

variable [Fintype σ]

/- Adapted from my proof of the first Chern case for mo-245543. -/
lemma high_inside (I : Ideal (MvPolynomial σ ℂ))
    (hi : ∀ x ∈ zeroLocus ℂ I, x = 0) :
    ∃ N, ∀ k ≥ N, ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous k → p ∈ I := by
  let J := Ideal.span (range (MvPolynomial.X (σ := σ) (R := ℂ)))
  have h : J ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact mem_vanishingIdeal_iff.mpr fun x hx => by simp [hi x hx]
  obtain ⟨N,hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian J)
  refine ⟨N,fun k hk p hp => hN (Ideal.pow_le_pow_right hk ?_)⟩
  clear hk
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    change p ∈ homogeneousSubmodule σ ℂ (k+1) at hp
    rw [← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow,
      homogeneousSubmodule_one_eq_span_X] at hp
    rw [pow_succ]
    refine Submodule.mul_induction_on hp (fun f hf g hg => Ideal.mul_mem_mul (ih f hf) ?_)
      (fun _ _ => Ideal.add_mem _)
    have hle : Submodule.span ℂ (range (MvPolynomial.X (σ := σ) (R := ℂ))) ≤
        J.restrictScalars ℂ := Submodule.span_le.mpr (fun _ h => Ideal.subset_span h)
    exact hle hg

lemma high_representation (P : σ → MvPolynomial σ ℂ) (hp : ∀ i, (P i).IsHomogeneous d)
    (hn : ∀ u, (∀ i, eval u (P i) = 0) → u = 0) :
    ∃ m : ℕ, ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous (m+d) →
      ∃ q : σ → MvPolynomial σ ℂ, (∀ i, (q i).IsHomogeneous m) ∧ ∑ i, q i * P i = p := by
  obtain ⟨m,hm⟩ := high_inside (Ideal.span (range P)) (fun x hx => hn x fun i => by
    simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hx (P i) (Ideal.subset_span (mem_range_self i)))
  refine ⟨m,fun p h => ?_⟩
  obtain ⟨q,hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hm _ (Nat.le_add_right _ _) p h)
  refine ⟨fun i => homogeneousComponent m (q i),fun i => homogeneousComponent_isHomogeneous _ _,?_⟩
  have e := congrArg (homogeneousComponent (m+d)) hq
  rw [map_sum,homogeneousComponent_eq_self h] at e
  exact (Finset.sum_congr rfl (fun i _ => (piece_mul (hp i) m (q i)).symm)).trans e

def rows (V : Submodule ℂ K) (m : ℕ) (P : σ → K) (hp : ∀ i, P i ∈ V^d) :
    (σ → ↥(V^m : Submodule ℂ K)) →ₗ[ℂ] ↥(V^(m+d) : Submodule ℂ K) where
  toFun q := ⟨∑ i, (q i : K)*P i, by
    rw [pow_add]
    exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (q i).property (hp i)⟩
  map_add' q r := by apply Subtype.ext;simp [add_mul,Finset.sum_add_distrib]
  map_smul' a q := by apply Subtype.ext;simp [Finset.smul_sum]

lemma polar_surjective (x : σ → K) (P : σ → MvPolynomial σ ℂ)
    (hp : ∀ i, (P i).IsHomogeneous d)
    (hn : ∀ u, (∀ i, eval u (P i) = 0) → u = 0)
    (hx : ∀ i, aeval x (P i) ∈ lin x ^ d) :
    ∃ m : ℕ, Function.Surjective (rows (lin x) m (fun i => aeval x (P i)) hx) := by
  obtain ⟨m,hm⟩ := high_representation P hp hn
  refine ⟨m,?_⟩
  rintro ⟨z,hz⟩
  rw [← powers] at hz
  obtain ⟨p,hp',rfl⟩ := hz
  obtain ⟨q,hq,he⟩ := hm p ((mem_homogeneousSubmodule _ _).mp hp')
  refine ⟨fun i => ⟨aeval x (q i),?_⟩,?_⟩
  · rw [← powers]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr (hq i),rfl⟩
  · apply Subtype.ext
    change ∑ i, aeval x (q i) * aeval x (P i) = aeval x p
    rw [← he,map_sum]
    simp

lemma polar_obstruction {ι : Type} [Fintype ι] (x : σ → K) (P : σ → MvPolynomial σ ℂ)
    (hp : ∀ i, (P i).IsHomogeneous d)
    (hn : ∀ u, (∀ i, eval u (P i) = 0) → u = 0)
    (z : K) (hz : z ∈ lin x) (hne : z ≠ 0)
    {w : ι → K} (hw : AlgebraicIndependent ℂ w) (b : ι → K) (B : ι → σ → K)
    (hB : ∀ i j, B i j ∈ lin x ^ d)
    (hW : ∀ i j, w i * B i j ∈ lin x ^ d)
    (he : ∀ j, ∑ i, b i * B i j = aeval x (P j)) : False := by
  have hx (j) : aeval x (P j) ∈ lin x ^ d := by
    rw [← powers]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr (hp j),rfl⟩
  obtain ⟨m,hm⟩ := polar_surjective x P hp hn hx
  let f := rows (lin x) m (fun j => aeval x (P j)) hx
  let g := rows (lin x) m (fun j => ∑ i, w i * B i j)
    (fun j => (lin x ^ d : Submodule ℂ K).sum_mem fun i _ => hW i j)
  apply obstruct hw b (lin x ^ (m+d)) ((finite_lin x).pow _)
    ⟨z^(m+d),(lin x).pow_mem_pow hz _,pow_ne_zero _ hne⟩ f g hm
  intro q
  refine ⟨fun i => ∑ j, (q j : K) * B i j,?_,?_,?_⟩
  · intro i
    rw [pow_add]
    exact Submodule.sum_mem _ fun j _ => Submodule.mul_mem_mul (q j).property (hB i j)
  · rw [weighted_sum (fun j => (q j : K)) b B]
    change _ = ∑ j, (q j : K) * aeval x (P j)
    simp only [he]
  · exact weighted_sum (fun j => (q j : K)) w B

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {σ ι K : Type} [Field K] [Algebra ℂ K] {k d : ℕ}

lemma scaled_gradient (x : σ → K) (z : K) (hz : z ∈ lin x)
    (u : K) (hu : u ∈ lin x) (p : MvPolynomial σ ℂ)
    (hp : p.IsHomogeneous p.totalDegree) (hpd : p.totalDegree < d)
    (hpos : 0 < p.totalDegree) (j : σ) :
    u * (z^(d-p.totalDegree-1) * grad x p j) ∈ lin x ^ (d-1) := by
  have h : grad x p j ∈ lin x ^ (p.totalDegree-1) := by
    rw [← powers]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr hp.pderiv,rfl⟩
  have h' := Submodule.mul_mem_mul hu
    (Submodule.mul_mem_mul ((lin x).pow_mem_pow hz (d-p.totalDegree-1)) h)
  rwa [← pow_add,← pow_succ',show d-p.totalDegree-1+(p.totalDegree-1)+1 = d-1 by omega] at h'

variable [Fintype σ]

lemma excluded [Fintype ι] (x : σ → K) (F : MvPolynomial σ ℂ)
    (hF : F.IsHomogeneous d) (hs : ∀ u, (∀ i, eval u (pderiv i F) = 0) → u = 0)
    {z : Option ι → K} (hi : AlgebraicIndependent ℂ z) (hz : ∀ i, z i ∈ lin x)
    (Q : ι → MvPolynomial σ ℂ) (hh : ∀ i, (Q i).IsHomogeneous (Q i).totalDegree)
    (hd : ∀ i, (Q i).totalDegree < d) (hp : ∀ i, 0 < (Q i).totalDegree)
    (a : ι → K) (ha : ∑ i, a i • grad x (Q i) = grad x F) : False := by
  let B := fun (i : ι) (j : σ) => z none *
    (z none ^ (d-(Q i).totalDegree-1) * grad x (Q i) j)
  let b := fun i => a i / (z none * z none ^ (d-(Q i).totalDegree-1))
  have hn := hi.ne_zero none
  refine polar_obstruction x (fun i => pderiv i F) (fun i => hF.pderiv) hs
    (z none) (hz none) hn (ratio_independent hi hn) b B ?_ ?_ ?_
  · exact fun i j => scaled_gradient x _ (hz none) _ (hz none) _ (hh i) (hd i) (hp i) j
  · intro i j
    unfold B
    rw [← mul_assoc,div_mul_cancel₀ _ hn]
    exact scaled_gradient x _ (hz none) _ (hz (some i)) _ (hh i) (hd i) (hp i) j
  · intro j
    have e := congrFun ha j
    rw [Finset.sum_apply] at e
    refine (Finset.sum_congr rfl ?_).trans e
    intro i _
    change b i * B i j = a i * grad x (Q i) j
    unfold b B
    rw [← mul_assoc (z none),← mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hn (pow_ne_zero _ hn))]

theorem hypersurface [Algebra.EssFiniteType ℂ K] (x : σ → K) (g : Growth (lin x) k d)
    (hk : 0 < k) (hd : 0 < d) (hg : ConeGraded (lin x)) (hr : Rich x)
    (hc : k+2 < Fintype.card σ) (hl : Fintype.card σ ≤ k+1+k)
    (F : MvPolynomial σ ℂ) (hF : F.IsHomogeneous d)
    (hs : ∀ u, (∀ i, eval u (pderiv i F) = 0) → u = 0) (he : aeval x F = 0) : False := by
  classical
  obtain ⟨hdim,hsp⟩ := conormal g hk hd hg hr hc
  let c := finrank K (Perp x d)
  let S := {v | ∃ p : MvPolynomial σ ℂ, p.IsHomogeneous p.totalDegree ∧
    p.totalDegree < d ∧ aeval x p = 0 ∧ grad x p = v}
  obtain ⟨f,hf,hspan,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  have hmem : grad x F ∈ Submodule.span K (range f) := hspan.symm ▸ hsp F he
  choose Q hQ hlt hz heq using hf
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  have hpos (i) : 0 < (Q i).totalDegree := by
    by_contra! h
    have ht := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    apply hind.ne_zero i
    rw [← heq,ht,grad_C]
  obtain ⟨y,hy,hi⟩ := cone_coordinates (finite_lin x) g hd hk hg
  obtain ⟨j⟩ : Nonempty (Option (Fin c) ↪ Fin (k+1)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    unfold c;omega
  refine excluded x F hF hs (hi.comp j j.injective) (fun i => hy _) Q hQ hlt hpos a ?_
  exact (Finset.sum_congr rfl (fun i _ => congrArg (fun v => a i • v) (heq i))).trans ha

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
variable {σ ι K : Type} [Field K] [Algebra ℂ K] {n k d m : ℕ}

lemma projected_zero {p : MvPolynomial ι ℂ} {z : ι → ℂ}
    (h : ∀ t : ℂ, eval (t • z) p = 0) (m : ℕ) :
    eval z (homogeneousComponent m p) = 0 := by
  by_cases hm : p.totalDegree < m
  · rw [homogeneousComponent_eq_zero _ _ hm,map_zero]
  let b := fun i => eval z (homogeneousComponent i p)
  let Q := ∑ i ∈ Finset.range (p.totalDegree+1), Polynomial.monomial i (b i)
  have he : Q = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Q, Polynomial.eval_finsetSum,Polynomial.eval_monomial,Polynomial.eval_zero]
    have ht := congrArg (eval (t • z)) (sum_homogeneousComponent p)
    rw [map_sum,h] at ht
    refine (Finset.sum_congr rfl ?_).trans ht
    intro i _
    rw [eval_scale (homogeneousComponent_isHomogeneous _ _),mul_comm]
  have hh := congrArg (fun P : Polynomial ℂ => P.coeff m) he
  simpa [Q,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.mem_range,
    show m < p.totalDegree+1 by omega,b] using hh

variable {S : Set (σ → ℂ)} {x : σ → K}
def Generic (S : Set (σ → ℂ)) (x : σ → K) : Prop :=
  ∀ p : MvPolynomial σ ℂ, aeval x p = 0 ↔ ∀ u ∈ S, eval u p = 0

lemma linear_lifts (x : σ → K) (u : ι → K) (hu : ∀ i, u i ∈ lin x) :
    ∃ Y : ι → MvPolynomial σ ℂ, (∀ i, (Y i).IsHomogeneous 1) ∧
      ∀ i, aeval x (Y i) = u i := by
  have hm (i) : u i ∈ (homogeneousSubmodule σ ℂ 1).map (aeval x).toLinearMap := by
    rw [powers,pow_one];exact hu i
  choose Y hY he using hm
  exact ⟨Y,fun i => (mem_homogeneousSubmodule _ _).mp (hY i),he⟩

lemma Generic.graded (h : Generic S x) (hS : ∀ t : ℂ, ∀ u ∈ S, t • u ∈ S) :
    ConeGraded (lin x) := by
  intro ι u hu p hp m
  obtain ⟨Y,hY,he⟩ := linear_lifts x u hu
  have e : (fun i => aeval x (Y i)) = u := funext he
  rw [← e,← nested]
  apply (h _).mpr
  intro z hz
  change aeval z (aeval Y _) = _
  rw [nested]
  apply projected_zero
  intro t
  have ha := (h (aeval Y p)).mp (by rw [nested,e,hp]) _ (hS t z hz)
  change aeval (t • z) (aeval Y p) = 0 at ha
  rw [nested] at ha
  have hb : (fun i => aeval (t • z) (Y i)) = t • (fun i => aeval z (Y i)) := by
    ext i
    exact (eval_scale (hY i) z t).trans (by rw [pow_one];rfl)
  rw [hb] at ha
  exact ha

lemma Generic.lift (h : Generic S x) {z : σ → ℂ} (hz : z ∈ S) :
    ∃ L : K →ₗ[ℂ] ℂ, ∀ p : MvPolynomial σ ℂ, L (aeval x p) = eval z p := by
  let f := (aeval (R := ℂ) x).toLinearMap
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    f.range_rangeRestrict
  obtain ⟨L,hL⟩ := LinearMap.exists_extend ((aeval z).toLinearMap.comp g)
  refine ⟨L,fun p => ?_⟩
  have hv := LinearMap.congr_fun hg (f.rangeRestrict p)
  have he : aeval x (g (f.rangeRestrict p) - p) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val hv
  have ht := (h _).mp he z hz
  rw [map_sub,sub_eq_zero] at ht
  exact (LinearMap.congr_fun hL (f.rangeRestrict p)).trans ht

lemma Generic.point (h : Generic S x) {z : σ → ℂ} (hz : z ∈ S) :
    ∃ L : K →ₗ[ℂ] ℂ, ConePoint (lin x) L ∧ ∀ i, L (x i) = z i := by
  obtain ⟨L,hL⟩ := h.lift hz
  refine ⟨L,?_,fun i => by simpa using hL (X i)⟩
  intro ι u hu p hp
  obtain ⟨Y,_,he⟩ := linear_lifts x u hu
  have e : (fun i => aeval x (Y i)) = u := funext he
  have hh := (h (aeval Y p)).mp (by rw [nested,e,hp]) z hz
  change aeval z (aeval Y p) = 0 at hh
  rw [nested] at hh
  have ht : L ∘ u = fun i => aeval z (Y i) := by ext i;exact (congrArg L (he i).symm).trans (hL _)
  rw [ht]
  exact hh

lemma Generic.rich [Fintype σ] (h : Generic S x)
    (hnd : ∀ ℓ ∈ homogeneousSubmodule σ ℂ 1, (∀ u ∈ S, eval u ℓ = 0) → ℓ = 0) :
    Rich x := by
  classical
  intro v hn
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := not_forall.mp fun h => hn (funext h)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hi
  have hex : ∃ u ∈ S, ∑ j, v j * algebraMap ℂ K (u j) ≠ 0 := by
    by_contra! he
    let ℓ := ∑ j, C (f (v j)) * X j
    have hl : ℓ ∈ homogeneousSubmodule σ ℂ 1 := by
      exact Submodule.sum_mem _ fun j _ => (mem_homogeneousSubmodule _ _).mpr
        ((isHomogeneous_X _ _).C_mul _)
    have hz : ℓ = 0 := hnd ℓ hl (fun u hu => by
      have ha := congrArg f (he u hu)
      simp only [map_sum,mul_comm _ (algebraMap ℂ K _),← Algebra.smul_def,map_smul,
        smul_eq_mul,map_zero] at ha
      simpa [ℓ,mul_comm] using ha)
    have ht := congrArg (eval (Pi.single i 1)) hz
    simp [ℓ,Pi.single_apply,hf] at ht
  obtain ⟨z,hz,he⟩ := hex
  obtain ⟨L,hL,hl⟩ := h.point hz
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h0
    simp [h0] at he
  refine ⟨L,C (z j)⁻¹ * X j,hL,by simpa only [hl] using he,
    (isHomogeneous_X _ _).C_mul _,?_⟩
  rw [map_mul,aeval_C,aeval_X,← Algebra.smul_def,map_smul,hl,smul_eq_mul,inv_mul_cancel₀ hj]

end LargeCone
end

open MvPolynomial Module Set Filter Topology
noncomputable section
namespace LargeCone
open OMA.S_mo_251504

variable {n k d : ℕ} {S : Set (Fin (n+2) → ℂ)}
lemma vanishing (S : Set (Fin (n+2) → ℂ)) (p : MvPolynomial (Fin (n+2)) ℂ) :
    evaluationOn n S p = 0 ↔ ∀ u ∈ S, eval u p = 0 := by
  have he (z : S) : evaluationOn n S p z = eval z.val p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [evaluationOn]
    | add p q hp hq => rw [map_add,Pi.add_apply,hp,hq,map_add]
    | mul_X p i hp =>
      rw [map_mul,Pi.mul_apply,hp,map_mul,eval_X]
      simp [evaluationOn]
  exact ⟨fun h z hz => by rw [← he ⟨z,hz⟩,h];rfl,fun h => funext fun z =>
    (he z).trans (h _ z.property)⟩

lemma same_hilbert {K : Type} [Field K] [Algebra ℂ K] {x : Fin (n+2) → K}
    (h : Generic S x) (m : ℕ) : finrank ℂ (lin x^m : Submodule ℂ K) = hilbertFunction n S m := by
  let H := homogeneousSubmodule (Fin (n+2)) ℂ m
  have : Module.Finite ℂ H := finiteH _
  let f := (aeval x).toLinearMap.comp H.subtype
  let g := (evaluationOn n S).toLinearMap.comp H.subtype
  have hk : f.ker = g.ker := by
    ext p
    exact (h p).trans (vanishing S p).symm
  have e := f.finrank_range_add_finrank_ker
  rw [hk] at e
  rw [← powers,← finmap]
  exact Nat.add_right_cancel (e.trans g.finrank_range_add_finrank_ker.symm)

lemma from_generic {K : Type} [Field K] [Algebra ℂ K] [Algebra.EssFiniteType ℂ K]
    {x : Fin (n+2) → K} (h : Generic S x) (hS : ∀ t : ℂ, ∀ z ∈ S, t • z ∈ S)
    (F : MvPolynomial (Fin (n+2)) ℂ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (hs : ∀ u, (∀ i, eval u (pderiv i F) = 0) → u = 0)
    (hz : ∀ z ∈ S, eval z F = 0)
    (hnd : ∀ ℓ ∈ homogeneousSubmodule (Fin (n+2)) ℂ 1, (∀ z ∈ S, eval z ℓ = 0) → ℓ = 0)
    (hk : n < 2*k) (hl : k < n)
    (hg : Tendsto (fun m : ℕ => (hilbertFunction n S m : ℝ) / (m:ℝ)^k)
      atTop (𝓝 ((d:ℝ)/(k.factorial:ℝ)))) : False := by
  have g : Growth (lin x) k d := by
    unfold Growth
    simp_rw [same_hilbert h]
    exact hg
  exact hypersurface x g (by omega) hd (h.graded hS) (h.rich hnd)
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin];omega) F hF hs ((h F).mpr hz)

end LargeCone
end
open OMA.S_mo_251504 LargeCone

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251504.main) := by
  rintro ⟨n,d,F,T,k,hd,hF,hs,hT,hp,hz,hnd,hk,hl,hg⟩
  let S := OMA.S_mo_251504.zeroLocus n T
  let I := RingHom.ker (evaluationOn n S).toRingHom
  have : I.IsPrime := hp
  let R := MvPolynomial (Fin (n+2)) ℂ ⧸ I
  let K := FractionRing R
  have : Algebra.EssFiniteType R K := .of_isLocalization K (nonZeroDivisors R)
  have : Algebra.EssFiniteType ℂ K := .comp ℂ R K
  let φ := (IsScalarTower.toAlgHom ℂ R K).comp (Ideal.Quotient.mkₐ ℂ I)
  let x := fun i => φ (X i)
  have e : aeval (R := ℂ) x = φ := by ext i; simp [x]
  have h : Generic S x := by
    intro p
    rw [e,← vanishing]
    change algebraMap R K (Ideal.Quotient.mk I p) = 0 ↔ p ∈ I
    rw [map_eq_zero_iff _ (IsFractionRing.injective R K),Ideal.Quotient.eq_zero_iff_mem]
  apply from_generic h _ F hd hF hs hz hnd hk hl hg
  intro t z he f hf
  obtain ⟨m,hm⟩ := hT f hf
  rw [eval_scale hm,he f hf,mul_zero]
