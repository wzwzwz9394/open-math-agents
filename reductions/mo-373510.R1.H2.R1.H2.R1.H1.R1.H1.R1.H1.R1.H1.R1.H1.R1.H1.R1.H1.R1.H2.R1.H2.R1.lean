import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_373510 IsManifold AlgebraicTopology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Coordinates := ComplexCoordinates 2
private abbrev Surface := ClosedComplexManifold.{0} 2
private abbrev Charts (Y : Surface) := Y.carrier → OpenPartialHomeomorph Y.carrier Coordinates
private abbrev FormValue (k : ℕ) := Coordinates [⋀^Fin k]→L[ℝ] ℝ
private abbrev Form (Y : Surface) (k : ℕ) := Y.carrier → Coordinates → FormValue k

private def ChartCover {Y : Surface} (e : Charts Y) : Prop :=
  ∀ a, e a ∈ maximalAtlas 𝓘(ℂ, Coordinates) ω Y.carrier ∧ a ∈ (e a).source ∧
    ∃ z r, 0 < r ∧ (e a).target = Metric.ball z r

private def transition {Y : Surface} (e : Charts Y) (a b : Y.carrier) (z : Coordinates) :
    Coordinates := e b ((e a).symm z)

private def overlap {Y : Surface} (e : Charts Y) (a b : Y.carrier) : Set Coordinates :=
  (e a).target ∩ (e a).symm ⁻¹' (e b).source

private def GlobalForm {Y : Surface} (e : Charts Y) {k : ℕ} (f : Form Y k) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (f a) (e a).target) ∧
    ∀ a b, ∀ z ∈ overlap e a b,
      (f b (transition e a b z)).compContinuousLinearMap
        (fderiv ℝ (transition e a b) z) = f a z

private def IsClosed {Y : Surface} (e : Charts Y) (f : Form Y 2) : Prop :=
  GlobalForm e f ∧ ∀ a z, z ∈ (e a).target → extDerivWithin (f a) (e a).target z = 0

private def IsExact {Y : Surface} (e : Charts Y) (f : Form Y 2) : Prop :=
  ∃ p : Form Y 1, GlobalForm e p ∧
    ∀ a z, z ∈ (e a).target → f a z = extDerivWithin (p a) (e a).target z

private def ClosedForms {Y : Surface} (e : Charts Y) : Submodule ℝ (Form Y 2) where
  carrier := {f | IsClosed e f}
  zero_mem' := by
    refine ⟨⟨fun a => contDiffOn_const, ?_⟩, ?_⟩
    · intro a b z hz
      ext v
      rfl
    · intro a z hz
      ext v
      simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  add_mem' := by
    intro f g hf hg
    change IsClosed e f at hf
    change IsClosed e g at hg
    refine ⟨⟨fun a => (hf.1.1 a).add (hg.1.1 a), ?_⟩, ?_⟩
    · intro a b z hz
      ext v
      have hf' := DFunLike.congr_fun (hf.1.2 a b z hz) v
      have hg' := DFunLike.congr_fun (hg.1.2 a b z hz) v
      simpa using congrArg₂ (· + ·) hf' hg'
    · intro a z hz
      change extDerivWithin (fun x => f a x + g a x) (e a).target z = 0
      have hdf := ((hf.1.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
      have hdg := ((hg.1.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
      rw [extDerivWithin_fun_add ((e a).open_target.uniqueDiffWithinAt hz) hdf hdg,
        hf.2 a z hz, hg.2 a z hz, add_zero]
  smul_mem' := by
    intro r f hf
    change IsClosed e f at hf
    refine ⟨⟨fun a => (hf.1.1 a).const_smul r, ?_⟩, ?_⟩
    · intro a b z hz
      ext v
      have hf' := DFunLike.congr_fun (hf.1.2 a b z hz) v
      simpa using congrArg (r • ·) hf'
    · intro a z hz
      change extDerivWithin (fun x => r • f a x) (e a).target z = 0
      rw [extDerivWithin_fun_smul r (f a) ((e a).open_target.uniqueDiffWithinAt hz),
        hf.2 a z hz, smul_zero]

private abbrev SingularTwoHomology (Y : Surface) : ModuleCat.{0} ℝ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).obj
    (TopCat.of Y.carrier)

open CategoryTheory MeasureTheory
open scoped Simplicial Classical

private abbrev Scalars := ModuleCat.of ℝ ℝ

private abbrev Singular (Y : Surface) := TopCat.toSSet.obj (TopCat.of Y.carrier)

private abbrev Simplex (Y : Surface) (n : ℕ) := (Singular Y) _⦋n⦌

private abbrev Chain (Y : Surface) (n : ℕ) := ((Singular Y).chainComplex Scalars).X n

private def generator {Y : Surface} {n : ℕ} (s : Simplex Y n) : Chain Y n :=
  ((Singular Y).ιChainComplex (R := Scalars) s).hom 1

private def simplexMap {Y : Surface} {n : ℕ} (s : Simplex Y n) :
    C(stdSimplex ℝ (Fin (n + 1)), Y.carrier) :=
  TopCat.toSSetObjEquiv (TopCat.of Y.carrier) (.op ⦋n⦌) s

private def domain (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

private def barycentric {n : ℕ} (x : Fin n → ℝ) (hx : x ∈ domain n) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨Fin.cons (1 - ∑ j, x j) x, by
    constructor
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using sub_nonneg.mpr hx.2
      · simpa using hx.1 k
    · rw [Fin.sum_univ_succ]
      simp⟩

private def profile {Y : Surface} (e : Charts Y) (a : Y.carrier) {n : ℕ}
    (s : Simplex Y n) (x : Fin n → ℝ) : Coordinates :=
  if hx : x ∈ domain n then e a (simplexMap s (barycentric x hx)) else 0

private def Fits {Y : Surface} (e : Charts Y) {n : ℕ}
    (s : Simplex Y n) (a : Y.carrier) : Prop :=
  (∀ z, simplexMap s z ∈ (e a).source) ∧
    ContDiffOn ℝ ∞ (profile e a s) (domain n)

private abbrev Small {Y : Surface} (e : Charts Y) {n : ℕ} (s : Simplex Y n) : Prop :=
  ∃ a, Fits e s a

private def integrand {Y : Surface} (e : Charts Y) (a : Y.carrier) (s : Simplex Y 2)
    (f : ClosedForms e) (x : Fin 2 → ℝ) : ℝ :=
  f.1 a (profile e a s x)
    ![fderivWithin ℝ (profile e a s) (domain 2) x (Pi.single 0 1),
      fderivWithin ℝ (profile e a s) (domain 2) x (Pi.single 1 1)]

private def SmallChains {Y : Surface} (e : Charts Y) (n : ℕ) : Submodule ℝ (Chain Y n) :=
  Submodule.span ℝ {x | ∃ s : Simplex Y n, Small e s ∧ generator s = x}

private abbrev degreeTwo (Y : Surface) := ((Singular Y).chainComplex Scalars).sc' 3 2 1

private abbrev Cycles (Y : Surface) := LinearMap.ker (degreeTwo Y).g.hom

private def SmallCycles {Y : Surface} (e : Charts Y) : Submodule ℝ (Cycles Y) :=
  (SmallChains e 2).comap (Cycles Y).subtype

private def SmallBoundaries {Y : Surface} (e : Charts Y) : Submodule ℝ (Cycles Y) :=
  (SmallChains e 3).map (degreeTwo Y).moduleCatToCycles

/-- Set integrals on coordinate two-simplices exist. -/
private def Integrability : Prop :=
  ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    ∀ a (s : Simplex Y 2), Fits e s a → ∀ f : ClosedForms e,
      IntegrableOn (integrand e a s f) (domain 2)

/-- Integration of a closed form on the boundary of a smooth small simplex is zero. -/
private def StokesCondition {Y : Surface} (e : Charts Y)
    (eval : ClosedForms e →ₗ[ℝ] Module.Dual ℝ (Chain Y 2)) : Prop :=
  ∀ f : ClosedForms e, ∀ z : Cycles Y, z ∈ SmallBoundaries e → eval f z.1 = 0

private def simplexIntegral {Y : Surface} (e : Charts Y) (s : Simplex Y 2)
    (f : ClosedForms e) : ℝ :=
  if h : Small e s then ∫ x in domain 2, integrand e h.choose s f x else 0

private def simplexFunctional {Y : Surface} (e : Charts Y) (he : ChartCover e)
    (hIntegrable : Integrability) (s : Simplex Y 2) : Module.Dual ℝ (ClosedForms e) where
  toFun := simplexIntegral e s
  map_add' := by
    classical
    intro f g
    unfold simplexIntegral
    split
    · rename_i h
      have hfg : integrand e h.choose s (f + g) =
          integrand e h.choose s f + integrand e h.choose s g := by
        funext x
        exact ContinuousAlternatingMap.add_apply _ _ _
      rw [hfg]
      exact integral_add' (hIntegrable Y e he _ s h.choose_spec f)
        (hIntegrable Y e he _ s h.choose_spec g)
    · simp
  map_smul' := by
    classical
    intro r f
    unfold simplexIntegral
    split
    · rename_i h
      have hf : integrand e h.choose s (r • f) = r • integrand e h.choose s f := by
        funext x
        exact ContinuousAlternatingMap.smul_apply _ _ _
      rw [hf]
      exact integral_smul r (integrand e h.choose s f)
    · simp

private def simplexArrow {Y : Surface} (e : Charts Y) (he : ChartCover e)
    (hIntegrable : Integrability) (s : Simplex Y 2) :
    Scalars ⟶ ModuleCat.of ℝ (Module.Dual ℝ (ClosedForms e)) :=
  ModuleCat.ofHom (LinearMap.id.smulRight (simplexFunctional e he hIntegrable s))

private def evaluation {Y : Surface} (e : Charts Y) (he : ChartCover e)
    (hIntegrable : Integrability) : ClosedForms e →ₗ[ℝ] Module.Dual ℝ (Chain Y 2) :=
  (Limits.Sigma.desc (simplexArrow e he hIntegrable)).hom.flip

private theorem evaluation_generator {Y : Surface} (e : Charts Y) (he : ChartCover e)
    (hIntegrable : Integrability) (f : ClosedForms e) (s : Simplex Y 2) :
    evaluation e he hIntegrable f (generator s) = simplexIntegral e s f := by
  change (Limits.Sigma.desc (simplexArrow e he hIntegrable))
    ((Limits.Sigma.ι (fun _ : Simplex Y 2 => Scalars) s) 1) f = _
  rw [← ModuleCat.comp_apply, Limits.Sigma.ι_desc]
  change (1 : ℝ) • simplexIntegral e s f = _
  exact one_smul _ _

private def degreeTwoIso (Y : Surface) :
    ((Singular Y).chainComplex Scalars).sc 2 ≅ degreeTwo Y :=
  ((Singular Y).chainComplex Scalars).isoSc' 3 2 1 (ChainComplex.prev ℕ 2)
    (ChainComplex.next_nat_succ 1)

private def quotientIso (Y : Surface) :
    SingularTwoHomology Y ≅
      ModuleCat.of ℝ (Cycles Y ⧸ LinearMap.range (degreeTwo Y).moduleCatToCycles) :=
  (ShortComplex.homologyMapIso (degreeTwoIso Y)) ≪≫ (degreeTwo Y).moduleCatHomologyIso

private def classMap (Y : Surface) : Cycles Y →ₗ[ℝ] SingularTwoHomology Y :=
  (quotientIso Y).inv.hom.comp
    (LinearMap.range (degreeTwo Y).moduleCatToCycles).mkQ

private theorem classMap_eq_zero {Y : Surface} (z : Cycles Y) :
    classMap Y z = 0 ↔ z ∈ LinearMap.range (degreeTwo Y).moduleCatToCycles := by
  let g := (quotientIso Y).inv.hom
  change g ((LinearMap.range (degreeTwo Y).moduleCatToCycles).mkQ z) = 0 ↔ _
  have hg : Function.Injective g := (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono (quotientIso Y).inv)
  rw [← g.map_zero, hg.eq_iff, Submodule.mkQ_apply]
  exact Submodule.Quotient.mk_eq_zero _

private theorem comparison {Y : Surface} {e : Charts Y}
    (eval : ClosedForms e →ₗ[ℝ] Module.Dual ℝ (Chain Y 2))
    (hStokes : StokesCondition e eval)
    (hSmall : SmallCycles e ⊓ LinearMap.range (degreeTwo Y).moduleCatToCycles ≤
      SmallBoundaries e) :
    ∃ compare : ClosedForms e →ₗ[ℝ] Module.Dual ℝ (SingularTwoHomology Y),
      ∀ f (z : SmallCycles e), compare f (classMap Y z.1) = eval f z.1.1 := by
  let q := (classMap Y).domRestrict (SmallCycles e)
  let p := LinearMap.ker q
  let evalSmall : SmallCycles e →ₗ[ℝ] Module.Dual ℝ (ClosedForms e) :=
    eval.flip.comp ((Cycles Y).subtype.comp (SmallCycles e).subtype)
  have hp : p ≤ LinearMap.ker evalSmall := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    ext f
    exact hStokes f _ (hSmall ⟨z.2, (classMap_eq_zero z.1).mp hz⟩)
  let onRange : LinearMap.range q →ₗ[ℝ] Module.Dual ℝ (ClosedForms e) :=
    (p.liftQ evalSmall hp).comp q.quotKerEquivRange.symm.toLinearMap
  obtain ⟨extend, hextend⟩ := onRange.exists_extend
  refine ⟨extend.flip, fun f z => ?_⟩
  change extend (q z) f = evalSmall z f
  have h := LinearMap.congr_fun hextend (⟨q z, LinearMap.mem_range_self q z⟩ : LinearMap.range q)
  change extend (q z) = onRange ⟨q z, _⟩ at h
  rw [h]
  change p.liftQ evalSmall hp (q.quotKerEquivRange.symm ⟨q z, _⟩) f = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

private def SimplexStokes : Prop :=
  ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    ∀ (s : Simplex Y 3), Small e s → ∀ f : ClosedForms e,
      ∑ i : Fin 4, (-1 : ℝ) ^ i.val * simplexIntegral e ((Singular Y).δ i s) f = 0

private theorem stokes_of_simplex (h : SimplexStokes) {Y : Surface} {e : Charts Y}
    (he : ChartCover e) (eval : ClosedForms e →ₗ[ℝ] Module.Dual ℝ (Chain Y 2))
    (hev : ∀ f s, eval f (generator s) = simplexIntegral e s f) :
    StokesCondition e eval := by
  intro f z hz
  obtain ⟨w, hw, rfl⟩ := hz
  let boundary : Chain Y 3 →ₗ[ℝ] Chain Y 2 := (((Singular Y).chainComplex Scalars).d 3 2).hom
  let g := (eval f).comp boundary
  change g w = 0
  have hspan : SmallChains e 3 ≤ LinearMap.ker g := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    apply LinearMap.mem_ker.mpr
    have hb := (Singular Y).ιChainComplex_d (R := Scalars) (n := 2) s
    have hb' := congrArg (fun φ : Scalars ⟶ Chain Y 2 => φ.hom 1) hb
    have hchain : boundary (generator s) =
        ∑ i : Fin 4, ((-1 : ℤ) ^ i.val) • generator ((Singular Y).δ i s) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
        ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, generator, boundary] using hb'
    change eval f (boundary (generator s)) = 0
    rw [hchain, map_sum]
    simpa only [map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hev] using h Y e he s hs f
  exact LinearMap.mem_ker.mp (hspan hw)

/-- The pullback coefficients of closed two-forms on small simplices are integrable. -/
def H1 : Prop := Integrability

/-- The oriented face integrals of a small three-simplex sum to zero. -/
def H2 : Prop := SimplexStokes

/-- A closed two-form whose integrals on smooth chart-small cycles vanish has a primitive. -/
def H3 : Prop :=
  ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    ∀ (eval : ClosedForms e →ₗ[ℝ] Module.Dual ℝ (Chain Y 2)),
      (∀ f s, eval f (generator s) = simplexIntegral e s f) →
      ∀ f : ClosedForms e, (∀ z : SmallCycles e, eval f z.1.1 = 0) → IsExact e f.1

/-- A chart-small smooth two-cycle bounding continuously bounds a chart-small smooth chain. -/
def H4 : Prop :=
  ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    SmallCycles e ⊓ LinearMap.range (degreeTwo Y).moduleCatToCycles ≤ SmallBoundaries e


theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hIntegrable hStokes hExact hSmall
  change ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    ∃ compare : ClosedForms e →ₗ[ℝ] Module.Dual ℝ (SingularTwoHomology Y),
      ∀ f : ClosedForms e, compare f = 0 → IsExact e f.1
  intro Y e he
  let eval := evaluation e he hIntegrable
  have hev : ∀ f s, eval f (generator s) = simplexIntegral e s f :=
    evaluation_generator e he hIntegrable
  obtain ⟨compare, hc⟩ := comparison eval (stokes_of_simplex hStokes he eval hev) (hSmall Y e he)
  refine ⟨compare, fun f hf => hExact Y e he eval hev f (fun z => ?_)⟩
  rw [← hc f z]
  exact DFunLike.congr_fun hf _


end
end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
