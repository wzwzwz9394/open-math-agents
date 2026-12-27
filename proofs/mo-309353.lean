import OMAStatements.S_mo_309353
import Mathlib.Analysis.InnerProductSpace.Continuous

-- Problem: mo-309353
-- Upstream: formal-conjectures statements/mo-309353.lean:0 (declaration OMA.S_mo_309353.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/309353 (Sumit Mittal)
-- Background: Tsankov, arXiv:1101.2194, Section 2, especially Theorem 2.4.
-- Crux: one sample per double coset suffices both to test a pair orbit
-- and to distinguish fixed vectors by cyclicity.

open OMA.S_mo_309353
open scoped InnerProductSpace
namespace PairSamples
universe u v
variable {G : Type u} [Group G]

theorem test {X Y : Type u} [MulAction G X] [MulAction G Y] (x : X) (y : Y)
    (F : Finset G) :
    Tests x y F ↔ Covers (MulAction.stabilizer G x : Set G)
        (MulAction.stabilizer G y : Set G) F := by
  constructor
  · intro h g
    obtain ⟨f,hf,a,ha,e⟩ := h g
    refine ⟨f,hf,a,ha,(a*f)⁻¹*g,?_,(mul_inv_cancel_left (a*f) g).symm⟩
    change ((a*f)⁻¹*g) • y = y
    rw [mul_smul, ← e, ← mul_smul a f, inv_smul_smul]
  · intro h g
    obtain ⟨f,hf,a,ha,b,hb,rfl⟩ := h g
    change b • y = y at hb
    exact ⟨f,hf,a,ha,by rw [mul_smul, hb, mul_smul]⟩

theorem stab (U : Subgroup G) :
    {a : G | a • (↑(1:G) : G ⧸ U) = (↑(1:G) : G ⧸ U)} = (U : Set G) := by
  ext a
  change (↑(a * 1) : G ⧸ U) = (↑(1:G) : G ⧸ U) ↔ a ∈ U
  rw [eq_comm,QuotientGroup.eq]
  simp

theorem criterion [TopologicalSpace G] [NonarchimedeanGroup G] :
    Roelcke G ↔ DiscretePairs G := by
  constructor
  · intro h X Y _ _ x y hx hy
    obtain ⟨F,hF⟩ := h _ (Filter.inter_mem (hx.mem_nhds (show (1:G) • x = x from one_smul G x))
      (hy.mem_nhds (show (1:G) • y = y from one_smul G y)))
    refine ⟨F,(test x y F).mpr ?_⟩
    intro g
    obtain ⟨f,hf,a,ha,b,hb,e⟩ := hF g
    exact ⟨f,hf,a,ha.1,b,hb.2,e⟩
  · intro h W hw
    obtain ⟨U,hu⟩ := NonarchimedeanGroup.is_nonarchimedean W hw
    let V := U.toSubgroup
    let x := (↑(1:G) : G ⧸ V)
    have hs : IsOpen {a : G | a • x = x} := by
      rw [show {a : G | a • x = x} = (V : Set G) from stab V]
      exact U.isOpen
    obtain ⟨F,hF⟩ := h _ _ x x hs hs
    have H := (test x x F).mp hF
    change Covers {a : G | a • x = x} {a : G | a • x = x} F at H
    rw [show {a : G | a • x = x} = (V : Set G) from stab V] at H
    refine ⟨F,fun g => ?_⟩
    obtain ⟨f,hf,a,ha,b,hb,e⟩ := H g
    exact ⟨f,hf,a,hu ha,b,hu hb,e⟩

theorem sample (U V : Subgroup G) (F : Finset G)
    (h : Covers (U : Set G) (V : Set G) F) : Sampling.{u,v} U V F := by
  intro E _ _ π ξ W dense right left
  let L : W →ₗ[ℂ] (↥F → ℂ) :=
    { toFun := fun w f => ⟪π f.val ξ, (w : E)⟫_ℂ
      map_add' := by intro w z; funext f; exact inner_add_right _ _ _
      map_smul' := by intro c w; funext f; exact inner_smul_right _ _ _ }
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro w hw
    have van : ∀ g : G, ⟪π g ξ, (w : E)⟫_ℂ = 0 := by
      intro g
      obtain ⟨f,hf,a,ha,b,hb,rfl⟩ := h g
      rw [map_mul,map_mul]
      change ⟪π a (π f (π b ξ)), (w : E)⟫_ℂ = 0
      rw [right b hb, ← left a ha w, LinearIsometryEquiv.inner_map_map]
      exact congrFun hw ⟨f,hf⟩
    have incl : (Submodule.span ℂ (Set.range fun g => π g ξ) : Set E) ⊆
        {z : E | ⟪z, (w:E)⟫_ℂ = 0} := by
      intro z hz
      change ⟪z, (w:E)⟫_ℂ = 0
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨g,rfl⟩ := hx; exact van g
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
      | smul c x _ hx => rw [inner_smul_left,hx,mul_zero]
    have closed : IsClosed {z : E | ⟪z, (w:E)⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hw' : ⟪(w:E), (w:E)⟫_ℂ = 0 := closure_minimal incl closed (dense w)
    exact Subtype.ext (inner_self_eq_zero.mp hw')
  refine ⟨⟨L,inj,fun _ _ => rfl⟩,Module.Finite.of_injective L inj,?_⟩
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

end PairSamples

theorem OMA.solution : type_of% @OMA.S_mo_309353.main := by
  intro G _ _ _
  refine ⟨PairSamples.criterion,?_⟩
  intro X Y _ _ x y F
  exact ⟨PairSamples.test x y F,fun h => PairSamples.sample _ _ _ ((PairSamples.test x y F).mp h)⟩
