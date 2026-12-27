import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open OMA.S_mo_496032 Set Filter

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- A local normal offset misses the local sheet for sufficiently small nonzero offsets.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (f ν : S → E3), IsImmersion f → Continuous ν → (∀ x, ‖ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0) →
    ∀ a : S, ∀ᶠ p : ℝ × (S × S) in 𝓝 (0, (a, a)),
      p.1 ≠ 0 → f p.2.1 + p.1 • ν p.2.1 ≠ f p.2.2

-- The sign at a supporting plane cannot reverse between two embedded endpoints.
-- Start with the inward conormal and the closed bounded-side sheaf over the two-element field.
-- Sheaf quantization of the conormal isotopy preserves global cohomology. The immersed front
-- projection keeps the local Morse grading fixed. The degree-zero microlocal stalk therefore
-- forces a shift by one of the open bounded-side sheaf at a reversed endpoint.
-- Its degree-two global cohomology comes from relative degree three. For the closed object
-- degree two vanishes by Alexander duality with the connected exterior.
-- A rotational torus with meridian radius 3 + cos s and height sin s - a * sin^3 s
-- has two supporting points with opposite normal signs at a = 4/3. With a = 8t(1-t)
-- it has embedded endpoints and only safe tangencies. One must compare embedded endpoints.
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F ν : ℝ → S → E3), SmoothFamily F →
    (∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (F t)) →
    ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Icc 0 1 ×ˢ univ) →
    (∀ t ∈ Icc (0 : ℝ) 1, (∀ x, ‖ν t x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (ν t x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0)) →
    (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fun x => (F t x, ν t x))) →
    Function.Injective (F 0) → Function.Injective (F 1) →
    OrdConnected ({t | ¬ Function.Injective (F t)} ∩ Icc 0 1) →
    ∀ (e : E3), e ≠ 0 → ∀ a b : S, (∀ x : S, inner ℝ e ((F 0) x) ≤ inner ℝ e ((F 0) a)) → (∀ x : S, inner ℝ e ((F 1) x) ≤ inner ℝ e ((F 1) b)) →
      (0 < inner ℝ e (ν 0 a) ↔ 0 < inner ℝ e (ν 1 b))

theorem supporting_point {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {f : S → E3} (hf : Continuous f) (e : E3) : ∃ a, (∀ x : S, inner ℝ e (f x) ≤ inner ℝ e (f a)) := by
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := S))
    (((innerSL ℝ e).continuous.comp hf).continuousOn)
  exact ⟨a, isMaxOn_univ_iff.mp ha⟩

private theorem support_nonzero {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f ν : S → E3} (hf : IsImmersion f) (hn : (∀ x, ‖ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0))
    {e : E3} (he : e ≠ 0) {a : S} (hs : (∀ x : S, inner ℝ e (f x) ≤ inner ℝ e (f a))) :
    inner ℝ e (ν a) ≠ 0 := by
  let D : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f a
  let c := extChartAt (𝓘(ℝ, E2)) a
  have hchart : HasFDerivAt (fun z => f (c.symm z)) D (c a) := by
    have h := (hf.1.mdifferentiable (by simp) a).hasMFDerivAt.2
    change HasFDerivWithinAt
      (writtenInExtChartAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) a f) D (range (𝓘(ℝ, E2))) (c a) at h
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp] at h
    exact h
  have hmax : IsLocalMax (fun z => inner ℝ e (f (c.symm z))) (c a) := by
    have heq : c.symm (c a) = a := c.left_inv (mem_extChartAt_source a)
    have hm : IsMaxOn (fun z => inner ℝ e (f (c.symm z))) univ (c a) :=
      isMaxOn_univ_iff.mpr (fun z => by simpa only [heq] using hs (c.symm z))
    exact hm.isLocalMax univ_mem
  have hD : (innerSL ℝ e).comp D = 0 :=
    ((innerSL ℝ e).hasFDerivAt.comp (c a) hchart).fderiv.symm.trans hmax.fderiv_eq_zero
  let V : Submodule ℝ E3 := D.toLinearMap.range
  have hdim := V.finrank_add_finrank_orthogonal
  have hV : Module.finrank ℝ V = 2 := by
    change Module.finrank ℝ D.toLinearMap.range = 2
    rw [LinearMap.finrank_range_of_inj (show Function.Injective D from hf.2 a),
      finrank_euclideanSpace_fin]
  rw [hV, finrank_euclideanSpace_fin] at hdim
  have hdim' : Module.finrank ℝ Vᗮ = 1 := by omega
  have hν : ν a ∈ Vᗮ := (V.mem_orthogonal' _).mpr (by
    rintro _ ⟨v, rfl⟩
    exact (hn a).2 v)
  have he' : e ∈ Vᗮ := (V.mem_orthogonal' _).mpr (by
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hD v)
  have hn0 : (⟨ν a, hν⟩ : Vᗮ) ≠ 0 := by
    intro h
    have hc : ν a = 0 := congrArg Subtype.val h
    simpa [hc] using (hn a).1
  obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) ⟨ν a, hν⟩ hn0).mp
    hdim' ⟨e, he'⟩
  have hk' : k • ν a = e := congrArg Subtype.val hk
  have hk0 : k ≠ 0 := by
    intro hz
    exact he (by simpa [hz] using hk'.symm)
  rw [← hk', real_inner_smul_left, real_inner_self_eq_norm_sq, (hn a).1, one_pow, mul_one]
  exact hk0

private theorem eventually_offset {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S] (localOffset : H1)
    {f ν : S → E3} (hf : IsImmersion f) (hi : Function.Injective f)
    (hν : Continuous ν) (hn : (∀ x, ‖ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x : S, f x + r • ν x ∈ (range f)ᶜ := by
  let P (r : ℝ) (p : S × S) := r ≠ 0 → f p.1 + r • ν p.1 ≠ f p.2
  have hp (p : S × S) : ∀ᶠ q : ℝ × (S × S) in 𝓝 (0, p), P q.1 q.2 := by
    rcases p with ⟨x, y⟩
    by_cases hxy : x = y
    · subst y
      exact localOffset S f ν hf hν hn x
    · have hc : Continuous (fun q : ℝ × (S × S) => f q.2.1 + q.1 • ν q.2.1) :=
        (hf.1.continuous.comp continuous_snd.fst).add (continuous_fst.smul
          (hν.comp continuous_snd.fst))
      have hd : Continuous (fun q : ℝ × (S × S) => f q.2.2) :=
        hf.1.continuous.comp continuous_snd.snd
      have hne : f x ≠ f y := fun h => hxy (hi h)
      have hopen := isOpen_ne_fun hc hd
      filter_upwards [hopen.mem_nhds (x := (0, (x, y))) (by simpa using hne)] with q hq
      exact fun _ => hq
  have hunif : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ (univ : Set (S × S)), P r p :=
    isCompact_univ.eventually_forall_of_forall_eventually (fun p _ => hp p)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [hunif] with r hr hrpos x
  intro hx
  obtain ⟨y, hy⟩ := hx
  exact hr (x, y) (mem_univ _) (ne_of_gt hrpos) hy.symm

private theorem outside_at_support {S : Type} {f : S → E3} {e w : E3} {a : S}
    (h : (∀ x : S, inner ℝ e (f x) ≤ inner ℝ e (f a))) (hw : 0 < inner ℝ e w) :
    ∀ r : ℝ, 0 < r → ¬ Bornology.IsBounded
      (connectedComponentIn (range f)ᶜ (f a + r • w)) := by
  intro r hr
  let ray := (fun s : ℝ => f a + s • w) '' Ioi (0 : ℝ)
  have hcont : Continuous (fun s : ℝ => f a + s • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre : IsPreconnected ray := isConnected_Ioi.isPreconnected.image _ hcont.continuousOn
  have hsub : ray ⊆ (range f)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ ⟨x, hx⟩
    have hle := h x
    rw [hx, inner_add_right, inner_smul_right] at hle
    exact (not_le_of_gt (lt_add_of_pos_right _ (mul_pos hs hw))) hle
  have hram : f a + r • w ∈ ray := ⟨r, hr, rfl⟩
  intro hb
  obtain ⟨B, hB⟩ := (hb.subset (hpre.subset_connectedComponentIn hram hsub)).exists_norm_le
  have hw0 : w ≠ 0 := by
    intro hz
    simp [hz] at hw
  let s : ℝ := (max B 0 + ‖f a‖ + 1) / ‖w‖
  have hs : 0 < s := by dsimp [s]; positivity
  have hup := hB _ ⟨s, hs, rfl⟩
  have hlo : ‖s • w‖ ≤ ‖f a + s • w‖ + ‖f a‖ := by
    simpa [add_comm (f a), add_sub_cancel_right, dist_eq_norm] using
      (dist_triangle (f a + s • w) 0 (f a))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hlo
  have heq : s * ‖w‖ = max B 0 + ‖f a‖ + 1 :=
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)
  rw [heq] at hlo
  linarith [le_max_left B 0]

private theorem outward_from_support {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (localOffset : H1) {f ν : S → E3} (hf : IsImmersion f) (hi : Function.Injective f)
    (hν : Continuous ν) (hn : (∀ x, ‖ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0)) {e : E3} {a : S}
    (ha : (∀ x : S, inner ℝ e (f x) ≤ inner ℝ e (f a))) (hpos : 0 < inner ℝ e (ν a)) :
    ∀ x, ∀ᶠ r : ℝ in 𝓝[>] 0,
      f x + r • ν x ∈ {p | p ∈ range f ∨
        ¬ Bornology.IsBounded (connectedComponentIn (range f)ᶜ p)} := by
  intro x
  filter_upwards [eventually_offset localOffset hf hi hν hn, self_mem_nhdsWithin] with r hr hrpos
  let g (y : S) := f y + r • ν y
  have hg : Continuous g := hf.1.continuous.add (hν.const_smul r)
  have hp := (isPreconnected_range hg).subset_connectedComponentIn (mem_range_self a)
    (show range g ⊆ (range f)ᶜ from by rintro _ ⟨y, rfl⟩; exact hr y) (mem_range_self x)
  have he := connectedComponentIn_eq hp
  exact Or.inr (by
    change ¬ Bornology.IsBounded (connectedComponentIn (range f)ᶜ (g x))
    rw [← he]
    exact outside_at_support ha hpos r hrpos)

private theorem normal_slice {S : Type} [TopologicalSpace S] {ν : ℝ → S → E3}
    (h : ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Icc 0 1 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (ν t) :=
  h.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)

private theorem negate_normal {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f ν : S → E3} (h : (∀ x, ‖ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0)) : (∀ x, ‖-ν x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x, inner ℝ (-ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0) :=
  fun x => ⟨by simpa only [norm_neg] using (h x).1,
    fun v => by
      let w : E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v
      change inner ℝ (-ν x) w = 0
      have hw : inner ℝ (ν x) w = 0 := (h x).2 v
      rw [inner_neg_left, hw, neg_zero]⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 →
    OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro localOffset preserve S _ _ _ _ _ _ _ F safe hi0 hi1 single
  obtain ⟨smooth, imm, ν, hν, hn, hsafe⟩ := safe
  obtain ⟨e, he⟩ := exists_ne (0 : E3)
  have ht0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  obtain ⟨a, ha⟩ := supporting_point (imm 0 ht0).1.continuous e
  obtain ⟨b, hb⟩ := supporting_point (imm 1 ht1).1.continuous e
  have hlift (t) (ht : t ∈ Icc (0 : ℝ) 1) : Function.Injective (fun x => (F t x, ν t x)) := by
    intro x y h
    by_contra hxy
    exact hsafe t ht x y hxy (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hs := preserve S F ν smooth imm hν hn hlift hi0 hi1 single e he a b ha hb
  by_cases hp : 0 < inner ℝ e (ν 0 a)
  · exact ⟨ν, hν, hn, fun x =>
      ⟨outward_from_support localOffset (imm 0 ht0) hi0 (normal_slice hν ht0) (hn 0 ht0) ha hp x,
        outward_from_support localOffset (imm 1 ht1) hi1 (normal_slice hν ht1) (hn 1 ht1) hb
          (hs.mp hp) x⟩⟩
  · let μ (t : ℝ) (x : S) : E3 := -ν t x
    have hn' (t) (ht : t ∈ Icc (0 : ℝ) 1) := negate_normal (f := F t) (ν := ν t) (hn t ht)
    have hμ : ContinuousOn (fun p : ℝ × S => μ p.1 p.2) (Icc 0 1 ×ˢ univ) := hν.neg
    have hp0 : 0 < inner ℝ e (-ν 0 a) := by
      rw [inner_neg_right, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hp) (support_nonzero (imm 0 ht0) (hn 0 ht0) he ha)
    have hp1 : 0 < inner ℝ e (-ν 1 b) := by
      rw [inner_neg_right, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt (fun h => hp (hs.mpr h)))
        (support_nonzero (imm 1 ht1) (hn 1 ht1) he hb)
    have hμ0 := normal_slice (ν := μ) hμ ht0
    have hμ1 := normal_slice (ν := μ) hμ ht1
    refine ⟨μ, hμ, hn', fun x => ⟨?_, ?_⟩⟩
    · exact outward_from_support localOffset (f := F 0) (ν := μ 0) (imm 0 ht0)
        hi0 hμ0 (hn' 0 ht0) ha hp0 x
    · exact outward_from_support localOffset (f := F 1) (ν := μ 1) (imm 1 ht1)
        hi1 hμ1 (hn' 1 ht1) hb hp1 x

end OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
