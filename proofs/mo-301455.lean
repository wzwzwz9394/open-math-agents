import OMAStatements.S_mo_301455
import Mathlib
-- Credit: @mk1over137-source
-- ID: mo-301455
-- UTC: 2026-12-25T12:52:00Z
-- SHA: d543c8eb6d2325ff48fdb3015d5413d174db0516
-- Model: GPT-6

open MeasureTheory Filter OMA.S_mo_301455
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_301455.main := by
  classical
  intro X m μ V av mv tv tx f j hf hd ha
  constructor
  swap
  · rintro ⟨s, d, _, hs, _⟩ a b h
    apply hf
    rw [← hs, ← hs, h]
  intro hj
  let R : Submodule ℝ ((X →ₘ[μ] ℝ) × (X → ℝ)) :=
    { carrier := {p | p.2 =ᵐ[μ] (p.1 : X → ℝ)}
      zero_mem' := AEEqFun.coeFn_zero.symm
      add_mem' := by
        intro a b h k
        change a.2 =ᵐ[μ] (a.1 : X → ℝ) at h
        change b.2 =ᵐ[μ] (b.1 : X → ℝ) at k
        exact (EventuallyEq.add h k).trans (AEEqFun.coeFn_add a.1 b.1).symm
      smul_mem' := by
        intro c a h
        apply EventuallyEq.trans _ (AEEqFun.coeFn_smul c a.1).symm
        exact (show a.2 =ᵐ[μ] (a.1 : X → ℝ) from h).mono fun x hx => congrArg (c • ·) hx }
  let q := (LinearMap.fst ℝ (X →ₘ[μ] ℝ) (X → ℝ)).comp R.subtype
  obtain ⟨r, hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (fun a => ⟨⟨(a, (a : X → ℝ)), show (a : X → ℝ) =ᵐ[μ] (a : X → ℝ) from EventuallyEq.rfl⟩, rfl⟩))
  let b := (LinearMap.snd ℝ (X →ₘ[μ] ℝ) (X → ℝ)).comp (R.subtype.comp r)
  have hb (a) : b a =ᵐ[μ] (a : X → ℝ) := by
    have e : (r a).val.1 = a := LinearMap.congr_fun hr a
    exact (show b a =ᵐ[μ] ((r a).val.1 : X → ℝ) from (r a).property).trans
      (by rw [e])
  let J : V →ₗ[ℝ] (X →ₘ[μ] ℝ) := { toFun := fun v => (j v).val, map_add' := by intros; rw [map_add]; rfl, map_smul' := by intros; rw [map_smul]; rfl }
  obtain ⟨k, hk⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (fun _ _ h => hj (Subtype.ext h)))
  let s := b + (f - b.comp J).comp k
  have hs (a) : s a =ᵐ[μ] (a : X → ℝ) := by
    filter_upwards [hb a, ha (k a), hb (J (k a))] with x h u v
    change b a x + (f (k a) x - b (J (k a)) x) = _
    rw [h, u, v, show (j (k a) : X → ℝ) = (J (k a) : X → ℝ) from rfl, sub_self, add_zero]
  have hv (v) : s (j v).val = f v := by
    change b (J v) + (f (k (J v)) - b (J (k (J v)))) = _
    rw [show k (J v) = v from LinearMap.congr_fun hk v]
    abel
  have gp (g h : X → ℝ) (e : graph g = graph h) : g = h := by
    funext x
    have hx : Sum.inl (x, g x) ∈ graph h := e ▸ (show Sum.inl (x, g x) ∈ graph g from ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := hx
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hy
    exact hy.2.symm.trans (congrArg h hy.1)
  have pc : Function.Injective (@pointCode X) := by
    intro g h e
    exact gp g h (eq_of_heq (Sigma.mk.inj e).2)
  have sc : Function.Injective (classCode s) := by
    intro a b' e
    have he : s a = s b' := pc e
    exact AEEqFun.ext ((hs a).symm.trans (he.symm ▸ hs b' : s a =ᵐ[μ] (b' : X → ℝ)))
  have hc : Function.Injective (hilbertCode s) := fun _ _ e => Subtype.ext (sc e)
  have hp : Function.Injective (pairing j) := by
    intro x y e
    apply (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).injective
    apply ContinuousLinearMap.ext
    exact congrFun (hd.equalizer (InnerProductSpace.toDual ℝ _ x).continuous
      (InnerProductSpace.toDual ℝ _ y).continuous (funext fun v => DFunLike.congr_fun e v))
  have dg : Function.Injective (dualGraph f) := by
    intro T S e
    have he : Set.range (fun v => insert (Sum.inr (T v)) (graph (f v))) =
        Set.range (fun v => insert (Sum.inr (S v)) (graph (f v))) :=
      eq_of_heq (Sigma.mk.inj e).2
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, hw⟩ := (show insert (Sum.inr (T v)) (graph (f v)) ∈
        Set.range (fun u => insert (Sum.inr (S u)) (graph (f u))) from he ▸ ⟨v, rfl⟩)
    have hfw : f w = f v := by
      funext x
      have h : Sum.inl (x, f w x) ∈ insert (Sum.inr (T v)) (graph (f v)) := by
        rw [← hw]
        exact Set.mem_insert_of_mem _ ⟨x, rfl⟩
      simp [graph] at h
      exact h.symm
    have ew := hf hfw
    subst w
    have h : Sum.inr (S v) ∈ insert (Sum.inr (T v)) (graph (f v)) := by
      rw [← hw]
      exact Set.mem_insert _ _
    simp [graph] at h
    exact h.symm
  let d := Function.extend (pairing j) (hilbertCode s) (dualGraph f)
  have de (h) : d (pairing j h) = hilbertCode s h := hp.extend_apply _ _ _
  have dn (T) (h : T ∉ Set.range (pairing j)) : d T = dualGraph f T :=
    Function.extend_apply' _ _ _ h
  have di : Function.Injective d := by
    intro T S e
    by_cases ht : T ∈ Set.range (pairing j) <;> by_cases hu : S ∈ Set.range (pairing j)
    · obtain ⟨x, rfl⟩ := ht
      obtain ⟨y, rfl⟩ := hu
      rw [de, de] at e
      exact congrArg _ (hc e)
    · obtain ⟨x, rfl⟩ := ht
      rw [de, dn _ hu] at e
      exact absurd (congrArg Sigma.fst e) (by change (1 : ℕ) ≠ 2; decide)
    · obtain ⟨x, rfl⟩ := hu
      rw [de, dn _ ht] at e
      exact absurd (congrArg Sigma.fst e) (by change (2 : ℕ) ≠ 1; decide)
    · rw [dn _ ht, dn _ hu] at e
      exact dg e
  refine ⟨s, d, hs, hv, sc, hc, di, fun v => congrArg pointCode (hv v), de, dn, ?_,
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩, ?_⟩
  · intro h
    exact ⟨fun ⟨a, ha', e⟩ => (show h.val ∈ localClasses μ from sc e ▸ ha'),
      fun h' => ⟨h.val, h', rfl⟩⟩
  intro U hu
  let I := Finset (UniverseOf X)
  let F := U.toFilter
  let H := ↥(Lp ℝ 2 μ)
  have gi {A B : Type} {g : A → B} (hg : Function.Injective g) :
      Function.Injective (Germ.map (l := F) g) := by
    intro x y
    refine Germ.inductionOn₂ x y ?_
    intro a b e
    rw [Germ.map_coe, Germ.map_coe, Germ.coe_eq] at e
    exact Germ.coe_eq.mpr (e.mono fun _ h => hg h)
  refine ⟨gi hc, gi di, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine Germ.inductionOn₂ x y ?_
    intro a b e
    apply Germ.coe_eq.mpr
    by_cases ne : Nonempty X
    · have pick (i : I) : ∃ t : X, s (a i).val t = s (b i).val t → a i = b i := by
        by_cases he : s (a i).val = s (b i).val
        · exact ⟨ne.some, fun _ => hc (congrArg pointCode he)⟩
        · obtain ⟨t, ht⟩ := Function.ne_iff.mp he
          exact ⟨t, fun h => (ht h).elim⟩
      choose t ht using pick
      have et := congrFun e (t : Germ F X)
      unfold evalStar at et
      rw [Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq] at et
      exact et.mono fun i h => ht i h
    · exact Eventually.of_forall fun i => hc (congrArg pointCode
        (show s (a i).val = s (b i).val from funext fun t => (ne ⟨t⟩).elim))
  · intro a
    refine Germ.inductionOn a ?_
    intro b
    funext x
    refine Germ.inductionOn x ?_
    intro t
    unfold evalStar
    rw [Germ.map_coe, Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq]
    exact Eventually.of_forall fun i => congrFun (hv (b i)) (t i)
  · intro x
    refine Germ.inductionOn x ?_
    intro a
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, Germ.coe_eq]
    exact Eventually.of_forall fun i => de (a i)
  · ext x
    constructor
    · rintro ⟨a, rfl, ha'⟩
      exact ⟨⟨a, rfl, ha'.mono fun _ h => h.1⟩, ⟨a, rfl, ha'.mono fun _ h => h.2⟩⟩
    · rintro ⟨⟨a, rfl, ha'⟩, ⟨b, e, hb'⟩⟩
      refine ⟨a, rfl, ?_⟩
      filter_upwards [ha', hb', Germ.coe_eq.mp e] with i h k' he
      exact ⟨h, he ▸ k'⟩
  let E := fun v => pointCode (f v)
  let W := stage E j
  have fd (l : I) : FiniteDimensional ℝ (W l) :=
    FiniteDimensional.span_of_finite ℝ (((l.finite_toSet).preimage
      (show Set.InjOn E _ from (pc.comp hf).injOn)).image j)
  have wr (i : I) : W i ≤ LinearMap.range j.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  refine ⟨fd, ?_, ?_, ?_⟩
  · intro h
    constructor
    · rintro ⟨a, e, ha'⟩
      change (a : Germ F H) = ((fun _ : I => h) : Germ F H) at e
      obtain ⟨i, hi, he⟩ := (ha'.and (Germ.coe_eq.mp e)).exists
      exact he ▸ (show a i ∈ Set.range j from wr i hi)
    · rintro ⟨v, rfl⟩
      refine ⟨fun _ => j v, rfl, ?_⟩
      filter_upwards [(eventually_ge_atTop ({E v} : I)).filter_mono hu] with i hi
      exact Submodule.subset_span ⟨v, hi (Finset.mem_singleton_self _), rfl⟩
  · rintro _ ⟨a, rfl, ha'⟩
    refine ⟨((fun i => Function.invFun j (a i)) : I → V), ?_⟩
    rw [Germ.map_coe, Germ.coe_eq]
    exact ha'.mono fun i hi => Function.invFun_eq (show a i ∈ Set.range j from wr i hi)
  let : ∀ i : I, FiniteDimensional ℝ (W i) := fd
  let p := fun i => (W i).starProjection
  let P : Germ F H →ₗ[ℝ] Germ F H :=
    { toFun := Germ.map' (fun a i => p i (a i)) (by
        intro a b h
        exact h.mono fun i hi => congrArg (p i) hi)
      map_add' := by
        intro x y
        refine Germ.inductionOn₂ x y ?_
        intro a b
        change ((fun i => p i (a i + b i)) : Germ F H) = ((fun i => p i (a i) + p i (b i)) : Germ F H)
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun i => map_add (p i) (a i) (b i)
      map_smul' := by
        intro c x
        refine Germ.inductionOn x ?_
        intro a
        change ((fun i => p i (c • a i)) : Germ F H) = ((fun i => c • p i (a i)) : Germ F H)
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun i => map_smul (p i) c (a i) }
  refine ⟨P, ?_⟩
  intro x y
  refine Germ.inductionOn₂ x y ?_
  intro a b
  let c := fun i => p i (a i)
  change (c : Germ F H) = (b : Germ F H) ↔ _
  have orth (i : I) (z : H) (hz : z ∈ W i) : inner ℝ (c i) z = inner ℝ (a i) z := by
    have h := (W i).starProjection_inner_eq_zero (a i) z hz
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have cm (i) : c i ∈ W i := (W i).starProjection_apply_mem _
  constructor
  · intro e
    rw [← e]
    refine ⟨⟨c, rfl, Eventually.of_forall cm⟩, ?_⟩
    rintro _ ⟨z, rfl, hz⟩
    rw [Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq]
    exact hz.mono fun i hi => orth i _ hi
  · rintro ⟨⟨b', eb, hb'⟩, he⟩
    have hm : ∀ᶠ i in F, b i ∈ W i := by
      filter_upwards [Germ.coe_eq.mp eb, hb'] with i e h
      exact e ▸ h
    have hz : ∀ᶠ i in F, (c - b) i ∈ W i :=
      hm.mono fun i hi => (W i).sub_mem (cm i) hi
    have h := he _ ⟨c - b, rfl, hz⟩
    rw [Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq] at h
    apply Germ.coe_eq.mpr
    filter_upwards [hz, h] with i hi eq
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((orth i _ hi).trans eq.symm)
