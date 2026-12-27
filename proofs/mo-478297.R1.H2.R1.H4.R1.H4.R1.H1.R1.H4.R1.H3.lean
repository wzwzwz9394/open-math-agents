import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-!
Entries of the corner words on the alternating words of a free pair, by reduced-word geometry only.
Follows formula (32) of the preprint `Kadison's similarity theorem through uniform derivation estimates`
(OpenAI, 23 September 2026), without the conditional expectations used there.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma adjL (x : E →L[ℂ] E) (ξ η : E) : ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma adjR (x : E →L[ℂ] E) (ξ η : E) : ⟪ξ, x η⟫_ℂ = ⟪(star x) ξ, η⟫_ℂ := by
  rw [adjL, star_star]

/-- A closed subspace that is invariant under `g` and `star g` has a projection that commutes with `g`. -/
private lemma proj_commute (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (g : E →L[ℂ] E)
    (h1 : ∀ z ∈ Z, g z ∈ Z) (h2 : ∀ z ∈ Z, (star g) z ∈ Z) :
    g * Z.starProjection = Z.starProjection * g := by
  ext ξ
  change g (Z.starProjection ξ) = Z.starProjection (g ξ)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, adjL]
    exact Submodule.starProjection_inner_eq_zero ξ _ (h2 w hw)

private lemma insq (ξ : E) : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Alternating words of centered letters. -/
private def Good (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (l : List (Bool × (E →L[ℂ] E))) :
    Prop :=
  l.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ a ∈ l, a.2 ∈ Y a.1 ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0

private def wv (Ω : E) (l : List (Bool × (E →L[ℂ] E))) : E := (l.map Prod.snd).prod Ω

/-- Closed span of the words that do not start with a letter of colour `c`. -/
private def US (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∀ a ∈ l.head?, a.1 ≠ c) ∧ ξ = wv Ω l}).topologicalClosure

/-- Closed span of the words that start with a letter of colour `c`. -/
private def VS (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∃ a ∈ l.head?, a.1 = c) ∧ ξ = wv Ω l}).topologicalClosure

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

private lemma clspan_map {S : Set E} {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (x : E →L[ℂ] E)
    (h : ∀ ξ ∈ S, x ξ ∈ W) {ξ : E} (hξ : ξ ∈ (Submodule.span ℂ S).topologicalClosure) : x ξ ∈ W := by
  have h1 : Submodule.span ℂ S ≤ W.comap (x : E →ₗ[ℂ] E) := Submodule.span_le.mpr h
  have h2 : IsClosed ((W.comap (x : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    hW.preimage x.continuous
  exact Submodule.topologicalClosure_minimal _ h1 h2 hξ

private lemma wv_mem_U {c : Bool} {l} (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) :
    wv Ω l ∈ US Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma wv_mem_V {c : Bool} {l} (h : Good Y Ω l) (h' : ∃ a ∈ l.head?, a.1 = c) :
    wv Ω l ∈ VS Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma good_nil : Good Y Ω [] := ⟨List.isChain_nil, by simp⟩

private lemma vac_mem_U (c : Bool) : Ω ∈ US Y Ω c := by
  have h := wv_mem_U (Y := Y) (Ω := Ω) (c := c) (l := []) good_nil (by simp)
  have e : wv Ω [] = Ω := by simp [wv]
  rwa [e] at h

private lemma good_cons {c : Bool} {x : E →L[ℂ] E} {l} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0)
    (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) : Good Y Ω ((c, x) :: l) := by
  refine ⟨List.isChain_cons.mpr ⟨fun a ha => (h' a ha).symm, h.1⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hx, h0⟩
  · exact h.2 a ha

private lemma mul_U {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0) {u : E}
    (hu : u ∈ US Y Ω c) : x u ∈ VS Y Ω c := by
  refine clspan_map (Submodule.isClosed_topologicalClosure _) x ?_ hu
  rintro _ ⟨l, hl, hl', rfl⟩
  have h := wv_mem_V (good_cons hx h0 hl hl') ⟨(c, x), by simp, rfl⟩
  have e : wv Ω ((c, x) :: l) = x (wv Ω l) := by simp [wv]
  rwa [e] at h

private lemma V_le_U {c c' : Bool} (h : c ≠ c') : VS Y Ω c ≤ US Y Ω c' := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨l, hl, ⟨a, ha, hac⟩, rfl⟩
  refine ⟨l, hl, ?_, rfl⟩
  intro b hb
  have : a = b := Option.mem_unique ha hb
  rw [← this, hac]; exact h

private lemma center_zero (hΩ : ‖Ω‖ = 1) (x : E →L[ℂ] E) :
    ⟪(x - (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) • (1 : E →L[ℂ] E)) Ω, Ω⟫_ℂ = 0 := by
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, insq, hΩ]
  simp

private lemma center_mem {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (t : ℂ) :
    x - t • (1 : E →L[ℂ] E) ∈ Y c :=
  sub_mem hx ((Y c).smul_mem (one_mem _) t)

private lemma wv_star (l : List (Bool × (E →L[ℂ] E))) :
    ((l.map fun a => (a.1, star a.2)).reverse.map Prod.snd).prod = star (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.prod_cons,
      star_mul, List.map_nil, List.prod_nil, mul_one]
    rw [ih]

private lemma words_orth (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {l m} (hl : Good Y Ω l) (hl' : ∀ a ∈ l.head?, a.1 ≠ c) (hm : Good Y Ω m)
    (hm' : ∃ a ∈ m.head?, a.1 = c) : ⟪wv Ω l, wv Ω m⟫_ℂ = 0 := by
  have key := hfree ((m.map fun a => (a.1, star a.2)).reverse ++ l) ?_ ⟨?_, ?_⟩
  · unfold wv at key ⊢
    rw [List.map_append, List.prod_append, wv_star, mul_apply_eq_comp, adjL, star_star] at key
    exact key
  · obtain ⟨a, ha, -⟩ := hm'
    intro h
    have h2 := (List.append_eq_nil_iff.mp h).1
    simp only [List.reverse_eq_nil_iff, List.map_eq_nil_iff] at h2
    subst h2; simp at ha
  · rw [List.isChain_append]
    refine ⟨?_, hl.1, ?_⟩
    · rw [List.isChain_reverse, List.isChain_map]
      exact hm.1.imp fun a b h => h.symm
    · intro x hx y hy
      obtain ⟨a, ha, hac⟩ := hm'
      rw [List.getLast?_reverse, List.head?_map] at hx
      rw [Option.mem_def] at ha
      rw [ha] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      rw [← hx]
      change a.1 ≠ y.1
      rw [hac]; exact (hl' y hy).symm
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      refine ⟨star_mem (hm.2 b hb).1, ?_⟩
      change ⟪(star b.2) Ω, Ω⟫_ℂ = 0
      rw [adjL, star_star]
      exact inner_eq_zero_symm.mp (hm.2 b hb).2
    · exact hl.2 a ha

private lemma U_orth_V (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {u v : E} (hu : u ∈ US Y Ω c) (hv : v ∈ VS Y Ω c) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : VS Y Ω c ≤ (US Y Ω c)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨m, hm, hm', rfl⟩
    rw [US, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨l, hl, hl', rfl⟩ := hx; exact words_orth hfree hl hl' hm hm'
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) u hu

/-- All words together. -/
private lemma words_dense {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L) :
    (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure = ⊤ := by
  set Z := (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ l, Good Y Ω l → wv Ω l ∈ Z := fun l hl =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  have hinv : ∀ c, ∀ x ∈ Y c, ∀ z ∈ Z, x z ∈ Z := by
    intro c x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨l, hl, rfl⟩
    have gen : ∀ (y : E →L[ℂ] E), y ∈ Y c → ∀ m, Good Y Ω m → (∀ a ∈ m.head?, a.1 ≠ c) →
        y (wv Ω m) ∈ Z := by
      intro y hy m hm hm'
      set t := (starRingEnd ℂ ⟪y Ω, Ω⟫_ℂ)
      have h1 := hmem _ (good_cons (center_mem hy t) (center_zero hΩ y) hm hm')
      have h2 := Z.add_mem h1 (Z.smul_mem t (hmem m hm))
      have h3 : wv Ω ((c, y - t • (1 : E →L[ℂ] E)) :: m) + t • wv Ω m = y (wv Ω m) := by
        simp [wv, sub_mul]
      rwa [h3] at h2
    cases l with
    | nil => exact gen x hx [] good_nil (by simp)
    | cons a m =>
      by_cases hac : a.1 = c
      · obtain ⟨c', y⟩ := a
        simp only at hac
        subst hac
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have := gen (x * y) (mul_mem hx (hl.2 (c', y) (by simp)).1) m hgm
          (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have e : (x * y) (wv Ω m) = x (wv Ω ((c', y) :: m)) := by simp [wv]
        rwa [e] at this
      · exact gen x hx (a :: m) hl (by simpa using hac)
  have hcom : ∀ g ∈ (Y true : Set (E →L[ℂ] E)) ∪ Y false,
      g * Z.starProjection = Z.starProjection * g := by
    rintro g (hg | hg)
    · exact proj_commute Z g (hinv true g hg) (hinv true _ (star_mem hg))
    · exact proj_commute Z g (hinv false g hg) (hinv false _ (star_mem hg))
  have hΩZ : Ω ∈ Z := by
    have h := hmem [] good_nil
    have e : wv Ω [] = Ω := by simp [wv]
    rwa [e] at h
  have hsub : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ (Z : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
      rw [hL]; exact hx
    have h1 := hx' Z.starProjection (fun g hg => hcom g hg)
    have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) h1
    simp only [mul_apply_eq_comp] at h2
    rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
    rw [← h2]
    exact Submodule.starProjection_apply_mem _ _
  rw [eq_top_iff]
  intro ξ _
  exact hZc.closure_subset_iff.mpr hsub (hcyc ξ)

private lemma Uperp_le_V {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) (c : Bool) :
    (US Y Ω c)ᗮ ≤ VS Y Ω c := by
  intro z hz
  have hVc : IsClosed (VS Y Ω c : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (VS Y Ω c) := hVc.completeSpace_coe
  set v := (VS Y Ω c).starProjection z with hv
  have hvV : v ∈ VS Y Ω c := Submodule.starProjection_apply_mem _ _
  have h1 : ∀ w ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure,
      w ∈ (Submodule.span ℂ {z - v})ᗮ := by
    refine fun w hw => Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    by_cases h : ∃ a ∈ l.head?, a.1 = c
    · exact Submodule.starProjection_inner_eq_zero z _ (wv_mem_V hl h)
    · push_neg at h
      have hu := wv_mem_U hl h
      rw [inner_sub_left, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hu),
        inner_eq_zero_symm.mp (U_orth_V hfree hu hvV), sub_zero]
  rw [words_dense hΩ hcyc hL] at h1
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (z - v) trivial)
  have h3 : z = v := sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  rw [h3]; exact hvV

/-- Slicing: a letter of colour `c` acts on `US c` by its trace, up to orthogonal terms. -/
private lemma slice (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u w : E} (hu : u ∈ US Y Ω c) (hw : w ∈ US Y Ω c) :
    ⟪x u, w⟫_ℂ = ⟪x Ω, Ω⟫_ℂ * ⟪u, w⟫_ℂ := by
  set t := (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) with ht
  have h1 := mul_U (center_mem hx t) (center_zero hΩ x) hu
  have h2 := inner_eq_zero_symm.mp (U_orth_V hfree hw h1)
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, sub_eq_zero] at h2
  rw [h2, ht, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma slice_norm (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u : E} (hu : u ∈ US Y Ω c) : ‖x u‖ = ‖x Ω‖ * ‖u‖ := by
  have h1 := slice hΩ hfree (mul_mem (star_mem hx) hx) hu hu
  rw [mul_apply_eq_comp, mul_apply_eq_comp, adjL (star x), adjL (star x), star_star, insq,
    insq, insq] at h1
  have h2 : ‖x u‖ ^ 2 = ‖x Ω‖ ^ 2 * ‖u‖ ^ 2 := by exact_mod_cast h1
  rw [← mul_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- Bessel inequality for the vacuum slices of an orthonormal family of letters. -/
private lemma slice_bessel (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {ι : Type} [Fintype ι]
    [DecidableEq ι] (x : ι → E →L[ℂ] E) (hx : ∀ i, x i ∈ Y c)
    (ho : ∀ i j, ⟪(x j * star (x i)) Ω, Ω⟫_ℂ = if i = j then 1 else 0) (y : E)
    (z : ι → E) (hz : ∀ i, z i ∈ US Y Ω c) (hzz : ∀ i, ⟪z i, x i y⟫_ℂ = ⟪z i, z i⟫_ℂ) :
    ∑ i, ‖z i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set w := ∑ i, (star (x i)) (z i) with hw
  have h1 : ⟪w, y⟫_ℂ = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjL, star_star, hzz, insq]
  have h2 : ⟪w, w⟫_ℂ = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [adjR, star_star, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (hx i) (star_mem (hx i)))
        (hz i) (hz i), ho, if_pos rfl, one_mul, insq]
    · intro j _ hj
      rw [adjR, star_star, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (hx j) (star_mem (hx i)))
        (hz i) (hz j), ho, if_neg (Ne.symm hj), zero_mul]
    · simp
  rw [insq] at h2
  have h3 : ‖w‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by exact_mod_cast h2
  have h4 := norm_inner_le_norm (𝕜 := ℂ) w y
  have h5 : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  rw [h1, Complex.norm_real, Real.norm_of_nonneg h5] at h4
  rw [← h3] at h4 ⊢
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; nlinarith [sq_nonneg ‖y‖]
  · have : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have : ‖w‖ ≤ ‖y‖ := by nlinarith
    gcongr

private lemma norm_sum_orth (R : ℕ → E) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ k, ‖R k‖ ^ 2 ≤ C ^ 2 / N) (hN : 0 < N)
    (ho : ∀ j k, j ≠ k → ⟪R j, R k⟫_ℂ = 0) : ‖∑ k ∈ Finset.range N, R k‖ ≤ C := by
  have h1 : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, R k‖ ^ 2 ≤ n * (C ^ 2 / N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 : ⟪∑ k ∈ Finset.range n, R k, R n⟫_ℂ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun k hk => ho k n (by have := Finset.mem_range.mp hk; omega)
      have h2 := norm_add_sq (𝕜 := ℂ) (∑ k ∈ Finset.range n, R k) (R n)
      rw [h0] at h2
      simp only [map_zero, mul_zero, add_zero] at h2
      rw [h2]
      push_cast
      nlinarith [hR n]
  have h2 := h1 N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_div_cancel₀ _ hN'.ne'] at h2
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp h2

private theorem entries {D A : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {N : ℕ} {e s d : E →L[ℂ] E}
    (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0)
    (hN : 2 ≤ N) (heD : e ∈ D) (hep : IsStarProjection e) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ))
    (hsA : s ∈ A) (hss : star s = s) (hs2 : s * s = 1) (hs0 : ⟪s Ω, Ω⟫_ℂ = 0)
    (hdD : d ∈ D) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) (hde : d * e = e) :
    (∀ a ∈ A, ‖(∑ k ∈ Finset.range N, e * (s * d) ^ k) (a Ω)‖ ≤ ‖a Ω‖) ∧
      ∀ (l j k : ℕ), ∀ a ∈ A, ∀ b ∈ A,
        ⟪(e * (d * s) ^ (l + 1) * e) ((e * (s * d) ^ k) (a Ω)), (e * (s * d) ^ j) (b Ω)⟫_ℂ =
          1 / (N : ℂ) ^ 2 * ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
            (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ) := by
  set Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => if c then D else A with hY
  have hfree' : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0 := by
    intro l hl hg
    refine hfree l hl hg.1 fun a ha => ?_
    have h1 := hg.2 a ha
    refine ⟨fun h => ?_, fun h => ?_, h1.2⟩
    · have := h1.1; rw [h] at this; exact this
    · have := h1.1; rw [h] at this; exact this
  have hVU : VS Y Ω false ≤ US Y Ω true := V_le_U (by decide)
  have hVU' : VS Y Ω true ≤ US Y Ω false := V_le_U (by decide)
  have hbase : ∀ v ∈ A, v Ω ∈ US Y Ω true := by
    intro v hv
    set c := (starRingEnd ℂ ⟪v Ω, Ω⟫_ℂ)
    have h2 : (v - c • (1 : E →L[ℂ] E)) Ω ∈ VS Y Ω false :=
      mul_U (center_mem (Y := Y) (c := false) hv c) (center_zero hΩ v) (vac_mem_U _)
    have h3 : v Ω = (v - c • (1 : E →L[ℂ] E)) Ω + c • Ω := by simp
    rw [h3]
    exact Submodule.add_mem _ (hVU h2) (Submodule.smul_mem _ _ (vac_mem_U _))
  have hdU : ∀ ζ ∈ US Y Ω true, d ζ ∈ VS Y Ω true := fun ζ hζ =>
    mul_U (Y := Y) (c := true) hdD hd0 hζ
  have hsV : ∀ ζ ∈ VS Y Ω true, s ζ ∈ US Y Ω true := fun ζ hζ =>
    hVU (mul_U (Y := Y) (c := false) hsA hs0 (hVU' hζ))
  set u : E →L[ℂ] E := s * d with hu
  have hpow : ∀ n, ∀ ζ ∈ US Y Ω true, (u ^ n) ζ ∈ US Y Ω true := by
    intro n
    induction n with
    | zero => intro ζ hζ; simpa using hζ
    | succ n ih =>
      intro ζ hζ
      rw [pow_succ', mul_apply_eq_comp]
      exact hsV _ (hdU _ (ih ζ hζ))
  have huinv : d * s * u = 1 := by
    rw [hu, mul_assoc, ← mul_assoc s s d, hs2, one_mul, hd2]
  have huiso : ∀ n, ∀ ξ η, ⟪(u ^ n) ξ, (u ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n
    induction n with
    | zero => intro ξ η; simp
    | succ n ih =>
      intro ξ η
      have hp : ∀ ζ, (u ^ (n + 1)) ζ = (u ^ n) (u ζ) := fun ζ => by rw [pow_succ]; rfl
      rw [hp, hp, ih, adjL, ← mul_apply_eq_comp]
      have : star u * u = 1 := by rw [hu, star_mul, hss, hds, ← hu, huinv]
      rw [this, one_apply_eq_self]
  -- words that start with `s d` or `s V` are orthogonal to the base
  have horth : ∀ ζ ∈ VS Y Ω true, ∀ b ∈ A, ⟪s ζ, b Ω⟫_ℂ = 0 := by
    intro ζ hζ b hb
    rw [adjL, hss]
    exact inner_eq_zero_symm.mp (U_orth_V hfree' (hbase (s * b) (mul_mem hsA hb)) hζ)
  have hoff : ∀ n, ∀ ζ ∈ VS Y Ω true, ∀ b ∈ A, ⟪(u ^ n) (s ζ), b Ω⟫_ℂ = 0 := by
    intro n ζ hζ b hb
    cases n with
    | zero => simpa using horth ζ hζ b hb
    | succ n =>
      rw [pow_succ', mul_apply_eq_comp]
      exact horth _ (hdU _ (hpow n _ (hsV _ hζ))) b hb
  have hoff' : ∀ n, ∀ a ∈ A, ∀ b ∈ A, ⟪(u ^ (n + 1)) (a Ω), b Ω⟫_ℂ = 0 := by
    intro n a ha b hb
    rw [pow_succ', mul_apply_eq_comp]
    exact horth _ (hdU _ (hpow n _ (hbase a ha))) b hb
  have hin : ∀ k j, ∀ a ∈ A, ∀ b ∈ A, ⟪(u ^ k) (a Ω), (u ^ j) (b Ω)⟫_ℂ =
      if k = j then ⟪a Ω, b Ω⟫_ℂ else 0 := by
    intro k j a ha b hb
    rcases lt_trichotomy k j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), add_assoc, pow_add, mul_apply_eq_comp, huiso]
      exact inner_eq_zero_symm.mp (hoff' p b hb a ha)
    · rw [if_pos h, h, huiso]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), add_assoc, pow_add, mul_apply_eq_comp, huiso]
      exact hoff' p a ha b hb
  have hes : star e = e := hep.isSelfAdjoint.star_eq
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hee' : ∀ ξ, e (e ξ) = e ξ := fun ξ => by rw [← mul_apply_eq_comp, hee]
  have hed : e * d = e := by
    have := congrArg star hde
    rwa [star_mul, hes, hds] at this
  set τ : ℂ := 1 / (N : ℂ) with hτ
  have hsl : ∀ ζ ∈ US Y Ω true, ∀ ζ' ∈ US Y Ω true, ⟪e ζ, ζ'⟫_ℂ = τ * ⟪ζ, ζ'⟫_ℂ := by
    intro ζ hζ ζ' hζ'
    rw [slice (Y := Y) (c := true) hΩ hfree' heD hζ hζ', heτ]
  have hτr : (starRingEnd ℂ) τ = τ := by rw [hτ]; simp
  have hein : ∀ ζ ∈ US Y Ω true, ∀ ζ' ∈ US Y Ω true, ⟪e ζ, e ζ'⟫_ℂ = τ * ⟪ζ, ζ'⟫_ℂ := by
    intro ζ hζ ζ' hζ'
    rw [adjR, hes, hee', hsl ζ hζ ζ' hζ']
  constructor
  · intro a ha
    rw [ContinuousLinearMap.sum_apply]
    refine norm_sum_orth _ N _ (norm_nonneg _) (fun k => ?_) (by omega) fun j k hjk => ?_
    · have h1 := hein _ (hpow k _ (hbase a ha)) _ (hpow k _ (hbase a ha))
      rw [huiso, insq, insq] at h1
      have h2 : ((‖e ((u ^ k) (a Ω))‖ ^ 2 : ℝ) : ℂ) = ((‖a Ω‖ ^ 2 / N : ℝ) : ℂ) := by
        rw [h1, hτ]; push_cast; ring
      exact (Complex.ofReal_injective h2).le
    · change ⟪e ((u ^ j) (a Ω)), e ((u ^ k) (a Ω))⟫_ℂ = 0
      rw [hein _ (hpow j _ (hbase a ha)) _ (hpow k _ (hbase a ha)), hin j k a ha a ha, if_neg hjk,
        mul_zero]
  intro l j k a ha b hb
  set X := (u ^ k) (a Ω) with hX
  set Z := (u ^ j) (b Ω) with hZ
  have hXU : X ∈ US Y Ω true := hpow k _ (hbase a ha)
  have hZU : Z ∈ US Y Ω true := hpow j _ (hbase b hb)
  -- `(d s)^(l+1) = d (s d)^l s`
  have hw : ∀ n : ℕ, (d * s) ^ (n + 1) = d * (u ^ n * s) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ih, pow_succ', hu]; simp only [mul_assoc]
  have hwu : ∀ n : ℕ, (d * s) ^ n * u ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (d * s) u, huinv, one_mul, ih]
  set e₀ : E →L[ℂ] E := e - τ • (1 : E →L[ℂ] E) with he₀
  have he₀D : e₀ ∈ D := sub_mem heD (D.smul_mem (one_mem _) τ)
  have he₀0 : ⟪e₀ Ω, Ω⟫_ℂ = 0 := by
    have := center_zero hΩ e
    rwa [heτ, hτr] at this
  have he₀X : e₀ X ∈ VS Y Ω true := mul_U (Y := Y) (c := true) he₀D he₀0 hXU
  have hsplit : e X = e₀ X + τ • X := by simp [he₀]
  have hL : ⟪(e * (d * s) ^ (l + 1) * e) ((e * u ^ k) (a Ω)), (e * u ^ j) (b Ω)⟫_ℂ =
      ⟪e (((d * s) ^ (l + 1)) (e₀ X)), Z⟫_ℂ + τ * ⟪e (((d * s) ^ (l + 1)) X), Z⟫_ℂ := by
    have h1 : (e * (d * s) ^ (l + 1) * e) ((e * u ^ k) (a Ω)) = e (((d * s) ^ (l + 1)) (e X)) := by
      change e (((d * s) ^ (l + 1)) (e (e X))) = _
      rw [hee']
    have h2 : (e * u ^ j) (b Ω) = e Z := rfl
    rw [h1, h2, adjR e, hes, hee', hsplit, map_add, map_add, map_smul, map_smul, inner_add_left,
      inner_smul_left, hτr]
  have hedξ : ∀ ξ, e (d ξ) = e ξ := fun ξ => by rw [← mul_apply_eq_comp, hed]
  -- the part with the centered endpoint
  have hA : ⟪e (((d * s) ^ (l + 1)) (e₀ X)), Z⟫_ℂ =
      τ ^ 2 * ((if j = k + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ) := by
    have h1 : e (((d * s) ^ (l + 1)) (e₀ X)) = e ((u ^ l) (s (e₀ X))) := by
      rw [hw]; exact hedξ _
    rw [h1, hsl _ (hpow l _ (hsV _ he₀X)) _ hZU]
    rcases lt_or_ge l j with h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h2 : Z = (u ^ l) (s (d ((u ^ p) (b Ω)))) := by
        rw [hZ, add_assoc, pow_add, pow_succ']; rfl
      have h3 : ⟪e₀ X, d ((u ^ p) (b Ω))⟫_ℂ = τ * ⟪X, (u ^ p) (b Ω)⟫_ℂ := by
        rw [adjR, hds, ← mul_apply_eq_comp,
          slice (Y := Y) (c := true) hΩ hfree' (mul_mem hdD he₀D) hXU (hpow p _ (hbase b hb))]
        congr 1
        have h4 : d * e₀ = e - τ • d := by rw [he₀, mul_sub, hde, mul_smul_comm, mul_one]
        rw [h4, ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
          inner_smul_left, hd0, heτ, mul_zero, sub_zero]
      rw [h2, huiso, adjR s, hss, ← mul_apply_eq_comp s s, hs2, one_apply_eq_self, h3, hX,
        hin k p a ha b hb]
      by_cases hkp : k = p
      · rw [if_pos hkp, if_pos (by omega)]; ring
      · rw [if_neg hkp, if_neg (by omega)]; ring
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hZ, pow_add, mul_apply_eq_comp, huiso, hoff p _ he₀X b hb, if_neg (by omega)]
      ring
  have hB : ⟪e (((d * s) ^ (l + 1)) X), Z⟫_ℂ =
      τ * ((if k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
        (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ) := by
    rcases lt_or_ge l k with h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h2 : ((d * s) ^ (l + 1)) X = (u ^ p) (a Ω) := by
        rw [hX, show l + p + 1 = (l + 1) + p by ring, pow_add u (l + 1) p, mul_apply_eq_comp,
          ← mul_apply_eq_comp ((d * s) ^ (l + 1)), hwu, one_apply_eq_self]
      rw [h2, hsl _ (hpow p _ (hbase a ha)) _ hZU, hZ, hin p j a ha b hb,
        if_neg (by omega : ¬ l = j + (l + p + 1))]
      by_cases hpj : p = j
      · rw [if_pos hpj, if_pos (by omega)]; ring
      · rw [if_neg hpj, if_neg (by omega)]; ring
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
      have h2 : ((d * s) ^ (k + p + 1)) X = d ((u ^ p) ((s * a) Ω)) := by
        rw [hX, show k + p + 1 = (p + 1) + k by ring, pow_add (d * s) (p + 1) k, mul_apply_eq_comp,
          ← mul_apply_eq_comp ((d * s) ^ k), hwu, one_apply_eq_self, hw]
        rfl
      have hsa : s * a ∈ A := mul_mem hsA ha
      rw [h2, hedξ, hsl _ (hpow p _ (hbase _ hsa)) _ hZU, hZ, hin p j _ hsa b hb,
        if_neg (by omega : ¬ k = j + (k + p + 1))]
      by_cases hpj : p = j
      · rw [if_pos hpj, if_pos (by omega)]; ring
      · rw [if_neg hpj, if_neg (by omega)]; ring
  rw [hL, hA, hB]
  have hN2 : 1 / (N : ℂ) ^ 2 = τ ^ 2 := by rw [hτ, div_pow, one_pow]
  rw [hN2]
  by_cases h1 : j = k + (l + 1)
  · rw [if_pos h1, if_neg (by omega : ¬ k = j + (l + 1)), if_pos (Or.inl h1)]; ring
  · by_cases h2 : k = j + (l + 1)
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]; ring
    · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩)]; ring

end Kit

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3
  intro E _ _ _ L D A F Ω N e s d hΩ _ _ _ _ _ _ _ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3.entries hΩ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde
