import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
Propagation along repeated letters in the tracial free product `D * A` (Lemma 4.2 of the preprint
`Kadison's similarity theorem through uniform derivation estimates`, OpenAI, 23 September 2026).

The proof here is finite: the weak limit along the powers of a Haar unitary in the paper is replaced
by a Bessel inequality for the vacuum slices of finitely many orthonormal diagonal letters that sit in
one large matrix algebra (`slice_bessel`, `exists_letters`). Other parts:
- `words_dense`, `U_orth_V`, `slice`: word geometry of a free pair, from the moment condition only;
- `right_support`: the right support of `c = q c` has trace at most the trace of `q` (resolvents).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3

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

/-- The right support of `c = q c` has trace at most the trace of `q`. -/
private lemma right_support {L : StarSubalgebra ℂ (E →L[ℂ] E)} {S : Set (E →L[ℂ] E)} {Ω : E}
    (hS : ∀ g ∈ S, star g ∈ S) (hL : Set.centralizer S = L)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {c q : E →L[ℂ] E} (hc : c ∈ L) (hqp : IsStarProjection q) (hqc : q * c = c) :
    ∃ r ∈ L, IsStarProjection r ∧ c * r = c ∧ (⟪r Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
  have hcomm : ∀ x ∈ L, ∀ g ∈ S, g * x = x * g := by
    intro x hx g hg
    have hx' : x ∈ Set.centralizer S := by rw [hL]; exact hx
    exact hx' g hg
  set B : E →L[ℂ] E := star c * c with hB
  have hBL : B ∈ L := mul_mem (star_mem hc) hc
  have hBc : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪c ξ, c η⟫_ℂ := by
    intro ξ η; rw [hB, mul_apply_eq_comp, adjL, star_star]
  have hBs : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪ξ, B η⟫_ℂ := by
    intro ξ η; rw [hBc, hB, mul_apply_eq_comp, adjL c, ]
  set Z : Submodule ℂ E := (LinearMap.ker (B : E →ₗ[ℂ] E))ᗮ with hZ
  set r := Z.starProjection with hr
  have hker : ∀ ξ, B ξ = 0 → c ξ = 0 := by
    intro ξ h
    have := hBc ξ ξ
    rw [h, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  have hkc : IsClosed ((LinearMap.ker (B : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    B.isClosed_ker
  haveI : CompleteSpace (LinearMap.ker (B : E →ₗ[ℂ] E)) := hkc.completeSpace_coe
  have hBr : ∀ ξ, B (r ξ) = B ξ := by
    intro ξ
    have h1 : ξ - r ξ ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    rw [hZ, Submodule.orthogonal_orthogonal] at h1
    have h2 : B (ξ - r ξ) = 0 := h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hcr : c * r = c := by
    ext ξ
    have h1 : c (ξ - r ξ) = 0 := hker _ (by rw [map_sub, hBr, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hrL : r ∈ L := by
    rw [← SetLike.mem_coe, ← hL]
    intro g hg
    refine proj_commute Z g ?_ ?_
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B ((star g) u) = 0
      have h1 := hcomm B hBL (star g) (hS g hg)
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR, star_star]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B (g u) = 0
      have h1 := hcomm B hBL g hg
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
  refine ⟨r, hrL, isStarProjection_starProjection, hcr, ?_⟩
  -- the resolvent estimate
  have hpos : ∀ ξ, 0 ≤ (⟪B ξ, ξ⟫_ℂ).re := by
    intro ξ; rw [hBc]; exact inner_self_nonneg (𝕜 := ℂ)
  have hres : ∀ ε : ℝ, 0 < ε → ∃ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) ∧
      (∀ ξ, R (B ξ) = B (R ξ)) := by
    intro ε hε
    have hBp : (0 : E →L[ℂ] E) ≤ B := star_mul_self_nonneg c
    have hu : IsUnit (B + (ε : ℂ) • (1 : E →L[ℂ] E)) := by
      have h1 : ((ε : ℝ) • (1 : E →L[ℂ] E)) ≤ B + (ε : ℂ) • (1 : E →L[ℂ] E) := by
        have : ((ε : ℂ) • (1 : E →L[ℂ] E)) = ((ε : ℝ) • (1 : E →L[ℂ] E)) := by
          ext; simp
        rw [this]; exact le_add_of_nonneg_left hBp
      refine CStarAlgebra.isUnit_of_le _ h1 ?_
      exact IsStrictlyPositive.smul hε isStrictlyPositive_one
    obtain ⟨u, hu⟩ := hu
    have huL : ∀ g ∈ S, g * (u : E →L[ℂ] E) = u * g := by
      intro g hg
      rw [hu, mul_add, add_mul, hcomm B hBL g hg]
      simp
    have huB : B * (u : E →L[ℂ] E) = u * B := by
      rw [hu, mul_add, add_mul]; simp
    have hinv : ∀ g : E →L[ℂ] E, g * (u : E →L[ℂ] E) = u * g →
        g * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (u⁻¹ : (E →L[ℂ] E)ˣ) * g := by
      intro g hg
      exact (Commute.units_inv_right (show Commute g (u : E →L[ℂ] E) from hg)).eq
    refine ⟨((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E), ?_, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← hL]
      intro g hg
      exact hinv g (huL g hg)
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) u.mul_inv
      rw [hu] at h1
      simpa using h1
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) (hinv B huB)
      simpa using h1.symm
  have hcontr : ∀ ε : ℝ, 0 < ε → ∀ w : E, ‖B w‖ ≤ ‖B w + (ε : ℂ) • w‖ := by
    intro ε hε w
    have h1 := norm_add_sq (𝕜 := ℂ) (B w) ((ε : ℂ) • w)
    rw [inner_smul_right] at h1
    have h2 : 0 ≤ RCLike.re ((ε : ℂ) * ⟪B w, w⟫_ℂ) := by
      change 0 ≤ ((ε : ℂ) * ⟪B w, w⟫_ℂ).re
      rw [Complex.re_ofReal_mul]; exact mul_nonneg hε.le (hpos w)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖(ε : ℂ) • w‖])
  have htrace : ∀ ε : ℝ, 0 < ε → ∀ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) →
      (⟪(B * R) Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
    intro ε hε R hR hRe
    have h1 : ⟪(B * R) Ω, Ω⟫_ℂ = ⟪(c * R * star c) Ω, Ω⟫_ℂ := by
      rw [hB, mul_assoc, htr _ (star_mem hc) _ (mul_mem hc hR)]
    set ζ := R ((star c) Ω) with hζ
    have h2 := hRe ((star c) Ω)
    rw [← hζ] at h2
    have h3 : ⟪(c * R * star c) Ω, Ω⟫_ℂ = ⟪c ζ, Ω⟫_ℂ := rfl
    have h4 : c ζ = q (c ζ) := by
      conv_lhs => rw [← hqc]
      rfl
    have h5 : ⟪c ζ, Ω⟫_ℂ = ⟪c ζ, q Ω⟫_ℂ := by
      conv_lhs => rw [h4, adjL, hqp.isSelfAdjoint.star_eq]
    have h6 : ⟪c ζ, Ω⟫_ℂ = ⟪ζ, B ζ⟫_ℂ + (ε : ℂ) * ⟪ζ, ζ⟫_ℂ := by
      rw [adjL, ← h2, inner_add_right, inner_smul_right]
    have h7 : ‖c ζ‖ ^ 2 ≤ (⟪c ζ, Ω⟫_ℂ).re := by
      rw [h6, ← hBs, hBc, insq, insq]
      have : (((‖c ζ‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) =
        ((‖c ζ‖ ^ 2 + ε * ‖ζ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      refine le_of_le_of_eq ?_ (congrArg Complex.re this).symm
      rw [Complex.ofReal_re]
      nlinarith [sq_nonneg ‖ζ‖]
    have h8 : (⟪c ζ, Ω⟫_ℂ).re ≤ ‖c ζ‖ * ‖q Ω‖ := by
      rw [h5]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h9 : (⟪q Ω, Ω⟫_ℂ).re = ‖q Ω‖ ^ 2 := by
      have : ⟪q Ω, Ω⟫_ℂ = ⟪q Ω, q Ω⟫_ℂ := by
        conv_rhs => rw [adjL, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          hqp.isIdempotentElem.eq]
        rw [adjL, hqp.isSelfAdjoint.star_eq]
      rw [this, insq, Complex.ofReal_re]
    rw [h1, h3, h9]
    nlinarith [sq_nonneg (‖c ζ‖ - ‖q Ω‖), norm_nonneg (c ζ), norm_nonneg (q Ω)]
  -- the resolvents converge to the support
  have hrZ : r Ω ∈ closure (Set.range B) := by
    have h1 : r Ω ∈ Z := Submodule.starProjection_apply_mem _ _
    have h2 : Zᗮ = LinearMap.ker (B : E →ₗ[ℂ] E) := Submodule.orthogonal_orthogonal _
    have h3 : (LinearMap.range (B : E →ₗ[ℂ] E))ᗮ ≤ Zᗮ := by
      rw [h2]
      intro w hw
      change B w = 0
      have := (Submodule.mem_orthogonal _ _).mp hw (B (B w)) ⟨B w, rfl⟩
      rw [hBs] at this
      exact inner_self_eq_zero.mp this
    have h4 := Submodule.orthogonal_le h3
    have h5 := h4 (Submodule.le_orthogonal_orthogonal Z h1)
    rw [Submodule.orthogonal_orthogonal_eq_closure] at h5
    exact h5
  apply le_of_forall_pos_le_add
  intro η hη
  set M := ‖Ω‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨_, ⟨ζ, rfl⟩, hζ⟩ := Metric.mem_closure_iff.mp hrZ (η / (4 * M)) (by positivity)
  rw [dist_eq_norm] at hζ
  set ε := η / (4 * M * (‖ζ‖ + 1)) with hεd
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR, hRe, hRB⟩ := hres ε hε
  have hBR : ∀ ξ, ‖B (R ξ)‖ ≤ ‖ξ‖ := fun ξ => by
    have := hcontr ε hε (R ξ); rwa [hRe] at this
  have e1 : B (R Ω) = B (R (r Ω)) := by rw [← hRB, ← hRB, hBr]
  have e2 : B (R (B ζ)) - B ζ = -((ε : ℂ) • B (R ζ)) := by
    have h1 := hRe (B ζ)
    rw [hRB ζ] at h1 ⊢
    rw [eq_neg_iff_add_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]; abel
  have e3 : ‖r Ω - B (R Ω)‖ ≤ 3 * η / (4 * M) := by
    have h1 : r Ω - B (R Ω) = (r Ω - B ζ) - B (R (r Ω - B ζ)) - (B (R (B ζ)) - B ζ) := by
      rw [e1, map_sub, map_sub]; abel
    rw [h1, e2, sub_neg_eq_add]
    have h2 : ‖(ε : ℂ) • B (R ζ)‖ ≤ η / (4 * M) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      calc ε * ‖B (R ζ)‖ ≤ ε * (‖ζ‖ + 1) := by
            gcongr; linarith [hBR ζ]
        _ = _ := by rw [hεd]; field_simp
    calc _ ≤ ‖r Ω - B ζ‖ + ‖B (R (r Ω - B ζ))‖ + ‖(ε : ℂ) • B (R ζ)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ η / (4 * M) + η / (4 * M) + η / (4 * M) :=
          add_le_add (add_le_add hζ.le ((hBR _).trans hζ.le)) h2
      _ = _ := by ring
  have e4 : (⟪r Ω, Ω⟫_ℂ).re = (⟪(B * R) Ω, Ω⟫_ℂ).re + (⟪r Ω - B (R Ω), Ω⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re, mul_apply_eq_comp]; ring
  have e5 : (⟪r Ω - B (R Ω), Ω⟫_ℂ).re ≤ η := by
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    calc _ ≤ 3 * η / (4 * M) * M := by
            gcongr; simp [M]
      _ ≤ η := by
            have : 3 * η / (4 * M) * M = 3 * η / 4 := by field_simp
            rw [this]; linarith
  rw [e4]
  exact add_le_add (htrace ε hε R hR hRe) e5

/-- Diagonal matrices of arbitrarily large size inside `D`, with the normalized trace. -/
private lemma exists_diag {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ 0 < n ∧ ∃ Δ : (Fin n → ℂ) → (E →L[ℂ] E), (∀ g, Δ g ∈ D) ∧
      (∀ g h, Δ (g * h) = Δ g * Δ h) ∧ (∀ g, Δ (star g) = star (Δ g)) ∧ (∀ (a : ℂ) g, Δ (a • g) = a • Δ g) ∧
      ∀ g, ⟪(Δ g) Ω, Ω⟫_ℂ = starRingEnd ℂ ((∑ i, g i) / n) := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hFm (n₀ + 1)
  have hn0 : 0 < n := by omega
  have hFD : ∀ x ∈ F (n₀ + 1), x ∈ D := by
    intro x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
  have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ (φ.symm X).2
  have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
  have hψa : ∀ X Y, ψ (X + Y) = ψ X + ψ Y := by intro X Y; simp [ψ]
  have hψs : ∀ (a : ℂ) X, ψ (a • X) = a • ψ X := by intro a X; simp [ψ]
  have hψst : ∀ X, ψ (star X) = star (ψ X) := by
    intro X; change ((φ.symm (star X) : F (n₀ + 1)) : E →L[ℂ] E) = _; rw [map_star]; rfl
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => ⟪Ω, (ψ X) Ω⟫_ℂ
      map_add' := by intro X Y; rw [hψa, ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro a X; rw [hψs, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
  have hfc : ∀ X, ⟪(ψ X) Ω, Ω⟫_ℂ = starRingEnd ℂ (f X) := by
    intro X; exact (inner_conj_symm _ _).symm
  have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
    intro X Y
    have h1 := htr _ (hψD X) _ (hψD Y)
    rw [← hψm, ← hψm, hfc, hfc] at h1
    exact (starRingEnd ℂ).injective h1
  have hf1 : f 1 = 1 := by
    change ⟪Ω, (ψ 1) Ω⟫_ℂ = 1
    rw [hψ1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
    intro a b
    have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
    simpa using h1
  have hdiag : ∀ g : Fin n → ℂ, Matrix.diagonal g = ∑ i, g i • Matrix.single i i (1 : ℂ) := by
    intro g
    rw [← Matrix.sum_single_eq_diagonal]
    simp
  let a₀ : Fin n := ⟨0, hn0⟩
  have hfd : ∀ g : Fin n → ℂ, f (Matrix.diagonal g) = (∑ i, g i) * f (Matrix.single a₀ a₀ 1) := by
    intro g
    rw [hdiag, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hdd i a₀]
  have hval : f (Matrix.single a₀ a₀ 1) = 1 / n := by
    have h1 := hfd (fun _ => 1)
    rw [show (Matrix.diagonal (fun _ : Fin n => (1 : ℂ))) = 1 from Matrix.diagonal_one, hf1] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [eq_div_iff this, mul_comm]; exact h1.symm
  refine ⟨n, by omega, hn0, fun g => ψ (Matrix.diagonal g), fun g => hψD _, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [← hψm, Matrix.diagonal_mul_diagonal]; rfl
  · intro g
    rw [← hψst, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  · intro a g
    rw [← hψs, ← Matrix.diagonal_smul]
  · intro g
    rw [hfc, hfd, hval, mul_one_div]

/-- Orthonormal unitary letters in a corner of `D` of prescribed size. -/
private lemma exists_letters {D : StarSubalgebra ℂ (E →L[ℂ] E)}
    {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (M : ℕ) :
    ∃ (q : E →L[ℂ] E) (α : ℝ) (x : Fin (M + 1) → (E →L[ℂ] E)), q ∈ D ∧ IsStarProjection q ∧
      t / 2 ≤ α ∧ α ≤ t ∧ ⟪q Ω, Ω⟫_ℂ = (α : ℂ) ∧ (∀ i, x i ∈ D) ∧ (∀ i, x i * q = x i) ∧
      (∀ i, star (x i) * x i = ((α⁻¹ : ℝ) : ℂ) • q) ∧ (∀ i, ⟪(x i) Ω, Ω⟫_ℂ = 0) ∧
      ∀ i j, ⟪(x j * star (x i)) Ω, Ω⟫_ℂ = if i = j then 1 else 0 := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * (M + 3) / t)
  obtain ⟨n, hn, hn0, Δ, hΔD, hΔm, hΔs, hΔsm, hΔt⟩ := exists_diag hΩ htr hFm hD n₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnt : 2 * (M + 3) < t * n := by
    have h1 : 2 * ((M : ℝ) + 3) / t < n := hn₀.trans_le (by exact_mod_cast hn)
    rw [div_lt_iff₀ ht] at h1; linarith
  set m := ⌊t * n⌋₊ with hm
  have hm1 : (m : ℝ) ≤ t * n := Nat.floor_le (by positivity)
  have hm2 : t * n < m + 1 := Nat.lt_floor_add_one _
  have hmM : M + 2 < m := by
    have : (M : ℝ) + 2 < m := by linarith
    exact_mod_cast this
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := hm1.trans (by nlinarith)
    exact_mod_cast this
  set α : ℝ := m / n with hα
  have hα0 : 0 < α := by positivity
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm0.ne'
  have hω1 : star ω * ω = 1 := by
    have h1 : ‖ω‖ = 1 := hω.norm'_eq_one hm0.ne'
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]; simp
  let ρ : ℂ := ((Real.sqrt α)⁻¹ : ℝ)
  have hρ : ρ * ρ = ((α⁻¹ : ℝ) : ℂ) := by
    change (((Real.sqrt α)⁻¹ : ℝ) : ℂ) * (((Real.sqrt α)⁻¹ : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hα0.le]
  have hρs : star ρ = ρ := Complex.conj_ofReal _
  let χ : Fin n → ℂ := fun l => if (l : ℕ) < m then 1 else 0
  let ξ : ℕ → Fin n → ℂ := fun i l => if (l : ℕ) < m then ρ * ω ^ (i * l) else 0
  have hsum : ∀ h : ℕ → ℂ, ∑ l : Fin n, (if (l : ℕ) < m then h l else 0) =
      ∑ l ∈ Finset.range m, h l := by
    intro h
    rw [Fin.sum_univ_eq_sum_range (fun l => if l < m then h l else 0) n, ← Finset.sum_filter]
    congr 1
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hgeo : ∀ i : ℕ, 0 < i → i < m → ∑ l ∈ Finset.range m, ω ^ (i * l) = 0 := by
    intro i hi him
    have h1 : ω ^ i ≠ 1 := hω.pow_ne_one_of_pos_of_lt hi.ne' him
    have h2 := geom_sum_mul (ω ^ i) m
    rw [← pow_mul, mul_comm i m, pow_mul, hω.pow_eq_one, one_pow, sub_self] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h1)
    simpa [pow_mul] using h3
  have hstarpow : ∀ a : ℕ, star (ω ^ a) * ω ^ a = 1 := by
    intro a; rw [star_pow, ← mul_pow, hω1, one_pow]
  have hcα : (α : ℂ) = (m : ℂ) / n := by rw [hα]; push_cast; rfl
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hoff : ∀ i j : ℕ, i < j → j < m →
      ∑ l ∈ Finset.range m, ω ^ (j * l) * star (ω ^ (i * l)) = 0 := by
    intro i j hij hj
    rw [← hgeo (j - i) (by omega) (by omega)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : j * l = (j - i) * l + i * l := by
      rw [← add_mul]; congr 1; omega
    rw [h1, pow_add, mul_assoc, mul_comm (ω ^ (i * l)), hstarpow, mul_one]
  refine ⟨Δ χ, α, fun i => Δ (ξ (i + 1)), hΔD _, ⟨?_, ?_⟩, ?_, ?_, ?_, fun i => hΔD _, ?_, ?_, ?_, ?_⟩
  · change Δ χ * Δ χ = Δ χ
    rw [← hΔm]; congr 1; ext l; simp only [χ, Pi.mul_apply]; split_ifs <;> simp
  · change star (Δ χ) = Δ χ
    rw [← hΔs]; congr 1; ext l; simp only [χ, Pi.star_apply]; split_ifs <;> simp
  · rw [hα, le_div_iff₀ hnR]; nlinarith
  · rw [hα, div_le_iff₀ hnR]; exact hm1
  · rw [hΔt, hsum (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← hcα, Complex.conj_ofReal]
  · intro i
    change Δ _ * Δ χ = Δ _
    rw [← hΔm]; congr 1; ext l; simp only [χ, ξ, Pi.mul_apply]; split_ifs <;> simp
  · intro i
    change star (Δ _) * Δ _ = _
    have hsm : Δ (((α⁻¹ : ℝ) : ℂ) • χ) = ((α⁻¹ : ℝ) : ℂ) • Δ χ := hΔsm _ _
    rw [← hsm, ← hΔs, ← hΔm]; congr 1; ext l
    simp only [χ, ξ, Pi.mul_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rw [star_mul, hρs, mul_one, ← hρ]
      calc _ = ρ * ρ * (star (ω ^ ((i + 1 : ℕ) * (l : ℕ))) * ω ^ ((i + 1 : ℕ) * (l : ℕ))) := by ring
        _ = _ := by rw [hstarpow, mul_one]
    · simp
  · intro i
    change ⟪(Δ _) Ω, Ω⟫_ℂ = 0
    rw [hΔt, hsum (fun l => ρ * ω ^ ((i + 1 : ℕ) * l)), ← Finset.mul_sum,
      hgeo _ (by omega) (by have := i.2; omega)]
    simp
  · intro i j
    change ⟪(Δ _ * star (Δ _)) Ω, Ω⟫_ℂ = _
    rw [← hΔs, ← hΔm, hΔt]
    have h1 : ∀ l : Fin n, (ξ (j + 1) * star (ξ (i + 1))) l =
        if (l : ℕ) < m then ρ * ρ * (ω ^ ((j + 1 : ℕ) * (l : ℕ)) * star (ω ^ ((i + 1 : ℕ) * (l : ℕ))))
          else 0 := by
      intro l
      simp only [ξ, Pi.mul_apply, Pi.star_apply]
      split_ifs
      · rw [star_mul, hρs]; ring
      · simp
    simp_rw [h1]
    rw [hsum (fun l => ρ * ρ * (ω ^ ((j + 1 : ℕ) * l) * star (ω ^ ((i + 1 : ℕ) * l)))),
      ← Finset.mul_sum]
    split_ifs with hij
    · subst hij
      have h2 : ∀ l ∈ Finset.range m, ω ^ ((i + 1 : ℕ) * l) * star (ω ^ ((i + 1 : ℕ) * l)) = 1 := by
        intro l _; rw [mul_comm, hstarpow]
      rw [Finset.sum_congr rfl h2, hρ]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [Complex.ofReal_inv, hcα]
      have : ((m : ℂ) / n)⁻¹ * m / n = 1 := by field_simp
      rw [this, map_one]
    · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      have hi := i.2; have hj := j.2
      rcases lt_or_gt_of_ne hne with h | h
      · rw [hoff _ _ (by omega : (i : ℕ) + 1 < j + 1) (by omega)]; simp
      · have h3 := hoff _ _ (by omega : (j : ℕ) + 1 < i + 1) (by omega)
        have h4 := congrArg star h3
        rw [star_sum, star_zero] at h4
        have h5 : ∑ l ∈ Finset.range m, ω ^ ((j + 1 : ℕ) * l) * star (ω ^ ((i + 1 : ℕ) * l)) = 0 := by
          rw [← h4]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [star_mul, star_star]
        rw [h5]; simp

/-- The propagation estimate, for one fixed vector `v Ω`. -/
private theorem propagation {L D A : StarSubalgebra ℂ (E →L[ℂ] E)}
    {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {t δ : ℝ} {T s : E →L[ℂ] E}
    (hΩ : ‖Ω‖ = 1) (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    (hfree : ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0)
    (hsA : s ∈ A) (hss : star s = s) (hs2 : s * s = 1) (hs0 : ⟪s Ω, Ω⟫_ℂ = 0)
    (ht : 0 < t) (hδ : 0 ≤ δ) (hTD : ∀ x ∈ D, T * x = x * T)
    (hcol : ∀ r ∈ L, IsStarProjection r → (⟪r Ω, Ω⟫_ℂ).re ≤ t →
      ∃ b ∈ L, r * b = b ∧ ∀ x ∈ L, ‖T ((x * r) Ω) - (x * b) Ω‖ ≤ δ * ‖(x * r) Ω‖)
    (k : ℕ) (v : E →L[ℂ] E) (hv : v ∈ A) (η : ℝ) (hη : 0 < η) :
    ∃ x ∈ D, ‖x Ω‖ = 1 ∧ ⟪x Ω, Ω⟫_ℂ = 0 ∧
      ‖T (((s * x) ^ (k + 1) * v) Ω) - ((s * x) ^ (k + 1)) (T (v Ω))‖ ≤
        2 * δ * ‖v Ω‖ + η := by
  set Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => if c then D else A with hY
  have hYt : Y true = D := rfl
  have hYf : Y false = A := rfl
  have hfree' : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0 := by
    intro l hl hg
    refine hfree l hl hg.1 fun a ha => ?_
    have h1 := hg.2 a ha
    refine ⟨fun h => ?_, fun h => ?_, h1.2⟩
    · have := h1.1; rw [h] at this; exact this
    · have := h1.1; rw [h] at this; exact this
  have hL' : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L := hL
  have hsub : ((D : Set (E →L[ℂ] E)) ∪ A) ⊆ L := by
    rw [← hL]; exact Set.subset_centralizer_centralizer
  have hDL : ∀ x ∈ D, x ∈ L := fun x hx => hsub (Or.inl hx)
  have hAL : ∀ x ∈ A, x ∈ L := fun x hx => hsub (Or.inr hx)
  -- norms of `s`
  have hsn : ∀ ξ, ‖s ξ‖ = ‖ξ‖ := by
    intro ξ
    have h1 : ⟪s ξ, s ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
      rw [adjL, hss, ← mul_apply_eq_comp, hs2, one_apply_eq_self]
    rw [insq, insq] at h1
    have h2 : ‖s ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hsop : ‖s‖ ≤ 1 := s.opNorm_le_bound zero_le_one fun ξ => by rw [hsn, one_mul]
  -- choice of the size
  set t' := min t 1 with ht'
  have ht'0 : 0 < t' := lt_min ht one_pos
  set C : ℝ := (Real.sqrt (t' / 2))⁻¹ ^ k with hC
  have hC0 : 0 < C := by positivity
  set P := C * (δ * ‖v Ω‖) with hP
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((P / η) ^ 2)
  obtain ⟨q, α, x, hqD, hqp, hα1, hα2, hqt, hxD, hxq, hxx, hx0, hxo⟩ :=
    exists_letters hΩ (fun a ha b hb => htr a (hDL a ha) b (hDL b hb)) hFm hD t' ht'0
      (min_le_right _ _) M
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα1
  have hx1 : ∀ i, ‖(x i) Ω‖ = 1 := by
    intro i
    have h1 : ⟪(x i) Ω, (x i) Ω⟫_ℂ = 1 := by
      rw [adjR, ← mul_apply_eq_comp, hxx, ContinuousLinearMap.smul_apply, inner_smul_left, hqt,
        Complex.conj_ofReal, ← Complex.ofReal_mul, inv_mul_cancel₀ hα0.ne', Complex.ofReal_one]
    rw [insq] at h1
    have h2 : ‖(x i) Ω‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have hvU : v Ω ∈ US Y Ω true := by
    have h1 : v Ω ∈ VS Y Ω false ⊔ US Y Ω true := by
      set c := (starRingEnd ℂ ⟪v Ω, Ω⟫_ℂ)
      have h2 : (v - c • (1 : E →L[ℂ] E)) Ω ∈ VS Y Ω false :=
        mul_U (center_mem (Y := Y) (c := false) hv c) (center_zero hΩ v) (vac_mem_U _)
      have h3 : v Ω = (v - c • (1 : E →L[ℂ] E)) Ω + c • Ω := by simp
      rw [h3]
      exact Submodule.add_mem_sup h2 (Submodule.smul_mem _ _ (vac_mem_U _))
    have h4 : VS Y Ω false ≤ US Y Ω true := V_le_U (by decide)
    exact (sup_le h4 le_rfl) h1
  have hqn : ‖q Ω‖ = Real.sqrt α := by
    have h1 : ⟪q Ω, q Ω⟫_ℂ = (α : ℂ) := by
      rw [adjR, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hqp.isIdempotentElem.eq, hqt]
    rw [insq] at h1
    have h2 : ‖q Ω‖ ^ 2 = α := by exact_mod_cast h1
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  -- the right support of `q v` and the column approximation
  have hqqv : q * (q * v) = q * v := by rw [← mul_assoc, hqp.isIdempotentElem.eq]
  have hSst : ∀ g ∈ Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A),
      star g ∈ Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A) := by
    intro g hg y hy
    have h1 : star y ∈ ((D : Set (E →L[ℂ] E)) ∪ A) := by
      rcases hy with hy | hy
      · exact Or.inl (star_mem hy)
      · exact Or.inr (star_mem hy)
    have h2 := congrArg star (hg _ h1)
    rw [star_mul, star_mul, star_star] at h2
    exact h2.symm
  obtain ⟨r, hrL, hrp, hcr, hrt⟩ := right_support hSst hL htr
    (mul_mem (hDL q hqD) (hAL v hv)) hqp hqqv
  obtain ⟨b, hbL, -, hb⟩ := hcol r hrL hrp (hrt.trans (by
    rw [hqt, Complex.ofReal_re]; exact hα2.trans (min_le_left _ _)))
  -- the error vector
  set y : E := (q * v * b) Ω - q (T (v Ω)) with hy
  have hqy : q y = y := by
    have h1 : ∀ ξ, q (q ξ) = q ξ := fun ξ => by
      rw [← mul_apply_eq_comp, hqp.isIdempotentElem.eq]
    rw [hy, map_sub, h1]
    congr 1
    exact h1 _
  have hyn : ‖y‖ ≤ δ * (Real.sqrt α * ‖v Ω‖) := by
    have h1 := hb (q * v) (mul_mem (hDL q hqD) (hAL v hv))
    rw [hcr] at h1
    have h2 : T ((q * v) Ω) = q (T (v Ω)) :=
      congrArg (fun f : E →L[ℂ] E => f (v Ω)) (hTD q hqD)
    rw [h2, norm_sub_rev] at h1
    have h3 : ‖(q * v) Ω‖ = Real.sqrt α * ‖v Ω‖ := by
      rw [← hqn]; exact slice_norm (Y := Y) (c := true) hΩ hfree' hqD hvU
    rwa [h3] at h1
  -- a letter with a small slice
  have hUc : IsClosed (US Y Ω true : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (US Y Ω true) := hUc.completeSpace_coe
  set z : Fin (M + 1) → E := fun i => (US Y Ω true).starProjection (x i y) with hz
  have hbes : ∑ i, ‖z i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    refine slice_bessel (Y := Y) (c := true) hΩ hfree' x hxD hxo y z
      (fun i => Submodule.starProjection_apply_mem _ _) fun i => ?_
    have h1 := Submodule.starProjection_inner_eq_zero (K := US Y Ω true) (x i y) (z i)
      (Submodule.starProjection_apply_mem _ _)
    rw [inner_sub_left, sub_eq_zero] at h1
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [inner_conj_symm, inner_conj_symm] at h2
    exact h2
  obtain ⟨i, hi⟩ : ∃ i, ‖z i‖ ^ 2 ≤ ‖y‖ ^ 2 / (M + 1) := by
    by_contra hcon
    push_neg at hcon
    have h1 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨(0 : Fin (M + 1)), Finset.mem_univ _⟩
      (fun i _ => hcon i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    rw [mul_div_cancel₀ _ (by positivity : (M : ℝ) + 1 ≠ 0)] at h1
    linarith
  refine ⟨x i, hxD i, hx1 i, hx0 i, ?_⟩
  -- word isometries
  have hstep : ∀ ζ ∈ US Y Ω true, (s * x i) ζ ∈ US Y Ω true ∧ ‖(s * x i) ζ‖ = ‖ζ‖ := by
    intro ζ hζ
    have h1 : x i ζ ∈ VS Y Ω true := mul_U (Y := Y) (c := true) (hxD i) (hx0 i) hζ
    have h2 : s (x i ζ) ∈ VS Y Ω false :=
      mul_U (Y := Y) (c := false) hsA hs0 (V_le_U (by decide) h1)
    refine ⟨V_le_U (by decide) h2, ?_⟩
    rw [mul_apply_eq_comp, hsn, slice_norm (Y := Y) (c := true) hΩ hfree' (hxD i) hζ, hx1, one_mul]
  have hpow : ∀ n, ∀ ζ ∈ US Y Ω true, ((s * x i) ^ n) ζ ∈ US Y Ω true ∧
      ‖((s * x i) ^ n) ζ‖ = ‖ζ‖ := by
    intro n
    induction n with
    | zero => intro ζ hζ; simpa using hζ
    | succ n ih =>
      intro ζ hζ
      obtain ⟨h1, h2⟩ := hstep ζ hζ
      obtain ⟨h3, h4⟩ := ih _ h1
      rw [pow_succ, mul_apply_eq_comp]
      exact ⟨h3, h4.trans h2⟩
  -- operator norm of the letters
  have hxn : ‖x i‖ ≤ (Real.sqrt (t' / 2))⁻¹ := by
    refine (x i).opNorm_le_bound (by positivity) fun ξ => ?_
    have h1 : ⟪x i ξ, x i ξ⟫_ℂ = ((α⁻¹ : ℝ) : ℂ) * ⟪q ξ, q ξ⟫_ℂ := by
      rw [adjR, ← mul_apply_eq_comp, hxx, ContinuousLinearMap.smul_apply, inner_smul_left,
        Complex.conj_ofReal, adjR q, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
        hqp.isIdempotentElem.eq]
    rw [insq, insq] at h1
    have h2 : ‖x i ξ‖ ^ 2 = α⁻¹ * ‖q ξ‖ ^ 2 := by exact_mod_cast h1
    have h3 : ‖q ξ‖ ≤ ‖ξ‖ := by
      have h4 : ⟪q ξ, q ξ⟫_ℂ = ⟪ξ, q ξ⟫_ℂ := by
        rw [adjL, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hqp.isIdempotentElem.eq]
      have h5 := norm_inner_le_norm (𝕜 := ℂ) ξ (q ξ)
      rw [← h4, insq] at h5
      have h6 : ‖q ξ‖ ^ 2 ≤ ‖ξ‖ * ‖q ξ‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h5; exact h5
      rcases (norm_nonneg (q ξ)).eq_or_lt with h7 | h7
      · rw [← h7]; positivity
      · nlinarith
    have h8 : α⁻¹ ≤ ((Real.sqrt (t' / 2))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      exact inv_anti₀ (by positivity) hα1
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [h2, mul_pow]
    gcongr
  have hAn : ‖(s * x i) ^ k‖ ≤ C := by
    have h1 : ‖s * x i‖ ≤ (Real.sqrt (t' / 2))⁻¹ :=
      (norm_mul_le _ _).trans ((mul_le_mul hsop hxn (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    have h2 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 : ∀ n : ℕ, ‖(s * x i) ^ n‖ ≤ ((Real.sqrt (t' / 2))⁻¹) ^ n := by
      intro n
      induction n with
      | zero => simpa using h2
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul ih h1 (norm_nonneg _) (by positivity))
    exact h3 k
  -- first part: the column bound
  set w := (s * x i) ^ (k + 1) * v with hw
  have hxqv : x i * v = x i * (q * v) := by rw [← mul_assoc, hxq]
  have hwr : w * r = w := by
    rw [hw, pow_succ]
    simp only [mul_assoc]
    rw [show x i * (v * r) = x i * (q * v * r) by rw [← mul_assoc, hxqv, mul_assoc], hcr, ← hxqv]
  have hwL : w ∈ L := mul_mem (pow_mem (mul_mem (hAL s hsA) (hDL _ (hxD i))) _) (hAL v hv)
  have hwn : ‖w Ω‖ = ‖v Ω‖ := (hpow (k + 1) _ hvU).2
  have c1 : ‖T (w Ω) - (w * b) Ω‖ ≤ δ * ‖v Ω‖ := by
    have h1 := hb w hwL
    rwa [hwr, hwn] at h1
  -- second part
  have hxqξ : ∀ ξ, x i (q ξ) = x i ξ := fun ξ => by rw [← mul_apply_eq_comp, hxq]
  have c2 : (w * b) Ω - ((s * x i) ^ (k + 1)) (T (v Ω)) = ((s * x i) ^ k) (s (x i y)) := by
    have h1 : x i y = x i (v (b Ω)) - x i (T (v Ω)) := by
      rw [hy, map_sub, hxqξ]
      congr 1
      exact hxqξ _
    rw [h1, hw, pow_succ, map_sub, map_sub]
    rfl
  have hxy : ‖x i y‖ ≤ δ * ‖v Ω‖ := by
    have h1 : ⟪x i y, x i y⟫_ℂ = ((α⁻¹ : ℝ) : ℂ) * ⟪y, y⟫_ℂ := by
      rw [adjR, ← mul_apply_eq_comp, hxx, ContinuousLinearMap.smul_apply, inner_smul_left,
        Complex.conj_ofReal, hqy]
    rw [insq, insq] at h1
    have h2 : ‖x i y‖ ^ 2 = α⁻¹ * ‖y‖ ^ 2 := by exact_mod_cast h1
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [h2]
    calc α⁻¹ * ‖y‖ ^ 2 ≤ α⁻¹ * (δ * (Real.sqrt α * ‖v Ω‖)) ^ 2 := by gcongr
      _ = α⁻¹ * (Real.sqrt α) ^ 2 * (δ * ‖v Ω‖) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hα0.le, inv_mul_cancel₀ hα0.ne', one_mul]
  have hyn' : ‖y‖ ≤ δ * ‖v Ω‖ := by
    refine hyn.trans ?_
    have h1 : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr (hα2.trans (min_le_right _ _))
    have h2 : Real.sqrt α * ‖v Ω‖ ≤ 1 * ‖v Ω‖ := by gcongr
    rw [one_mul] at h2
    gcongr
  have c3 : ‖((s * x i) ^ k) (s (x i y))‖ ≤ δ * ‖v Ω‖ + η := by
    have h0 : x i y = (x i y - z i) + z i := by abel
    have h1 : x i y - z i ∈ VS Y Ω true :=
      Uperp_le_V hΩ hcyc hL' hfree' true (Submodule.sub_starProjection_mem_orthogonal _)
    have h2 : s (x i y - z i) ∈ US Y Ω true :=
      V_le_U (by decide) (mul_U (Y := Y) (c := false) hsA hs0 (V_le_U (by decide) h1))
    have h3 : ‖((s * x i) ^ k) (s (x i y - z i))‖ ≤ ‖x i y‖ := by
      rw [(hpow k _ h2).2, hsn]
      have h4 : ⟪z i, x i y - z i⟫_ℂ = 0 := U_orth_V hfree' (Submodule.starProjection_apply_mem _ _) h1
      have h5 := norm_add_sq (𝕜 := ℂ) (z i) (x i y - z i)
      rw [h4, add_sub_cancel] at h5
      simp only [map_zero, mul_zero, add_zero] at h5
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [h5]; nlinarith [sq_nonneg ‖z i‖]
    have h6 : ‖((s * x i) ^ k) (s (z i))‖ ≤ η := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hsn]
      refine (mul_le_mul_of_nonneg_right hAn (norm_nonneg _)).trans ?_
      refine (sq_le_sq₀ (by positivity) hη.le).mp ?_
      have hM1 : (0 : ℝ) < M + 1 := by positivity
      have h7 : (P / η) ^ 2 < M + 1 := hM.trans (by linarith)
      rw [div_pow, div_lt_iff₀ (by positivity)] at h7
      calc (C * ‖z i‖) ^ 2 = C ^ 2 * ‖z i‖ ^ 2 := by ring
        _ ≤ C ^ 2 * ((δ * ‖v Ω‖) ^ 2 / (M + 1)) := by
            gcongr
            exact hi.trans (by gcongr)
        _ = P ^ 2 / (M + 1) := by rw [hP]; ring
        _ ≤ η ^ 2 := by
            rw [div_le_iff₀ hM1]; linarith
    calc _ = ‖((s * x i) ^ k) (s (x i y - z i)) + ((s * x i) ^ k) (s (z i))‖ := by
            rw [← map_add, ← map_add, ← h0]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h3.trans hxy) h6)
  calc _ = ‖(T (w Ω) - (w * b) Ω) + ((w * b) Ω - ((s * x i) ^ (k + 1)) (T (v Ω)))‖ := by
          congr 1; change T (w Ω) - _ = _; abel
    _ ≤ δ * ‖v Ω‖ + (δ * ‖v Ω‖ + η) := by
          refine (norm_add_le _ _).trans (add_le_add c1 ?_)
          rw [c2]; exact c3
    _ = _ := by ring

end Kit

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3
  intro E _ _ _ L D A F Ω t δ T s hΩ htr hcyc hL _ hFm hD _ hfree hsA hss hs2 hs0 ht hδ hTD _ hcol
    k a ha η hη
  refine ⟨1, one_mem D, ?_⟩
  have h1 : ‖(1 : E →L[ℂ] E) Ω‖ = 1 := hΩ
  cases k with
  | zero =>
    obtain ⟨x, hxD, hx1, hx0, -⟩ := OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3.propagation
      hΩ htr hcyc hL hFm hD hfree hsA hss hs2 hs0 ht hδ hTD hcol 0 a ha η hη
    refine ⟨x, hxD, h1, hx1, hx0, ?_⟩
    simp only [pow_zero, mul_one, one_mul, sub_self, ContinuousLinearMap.zero_apply, norm_zero]
    positivity
  | succ k =>
    obtain ⟨x, hxD, hx1, hx0, hx⟩ := OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3.propagation
      hΩ htr hcyc hL hFm hD hfree hsA hss hs2 hs0 ht hδ hTD hcol k a ha η hη
    refine ⟨x, hxD, h1, hx1, hx0, ?_⟩
    rw [one_mul]
    exact hx
