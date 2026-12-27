import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-!
Norm bound for the free compression `e f(d s) e`, by reduced-word geometry only (Section 5 of the preprint
`Kadison's similarity theorem through uniform derivation estimates`, OpenAI, 23 September 2026).

`V` is the closed span of the words that start with a letter of `D` orthogonal to `1` and `d`. On the complement
of `V` the projection `e` has norm at most `sqrt (2 / N)`. On `V` the operator `f(d s)` is a multiple of an
isometry, by the `L^2` norm of `f`, and it maps `V` into the complement of `V`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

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


section Trig

private lemma trig_norm {w : E →L[ℂ] E} (hw : w ∈ unitary (E →L[ℂ] E)) (m : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hB : ∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) :
    ‖∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1))‖ ≤ B := by
  haveI hn : IsStarNormal w := ⟨by
    rw [Commute, SemiconjBy, (Unitary.mem_iff.mp hw).1, (Unitary.mem_iff.mp hw).2]⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have e1 : ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1)) =
      cfc (fun z : ℂ => ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1))) w := by
    have h := cfc_sum (R := ℂ) (a := w) (fun l => fun z : ℂ => (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)))
      (Finset.range m) (fun l _ => by fun_prop)
    have h2 : (∑ l ∈ Finset.range m, fun z : ℂ => (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1))) =
        fun z : ℂ => ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)) := by
      funext z; simp
    rw [h2] at h
    rw [h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cfc_smul (R := ℂ) (c l : ℂ) (fun z : ℂ => z ^ (l + 1) + (star z) ^ (l + 1)) w (by fun_prop),
      cfc_add (R := ℂ) (a := w) (fun z : ℂ => z ^ (l + 1)) (fun z : ℂ => (star z) ^ (l + 1)) (by fun_prop)
        (by fun_prop), cfc_pow (R := ℂ) (fun z : ℂ => z) (l + 1) w (by fun_prop),
      cfc_pow (R := ℂ) (fun z : ℂ => star z) (l + 1) w (by fun_prop), cfc_star (fun z : ℂ => z) w,
      cfc_id' ℂ w]
  rw [e1]
  refine norm_cfc_le hB0 fun z hz => ?_
  have hz1 : ‖z‖ = 1 := by
    have := spectrum.subset_circle_of_unitary hw hz
    simpa using this
  have hz2 : z = Complex.exp (z.arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1] at this; simpa using this.symm
  have e2 : ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)) =
      ((∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * z.arg) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : z ^ (l + 1) = Complex.exp ((((l : ℝ) + 1) * z.arg : ℝ) * Complex.I) := by
      conv_lhs => rw [hz2]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : z ^ (l + 1) + (star z) ^ (l + 1) = ((2 * (z ^ (l + 1)).re : ℝ) : ℂ) := by
      rw [← star_pow]; exact Complex.add_conj _
    rw [h4, h3, Complex.exp_ofReal_mul_I_re, smul_eq_mul]
    push_cast; ring
  rw [e2, Complex.norm_real]
  exact hB _

end Trig

/-- Words that start with a letter of `D` orthogonal to `1` and `d`. -/
private def VV (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (d : E →L[ℂ] E) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ x ∈ Y true, ⟪x Ω, Ω⟫_ℂ = 0 ∧ ⟪(d * x) Ω, Ω⟫_ℂ = 0 ∧
    ∃ u ∈ US Y Ω true, ξ = x u}).topologicalClosure

/-- The complement: `u` and `d u`, where `u` does not start with a letter of `D`. -/
private def ZZ (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (d : E →L[ℂ] E) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ u ∈ US Y Ω true, ξ = u ∨ ξ = d u}).topologicalClosure

private lemma Z_orth_V {d : E →L[ℂ] E} (hdD : d ∈ Y true) (hds : star d = d)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {z v : E} (hz : z ∈ ZZ Y Ω d)
    (hv : v ∈ VV Y Ω d) : ⟪z, v⟫_ℂ = 0 := by
  have h1 : VV Y Ω d ≤ (ZZ Y Ω d)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨x, hx, hx0, hx1, u', hu', rfl⟩
    rw [ZZ, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl | rfl⟩ := hy
      · exact U_orth_V hfree hu (mul_U hx hx0 hu')
      · rw [adjL, hds, ← mul_apply_eq_comp]
        exact U_orth_V hfree hu (mul_U (mul_mem hdD hx) hx1 hu')
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) z hz

private lemma Vperp_le_Z {L : StarSubalgebra ℂ (E →L[ℂ] E)} {d : E →L[ℂ] E} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0)
    (hdD : d ∈ Y true) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) :
    (VV Y Ω d)ᗮ ≤ ZZ Y Ω d := by
  intro z hz
  have hZc : IsClosed (ZZ Y Ω d : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (ZZ Y Ω d) := hZc.completeSpace_coe
  set v := (ZZ Y Ω d).starProjection z with hv
  have hvZ : v ∈ ZZ Y Ω d := Submodule.starProjection_apply_mem _ _
  have hZ : ∀ w ∈ ZZ Y Ω d, ⟪z - v, w⟫_ℂ = 0 := fun w hw =>
    Submodule.starProjection_inner_eq_zero z _ hw
  have hV : ∀ w ∈ VV Y Ω d, ⟪z - v, w⟫_ℂ = 0 := fun w hw => by
    rw [inner_sub_left, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hw),
      Z_orth_V hdD hds hfree hvZ hw, sub_zero]
  have hUZ : ∀ u ∈ US Y Ω true, u ∈ ZZ Y Ω d := fun u hu =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, Or.inl rfl⟩)
  have hdUZ : ∀ u ∈ US Y Ω true, d u ∈ ZZ Y Ω d := fun u hu =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, Or.inr rfl⟩)
  have h1 : ∀ w ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure,
      w ∈ (Submodule.span ℂ {z - v})ᗮ := by
    refine fun w hw => Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    by_cases h : ∀ a ∈ l.head?, a.1 ≠ true
    · exact hZ _ (hUZ _ (wv_mem_U hl h))
    · cases l with
      | nil => simp at h
      | cons a m =>
        obtain ⟨b, x⟩ := a
        have hb : b = true := by simpa using h
        subst hb
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have hu := wv_mem_U (c := true) hgm (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have hx := hl.2 (true, x) (by simp)
        simp only at hx
        set u := wv Ω m with hudef
        set t := (starRingEnd ℂ ⟪(d * x) Ω, Ω⟫_ℂ) with ht
        have hin : (x - t • d) u ∈ VV Y Ω d := by
          refine Submodule.le_topologicalClosure _ (Submodule.subset_span
            ⟨x - t • d, sub_mem hx.1 ((Y true).smul_mem hdD t), ?_, ?_, u, hu, rfl⟩)
          · rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
              inner_smul_left, hx.2, hd0]; simp
          · rw [mul_sub, mul_smul_comm, hd2, ContinuousLinearMap.sub_apply, inner_sub_left,
              ContinuousLinearMap.smul_apply, inner_smul_left, one_apply_eq_self, insq, hΩ, ht]
            simp
        have e : wv Ω ((true, x) :: m) = (x - t • d) u + t • d u := by simp [wv, hudef]
        rw [e, inner_add_right, inner_smul_right, hV _ hin, hZ _ (hdUZ u hu)]; simp
  rw [words_dense hΩ hcyc hL] at h1
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (z - v) trivial)
  have h3 : z = v := sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  rw [h3]; exact hvZ

private lemma sum_norm_sq (g : ℕ → E) (q : ℝ) (hg : ∀ i j, ⟪g i, g j⟫_ℂ = if i = j then ((q : ℝ) : ℂ) else 0)
    (m : ℕ) (c : ℕ → ℝ) :
    ⟪∑ l ∈ Finset.range m, (c l : ℂ) • g l, ∑ l ∈ Finset.range m, (c l : ℂ) • g l⟫_ℂ =
      (((∑ l ∈ Finset.range m, c l ^ 2) * q : ℝ) : ℂ) := by
  rw [sum_inner, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, hg, if_pos rfl, Complex.conj_ofReal]; push_cast; ring
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, hg, if_neg (Ne.symm hj)]; simp
  · exact fun h => absurd hi h

private theorem compress {L D A : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {N : ℕ} {e s d : E →L[ℂ] E}
    (hΩ : ‖Ω‖ = 1) (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L)
    (hfree : ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0)
    (hN : 2 ≤ N) (heD : e ∈ D) (hep : IsStarProjection e) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ))
    (hsA : s ∈ A) (hss : star s = s) (hs2 : s * s = 1) (hs0 : ⟪s Ω, Ω⟫_ℂ = 0)
    (hdD : d ∈ D) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) (hde : d * e = e)
    (m : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hB : ∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) :
    ‖∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e)‖ ≤
      2 * Real.sqrt (2 / N) * Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) + 2 / N * B := by
  set Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => if c then D else A with hY
  have hfree' : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0 := by
    intro l hl hg
    refine hfree l hl hg.1 fun a ha => ?_
    have h1 := hg.2 a ha
    refine ⟨fun h => ?_, fun h => ?_, h1.2⟩
    · have := h1.1; rw [h] at this; exact this
    · have := h1.1; rw [h] at this; exact this
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hes : star e = e := hep.isSelfAdjoint.star_eq
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hed : e * d = e := by
    have := congrArg star hde
    rwa [star_mul, hes, hds] at this
  set w : E →L[ℂ] E := d * s with hw
  have hws : star w = s * d := by rw [hw, star_mul, hss, hds]
  have hwu1 : star w * w = 1 := by
    rw [hws, hw, mul_assoc, ← mul_assoc d d s, hd2, one_mul, hs2]
  have hwu2 : w * star w = 1 := by
    rw [hws, hw, mul_assoc, ← mul_assoc s s d, hs2, one_mul, hd2]
  have hwu : w ∈ unitary (E →L[ℂ] E) := Unitary.mem_iff.mpr ⟨hwu1, hwu2⟩
  set T : E →L[ℂ] E := ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1)) with hT
  have hTB : ‖T‖ ≤ B := trig_norm hwu m c B hB
  have hTs : star T = T := by
    rw [hT, star_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_smul, star_add, star_pow, star_pow, star_star, add_comm]
    congr 1
    exact Complex.conj_ofReal _
  -- corner form
  have hflip : ∀ n : ℕ, e * (star w) ^ n * e = e * w ^ n * e := by
    intro n
    have h1 : ∀ n : ℕ, d * w ^ n * d = (star w) ^ n := by
      intro n
      induction n with
      | zero => simp [hd2]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih, hws, hw]
        have : d * (d * s) ^ n * d * (s * d) = d * ((d * s) ^ n * (d * s)) * d := by
          simp only [mul_assoc]
        rw [this]
    rw [← h1 n]
    calc e * (d * w ^ n * d) * e = (e * d) * w ^ n * (d * e) := by simp only [mul_assoc]
      _ = _ := by rw [hed, hde]
  have hcorner : ∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * w ^ (l + 1) * e) = e * T * e := by
    rw [hT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hflip, ← two_smul ℂ, smul_smul]
    congr 1; push_cast; ring
  rw [hcorner]
  -- the two subspaces
  have hdY : d ∈ Y true := hdD
  have heY : e ∈ Y true := heD
  have hsY : s ∈ Y false := hsA
  have hVcl : IsClosed (VV Y Ω d : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (VV Y Ω d) := hVcl.completeSpace_coe
  have hperp := Vperp_le_Z (Y := Y) hΩ hcyc hL hfree' hdY hds hd2 hd0
  have hV1 : ∀ v ∈ VV Y Ω d, v ∈ VS Y Ω true := fun v hv => by
    have := clspan_map (W := VS Y Ω true) (Submodule.isClosed_topologicalClosure _) (1 : E →L[ℂ] E)
      (by rintro _ ⟨x, hx, hx0, -, u, hu, rfl⟩; exact mul_U hx hx0 hu) hv
    simpa using this
  have hV2 : ∀ v ∈ VV Y Ω d, d v ∈ VS Y Ω true := fun v hv =>
    clspan_map (W := VS Y Ω true) (Submodule.isClosed_topologicalClosure _) d
      (by rintro _ ⟨x, hx, -, hx1, u, hu, rfl⟩
          rw [← mul_apply_eq_comp]; exact mul_U (mul_mem hdY hx) hx1 hu) hv
  have hVU : VS Y Ω false ≤ US Y Ω true := V_le_U (by decide)
  have hVU' : VS Y Ω true ≤ US Y Ω false := V_le_U (by decide)
  have hsV : ∀ ζ ∈ VS Y Ω true, s ζ ∈ US Y Ω true := fun ζ hζ =>
    hVU (mul_U (Y := Y) (c := false) hsY hs0 (hVU' hζ))
  have hpowV : ∀ n : ℕ, ∀ v ∈ VS Y Ω true, (w ^ n) v ∈ VS Y Ω true := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ', mul_apply_eq_comp, hw, mul_apply_eq_comp]
      exact mul_U hdY hd0 (hsV _ (ih v hv))
  have horth : ∀ n : ℕ, ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪(w ^ (n + 1)) v, v'⟫_ℂ = 0 := by
    intro n v hv v' hv'
    rw [pow_succ', mul_apply_eq_comp, hw, mul_apply_eq_comp, adjL d, hds]
    exact U_orth_V hfree' (hsV _ (hpowV n v (hV1 v hv))) (hV2 v' hv')
  have horth' : ∀ n : ℕ, ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪((star w) ^ (n + 1)) v, v'⟫_ℂ = 0 := by
    intro n v hv v' hv'
    rw [adjL, star_pow, star_star]
    exact inner_eq_zero_symm.mp (horth n v' hv' v hv)
  have hTV : ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪T v, v'⟫_ℂ = 0 := by
    intro v hv v' hv'
    rw [hT, ContinuousLinearMap.sum_apply, sum_inner]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_left, ContinuousLinearMap.add_apply,
      inner_add_left, horth l v hv v' hv', horth' l v hv v' hv']; simp
  have hiso : ∀ n : ℕ, ∀ ξ η, ⟪(w ^ n) ξ, (w ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n ξ η
    have : star (w ^ n) * w ^ n = 1 := (Unitary.mem_iff.mp (pow_mem hwu n)).1
    rw [adjR, ← mul_apply_eq_comp, this, one_apply_eq_self]
  have hiso' : ∀ n : ℕ, ∀ ξ η, ⟪((star w) ^ n) ξ, ((star w) ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n ξ η
    have : star ((star w) ^ n) * (star w) ^ n = 1 :=
      (Unitary.mem_iff.mp (pow_mem (Unitary.star_mem hwu) n)).1
    rw [adjR, ← mul_apply_eq_comp, this, one_apply_eq_self]
  have hgram : ∀ v ∈ VV Y Ω d, ∀ i j : ℕ, ⟪(w ^ (i + 1)) v, (w ^ (j + 1)) v⟫_ℂ =
      if i = j then ((‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro v hv i j
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show i + p + 1 + 1 = (i + 1) + (p + 1) by ring, pow_add w (i + 1),
        mul_apply_eq_comp, hiso]
      exact inner_eq_zero_symm.mp (horth p v hv v hv)
    · subst h; rw [if_pos rfl, hiso, insq]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show j + p + 1 + 1 = (j + 1) + (p + 1) by ring, pow_add w (j + 1),
        mul_apply_eq_comp, hiso]
      exact horth p v hv v hv
  have hgram' : ∀ v ∈ VV Y Ω d, ∀ i j : ℕ, ⟪((star w) ^ (i + 1)) v, ((star w) ^ (j + 1)) v⟫_ℂ =
      if i = j then ((‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro v hv i j
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show i + p + 1 + 1 = (i + 1) + (p + 1) by ring,
        pow_add (star w) (i + 1), mul_apply_eq_comp, hiso']
      exact inner_eq_zero_symm.mp (horth' p v hv v hv)
    · subst h; rw [if_pos rfl, hiso', insq]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show j + p + 1 + 1 = (j + 1) + (p + 1) by ring,
        pow_add (star w) (j + 1), mul_apply_eq_comp, hiso']
      exact horth' p v hv v hv
  set S := Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S ^ 2 = ∑ l ∈ Finset.range m, 2 * c l ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)
  have hTn : ∀ v ∈ VV Y Ω d, ‖T v‖ = S * ‖v‖ := by
    intro v hv
    set g := ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1)) v with hg
    set g' := ∑ l ∈ Finset.range m, (c l : ℂ) • ((star w) ^ (l + 1)) v with hg'
    have e1 : T v = g + g' := by
      rw [hT, ContinuousLinearMap.sum_apply, hg, hg', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_add]
    have e2 : ⟪g, g'⟫_ℂ = 0 := by
      rw [hg, hg', sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, adjR, star_pow, star_star, ← mul_apply_eq_comp,
        ← pow_add, show j + 1 + (i + 1) = (j + i + 1) + 1 by ring, horth _ v hv v hv]
      simp
    have h1 := sum_norm_sq _ _ (hgram v hv) m c
    have h2 := sum_norm_sq _ _ (hgram' v hv) m c
    have h3 : ⟪T v, T v⟫_ℂ = (((S * ‖v‖) ^ 2 : ℝ) : ℂ) := by
      rw [e1, inner_add_left, inner_add_right, inner_add_right, e2, inner_eq_zero_symm.mp e2,
        h1, h2, mul_pow, hSS, ← Finset.mul_sum]
      push_cast; ring
    rw [insq] at h3
    have h4 : ‖T v‖ ^ 2 = (S * ‖v‖) ^ 2 := by exact_mod_cast h3
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  -- `e` on the complement
  set r := Real.sqrt (2 / N) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = 2 / N := Real.sq_sqrt (by positivity)
  set b : E →L[ℂ] E := e - (1 / (N : ℂ)) • (1 + d) with hb
  have hconj : (starRingEnd ℂ) (1 / (N : ℂ)) = 1 / (N : ℂ) := by simp
  have hbY : b ∈ Y true :=
    sub_mem heY ((Y true).smul_mem (add_mem (one_mem _) hdY) _)
  have hb0 : ⟪b Ω, Ω⟫_ℂ = 0 := by
    rw [hb, ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
      inner_smul_left, ContinuousLinearMap.add_apply, inner_add_left, one_apply_eq_self, insq, hΩ,
      hd0, heτ, hconj]
    simp
  have hdb : d * b = b := by
    rw [hb, mul_sub, mul_smul_comm, mul_add, hd2, mul_one, hde, add_comm d 1]
  have hbd : b * d = b := by
    rw [hb, sub_mul, smul_mul_assoc, add_mul, hd2, one_mul, hed, add_comm d 1]
  have hbZ : ∀ z ∈ ZZ Y Ω d, b z ∈ VV Y Ω d := by
    intro z hz
    refine clspan_map hVcl b ?_ hz
    have key : ∀ u ∈ US Y Ω true, b u ∈ VV Y Ω d := fun u hu =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨b, hbY, hb0, by rw [hdb]; exact hb0, u, hu, rfl⟩)
    rintro _ ⟨u, hu, rfl | rfl⟩
    · exact key _ hu
    · rw [← mul_apply_eq_comp, hbd]; exact key u hu
  have hdn : ∀ z, ‖d z‖ = ‖z‖ := by
    intro z
    have h1 : ⟪d z, d z⟫_ℂ = ⟪z, z⟫_ℂ := by
      rw [adjR, hds, ← mul_apply_eq_comp, hd2, one_apply_eq_self]
    rw [insq, insq] at h1
    have h2 : ‖d z‖ ^ 2 = ‖z‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have heZ : ∀ z ∈ ZZ Y Ω d, ‖e z‖ ≤ r * ‖z‖ := by
    intro z hz
    have h1 : ⟪e z, e z⟫_ℂ = ⟪z, e z⟫_ℂ := by
      rw [adjL, hes, ← mul_apply_eq_comp, hee]
    have h2 : e z = b z + (1 / (N : ℂ)) • (z + d z) := by
      rw [hb]; simp
    have h3 : ⟪z, e z⟫_ℂ = 1 / (N : ℂ) * ⟪z, z + d z⟫_ℂ := by
      conv_lhs => rw [h2]
      rw [inner_add_right, Z_orth_V hdY hds hfree' hz (hbZ z hz), zero_add, inner_smul_right]
    have h4 : ‖e z‖ ^ 2 ≤ 1 / N * (‖z‖ * (‖z‖ + ‖z‖)) := by
      have h5 : ‖⟪e z, e z⟫_ℂ‖ = ‖e z‖ ^ 2 := by
        rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← h5, h1, h3, norm_mul]
      have h6 : ‖(1 / (N : ℂ))‖ = 1 / N := by simp
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_add_le _ _).trans (by rw [hdn])
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hrr]
    refine h4.trans (le_of_eq ?_); ring
  have hen : ∀ ξ, ‖e ξ‖ ≤ ‖ξ‖ := by
    intro ξ
    have h1 : ⟪e ξ, e ξ⟫_ℂ = ⟪ξ, e ξ⟫_ℂ := by
      rw [adjL, hes, ← mul_apply_eq_comp, hee]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ξ (e ξ)
    rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg ξ]
  -- splitting of `e ξ`
  have hsplit : ∀ ξ, ∃ a0 a1 : E, e ξ = a0 + a1 ∧ a1 ∈ VV Y Ω d ∧ ‖a0‖ ≤ r * ‖ξ‖ ∧ ‖a1‖ ≤ ‖ξ‖ := by
    intro ξ
    set a1 := (VV Y Ω d).starProjection (e ξ) with ha1
    have hm1 : a1 ∈ VV Y Ω d := Submodule.starProjection_apply_mem _ _
    have hort : ∀ v ∈ VV Y Ω d, ⟪e ξ - a1, v⟫_ℂ = 0 := fun v hv =>
      Submodule.starProjection_inner_eq_zero _ _ hv
    have hm0 : e ξ - a1 ∈ ZZ Y Ω d := hperp ((Submodule.mem_orthogonal _ _).mpr fun v hv =>
      inner_eq_zero_symm.mp (hort v hv))
    refine ⟨e ξ - a1, a1, by abel, hm1, ?_, ?_⟩
    · set a0 := e ξ - a1 with ha0
      have h1 : ⟪a0, a0⟫_ℂ = ⟪e a0, ξ⟫_ℂ := by
        conv_lhs => rw [ha0]
        rw [← ha0, ha0, inner_sub_right, hort a1 hm1, sub_zero, ← ha0, adjL e, hes]
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (e a0) ξ
      rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
      have h3 := heZ a0 hm0
      by_contra h
      push_neg at h
      have h4 : 0 < ‖a0‖ := lt_of_le_of_lt (by positivity) h
      have h5 : ‖e a0‖ * ‖ξ‖ ≤ r * ‖a0‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      nlinarith
    · exact ((VV Y Ω d).norm_starProjection_apply_le _).trans (hen ξ)
  set K := 2 * r * S + 2 / N * B with hK
  have hK0 : 0 ≤ K := by positivity
  have hbil : ∀ ξ η, ‖⟪T (e ξ), e η⟫_ℂ‖ ≤ K * (‖ξ‖ * ‖η‖) := by
    intro ξ η
    obtain ⟨a0, a1, ha, ha1, han0, han1⟩ := hsplit ξ
    obtain ⟨b0, b1, hb', hb1, hbn0, hbn1⟩ := hsplit η
    have e1 : ⟪T (e ξ), e η⟫_ℂ = ⟪T a0, b0⟫_ℂ + ⟪a0, T b1⟫_ℂ + ⟪T a1, b0⟫_ℂ := by
      rw [ha, hb', map_add, inner_add_left, inner_add_right, inner_add_right, hTV a1 ha1 b1 hb1,
        adjR T a0 b1, hTs]
      ring
    have h1 : ‖⟪T a0, b0⟫_ℂ‖ ≤ (B * (r * ‖ξ‖)) * (r * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hbn0 (norm_nonneg _) (by positivity))
      exact (T.le_opNorm _).trans (mul_le_mul hTB han0 (norm_nonneg _) hB0)
    have h2 : ‖⟪a0, T b1⟫_ℂ‖ ≤ (r * ‖ξ‖) * (S * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul han0 ?_ (norm_nonneg _) (by positivity))
      rw [hTn b1 hb1]; exact mul_le_mul_of_nonneg_left hbn1 hS0
    have h3 : ‖⟪T a1, b0⟫_ℂ‖ ≤ (S * ‖ξ‖) * (r * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hbn0 (norm_nonneg _) (by positivity))
      rw [hTn a1 ha1]; exact mul_le_mul_of_nonneg_left han1 hS0
    rw [e1]
    refine (norm_add₃_le).trans ((add_le_add_three h1 h2 h3).trans (le_of_eq ?_))
    rw [hK, ← hrr]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun ξ => ?_
  set x := (e * T * e) ξ with hx
  have h1 : ⟪x, x⟫_ℂ = ⟪T (e ξ), e x⟫_ℂ := by
    conv_lhs => rw [hx, mul_apply_eq_comp, mul_apply_eq_comp, adjL e, hes]
    rfl
  have h2 := hbil ξ x
  rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  by_contra h
  push_neg at h
  have h4 : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) h
  nlinarith

end Kit

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2
  intro E _ _ _ L D A F Ω N e s d hΩ _ hcyc hL _ _ _ _ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde m c B hB
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2.compress hΩ hcyc hL hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde m c B hB
