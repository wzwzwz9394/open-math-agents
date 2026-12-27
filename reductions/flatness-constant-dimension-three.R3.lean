import OMAStatements.S_flatness_constant_dimension_three

/-!
# Reduction `flatness-constant-dimension-three.R1`

Reduces the Codenotti-Santos 3D flatness constant conjecture (`Flt(3) ≤ 2 + √2`) by:
1. Proving full `ℤ³`-translation invariance of compactness, convexity, hollowness, and lattice
   width `width K u`, normalizing every hollow convex body so that `interior K` contains a point
   in the fundamental unit cube `[0, 1)³`.
2. Discharging unconditionally all bodies whose coordinate-axis width along some standard basis
   direction `Pi.single i 1` is at most `2 + √2`, leaving only axis-thick bodies
   (`∀ i : Fin 3, 2 + √2 < width K (Pi.single i 1)`).
3. Splitting the normalized axis-thick problem into:
   - `H1`: centrally symmetric hollow convex bodies (`∃ c, ∀ x, x ∈ K ↔ (2 : ℝ) • c - x ∈ K`), and
   - `H2`: non-centrally-symmetric hollow convex bodies.
-/

namespace OMA.R_flatness_constant_dimension_three_R3

open OMA.S_flatness_constant_dimension_three

private def zShift (z₀ : Fin 3 → ℤ) : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun x i := x i - (z₀ i : ℝ)
  invFun y i := y i + (z₀ i : ℝ)
  left_inv x := by funext i; ring
  right_inv y := by funext i; ring
  continuous_toFun := continuous_pi fun i => (continuous_apply i).sub continuous_const
  continuous_invFun := continuous_pi fun i => (continuous_apply i).add continuous_const

private lemma zShift_apply (z₀ : Fin 3 → ℤ) (x : Fin 3 → ℝ) (i : Fin 3) :
    zShift z₀ x i = x i - (z₀ i : ℝ) := rfl

private lemma pair_zShift (u z₀ : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    pair u (zShift z₀ x) = pair u x - pair u (fun i => (z₀ i : ℝ)) := by
  simp only [pair, zShift_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma width_zShift {K : Set (Fin 3 → ℝ)} (hcomp : IsCompact K) (hne : K.Nonempty)
    (z₀ u : Fin 3 → ℤ) :
    width (zShift z₀ '' K) u = width K u := by
  let c : ℝ := pair u (fun i => (z₀ i : ℝ))
  have hcont : Continuous (pair u) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
  have hcomp_img : IsCompact (pair u '' K) := hcomp.image hcont
  have hne_img : (pair u '' K).Nonempty := hne.image (pair u)
  have hbdd_above : BddAbove (pair u '' K) := hcomp_img.bddAbove
  have hbdd_below : BddBelow (pair u '' K) := hcomp_img.bddBelow
  have hset : pair u '' (zShift z₀ '' K) = (fun t => t + (-c)) '' (pair u '' K) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨pair u x, ⟨x, hx, rfl⟩, ?_⟩
      rw [pair_zShift]
      ring
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨zShift z₀ x, ⟨x, hx, rfl⟩, ?_⟩
      rw [pair_zShift]
      ring
  have hsup : sSup ((fun t => t + (-c)) '' (pair u '' K)) = sSup (pair u '' K) + (-c) := by
    apply le_antisymm
    · refine csSup_le (hne_img.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have := le_csSup hbdd_above ht
      linarith
    · have hle : sSup (pair u '' K) ≤ sSup ((fun t => t + (-c)) '' (pair u '' K)) + c := by
        refine csSup_le hne_img fun t ht => ?_
        have hmem : t + (-c) ∈ (fun t => t + (-c)) '' (pair u '' K) := ⟨t, ht, rfl⟩
        have hbdd' : BddAbove ((fun t => t + (-c)) '' (pair u '' K)) := by
          rcases hbdd_above with ⟨M, hM⟩
          refine ⟨M + (-c), ?_⟩
          rintro _ ⟨s, hs, rfl⟩
          have := hM hs
          linarith
        have := le_csSup hbdd' hmem
        linarith
      linarith
  have hinf : sInf ((fun t => t + (-c)) '' (pair u '' K)) = sInf (pair u '' K) + (-c) := by
    apply le_antisymm
    · have hle : sInf ((fun t => t + (-c)) '' (pair u '' K)) + c ≤ sInf (pair u '' K) := by
        refine le_csInf hne_img fun t ht => ?_
        have hmem : t + (-c) ∈ (fun t => t + (-c)) '' (pair u '' K) := ⟨t, ht, rfl⟩
        have hbdd' : BddBelow ((fun t => t + (-c)) '' (pair u '' K)) := by
          rcases hbdd_below with ⟨m, hm⟩
          refine ⟨m + (-c), ?_⟩
          rintro _ ⟨s, hs, rfl⟩
          have := hm hs
          linarith
        have := csInf_le hbdd' hmem
        linarith
      linarith
    · refine le_csInf (hne_img.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have := csInf_le hbdd_below ht
      linarith
  unfold width
  rw [hset, hsup, hinf]
  ring

private lemma convex_zShift {K : Set (Fin 3 → ℝ)} (hconv : Convex ℝ K) (z₀ : Fin 3 → ℤ) :
    Convex ℝ (zShift z₀ '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
  funext i
  simp only [zShift_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (z₀ i : ℝ) = (a + b) * (z₀ i : ℝ) := by rw [hab, one_mul]
  linarith

private lemma hollow_zShift {K : Set (Fin 3 → ℝ)}
    (hhol : ∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K) (z₀ : Fin 3 → ℤ) :
    ∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior (zShift z₀ '' K) := by
  intro z hz
  have hz' : (fun i => (z i : ℝ)) ∈ zShift z₀ '' interior K := by
    rwa [(zShift z₀).image_interior K]
  rcases hz' with ⟨x, hx, hxeq⟩
  have hx_int : x = fun i => ((z i + z₀ i : ℤ) : ℝ) := by
    funext i
    have hi := congrFun hxeq i
    rw [zShift_apply] at hi
    push_cast
    linarith
  rw [hx_int] at hx
  exact hhol (fun i => z i + z₀ i) hx

/-- Centrally symmetric normalized axis-thick hollow convex bodies in `ℝ³` have lattice width at
most `2 + √2`. -/
def H1 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K →
    (∃ p ∈ interior K, ∀ i : Fin 3, 0 ≤ p i ∧ p i < 1) →
    (∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K) →
    (∀ i : Fin 3, 2 + Real.sqrt 2 < width K (Pi.single i 1)) →
    (∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, x ∈ K ↔ (2 : ℝ) • c - x ∈ K) →
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ width K u ≤ 2 + Real.sqrt 2

/-- Non-centrally-symmetric normalized axis-thick hollow convex bodies in `ℝ³` have lattice width
at most `2 + √2`. -/
def H2 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K →
    (∃ p ∈ interior K, ∀ i : Fin 3, 0 ≤ p i ∧ p i < 1) →
    (∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K) →
    (∀ i : Fin 3, 2 + Real.sqrt 2 < width K (Pi.single i 1)) →
    (¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, x ∈ K ↔ (2 : ℝ) • c - x ∈ K) →
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ width K u ≤ 2 + Real.sqrt 2

theorem main : H1 → H2 → type_of% @OMA.S_flatness_constant_dimension_three.main := by
  intro hsym hasym K hcomp hconv hint hhol
  rcases hint with ⟨p, hp⟩
  have hne : K.Nonempty := ⟨p, interior_subset hp⟩
  let z₀ : Fin 3 → ℤ := fun i => ⌊p i⌋
  let K' : Set (Fin 3 → ℝ) := zShift z₀ '' K
  have hcomp' : IsCompact K' := hcomp.image (zShift z₀).continuous
  have hconv' : Convex ℝ K' := convex_zShift hconv z₀
  have hint' : ∃ p' ∈ interior K', ∀ i : Fin 3, 0 ≤ p' i ∧ p' i < 1 := by
    refine ⟨zShift z₀ p, ?_, ?_⟩
    · rw [show interior K' = zShift z₀ '' interior K from ((zShift z₀).image_interior K).symm]
      exact ⟨p, hp, rfl⟩
    · intro i
      rw [zShift_apply]
      dsimp only [z₀]
      exact ⟨sub_nonneg.mpr (Int.floor_le (p i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (p i))⟩
  have hhol' : ∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K' := hollow_zShift hhol z₀
  have hres' : ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ width K' u ≤ 2 + Real.sqrt 2 := by
    by_cases haxis : ∀ i : Fin 3, 2 + Real.sqrt 2 < width K' (Pi.single i 1)
    · by_cases hcs : ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, x ∈ K' ↔ (2 : ℝ) • c - x ∈ K'
      · exact hsym K' hcomp' hconv' hint' hhol' haxis hcs
      · exact hasym K' hcomp' hconv' hint' hhol' haxis hcs
    · push Not at haxis
      rcases haxis with ⟨i, hi⟩
      refine ⟨Pi.single i 1, ?_, hi⟩
      intro h0
      have hi0 := congrFun h0 i
      simp at hi0
  rcases hres' with ⟨u, hu, hwu⟩
  refine ⟨u, hu, ?_⟩
  rwa [width_zShift hcomp hne z₀ u] at hwu

end OMA.R_flatness_constant_dimension_three_R3
