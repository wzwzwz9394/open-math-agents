import OMAStatements.S_laugesen_robin_eigenvalue_ratio_convex_plane

/- Credit: @bigdegenenergy -/

namespace OMA.R_laugesen_robin_eigenvalue_ratio_convex_plane_R1

open OMA.S_laugesen_robin_eigenvalue_ratio_convex_plane

/-- Strict comparison for an area-π rectangle, traversed counterclockwise from the
origin starting with its long side. Only the restriction to one period matters. -/
def H1 : Prop :=
  ∀ (w β : ℝ) (γ : ℝ → R2),
    0 < w → w ≤ β → β ≤ 1 / 100 →
    let a := Real.pi / w
    let L := 2 * (a + w)
    let Ω : Set R2 := {x | x 0 ∈ Set.Ioo 0 a ∧ x 1 ∈ Set.Ioo 0 w}
    (∀ s ∈ Set.Ico 0 L,
      γ s = if s < a then ![s, 0] else if s < a + w then ![a, s - a]
        else if s < 2 * a + w then ![2 * a + w - s, w] else ![0, L - s]) →
    let R := diskRadius Ω
    robinLambda2 Ω L γ β / robinLambda1 Ω L γ β <
      robinLambda2 (euclidDisk 0 R) (2 * Real.pi * R) (diskParam R) β /
        robinLambda1 (euclidDisk 0 R) (2 * Real.pi * R) (diskParam R) β

/-- Open remainder: all admissible inputs not in the thin-rectangle regime with
that boundary traversal, including other choices of parametrization. -/
def H2 : Prop :=
  ∀ (Ω : Set R2) (L : ℝ) (γ : ℝ → R2) (β : ℝ),
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → Convex ℝ Ω →
    IsArcLengthParam Ω L γ → 0 < β →
    (¬ ∃ w : ℝ, 0 < w ∧ w ≤ β ∧ β ≤ 1 / 100 ∧
      (let a := Real.pi / w
       Ω = {x | x 0 ∈ Set.Ioo 0 a ∧ x 1 ∈ Set.Ioo 0 w} ∧
       L = 2 * (a + w) ∧
       ∀ s ∈ Set.Ico 0 L,
         γ s = if s < a then ![s, 0] else if s < a + w then ![a, s - a]
           else if s < 2 * a + w then ![2 * a + w - s, w] else ![0, L - s])) →
    let R := diskRadius Ω
    let ratioΩ := robinLambda2 Ω L γ β / robinLambda1 Ω L γ β
    let ratioB :=
      robinLambda2 (euclidDisk 0 R) (2 * Real.pi * R) (diskParam R) β /
        robinLambda1 (euclidDisk 0 R) (2 * Real.pi * R) (diskParam R) β
    ratioΩ ≤ ratioB ∧ (ratioΩ = ratioB ↔ IsEuclidDisk Ω)

lemma rectangle_not_disk {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ¬ IsEuclidDisk {x : R2 | x 0 ∈ Set.Ioo 0 a ∧ x 1 ∈ Set.Ioo 0 w} := by
  let Q : Set R2 := {x | x 0 ∈ Set.Ioo 0 a ∧ x 1 ∈ Set.Ioo 0 w}
  change ¬ IsEuclidDisk Q
  rintro ⟨c, r, _, hd⟩
  have hbot (p : ℝ) (hp : p ∈ Set.Ioo 0 a) : (![p, 0] : R2) ∈ closure Q := by
    let f : ℝ → R2 := fun t => ![p, t]
    have hf : Continuous f := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [f] <;> fun_prop
    have h0 : (0 : ℝ) ∈ closure (Set.Ioo 0 w) := by
      rw [closure_Ioo hw.ne]
      exact ⟨le_rfl, hw.le⟩
    have hm : Set.MapsTo f (Set.Ioo 0 w) Q := by
      intro t ht
      change p ∈ Set.Ioo 0 a ∧ t ∈ Set.Ioo 0 w
      exact ⟨hp, ht⟩
    change f 0 ∈ closure Q
    exact map_mem_closure (f := f) hf h0 hm
  have hclosed : IsClosed {x : R2 | (x 0 - c 0)^2 + (x 1 - c 1)^2 ≤ r^2} := by
    apply isClosed_le
    · fun_prop
    · exact continuous_const
  have hsub : closure Q ⊆ {x : R2 | (x 0 - c 0)^2 + (x 1 - c 1)^2 ≤ r^2} := by
    refine closure_minimal ?_ hclosed
    rw [hd]
    intro x hx
    change (x 0 - c 0)^2 + (x 1 - c 1)^2 < r^2 at hx
    exact le_of_lt hx
  have hleft := hsub (hbot (a / 4) ⟨by linarith, by linarith⟩)
  have hright := hsub (hbot (3 * a / 4) ⟨by linarith, by linarith⟩)
  change (a / 4 - c 0)^2 + (0 - c 1)^2 ≤ r^2 at hleft
  change (3 * a / 4 - c 0)^2 + (0 - c 1)^2 ≤ r^2 at hright
  have hmid : (![a / 2, 0] : R2) ∈ euclidDisk c r := by
    change (a / 2 - c 0)^2 + (0 - c 1)^2 < r^2
    nlinarith [mul_pos ha ha]
  rw [← hd] at hmid
  exact (lt_irrefl (0 : ℝ)) hmid.2.1

theorem main : H1 → H2 → type_of% @OMA.S_laugesen_robin_eigenvalue_ratio_convex_plane.main := by
  intro thin remainder Ω L γ β hopen hne hb hc harc hβ
  by_cases h : ∃ w : ℝ, 0 < w ∧ w ≤ β ∧ β ≤ 1 / 100 ∧
      (let a := Real.pi / w
       Ω = {x | x 0 ∈ Set.Ioo 0 a ∧ x 1 ∈ Set.Ioo 0 w} ∧
       L = 2 * (a + w) ∧
       ∀ s ∈ Set.Ico 0 L,
         γ s = if s < a then ![s, 0] else if s < a + w then ![a, s - a]
           else if s < 2 * a + w then ![2 * a + w - s, w] else ![0, L - s])
  · obtain ⟨w, hw, hwβ, hsmall, hgeom⟩ := h
    dsimp only at hgeom
    obtain ⟨rfl, rfl, hγ⟩ := hgeom
    have hlt := thin w β γ hw hwβ hsmall hγ
    exact ⟨hlt.le, ⟨fun heq => (hlt.ne heq).elim,
      fun hd => (rectangle_not_disk (div_pos Real.pi_pos hw) hw hd).elim⟩⟩
  · exact remainder Ω L γ β hopen hne hb hc harc hβ h

end OMA.R_laugesen_robin_eigenvalue_ratio_convex_plane_R1
