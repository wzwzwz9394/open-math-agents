import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1

private abbrev topBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + (i.val - 1), by omega⟩

private abbrev botBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + k' + (i.val - 1), by omega⟩

private abbrev polyVert {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + 2 * k' + extra + (i.val - 1), by omega⟩

private abbrev incM (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + k')) ↪ Fin ((m + 2 * k' + extra + k') + 3) :=
  Fin.castLEEmb (Nat.le_add_right _ 3)

private abbrev cu₀ {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨u.val, by omega⟩
private abbrev cv₀ {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨v.val, by omega⟩
private abbrev cL₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (topBdry (extra := extra) u v i)
private abbrev cR₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (botBdry (extra := extra) u v i)
private abbrev cQ₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (polyVert (extra := extra) u v i)

private abbrev cTopA₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cTopB₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotC₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotD₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩}

private def cTinTop {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cTopA₀ (extra := extra) u v)) ∪ (Finset.univ.image (cTopB₀ (extra := extra) u v))
private def cTinBot {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cBotC₀ (extra := extra) u v)) ∪ (Finset.univ.image (cBotD₀ (extra := extra) u v))
private def cTin {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  cTinTop (extra := extra) u v ∪ cTinBot (extra := extra) u v

private abbrev cTopC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 3, by omega⟩
private abbrev cBotC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 4, by omega⟩
private abbrev cu_n {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨u.val, by omega⟩
private abbrev cv_n {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨v.val, by omega⟩
private abbrev cL_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + (i.val - 1), by omega⟩
private abbrev cR_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + k' + (i.val - 1), by omega⟩
private def cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3)) : Fin ((m + 2 * k' + extra + 5)) :=
  if h1 : w.val < (m + 2 * k' + extra) then ⟨w.val, by omega⟩
  else if h2 : (m + 2 * k' + extra + k') ≤ w.val then ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩
  else cu_n (k' := k') (extra := extra) u

private def cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5))) : Fin ((m + 2 * k' + extra + k') + 3) :=
  if h1 : z.val < (m + 2 * k' + extra) then ⟨z.val, by omega⟩
  else if h2 : z.val < (m + 2 * k' + extra) + 3 then ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩
  else cu₀ (k' := k') (extra := extra) u

private def cTtop_n {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private def cTbot_n {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private def RealSet {ι : Type*} [Fintype ι] (F : Finset (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ F, ∀ v, x v ≠ 0 → v ∈ t}

private theorem realClosed {ι : Type*} [Fintype ι] (F : Finset (Finset ι)) :
    IsClosed (RealSet F) := by
  have h : RealSet F = stdSimplex ℝ ι ∩
      ⋃ t ∈ (F : Set (Finset ι)), ⋂ (v : ι) (_ : v ∉ t), {x : ι → ℝ | x v = 0} := by
    ext x
    simp only [RealSet, stdSimplex, mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_iInter,
      Finset.mem_coe]
    constructor
    · rintro ⟨h0, h1, t, ht, hs⟩
      exact ⟨⟨h0, h1⟩, t, ht, fun v hv => by by_contra hn; exact hv (hs v hn)⟩
    · rintro ⟨⟨h0, h1⟩, t, ht, hs⟩
      exact ⟨h0, h1, t, ht, fun v hv => by by_contra hn; exact hv (hs v hn)⟩
  rw [h]
  exact (isClosed_stdSimplex (𝕜 := ℝ) (ι := ι)).inter
    (F.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const)
private abbrev OldN (m k extra : ℕ) := (m + 2 * k + extra + k) + 3
private abbrev NewN (m k extra : ℕ) := (m + 2 * k + extra + 5)

private abbrev retainedOld {m k extra : ℕ} (w : Fin (OldN m k extra)) : Prop :=
  w.val < (m + 2 * k + extra) ∨ (m + 2 * k + extra + k) ≤ w.val

private abbrev retainedNew {m k extra : ℕ} (z : Fin (NewN m k extra)) : Prop :=
  z.val < (m + 2 * k + extra) + 3

private abbrev liftWeights {m k extra : ℕ} (u : Fin m) (x : Fin (NewN m k extra) → ℝ)
    (w : Fin (OldN m k extra)) : ℝ :=
  if retainedOld w then x (cRemap (k' := k) (extra := extra) u w) else 0

private abbrev dropWeights {m k extra : ℕ} (u : Fin m) (y : Fin (OldN m k extra) → ℝ)
    (z : Fin (NewN m k extra)) : ℝ :=
  if retainedNew z then y (cUnmap (k' := k) (extra := extra) u z) else 0
private abbrev newStrip {m k extra : ℕ} (u v : Fin m) :=
  cTtop_n (k' := k) (extra := extra) u v ∪ cTbot_n (k' := k) (extra := extra) u v

private abbrev onArc {m k extra : ℕ} (u v : Fin m) (t : Set.Icc (0 : ℝ) 1)
    (x : Fin (NewN m k extra) → ℝ) : Prop :=
  x (cu_n (k' := k) (extra := extra) u) = 1 - t.1 ∧
  x (cv_n (k' := k) (extra := extra) v) = t.1 ∧
  ∀ z, z ≠ cu_n (k' := k) (extra := extra) u →
    z ≠ cv_n (k' := k) (extra := extra) v → x z = 0

private noncomputable abbrev oldArc {m k extra : ℕ} (u v : Fin m) (t : Set.Icc (0 : ℝ) 1)
    (w : Fin (OldN m k extra)) : ℝ :=
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j : ℕ := min k ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  if w = cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ then 1 - r
  else if w = cQ₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩ then r else 0

private abbrev newBoundary {m k extra : ℕ} (u v : Fin m)
    (x : Fin (NewN m k extra) → ℝ) : Prop :=
  (∀ z, ¬ retainedNew z → x z = 0) ∧
  (x (cu_n (k' := k) (extra := extra) u) = 0 ∨
    x (cv_n (k' := k) (extra := extra) v) = 0)

private noncomputable def boundaryVertex {m k : ℕ} (u v : Fin m) (i : ℕ) :
    ℝ × ℝ :=
  if i = u.val then (0, 0)
  else if i = v.val then ((k : ℝ) + 1, 0)
  else if m ≤ i ∧ i < m + k then ((i - m + 1 : ℕ), 1)
  else if m + k ≤ i ∧ i < m + 2 * k then ((i - (m + k) + 1 : ℕ), -1)
  else (0, 0)

private noncomputable def oldVertex {m k extra : ℕ} (u v : Fin m)
    (w : Fin (OldN m k extra)) : ℝ × ℝ :=
  if m + 2 * k + extra ≤ w.val ∧ w.val < m + 2 * k + extra + k then
    ((w.val - (m + 2 * k + extra) + 1 : ℕ), 0)
  else boundaryVertex (k := k) u v w.val

private noncomputable def newVertex {m k extra : ℕ} (u v : Fin m)
    (z : Fin (NewN m k extra)) : ℝ × ℝ :=
  if z = cTopC m k extra then (((k : ℝ) + 1) / 2, 1 / 2)
  else if z = cBotC m k extra then (((k : ℝ) + 1) / 2, -1 / 2)
  else boundaryVertex (k := k) u v z.val

private noncomputable def moment {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ)
    (x : ι → ℝ) : ℝ × ℝ :=
  (∑ i, x i * (p i).1, ∑ i, x i * (p i).2)

private def polygon (k : ℕ) : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ 1 ∧ |p.2| ≤ p.1 ∧ |p.2| ≤ (k : ℝ) + 1 - p.1}

-- The planar coordinates identify at most one set of weights in the old triangulation.
private def OldChartData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    InjOn (moment (oldVertex (k := k) (extra := extra) u v))
      (RealSet (cTin (k' := k) (extra := extra) u v))

-- The planar coordinates identify at most one set of weights in the new fans.
private def NewChartData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    InjOn (moment (newVertex (k := k) (extra := extra) u v))
      (RealSet (newStrip (k := k) (extra := extra) u v))

-- The straight edges of the outer boundary have identical affine coordinates.
private def BoundaryData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    let S := RealSet (cTin (k' := k) (extra := extra) u v)
    let R := RealSet (newStrip (k := k) (extra := extra) u v)
    let A := moment (oldVertex (k := k) (extra := extra) u v)
    let B := moment (newVertex (k := k) (extra := extra) u v)
    (∀ x ∈ R, newBoundary u v x → liftWeights u x ∈ S ∧ A (liftWeights u x) = B x) ∧
    (∀ y ∈ S, (∀ w, ¬ retainedOld w → y w = 0) →
      dropWeights u y ∈ R ∧ B (dropWeights u y) = A y)

-- The old broken arc and new straight edge have identical affine coordinates.
private def ArcData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    ∀ t x, onArc (k := k) (extra := extra) u v t x →
      oldArc u v t ∈ RealSet (cTin (k' := k) (extra := extra) u v) ∧
      moment (oldVertex (k := k) (extra := extra) u v) (oldArc u v t) =
        moment (newVertex (k := k) (extra := extra) u v) x

private theorem moment_continuous {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ) :
    Continuous (moment p) := by
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).prodMk
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)

private noncomputable def chart {ι : Type*} [Fintype ι] {F : Finset (Finset ι)}
    {p : ι → ℝ × ℝ} {D : Set (ℝ × ℝ)} (h : BijOn (moment p) (RealSet F) D) :
    RealSet F ≃ₜ D := by
  let f : RealSet F → D := fun x => ⟨moment p x.1, h.1 x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (h.2.1 x.2 y.2 (congrArg Subtype.val hxy))
    · intro y
      obtain ⟨x, hx, hxy⟩ := h.2.2 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  letI : CompactSpace (RealSet F) :=
    isCompact_iff_compactSpace.mp ((isCompact_stdSimplex ℝ ι).of_isClosed_subset
      (realClosed F) fun _ hx => ⟨hx.1, hx.2.1⟩)
  let e := Equiv.ofBijective f hf
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (((moment_continuous p).comp continuous_subtype_val).subtype_mk _)

private theorem chart_apply {ι : Type*} [Fintype ι] {F : Finset (Finset ι)}
    {p : ι → ℝ × ℝ} {D : Set (ℝ × ℝ)} (h : BijOn (moment p) (RealSet F) D)
    (x : RealSet F) : (chart h x).1 = moment p x.1 := rfl

private theorem polygon_mem {k : ℕ} {x y : ℝ} :
    (x, y) ∈ polygon k ↔
      -1 ≤ y ∧ y ≤ 1 ∧ -x ≤ y ∧ y ≤ x ∧
      -(k : ℝ) - 1 + x ≤ y ∧ y ≤ (k : ℝ) + 1 - x := by
  change (|y| ≤ 1 ∧ |y| ≤ x ∧ |y| ≤ (k : ℝ) + 1 - x) ↔ _
  simp only [abs_le]
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, by linarith [h.2.2.1], h.2.2.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, by
      exact ⟨by linarith [h.2.2.2.2.1], h.2.2.2.2.2⟩⟩

private theorem boundary_in_polygon {m k : ℕ} (u v : Fin m) (i : ℕ) :
    boundaryVertex (k := k) u v i ∈ polygon k := by
  unfold boundaryVertex
  split_ifs with hu hv hl hr
  · rw [polygon_mem]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _; grind
  · rw [polygon_mem]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _; grind
  · rw [polygon_mem]
    have h1 : (1 : ℝ) ≤ (i - m + 1 : ℕ) := by exact_mod_cast (show 1 ≤ i - m + 1 by omega)
    have h2 : ((i - m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show i - m + 1 ≤ k by omega)
    grind
  · rw [polygon_mem]
    have h1 : (1 : ℝ) ≤ (i - (m + k) + 1 : ℕ) := by
      exact_mod_cast (show 1 ≤ i - (m + k) + 1 by omega)
    have h2 : ((i - (m + k) + 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast (show i - (m + k) + 1 ≤ k by omega)
    grind
  · rw [polygon_mem]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _; grind

private theorem old_in_polygon {m k extra : ℕ} (u v : Fin m) (w : Fin (OldN m k extra)) :
    oldVertex u v w ∈ polygon k := by
  unfold oldVertex
  split_ifs with h
  · rw [polygon_mem]
    have h1 : (0 : ℝ) ≤ ((w.val - (m + 2*k + extra) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((w.val - (m + 2*k + extra) + 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast (show w.val - (m + 2*k + extra) + 1 ≤ k by omega)
    grind
  · exact boundary_in_polygon u v w.val

private theorem new_in_polygon {m k extra : ℕ} (u v : Fin m) (z : Fin (NewN m k extra)) :
    newVertex u v z ∈ polygon k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  unfold newVertex
  split_ifs
  · rw [polygon_mem]; grind
  · rw [polygon_mem]; grind
  · exact boundary_in_polygon u v z.val

private theorem convex_polygon (k : ℕ) : Convex ℝ (polygon k) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  rw [polygon_mem] at hp hq
  change (a * px + b * qx, a * py + b * qy) ∈ polygon k
  rw [polygon_mem]
  obtain ⟨hp₁, hp₂, hp₃, hp₄, hp₅, hp₆⟩ := hp
  obtain ⟨hq₁, hq₂, hq₃, hq₄, hq₅, hq₆⟩ := hq
  have hc : (a + b) * (k : ℝ) = k := by rw [hab, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hq₁ hb]
  · nlinarith [mul_le_mul_of_nonneg_left hp₂ ha, mul_le_mul_of_nonneg_left hq₂ hb]
  · linarith [mul_le_mul_of_nonneg_left hp₃ ha, mul_le_mul_of_nonneg_left hq₃ hb]
  · linarith [mul_le_mul_of_nonneg_left hp₄ ha, mul_le_mul_of_nonneg_left hq₄ hb]
  · nlinarith [mul_le_mul_of_nonneg_left hp₅ ha, mul_le_mul_of_nonneg_left hq₅ hb]
  · nlinarith [mul_le_mul_of_nonneg_left hp₆ ha, mul_le_mul_of_nonneg_left hq₆ hb]

private theorem moment_maps {ι : Type*} [Fintype ι] (k : ℕ)
    (p : ι → ℝ × ℝ) (hp : ∀ i, p i ∈ polygon k)
    (F : Finset (Finset ι)) : MapsTo (moment p) (RealSet F) (polygon k) := by
  intro x hx
  have h := (convex_polygon k).sum_mem (t := Finset.univ) (w := x) (z := p)
    (fun i _ => hx.1 i) hx.2.1 (fun i _ => hp i)
  have e : ∑ i, x i • p i = moment p x := by
    ext <;> simp [moment, Prod.fst_sum, Prod.snd_sum, smul_eq_mul]
  exact e ▸ h

private theorem bijOn_of_unique {A B : Type*} {S : Set A} {D : Set B} {f : A → B}
    (hm : MapsTo f S D) (hu : ∀ p ∈ D, ∃! x, x ∈ S ∧ f x = p) : BijOn f S D := by
  refine ⟨hm, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨z, hz, hzUnique⟩ := hu (f x) (hm hx)
    exact (hzUnique x ⟨hx, rfl⟩).trans (hzUnique y ⟨hy, hxy.symm⟩).symm
  · intro p hp
    obtain ⟨x, ⟨hx, he⟩, _⟩ := hu p hp
    exact ⟨x, hx, he⟩

private theorem q_value {m k extra : ℕ} (u v : Fin m) (i : Fin (k + 2)) :
    (cQ₀ (k' := k) (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k + 1 then v.val
      else m + 2 * k + extra + (i.val - 1) := by
  by_cases h0 : i.val = 0
  · simp [cQ₀, incM, polyVert, h0]
  · by_cases h1 : i.val = k + 1 <;> simp [cQ₀, incM, polyVert, h0, h1]

private theorem endpoint_old {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    oldVertex (k := k) (extra := extra) u v (cu₀ u) = (0, 0) ∧
    oldVertex (k := k) (extra := extra) u v (cv₀ v) = ((k : ℝ) + 1, 0) := by
  have hu : ¬ (m + 2 * k + extra ≤ u.val ∧ u.val < m + 2 * k + extra + k) := by
    have := u.isLt
    omega
  have hv : ¬ (m + 2 * k + extra ≤ v.val ∧ v.val < m + 2 * k + extra + k) := by
    have := v.isLt
    omega
  have hne : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
  exact ⟨by simp [oldVertex, boundaryVertex, hu], by simp [oldVertex, boundaryVertex, hv, hne]⟩

private theorem q_position {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    (i : Fin (k + 2)) :
    oldVertex (k := k) (extra := extra) u v (cQ₀ (extra := extra) u v i) =
      ((i.val : ℝ), 0) := by
  by_cases h0 : i.val = 0
  · have he : cQ₀ (k' := k) (extra := extra) u v i = cu₀ u :=
      Fin.ext (by rw [q_value, if_pos h0])
    rw [he, (endpoint_old (k := k) (extra := extra) huv).1, h0, Nat.cast_zero]
  · by_cases h1 : i.val = k + 1
    · have he : cQ₀ (k' := k) (extra := extra) u v i = cv₀ v :=
        Fin.ext (by rw [q_value, if_neg h0, if_pos h1])
      rw [he, (endpoint_old (k := k) (extra := extra) huv).2, h1, Nat.cast_add, Nat.cast_one]
    · have hi : i.val < k + 2 := i.isLt
      have hh : m + 2 * k + extra ≤ m + 2 * k + extra + (i.val - 1) ∧
          m + 2 * k + extra + (i.val - 1) < m + 2 * k + extra + k := by omega
      have hn : m + 2 * k + extra + (i.val - 1) - (m + 2 * k + extra) + 1 = i.val := by omega
      unfold oldVertex
      rw [q_value, if_neg h0, if_neg h1, if_pos hh, hn]

private theorem endpoint_new {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    newVertex (k := k) (extra := extra) u v (cu_n u) = (0, 0) ∧
    newVertex (k := k) (extra := extra) u v (cv_n v) = ((k : ℝ) + 1, 0) := by
  have hne : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
  have h (a : Fin m) : cu_n (k' := k) (extra := extra) a ≠ cTopC m k extra ∧
      cu_n (k' := k) (extra := extra) a ≠ cBotC m k extra := by
    have ha := a.isLt
    constructor <;> intro e <;> have he := congrArg Fin.val e <;>
      change a.val = _ at he <;> dsimp at he <;> omega
  exact ⟨by simp [newVertex, (h u).1, (h u).2, boundaryVertex],
    by simpa only using (show newVertex (k := k) (extra := extra) u v (cu_n v) = _ by
      simp [newVertex, (h v).1, (h v).2, boundaryVertex, hne])⟩


private abbrev oldPath {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (i : Fin (k + 2)) : Fin (OldN m k extra) :=
  if side then cL₀ (extra := extra) u v i else cR₀ (extra := extra) u v i

private abbrev newPath {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (i : Fin (k + 2)) : Fin (NewN m k extra) :=
  if side then cL_n (extra := extra) u v i else cR_n (extra := extra) u v i

private theorem oldPath_value {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    (oldPath (k := k) (extra := extra) side u v i).val =
      if i.val = 0 then u.val else if i.val = k + 1 then v.val
      else m + (if side then 0 else k) + (i.val - 1) := by
  cases side <;> by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = k + 1 <;>
    simp [oldPath, cL₀, cR₀, incM, topBdry, botBdry, h0, h1]

private theorem newPath_value {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    (newPath (k := k) (extra := extra) side u v i).val =
      (oldPath (k := k) (extra := extra) side u v i).val := by
  cases side <;> by_cases h0 : i.val = 0 <;> by_cases h1 : i.val = k + 1 <;>
    simp [oldPath_value, newPath, cL_n, cR_n, h0, h1]

private theorem path_lt {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    (oldPath (k := k) (extra := extra) side u v i).val < m + 2 * k + extra := by
  rw [oldPath_value]
  have hi := i.isLt
  have hu := u.isLt
  have hv := v.isLt
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega


private theorem path_lift_drop {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin (k + 2)) :
    let w := oldPath (k := k) (extra := extra) side u v i
    let z := newPath (k := k) (extra := extra) side u v i
    retainedOld w ∧ retainedNew z ∧ cRemap u w = z ∧ cUnmap u z = w ∧
      oldVertex u v w = newVertex u v z := by
  intro w z
  have hw : w.val < m + 2 * k + extra := path_lt side u v i
  have he : z.val = w.val := newPath_value side u v i
  have hz : z.val < m + 2 * k + extra := by omega
  have hzt : z ≠ cTopC m k extra := by
    intro h
    have hh := congrArg Fin.val h
    change z.val = m + 2 * k + extra + 3 at hh
    omega
  have hzb : z ≠ cBotC m k extra := by
    intro h
    have hh := congrArg Fin.val h
    change z.val = m + 2 * k + extra + 4 at hh
    omega
  refine ⟨Or.inl hw, by change z.val < _ + 3; omega, ?_, ?_, ?_⟩
  · exact Fin.ext (by simp [cRemap, hw, he])
  · exact Fin.ext (by simp only [cUnmap, he, dif_pos hw])
  · simp [oldVertex, newVertex, he, hzt, hzb,
      show ¬ (m + 2 * k + extra ≤ w.val ∧ w.val < m + 2 * k + extra + k) by omega]


private noncomputable def topSlack (k : ℕ) (p : ℝ × ℝ) (i : Fin 4) : ℝ :=
  ![p.2, 1 - p.2, p.1 - p.2, (k : ℝ) + 1 - p.1 - p.2] i

private def topCell (k : ℕ) : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ topSlack k p i}

private def topEdge (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∈ topCell k ∧ ∃ i, topSlack k p i = 0}

private noncomputable def topCenter (k : ℕ) : ℝ × ℝ := (((k : ℝ) + 1) / 2, 1 / 2)

private theorem slack_center_pos {k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    0 < topSlack k (topCenter k) i := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  fin_cases i <;> simp [topSlack, topCenter] <;> linarith

private theorem slack_bary (k : ℕ) (p q : ℝ × ℝ) (r : ℝ) (i : Fin 4) :
    topSlack k (r • p + (1 - r) • q) i =
      r * topSlack k p i + (1 - r) * topSlack k q i := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  fin_cases i <;> simp [topSlack, smul_eq_mul] <;> ring

private theorem slack_inj (k : ℕ) {p q : ℝ × ℝ}
    (h : ∀ i, topSlack k p i = topSlack k q i) : p = q := by
  have hy : p.2 = q.2 := h 0
  have hx : p.1 - p.2 = q.1 - q.2 := h 2
  exact Prod.ext (by linarith) hy

private theorem ray_to_boundary {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ topCell k) :
    p = topCenter k ∨ ∃ (r : ℝ) (q : ℝ × ℝ), 0 ≤ r ∧ r < 1 ∧ q ∈ topEdge k ∧
      p = r • topCenter k + (1 - r) • q := by
  let c := topCenter k
  let u : Fin 4 → ℝ := fun i => topSlack k p i / topSlack k c i
  let S := Finset.univ.image u
  have hS : S.Nonempty := ⟨u 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let r := S.min' hS
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.min'_mem hS)
  have hle (i : Fin 4) : r ≤ u i :=
    S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have ha (i : Fin 4) : r * topSlack k c i ≤ topSlack k p i :=
    (le_div_iff₀ (slack_center_pos hk i)).mp (hle i)
  have he : r * topSlack k c j = topSlack k p j :=
    ((div_eq_iff (ne_of_gt (slack_center_pos hk j))).mp hj).symm
  have hr : 0 ≤ r := by
    change 0 ≤ S.min' hS
    rw [← hj]
    exact div_nonneg (hp j) (slack_center_pos hk j).le
  have hr' : r ≤ 1 := by
    have h₀ := ha 0
    have h₁ := ha 1
    change r * (1 / 2) ≤ p.2 at h₀
    change r * (1 - 1 / 2) ≤ 1 - p.2 at h₁
    linarith
  by_cases hr1 : r = 1
  · left
    apply slack_inj k
    intro i
    have hi : 0 ≤ topSlack k p i - topSlack k c i := by have := ha i; rw [hr1, one_mul] at this; linarith
    have h₀ := ha 0
    have h₁ := ha 1
    have h₂ := ha 2
    have h₃ := ha 3
    rw [hr1, one_mul] at h₀ h₁ h₂ h₃
    have hy : p.2 = c.2 := by
      change c.2 ≤ p.2 at h₀
      change 1 - c.2 ≤ 1 - p.2 at h₁
      linarith
    have hx : p.1 = c.1 := by
      change c.1 - c.2 ≤ p.1 - p.2 at h₂
      change (k : ℝ) + 1 - c.1 - c.2 ≤ (k : ℝ) + 1 - p.1 - p.2 at h₃
      linarith
    exact congrArg (fun z => topSlack k z i) (Prod.ext hx hy)
  · have hpos : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_ne hr' hr1)
    let q : ℝ × ℝ := ((p.1 - r*c.1)/(1-r), (p.2 - r*c.2)/(1-r))
    have hq : p = r • c + (1-r) • q := by
      apply Prod.ext <;> dsimp [q, smul_eq_mul] <;> field_simp <;> ring
    have hsl (i : Fin 4) : (1-r) * topSlack k q i =
        topSlack k p i - r * topSlack k c i := by
      conv_rhs => lhs; rw [hq, slack_bary]
      ring
    refine Or.inr ⟨r, q, hr, lt_of_le_of_ne hr' hr1, ⟨?_, ⟨j, ?_⟩⟩, hq⟩
    · intro i
      apply nonneg_of_mul_nonneg_right _ hpos
      rw [hsl]
      exact sub_nonneg.mpr (ha i)
    · exact (mul_eq_zero.mp (by rw [hsl, he, sub_self])).resolve_left (ne_of_gt hpos)


private noncomputable def pathPoint {k : ℕ} (i : Fin (k + 2)) : ℝ × ℝ :=
  ((i.val : ℝ), if i.val = 0 ∨ i.val = k + 1 then 0 else 1)

private noncomputable def orient (side : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if side then p else (p.1, -p.2)

private noncomputable def centerIndex (m k extra : ℕ) (side : Bool) : Fin (NewN m k extra) :=
  if side then cTopC m k extra else cBotC m k extra

private theorem orient_blend (b : Bool) (p q : ℝ × ℝ) (r s : ℝ) :
    orient b (r • p + s • q) = r • orient b p + s • orient b q := by
  cases b <;> ext <;> simp [orient, smul_eq_mul] <;> ring

private theorem endpoints_path {k : ℕ} (hk : 1 ≤ k) :
    pathPoint (⟨0, by omega⟩ : Fin (k + 2)) = (0, 0) ∧
    pathPoint (⟨1, by omega⟩ : Fin (k + 2)) = (1, 1) ∧
    pathPoint (⟨k, by omega⟩ : Fin (k + 2)) = ((k : ℝ), 1) ∧
    pathPoint (⟨k + 1, by omega⟩ : Fin (k + 2)) = ((k : ℝ) + 1, 0) := by
  have h1 : 1 ≠ k + 1 := by omega
  have hk₀ : k ≠ 0 := by omega
  simp [pathPoint, h1, hk₀]

private theorem edge_params {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ topEdge k) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p = (1-t) • (0, 0) + t • ((k : ℝ) + 1, (0 : ℝ))) ∨
    (∃ (i : Fin (k + 1)) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      p = (1-t) • pathPoint (⟨i.val, by omega⟩ : Fin (k + 2)) +
        t • pathPoint (⟨i.val + 1, by omega⟩ : Fin (k + 2))) := by
  obtain ⟨hp, j, hj⟩ := hp
  have h0 : 0 ≤ p.2 := hp 0
  have h1 : 0 ≤ 1 - p.2 := hp 1
  have h2 : 0 ≤ p.1 - p.2 := hp 2
  have h3 : 0 ≤ (k : ℝ) + 1 - p.1 - p.2 := hp 3
  have hn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨e₀, e₁, e₂, e₃⟩ := endpoints_path hk
  fin_cases j
  · left
    change p.2 = 0 at hj
    refine ⟨p.1 / ((k : ℝ) + 1), div_nonneg (by linarith) hn.le,
      (div_le_one₀ hn).mpr (by linarith), ?_⟩
    apply Prod.ext
    · simpa [smul_eq_mul] using (div_mul_cancel₀ p.1 hn.ne').symm
    · simpa [smul_eq_mul] using hj
  · right
    change 1 - p.2 = 0 at hj
    have hy : p.2 = 1 := by linarith
    have hpx : 1 ≤ p.1 := by linarith
    have hpx' : p.1 ≤ (k : ℝ) := by linarith
    by_cases hk1 : k = 1
    · subst k
      refine ⟨0, 1, by norm_num, by norm_num, ?_⟩
      rw [show 1 - (1 : ℝ) = 0 by norm_num, zero_smul, zero_add, one_smul]
      rw [show (⟨(0 : Fin 2).val + 1, by omega⟩ : Fin 3) = ⟨1, by omega⟩ from rfl, e₁]
      exact Prod.ext (by norm_num at hpx'; linarith) hy
    · let i := min (k-1) ⌊p.1⌋₊
      have hi : i < k := by have := min_le_left (k-1) ⌊p.1⌋₊; omega
      have hi₀ : 1 ≤ i := le_min (by omega) (Nat.le_floor (by exact_mod_cast hpx))
      have hil : (i : ℝ) ≤ p.1 :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith))
      have hiu : p.1 ≤ (i : ℝ) + 1 := by
        by_cases h : k - 1 ≤ ⌊p.1⌋₊
        · have hi' : i + 1 = k := by dsimp [i]; rw [min_eq_left h]; omega
          have hcast := congrArg (fun j : ℕ => (j : ℝ)) hi'
          rw [Nat.cast_add, Nat.cast_one] at hcast
          linarith
        · have hi' : i = ⌊p.1⌋₊ := min_eq_right (by omega)
          rw [hi']
          exact (Nat.lt_floor_add_one p.1).le
      have eₐ : pathPoint (⟨i, by omega⟩ : Fin (k + 2)) = ((i : ℝ), 1) := by
        simp [pathPoint, show i ≠ 0 by omega, show i ≠ k + 1 by omega]
      have eᵦ : pathPoint (⟨i+1, by omega⟩ : Fin (k + 2)) = ((i : ℝ) + 1, 1) := by
        simp [pathPoint, show i ≠ k by omega]
      refine ⟨⟨i, by omega⟩, p.1 - i, by linarith, by linarith, ?_⟩
      change p = (1 - (p.1-i)) • pathPoint (⟨i, by omega⟩ : Fin (k + 2)) +
        (p.1-i) • pathPoint (⟨i+1, by omega⟩ : Fin (k + 2))
      rw [eₐ, eᵦ]
      apply Prod.ext <;> simp [smul_eq_mul] <;> nlinarith
  · right
    change p.1 - p.2 = 0 at hj
    refine ⟨0, p.2, h0, by linarith, ?_⟩
    change p = (1-p.2) • pathPoint (⟨0, by omega⟩ : Fin (k + 2)) +
      p.2 • pathPoint (⟨1, by omega⟩ : Fin (k + 2))
    rw [e₀,e₁]
    apply Prod.ext <;> simp [smul_eq_mul] <;> linarith
  · right
    change (k : ℝ) + 1 - p.1 - p.2 = 0 at hj
    refine ⟨⟨k, by omega⟩, 1-p.2, h1, by linarith, ?_⟩
    change p = (1-(1-p.2)) • pathPoint (⟨k, by omega⟩ : Fin (k + 2)) +
      (1-p.2) • pathPoint (⟨k + 1, by omega⟩ : Fin (k + 2))
    rw [e₂,e₃]
    apply Prod.ext <;> simp [smul_eq_mul] <;> nlinarith

private theorem center_position {m k extra : ℕ} (side : Bool) (u v : Fin m) :
    newVertex u v (centerIndex m k extra side) = orient side (topCenter k) := by
  have h : cBotC m k extra ≠ cTopC m k extra := by
    intro e
    have he := congrArg Fin.val e
    change m + 2*k + extra + 4 = m + 2*k + extra + 3 at he
    omega
  cases side <;> norm_num [centerIndex, newVertex, orient, topCenter, h, neg_div]

private theorem new_path_position {m k extra : ℕ} (side : Bool) {u v : Fin m}
    (huv : u ≠ v) (i : Fin (k + 2)) :
    newVertex u v (newPath (extra := extra) side u v i) = orient side (pathPoint i) := by
  let z := newPath (extra := extra) side u v i
  change newVertex u v z = _
  have hz : z.val < m + 2*k + extra := by
    rw [newPath_value]; exact path_lt side u v i
  have hzt : z ≠ cTopC m k extra := by
    intro h
    have hh := congrArg Fin.val h
    change z.val = m + 2*k + extra + 3 at hh
    omega
  have hzb : z ≠ cBotC m k extra := by
    intro h
    have hh := congrArg Fin.val h
    change z.val = m + 2*k + extra + 4 at hh
    omega
  have hvu : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
  unfold newVertex
  rw [if_neg hzt, if_neg hzb]
  change boundaryVertex (k := k) u v (newPath (extra := extra) side u v i).val = _
  rw [newPath_value, oldPath_value]
  have hi := i.isLt
  have hu := u.isLt
  have hv := v.isLt
  by_cases h0 : i.val = 0
  · rw [if_pos h0]
    cases side <;> simp [pathPoint, boundaryVertex, orient, h0]
  · rw [if_neg h0]
    by_cases h1 : i.val = k + 1
    · rw [if_pos h1]
      cases side <;> simp [pathPoint, boundaryVertex, orient, h1, hvu]
    · rw [if_neg h1]
      cases side
      · let z := m + k + (i.val - 1)
        have hzu : z ≠ u.val := by dsimp [z]; omega
        have hzv : z ≠ v.val := by dsimp [z]; omega
        have hno : ¬ (m ≤ z ∧ z < m + k) := by dsimp [z]; omega
        have hyes : m + k ≤ z ∧ z < m + 2*k := by dsimp [z]; omega
        have hsub : z - (m + k) + 1 = i.val := by dsimp [z]; omega
        change boundaryVertex (k := k) u v z = _
        simp only [boundaryVertex, if_neg hzu, if_neg hzv, if_neg hno, if_pos hyes, hsub]
        simp [orient, pathPoint, h0, h1]
      · let z := m + (i.val - 1)
        have hzu : z ≠ u.val := by dsimp [z]; omega
        have hzv : z ≠ v.val := by dsimp [z]; omega
        have hyes : m ≤ z ∧ z < m + k := by dsimp [z]; omega
        have hsub : z - m + 1 = i.val := by dsimp [z]; omega
        change boundaryVertex (k := k) u v z = _
        simp only [boundaryVertex, if_neg hzu, if_neg hzv, if_pos hyes, hsub]
        simp [orient, pathPoint, h0, h1]

private theorem witness_three {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ)
    {F : Finset (Finset ι)} {f : Finset ι} (hf : f ∈ F)
    {a b c : ι} (ha : a ∈ f) (hb : b ∈ f) (hc : c ∈ f)
    {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsum : r + s + t = 1) :
    ∃ x ∈ RealSet F, moment p x = r • p a + s • p b + t • p c := by
  classical
  let x (i : ι) := (if i = a then r else 0) +
    (if i = b then s else 0) + (if i = c then t else 0)
  refine ⟨x, ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_, f, hf, ?_⟩
    · dsimp [x]; split_ifs <;> linarith
    · simpa only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hsum
    · intro i hi
      by_contra h
      have hₐ : i ≠ a := fun e => h (e.symm ▸ ha)
      have hᵦ : i ≠ b := fun e => h (e.symm ▸ hb)
      have hC : i ≠ c := fun e => h (e.symm ▸ hc)
      exact hi (by simp [x, hₐ, hᵦ, hC])
  · apply Prod.ext
    all_goals
      simp only [moment, x, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

private theorem fan_arc_face {m k extra : ℕ} (side : Bool) (u v : Fin m) :
    ({centerIndex m k extra side, cu_n u, cv_n v} : Finset (Fin (NewN m k extra))) ∈
      newStrip (k := k) (extra := extra) u v := by
  cases side
  · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)

private theorem fan_boundary_face {m k extra : ℕ} (side : Bool) (u v : Fin m)
    (i : Fin (k + 1)) :
    ({centerIndex m k extra side, newPath (extra := extra) side u v ⟨i.val, by omega⟩,
        newPath (extra := extra) side u v ⟨i.val + 1, by omega⟩} :
        Finset (Fin (NewN m k extra))) ∈ newStrip (k := k) (extra := extra) u v := by
  cases side
  · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem fan_cover {m k extra : ℕ} (hk : 1 ≤ k) (side : Bool) {u v : Fin m}
    (huv : u ≠ v) {p : ℝ × ℝ} (hp : p ∈ topCell k) :
    ∃ x ∈ RealSet (newStrip (k := k) (extra := extra) u v),
      moment (newVertex u v) x = orient side p := by
  let c := centerIndex m k extra side
  let P := newVertex (k := k) (extra := extra) u v
  have hc : P c = orient side (topCenter k) := center_position side u v
  have he (r t : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
      {a b : Fin (NewN m k extra)} {d e : ℝ × ℝ}
      (ha : P a = orient side d) (hb : P b = orient side e)
      (hf : ({c, a, b} : Finset _) ∈ newStrip (k := k) (extra := extra) u v)
      (hh : p = r • topCenter k + (1-r) • ((1-t) • d + t • e)) :
      ∃ x ∈ RealSet (newStrip (k := k) (extra := extra) u v),
        moment P x = orient side p := by
    obtain ⟨x, hx, hm⟩ := witness_three P hf (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      hr (mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr ht'))
      (mul_nonneg (sub_nonneg.mpr hr') ht) (by ring)
    refine ⟨x, hx, ?_⟩
    rw [hm, hc, ha, hb, hh, orient_blend, orient_blend, smul_add, smul_smul, smul_smul, add_assoc]
  have hua : P (cu_n u) = orient side (0, 0) := by
    dsimp only [P]
    rw [(endpoint_new (k := k) (extra := extra) huv).1]
    cases side <;> simp [orient]
  have hvb : P (cv_n v) = orient side ((k : ℝ) + 1, 0) := by
    dsimp only [P]
    rw [(endpoint_new (k := k) (extra := extra) huv).2]
    cases side <;> simp [orient]
  rcases ray_to_boundary hk hp with h | ⟨r, q, hr, hr', hq, h⟩
  · apply he 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hua hvb
      (fan_arc_face side u v)
    simpa using h
  · rcases edge_params hk hq with ⟨t, ht, ht', heq⟩ | ⟨i, t, ht, ht', heq⟩
    · exact he r t hr hr'.le ht ht' hua hvb (fan_arc_face side u v) (h.trans (by rw [heq]))
    · exact he r t hr hr'.le ht ht' (new_path_position side huv _)
        (new_path_position side huv _) (fan_boundary_face side u v i) (h.trans (by rw [heq]))

private theorem new_cover {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v) :
    SurjOn (moment (newVertex (k := k) (extra := extra) u v))
      (RealSet (newStrip (k := k) (extra := extra) u v)) (polygon k) := by
  intro p hp
  rcases p with ⟨a,b⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := polygon_mem.mp hp
  by_cases hb : 0 ≤ b
  · have ht : (a,b) ∈ topCell k := by
      intro i
      fin_cases i <;> simp [topSlack] <;> linarith
    simpa [orient] using fan_cover (extra := extra) hk true huv ht
  · have ht : (a,-b) ∈ topCell k := by
      intro i
      fin_cases i <;> simp [topSlack] <;> linarith
    simpa [orient] using fan_cover (extra := extra) hk false huv ht

private theorem old_path_position {m k extra : ℕ} (side : Bool) {u v : Fin m}
    (huv : u ≠ v) (i : Fin (k + 2)) :
    oldVertex u v (oldPath (extra := extra) side u v i) = orient side (pathPoint i) := by
  rw [(path_lift_drop (extra := extra) side u v i).2.2.2.2, new_path_position side huv]

private theorem old_a_face {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin k) :
    ({cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
      cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
      oldPath (extra := extra) side u v ⟨i.val + 1, by omega⟩} :
      Finset (Fin (OldN m k extra))) ∈ cTin (k' := k) (extra := extra) u v := by
  cases side
  · have h := Finset.mem_union_right (cTinTop (extra := extra) u v)
      (Finset.mem_union_left
        (Finset.univ.image (cBotD₀ (extra := extra) u v))
        (Finset.mem_image_of_mem (cBotC₀ (extra := extra) u v) (Finset.mem_univ i)))
    change cBotC₀ (extra := extra) u v i ∈ cTin u v at h
    convert h using 1
    ext w
    simp only [cBotC₀, oldPath, Bool.false_eq_true, if_false, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem old_b_face {m k extra : ℕ} (side : Bool) (u v : Fin m) (i : Fin k) :
    ({cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
      oldPath (extra := extra) side u v ⟨i.val + 1, by omega⟩,
      oldPath (extra := extra) side u v ⟨i.val + 2, by omega⟩} :
      Finset (Fin (OldN m k extra))) ∈ cTin (k' := k) (extra := extra) u v := by
  cases side
  · exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · have h := Finset.mem_union_left (cTinBot (extra := extra) u v)
      (Finset.mem_union_right
        (Finset.univ.image (cTopA₀ (extra := extra) u v))
        (Finset.mem_image_of_mem (cTopB₀ (extra := extra) u v) (Finset.mem_univ i)))
    change cTopB₀ (extra := extra) u v i ∈ cTin u v at h
    convert h using 1
    ext w
    simp only [cTopB₀, oldPath, if_true, Finset.mem_insert, Finset.mem_singleton]
    tauto

private theorem old_segment_cover {m k extra : ℕ} (hk : 1 ≤ k) (side : Bool)
    {u v : Fin m} (huv : u ≠ v) {p : ℝ × ℝ} (hp : p ∈ topCell k) :
    ∃ x ∈ RealSet (cTin (k' := k) (extra := extra) u v),
      moment (oldVertex u v) x = orient side p := by
  let Q := cQ₀ (k' := k) (extra := extra) u v
  let L := oldPath (k := k) (extra := extra) side u v
  let P := oldVertex (k := k) (extra := extra) u v
  let a := p.1
  let y := p.2
  have hy : 0 ≤ y := hp 0
  have hy' : 0 ≤ 1 - y := hp 1
  have ha : 0 ≤ a - y := hp 2
  have ha' : 0 ≤ (k : ℝ) + 1 - a - y := hp 3
  have hq (i : Fin (k + 2)) : P (Q i) = orient side ((i.val : ℝ), 0) := by
    dsimp only [P, Q]
    rw [q_position huv]
    cases side <;> simp [orient]
  have hl (i : Fin (k + 2)) : P (L i) = orient side (pathPoint i) := old_path_position side huv i
  have pathInternal (i : Fin (k + 2)) (h0 : i.val ≠ 0) (h1 : i.val ≠ k + 1) :
      pathPoint i = ((i.val : ℝ), 1) := by
    unfold pathPoint
    rw [if_neg (not_or.mpr ⟨h0,h1⟩)]
  have reduce (b c d : Fin (OldN m k extra)) {r s t : ℝ}
      (hb : 0 ≤ r) (hc : 0 ≤ s) (hd : 0 ≤ t) (hs : r+s+t = 1)
      (hf : ({b,c,d} : Finset _) ∈ cTin (k' := k) (extra := extra) u v)
      {B C D : ℝ × ℝ} (hB : P b = orient side B) (hC : P c = orient side C)
      (hD : P d = orient side D) (hP : p = r • B + s • C + t • D) :
      ∃ x ∈ RealSet (cTin (k' := k) (extra := extra) u v), moment P x = orient side p := by
    obtain ⟨x, hx, hm⟩ := witness_three P hf (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      hb hc hd hs
    refine ⟨x, hx, ?_⟩
    rw [hm, hB, hC, hD, hP]
    cases side <;> apply Prod.ext <;> simp [orient, smul_eq_mul] <;> ring
  let i := min k ⌊a⌋₊
  have hi : i ≤ k := min_le_left _ _
  have hil : (i : ℝ) ≤ a :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith))
  by_cases hitop : i = k
  · have hkk : (k : ℝ) ≤ a := by rw [← hitop]; exact hil
    let j : Fin k := ⟨k - 1, by omega⟩
    have hj₁ : j.val + 1 = k := by dsimp [j]; omega
    have hj₂ : j.val + 2 = k + 1 := by dsimp [j]; omega
    have e₁ : (⟨j.val + 1, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext hj₁
    have e₂ : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext hj₂
    have h₁ : P (L ⟨j.val + 1, by omega⟩) = orient side ((k : ℝ), 1) := by
      rw [e₁, hl, (endpoints_path hk).2.2.1]
    have h₂ : P (L ⟨j.val + 2, by omega⟩) = orient side ((k : ℝ) + 1, 0) := by
      rw [e₂, hl, (endpoints_path hk).2.2.2]
    have h₀ : P (Q ⟨j.val + 1, by omega⟩) = orient side ((k : ℝ), 0) := by
      rw [e₁, hq]
    apply reduce _ _ _ (r := (k : ℝ) + 1 - a - y) (s := y) (t := a-k)
      ha' hy (by linarith) (by ring) (old_b_face (extra := extra) side u v j) h₀ h₁ h₂
    apply Prod.ext <;> simp [smul_eq_mul] <;> dsimp [a,y] <;> ring
  · have hilt : i < k := by omega
    have hiu : a ≤ (i : ℝ) + 1 := by
      have hi' : i = ⌊a⌋₊ := min_eq_right (by
        by_contra! h
        exact hitop (min_eq_left h.le))
      rw [hi']
      exact (Nat.lt_floor_add_one a).le
    by_cases hdiag : (i : ℝ) + y ≤ a
    · let j : Fin k := ⟨i, hilt⟩
      have hp' :
          P (L ⟨j.val + 1, by omega⟩) = orient side ((i : ℝ) + 1, 1) := by
        rw [hl, pathInternal _ (by simp) (by dsimp [j]; omega)]
        simp [j]
      have h₂ : P (Q ⟨j.val + 1, by omega⟩) = orient side ((i : ℝ) + 1, 0) := by
        rw [hq]; simp [j]
      apply reduce _ _ _ (r := (i : ℝ) + 1 - a) (s := a-i-y) (t := y)
        (by linarith) (by linarith) hy (by ring) (old_a_face (extra := extra) side u v j)
        (hq ⟨i, by omega⟩) h₂ hp'
      apply Prod.ext <;> simp [smul_eq_mul] <;> dsimp [a,y] <;> ring
    · have hi₀ : i ≠ 0 := by
        intro h
        rw [h, Nat.cast_zero, zero_add] at hdiag
        linarith
      let j : Fin k := ⟨i - 1, by omega⟩
      have hj₁ : j.val + 1 = i := by dsimp [j]; omega
      have hj₂ : j.val + 2 = i + 1 := by dsimp [j]; omega
      have e₁ : (⟨j.val + 1, by omega⟩ : Fin (k + 2)) = ⟨i, by omega⟩ := Fin.ext hj₁
      have e₂ : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) = ⟨i + 1, by omega⟩ := Fin.ext hj₂
      have h₀ : P (Q ⟨j.val + 1, by omega⟩) = orient side ((i : ℝ), 0) := by rw [e₁, hq]
      have h₁ : P (L ⟨j.val + 1, by omega⟩) = orient side ((i : ℝ), 1) := by
        rw [e₁, hl, pathInternal _ hi₀ (by dsimp; omega)]
      have h₂ : P (L ⟨j.val + 2, by omega⟩) = orient side ((i : ℝ) + 1, 1) := by
        rw [e₂, hl, pathInternal _ (by simp) (by dsimp; omega)]
        simp
      apply reduce _ _ _ (r := 1-y) (s := (i : ℝ)+y-a) (t := a-i)
        hy' (by linarith) (by linarith) (by ring) (old_b_face (extra := extra) side u v j)
        h₀ h₁ h₂
      apply Prod.ext <;> simp [smul_eq_mul] <;> dsimp [a,y] <;> ring

private theorem old_cover {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v) :
    SurjOn (moment (oldVertex (k := k) (extra := extra) u v))
      (RealSet (cTin (k' := k) (extra := extra) u v)) (polygon k) := by
  intro p hp
  rcases p with ⟨a,b⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := polygon_mem.mp hp
  by_cases hb : 0 ≤ b
  · have ht : (a,b) ∈ topCell k := by
      intro i
      fin_cases i <;> simp [topSlack] <;> linarith
    simpa [orient] using old_segment_cover (extra := extra) hk true huv ht
  · have ht : (a,-b) ∈ topCell k := by
      intro i
      fin_cases i <;> simp [topSlack] <;> linarith
    simpa [orient] using old_segment_cover (extra := extra) hk false huv ht

private theorem assemble (h1 : OldChartData) (h2 : NewChartData) (h3 : BoundaryData) (h4 : ArcData)
    {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v) :
    ∃ e : RealSet (newStrip (k := k) (extra := extra) u v) ≃ₜ
        RealSet (cTin (k' := k) (extra := extra) u v),
      (∀ x, newBoundary (k := k) (extra := extra) u v x.1 → (e x).1 = liftWeights u x.1) ∧
      (∀ y, (∀ w, ¬ retainedOld w → y.1 w = 0) → (e.symm y).1 = dropWeights u y.1) ∧
      (∀ t x, onArc (k := k) (extra := extra) u v t x.1 → (e x).1 = oldArc u v t) := by
  let a := chart ⟨moment_maps k _ (old_in_polygon (extra := extra) u v) _,
    h1 (extra := extra) hk huv, old_cover (extra := extra) hk huv⟩
  let b := chart ⟨moment_maps k _ (new_in_polygon (extra := extra) u v) _,
    h2 (extra := extra) hk huv, new_cover (extra := extra) hk huv⟩
  refine ⟨b.trans a.symm, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hy, he⟩ := (h3 (extra := extra) hk huv).1 x.1 x.2 hx
    have hab : a ⟨liftWeights u x.1, hy⟩ = b x := Subtype.ext he
    change (a.symm (b x)).1 = liftWeights u x.1
    rw [← hab, a.symm_apply_apply]
  · intro y hy
    obtain ⟨hx, he⟩ := (h3 (extra := extra) hk huv).2 y.1 y.2 hy
    have hba : b ⟨dropWeights u y.1, hx⟩ = a y := Subtype.ext he
    change (b.symm (a y)).1 = dropWeights u y.1
    rw [← hba, b.symm_apply_apply]
  · intro t x hx
    obtain ⟨hy, he⟩ := h4 (extra := extra) hk huv t x.1 hx
    have hab : a ⟨oldArc u v t, hy⟩ = b x := Subtype.ext he
    change (a.symm (b x)).1 = oldArc u v t
    rw [← hab, a.symm_apply_apply]

def H1 : Prop := OldChartData
def H2 : Prop := NewChartData
def H3 : Prop := BoundaryData
def H4 : Prop := ArcData

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4
  exact assemble h1 h2 h3 h4

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1
