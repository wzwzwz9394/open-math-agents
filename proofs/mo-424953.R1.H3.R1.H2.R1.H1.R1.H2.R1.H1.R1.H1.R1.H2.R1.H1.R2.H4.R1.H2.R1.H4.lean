import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H4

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

-- The old broken arc and new straight edge have identical affine coordinates.
private def ArcData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    ∀ t x, onArc (k := k) (extra := extra) u v t x →
      oldArc u v t ∈ RealSet (cTin (k' := k) (extra := extra) u v) ∧
      moment (oldVertex (k := k) (extra := extra) u v) (oldArc u v t) =
        moment (newVertex (k := k) (extra := extra) u v) x

private theorem two_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) {a b : ι} (hab : a ≠ b)
    (h : ∀ i, i ≠ a → i ≠ b → f i = 0) :
    ∑ i, f i = f a + f b := by
  calc
    ∑ i, f i = ∑ i ∈ ({a, b} : Finset ι), f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact h i hi.1 hi.2
    _ = f a + f b := by simp [hab]

private theorem two_moment {ι : Type*} [Fintype ι] (p : ι → ℝ × ℝ) (x : ι → ℝ)
    {a b : ι} (hab : a ≠ b) (h : ∀ i, i ≠ a → i ≠ b → x i = 0) :
    moment p x =
      (x a * (p a).1 + x b * (p b).1, x a * (p a).2 + x b * (p b).2) := by
  classical
  unfold moment
  congr 1
  all_goals exact two_sum _ hab fun i ha hb => by rw [h i ha hb, zero_mul]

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

private theorem q_edge {m k extra : ℕ} (hk : 1 ≤ k) (u v : Fin m)
    {j : ℕ} (hj : j ≤ k) :
    ∃ f ∈ cTin (k' := k) (extra := extra) u v,
      cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ ∈ f ∧
      cQ₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩ ∈ f := by
  by_cases hjk : j < k
  · let i : Fin k := ⟨j, hjk⟩
    refine ⟨cTopA₀ (extra := extra) u v i, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · have he : j = k := by omega
    subst j
    let i : Fin k := ⟨k - 1, by omega⟩
    have hi₁ : i.val + 1 = k := by dsimp [i]; omega
    have hi₂ : i.val + 2 = k + 1 := by dsimp [i]; omega
    have hq : cL₀ (extra := extra) u v (⟨i.val + 2, by omega⟩ : Fin (k + 2)) =
        cQ₀ (extra := extra) u v ⟨k + 1, by omega⟩ := by
      apply Fin.ext
      have hk' : k + 1 ≠ 0 := by omega
      have hi' : i.val + 2 ≠ 0 := by omega
      rw [q_value, if_neg hk', if_pos rfl]
      simp [cL₀, incM, topBdry, hi₂]
    have hq' : cQ₀ (extra := extra) u v (⟨i.val + 1, by omega⟩ : Fin (k + 2)) =
        cQ₀ (extra := extra) u v ⟨k, by omega⟩ := by
      congr 1
      exact Fin.ext hi₁
    refine ⟨cTopB₀ (extra := extra) u v i, ?_, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · rw [← hq']; exact Finset.mem_insert_self _ _
    · rw [← hq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem arc_coordinates : ArcData := by
  intro m k extra hk u v huv t x hx
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j := min k ⌊s⌋₊
  let r := s - (j : ℝ)
  have hj : j ≤ k := min_le_left _ _
  have hs : 0 ≤ s := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  have hs' : s ≤ ((k + 1 : ℕ) : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ _)
  have hr0 : 0 ≤ r := by
    apply sub_nonneg.mpr
    exact le_trans (Nat.cast_le.mpr (min_le_right k ⌊s⌋₊)) (Nat.floor_le hs)
  have hr1 : r ≤ 1 := by
    by_cases hh : k ≤ ⌊s⌋₊
    · have h : j = k := min_eq_left hh
      rw [Nat.cast_add, Nat.cast_one] at hs'
      dsimp only [r]
      rw [h]
      linarith
    · have h : j = ⌊s⌋₊ := min_eq_right (by omega)
      have hlt := Nat.lt_floor_add_one s
      dsimp only [r]
      rw [h]
      linarith
  let a := cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩
  let b := cQ₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩
  have ha : oldVertex (k := k) (extra := extra) u v a = ((j : ℝ), 0) :=
    q_position huv ⟨j, by omega⟩
  have hb : oldVertex (k := k) (extra := extra) u v b = (((j + 1 : ℕ) : ℝ), 0) :=
    q_position huv ⟨j + 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at ha
    have he := congrArg Prod.fst ha
    simp only [Nat.cast_add, Nat.cast_one] at he
    linarith
  let y : Fin (OldN m k extra) → ℝ := oldArc u v t
  have hform (i) : y i = if i = a then 1 - r else if i = b then r else 0 := rfl
  have hya : y a = 1 - r := by rw [hform, if_pos rfl]
  have hyb : y b = r := by rw [hform, if_neg hab.symm, if_pos rfl]
  have hyz i (hia : i ≠ a) (hib : i ≠ b) : y i = 0 := by rw [hform, if_neg hia, if_neg hib]
  have huv' : cu_n (k' := k) (extra := extra) u ≠ cv_n (k' := k) (extra := extra) v :=
    fun he => huv (Fin.ext (congrArg (fun z : Fin (NewN m k extra) => z.val) he))
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf, hfa, hfb⟩ := q_edge (extra := extra) hk u v hj
    refine ⟨fun i => ?_, ?_, f, hf, ?_⟩
    · change 0 ≤ y i
      rw [hform]
      split_ifs <;> linarith
    · change ∑ i, y i = 1
      rw [two_sum _ hab hyz, hya, hyb]
      ring
    · intro i hi
      by_cases hia : i = a
      · exact hia.symm ▸ hfa
      by_cases hib : i = b
      · exact hib.symm ▸ hfb
      exact (hi (hyz i hia hib)).elim
  · change moment (oldVertex u v) y = moment (newVertex u v) x
    rw [two_moment _ _ hab hyz, two_moment _ _ huv' hx.2.2,
      hya, hyb, ha, hb, hx.1, hx.2.1,
      (endpoint_new (k := k) (extra := extra) huv).1, (endpoint_new (k := k) (extra := extra) huv).2]
    apply Prod.ext
    · dsimp
      rw [Nat.cast_add, Nat.cast_one]
      dsimp only [r, s]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    · simp

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1.H4 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1_H4.arc_coordinates
