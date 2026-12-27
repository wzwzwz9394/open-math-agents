import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1

-- Credit: @damred
-- Credit: @bigdegenenergy
-- The definitions and coordinate lemmas below are private in the reduction.
-- Reproduce them here to work directly with the specified barycentric coordinates.

namespace BoundaryCompatibility
open Set
open scoped BigOperators Classical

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

private def BoundaryData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    let S := RealSet (cTin (k' := k) (extra := extra) u v)
    let R := RealSet (newStrip (k := k) (extra := extra) u v)
    let A := moment (oldVertex (k := k) (extra := extra) u v)
    let B := moment (newVertex (k := k) (extra := extra) u v)
    (∀ x ∈ R, newBoundary u v x → liftWeights u x ∈ S ∧ A (liftWeights u x) = B x) ∧
    (∀ y ∈ S, (∀ w, ¬ retainedOld w → y w = 0) →
      dropWeights u y ∈ R ∧ B (dropWeights u y) = A y)

private theorem q_value {m k extra : ℕ} (u v : Fin m) (i : Fin (k + 2)) :
    (cQ₀ (k' := k) (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k + 1 then v.val
      else m + 2 * k + extra + (i.val - 1) := by
  by_cases h0 : i.val = 0
  · simp [cQ₀, incM, polyVert, h0]
  · by_cases h1 : i.val = k + 1 <;> simp [cQ₀, incM, polyVert, h0, h1]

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
private noncomputable def centerIndex (m k extra : ℕ) (side : Bool) : Fin (NewN m k extra) :=
  if side then cTopC m k extra else cBotC m k extra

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

variable {m k extra : ℕ}

private theorem from_old (u : Fin m) (w : Fin (OldN m k extra)) (hw : retainedOld w) :
    retainedNew (cRemap u w) ∧ cUnmap u (cRemap u w) = w := by
  have := w.isLt
  unfold retainedOld at hw
  unfold retainedNew
  dsimp only [OldN] at *
  unfold cRemap
  split_ifs with h
  · exact ⟨by dsimp; omega, Fin.ext (by simp [cUnmap, h])⟩
  · constructor
    · dsimp; omega
    · apply Fin.ext
      unfold cUnmap
      dsimp
      split_ifs <;> dsimp <;> omega
  · omega

private theorem from_new (u : Fin m) (z : Fin (NewN m k extra)) (hz : retainedNew z) :
    retainedOld (cUnmap u z) ∧ cRemap u (cUnmap u z) = z := by
  unfold retainedNew at hz
  unfold retainedOld
  unfold cUnmap
  split_ifs with h
  · exact ⟨Or.inl h, Fin.ext (by simp [cRemap, h])⟩
  · constructor
    · dsimp; omega
    · apply Fin.ext
      unfold cRemap
      dsimp
      split_ifs <;> dsimp <;> omega

private theorem same_position (u v : Fin m) (w : Fin (OldN m k extra)) (hw : retainedOld w) :
    oldVertex u v w = newVertex u v (cRemap u w) := by
  have hz := (from_old u w hw).1
  have ht : cRemap u w ≠ cTopC m k extra := by
    intro e
    rw [e] at hz
    exact (lt_irrefl _) hz
  have hb : cRemap u w ≠ cBotC m k extra := by
    intro e
    rw [e] at hz
    simp [retainedNew] at hz
  unfold retainedOld at hw
  unfold oldVertex newVertex
  rw [if_neg ht, if_neg hb, if_neg (by omega)]
  rcases hw with h | h
  · simp [cRemap,h]
  · have h' : ¬ w.val < m + 2*k + extra := by omega
    have hu := u.isLt
    have hv := v.isLt
    simp only [cRemap, dif_neg h', dif_pos h, boundaryVertex]
    split_ifs <;> first | rfl | omega

-- Equality of sums on the retained indices, first for weights, then for both moments.
private theorem remap_sum (u : Fin m) (y : Fin (OldN m k extra) → ℝ)
    (x : Fin (NewN m k extra) → ℝ)
    (hy : ∀ w, ¬ retainedOld w → y w = 0)
    (hx : ∀ z, ¬ retainedNew z → x z = 0)
    (e : ∀ w, retainedOld w → y w = x (cRemap u w)) : ∑ w, y w = ∑ z, x z := by
  rw [← Finset.sum_subset (Finset.filter_subset retainedOld Finset.univ)
      (fun w h hw => hy w (fun h' => hw (Finset.mem_filter.mpr ⟨h,h'⟩))),
    ← Finset.sum_subset (Finset.filter_subset retainedNew Finset.univ)
      (fun z h hz => hx z (fun h' => hz (Finset.mem_filter.mpr ⟨h,h'⟩)))]
  exact Finset.sum_bij' (fun w _ => cRemap u w) (fun z _ => cUnmap u z)
    (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (from_old u w (Finset.mem_filter.mp hw).2).1⟩)
    (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (from_new u z (Finset.mem_filter.mp hz).2).1⟩)
    (fun w hw => (from_old u w (Finset.mem_filter.mp hw).2).2)
    (fun z hz => (from_new u z (Finset.mem_filter.mp hz).2).2)
    (fun w hw => e w (Finset.mem_filter.mp hw).2)

private theorem moments (u v : Fin m) (y : Fin (OldN m k extra) → ℝ)
    (x : Fin (NewN m k extra) → ℝ)
    (hy : ∀ w, ¬ retainedOld w → y w = 0)
    (hx : ∀ z, ¬ retainedNew z → x z = 0)
    (e : ∀ w, retainedOld w → y w = x (cRemap u w)) :
    moment (oldVertex u v) y = moment (newVertex u v) x := by
  unfold moment
  apply Prod.ext <;> dsimp only <;>
    exact remap_sum u _ _ (fun w hw => by rw [hy w hw, zero_mul])
      (fun z hz => by rw [hx z hz, zero_mul]) (fun w hw => by rw [e w hw, same_position u v w hw])

private theorem first_path (s : Bool) (u v : Fin m) :
    oldPath (k := k) (extra := extra) s u v ⟨0, by omega⟩ = cu₀ u := by
  apply Fin.ext
  rw [oldPath_value, if_pos rfl]

private theorem old_pair (hk : 1 ≤ k) (s : Bool) (u v : Fin m) (i : Fin (k+1)) :
    ∃ T ∈ cTin (k' := k) (extra := extra) u v,
    oldPath (k := k) (extra := extra) s u v ⟨i.val, by omega⟩ ∈ T ∧
    oldPath (k := k) (extra := extra) s u v ⟨i.val+1, by omega⟩ ∈ T := by
  rcases i with ⟨_ | n, hn⟩
  · have hq : cQ₀ (k' := k) (extra := extra) u v ⟨0, by omega⟩ = cu₀ u := by
      apply Fin.ext
      rw [q_value, if_pos rfl]
    refine ⟨_, old_a_face (extra := extra) s u v ⟨0,hk⟩, ?_, ?_⟩
    · rw [first_path, ← hq]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · refine ⟨_, old_b_face (extra := extra) s u v ⟨n, by omega⟩, ?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private theorem unmap_pair (hk : 1 ≤ k) (s : Bool) (u v : Fin m) (i : Fin (k+1)) :
    ∃ T ∈ cTin (k' := k) (extra := extra) u v,
    cUnmap u (newPath (k := k) (extra := extra) s u v ⟨i.val, by omega⟩) ∈ T ∧
    cUnmap u (newPath (k := k) (extra := extra) s u v ⟨i.val+1, by omega⟩) ∈ T := by
  have he (j : Fin (k+2)) : cUnmap u (newPath (extra := extra) s u v j) =
      oldPath (extra := extra) s u v j := (path_lift_drop s u v j).2.2.2.1
  simp only [he]
  exact old_pair hk s u v i

-- Remove the fan center. On the central triangle, at most one endpoint
-- carries any weight, so choose the first or the last outer edge.
private theorem lift_face (hk : 1 ≤ k) (u v : Fin m) (x : Fin (NewN m k extra) → ℝ)
    (hx : x ∈ RealSet (newStrip u v)) (h : newBoundary u v x) :
    ∃ T ∈ cTin (k' := k) (extra := extra) u v, ∀ w, liftWeights u x w ≠ 0 → w ∈ T := by
  have hs : ∃ T ∈ cTin (k' := k) (extra := extra) u v, ∀ z, x z ≠ 0 → cUnmap u z ∈ T := by
    obtain ⟨U, hU, hU'⟩ := hx.2.2
    have hc : x (cTopC m k extra) = 0 ∧ x (cBotC m k extra) = 0 :=
      ⟨h.1 _ (by simp [retainedNew]), h.1 _ (by simp [retainedNew])⟩
    have base (z) (hz : x z = 0)
        (he : U = {z, cu_n (k' := k) (extra := extra) u, cv_n v}) :
        ∃ T ∈ cTin (k' := k) (extra := extra) u v, ∀ w, x w ≠ 0 → cUnmap u w ∈ T := by
      rw [he] at hU'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU'
      rcases h.2 with hu | hv
      · obtain ⟨T, ht, _, hb⟩ := unmap_pair (extra := extra) hk true u v ⟨k,by omega⟩
        have hlast : newPath (k := k) (extra := extra) true u v ⟨k+1, by omega⟩ = cv_n v := by
          simp [newPath, cL_n]
        rw [hlast] at hb
        refine ⟨T,ht,fun w hw => ?_⟩
        rcases hU' w hw with rfl | rfl | rfl
        · exact (hw hz).elim
        · exact (hw hu).elim
        · exact hb
      · obtain ⟨T, ht, ha, _⟩ := unmap_pair (extra := extra) hk true u v ⟨0,by omega⟩
        refine ⟨T,ht,fun w hw => ?_⟩
        rcases hU' w hw with rfl | rfl | rfl
        · exact (hw hz).elim
        · exact ha
        · exact (hw hv).elim
    have side (s : Bool) (z) (hz : x z = 0) (i : Fin (k+1))
        (he : {z, newPath (extra := extra) s u v ⟨i.val,by omega⟩,
          newPath (extra := extra) s u v ⟨i.val+1,by omega⟩} = U) :
        ∃ T ∈ cTin (k' := k) (extra := extra) u v, ∀ w, x w ≠ 0 → cUnmap u w ∈ T := by
      obtain ⟨T, ht, ha, hb⟩ := unmap_pair (extra := extra) hk s u v i
      rw [← he] at hU'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU'
      refine ⟨T, ht, fun w hw => ?_⟩
      rcases hU' w hw with rfl | rfl | rfl
      · exact (hw hz).elim
      · exact ha
      · exact hb
    simp only [newStrip, cTtop_n, cTbot_n, Finset.mem_union, Finset.mem_insert,
      Finset.mem_image] at hU
    rcases hU with (hU | ⟨i,_,hi⟩) | (hU | ⟨i,_,hi⟩)
    · exact base _ hc.1 hU
    · exact side true _ hc.1 i hi
    · exact base _ hc.2 hU
    · exact side false _ hc.2 i hi
  obtain ⟨T,ht,hT⟩ := hs
  refine ⟨T,ht,fun w hw => ?_⟩
  unfold liftWeights at hw
  split_ifs at hw with he
  · simpa only [(from_old u w he).2] using hT _ hw
  · exact (hw rfl).elim

-- In an old triangle every interior vertex of the broken arc has weight zero.
private theorem drop_face (u v : Fin m) (y : Fin (OldN m k extra) → ℝ)
    (hy : y ∈ RealSet (cTin u v)) (h : ∀ w, ¬ retainedOld w → y w = 0) :
    ∃ U ∈ newStrip (k := k) (extra := extra) u v, ∀ z, dropWeights u y z ≠ 0 → z ∈ U := by
  let Q : Fin (k+2) → Fin (OldN m k extra) := cQ₀ (extra := extra) u v
  let P (s : Bool) : Fin (k+2) → Fin (OldN m k extra) := oldPath (extra := extra) s u v
  have zero (i : Fin (k+2)) (hi : 0 < i.val) (hk : i.val ≤ k) : y (Q i) = 0 := by
    apply h
    unfold retainedOld Q
    rw [q_value, if_neg (by omega), if_neg (by omega)]
    omega
  have ep (s : Bool) (i : Fin (k+2)) : cRemap u (P s i) = newPath (extra := extra) s u v i :=
    (path_lift_drop s u v i).2.2.1
  let Good := ∃ U ∈ newStrip (k := k) (extra := extra) u v, ∀ w, y w ≠ 0 → cRemap u w ∈ U
  have A (s : Bool) (i : Fin k)
      (hs : ∀ w, y w ≠ 0 → w = Q ⟨i.val,by omega⟩ ∨ w = Q ⟨i.val+1,by omega⟩ ∨
        w = P s ⟨i.val+1,by omega⟩) : Good := by
    refine ⟨_, fan_boundary_face (extra := extra) s u v ⟨i.val,by omega⟩, fun w hw => ?_⟩
    rcases hs w hw with rfl | rfl | rfl
    · have h0 : i.val = 0 := by
        by_contra hn
        exact hw (zero _ (by dsimp; omega) (by dsimp; omega))
      have he : Q ⟨i.val,by omega⟩ = P s ⟨i.val,by omega⟩ := by
        apply Fin.ext
        unfold Q P
        rw [q_value, oldPath_value, if_pos h0, if_pos h0]
      rw [he, ep]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact (hw (zero _ (by dsimp; omega) (by dsimp; omega))).elim
    · rw [ep]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have B (s : Bool) (i : Fin k)
      (hs : ∀ w, y w ≠ 0 → w = Q ⟨i.val+1,by omega⟩ ∨ w = P s ⟨i.val+1,by omega⟩ ∨
        w = P s ⟨i.val+2,by omega⟩) : Good := by
    refine ⟨_, fan_boundary_face (extra := extra) s u v ⟨i.val+1,by omega⟩, fun w hw => ?_⟩
    rcases hs w hw with rfl | rfl | rfl
    · exact (hw (zero _ (by dsimp; omega) (by dsimp; omega))).elim
    · rw [ep]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [ep]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hg : Good := by
    obtain ⟨T,ht,hT⟩ := hy.2.2
    simp only [cTin, cTinTop, cTinBot, Finset.mem_union, Finset.mem_image] at ht
    rcases ht with (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩)
    · apply A true i
      simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at hT
      exact hT
    · apply B true i
      intro w hw
      have hh := hT w hw
      simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hh
      exact hh.imp_right Or.symm
    · apply A false i
      intro w hw
      have hh := hT w hw
      simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hh
      exact or_left_comm.mp hh
    · apply B false i
      simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hT
      exact hT
  obtain ⟨U,hu,hU⟩ := hg
  refine ⟨U,hu,fun z hz => ?_⟩
  unfold dropWeights at hz
  split_ifs at hz with he
  · simpa only [(from_new u z he).2] using hU _ hz
  · exact (hz rfl).elim

private theorem compatible : BoundaryData := by
  intro m k extra hk u v _ S R A B
  constructor
  · intro x hx h
    have hz : ∀ w, ¬retainedOld w → liftWeights u x w = 0 :=
      fun w hw => if_neg hw
    have e : ∀ w, retainedOld w → liftWeights u x w = x (cRemap u w) :=
      fun w hw => if_pos hw
    refine ⟨⟨?_, ?_, lift_face hk u v x hx h⟩, moments u v _ _ hz h.1 e⟩
    · intro w
      unfold liftWeights
      split
      · exact hx.1 _
      · exact le_rfl
    · exact (remap_sum u _ _ hz h.1 e).trans hx.2.1
  · intro y hy h
    have hz : ∀ z, ¬retainedNew z → dropWeights u y z = 0 :=
      fun z he => if_neg he
    have e : ∀ w, retainedOld w → y w = dropWeights u y (cRemap u w) := by
      intro w hw
      have hr := from_old u w hw
      rw [dropWeights, if_pos hr.1, hr.2]
    refine ⟨⟨?_, ?_, drop_face u v y hy h⟩, (moments u v _ _ h hz e).symm⟩
    · intro z
      unfold dropWeights
      split
      · exact hy.1 _
      · exact le_rfl
    · exact (remap_sum u _ _ h hz e).symm.trans hy.2.1

end BoundaryCompatibility

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1.H3 := by
  exact BoundaryCompatibility.compatible
