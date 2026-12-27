import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1

-- Credit: @damred
-- Credit: @bigdegenenergy
-- The definitions and coordinate lemmas below are private in the reduction.
-- Reproduce them here to work directly with the specified barycentric coordinates.

namespace FanCoordinates
open Set
open scoped BigOperators Classical

private abbrev cTopC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 3, by omega⟩
private abbrev cBotC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 4, by omega⟩
private abbrev cu_n {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨u.val, by omega⟩
private abbrev cv_n {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨v.val, by omega⟩
private abbrev cL_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + (i.val - 1), by omega⟩
private abbrev cR_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + k' + (i.val - 1), by omega⟩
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

private abbrev newStrip {m k extra : ℕ} (u v : Fin m) :=
  cTtop_n (k' := k) (extra := extra) u v ∪ cTbot_n (k' := k) (extra := extra) u v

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

private def NewChartData : Prop :=
  ∀ {m k extra : ℕ}, 1 ≤ k → ∀ {u v : Fin m}, u ≠ v →
    InjOn (moment (newVertex (k := k) (extra := extra) u v))
      (RealSet (newStrip (k := k) (extra := extra) u v))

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

private abbrev incM (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + k')) ↪ Fin ((m + 2 * k' + extra + k') + 3) :=
  Fin.castLEEmb (Nat.le_add_right _ 3)

private abbrev cL₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (topBdry (extra := extra) u v i)
private abbrev cR₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (botBdry (extra := extra) u v i)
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

private noncomputable def topCenter (k : ℕ) : ℝ × ℝ := (((k : ℝ) + 1) / 2, 1 / 2)
private noncomputable def pathPoint {k : ℕ} (i : Fin (k + 2)) : ℝ × ℝ :=
  ((i.val : ℝ), if i.val = 0 ∨ i.val = k + 1 then 0 else 1)

private noncomputable def orient (side : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if side then p else (p.1, -p.2)

private noncomputable def centerIndex (m k extra : ℕ) (side : Bool) : Fin (NewN m k extra) :=
  if side then cTopC m k extra else cBotC m k extra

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


variable {k m extra : ℕ}

-- On either side, reflect the diagram to put the fan above the axis.
private noncomputable def high (i : Fin (k+2)) : ℝ :=
  if i.val = 0 ∨ i.val = k+1 then 0 else 1

private structure Rep (k : ℕ) where
  side : Bool
  a : Fin (k+2)
  b : Fin (k+2)
  c : ℝ
  l : ℝ
  r : ℝ
  cn : 0 ≤ c
  ln : 0 ≤ l
  rn : 0 ≤ r
  mass : c+l+r = 1
  edge : a.val = 0 ∧ b.val = k+1 ∨ b.val = a.val + 1

private noncomputable def X (p : Rep k) : ℝ :=
  p.c * ((k:ℝ)+1) / 2 + p.l*p.a.val + p.r*p.b.val

private noncomputable def Y (p : Rep k) : ℝ :=
  p.c / 2 + p.l * high p.a + p.r * high p.b

private noncomputable def signedY (p : Rep k) : ℝ :=
  if p.side then Y p else -Y p

private noncomputable def outer (p : Rep k) (f : Bool → Fin (k+2) → ℝ) : ℝ :=
  p.l * f p.side p.a + p.r * f p.side p.b

private theorem high_bounds (i : Fin (k+2)) :
    0 ≤ high i ∧ high i ≤ 1 ∧ high i ≤ i.val ∧ high i ≤ (k:ℝ)+1-i.val := by
  have hi := i.isLt
  have h : (i.val:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (show i.val ≤ k+1 by omega)
  unfold high
  split
  · have := Nat.cast_nonneg (α := ℝ) i.val
    exact ⟨le_rfl, zero_le_one, this, by linarith⟩
  · have h₁ : (1:ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
    have h₂ : (i.val:ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
    exact ⟨zero_le_one, le_rfl, h₁, by linarith⟩

-- The four supporting lines give upper bounds on the central weight.
private theorem bounds (p : Rep k) :
    p.c ≤ 2*Y p ∧ p.c ≤ 2*(1-Y p) ∧
    p.c*k ≤ 2*(X p-Y p) ∧ p.c*k ≤ 2*((k:ℝ)+1-X p-Y p) := by
  obtain ⟨a,b,c,d⟩ := high_bounds p.a
  obtain ⟨e,f,g,h⟩ := high_bounds p.b
  unfold X Y
  exact ⟨by linarith only [mul_nonneg p.ln a, mul_nonneg p.rn e],
    by linarith only [p.mass, mul_le_mul_of_nonneg_left b p.ln, mul_le_mul_of_nonneg_left f p.rn],
    by linarith only [mul_le_mul_of_nonneg_left c p.ln, mul_le_mul_of_nonneg_left g p.rn],
    by linarith only [p.mass, congrArg (fun t : ℝ => t*k) p.mass,
      mul_le_mul_of_nonneg_left d p.ln, mul_le_mul_of_nonneg_left h p.rn]⟩

private theorem tight (p : Rep k) :
    p.c = 2*Y p ∨ p.c = 2*(1-Y p) ∨
    p.c*k = 2*(X p-Y p) ∨ p.c*k = 2*((k:ℝ)+1-X p-Y p) := by
  unfold X Y high
  have ha := p.a.isLt
  have hb := p.b.isLt
  rcases p.edge with ⟨h0,h1⟩ | he
  · left
    rw [if_pos (Or.inl h0), if_pos (Or.inr h1)]
    ring
  by_cases h0 : p.a.val = 0
  · by_cases h1 : p.b.val = k+1
    · left
      rw [if_pos (Or.inl h0), if_pos (Or.inr h1)]
      ring
    right; right; left
    rw [if_pos (Or.inl h0), if_neg (by omega), h0, he, h0]
    simp
    ring
  by_cases h1 : p.b.val = k+1
  · right; right; right
    rw [if_neg (by omega), if_pos (Or.inr h1), show p.a.val = k by omega, h1,
      Nat.cast_add, Nat.cast_one]
    linarith only [p.mass, congrArg (fun t : ℝ => t*k) p.mass]
  right; left
  rw [if_neg (by omega), if_neg (by omega)]
  linarith only [p.mass]

private theorem center_le (hk : 1 ≤ k) (p q : Rep k) (hx : X p = X q) (hy : Y p = Y q) :
    p.c ≤ q.c := by
  have h : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds p
  rcases tight q with e | e | e | e
  · linarith
  · linarith
  · exact le_of_mul_le_mul_right (by linarith : p.c * k ≤ q.c * k) h
  · exact le_of_mul_le_mul_right (by linarith : p.c * k ≤ q.c * k) h

private noncomputable def U (p : Rep k) : ℝ := p.l * p.a.val + p.r * p.b.val
private noncomputable def V (p : Rep k) : ℝ := p.l * high p.a + p.r * high p.b

private theorem V_nonneg (p : Rep k) : 0 ≤ V p :=
  add_nonneg (mul_nonneg p.ln (high_bounds _).1) (mul_nonneg p.rn (high_bounds _).1)

private theorem flat (p : Rep k) (hv : V p = 0)
    (f : Bool → Fin (k+2) → ℝ) (A B : ℝ)
    (ha : ∀ s i, i.val = 0 → f s i = A)
    (hb : ∀ s i, i.val = k+1 → f s i = B) :
    ((k:ℝ)+1) * outer p f = ((k:ℝ)+1)*(p.l+p.r)*A + U p*(B-A) := by
  have aux (w : ℝ) (i : Fin (k+2)) (h : w * high i = 0) :
      ((k:ℝ)+1)* (w * f p.side i) = ((k:ℝ)+1)*w*A + w*i.val*(B-A) := by
    by_cases h0 : i.val = 0
    · rw [ha _ _ h0, h0, Nat.cast_zero]; ring
    by_cases h1 : i.val = k+1
    · rw [hb _ _ h1, h1, Nat.cast_add, Nat.cast_one]; ring
    simp [high, h0, h1] at h
    rw [h]; ring
  unfold outer U
  unfold V at hv
  have hl := mul_nonneg p.ln (high_bounds p.a).1
  have hr := mul_nonneg p.rn (high_bounds p.b).1
  rw [mul_add, aux p.l p.a (by linarith), aux p.r p.b (by linarith)]
  ring

private theorem touching (p q : Rep k) (hp : p.b.val = p.a.val + 1)
    (hq : q.b.val = q.a.val + 1) (hs : p.side = q.side)
    (hm : p.l+p.r = q.l+q.r) (hu : U p = U q)
    (hlt : p.a.val < q.a.val) (f : Bool → Fin (k+2) → ℝ) : outer p f = outer q f := by
  have hle : (p.b.val : ℝ) ≤ q.a.val := by exact_mod_cast (show p.b.val ≤ q.a.val by omega)
  have he := mul_le_mul_of_nonneg_right hle (add_nonneg p.ln p.rn)
  have h := congrArg (fun z : ℝ => (q.a.val:ℝ) * z) hm
  have ep : (p.b.val : ℝ) = p.a.val + 1 := by exact_mod_cast hp
  have eq : (q.b.val : ℝ) = q.a.val + 1 := by exact_mod_cast hq
  unfold U at hu
  have hl : p.l = 0 := by
    linarith only [p.ln, q.rn, he, hu, h, congrArg (fun z => p.l*z) ep,
      congrArg (fun z => q.r*z) eq]
  have hr : q.r = 0 := by
    linarith only [p.ln, q.rn, he, hu, h, congrArg (fun z => p.l*z) ep,
      congrArg (fun z => q.r*z) eq]
  have hw : q.l = p.r := by linarith
  rw [hl, hr, hw] at hu
  simp only [zero_mul, zero_add, add_zero] at hu
  unfold outer
  rw [hl, hr, hw, hs]
  simp only [zero_mul, zero_add, add_zero]
  rcases eq_or_ne p.r 0 with hz | hz
  · rw [hz, zero_mul, zero_mul]
  have hba : p.b = q.a := Fin.ext (by exact_mod_cast mul_left_cancel₀ hz hu)
  rw [hba]

private theorem residual (p q : Rep k) (hs : p.side = q.side)
    (hm : p.l+p.r = q.l+q.r) (hu : U p = U q)
    (ep : p.b.val = p.a.val + 1) (eq : q.b.val = q.a.val + 1)
    (f : Bool → Fin (k+2) → ℝ) : outer p f = outer q f := by
  rcases lt_trichotomy p.a.val q.a.val with h | h | h
  · exact touching p q ep eq hs hm hu h f
  · have ha : p.a = q.a := Fin.ext h
    have hb : p.b = q.b := Fin.ext (by omega)
    unfold U at hu
    rw [ha, hb, eq, Nat.cast_add, Nat.cast_one] at hu
    have hr : p.r = q.r := by
      linarith only [hu, congrArg (fun t : ℝ => t*q.a.val) hm]
    have hl : p.l = q.l := by linarith
    unfold outer
    rw [hl, hr, ha, hb, hs]
  · exact (touching q p eq ep hs.symm hm.symm hu.symm h f).symm

private theorem evaluate_same (hk : 1 ≤ k) (p q : Rep k) (hx : X p = X q)
    (hy : signedY p = signedY q)
    (g : Bool → ℝ) (f : Bool → Fin (k+2) → ℝ) (A B : ℝ)
    (ha : ∀ s i, i.val = 0 → f s i = A)
    (hb : ∀ s i, i.val = k+1 → f s i = B) :
    p.c*g p.side + outer p f = q.c*g q.side + outer q f := by
  have sides : p.side = q.side ∧ Y p = Y q ∨ Y p = 0 ∧ Y q = 0 := by
    have hh (t : Rep k) : 0 ≤ Y t := by linarith [(bounds t).1,t.cn]
    have hp := hh p
    have hq := hh q
    unfold signedY at hy
    cases ea : p.side <;> cases eb : q.side <;> simp [ea,eb] at hy ⊢ <;> constructor <;> linarith
  have he : Y p = Y q := sides.elim And.right (fun h => h.1.trans h.2.symm)
  have hc := le_antisymm (center_le hk p q hx he) (center_le hk q p hx.symm he.symm)
  have hm : p.l + p.r = q.l + q.r := by linarith [p.mass,q.mass]
  have hu : U p = U q := by unfold U; unfold X at hx; rw [hc] at hx; linarith
  have hv : V p = V q := by unfold V; unfold Y at he; linarith
  have hs : p.side = q.side ∨ (p.c = 0 ∧ V p = 0) := by
    rcases sides with h | ⟨hp,_⟩
    · exact Or.inl h.1
    · right
      have hpc : p.c = 0 := by linarith [(bounds p).1,p.cn]
      refine ⟨hpc, ?_⟩
      unfold V
      unfold Y at hp
      linarith
  congr 1
  · rcases hs with h | ⟨h,_⟩
    · rw [h,hc]
    · rw [h, ← hc, h, zero_mul, zero_mul]
  by_cases h : V p = 0
  · apply mul_left_cancel₀ (show (k : ℝ)+1 ≠ 0 by positivity)
    rw [flat p h f A B ha hb, flat q (hv.symm.trans h) f A B ha hb, hm, hu]
  have adjacent (t : Rep k) (ht : V t ≠ 0) : t.b.val = t.a.val + 1 := by
    rcases t.edge with ⟨ea,eb⟩ | he'
    · exact (ht (by simp [V,high,ea,eb])).elim
    · exact he'
  exact residual p q (hs.resolve_right (fun a => h a.2)) hm hu (adjacent p h)
    (adjacent q (fun e => h (hv.trans e))) f

private theorem encode (u v : Fin m) (huv : u ≠ v)
    (x : Fin (NewN m k extra) → ℝ) (hx : x ∈ RealSet (newStrip u v)) :
    ∃ p : Rep k, ∀ f : Fin (NewN m k extra) → ℝ,
      ∑ i, x i * f i = p.c * f (centerIndex m k extra p.side) +
        outer p (fun s i => f (newPath (extra := extra) s u v i)) := by
  let C := centerIndex m k extra
  let P (s : Bool) : Fin (k+2) → Fin (NewN m k extra) := newPath (extra := extra) s u v
  obtain ⟨hx0, hx1, T, ht, ht'⟩ := hx
  have shape : ∃ (s : Bool) (a b : Fin (k+2)),
      (a.val = 0 ∧ b.val = k+1 ∨ b.val = a.val + 1) ∧ T = {C s,P s a,P s b} := by
    simp only [newStrip, cTtop_n, cTbot_n, Finset.mem_union, Finset.mem_insert,
      Finset.mem_image] at ht
    rcases ht with (h | ⟨i,_,h⟩) | (h | ⟨i,_,h⟩)
    · refine ⟨true,⟨0,by omega⟩,⟨k+1,by omega⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
      simpa [C,P,centerIndex,newPath,cL_n] using h
    · exact ⟨true,⟨i.val,by omega⟩,⟨i.val+1,by omega⟩,Or.inr rfl,h.symm⟩
    · refine ⟨false,⟨0,by omega⟩,⟨k+1,by omega⟩,Or.inl ⟨rfl,rfl⟩,?_⟩
      simpa [C,P,centerIndex,newPath,cR_n] using h
    · exact ⟨false,⟨i.val,by omega⟩,⟨i.val+1,by omega⟩,Or.inr rfl,h.symm⟩
  obtain ⟨s,a,b,he,rfl⟩ := shape
  have hC (i : Fin (k+2)) : C s ≠ P s i := by
    intro e
    have hl : (P s i).val < m + 2*k + extra := by
      unfold P
      rw [newPath_value]
      exact path_lt s u v i
    rw [← e] at hl
    unfold C centerIndex at hl
    split at hl <;> simp at hl
  have hab : P s a ≠ P s b := by
    intro e
    have ha := new_path_position (extra := extra) s huv a
    have hb := new_path_position (extra := extra) s huv b
    change newVertex u v (P s a) = _ at ha
    rw [e] at ha
    have h := congrArg Prod.fst (ha.symm.trans hb)
    have h' : (a.val : ℝ) = b.val := by cases s <;> simpa [orient,pathPoint] using h
    have hv : a.val = b.val := by exact_mod_cast h'
    omega
  have calc3 (f : Fin (NewN m k extra) → ℝ) :
      ∑ i, x i * f i = x (C s) * f (C s) + (x (P s a)*f (P s a) + x (P s b)*f (P s b)) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({C s,P s a,P s b} : Finset _)) (by
      intro i _ hi
      rw [show x i = 0 from by_contra fun h => hi (ht' i h),zero_mul])]
    rw [Finset.sum_insert (by simp [hC]), Finset.sum_pair hab]
  have mass : x (C s) + x (P s a) + x (P s b) = 1 := by
    have h := calc3 (fun _ => 1)
    simp only [mul_one, hx1, ← add_assoc] at h
    exact h.symm
  exact ⟨⟨s,a,b,x (C s),x (P s a),x (P s b),hx0 _,hx0 _,hx0 _,mass,he⟩,calc3⟩

private theorem readXY (u v : Fin m) (huv : u ≠ v)
    (x : Fin (NewN m k extra) → ℝ) (p : Rep k)
    (e : ∀ f : Fin (NewN m k extra) → ℝ,
      ∑ i, x i * f i = p.c * f (centerIndex m k extra p.side) +
        outer p (fun s i => f (newPath (extra := extra) s u v i))) :
    moment (newVertex u v) x = (X p, signedY p) := by
  unfold moment
  rw [e, e]
  unfold outer
  simp only [center_position, new_path_position _ huv, topCenter, pathPoint,
    X, signedY, Y, high, orient]
  cases p.side <;> simp <;> constructor <;> ring

private theorem compatible : NewChartData := by
  intro m k extra hk u v huv x hx y hy he
  obtain ⟨p,hp⟩ := encode u v huv x hx
  obtain ⟨q,hq⟩ := encode u v huv y hy
  rw [readXY u v huv x p hp, readXY u v huv y q hq] at he
  have eq (f : Fin (NewN m k extra) → ℝ) : ∑ i, x i * f i = ∑ i, y i * f i := by
    rw [hp,hq]
    apply evaluate_same hk p q (congrArg Prod.fst he) (congrArg Prod.snd he)
      (fun s => f (centerIndex m k extra s)) (fun s i => f (newPath (extra := extra) s u v i))
      (f (cu_n u)) (f (cv_n v))
    · intro s i hi
      cases s <;> simp [newPath,cL_n,cR_n,hi]
    · intro s i hi
      cases s <;> simp [newPath,cL_n,cR_n,hi]
  funext j
  simpa using eq (fun i => if i = j then 1 else 0)

end FanCoordinates

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1.H2 := by
  exact FanCoordinates.compatible
