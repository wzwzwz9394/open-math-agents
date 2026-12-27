import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1
import Mathlib

/-
Step mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H4.R1.H2:
Piecewise-affine homeomorphism between RealSet (newStrip u v) and RealSet (cTin u v)
via the common 2D hexagonal disk D = {(X, Y) | |Y| ≤ 1 ∧ |Y| ≤ X ∧ X ≤ (k + 1) - |Y|}.
-/
-- Credit: @benfavre

open Set Topology
open scoped BigOperators Classical

namespace Mo424953H2

private abbrev OldN (m k extra : ℕ) := (m + 2 * k + extra + k) + 3
private abbrev NewN (m k extra : ℕ) := (m + 2 * k + extra + 5)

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

private abbrev incM (m k' extra : ℕ) :
    Fin ((m + 2 * k' + extra + k')) ↪ Fin ((m + 2 * k' + extra + k') + 3) :=
  Fin.castLEEmb (Nat.le_add_right _ 3)

private abbrev cu₀ {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) :=
  ⟨u.val, by omega⟩
private abbrev cv₀ {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) :=
  ⟨v.val, by omega⟩
private abbrev cL₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (topBdry (extra := extra) u v i)
private abbrev cR₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (botBdry (extra := extra) u v i)
private abbrev cQ₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (polyVert (extra := extra) u v i)

private abbrev cTopA₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') :
    Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cTopB₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') :
    Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotC₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') :
    Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotD₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') :
    Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩}

private def cTinTop {m k' extra : ℕ} (u v : Fin m) :
    Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cTopA₀ (extra := extra) u v)) ∪
  (Finset.univ.image (cTopB₀ (extra := extra) u v))
private def cTinBot {m k' extra : ℕ} (u v : Fin m) :
    Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cBotC₀ (extra := extra) u v)) ∪
  (Finset.univ.image (cBotD₀ (extra := extra) u v))
private def cTin {m k' extra : ℕ} (u v : Fin m) :
    Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  cTinTop (extra := extra) u v ∪ cTinBot (extra := extra) u v

private abbrev cTopC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) :=
  ⟨(m + 2 * k' + extra) + 3, by omega⟩
private abbrev cBotC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) :=
  ⟨(m + 2 * k' + extra) + 4, by omega⟩
private abbrev cu_n {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + 5)) :=
  ⟨u.val, by omega⟩
private abbrev cv_n {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + 5)) :=
  ⟨v.val, by omega⟩
private abbrev cL_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u
  else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v
  else ⟨m + (i.val - 1), by omega⟩
private abbrev cR_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u
  else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v
  else ⟨m + k' + (i.val - 1), by omega⟩

private def cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3)) :
    Fin ((m + 2 * k' + extra + 5)) :=
  if h1 : w.val < (m + 2 * k' + extra) then ⟨w.val, by omega⟩
  else if h2 : (m + 2 * k' + extra + k') ≤ w.val then
    ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩
  else cu_n (k' := k') (extra := extra) u

private def cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5))) :
    Fin ((m + 2 * k' + extra + k') + 3) :=
  if h1 : z.val < (m + 2 * k' + extra) then ⟨z.val, by omega⟩
  else if h2 : z.val < (m + 2 * k' + extra) + 3 then
    ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩
  else cu₀ (k' := k') (extra := extra) u

private def cTtop_n {m k' extra : ℕ} (u v : Fin m) :
    Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private def cTbot_n {m k' extra : ℕ} (u v : Fin m) :
    Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private def RealSet {ι : Type*} [Fintype ι] (F : Finset (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ F, ∀ v, x v ≠ 0 → v ∈ t}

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

-- ============================================================================
-- Helper lemmas for compact RealSet and triple-supported barycentric vectors
-- ============================================================================

private lemma isCompact_realSet {ι : Type*} [Fintype ι] (F : Finset (Finset ι)) :
    IsCompact (RealSet F) := by
  have hcl : IsClosed (RealSet F) := by
    have h : RealSet F = stdSimplex ℝ ι ∩
        ⋃ t ∈ (F : Set (Finset ι)), ⋂ (v : ι) (_ : v ∉ t), {x : ι → ℝ | x v = 0} := by
      ext x
      simp only [RealSet, stdSimplex, mem_ofPred, mem_inter_iff, mem_iUnion, mem_iInter,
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
  have hsub : RealSet F ⊆ stdSimplex ℝ ι := fun x hx => ⟨hx.1, hx.2.1⟩
  exact (isCompact_stdSimplex ℝ ι).of_isClosed_subset hcl hsub

private noncomputable def triVec {N : ℕ} (a b c : Fin N) (α β γ : ℝ) (w : Fin N) : ℝ :=
  if w = a then α else if w = b then β else if w = c then γ else 0

private lemma triVec_eq_fun {N : ℕ} {a b c : Fin N} {α β γ : ℝ} {f : Fin N → ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : f a = α) (hb : f b = β) (hc : f c = γ)
    (hout : ∀ w, f w ≠ 0 → w = a ∨ w = b ∨ w = c) :
    triVec a b c α β γ = f := by
  funext w
  unfold triVec
  by_cases h1 : w = a
  · subst h1; simp [ha]
  by_cases h2 : w = b
  · subst h2; simp [h1, hb]
  by_cases h3 : w = c
  · subst h3; simp [h1, h2, hc]
  simp only [h1, h2, h3, ↓reduceIte]
  symm; by_contra hne
  rcases hout w hne with rfl | rfl | rfl <;> contradiction

private lemma triVec_nonneg {N : ℕ} {a b c : Fin N} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (w : Fin N) :
    0 ≤ triVec a b c α β γ w := by
  unfold triVec
  split_ifs <;> linarith

private lemma triVec_support {N : ℕ} {a b c : Fin N} {α β γ : ℝ} (w : Fin N)
    (hw : triVec a b c α β γ w ≠ 0) : w ∈ ({a, b, c} : Finset (Fin N)) := by
  unfold triVec at hw
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases ha : w = a
  · exact Or.inl ha
  by_cases hb : w = b
  · exact Or.inr (Or.inl hb)
  by_cases hc : w = c
  · exact Or.inr (Or.inr hc)
  simp [ha, hb, hc] at hw

private lemma sum_of_support_triple {N : ℕ} {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x g : Fin N → ℝ)
    (hsup : ∀ w, x w ≠ 0 → w ∈ ({a, b, c} : Finset (Fin N))) :
    ∑ w, x w * g w = x a * g a + x b * g b + x c * g c := by
  have hsub : ∑ w, x w * g w = ∑ w ∈ ({a, b, c} : Finset (Fin N)), x w * g w := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    have hx : x w = 0 := by by_contra h; exact hw (hsup w h)
    simp [hx]
  rw [hsub, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  ring

private lemma sum_eq_triple {N : ℕ} {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin N → ℝ)
    (hsup : ∀ w, x w ≠ 0 → w ∈ ({a, b, c} : Finset (Fin N))) :
    ∑ w, x w = x a + x b + x c := by
  simpa using sum_of_support_triple hab hac hbc x (fun _ => 1) hsup

private lemma triVec_apply_a {N : ℕ} (a b c : Fin N) (α β γ : ℝ) :
    triVec a b c α β γ a = α := by simp [triVec]

private lemma triVec_apply_b {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (α β γ : ℝ) :
    triVec a b c α β γ b = β := by simp [triVec, hab.symm]

private lemma triVec_apply_c {N : ℕ} {a b c : Fin N} (hac : a ≠ c) (hbc : b ≠ c) (α β γ : ℝ) :
    triVec a b c α β γ c = γ := by simp [triVec, hac.symm, hbc.symm]

private lemma triVec_sum {N : ℕ} {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (α β γ : ℝ) :
    ∑ w, triVec a b c α β γ w = α + β + γ := by
  rw [sum_eq_triple hab hac hbc _ triVec_support,
    triVec_apply_a, triVec_apply_b hab, triVec_apply_c hac hbc]

private lemma triVec_weighted_sum {N : ℕ} {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (α β γ : ℝ) (g : Fin N → ℝ) :
    ∑ w, triVec a b c α β γ w * g w = α * g a + β * g b + γ * g c := by
  rw [sum_of_support_triple hab hac hbc _ g triVec_support,
    triVec_apply_a, triVec_apply_b hab, triVec_apply_c hac hbc]

-- ============================================================================
-- Common 2D hexagonal disk and vertex embeddings
-- ============================================================================

private def Disk (k : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.2| ≤ 1 ∧ |p.2| ≤ p.1 ∧ p.1 ≤ ((k + 1 : ℕ) : ℝ) - |p.2|}

private noncomputable def posOld {m k extra : ℕ} (u v : Fin m)
    (w : Fin (OldN m k extra)) : ℝ × ℝ :=
  if w.val = u.val then (0, 0)
  else if w.val = v.val then (((k + 1 : ℕ) : ℝ), 0)
  else if m ≤ w.val ∧ w.val < m + k then ((((w.val - m) + 1 : ℕ) : ℝ), 1)
  else if m + k ≤ w.val ∧ w.val < m + 2 * k then ((((w.val - (m + k)) + 1 : ℕ) : ℝ), -1)
  else if m + 2 * k + extra ≤ w.val ∧ w.val < m + 2 * k + extra + k then
    ((((w.val - (m + 2 * k + extra)) + 1 : ℕ) : ℝ), 0)
  else (0, 0)

private noncomputable def posNew {m k extra : ℕ} (u v : Fin m)
    (z : Fin (NewN m k extra)) : ℝ × ℝ :=
  if z.val = u.val then (0, 0)
  else if z.val = v.val then (((k + 1 : ℕ) : ℝ), 0)
  else if m ≤ z.val ∧ z.val < m + k then ((((z.val - m) + 1 : ℕ) : ℝ), 1)
  else if m + k ≤ z.val ∧ z.val < m + 2 * k then ((((z.val - (m + k)) + 1 : ℕ) : ℝ), -1)
  else if z.val = m + 2 * k + extra + 3 then ((((k + 1 : ℕ) : ℝ) / 2), (1 : ℝ) / 2)
  else if z.val = m + 2 * k + extra + 4 then ((((k + 1 : ℕ) : ℝ) / 2), -(1 : ℝ) / 2)
  else (0, 0)

private noncomputable def phiOld {m k extra : ℕ} (u v : Fin m)
    (y : Fin (OldN m k extra) → ℝ) : ℝ × ℝ :=
  (∑ w, y w * (posOld (k := k) (extra := extra) u v w).1,
   ∑ w, y w * (posOld (k := k) (extra := extra) u v w).2)

private noncomputable def phiNew {m k extra : ℕ} (u v : Fin m)
    (x : Fin (NewN m k extra) → ℝ) : ℝ × ℝ :=
  (∑ z, x z * (posNew (k := k) (extra := extra) u v z).1,
   ∑ z, x z * (posNew (k := k) (extra := extra) u v z).2)

-- Basic coordinate evaluations for posOld and posNew

private lemma posOld_cQ {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) (i : Fin (k + 2)) :
    posOld (k := k) (extra := extra) u v (cQ₀ (extra := extra) u v i) = ((i.val : ℝ), 0) := by
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have hi : i.val < k + 2 := i.isLt
  by_cases h0 : i.val = 0
  · simp [cQ₀, polyVert, h0, posOld]
  · by_cases hk : i.val = k + 1
    · simp [cQ₀, polyVert, hk, posOld, huv'.symm]
    · have hval : (cQ₀ (k' := k) (extra := extra) u v i).val = m + 2 * k + extra + (i.val - 1) := by
        simp [cQ₀, polyVert, h0, hk]
      unfold posOld
      rw [hval]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      have heq : (m + 2 * k + extra + (i.val - 1) - (m + 2 * k + extra) + 1) = i.val := by omega
      rw [heq]

private lemma posOld_cL {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) (i : Fin (k + 2)) :
    posOld (k := k) (extra := extra) u v (cL₀ (extra := extra) u v i) =
      ((i.val : ℝ), if i.val = 0 ∨ i.val = k + 1 then 0 else 1) := by
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have hi : i.val < k + 2 := i.isLt
  by_cases h0 : i.val = 0
  · simp [cL₀, topBdry, h0, posOld]
  · by_cases hk : i.val = k + 1
    · simp [cL₀, topBdry, hk, posOld, huv'.symm]
    · have hval : (cL₀ (k' := k) (extra := extra) u v i).val = m + (i.val - 1) := by
        simp [cL₀, topBdry, h0, hk]
      unfold posOld
      rw [hval]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have heq : (m + (i.val - 1) - m + 1) = i.val := by omega
      rw [heq, if_neg (by omega)]

private lemma posOld_cR {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) (i : Fin (k + 2)) :
    posOld (k := k) (extra := extra) u v (cR₀ (extra := extra) u v i) =
      ((i.val : ℝ), if i.val = 0 ∨ i.val = k + 1 then 0 else -1) := by
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have hi : i.val < k + 2 := i.isLt
  by_cases h0 : i.val = 0
  · simp [cR₀, botBdry, h0, posOld]
  · by_cases hk : i.val = k + 1
    · simp [cR₀, botBdry, hk, posOld, huv'.symm]
    · have hval : (cR₀ (k' := k) (extra := extra) u v i).val = m + k + (i.val - 1) := by
        simp [cR₀, botBdry, h0, hk]
      unfold posOld
      rw [hval]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have heq : (m + k + (i.val - 1) - (m + k) + 1) = i.val := by omega
      rw [heq, if_neg (by omega)]

private lemma posNew_cu {m k extra : ℕ} (u v : Fin m) :
    posNew (k := k) (extra := extra) u v (cu_n (k' := k) (extra := extra) u) = (0, 0) := by
  simp [posNew]

private lemma posNew_cv {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    posNew (k := k) (extra := extra) u v (cv_n (k' := k) (extra := extra) v) =
      (((k + 1 : ℕ) : ℝ), 0) := by
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  simp [posNew, huv'.symm]

private lemma posNew_cTopC {m k extra : ℕ} (u v : Fin m) :
    posNew (k := k) (extra := extra) u v (cTopC m k extra) =
      ((((k + 1 : ℕ) : ℝ) / 2), (1 : ℝ) / 2) := by
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  dsimp only [posNew, cTopC]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

private lemma posNew_cBotC {m k extra : ℕ} (u v : Fin m) :
    posNew (k := k) (extra := extra) u v (cBotC m k extra) =
      ((((k + 1 : ℕ) : ℝ) / 2), -(1 : ℝ) / 2) := by
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  dsimp only [posNew, cBotC]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl]

private lemma posNew_cL {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) (i : Fin (k + 2)) :
    posNew (k := k) (extra := extra) u v (cL_n (extra := extra) u v i) =
      ((i.val : ℝ), if i.val = 0 ∨ i.val = k + 1 then 0 else 1) := by
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have hi : i.val < k + 2 := i.isLt
  by_cases h0 : i.val = 0
  · simp [cL_n, h0, posNew, cu_n]
  · by_cases hk : i.val = k + 1
    · simp [cL_n, hk, posNew, cv_n, huv'.symm]
    · have hval : (cL_n (k' := k) (extra := extra) u v i).val = m + (i.val - 1) := by
        simp [cL_n, h0, hk]
      unfold posNew
      rw [hval, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have heq : (m + (i.val - 1) - m + 1) = i.val := by omega
      rw [heq, if_neg (by omega)]

private lemma posNew_cR {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) (i : Fin (k + 2)) :
    posNew (k := k) (extra := extra) u v (cR_n (extra := extra) u v i) =
      ((i.val : ℝ), if i.val = 0 ∨ i.val = k + 1 then 0 else -1) := by
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have hi : i.val < k + 2 := i.isLt
  by_cases h0 : i.val = 0
  · simp [cR_n, h0, posNew, cu_n]
  · by_cases hk : i.val = k + 1
    · simp [cR_n, hk, posNew, cv_n, huv'.symm]
    · have hval : (cR_n (k' := k) (extra := extra) u v i).val = m + k + (i.val - 1) := by
        simp [cR_n, h0, hk]
      unfold posNew
      rw [hval, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have heq : (m + k + (i.val - 1) - (m + k) + 1) = i.val := by omega
      rw [heq, if_neg (by omega)]

-- Vertex distinctness lemmas

private lemma cQ₀_ne_of_ne {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {i j : Fin (k + 2)} (hij : i ≠ j) :
    cQ₀ (extra := extra) u v i ≠ cQ₀ (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun w => (posOld (k := k) (extra := extra) u v w).1) heq
  rw [posOld_cQ huv i, posOld_cQ huv j] at hpos
  exact hij (Fin.ext (Nat.cast_injective hpos))

private lemma cL₀_ne_of_ne {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {i j : Fin (k + 2)} (hij : i ≠ j) :
    cL₀ (extra := extra) u v i ≠ cL₀ (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun w => (posOld (k := k) (extra := extra) u v w).1) heq
  rw [posOld_cL huv i, posOld_cL huv j] at hpos
  exact hij (Fin.ext (Nat.cast_injective hpos))

private lemma cR₀_ne_of_ne {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {i j : Fin (k + 2)} (hij : i ≠ j) :
    cR₀ (extra := extra) u v i ≠ cR₀ (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun w => (posOld (k := k) (extra := extra) u v w).1) heq
  rw [posOld_cR huv i, posOld_cR huv j] at hpos
  exact hij (Fin.ext (Nat.cast_injective hpos))

private lemma cQ₀_ne_cL₀ {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    (i j : Fin (k + 2)) (hj1 : j.val ≠ 0) (hj2 : j.val ≠ k + 1) :
    cQ₀ (extra := extra) u v i ≠ cL₀ (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun w => (posOld (k := k) (extra := extra) u v w).2) heq
  rw [posOld_cQ huv i, posOld_cL huv j, if_neg (by omega)] at hpos
  norm_num at hpos

private lemma cQ₀_ne_cR₀ {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    (i j : Fin (k + 2)) (hj1 : j.val ≠ 0) (hj2 : j.val ≠ k + 1) :
    cQ₀ (extra := extra) u v i ≠ cR₀ (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun w => (posOld (k := k) (extra := extra) u v w).2) heq
  rw [posOld_cQ huv i, posOld_cR huv j, if_neg (by omega)] at hpos
  norm_num at hpos

private lemma cQ₀_ne_cL₀_of_ne {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {i j : Fin (k + 2)} (hij : i.val ≠ j.val) :
    cQ₀ (extra := extra) u v i ≠ cL₀ (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun w => (posOld (k := k) (extra := extra) u v w).1) heq
  rw [posOld_cQ huv i, posOld_cL huv j] at hpos
  exact hij (Nat.cast_injective hpos)

private lemma cQ₀_ne_cR₀_of_ne {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {i j : Fin (k + 2)} (hij : i.val ≠ j.val) :
    cQ₀ (extra := extra) u v i ≠ cR₀ (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun w => (posOld (k := k) (extra := extra) u v w).1) heq
  rw [posOld_cQ huv i, posOld_cR huv j] at hpos
  exact hij (Nat.cast_injective hpos)

private lemma cTopC_ne_cL_n {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) (i : Fin (k + 2)) :
    cTopC m k extra ≠ cL_n (extra := extra) u v i := by
  intro heq
  have hpos := congrArg (fun z => (posNew (k := k) (extra := extra) u v z).2) heq
  rw [posNew_cTopC u v, posNew_cL huv i] at hpos
  split_ifs at hpos <;> norm_num at hpos

private lemma cBotC_ne_cR_n {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v) (i : Fin (k + 2)) :
    cBotC m k extra ≠ cR_n (extra := extra) u v i := by
  intro heq
  have hpos := congrArg (fun z => (posNew (k := k) (extra := extra) u v z).2) heq
  rw [posNew_cBotC u v, posNew_cR huv i] at hpos
  split_ifs at hpos <;> norm_num at hpos

private lemma cL_n_ne_of_ne {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {i j : Fin (k + 2)} (hij : i ≠ j) :
    cL_n (extra := extra) u v i ≠ cL_n (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun z => (posNew (k := k) (extra := extra) u v z).1) heq
  rw [posNew_cL huv i, posNew_cL huv j] at hpos
  exact hij (Fin.ext (Nat.cast_injective hpos))

private lemma cR_n_ne_of_ne {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {i j : Fin (k + 2)} (hij : i ≠ j) :
    cR_n (extra := extra) u v i ≠ cR_n (extra := extra) u v j := by
  intro heq
  have hpos := congrArg (fun z => (posNew (k := k) (extra := extra) u v z).1) heq
  rw [posNew_cR huv i, posNew_cR huv j] at hpos
  exact hij (Fin.ext (Nat.cast_injective hpos))

-- ============================================================================
-- Part 1: Bijection phiOld : RealSet (cTin u v) ≃ Disk k
-- ============================================================================

private lemma posOld_mem_disk {m k extra : ℕ} (u v : Fin m) (w : Fin (OldN m k extra)) :
    posOld (k := k) (extra := extra) u v w ∈ Disk k := by
  unfold posOld Disk
  split_ifs with h1 h2 h3 h4 h5
  · simp; positivity
  · simp; positivity
  · dsimp; norm_num
    have : (w.val - m + 1 : ℕ) ≤ k := by omega
    have hr : ((w.val - m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    push_cast at hr ⊢; linarith
  · dsimp; norm_num
    have : (w.val - (m + k) + 1 : ℕ) ≤ k := by omega
    have hr : ((w.val - (m + k) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    push_cast at hr ⊢; linarith
  · dsimp; norm_num
    have : (w.val - (m + 2 * k + extra) + 1 : ℕ) ≤ k + 1 := by omega
    have hr : ((w.val - (m + 2 * k + extra) + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hr ⊢
    exact ⟨by positivity, by linarith⟩
  · simp; positivity

private lemma phiOld_mem_disk {m k extra : ℕ} (_hk : 1 ≤ k) {u v : Fin m} (_huv : u ≠ v)
    {y : Fin (OldN m k extra) → ℝ} (hy : y ∈ RealSet (cTin (k' := k) (extra := extra) u v)) :
    phiOld (k := k) (extra := extra) u v y ∈ Disk k := by
  obtain ⟨h0, hsum, _, _, _⟩ := hy
  have hvert (w : Fin (OldN m k extra)) := posOld_mem_disk (k := k) (extra := extra) u v w
  have h1 (w : Fin (OldN m k extra)) :
      y w * |((posOld (k := k) (extra := extra) u v w).2)| ≤ y w := by
    nlinarith [(hvert w).1, h0 w]
  have h2 (w : Fin (OldN m k extra)) :
      y w * |((posOld (k := k) (extra := extra) u v w).2)| ≤
      y w * (posOld (k := k) (extra := extra) u v w).1 :=
    mul_le_mul_of_nonneg_left (hvert w).2.1 (h0 w)
  have h3 (w : Fin (OldN m k extra)) :
      y w * (posOld (k := k) (extra := extra) u v w).1 +
      y w * |((posOld (k := k) (extra := extra) u v w).2)| ≤ y w * ((k + 1 : ℕ) : ℝ) := by
    nlinarith [(hvert w).2.2, h0 w]
  have habs : |(phiOld (k := k) (extra := extra) u v y).2| ≤
      ∑ w, y w * |(posOld (k := k) (extra := extra) u v w).2| := by
    calc |(phiOld (k := k) (extra := extra) u v y).2|
        = |∑ w, y w * (posOld (k := k) (extra := extra) u v w).2| := rfl
      _ ≤ ∑ w, |y w * (posOld (k := k) (extra := extra) u v w).2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w, y w * |(posOld (k := k) (extra := extra) u v w).2| :=
          Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (h0 w)]
  have hs1 : ∑ w, y w * |(posOld (k := k) (extra := extra) u v w).2| ≤ 1 := by
    calc _ ≤ ∑ w, y w := Finset.sum_le_sum fun w _ => h1 w
      _ = 1 := hsum
  have hs2 : ∑ w, y w * |(posOld (k := k) (extra := extra) u v w).2| ≤
      (phiOld (k := k) (extra := extra) u v y).1 := Finset.sum_le_sum fun w _ => h2 w
  have hs3 : (phiOld (k := k) (extra := extra) u v y).1 +
      ∑ w, y w * |(posOld (k := k) (extra := extra) u v w).2| ≤ ((k + 1 : ℕ) : ℝ) := by
    calc _ = ∑ w, (y w * (posOld (k := k) (extra := extra) u v w).1 +
              y w * |(posOld (k := k) (extra := extra) u v w).2|) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ w, y w * ((k + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun w _ => h3 w
      _ = (∑ w, y w) * ((k + 1 : ℕ) : ℝ) := by rw [Finset.sum_mul]
      _ = ((k + 1 : ℕ) : ℝ) := by rw [hsum, one_mul]
  exact ⟨habs.trans hs1, habs.trans hs2, by linarith⟩

-- Explicit inverse psiOld : ℝ × ℝ → (Fin (OldN m k extra) → ℝ)
private noncomputable def psiOldAt {m k extra : ℕ} (hk : 1 ≤ k) (u v : Fin m)
    (top : Bool) (j : ℕ) (X Y : ℝ) : Fin (OldN m k extra) → ℝ :=
  if h0 : j = 0 then
    triVec (cQ₀ (extra := extra) u v ⟨0, by omega⟩)
      (cQ₀ (extra := extra) u v ⟨1, by omega⟩)
      (if top then cL₀ (extra := extra) u v ⟨1, by omega⟩ else cR₀ (extra := extra) u v ⟨1, by omega⟩)
      (1 - X) (X - Y) Y
  else if hjk : j < k then
    if X ≤ (j : ℝ) + Y then
      triVec (cQ₀ (extra := extra) u v ⟨j, by omega⟩)
        (if top then cL₀ (extra := extra) u v ⟨j + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨j + 1, by omega⟩)
        (if top then cL₀ (extra := extra) u v ⟨j, by omega⟩ else cR₀ (extra := extra) u v ⟨j, by omega⟩)
        (1 - Y) (X - (j : ℝ)) ((j : ℝ) + Y - X)
    else
      triVec (cQ₀ (extra := extra) u v ⟨j, by omega⟩)
        (cQ₀ (extra := extra) u v ⟨j + 1, by omega⟩)
        (if top then cL₀ (extra := extra) u v ⟨j + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨j + 1, by omega⟩)
        ((j : ℝ) + 1 - X) (X - (j : ℝ) - Y) Y
  else
    triVec (cQ₀ (extra := extra) u v ⟨k, by omega⟩)
      (if top then cL₀ (extra := extra) u v ⟨k + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨k + 1, by omega⟩)
      (if top then cL₀ (extra := extra) u v ⟨k, by omega⟩ else cR₀ (extra := extra) u v ⟨k, by omega⟩)
      ((k : ℝ) + 1 - X - Y) (X - (k : ℝ)) Y

private noncomputable def psiOldAux {m k extra : ℕ} (hk : 1 ≤ k) (u v : Fin m)
    (top : Bool) (X Y : ℝ) : Fin (OldN m k extra) → ℝ :=
  psiOldAt (extra := extra) hk u v top (min k ⌊X⌋₊) X Y

private noncomputable def psiOld {m k extra : ℕ} (hk : 1 ≤ k) (u v : Fin m)
    (p : ℝ × ℝ) : Fin (OldN m k extra) → ℝ :=
  if 0 ≤ p.2 then psiOldAux (extra := extra) hk u v true p.1 p.2
  else psiOldAux (extra := extra) hk u v false p.1 (-p.2)

private lemma psiOldAux_mem_and_phi {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    (top : Bool) {X Y : ℝ} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hXlo : Y ≤ X)
    (hXhi : X ≤ ((k + 1 : ℕ) : ℝ) - Y) :
    psiOldAux (extra := extra) hk u v top X Y ∈ RealSet (cTin (k' := k) (extra := extra) u v) ∧
    phiOld (k := k) (extra := extra) u v (psiOldAux (extra := extra) hk u v top X Y) =
      (X, if top then Y else -Y) := by
  set j : ℕ := min k ⌊X⌋₊
  have hX0 : 0 ≤ X := hY0.trans hXlo
  have hj_le : (j : ℝ) ≤ X := by
    have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
    have hmin : (j : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right k ⌊X⌋₊
    exact hmin.trans hfl
  have hmemA : ∀ (i : Fin k),
      ({cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
        cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
        if top then cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩
        else cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _) ∈
      cTin (k' := k) (extra := extra) u v := by
    intro i
    cases top
    · simp only [Bool.false_eq_true, ↓reduceIte, cTin, cTinBot, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      right; left; exact ⟨i, by ext w; simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · simp only [↓reduceIte, cTin, cTinTop, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      left; left; exact ⟨i, rfl⟩
  have hmemB : ∀ (i : Fin k),
      ({cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
        if top then cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩
        else cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
        if top then cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩
        else cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _) ∈
      cTin (k' := k) (extra := extra) u v := by
    intro i
    cases top
    · simp only [Bool.false_eq_true, ↓reduceIte, cTin, cTinBot, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      right; right; exact ⟨i, by ext w; simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · simp only [↓reduceIte, cTin, cTinTop, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      left; right; exact ⟨i, rfl⟩
  unfold psiOldAux psiOldAt
  change (if h0 : j = 0 then _ else _) ∈ _ ∧ _
  by_cases h0 : j = 0
  · rw [dif_pos h0]
    have hfl0 : ⌊X⌋₊ = 0 := by omega
    have hXlt1 : X < 1 := by
      have := Nat.lt_floor_add_one X
      rw [hfl0] at this
      simpa using this
    have hab : cQ₀ (k' := k) (extra := extra) u v ⟨0, by omega⟩ ≠ cQ₀ (extra := extra) u v ⟨1, by omega⟩ :=
      cQ₀_ne_of_ne huv (by intro h; simp at h)
    have hac : cQ₀ (k' := k) (extra := extra) u v ⟨0, by omega⟩ ≠
        (if top then cL₀ (extra := extra) u v ⟨1, by omega⟩ else cR₀ (extra := extra) u v ⟨1, by omega⟩) := by
      cases top
      · exact cQ₀_ne_cR₀_of_ne huv (by simp)
      · exact cQ₀_ne_cL₀_of_ne huv (by simp)
    have hbc : cQ₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩ ≠
        (if top then cL₀ (extra := extra) u v ⟨1, by omega⟩ else cR₀ (extra := extra) u v ⟨1, by omega⟩) := by
      cases top
      · exact cQ₀_ne_cR₀ huv _ _ (by simp) (by change 1 ≠ k + 1; omega)
      · exact cQ₀_ne_cL₀ huv _ _ (by simp) (by change 1 ≠ k + 1; omega)
    refine ⟨⟨triVec_nonneg (by linarith) (by linarith) hY0, ?_, _, hmemA ⟨0, by omega⟩, triVec_support⟩, ?_⟩
    · rw [triVec_sum hab hac hbc]; ring
    · unfold phiOld
      rw [triVec_weighted_sum hab hac hbc, triVec_weighted_sum hab hac hbc]
      cases top
      · simp only [Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cR huv, show ¬((1 : ℕ) = 0 ∨ 1 = k + 1) by omega]
        ext <;> dsimp <;> push_cast <;> ring
      · simp only [↓reduceIte, posOld_cQ huv, posOld_cL huv, show ¬((1 : ℕ) = 0 ∨ 1 = k + 1) by omega]
        ext <;> dsimp <;> push_cast <;> ring
  · rw [dif_neg h0]
    by_cases hjk : j < k
    · rw [dif_pos hjk]
      by_cases hdiag : X ≤ (j : ℝ) + Y
      · rw [if_pos hdiag]
        have hfl : ⌊X⌋₊ = j := by omega
        have hXlt : X < (j : ℝ) + 1 := by simpa [hfl] using Nat.lt_floor_add_one X
        have hab : cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ ≠
            (if top then cL₀ (extra := extra) u v ⟨j + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨j + 1, by omega⟩) := by
          cases top
          · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
          · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
        have hac : cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ ≠
            (if top then cL₀ (extra := extra) u v ⟨j, by omega⟩ else cR₀ (extra := extra) u v ⟨j, by omega⟩) := by
          cases top
          · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
        have hbc : (if top then cL₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨j + 1, by omega⟩) ≠
            (if top then cL₀ (extra := extra) u v ⟨j, by omega⟩ else cR₀ (extra := extra) u v ⟨j, by omega⟩) := by
          cases top
          · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        have hface : ({cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩,
            if top then cL₀ (extra := extra) u v ⟨j + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨j + 1, by omega⟩,
            if top then cL₀ (extra := extra) u v ⟨j, by omega⟩ else cR₀ (extra := extra) u v ⟨j, by omega⟩} : Finset _) ∈
            cTin (k' := k) (extra := extra) u v := by
          have hm := hmemB ⟨j - 1, by omega⟩
          have h1 : j - 1 + 1 = j := by omega
          have h2 : j - 1 + 2 = j + 1 := by omega
          simpa only [h1, h2] using hm
        refine ⟨⟨triVec_nonneg (by linarith) (by linarith) (by linarith), ?_, _, hface, triVec_support⟩, ?_⟩
        · rw [triVec_sum hab hac hbc]; ring
        · unfold phiOld
          rw [triVec_weighted_sum hab hac hbc, triVec_weighted_sum hab hac hbc]
          cases top
          · simp only [Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cR huv,
              show ¬(j + 1 = 0 ∨ j + 1 = k + 1) by omega, show ¬(j = 0 ∨ j = k + 1) by omega]
            ext <;> dsimp only [j] <;> push_cast <;> ring
          · simp only [↓reduceIte, posOld_cQ huv, posOld_cL huv,
              show ¬(j + 1 = 0 ∨ j + 1 = k + 1) by omega, show ¬(j = 0 ∨ j = k + 1) by omega]
            ext <;> dsimp only [j] <;> push_cast <;> ring
      · rw [if_neg hdiag]
        have hfl : ⌊X⌋₊ = j := by omega
        have hXlt : X < (j : ℝ) + 1 := by simpa [hfl] using Nat.lt_floor_add_one X
        have hab : cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ ≠
            cQ₀ (extra := extra) u v ⟨j + 1, by omega⟩ :=
          cQ₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        have hac : cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩ ≠
            (if top then cL₀ (extra := extra) u v ⟨j + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨j + 1, by omega⟩) := by
          cases top
          · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
          · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
        have hbc : cQ₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩ ≠
            (if top then cL₀ (extra := extra) u v ⟨j + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨j + 1, by omega⟩) := by
          cases top
          · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
        refine ⟨⟨triVec_nonneg (by linarith) (by linarith) hY0, ?_, _, hmemA ⟨j, hjk⟩, triVec_support⟩, ?_⟩
        · rw [triVec_sum hab hac hbc]; ring
        · unfold phiOld
          rw [triVec_weighted_sum hab hac hbc, triVec_weighted_sum hab hac hbc]
          cases top
          · simp only [Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cR huv,
              show ¬(j + 1 = 0 ∨ j + 1 = k + 1) by omega]
            ext <;> dsimp only [j] <;> push_cast <;> ring
          · simp only [↓reduceIte, posOld_cQ huv, posOld_cL huv,
              show ¬(j + 1 = 0 ∨ j + 1 = k + 1) by omega]
            ext <;> dsimp only [j] <;> push_cast <;> ring
    · rw [dif_neg hjk]
      have hjk_eq : j = k := by omega
      have hXk : (k : ℝ) ≤ X := hjk_eq ▸ hj_le
      have hab : cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩ ≠
          (if top then cL₀ (extra := extra) u v ⟨k + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨k + 1, by omega⟩) := by
        cases top
        · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
        · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
      have hac : cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩ ≠
          (if top then cL₀ (extra := extra) u v ⟨k, by omega⟩ else cR₀ (extra := extra) u v ⟨k, by omega⟩) := by
        cases top
        · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
        · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
      have hbc : (if top then cL₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨k + 1, by omega⟩) ≠
          (if top then cL₀ (extra := extra) u v ⟨k, by omega⟩ else cR₀ (extra := extra) u v ⟨k, by omega⟩) := by
        cases top
        · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
      have hface : ({cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩,
          if top then cL₀ (extra := extra) u v ⟨k + 1, by omega⟩ else cR₀ (extra := extra) u v ⟨k + 1, by omega⟩,
          if top then cL₀ (extra := extra) u v ⟨k, by omega⟩ else cR₀ (extra := extra) u v ⟨k, by omega⟩} : Finset _) ∈
          cTin (k' := k) (extra := extra) u v := by
        have hm := hmemB ⟨k - 1, by omega⟩
        have h1 : k - 1 + 1 = k := by omega
        have h2 : k - 1 + 2 = k + 1 := by omega
        simpa only [h1, h2] using hm
      refine ⟨⟨triVec_nonneg (by push_cast at hXhi; linarith) (by linarith) hY0, ?_, _, hface, triVec_support⟩, ?_⟩
      · rw [triVec_sum hab hac hbc]; ring
      · unfold phiOld
        rw [triVec_weighted_sum hab hac hbc, triVec_weighted_sum hab hac hbc]
        cases top
        · simp only [Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cR huv,
            show ¬(k = 0 ∨ k = k + 1) by omega]
          ext <;> dsimp <;> push_cast <;> ring
        · simp only [↓reduceIte, posOld_cQ huv, posOld_cL huv,
            show ¬(k = 0 ∨ k = k + 1) by omega]
          ext <;> dsimp <;> push_cast <;> ring

private lemma psiOld_mem_and_phi {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {p : ℝ × ℝ} (hp : p ∈ Disk k) :
    psiOld (extra := extra) hk u v p ∈ RealSet (cTin (k' := k) (extra := extra) u v) ∧
    phiOld (k := k) (extra := extra) u v (psiOld (extra := extra) hk u v p) = p := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  unfold psiOld
  split_ifs with hy
  · rw [abs_of_nonneg hy] at hp1 hp2 hp3
    simpa using psiOldAux_mem_and_phi hk huv true hy hp1 hp2 hp3
  · push Not at hy
    rw [abs_of_neg hy] at hp1 hp2 hp3
    have h := psiOldAux_mem_and_phi (extra := extra) hk huv false (by linarith) hp1 hp2 hp3
    simpa using h

-- Left inverse: psiOld (phiOld y) = y for every y ∈ RealSet (cTin u v)
-- Helper: if y is supported on {a, b, c} with distinct a, b, c, then y = triVec a b c (y a) (y b) (y c)
private lemma eq_triVec_of_support {N : ℕ} {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x : Fin N → ℝ}
    (hsup : ∀ w, x w ≠ 0 → w ∈ ({a, b, c} : Finset (Fin N))) :
    x = triVec a b c (x a) (x b) (x c) := by
  funext w
  unfold triVec
  by_cases ha : w = a
  · subst ha; simp
  by_cases hb : w = b
  · subst hb; simp [hab.symm]
  by_cases hc : w = c
  · subst hc; simp [hac.symm, hbc.symm]
  simp only [ha, hb, hc, ↓reduceIte]
  by_contra h
  have := hsup w h
  simp [ha, hb, hc] at this

-- Helper: floor of X when (j : ℝ) ≤ X < (j : ℝ) + 1
private lemma nat_floor_eq_of_bounds {X : ℝ} {j : ℕ} (h1 : (j : ℝ) ≤ X) (h2 : X < (j : ℝ) + 1) :
    ⌊X⌋₊ = j :=
  Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) h1) |>.mpr ⟨h1, h2⟩

private lemma cL₀_eq_cQ₀_last {m k extra : ℕ} (u v : Fin m) :
    cL₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩ =
      cQ₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩ := by
  simp [cL₀, cQ₀, topBdry, polyVert]

private lemma cR₀_eq_cQ₀_last {m k extra : ℕ} (u v : Fin m) :
    cR₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩ =
      cQ₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩ := by
  simp [cR₀, cQ₀, botBdry, polyVert]

private lemma psiOld_phiOld {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {y : Fin (OldN m k extra) → ℝ} (hy : y ∈ RealSet (cTin (k' := k) (extra := extra) u v)) :
    psiOld (extra := extra) hk u v (phiOld (k := k) (extra := extra) u v y) = y := by
  obtain ⟨h0, hsum, f, hf, hsup⟩ := hy
  -- Helper for showing psiOldAux on a top/bot A-type or B-type triangle recovers y
  have hA_recover : ∀ (top : Bool) (i : Fin k),
      (∀ w, y w ≠ 0 → w ∈ ({cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
        cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
        if top then cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩
        else cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)) →
      psiOld (extra := extra) hk u v (phiOld (k := k) (extra := extra) u v y) = y := by
    intro top i hsupA
    have hi : i.val < k := i.isLt
    set a := cQ₀ (k' := k) (extra := extra) u v ⟨i.val, by omega⟩
    set b := cQ₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
    set c := if top then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
      else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
    have hab : a ≠ b := cQ₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
    have hac : a ≠ c := by
      cases top
      · exact cQ₀_ne_cR₀_of_ne huv (by simp)
      · exact cQ₀_ne_cL₀_of_ne huv (by simp)
    have hbc : b ≠ c := by
      cases top
      · exact cQ₀_ne_cR₀ huv _ _ (by simp) (by dsimp; omega)
      · exact cQ₀_ne_cL₀ huv _ _ (by simp) (by dsimp; omega)
    have hsum3 : y a + y b + y c = 1 := by rw [← sum_eq_triple hab hac hbc y hsupA, hsum]
    have hsupA' : ∀ w, y w ≠ 0 → w = a ∨ w = b ∨ w = c := fun w hw => by
      have := hsupA w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    have hX : (phiOld (k := k) (extra := extra) u v y).1 = (i.val : ℝ) + y b + y c := by
      unfold phiOld; dsimp only
      rw [sum_of_support_triple hab hac hbc y _ hsupA]
      cases top <;>
        (dsimp only [a, b, c] at hsum3 ⊢;
         simp only [Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cL huv, posOld_cR huv] at hsum3 ⊢;
         push_cast; nlinarith)
    have hY : (phiOld (k := k) (extra := extra) u v y).2 = if top then y c else -y c := by
      unfold phiOld; dsimp only
      rw [sum_of_support_triple hab hac hbc y _ hsupA]
      cases top <;> simp only [a, b, c, Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cL huv, posOld_cR huv,
        show ¬(i.val + 1 = 0 ∨ i.val + 1 = k + 1) by omega] <;> ring
    have hy0 : 0 ≤ y a := h0 a
    have hy1 : 0 ≤ y b := h0 b
    have hy2 : 0 ≤ y c := h0 c
    -- Case split on whether y c = 0 (so Y = 0) or y c > 0
    have hbranch : psiOld (extra := extra) hk u v (phiOld (k := k) (extra := extra) u v y) =
        psiOldAux (extra := extra) hk u v (if y c = 0 then true else top) ((i.val : ℝ) + y b + y c) (y c) := by
      unfold psiOld
      rw [hX, hY]
      by_cases hyc : y c = 0
      · simp [hyc]
      · have hyc_pos : 0 < y c := lt_of_le_of_ne hy2 (Ne.symm hyc)
        cases top <;> simp only [Bool.false_eq_true, hyc, ↓reduceIte, hyc_pos.le, show ¬(0 ≤ -y c) by linarith, neg_neg]
    rw [hbranch]
    set t' : Bool := if y c = 0 then true else top
    set X := (i.val : ℝ) + y b + y c
    set Y := y c
    -- Compare X with i.val + 1: either y a > 0 (so X < i + 1 and ⌊X⌋₊ = i) or y a = 0 (so X = i + 1)
    by_cases hya : y a = 0
    · -- X = i + 1, so j = min k (i + 1) = i + 1 (since i < k)
      have hXeq : X = ((i.val + 1 : ℕ) : ℝ) := by dsimp [X]; push_cast; linarith
      have hfl : ⌊X⌋₊ = i.val + 1 := by rw [hXeq]; exact Nat.floor_natCast (i.val + 1)
      have hj : min k ⌊X⌋₊ = i.val + 1 := by rw [hfl]; omega
      unfold psiOldAux
      rw [hj]
      unfold psiOldAt
      rw [dif_neg (by omega)]
      by_cases hik : i.val + 1 < k
      · rw [dif_pos hik, if_pos (by dsimp [X, Y]; push_cast; linarith)]
        rw [show 1 - Y = y b by dsimp [Y]; linarith,
          show X - ((i.val + 1 : ℕ) : ℝ) = 0 by dsimp [X]; push_cast; linarith,
          show ((i.val + 1 : ℕ) : ℝ) + Y - X = y c by dsimp [X, Y]; push_cast; linarith]
        have hb2 : b ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩) := by
          cases t'
          · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
          · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
        have hc2 : b ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩) := by
          cases t'
          · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
        have hbc2 : (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩) ≠
            (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩) := by
          cases t'
          · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        refine triVec_eq_fun hb2 hc2 hbc2 rfl ?_ ?_ ?_
        · by_contra h
          rcases hsupA' _ h with heq | heq | heq
          · exact absurd hya (heq ▸ h)
          · exact hb2 heq.symm
          · have hyc : y c ≠ 0 := by intro h0; exact absurd h0 (heq ▸ h)
            have ht' : t' = top := if_neg hyc
            rw [ht'] at heq
            cases top
            · exact cR₀_ne_of_ne huv (by intro h'; simp [Fin.ext_iff] at h') heq
            · exact cL₀_ne_of_ne huv (by intro h'; simp [Fin.ext_iff] at h') heq
        · by_cases hyc : y c = 0
          · rw [hyc]; by_contra h
            rcases hsupA' _ h with heq | heq | heq
            · exact absurd hya (heq ▸ h)
            · exact hc2 heq.symm
            · exact absurd hyc (heq ▸ h)
          · have ht' : t' = top := if_neg hyc
            rw [ht']
        · intro w hw
          rcases hsupA' w hw with rfl | rfl | rfl
          · exact absurd hya hw
          · exact Or.inl rfl
          · right; right; have ht' : t' = top := if_neg hw; rw [ht']
      · -- i + 1 = k, j = k
        have hik_eq : i.val + 1 = k := by omega
        rw [dif_neg hik]
        have hkeq : (k : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hik_eq.symm
        rw [show (k : ℝ) + 1 - X - Y = y b by dsimp [X, Y]; linarith,
          show X - (k : ℝ) = 0 by dsimp [X]; linarith]
        have hbk : cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩ = b := by simp [b, hik_eq]
        have hb2 : cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩ ≠
            (if t' then cL₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩) := by
          cases t'
          · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
          · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
        have hc2 : cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩ ≠
            (if t' then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) := by
          cases t'
          · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
        have hbc2 : (if t' then cL₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩) ≠
            (if t' then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) := by
          cases t'
          · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        refine triVec_eq_fun hb2 hc2 hbc2 (by rw [hbk]) ?_ ?_ ?_
        · by_contra h
          rcases hsupA' _ h with heq | heq | heq
          · exact absurd hya (heq ▸ h)
          · exact hb2 (hbk.symm ▸ heq).symm
          · have hyc : y c ≠ 0 := by intro h0; exact absurd h0 (heq ▸ h)
            have ht' : t' = top := if_neg hyc
            rw [ht'] at heq
            have hck : c = (if top then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
                else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) := by simp [c, hik_eq]
            rw [hck] at heq
            cases top
            · exact cR₀_ne_of_ne huv (by intro h'; simp [Fin.ext_iff] at h') heq
            · exact cL₀_ne_of_ne huv (by intro h'; simp [Fin.ext_iff] at h') heq
        · by_cases hyc : y c = 0
          · rw [show Y = 0 from hyc]; by_contra h
            rcases hsupA' _ h with heq | heq | heq
            · exact absurd hya (heq ▸ h)
            · exact hc2 (hbk.symm ▸ heq).symm
            · exact absurd hyc (heq ▸ h)
          · have ht' : t' = top := if_neg hyc
            have hck : (if top then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
                else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) = c := by simp [c, hik_eq]
            rw [ht', hck]
        · intro w hw
          rcases hsupA' w hw with rfl | rfl | rfl
          · exact absurd hya hw
          · exact Or.inl hbk.symm
          · right; right
            have ht' : t' = top := if_neg hw
            rw [ht']; simp [c, hik_eq]
    · -- y a > 0, so i ≤ X < i + 1, hence ⌊X⌋₊ = i and j = i < k
      have hya_pos : 0 < y a := lt_of_le_of_ne hy0 (Ne.symm hya)
      have hfl : ⌊X⌋₊ = i.val := nat_floor_eq_of_bounds (by dsimp [X]; linarith) (by dsimp [X]; linarith)
      have hj : min k ⌊X⌋₊ = i.val := by rw [hfl]; omega
      unfold psiOldAux
      rw [hj]
      unfold psiOldAt
      by_cases hi0 : i.val = 0
      · rw [dif_pos hi0]
        rw [show 1 - X = y a by dsimp [X]; rw [hi0]; norm_num; linarith,
          show X - Y = y b by dsimp [X, Y]; rw [hi0]; norm_num]
        have ha0 : cQ₀ (k' := k) (extra := extra) u v ⟨0, by omega⟩ = a := by simp [a, hi0]
        have hb0 : cQ₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩ = b := by simp [b, hi0]
        have hac' : cQ₀ (k' := k) (extra := extra) u v ⟨0, by omega⟩ ≠
            (if t' then cL₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩) := by
          cases t'
          · exact cQ₀_ne_cR₀_of_ne huv (by change 0 ≠ 1; omega)
          · exact cQ₀_ne_cL₀_of_ne huv (by change 0 ≠ 1; omega)
        have hbc' : cQ₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩ ≠
            (if t' then cL₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩) := by
          cases t'
          · exact cQ₀_ne_cR₀ huv _ _ (by simp) (by change 1 ≠ k + 1; omega)
          · exact cQ₀_ne_cL₀ huv _ _ (by simp) (by change 1 ≠ k + 1; omega)
        refine triVec_eq_fun (by rw [ha0, hb0]; exact hab) hac' hbc' (by rw [ha0]) (by rw [hb0]) ?_ ?_
        · by_cases hyc : y c = 0
          · rw [show Y = 0 from hyc]; by_contra h
            rcases hsupA' _ h with heq | heq | heq
            · exact hac' (ha0.symm ▸ heq).symm
            · exact hbc' (hb0.symm ▸ heq).symm
            · exact absurd hyc (heq ▸ h)
          · have ht' : t' = top := if_neg hyc
            have hc0 : (if top then cL₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩
                else cR₀ (k' := k) (extra := extra) u v ⟨1, by omega⟩) = c := by simp [c, hi0]
            rw [ht', hc0]
        · intro w hw
          rcases hsupA' w hw with rfl | rfl | rfl
          · exact Or.inl ha0.symm
          · exact Or.inr (Or.inl hb0.symm)
          · right; right; have ht' : t' = top := if_neg hw; rw [ht']; simp [c, hi0]
      · rw [dif_neg hi0, dif_pos hi]
        by_cases hyb : y b = 0
        · -- X = i + Y, enters the B-branch (i - 1)
          rw [if_pos (by dsimp [X, Y]; linarith)]
          rw [show 1 - Y = y a by dsimp [Y]; linarith,
            show X - (i.val : ℝ) = y c by dsimp [X]; linarith,
            show (i.val : ℝ) + Y - X = 0 by dsimp [X, Y]; linarith]
          have hab' : a ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩) := by
            cases t'
            · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
            · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
          have hac' : a ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨i.val, by omega⟩) := by
            cases t'
            · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
            · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          have hbc' : (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩) ≠
              (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨i.val, by omega⟩) := by
            cases t'
            · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
            · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          refine triVec_eq_fun hab' hac' hbc' rfl ?_ ?_ ?_
          · by_cases hyc : y c = 0
            · rw [hyc]; by_contra h
              rcases hsupA' _ h with heq | heq | heq
              · exact hab' heq.symm
              · exact absurd hyb (heq ▸ h)
              · exact absurd hyc (heq ▸ h)
            · have ht' : t' = top := if_neg hyc; rw [ht']
          · by_contra h
            rcases hsupA' _ h with heq | heq | heq
            · exact hac' heq.symm
            · exact absurd hyb (heq ▸ h)
            · have hyc : y c ≠ 0 := by intro h0; exact absurd h0 (heq ▸ h)
              have ht' : t' = top := if_neg hyc; rw [ht'] at heq
              cases top
              · exact cR₀_ne_of_ne huv (by intro h'; simp [Fin.ext_iff] at h') heq
              · exact cL₀_ne_of_ne huv (by intro h'; simp [Fin.ext_iff] at h') heq
          · intro w hw
            rcases hsupA' w hw with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hyb hw
            · right; left; have ht' : t' = top := if_neg hw; rw [ht']
        · -- y b > 0, so i + Y < X, enters the A-branch i
          have hyb_pos : 0 < y b := lt_of_le_of_ne hy1 (Ne.symm hyb)
          rw [if_neg (by dsimp [X, Y]; linarith)]
          rw [show (i.val : ℝ) + 1 - X = y a by dsimp [X]; linarith,
            show X - (i.val : ℝ) - Y = y b by dsimp [X, Y]; linarith]
          have hac' : a ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩) := by
            cases t'
            · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
            · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
          have hbc' : b ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩) := by
            cases t'
            · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
            · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          refine triVec_eq_fun hab hac' hbc' rfl rfl ?_ ?_
          · by_cases hyc : y c = 0
            · rw [show Y = 0 from hyc]; by_contra h
              rcases hsupA' _ h with heq | heq | heq
              · exact hac' heq.symm
              · exact hbc' heq.symm
              · exact absurd hyc (heq ▸ h)
            · have ht' : t' = top := if_neg hyc; rw [ht']
          · intro w hw
            rcases hsupA' w hw with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · right; right; have ht' : t' = top := if_neg hw; rw [ht']
  -- Helper for B-type triangles
  have hB_recover : ∀ (top : Bool) (i : Fin k),
      (∀ w, y w ≠ 0 → w ∈ ({cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
        if top then cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩
        else cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
        if top then cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩
        else cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)) →
      psiOld (extra := extra) hk u v (phiOld (k := k) (extra := extra) u v y) = y := by
    intro top i hsupB
    have hi : i.val < k := i.isLt
    set a := cQ₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
    set b := if top then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩
      else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩
    set c := if top then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
      else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
    have hab : a ≠ b := by
      cases top
      · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
      · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
    have hac : a ≠ c := by
      cases top
      · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
      · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
    have hbc : b ≠ c := by
      cases top
      · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
      · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
    have hsum3 : y a + y b + y c = 1 := by rw [← sum_eq_triple hab hac hbc y hsupB, hsum]
    have hy0 : 0 ≤ y a := h0 a
    have hy1 : 0 ≤ y b := h0 b
    have hy2 : 0 ≤ y c := h0 c
    have hsupB' : ∀ w, y w ≠ 0 → w = a ∨ w = b ∨ w = c := fun w hw => by
      have := hsupB w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    have hX : (phiOld (k := k) (extra := extra) u v y).1 = (i.val : ℝ) + 1 + y b := by
      unfold phiOld; dsimp only
      rw [sum_of_support_triple hab hac hbc y _ hsupB]
      cases top <;>
        (dsimp only [a, b, c] at hsum3 ⊢;
         simp only [Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cL huv, posOld_cR huv] at hsum3 ⊢;
         push_cast; nlinarith)
    by_cases hik : i.val + 1 < k
    · -- Interior B triangle: i + 1 < k, so i + 2 ≤ k < k + 1
      have hY : (phiOld (k := k) (extra := extra) u v y).2 = if top then y b + y c else -(y b + y c) := by
        unfold phiOld; dsimp only
        rw [sum_of_support_triple hab hac hbc y _ hsupB]
        cases top <;> simp only [a, b, c, Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cL huv, posOld_cR huv,
          show ¬(i.val + 2 = 0 ∨ i.val + 2 = k + 1) by omega,
          show ¬(i.val + 1 = 0 ∨ i.val + 1 = k + 1) by omega] <;> ring
      have hbranch : psiOld (extra := extra) hk u v (phiOld (k := k) (extra := extra) u v y) =
          psiOldAux (extra := extra) hk u v (if y b + y c = 0 then true else top)
            ((i.val : ℝ) + 1 + y b) (y b + y c) := by
        unfold psiOld
        rw [hX, hY]
        by_cases hybc : y b + y c = 0
        · simp [hybc]
        · have hpos : 0 < y b + y c := lt_of_le_of_ne (by linarith) (Ne.symm hybc)
          cases top <;> simp only [Bool.false_eq_true, hybc, ↓reduceIte, hpos.le, show ¬(0 ≤ -(y b + y c)) by linarith, neg_neg]
      rw [hbranch]
      set t' : Bool := if y b + y c = 0 then true else top
      set X := (i.val : ℝ) + 1 + y b
      set Y := y b + y c
      by_cases hyb1 : y b = 1
      · -- Pure vertex b = L_{i+2} (or R_{i+2}), X = i + 2, Y = 1, y a = y c = 0
        have hya0 : y a = 0 := by linarith
        have hyc0 : y c = 0 := by linarith
        have ht' : t' = top := if_neg (by linarith)
        have hXeq : X = ((i.val + 2 : ℕ) : ℝ) := by dsimp [X]; push_cast; linarith
        have hfl : ⌊X⌋₊ = i.val + 2 := by rw [hXeq]; exact Nat.floor_natCast (i.val + 2)
        have hj : min k ⌊X⌋₊ = i.val + 2 := by rw [hfl]; omega
        unfold psiOldAux
        rw [hj]
        unfold psiOldAt
        rw [dif_neg (by omega)]
        by_cases hi2k : i.val + 2 < k
        · rw [dif_pos hi2k, if_pos (by dsimp [X, Y]; push_cast; linarith)]
          rw [ht', show 1 - Y = 0 by dsimp [Y]; linarith,
            show X - ((i.val + 2 : ℕ) : ℝ) = 0 by dsimp [X]; push_cast; linarith,
            show ((i.val + 2 : ℕ) : ℝ) + Y - X = 1 by dsimp [X, Y]; push_cast; linarith]
          have h12 : cQ₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩ ≠
              (if top then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 3, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 3, by omega⟩) := by
            cases top
            · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
            · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
          have h13 : cQ₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩ ≠ b := by
            cases top
            · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
            · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          have h23 : (if top then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 3, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 3, by omega⟩) ≠ b := by
            cases top
            · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
            · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          refine triVec_eq_fun h12 h13 h23 ?_ ?_ hyb1 ?_
          · by_contra h; rcases hsupB' _ h with heq | heq | heq
            · exact absurd hya0 (heq ▸ h)
            · exact h13 heq
            · exact absurd hyc0 (heq ▸ h)
          · by_contra h; rcases hsupB' _ h with heq | heq | heq
            · exact absurd hya0 (heq ▸ h)
            · exact h23 heq
            · exact absurd hyc0 (heq ▸ h)
          · intro w hw; rcases hsupB' w hw with rfl | rfl | rfl
            · exact absurd hya0 hw
            · exact Or.inr (Or.inr rfl)
            · exact absurd hyc0 hw
        · have hi2eq : i.val + 2 = k := by omega
          rw [dif_neg hi2k]
          have hkeq : (k : ℝ) = (i.val : ℝ) + 2 := by exact_mod_cast hi2eq.symm
          rw [ht', show (k : ℝ) + 1 - X - Y = 0 by dsimp [X, Y]; linarith,
            show X - (k : ℝ) = 0 by dsimp [X]; linarith,
            show Y = 1 by dsimp [Y]; linarith]
          have hbk : (if top then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) = b := by simp [b, hi2eq]
          have h12 : cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩ ≠
              (if top then cL₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩) := by
            cases top
            · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
            · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
          have h13 : cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩ ≠
              (if top then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) := by
            cases top
            · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
            · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          have h23 : (if top then cL₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩) ≠
              (if top then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) := by
            cases top
            · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
            · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          refine triVec_eq_fun h12 h13 h23 ?_ ?_ (by rw [hbk]; exact hyb1) ?_
          · by_contra h; rcases hsupB' _ h with heq | heq | heq
            · exact absurd hya0 (heq ▸ h)
            · exact h13 (hbk.symm ▸ heq)
            · exact absurd hyc0 (heq ▸ h)
          · by_contra h; rcases hsupB' _ h with heq | heq | heq
            · exact absurd hya0 (heq ▸ h)
            · exact h23 (hbk.symm ▸ heq)
            · exact absurd hyc0 (heq ▸ h)
          · intro w hw; rcases hsupB' w hw with rfl | rfl | rfl
            · exact absurd hya0 hw
            · exact Or.inr (Or.inr hbk.symm)
            · exact absurd hyc0 hw
      · -- y b < 1, so i + 1 ≤ X < i + 2, ⌊X⌋₊ = i + 1 = j < k, X ≤ j + Y
        have hyb_lt : y b < 1 := lt_of_le_of_ne (by linarith) hyb1
        have hfl : ⌊X⌋₊ = i.val + 1 := nat_floor_eq_of_bounds (by dsimp [X]; push_cast; linarith) (by dsimp [X]; push_cast; linarith)
        have hj : min k ⌊X⌋₊ = i.val + 1 := by rw [hfl]; omega
        unfold psiOldAux
        rw [hj]
        unfold psiOldAt
        rw [dif_neg (by omega), dif_pos hik, if_pos (by dsimp [X, Y]; push_cast; linarith)]
        rw [show 1 - Y = y a by dsimp [Y]; linarith,
          show X - ((i.val + 1 : ℕ) : ℝ) = y b by dsimp [X]; push_cast; linarith,
          show ((i.val + 1 : ℕ) : ℝ) + Y - X = y c by dsimp [X, Y]; push_cast; linarith]
        have hab' : a ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩) := by
          cases t'
          · exact cQ₀_ne_cR₀_of_ne huv (by dsimp; omega)
          · exact cQ₀_ne_cL₀_of_ne huv (by dsimp; omega)
        have hac' : a ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩) := by
          cases t'
          · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
          · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
        have hbc' : (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 2, by omega⟩) ≠
            (if t' then cL₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩
            else cR₀ (k' := k) (extra := extra) u v ⟨i.val + 1, by omega⟩) := by
          cases t'
          · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        by_cases hybc : y b + y c = 0
        · have hyb0 : y b = 0 := by linarith
          have hyc0 : y c = 0 := by linarith
          rw [hyb0, hyc0]
          refine triVec_eq_fun hab' hac' hbc' rfl ?_ ?_ ?_
          · by_contra h; rcases hsupB' _ h with heq | heq | heq
            · exact hab' heq.symm
            · exact absurd hyb0 (heq ▸ h)
            · exact absurd hyc0 (heq ▸ h)
          · by_contra h; rcases hsupB' _ h with heq | heq | heq
            · exact hac' heq.symm
            · exact absurd hyb0 (heq ▸ h)
            · exact absurd hyc0 (heq ▸ h)
          · intro w hw; rcases hsupB' w hw with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hyb0 hw
            · exact absurd hyc0 hw
        · have ht' : t' = top := if_neg hybc
          rw [ht']
          exact triVec_eq_fun hab hac hbc rfl rfl rfl hsupB'
    · -- Corner B triangle: i + 1 = k, so b = L_{k+1} = v = Q_{k+1}
      have hik_eq : i.val + 1 = k := by omega
      have hY : (phiOld (k := k) (extra := extra) u v y).2 = if top then y c else -y c := by
        unfold phiOld; dsimp only
        rw [sum_of_support_triple hab hac hbc y _ hsupB]
        cases top <;> simp only [a, b, c, Bool.false_eq_true, ↓reduceIte, posOld_cQ huv, posOld_cL huv, posOld_cR huv,
          show i.val + 2 = 0 ∨ i.val + 2 = k + 1 by omega,
          show ¬(i.val + 1 = 0 ∨ i.val + 1 = k + 1) by omega] <;> ring
      have hbranch : psiOld (extra := extra) hk u v (phiOld (k := k) (extra := extra) u v y) =
          psiOldAux (extra := extra) hk u v (if y c = 0 then true else top)
            ((k : ℝ) + y b) (y c) := by
        unfold psiOld
        have hkeq : (i.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hik_eq
        rw [hX, hkeq, hY]
        by_cases hyc : y c = 0
        · simp [hyc]
        · have hpos : 0 < y c := lt_of_le_of_ne hy2 (Ne.symm hyc)
          cases top <;> simp only [Bool.false_eq_true, hyc, ↓reduceIte, hpos.le, show ¬(0 ≤ -y c) by linarith, neg_neg]
      rw [hbranch]
      set t' : Bool := if y c = 0 then true else top
      have hj : min k ⌊(k : ℝ) + y b⌋₊ = k := by
        have hge : k ≤ ⌊(k : ℝ) + y b⌋₊ := Nat.le_floor (by linarith)
        omega
      unfold psiOldAux
      rw [hj]
      unfold psiOldAt
      rw [dif_neg (by omega), dif_neg (by omega)]
      rw [show (k : ℝ) + 1 - ((k : ℝ) + y b) - y c = y a by linarith,
        show ((k : ℝ) + y b) - (k : ℝ) = y b by linarith]
      have hak : cQ₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩ = a := by simp [a, hik_eq]
      have h2eq : i.val + 2 = k + 1 := by omega
      have hbk : b = cQ₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩ := by
        cases top
        · simpa [b, h2eq] using cR₀_eq_cQ₀_last (k := k) (extra := extra) u v
        · simpa [b, h2eq] using cL₀_eq_cQ₀_last (k := k) (extra := extra) u v
      have hbk' : (if t' then cL₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩
          else cR₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩) = b := by
        rw [hbk]; cases t'
        · simpa using cR₀_eq_cQ₀_last (k := k) (extra := extra) u v
        · simpa using cL₀_eq_cQ₀_last (k := k) (extra := extra) u v
      have hac' : a ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
          else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) := by
        rw [← hak]; cases t'
        · exact cQ₀_ne_cR₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
        · exact cQ₀_ne_cL₀ huv _ _ (by dsimp; omega) (by dsimp; omega)
      have hbc' : b ≠ (if t' then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
          else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) := by
        rw [← hbk']; cases t'
        · exact cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        · exact cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
      rw [hak, hbk']
      refine triVec_eq_fun hab hac' hbc' rfl rfl ?_ ?_
      · by_cases hyc : y c = 0
        · rw [hyc]; by_contra h
          rcases hsupB' _ h with heq | heq | heq
          · exact hac' heq.symm
          · exact hbc' heq.symm
          · exact absurd hyc (heq ▸ h)
        · have ht' : t' = top := if_neg hyc
          have hck : (if top then cL₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩
              else cR₀ (k' := k) (extra := extra) u v ⟨k, by omega⟩) = c := by simp [c, hik_eq]
          rw [ht', hck]
      · intro w hw
        rcases hsupB' w hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · right; right; have ht' : t' = top := if_neg hw; rw [ht']; simp [c, hik_eq]
  -- Dispatch the 4 face families of cTin
  simp only [cTin, cTinTop, cTinBot, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hf
  rcases hf with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hA_recover true i hsup
  · exact hB_recover true i hsup
  · exact hA_recover false i fun w hw => by
      have := hsup w hw
      simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte] at this ⊢
      tauto
  · exact hB_recover false i fun w hw => by
      have := hsup w hw
      simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true, ↓reduceIte] at this ⊢
      tauto

-- ============================================================================
-- Part 2: Bijection phiNew : RealSet (newStrip u v) ≃ Disk k
-- ============================================================================

private lemma posNew_mem_disk {m k extra : ℕ} (hk : 1 ≤ k) (u v : Fin m)
    (z : Fin (NewN m k extra)) :
    posNew (k := k) (extra := extra) u v z ∈ Disk k := by
  unfold posNew Disk
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp; positivity
  · simp; positivity
  · dsimp; norm_num
    have : (z.val - m + 1 : ℕ) ≤ k := by omega
    have hr : ((z.val - m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    push_cast at hr ⊢; linarith
  · dsimp; norm_num
    have : (z.val - (m + k) + 1 : ℕ) ≤ k := by omega
    have hr : ((z.val - (m + k) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    push_cast at hr ⊢; linarith
  · dsimp; norm_num
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    constructor <;> linarith
  · dsimp; norm_num
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    constructor <;> linarith
  · simp; positivity

private lemma phiNew_mem_disk {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (_huv : u ≠ v)
    {x : Fin (NewN m k extra) → ℝ} (hx : x ∈ RealSet (newStrip (k := k) (extra := extra) u v)) :
    phiNew (k := k) (extra := extra) u v x ∈ Disk k := by
  obtain ⟨h0, hsum, _, _, _⟩ := hx
  have hvert (z : Fin (NewN m k extra)) := posNew_mem_disk (k := k) (extra := extra) hk u v z
  have h1 (z : Fin (NewN m k extra)) :
      x z * |(posNew (k := k) (extra := extra) u v z).2| ≤ x z := by
    nlinarith [(hvert z).1, h0 z]
  have h2 (z : Fin (NewN m k extra)) :
      x z * |(posNew (k := k) (extra := extra) u v z).2| ≤
      x z * (posNew (k := k) (extra := extra) u v z).1 :=
    mul_le_mul_of_nonneg_left (hvert z).2.1 (h0 z)
  have h3 (z : Fin (NewN m k extra)) :
      x z * (posNew (k := k) (extra := extra) u v z).1 +
      x z * |(posNew (k := k) (extra := extra) u v z).2| ≤ x z * ((k + 1 : ℕ) : ℝ) := by
    nlinarith [(hvert z).2.2, h0 z]
  have habs : |(phiNew (k := k) (extra := extra) u v x).2| ≤
      ∑ z, x z * |(posNew (k := k) (extra := extra) u v z).2| := by
    calc |(phiNew (k := k) (extra := extra) u v x).2|
        = |∑ z, x z * (posNew (k := k) (extra := extra) u v z).2| := rfl
      _ ≤ ∑ z, |x z * (posNew (k := k) (extra := extra) u v z).2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z, x z * |(posNew (k := k) (extra := extra) u v z).2| :=
          Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (h0 z)]
  have hs1 : ∑ z, x z * |(posNew (k := k) (extra := extra) u v z).2| ≤ 1 := by
    calc _ ≤ ∑ z, x z := Finset.sum_le_sum fun z _ => h1 z
      _ = 1 := hsum
  have hs2 : ∑ z, x z * |(posNew (k := k) (extra := extra) u v z).2| ≤
      (phiNew (k := k) (extra := extra) u v x).1 := Finset.sum_le_sum fun z _ => h2 z
  have hs3 : (phiNew (k := k) (extra := extra) u v x).1 +
      ∑ z, x z * |(posNew (k := k) (extra := extra) u v z).2| ≤ ((k + 1 : ℕ) : ℝ) := by
    calc _ = ∑ z, (x z * (posNew (k := k) (extra := extra) u v z).1 +
              x z * |(posNew (k := k) (extra := extra) u v z).2|) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ z, x z * ((k + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun z _ => h3 z
      _ = (∑ z, x z) * ((k + 1 : ℕ) : ℝ) := by rw [Finset.sum_mul]
      _ = ((k + 1 : ℕ) : ℝ) := by rw [hsum, one_mul]
  exact ⟨habs.trans hs1, habs.trans hs2, by linarith⟩

private noncomputable def psiNewAux {m k extra : ℕ} (hk : 1 ≤ k) (u v : Fin m)
    (top : Bool) (X Y : ℝ) : Fin (NewN m k extra) → ℝ :=
  let K : ℝ := (k : ℝ) + 1
  let ctr := if top then cTopC m k extra else cBotC m k extra
  let bdy (i : Fin (k + 2)) := if top then cL_n (extra := extra) u v i else cR_n (extra := extra) u v i
  if K * Y ≤ X ∧ X ≤ K * (1 - Y) then
    triVec ctr (cu_n (k' := k) (extra := extra) u) (cv_n (k' := k) (extra := extra) v)
      (2 * Y) (1 - X / K - Y) (X / K - Y)
  else if X < K * Y ∧ X + (K - 2) * Y ≤ K - 1 then
    triVec ctr (bdy ⟨0, by omega⟩) (bdy ⟨1, by omega⟩)
      (2 * (X - Y) / (K - 1)) ((K - 1 - X - (K - 2) * Y) / (K - 1)) ((K * Y - X) / (K - 1))
  else if K * (1 - Y) < X ∧ 1 + (K - 2) * Y ≤ X then
    triVec ctr (bdy ⟨k, by omega⟩) (bdy ⟨k + 1, by omega⟩)
      (2 * (K - X - Y) / (K - 1)) ((X + K * Y - K) / (K - 1)) ((X - 1 - (K - 2) * Y) / (K - 1))
  else
    let s : ℝ := (X - (1 - Y) * K) / (2 * Y - 1)
    let i : ℕ := min (k - 1) (max 1 ⌊s⌋₊)
    triVec ctr (bdy ⟨i, by omega⟩) (bdy ⟨i + 1, by omega⟩)
      (2 * (1 - Y)) ((2 * Y - 1) * ((i : ℝ) + 1 - s)) ((2 * Y - 1) * (s - (i : ℝ)))

private noncomputable def psiNew {m k extra : ℕ} (hk : 1 ≤ k) (u v : Fin m)
    (p : ℝ × ℝ) : Fin (NewN m k extra) → ℝ :=
  if 0 ≤ p.2 then psiNewAux (extra := extra) hk u v true p.1 p.2
  else psiNewAux (extra := extra) hk u v false p.1 (-p.2)

private lemma psiNewAux_mem_and_phi {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    (top : Bool) {X Y : ℝ} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hXlo : Y ≤ X)
    (hXhi : X ≤ ((k + 1 : ℕ) : ℝ) - Y) :
    psiNewAux (extra := extra) hk u v top X Y ∈ RealSet (newStrip (k := k) (extra := extra) u v) ∧
    phiNew (k := k) (extra := extra) u v (psiNewAux (extra := extra) hk u v top X Y) =
      (X, if top then Y else -Y) := by
  set K : ℝ := (k : ℝ) + 1
  have hK1 : (1 : ℝ) ≤ K - 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hKpos : 0 < K := by linarith
  have hKm1 : 0 < K - 1 := by linarith
  have hXhi' : X ≤ K - Y := by simpa [K] using hXhi
  set ctr := if top then cTopC m k extra else cBotC m k extra
  set bdy : Fin (k + 2) → Fin (NewN m k extra) :=
    fun i => if top then cL_n (extra := extra) u v i else cR_n (extra := extra) u v i
  have hctr_pos : posNew (k := k) (extra := extra) u v ctr = (K / 2, if top then (1 : ℝ) / 2 else -(1 : ℝ) / 2) := by
    cases top <;> simp [ctr, posNew_cTopC, posNew_cBotC, K]
  have hbdy_pos : ∀ i : Fin (k + 2),
      posNew (k := k) (extra := extra) u v (bdy i) =
        ((i.val : ℝ), if i.val = 0 ∨ i.val = k + 1 then 0 else if top then 1 else -1) := by
    intro i; cases top <;> simp [bdy, posNew_cL huv, posNew_cR huv]
  have hctr_ne : ∀ i : Fin (k + 2), ctr ≠ bdy i := by
    intro i; cases top <;> simp [ctr, bdy, cTopC_ne_cL_n huv, cBotC_ne_cR_n huv]
  have hbdy_ne : ∀ {i j : Fin (k + 2)}, i ≠ j → bdy i ≠ bdy j := by
    intro i j hij; cases top <;> simp [bdy, cL_n_ne_of_ne huv hij, cR_n_ne_of_ne huv hij]
  have hmem0 : ({ctr, cu_n (k' := k) (extra := extra) u, cv_n (k' := k) (extra := extra) v} : Finset _) ∈
      newStrip (k := k) (extra := extra) u v := by
    cases top
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hmemI : ∀ i : Fin (k + 1),
      ({ctr, bdy ⟨i.val, by omega⟩, bdy ⟨i.val + 1, by omega⟩} : Finset _) ∈
        newStrip (k := k) (extra := extra) u v := by
    intro i
    cases top
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  unfold psiNewAux
  dsimp only
  change (if K * Y ≤ X ∧ X ≤ K * (1 - Y) then _ else _) ∈ _ ∧ _
  by_cases hbot : K * Y ≤ X ∧ X ≤ K * (1 - Y)
  · rw [if_pos hbot]
    have hab : ctr ≠ cu_n (k' := k) (extra := extra) u := by
      have := hctr_ne ⟨0, by omega⟩; cases top <;> simpa [bdy, cL_n, cR_n] using this
    have hac : ctr ≠ cv_n (k' := k) (extra := extra) v := by
      have := hctr_ne ⟨k + 1, by omega⟩; cases top <;> simpa [bdy, cL_n, cR_n] using this
    have hbc : cu_n (k' := k) (extra := extra) u ≠ cv_n (k' := k) (extra := extra) v := by
      intro h; exact huv (Fin.ext (congrArg (Fin.val : Fin (NewN m k extra) → ℕ) h))
    have hβ : 0 ≤ 1 - X / K - Y := by
      have hEq : 1 - X / K - Y = (K * (1 - Y) - X) / K := by field_simp [hKpos.ne']; ring
      rw [hEq]
      exact div_nonneg (by linarith [hbot.2]) hKpos.le
    have hγ : 0 ≤ X / K - Y := by
      have hEq : X / K - Y = (X - K * Y) / K := by field_simp [hKpos.ne']
      rw [hEq]
      exact div_nonneg (by linarith [hbot.1]) hKpos.le
    refine ⟨⟨triVec_nonneg (by linarith) hβ hγ, ?_, _, hmem0, triVec_support⟩, ?_⟩
    · rw [triVec_sum hab hac hbc]; ring
    · unfold phiNew
      rw [triVec_weighted_sum hab hac hbc, triVec_weighted_sum hab hac hbc,
        hctr_pos, posNew_cu, posNew_cv huv]
      cases top <;> (ext <;> simp only [Bool.false_eq_true, ↓reduceIte, K] <;> push_cast <;> field_simp [hKpos.ne'] <;> ring)
  · rw [if_neg hbot]
    have hkpos : (k : ℝ) ≠ 0 := by positivity
    by_cases hleft : X < K * Y ∧ X + (K - 2) * Y ≤ K - 1
    · rw [if_pos hleft]
      have hab := hctr_ne ⟨0, by omega⟩
      have hac := hctr_ne ⟨1, by omega⟩
      have hbc := hbdy_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by intro h; simp at h)
      refine ⟨⟨triVec_nonneg (div_nonneg (by linarith) hKm1.le)
        (div_nonneg (by linarith [hleft.2]) hKm1.le)
        (div_nonneg (by linarith [hleft.1]) hKm1.le), ?_, _, hmemI ⟨0, by omega⟩, triVec_support⟩, ?_⟩
      · rw [triVec_sum hab hac hbc]; field_simp [hkpos]; ring
      · unfold phiNew
        rw [triVec_weighted_sum hab hac hbc, triVec_weighted_sum hab hac hbc,
          hctr_pos, hbdy_pos, hbdy_pos]
        cases top <;> simp only [Bool.false_eq_true, true_or, ↓reduceIte,
          show ¬((1 : ℕ) = 0 ∨ 1 = k + 1) by omega] <;>
          (ext <;> dsimp only [K] <;> push_cast <;> field_simp [hkpos] <;> ring)
    · rw [if_neg hleft]
      by_cases hright : K * (1 - Y) < X ∧ 1 + (K - 2) * Y ≤ X
      · rw [if_pos hright]
        have hab := hctr_ne ⟨k, by omega⟩
        have hac := hctr_ne ⟨k + 1, by omega⟩
        have hbc := hbdy_ne (i := ⟨k, by omega⟩) (j := ⟨k + 1, by omega⟩) (by intro h; simp [Fin.ext_iff] at h)
        refine ⟨⟨triVec_nonneg (div_nonneg (by linarith) hKm1.le)
          (div_nonneg (by linarith [hright.1]) hKm1.le)
          (div_nonneg (by linarith [hright.2]) hKm1.le), ?_, _, hmemI ⟨k, by omega⟩, triVec_support⟩, ?_⟩
        · rw [triVec_sum hab hac hbc]; field_simp [hkpos]; ring
        · unfold phiNew
          rw [triVec_weighted_sum hab hac hbc, triVec_weighted_sum hab hac hbc,
            hctr_pos, hbdy_pos, hbdy_pos]
          cases top <;> simp only [Bool.false_eq_true, or_true, ↓reduceIte,
            show ¬(k = 0 ∨ k = k + 1) by omega] <;>
            (ext <;> dsimp only [K] <;> push_cast <;> field_simp [hkpos] <;> ring)
      · rw [if_neg hright]
        have hYgt : (1 : ℝ) / 2 < Y := by
          by_contra hle
          push Not at hle
          have hKY : K * Y ≤ K * (1 - Y) := by nlinarith
          by_cases h1 : X < K * Y
          · exact hleft ⟨h1, by nlinarith⟩
          · by_cases h2 : K * (1 - Y) < X
            · exact hright ⟨h2, by nlinarith⟩
            · exact hbot ⟨by linarith, by linarith⟩
        have h2Y : 0 < 2 * Y - 1 := by linarith
        have hX1 : K - 1 - (K - 2) * Y < X := by
          by_contra hle
          push Not at hle
          exact hleft ⟨by nlinarith, by linarith⟩
        have hX2 : X < 1 + (K - 2) * Y := by
          by_contra hle
          push Not at hle
          exact hright ⟨by nlinarith, by linarith⟩
        set s : ℝ := (X - (1 - Y) * K) / (2 * Y - 1)
        have hs_gt1 : (1 : ℝ) < s := by
          dsimp [s]; rw [lt_div_iff₀ h2Y]; linarith
        have hs_ltk : s < (k : ℝ) := by
          dsimp [s]; rw [div_lt_iff₀ h2Y]; linarith
        have hk2 : 2 ≤ k := by
          have : (1 : ℝ) < (k : ℝ) := hs_gt1.trans hs_ltk
          exact_mod_cast (show 1 < k by exact_mod_cast this)
        set i : ℕ := min (k - 1) (max 1 ⌊s⌋₊)
        have hfl_ge1 : 1 ≤ ⌊s⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ s by push_cast; linarith)
        have hfl_lt : ⌊s⌋₊ < k := (Nat.floor_lt (by linarith)).mpr hs_ltk
        have hi_eq : i = ⌊s⌋₊ := by omega
        have hi1 : 1 ≤ i := by omega
        have hik : i < k := by omega
        have his_le : (i : ℝ) ≤ s := hi_eq ▸ Nat.floor_le (by linarith)
        have his_lt : s < (i : ℝ) + 1 := hi_eq ▸ Nat.lt_floor_add_one s
        have hab := hctr_ne ⟨i, by omega⟩
        have hac := hctr_ne ⟨i + 1, by omega⟩
        have hbc := hbdy_ne (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (by intro h; simp [Fin.ext_iff] at h)
        refine ⟨⟨triVec_nonneg (by linarith) (mul_nonneg h2Y.le (by linarith))
          (mul_nonneg h2Y.le (by linarith)), ?_, _, hmemI ⟨i, by omega⟩, triVec_support⟩, ?_⟩
        · rw [triVec_sum hab hac hbc]; ring
        · unfold phiNew
          rw [triVec_weighted_sum hab hac hbc, triVec_weighted_sum hab hac hbc,
            hctr_pos, hbdy_pos, hbdy_pos]
          have hmul : (2 * Y - 1) * s = X - (1 - Y) * K := mul_div_cancel₀ _ h2Y.ne'
          have hsi : min (k - 1) (max 1 ⌊(X - (1 - Y) * ((k : ℝ) + 1)) / (2 * Y - 1)⌋₊) = i := rfl
          have hs_def : (X - (1 - Y) * ((k : ℝ) + 1)) / (2 * Y - 1) = s := rfl
          cases top <;> simp only [Bool.false_eq_true, ↓reduceIte,
            show ¬(i = 0 ∨ i = k + 1) by omega, show ¬(i + 1 = 0 ∨ i + 1 = k + 1) by omega] <;>
            (ext <;> dsimp only [K] at hmul ⊢ <;> rw [hsi, hs_def] <;> push_cast <;> nlinarith [hmul])

private lemma psiNew_mem_and_phi {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {p : ℝ × ℝ} (hp : p ∈ Disk k) :
    psiNew (extra := extra) hk u v p ∈ RealSet (newStrip (k := k) (extra := extra) u v) ∧
    phiNew (k := k) (extra := extra) u v (psiNew (extra := extra) hk u v p) = p := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  unfold psiNew
  split_ifs with hy
  · rw [abs_of_nonneg hy] at hp1 hp2 hp3
    simpa using psiNewAux_mem_and_phi hk huv true hy hp1 hp2 hp3
  · push Not at hy
    rw [abs_of_neg hy] at hp1 hp2 hp3
    have h := psiNewAux_mem_and_phi (extra := extra) hk huv false (by linarith) hp1 hp2 hp3
    simpa using h

-- Left inverse: psiNew (phiNew x) = x for every x ∈ RealSet (newStrip u v)
private lemma psiNew_phiNew_bot {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {x : Fin (NewN m k extra) → ℝ} (h0 : ∀ z, 0 ≤ x z) (hsum : ∑ z, x z = 1) (top : Bool)
    (hsup0 : ∀ z, x z ≠ 0 → z ∈ ({if top then cTopC m k extra else cBotC m k extra,
      cu_n (k' := k) (extra := extra) u, cv_n (k' := k) (extra := extra) v} : Finset _)) :
    psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) = x := by
  set K : ℝ := (k : ℝ) + 1
  have hK1 : (1 : ℝ) ≤ K - 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hKpos : 0 < K := by linarith
  set ctr := if top then cTopC m k extra else cBotC m k extra
  set U := cu_n (k' := k) (extra := extra) u
  set V := cv_n (k' := k) (extra := extra) v
  have hab : ctr ≠ U := by
    dsimp only [ctr, U]; cases top
    · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨0, by omega⟩
    · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨0, by omega⟩
  have hac : ctr ≠ V := by
    dsimp only [ctr, V]; cases top
    · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
    · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
  have hbc : U ≠ V := fun h => huv (Fin.ext (congrArg (Fin.val : Fin (NewN m k extra) → ℕ) h))
  have hsum3 : x ctr + x U + x V = 1 := by rw [← sum_eq_triple hab hac hbc x hsup0, hsum]
  have hsup0' : ∀ z, x z ≠ 0 → z = ctr ∨ z = U ∨ z = V := fun z hz => by
    have := hsup0 z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
  have hX : (phiNew (k := k) (extra := extra) u v x).1 = (x ctr / 2 + x V) * K := by
    unfold phiNew; dsimp only
    rw [sum_of_support_triple hab hac hbc x _ hsup0]
    cases top <;> simp [ctr, U, V, posNew_cTopC, posNew_cBotC, posNew_cu, posNew_cv huv, K] <;> ring
  have hY : (phiNew (k := k) (extra := extra) u v x).2 = if top then x ctr / 2 else -(x ctr / 2) := by
    unfold phiNew; dsimp only
    rw [sum_of_support_triple hab hac hbc x _ hsup0]
    cases top <;> simp [ctr, U, V, posNew_cTopC, posNew_cBotC, posNew_cu, posNew_cv huv] <;> ring
  have hbranch : psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) =
      psiNewAux (extra := extra) hk u v (if x ctr = 0 then true else top)
        ((x ctr / 2 + x V) * K) (x ctr / 2) := by
    unfold psiNew; rw [hX, hY]
    by_cases hxc : x ctr = 0
    · simp [hxc]
    · have hpos : 0 < x ctr / 2 := by linarith [lt_of_le_of_ne (h0 ctr) (Ne.symm hxc)]
      cases top <;> simp only [Bool.false_eq_true, hxc, ↓reduceIte, hpos.le, show ¬(0 ≤ -(x ctr / 2)) by linarith, neg_neg]
  rw [hbranch]
  set t' : Bool := if x ctr = 0 then true else top
  unfold psiNewAux
  dsimp only
  rw [if_pos ⟨by dsimp [K]; nlinarith [h0 V], by dsimp [K]; nlinarith [h0 U]⟩]
  rw [show 2 * (x ctr / 2) = x ctr by ring,
    show 1 - (x ctr / 2 + x V) * K / ((k : ℝ) + 1) - x ctr / 2 = x U by
      dsimp [K]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; linarith,
    show (x ctr / 2 + x V) * K / ((k : ℝ) + 1) - x ctr / 2 = x V by
      dsimp [K]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring]
  have hab' : (if t' then cTopC m k extra else cBotC m k extra) ≠ U := by
    dsimp only [U]; cases t'
    · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨0, by omega⟩
    · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨0, by omega⟩
  have hac' : (if t' then cTopC m k extra else cBotC m k extra) ≠ V := by
    dsimp only [V]; cases t'
    · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
    · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
  refine triVec_eq_fun hab' hac' hbc ?_ rfl rfl ?_
  · by_cases hxc : x ctr = 0
    · rw [hxc]; by_contra h
      rcases hsup0' _ h with heq | heq | heq
      · exact absurd hxc (heq ▸ h)
      · exact hab' heq
      · exact hac' heq
    · have ht' : t' = top := if_neg hxc; rw [ht']
  · intro z hz
    rcases hsup0' z hz with rfl | rfl | rfl
    · left; have ht' : t' = top := if_neg hz; rw [ht']
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma psiNew_phiNew_left {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {x : Fin (NewN m k extra) → ℝ} (h0 : ∀ z, 0 ≤ x z) (hsum : ∑ z, x z = 1) (top : Bool)
    (hsupi : ∀ z, x z ≠ 0 → z ∈ ({if top then cTopC m k extra else cBotC m k extra,
      if top then cL_n (extra := extra) u v ⟨0, by omega⟩ else cR_n (extra := extra) u v ⟨0, by omega⟩,
      if top then cL_n (extra := extra) u v ⟨1, by omega⟩ else cR_n (extra := extra) u v ⟨1, by omega⟩} : Finset _)) :
    psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) = x := by
  set K : ℝ := (k : ℝ) + 1
  have hK1 : (1 : ℝ) ≤ K - 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hKpos : 0 < K := by linarith
  have hKm1 : 0 < K - 1 := by linarith
  set ctr := if top then cTopC m k extra else cBotC m k extra
  set bdy : Fin (k + 2) → Fin (NewN m k extra) :=
    fun j => if top then cL_n (extra := extra) u v j else cR_n (extra := extra) u v j
  set a := ctr
  set b := bdy ⟨0, by omega⟩
  set c := bdy ⟨1, by omega⟩
  have hab : a ≠ b := by
    dsimp only [a, b, ctr, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
    · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
  have hac : a ≠ c := by
    dsimp only [a, c, ctr, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
    · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
  have hbc : b ≠ c := by
    dsimp only [b, c, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cR_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
    · exact cL_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
  have hsum3 : x a + x b + x c = 1 := by rw [← sum_eq_triple hab hac hbc x hsupi, hsum]
  have hx0 : 0 ≤ x a := h0 a
  have hx1 : 0 ≤ x b := h0 b
  have hx2 : 0 ≤ x c := h0 c
  have hsupi' : ∀ z, x z ≠ 0 → z = a ∨ z = b ∨ z = c := fun z hz => by
    have := hsupi z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
  have hctr_pos : posNew (k := k) (extra := extra) u v ctr = (K / 2, if top then (1 : ℝ) / 2 else -(1 : ℝ) / 2) := by
    cases top <;> simp [ctr, posNew_cTopC, posNew_cBotC, K]
  have hbdy_pos : ∀ j : Fin (k + 2),
      posNew (k := k) (extra := extra) u v (bdy j) =
        ((j.val : ℝ), if j.val = 0 ∨ j.val = k + 1 then 0 else if top then 1 else -1) := by
    intro j; cases top <;> simp [bdy, posNew_cL huv, posNew_cR huv]
  have hX : (phiNew (k := k) (extra := extra) u v x).1 = x a * (K / 2) + x c := by
    unfold phiNew; dsimp only; rw [sum_of_support_triple hab hac hbc x _ hsupi]
    rw [show a = ctr from rfl, hctr_pos, hbdy_pos, hbdy_pos]
    simp
  have hY : (phiNew (k := k) (extra := extra) u v x).2 =
      if top then x a / 2 + x c else -(x a / 2 + x c) := by
    unfold phiNew; dsimp only; rw [sum_of_support_triple hab hac hbc x _ hsupi]
    rw [show a = ctr from rfl, hctr_pos, hbdy_pos, hbdy_pos]
    cases top <;> simp [show k ≠ 0 by omega] <;> ring
  set X := x a * (K / 2) + x c
  set Y := x a / 2 + x c
  have hbranch : psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) =
      psiNewAux (extra := extra) hk u v (if Y = 0 then true else top) X Y := by
    unfold psiNew; rw [hX, hY]
    by_cases hY0 : Y = 0
    · simp [hY0]
    · have hpos : 0 < Y := lt_of_le_of_ne (by dsimp [Y]; linarith) (Ne.symm hY0)
      cases top <;> simp only [Bool.false_eq_true, hY0, ↓reduceIte, hpos.le, show ¬(0 ≤ -Y) by linarith, neg_neg]
  rw [hbranch]
  set t' : Bool := if Y = 0 then true else top
  unfold psiNewAux; dsimp only
  by_cases hxc : x c = 0
  · rw [if_pos ⟨by dsimp [X, Y]; nlinarith, by dsimp [X, Y]; nlinarith⟩]
    have h1 : 2 * Y = x a := by dsimp [Y]; linarith
    have h2 : 1 - X / ((k : ℝ) + 1) - Y = x b := by
      have : X = x a * (K / 2) := by dsimp [X]; linarith
      rw [this]; dsimp [K, Y]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; linarith
    have h3 : X / ((k : ℝ) + 1) - Y = 0 := by
      have : X = x a * (K / 2) := by dsimp [X]; linarith
      rw [this]; dsimp [K, Y]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; linarith
    rw [h1, h2, h3]
    have hbU : cu_n (k' := k) (extra := extra) u = b := by cases top <;> simp [b, bdy, cL_n, cR_n]
    have h12 : (if t' then cTopC m k extra else cBotC m k extra) ≠ cu_n (k' := k) (extra := extra) u := by
      cases t'
      · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨0, by omega⟩
      · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨0, by omega⟩
    have h13 : (if t' then cTopC m k extra else cBotC m k extra) ≠ cv_n (k' := k) (extra := extra) v := by
      cases t'
      · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
      · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
    have h23 : cu_n (k' := k) (extra := extra) u ≠ cv_n (k' := k) (extra := extra) v :=
      fun h => huv (Fin.ext (congrArg (Fin.val : Fin (NewN m k extra) → ℕ) h))
    refine triVec_eq_fun h12 h13 h23 ?_ (by rw [hbU]) ?_ ?_
    · by_cases hY0 : Y = 0
      · have hxa0 : x a = 0 := by dsimp [Y] at hY0; linarith
        rw [hxa0]; by_contra h
        rcases hsupi' _ h with heq | heq | heq
        · exact absurd hxa0 (heq ▸ h)
        · exact h12 (hbU.symm ▸ heq)
        · exact absurd hxc (heq ▸ h)
      · have ht' : t' = top := if_neg hY0; rw [ht']
    · by_contra h
      rcases hsupi' _ h with heq | heq | heq
      · have hY0 : Y ≠ 0 := by intro h0; dsimp [Y] at h0; exact absurd (by linarith : x a = 0) (heq ▸ h)
        have ht' : t' = top := if_neg hY0; rw [ht'] at h13; exact h13 heq.symm
      · exact h23 (hbU.symm ▸ heq).symm
      · exact absurd hxc (heq ▸ h)
    · intro z hz
      rcases hsupi' z hz with rfl | rfl | rfl
      · left; have ht' : t' = top := if_neg (by dsimp [Y]; linarith [lt_of_le_of_ne hx0 (Ne.symm hz)]); rw [ht']
      · exact Or.inr (Or.inl hbU.symm)
      · exact absurd hxc hz
  · have hxc_pos : 0 < x c := lt_of_le_of_ne hx2 (Ne.symm hxc)
    have hY_ne : Y ≠ 0 := by dsimp [Y]; linarith
    have ht' : t' = top := if_neg hY_ne
    have hXltKY : X < K * Y := by dsimp [X, Y]; nlinarith
    rw [if_neg (by intro h; dsimp [K] at hXltKY; linarith [h.1, hXltKY]),
      if_pos ⟨by dsimp [K] at hXltKY ⊢; exact hXltKY, by dsimp [X, Y, K]; nlinarith⟩]
    have h1 : 2 * (X - Y) / ((k : ℝ) + 1 - 1) = x a := by
      have : 2 * (X - Y) = x a * (K - 1) := by dsimp [X, Y]; ring
      rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, this]; exact mul_div_cancel_right₀ _ hKm1.ne'
    have h2 : ((k : ℝ) + 1 - 1 - X - ((k : ℝ) + 1 - 2) * Y) / ((k : ℝ) + 1 - 1) = x b := by
      have : K - 1 - X - (K - 2) * Y = x b * (K - 1) := by dsimp [X, Y]; nlinarith
      rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 - 2 = K - 2 from rfl, this]
      exact mul_div_cancel_right₀ _ hKm1.ne'
    have h3 : (((k : ℝ) + 1) * Y - X) / ((k : ℝ) + 1 - 1) = x c := by
      have : K * Y - X = x c * (K - 1) := by dsimp [X, Y]; ring
      rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 = K from rfl, this]
      exact mul_div_cancel_right₀ _ hKm1.ne'
    rw [ht', h1, h2, h3]
    exact triVec_eq_fun hab hac hbc rfl rfl rfl hsupi'

private lemma psiNew_phiNew_right {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {x : Fin (NewN m k extra) → ℝ} (h0 : ∀ z, 0 ≤ x z) (hsum : ∑ z, x z = 1) (top : Bool)
    (hsupi : ∀ z, x z ≠ 0 → z ∈ ({if top then cTopC m k extra else cBotC m k extra,
      if top then cL_n (extra := extra) u v ⟨k, by omega⟩ else cR_n (extra := extra) u v ⟨k, by omega⟩,
      if top then cL_n (extra := extra) u v ⟨k + 1, by omega⟩ else cR_n (extra := extra) u v ⟨k + 1, by omega⟩} : Finset _)) :
    psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) = x := by
  set K : ℝ := (k : ℝ) + 1
  have hK1 : (1 : ℝ) ≤ K - 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hKpos : 0 < K := by linarith
  have hKm1 : 0 < K - 1 := by linarith
  set ctr := if top then cTopC m k extra else cBotC m k extra
  set bdy : Fin (k + 2) → Fin (NewN m k extra) :=
    fun j => if top then cL_n (extra := extra) u v j else cR_n (extra := extra) u v j
  set a := ctr
  set b := bdy ⟨k, by omega⟩
  set c := bdy ⟨k + 1, by omega⟩
  have hab : a ≠ b := by
    dsimp only [a, b, ctr, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
    · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
  have hac : a ≠ c := by
    dsimp only [a, c, ctr, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
    · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
  have hbc : b ≠ c := by
    dsimp only [b, c, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cR_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
    · exact cL_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
  have hsum3 : x a + x b + x c = 1 := by rw [← sum_eq_triple hab hac hbc x hsupi, hsum]
  have hx0 : 0 ≤ x a := h0 a
  have hx1 : 0 ≤ x b := h0 b
  have hx2 : 0 ≤ x c := h0 c
  have hsupi' : ∀ z, x z ≠ 0 → z = a ∨ z = b ∨ z = c := fun z hz => by
    have := hsupi z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
  have hctr_pos : posNew (k := k) (extra := extra) u v ctr = (K / 2, if top then (1 : ℝ) / 2 else -(1 : ℝ) / 2) := by
    cases top <;> simp [ctr, posNew_cTopC, posNew_cBotC, K]
  have hbdy_pos : ∀ j : Fin (k + 2),
      posNew (k := k) (extra := extra) u v (bdy j) =
        ((j.val : ℝ), if j.val = 0 ∨ j.val = k + 1 then 0 else if top then 1 else -1) := by
    intro j; cases top <;> simp [bdy, posNew_cL huv, posNew_cR huv]
  have hX : (phiNew (k := k) (extra := extra) u v x).1 = x a * (K / 2) + x b * (K - 1) + x c * K := by
    unfold phiNew; dsimp only; rw [sum_of_support_triple hab hac hbc x _ hsupi]
    rw [show a = ctr from rfl, hctr_pos, hbdy_pos, hbdy_pos]
    simp [K]
  have hY : (phiNew (k := k) (extra := extra) u v x).2 =
      if top then x a / 2 + x b else -(x a / 2 + x b) := by
    unfold phiNew; dsimp only; rw [sum_of_support_triple hab hac hbc x _ hsupi]
    rw [show a = ctr from rfl, hctr_pos, hbdy_pos, hbdy_pos]
    cases top <;> simp [show k ≠ 0 by omega] <;> ring
  set X := x a * (K / 2) + x b * (K - 1) + x c * K
  set Y := x a / 2 + x b
  have hbranch : psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) =
      psiNewAux (extra := extra) hk u v (if Y = 0 then true else top) X Y := by
    unfold psiNew; rw [hX, hY]
    by_cases hY0 : Y = 0
    · simp [hY0]
    · have hpos : 0 < Y := lt_of_le_of_ne (by dsimp [Y]; linarith) (Ne.symm hY0)
      cases top <;> simp only [Bool.false_eq_true, hY0, ↓reduceIte, hpos.le, show ¬(0 ≤ -Y) by linarith, neg_neg]
  rw [hbranch]
  set t' : Bool := if Y = 0 then true else top
  unfold psiNewAux; dsimp only
  by_cases hxb : x b = 0
  · rw [if_pos ⟨by dsimp [X, Y]; nlinarith, by dsimp [X, Y]; nlinarith⟩]
    have h1 : 2 * Y = x a := by dsimp [Y]; linarith
    have h2 : 1 - X / ((k : ℝ) + 1) - Y = 0 := by
      have : X = (x a / 2 + x c) * K := by dsimp [X]; rw [hxb]; ring
      rw [this]; dsimp [K, Y]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; linarith
    have h3 : X / ((k : ℝ) + 1) - Y = x c := by
      have : X = (x a / 2 + x c) * K := by dsimp [X]; rw [hxb]; ring
      rw [this]; dsimp [K, Y]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; linarith
    rw [h1, h2, h3]
    have hcV : cv_n (k' := k) (extra := extra) v = c := by cases top <;> simp [c, bdy, cL_n, cR_n]
    have h12 : (if t' then cTopC m k extra else cBotC m k extra) ≠ cu_n (k' := k) (extra := extra) u := by
      cases t'
      · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨0, by omega⟩
      · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨0, by omega⟩
    have h13 : (if t' then cTopC m k extra else cBotC m k extra) ≠ cv_n (k' := k) (extra := extra) v := by
      cases t'
      · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
      · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
    have h23 : cu_n (k' := k) (extra := extra) u ≠ cv_n (k' := k) (extra := extra) v :=
      fun h => huv (Fin.ext (congrArg (Fin.val : Fin (NewN m k extra) → ℕ) h))
    refine triVec_eq_fun h12 h13 h23 ?_ ?_ (by rw [hcV]) ?_
    · by_cases hY0 : Y = 0
      · have hxa0 : x a = 0 := by dsimp [Y] at hY0; linarith
        rw [hxa0]; by_contra h
        rcases hsupi' _ h with heq | heq | heq
        · exact absurd hxa0 (heq ▸ h)
        · exact absurd hxb (heq ▸ h)
        · exact h13 (hcV.symm ▸ heq)
      · have ht' : t' = top := if_neg hY0; rw [ht']
    · by_contra h
      rcases hsupi' _ h with heq | heq | heq
      · have hY0 : Y ≠ 0 := by intro h0; dsimp [Y] at h0; exact absurd (by linarith : x a = 0) (heq ▸ h)
        have ht' : t' = top := if_neg hY0; rw [ht'] at h12; exact h12 heq.symm
      · exact absurd hxb (heq ▸ h)
      · exact h23 (hcV.symm ▸ heq)
    · intro z hz
      rcases hsupi' z hz with rfl | rfl | rfl
      · left; have ht' : t' = top := if_neg (by dsimp [Y]; linarith [lt_of_le_of_ne hx0 (Ne.symm hz)]); rw [ht']
      · exact absurd hxb hz
      · exact Or.inr (Or.inr hcV.symm)
  · have hxb_pos : 0 < x b := lt_of_le_of_ne hx1 (Ne.symm hxb)
    have hY_ne : Y ≠ 0 := by dsimp [Y]; linarith
    have ht' : t' = top := if_neg hY_ne
    have hXgt : K * (1 - Y) < X := by dsimp [X, Y]; nlinarith
    rw [if_neg (by intro h; dsimp [K] at hXgt; linarith [h.2])]
    by_cases hleft : X < ((k : ℝ) + 1) * Y ∧ X + ((k : ℝ) + 1 - 2) * Y ≤ (k : ℝ) + 1 - 1
    · have hxc0 : x c = 0 := by
        have h1 : X + (K - 2) * Y - (K - 1) = (K - 2) * x b + x c := by
          have hxa : x a = 1 - x b - x c := by linarith
          dsimp [X, Y]; rw [hxa]; ring
        have hK2 : 0 ≤ K - 2 := by dsimp [K]; linarith
        have hle0 : (K - 2) * x b + x c ≤ 0 := by
          dsimp [K] at h1 ⊢; linarith [h1, hleft.2]
        nlinarith
      have hK2_eq : K = 2 := by
        have h1 : X + (K - 2) * Y - (K - 1) = (K - 2) * x b := by
          have hxa : x a = 1 - x b := by linarith [hxc0]
          dsimp [X, Y]; rw [hxc0, hxa]; ring
        have hK2 : 0 ≤ K - 2 := by dsimp [K]; linarith
        have hle0 : (K - 2) * x b ≤ 0 := by dsimp [K] at h1 ⊢; linarith [h1, hleft.2]
        nlinarith [hxb_pos]
      have hk_eq1 : k = 1 := by
        have : (k : ℝ) = 1 := by dsimp [K] at hK2_eq; linarith
        exact_mod_cast this
      rw [if_pos hleft, ht']
      have hk1 : (k : ℝ) = 1 := by exact_mod_cast hk_eq1
      have h1 : 2 * (X - Y) / ((k : ℝ) + 1 - 1) = x a := by
        rw [hk1]; dsimp [X, Y]; rw [hK2_eq, hxc0]; norm_num; linarith
      have h2 : ((k : ℝ) + 1 - 1 - X - ((k : ℝ) + 1 - 2) * Y) / ((k : ℝ) + 1 - 1) = 0 := by
        rw [hk1]; dsimp [X, Y]; rw [hK2_eq, hxc0]; norm_num; linarith
      have h3 : (((k : ℝ) + 1) * Y - X) / ((k : ℝ) + 1 - 1) = x b := by
        rw [hk1]; dsimp [X, Y]; rw [hK2_eq, hxc0]; norm_num; linarith
      rw [h1, h2, h3]
      have hb1 : (if top then cL_n (extra := extra) u v ⟨1, by omega⟩ else cR_n (extra := extra) u v ⟨1, by omega⟩) = b := by
        simp [b, bdy, hk_eq1]
      have h12 : a ≠ (if top then cL_n (extra := extra) u v ⟨0, by omega⟩ else cR_n (extra := extra) u v ⟨0, by omega⟩) := by
        dsimp only [a, ctr]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
        · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
      have h23 : (if top then cL_n (extra := extra) u v ⟨0, by omega⟩ else cR_n (extra := extra) u v ⟨0, by omega⟩) ≠ b := by
        rw [← hb1]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact cR_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        · exact cL_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
      rw [hb1]
      refine triVec_eq_fun h12 hab h23 rfl ?_ rfl ?_
      · by_contra h; rcases hsupi' _ h with heq | heq | heq
        · exact h12 heq.symm
        · exact h23 heq
        · exact absurd hxc0 (heq ▸ h)
      · intro z hz; rcases hsupi' z hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact absurd hxc0 hz
    · rw [if_neg hleft, if_pos ⟨by dsimp [K] at hXgt; exact hXgt, by dsimp [X, Y, K]; nlinarith⟩, ht']
      have h1 : 2 * ((k : ℝ) + 1 - X - Y) / ((k : ℝ) + 1 - 1) = x a := by
        have : 2 * (K - X - Y) = x a * (K - 1) := by dsimp [X, Y]; nlinarith
        rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 = K from rfl, this]
        exact mul_div_cancel_right₀ _ hKm1.ne'
      have h2 : (X + ((k : ℝ) + 1) * Y - ((k : ℝ) + 1)) / ((k : ℝ) + 1 - 1) = x b := by
        have : X + K * Y - K = x b * (K - 1) := by dsimp [X, Y]; nlinarith
        rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 = K from rfl, this]
        exact mul_div_cancel_right₀ _ hKm1.ne'
      have h3 : (X - 1 - ((k : ℝ) + 1 - 2) * Y) / ((k : ℝ) + 1 - 1) = x c := by
        have : X - 1 - (K - 2) * Y = x c * (K - 1) := by dsimp [X, Y]; nlinarith
        rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 - 2 = K - 2 from rfl, this]
        exact mul_div_cancel_right₀ _ hKm1.ne'
      rw [h1, h2, h3]
      exact triVec_eq_fun hab hac hbc rfl rfl rfl hsupi'

set_option maxHeartbeats 400000 in
private lemma psiNew_phiNew_top {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {x : Fin (NewN m k extra) → ℝ} (h0 : ∀ z, 0 ≤ x z) (hsum : ∑ z, x z = 1)
    (top : Bool) (i : Fin (k + 1)) (hi1 : 1 ≤ i.val) (hik_lt : i.val < k)
    (hsupi : ∀ z, x z ≠ 0 → z ∈ ({if top then cTopC m k extra else cBotC m k extra,
      if top then cL_n (extra := extra) u v ⟨i.val, by omega⟩ else cR_n (extra := extra) u v ⟨i.val, by omega⟩,
      if top then cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩ else cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)) :
    psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) = x := by
  set K : ℝ := (k : ℝ) + 1
  have hK1 : (1 : ℝ) ≤ K - 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hKpos : 0 < K := by linarith
  have hKm1 : 0 < K - 1 := by linarith
  set ctr := if top then cTopC m k extra else cBotC m k extra
  set bdy : Fin (k + 2) → Fin (NewN m k extra) :=
    fun j => if top then cL_n (extra := extra) u v j else cR_n (extra := extra) u v j
  set a := ctr
  set b := bdy ⟨i.val, by omega⟩
  set c := bdy ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := by
    dsimp only [a, b, ctr, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
    · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
  have hac : a ≠ c := by
    dsimp only [a, c, ctr, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
    · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
  have hbc : b ≠ c := by
    dsimp only [b, c, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact cR_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
    · exact cL_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
  have hsum3 : x a + x b + x c = 1 := by rw [← sum_eq_triple hab hac hbc x hsupi, hsum]
  have hx0 : 0 ≤ x a := h0 a
  have hx1 : 0 ≤ x b := h0 b
  have hx2 : 0 ≤ x c := h0 c
  have hsupi' : ∀ z, x z ≠ 0 → z = a ∨ z = b ∨ z = c := fun z hz => by
    have := hsupi z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
  have hctr_pos : posNew (k := k) (extra := extra) u v ctr = (K / 2, if top then (1 : ℝ) / 2 else -(1 : ℝ) / 2) := by
    cases top <;> simp [ctr, posNew_cTopC, posNew_cBotC, K]
  have hbdy_pos : ∀ j : Fin (k + 2),
      posNew (k := k) (extra := extra) u v (bdy j) =
        ((j.val : ℝ), if j.val = 0 ∨ j.val = k + 1 then 0 else if top then 1 else -1) := by
    intro j; cases top <;> simp [bdy, posNew_cL huv, posNew_cR huv]
  have hi_real : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi1
  have hik_real : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hik_lt
  have hX : (phiNew (k := k) (extra := extra) u v x).1 =
      x a * (K / 2) + x b * (i.val : ℝ) + x c * ((i.val : ℝ) + 1) := by
    unfold phiNew; dsimp only; rw [sum_of_support_triple hab hac hbc x _ hsupi]
    rw [show a = ctr from rfl, hctr_pos, hbdy_pos, hbdy_pos]
    simp
  have hY : (phiNew (k := k) (extra := extra) u v x).2 =
      if top then 1 - x a / 2 else -(1 - x a / 2) := by
    unfold phiNew; dsimp only; rw [sum_of_support_triple hab hac hbc x _ hsupi]
    rw [show a = ctr from rfl, hctr_pos, hbdy_pos, hbdy_pos]
    cases top <;> simp only [Bool.false_eq_true, ↓reduceIte,
      show ¬(i.val = 0 ∨ i.val = k + 1) by omega,
      show ¬(i.val + 1 = 0 ∨ i.val + 1 = k + 1) by omega] <;> linarith
  set X := x a * (K / 2) + x b * (i.val : ℝ) + x c * ((i.val : ℝ) + 1)
  set Y := 1 - x a / 2
  have hYpos : 0 < Y := by dsimp [Y]; linarith
  have hYge : (1 : ℝ) / 2 ≤ Y := by dsimp [Y]; linarith
  have hbranch : psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) =
      psiNewAux (extra := extra) hk u v top X Y := by
    unfold psiNew; rw [hX, hY]
    cases top <;> simp only [Bool.false_eq_true, ↓reduceIte, hYpos.le, show ¬(0 ≤ -Y) by linarith, neg_neg]
  rw [hbranch]
  unfold psiNewAux; dsimp only
  by_cases hxa1 : x a = 1
  · have hxb0 : x b = 0 := by linarith
    have hxc0 : x c = 0 := by linarith
    have hXeq : X = K / 2 := by dsimp [X]; rw [hxa1, hxb0, hxc0]; ring
    have hYeq : Y = 1 / 2 := by dsimp [Y]; rw [hxa1]; ring
    rw [if_pos ⟨by rw [hXeq, hYeq]; dsimp [K]; linarith, by rw [hXeq, hYeq]; dsimp [K]; linarith⟩]
    rw [hXeq, hYeq, show 2 * ((1 : ℝ) / 2) = 1 by ring,
      show 1 - K / 2 / ((k : ℝ) + 1) - 1 / 2 = 0 by dsimp [K]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring,
      show K / 2 / ((k : ℝ) + 1) - 1 / 2 = 0 by dsimp [K]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring]
    have h12 : a ≠ cu_n (k' := k) (extra := extra) u := by
      dsimp only [a, ctr]; cases top
      · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨0, by omega⟩
      · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨0, by omega⟩
    have h13 : a ≠ cv_n (k' := k) (extra := extra) v := by
      dsimp only [a, ctr]; cases top
      · simpa [cR_n] using cBotC_ne_cR_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
      · simpa [cL_n] using cTopC_ne_cL_n (k := k) (extra := extra) huv ⟨k + 1, by omega⟩
    have h23 : cu_n (k' := k) (extra := extra) u ≠ cv_n (k' := k) (extra := extra) v :=
      fun h => huv (Fin.ext (congrArg (Fin.val : Fin (NewN m k extra) → ℕ) h))
    refine triVec_eq_fun h12 h13 h23 hxa1 ?_ ?_ ?_
    · by_contra h; rcases hsupi' _ h with heq | heq | heq
      · exact h12 heq.symm
      · exact absurd hxb0 (heq ▸ h)
      · exact absurd hxc0 (heq ▸ h)
    · by_contra h; rcases hsupi' _ h with heq | heq | heq
      · exact h13 heq.symm
      · exact absurd hxb0 (heq ▸ h)
      · exact absurd hxc0 (heq ▸ h)
    · intro z hz; rcases hsupi' z hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hxb0 hz
      · exact absurd hxc0 hz
  · have hxa_lt : x a < 1 := lt_of_le_of_ne (by linarith) hxa1
    have h2Y : 0 < 2 * Y - 1 := by dsimp [Y]; linarith
    have h2Y_eq : 2 * Y - 1 = x b + x c := by dsimp [Y]; linarith
    have hnot_bot : ¬ (((k : ℝ) + 1) * Y ≤ X ∧ X ≤ ((k : ℝ) + 1) * (1 - Y)) := by
      intro h; dsimp [K] at hKpos; nlinarith
    rw [if_neg hnot_bot]
    have hX_id : X - (1 - Y) * K = (i.val : ℝ) * (x b + x c) + x c := by
      dsimp [X, Y]; ring
    by_cases hleft_edge : i.val = 1 ∧ x c = 0
    · have hXeq : X = x a * (K / 2) + x b := by dsimp [X]; rw [hleft_edge.1, hleft_edge.2]; simp
      have hYeq : Y = x a / 2 + x b := by dsimp [Y]; linarith [hleft_edge.2]
      have hxb_pos : 0 < x b := by linarith [hleft_edge.2]
      have hleft : X < ((k : ℝ) + 1) * Y ∧ X + ((k : ℝ) + 1 - 2) * Y ≤ (k : ℝ) + 1 - 1 := by
        rw [hXeq, hYeq]; dsimp [K]; exact ⟨by nlinarith, by nlinarith⟩
      rw [if_pos hleft]
      have h1 : 2 * (X - Y) / ((k : ℝ) + 1 - 1) = x a := by
        have : 2 * (X - Y) = x a * (K - 1) := by rw [hXeq, hYeq]; ring
        rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, this]; exact mul_div_cancel_right₀ _ hKm1.ne'
      have h2 : ((k : ℝ) + 1 - 1 - X - ((k : ℝ) + 1 - 2) * Y) / ((k : ℝ) + 1 - 1) = 0 := by
        have hxb_eq : x b = 1 - x a := by linarith [hleft_edge.2]
        have : K - 1 - X - (K - 2) * Y = 0 := by rw [hXeq, hYeq, hxb_eq]; ring
        rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 - 2 = K - 2 from rfl, this, zero_div]
      have h3 : (((k : ℝ) + 1) * Y - X) / ((k : ℝ) + 1 - 1) = x b := by
        have : K * Y - X = x b * (K - 1) := by rw [hXeq, hYeq]; ring
        rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 = K from rfl, this]
        exact mul_div_cancel_right₀ _ hKm1.ne'
      rw [h1, h2, h3]
      have hb1 : (if top then cL_n (extra := extra) u v ⟨1, by omega⟩ else cR_n (extra := extra) u v ⟨1, by omega⟩) = b := by
        simp [b, bdy, hleft_edge.1]
      have h12 : a ≠ (if top then cL_n (extra := extra) u v ⟨0, by omega⟩ else cR_n (extra := extra) u v ⟨0, by omega⟩) := by
        dsimp only [a, ctr]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
        · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
      have h23 : (if top then cL_n (extra := extra) u v ⟨0, by omega⟩ else cR_n (extra := extra) u v ⟨0, by omega⟩) ≠ b := by
        rw [← hb1]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact cR_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        · exact cL_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
      rw [hb1]
      refine triVec_eq_fun h12 hab h23 rfl ?_ rfl ?_
      · by_contra h; rcases hsupi' _ h with heq | heq | heq
        · exact h12 heq.symm
        · exact h23 heq
        · exact absurd hleft_edge.2 (heq ▸ h)
      · intro z hz; rcases hsupi' z hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact absurd hleft_edge.2 hz
    · have hnot_left : ¬ (X < ((k : ℝ) + 1) * Y ∧ X + ((k : ℝ) + 1 - 2) * Y ≤ (k : ℝ) + 1 - 1) := by
        intro h
        have hval : X + (K - 2) * Y - (K - 1) = ((i.val : ℝ) - 1) * (x b + x c) + x c := by
          have := hX_id; dsimp [Y] at this ⊢; linarith
        have hge0 : 0 ≤ ((i.val : ℝ) - 1) * (x b + x c) := mul_nonneg (by linarith) (by linarith)
        have hxc0 : x c = 0 := by dsimp [K] at hval; linarith [h.2]
        have hprod0 : ((i.val : ℝ) - 1) * (x b + x c) = 0 := by dsimp [K] at hval; linarith [h.2]
        have hi_eq1 : (i.val : ℝ) = 1 := by
          rcases mul_eq_zero.mp hprod0 with h1 | h2
          · linarith
          · linarith
        exact hleft_edge ⟨by exact_mod_cast hi_eq1, hxc0⟩
      rw [if_neg hnot_left]
      by_cases hright_edge : i.val + 1 = k ∧ x b = 0
      · have hXeq : X = x a * (K / 2) + x c * (K - 1) := by
          dsimp [X]; rw [hright_edge.2]; simp only [zero_mul, add_zero]
          have : (i.val : ℝ) + 1 = K - 1 := by
            have : (i.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hright_edge.1
            dsimp [K]; linarith
          rw [this]
        have hYeq : Y = x a / 2 + x c := by dsimp [Y]; linarith [hright_edge.2]
        have hxc_pos : 0 < x c := by linarith [hright_edge.2]
        have hright : ((k : ℝ) + 1) * (1 - Y) < X ∧ 1 + ((k : ℝ) + 1 - 2) * Y ≤ X := by
          rw [hXeq, hYeq]; dsimp [K]; exact ⟨by nlinarith, by nlinarith⟩
        rw [if_pos hright]
        have hxc_eq : x c = 1 - x a := by linarith [hright_edge.2]
        have h1 : 2 * ((k : ℝ) + 1 - X - Y) / ((k : ℝ) + 1 - 1) = x a := by
          have : 2 * (K - X - Y) = x a * (K - 1) := by rw [hXeq, hYeq, hxc_eq]; ring
          rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 = K from rfl, this]
          exact mul_div_cancel_right₀ _ hKm1.ne'
        have h2 : (X + ((k : ℝ) + 1) * Y - ((k : ℝ) + 1)) / ((k : ℝ) + 1 - 1) = x c := by
          have : X + K * Y - K = x c * (K - 1) := by rw [hXeq, hYeq, show x a = 1 - x c by linarith]; ring
          rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 = K from rfl, this]
          exact mul_div_cancel_right₀ _ hKm1.ne'
        have h3 : (X - 1 - ((k : ℝ) + 1 - 2) * Y) / ((k : ℝ) + 1 - 1) = 0 := by
          have : X - 1 - (K - 2) * Y = 0 := by rw [hXeq, hYeq, hxc_eq]; ring
          rw [show (k : ℝ) + 1 - 1 = K - 1 from rfl, show (k : ℝ) + 1 - 2 = K - 2 from rfl, this, zero_div]
        rw [h1, h2, h3]
        have hck : (if top then cL_n (extra := extra) u v ⟨k, by omega⟩ else cR_n (extra := extra) u v ⟨k, by omega⟩) = c := by
          simp [c, bdy, hright_edge.1]
        have h13 : a ≠ (if top then cL_n (extra := extra) u v ⟨k + 1, by omega⟩ else cR_n (extra := extra) u v ⟨k + 1, by omega⟩) := by
          dsimp only [a, ctr]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
          · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
        have h23 : c ≠ (if top then cL_n (extra := extra) u v ⟨k + 1, by omega⟩ else cR_n (extra := extra) u v ⟨k + 1, by omega⟩) := by
          rw [← hck]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact cR_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          · exact cL_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
        rw [hck]
        refine triVec_eq_fun hac h13 h23 rfl rfl ?_ ?_
        · by_contra h; rcases hsupi' _ h with heq | heq | heq
          · exact h13 heq.symm
          · exact absurd hright_edge.2 (heq ▸ h)
          · exact h23 heq.symm
        · intro z hz; rcases hsupi' z hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hright_edge.2 hz
          · exact Or.inr (Or.inl rfl)
      · have hnot_right : ¬ (((k : ℝ) + 1) * (1 - Y) < X ∧ 1 + ((k : ℝ) + 1 - 2) * Y ≤ X) := by
          intro h
          have hval : 1 + (K - 2) * Y - X = ((k : ℝ) - ((i.val : ℝ) + 1)) * (x b + x c) + x b := by
            have hK : K = (k : ℝ) + 1 := rfl
            nlinarith [hX_id, hK, h2Y_eq]
          have hge0 : 0 ≤ ((k : ℝ) - ((i.val : ℝ) + 1)) * (x b + x c) := mul_nonneg (by linarith) (by linarith)
          have hxb0 : x b = 0 := by
            rw [show K = (k : ℝ) + 1 from rfl] at hval; linarith [h.2]
          have hprod0 : ((k : ℝ) - ((i.val : ℝ) + 1)) * (x b + x c) = 0 := by
            rw [show K = (k : ℝ) + 1 from rfl] at hval; linarith [h.2]
          have hik_eq : (i.val : ℝ) + 1 = (k : ℝ) := by
            rcases mul_eq_zero.mp hprod0 with h1 | h2
            · linarith
            · linarith
          exact hright_edge ⟨by exact_mod_cast hik_eq, hxb0⟩
        rw [if_neg hnot_right]
        set s : ℝ := (X - (1 - Y) * ((k : ℝ) + 1)) / (2 * Y - 1)
        have hs_eq : s = (i.val : ℝ) + x c / (x b + x c) := by
          dsimp [s]; rw [show (k : ℝ) + 1 = K from rfl, hX_id, h2Y_eq]
          field_simp [show x b + x c ≠ 0 by linarith]
        have hs_def : (X - (1 - Y) * ((k : ℝ) + 1)) / (2 * Y - 1) = s := rfl
        by_cases hxb0 : x b = 0
        · have hi1_lt : i.val + 1 < k := by
            by_contra h; exact hright_edge ⟨by omega, hxb0⟩
          have hs_val : s = ((i.val + 1 : ℕ) : ℝ) := by
            rw [hs_eq, hxb0, zero_add, div_self (by linarith)]; push_cast; ring
          have hfl : ⌊s⌋₊ = i.val + 1 := by rw [hs_val]; exact Nat.floor_natCast _
          have hi_min : min (k - 1) (max 1 ⌊s⌋₊) = i.val + 1 := by rw [hfl]; omega
          have h1 : 2 * (1 - Y) = x a := by dsimp [Y]; linarith
          have h2 : (2 * Y - 1) * (((i.val + 1 : ℕ) : ℝ) + 1 - s) = x c := by rw [hs_val]; linarith
          have h3 : (2 * Y - 1) * (s - ((i.val + 1 : ℕ) : ℝ)) = 0 := by rw [hs_val]; ring
          simp only [hs_def, hi_min]
          rw [h1, h2, h3]
          have h13 : a ≠ (if top then cL_n (extra := extra) u v ⟨i.val + 1 + 1, by omega⟩
              else cR_n (extra := extra) u v ⟨i.val + 1 + 1, by omega⟩) := by
            dsimp only [a, ctr]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact cBotC_ne_cR_n (k := k) (extra := extra) huv _
            · exact cTopC_ne_cL_n (k := k) (extra := extra) huv _
          have h23 : c ≠ (if top then cL_n (extra := extra) u v ⟨i.val + 1 + 1, by omega⟩
              else cR_n (extra := extra) u v ⟨i.val + 1 + 1, by omega⟩) := by
            dsimp only [c, bdy]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact cR_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
            · exact cL_n_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
          refine triVec_eq_fun hac h13 h23 rfl rfl ?_ ?_
          · by_contra h; rcases hsupi' _ h with heq | heq | heq
            · exact h13 heq.symm
            · exact absurd hxb0 (heq ▸ h)
            · exact h23 heq.symm
          · intro z hz; rcases hsupi' z hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hxb0 hz
            · exact Or.inr (Or.inl rfl)
        · have hxb_pos : 0 < x b := lt_of_le_of_ne hx1 (Ne.symm hxb0)
          have hs_ge : (i.val : ℝ) ≤ s := by
            rw [hs_eq]; linarith [div_nonneg hx2 (show 0 ≤ x b + x c by linarith)]
          have hs_lt : s < (i.val : ℝ) + 1 := by
            rw [hs_eq]; have : x c / (x b + x c) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
          have hfl : ⌊s⌋₊ = i.val := nat_floor_eq_of_bounds hs_ge hs_lt
          have hi_min : min (k - 1) (max 1 ⌊s⌋₊) = i.val := by rw [hfl]; omega
          have hmul_s : (2 * Y - 1) * s = (i.val : ℝ) * (x b + x c) + x c := by
            dsimp [s]; rw [mul_div_cancel₀ _ h2Y.ne', show (k : ℝ) + 1 = K from rfl, hX_id]
          simp only [hs_def, hi_min]
          rw [show 2 * (1 - Y) = x a by dsimp [Y]; linarith,
            show (2 * Y - 1) * ((i.val : ℝ) + 1 - s) = x b by nlinarith,
            show (2 * Y - 1) * (s - (i.val : ℝ)) = x c by nlinarith]
          exact triVec_eq_fun hab hac hbc rfl rfl rfl hsupi'

private lemma psiNew_phiNew {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {x : Fin (NewN m k extra) → ℝ} (hx : x ∈ RealSet (newStrip (k := k) (extra := extra) u v)) :
    psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) = x := by
  obtain ⟨h0, hsum, f, hf, hsup⟩ := hx
  have hside : ∀ (top : Bool) (i : Fin (k + 1)),
      (∀ z, x z ≠ 0 → z ∈ ({if top then cTopC m k extra else cBotC m k extra,
        if top then cL_n (extra := extra) u v ⟨i.val, by omega⟩ else cR_n (extra := extra) u v ⟨i.val, by omega⟩,
        if top then cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩ else cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)) →
      psiNew (extra := extra) hk u v (phiNew (k := k) (extra := extra) u v x) = x := by
    intro top i hsupi
    by_cases hi0 : i.val = 0
    · exact psiNew_phiNew_left hk huv h0 hsum top (by simpa [hi0] using hsupi)
    · by_cases hik : i.val = k
      · exact psiNew_phiNew_right hk huv h0 hsum top (by simpa [hik] using hsupi)
      · exact psiNew_phiNew_top hk huv h0 hsum top i (by omega) (by have := i.isLt; omega) hsupi
  simp only [newStrip, cTtop_n, cTbot_n, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and] at hf
  rcases hf with (rfl | ⟨i, rfl⟩) | (rfl | ⟨i, rfl⟩)
  · exact psiNew_phiNew_bot hk huv h0 hsum true hsup
  · exact hside true i hsup
  · exact psiNew_phiNew_bot hk huv h0 hsum false hsup
  · exact hside false i hsup

-- ============================================================================
-- Part 3: Homeomorphisms via compact-to-T2 and the three boundary/arc identities
-- ============================================================================

private lemma continuous_phiOld {m k extra : ℕ} (u v : Fin m) :
    Continuous (phiOld (k := k) (extra := extra) u v) := by
  unfold phiOld
  exact Continuous.prodMk
    (continuous_finset_sum _ fun w _ => (continuous_apply w).mul continuous_const)
    (continuous_finset_sum _ fun w _ => (continuous_apply w).mul continuous_const)

private lemma continuous_phiNew {m k extra : ℕ} (u v : Fin m) :
    Continuous (phiNew (k := k) (extra := extra) u v) := by
  unfold phiNew
  exact Continuous.prodMk
    (continuous_finset_sum _ fun z _ => (continuous_apply z).mul continuous_const)
    (continuous_finset_sum _ fun z _ => (continuous_apply z).mul continuous_const)

private noncomputable def homeoOld {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v) :
    RealSet (cTin (k' := k) (extra := extra) u v) ≃ₜ Disk k :=
  haveI : CompactSpace (RealSet (cTin (k' := k) (extra := extra) u v)) :=
    isCompact_iff_compactSpace.mp (isCompact_realSet _)
  let e : RealSet (cTin (k' := k) (extra := extra) u v) ≃ Disk k :=
    { toFun := fun y => ⟨phiOld (k := k) (extra := extra) u v y.1, phiOld_mem_disk hk huv y.2⟩
      invFun := fun p => ⟨psiOld (extra := extra) hk u v p.1, (psiOld_mem_and_phi hk huv p.2).1⟩
      left_inv := fun y => Subtype.ext (psiOld_phiOld hk huv y.2)
      right_inv := fun p => Subtype.ext (psiOld_mem_and_phi hk huv p.2).2 }
  Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuous_phiOld u v).comp continuous_subtype_val |>.subtype_mk _)

private noncomputable def homeoNew {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v) :
    RealSet (newStrip (k := k) (extra := extra) u v) ≃ₜ Disk k :=
  haveI : CompactSpace (RealSet (newStrip (k := k) (extra := extra) u v)) :=
    isCompact_iff_compactSpace.mp (isCompact_realSet _)
  let e : RealSet (newStrip (k := k) (extra := extra) u v) ≃ Disk k :=
    { toFun := fun x => ⟨phiNew (k := k) (extra := extra) u v x.1, phiNew_mem_disk hk huv x.2⟩
      invFun := fun p => ⟨psiNew (extra := extra) hk u v p.1, (psiNew_mem_and_phi hk huv p.2).1⟩
      left_inv := fun x => Subtype.ext (psiNew_phiNew hk huv x.2)
      right_inv := fun p => Subtype.ext (psiNew_mem_and_phi hk huv p.2).2 }
  Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuous_phiNew u v).comp continuous_subtype_val |>.subtype_mk _)

-- Boundary and arc compatibility lemmas

private lemma cRemap_cL₀ {m k extra : ℕ} (u v : Fin m) (i : Fin (k + 2)) :
    cRemap (k' := k) (extra := extra) u (cL₀ (extra := extra) u v i) =
      cL_n (extra := extra) u v i := by
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have hi : i.val < k + 2 := i.isLt
  apply Fin.ext
  by_cases h0 : i.val = 0
  · simp [cL₀, topBdry, h0, cRemap, show u.val < m + 2 * k + extra by omega, cL_n]
  · by_cases hk : i.val = k + 1
    · simp [cL₀, topBdry, h0, hk, cRemap, show v.val < m + 2 * k + extra by omega, cL_n]
    · simp [cL₀, topBdry, h0, hk, cRemap, show m + (i.val - 1) < m + 2 * k + extra by omega, cL_n]

private lemma cRemap_cR₀ {m k extra : ℕ} (u v : Fin m) (i : Fin (k + 2)) :
    cRemap (k' := k) (extra := extra) u (cR₀ (extra := extra) u v i) =
      cR_n (extra := extra) u v i := by
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have hi : i.val < k + 2 := i.isLt
  apply Fin.ext
  by_cases h0 : i.val = 0
  · simp [cR₀, botBdry, h0, cRemap, show u.val < m + 2 * k + extra by omega, cR_n]
  · by_cases hk : i.val = k + 1
    · simp [cR₀, botBdry, h0, hk, cRemap, show v.val < m + 2 * k + extra by omega, cR_n]
    · simp [cR₀, botBdry, h0, hk, cRemap, show m + k + (i.val - 1) < m + 2 * k + extra by omega, cR_n]

private lemma posOld_eq_posNew_of_lt {m k extra : ℕ} (u v : Fin m)
    (a₀ : Fin (OldN m k extra)) (a_n : Fin (NewN m k extra))
    (hlt : a₀.val < m + 2 * k + extra) (heq : a_n.val = a₀.val) :
    posOld (k := k) (extra := extra) u v a₀ = posNew (k := k) (extra := extra) u v a_n := by
  unfold posOld posNew
  rw [heq]
  by_cases h1 : a₀.val = u.val
  · simp [h1]
  by_cases h2 : a₀.val = v.val
  · simp [h1, h2]
  by_cases h3 : m ≤ a₀.val ∧ a₀.val < m + k
  · simp [h1, h2, h3]
  by_cases h4 : m + k ≤ a₀.val ∧ a₀.val < m + 2 * k
  · simp [h1, h2, h3, h4]
  simp [h1, h2, h3, h4, show ¬(m + 2 * k + extra ≤ a₀.val ∧ a₀.val < m + 2 * k + extra + k) by omega,
    show ¬(a₀.val = m + 2 * k + extra + 3) by omega, show ¬(a₀.val = m + 2 * k + extra + 4) by omega]

private lemma liftWeights_boundary_mem_and_phi {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {x : Fin (NewN m k extra) → ℝ} (hx : x ∈ RealSet (newStrip (k := k) (extra := extra) u v))
    (hb : newBoundary (k := k) (extra := extra) u v x) :
    liftWeights (k := k) (extra := extra) u x ∈ RealSet (cTin (k' := k) (extra := extra) u v) ∧
    phiOld (k := k) (extra := extra) u v (liftWeights (k := k) (extra := extra) u x) =
      phiNew (k := k) (extra := extra) u v x := by
  obtain ⟨h0, hsum, f, hf, hsup⟩ := hx
  have hctrTop : x (cTopC m k extra) = 0 := hb.1 (cTopC m k extra) (by simp [retainedNew, cTopC])
  have hctrBot : x (cBotC m k extra) = 0 := hb.1 (cBotC m k extra) (by simp [retainedNew, cBotC])
  -- Helper: given an edge {a₀, b₀} in cTin with cRemap a₀ = a_n, cRemap b₀ = b_n, a₀, b₀ < m + 2k + extra
  have hedge : ∀ (a₀ b₀ : Fin (OldN m k extra)) (t₀ : Finset (Fin (OldN m k extra))),
      a₀ ≠ b₀ → a₀.val < m + 2 * k + extra → b₀.val < m + 2 * k + extra →
      a₀ ∈ t₀ → b₀ ∈ t₀ → t₀ ∈ cTin (k' := k) (extra := extra) u v →
      (∀ z, x z ≠ 0 → z = cRemap (k' := k) (extra := extra) u a₀ ∨ z = cRemap (k' := k) (extra := extra) u b₀) →
      liftWeights (k := k) (extra := extra) u x ∈ RealSet (cTin (k' := k) (extra := extra) u v) ∧
      phiOld (k := k) (extra := extra) u v (liftWeights (k := k) (extra := extra) u x) =
        phiNew (k := k) (extra := extra) u v x := by
    intro a₀ b₀ t₀ hab ha_lt hb_lt ha_mem hb_mem ht₀ hsup2
    set a_n := cRemap (k' := k) (extra := extra) u a₀
    set b_n := cRemap (k' := k) (extra := extra) u b₀
    have ha_val : a_n.val = a₀.val := by simp [a_n, cRemap, ha_lt]
    have hb_val : b_n.val = b₀.val := by simp [b_n, cRemap, hb_lt]
    have hab_n : a_n ≠ b_n := fun h => hab (Fin.ext (by rw [← ha_val, ← hb_val]; exact congrArg Fin.val h))
    have hpos_a : posOld (k := k) (extra := extra) u v a₀ = posNew (k := k) (extra := extra) u v a_n :=
      posOld_eq_posNew_of_lt u v a₀ a_n ha_lt ha_val
    have hpos_b : posOld (k := k) (extra := extra) u v b₀ = posNew (k := k) (extra := extra) u v b_n :=
      posOld_eq_posNew_of_lt u v b₀ b_n hb_lt hb_val
    have hlift_sup : ∀ w, liftWeights (k := k) (extra := extra) u x w ≠ 0 → w = a₀ ∨ w = b₀ := by
      intro w hw
      by_cases hr : retainedOld w
      · simp only [liftWeights, if_pos hr] at hw
        rcases hsup2 _ hw with heq | heq
        · left
          by_cases hw_lt : w.val < m + 2 * k + extra
          · exact Fin.ext (by have := congrArg Fin.val heq; simp [cRemap, hw_lt, ha_val] at this; exact this)
          · have := congrArg Fin.val heq
            have hw2 : m + 2 * k + extra + k ≤ w.val := hr.resolve_left hw_lt
            simp [cRemap, hw_lt, hw2, ha_val] at this; omega
        · right
          by_cases hw_lt : w.val < m + 2 * k + extra
          · exact Fin.ext (by have := congrArg Fin.val heq; simp [cRemap, hw_lt, hb_val] at this; exact this)
          · have := congrArg Fin.val heq
            have hw2 : m + 2 * k + extra + k ≤ w.val := hr.resolve_left hw_lt
            simp [cRemap, hw_lt, hw2, hb_val] at this; omega
      · simp [liftWeights, hr] at hw
    have hsum_eq : ∀ (g₀ : Fin (OldN m k extra) → ℝ) (g_n : Fin (NewN m k extra) → ℝ),
        g₀ a₀ = g_n a_n → g₀ b₀ = g_n b_n →
        ∑ w, liftWeights (k := k) (extra := extra) u x w * g₀ w = ∑ z, x z * g_n z := by
      intro g₀ g_n hga hgb
      have h1 : ∑ w, liftWeights (k := k) (extra := extra) u x w * g₀ w =
          liftWeights (k := k) (extra := extra) u x a₀ * g₀ a₀ +
          liftWeights (k := k) (extra := extra) u x b₀ * g₀ b₀ := by
        have hsub : ∑ w, liftWeights (k := k) (extra := extra) u x w * g₀ w =
            ∑ w ∈ ({a₀, b₀} : Finset _), liftWeights (k := k) (extra := extra) u x w * g₀ w := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
          have : liftWeights (k := k) (extra := extra) u x w = 0 := by
            by_contra h; rcases hlift_sup w h with rfl | rfl <;> simp at hw
          simp [this]
        rw [hsub, Finset.sum_pair hab]
      have h2 : ∑ z, x z * g_n z = x a_n * g_n a_n + x b_n * g_n b_n := by
        have hsub : ∑ z, x z * g_n z = ∑ z ∈ ({a_n, b_n} : Finset _), x z * g_n z := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          have : x z = 0 := by by_contra h; rcases hsup2 z h with rfl | rfl <;> simp at hz
          simp [this]
        rw [hsub, Finset.sum_pair hab_n]
      rw [h1, h2, hga, hgb]
      simp [liftWeights, retainedOld, ha_lt, hb_lt, a_n, b_n]
    refine ⟨⟨fun w => by unfold liftWeights; split_ifs; exacts [h0 _, le_refl 0], ?_, t₀, ht₀, ?_⟩, ?_⟩
    · have h1 := hsum_eq (fun _ => 1) (fun _ => 1) rfl rfl
      simp only [mul_one] at h1
      exact h1.trans hsum
    · intro w hw; rcases hlift_sup w hw with rfl | rfl; exacts [ha_mem, hb_mem]
    · unfold phiOld phiNew
      exact Prod.ext
        (hsum_eq _ _ (congrArg Prod.fst hpos_a) (congrArg Prod.fst hpos_b))
        (hsum_eq _ _ (congrArg Prod.snd hpos_a) (congrArg Prod.snd hpos_b))
  have hlt_L : ∀ i : Fin (k + 2), (cL₀ (k' := k) (extra := extra) u v i).val < m + 2 * k + extra := by
    intro i; have hu := u.isLt; have hv := v.isLt; have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [cL₀, topBdry, h0]; omega
    · by_cases hk' : i.val = k + 1
      · simp [cL₀, topBdry, h0, hk']; omega
      · simp [cL₀, topBdry, h0, hk']; omega
  have hlt_R : ∀ i : Fin (k + 2), (cR₀ (k' := k) (extra := extra) u v i).val < m + 2 * k + extra := by
    intro i; have hu := u.isLt; have hv := v.isLt; have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [cR₀, botBdry, h0]; omega
    · by_cases hk' : i.val = k + 1
      · simp [cR₀, botBdry, h0, hk']; omega
      · simp [cR₀, botBdry, h0, hk']; omega
  simp only [newStrip, cTtop_n, cTbot_n, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and] at hf
  rcases hf with (rfl | ⟨i, rfl⟩) | (rfl | ⟨i, rfl⟩)
  · -- {cTopC, u, v}, and x u = 0 ∨ x v = 0, x cTopC = 0!
    rcases hb.2 with hxu | hxv
    · -- Pure vertex v: supported on {cL₀ (k+1), cL₀ k}
      refine hedge (cL₀ (extra := extra) u v ⟨k, by omega⟩) (cL₀ (extra := extra) u v ⟨k + 1, by omega⟩)
        (cTopB₀ (extra := extra) u v ⟨k - 1, by omega⟩)
        (cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)) (hlt_L _) (hlt_L _)
        (by simp [cTopB₀, show k - 1 + 1 = k by omega]) (by simp [cTopB₀, show k - 1 + 2 = k + 1 by omega])
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ?_
      intro z hz
      have := hsup z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hctrTop hz
      · exact absurd hxu hz
      · right; rw [cRemap_cL₀]; simp [cL_n]
    · -- Pure vertex u: supported on {cL₀ 0, cL₀ 1}
      refine hedge (cQ₀ (extra := extra) u v ⟨0, by omega⟩) (cL₀ (extra := extra) u v ⟨1, by omega⟩)
        (cTopA₀ (extra := extra) u v ⟨0, by omega⟩)
        (cQ₀_ne_cL₀_of_ne huv (by change 0 ≠ 1; omega)) (by simpa [cQ₀, polyVert] using show u.val < m + 2 * k + extra by have := u.isLt; omega) (hlt_L _)
        (by simp [cTopA₀]) (by simp [cTopA₀])
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ?_
      intro z hz
      have := hsup z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hctrTop hz
      · left; have hu' : u.val < m + 2 * k + extra := by have := u.isLt; omega
        apply Fin.ext; simp [cRemap, cQ₀, polyVert, hu', cu_n]
      · exact absurd hxv hz
  · -- {cTopC, cL_n i, cL_n (i+1)}
    by_cases hi0 : i.val = 0
    · refine hedge (cQ₀ (extra := extra) u v ⟨0, by omega⟩) (cL₀ (extra := extra) u v ⟨1, by omega⟩)
        (cTopA₀ (extra := extra) u v ⟨0, by omega⟩)
        (cQ₀_ne_cL₀_of_ne huv (by change 0 ≠ 1; omega)) (by simpa [cQ₀, polyVert] using show u.val < m + 2 * k + extra by have := u.isLt; omega) (hlt_L _)
        (by simp [cTopA₀]) (by simp [cTopA₀])
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ?_
      intro z hz
      have := hsup z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hctrTop hz
      · left; have hu' : u.val < m + 2 * k + extra := by have := u.isLt; omega
        apply Fin.ext; simp [cRemap, cQ₀, polyVert, hu', cL_n, hi0, cu_n]
      · right; rw [cRemap_cL₀]; simp [hi0]
    · have hi1 : 1 ≤ i.val := by omega
      have hi_lt : i.val < k + 1 := i.isLt
      refine hedge (cL₀ (extra := extra) u v ⟨i.val, by omega⟩) (cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩)
        (cTopB₀ (extra := extra) u v ⟨i.val - 1, by omega⟩)
        (cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)) (hlt_L _) (hlt_L _)
        (by simp [cTopB₀, show i.val - 1 + 1 = i.val by omega])
        (by simp [cTopB₀, show i.val - 1 + 2 = i.val + 1 by omega])
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ?_
      intro z hz
      have := hsup z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hctrTop hz
      · left; rw [cRemap_cL₀]
      · right; rw [cRemap_cL₀]
  · -- {cBotC, u, v}, and x u = 0 ∨ x v = 0, x cBotC = 0!
    rcases hb.2 with hxu | hxv
    · refine hedge (cR₀ (extra := extra) u v ⟨k, by omega⟩) (cR₀ (extra := extra) u v ⟨k + 1, by omega⟩)
        (cBotD₀ (extra := extra) u v ⟨k - 1, by omega⟩)
        (cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)) (hlt_R _) (hlt_R _)
        (by simp [cBotD₀, show k - 1 + 1 = k by omega]) (by simp [cBotD₀, show k - 1 + 2 = k + 1 by omega])
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ?_
      intro z hz
      have := hsup z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hctrBot hz
      · exact absurd hxu hz
      · right; rw [cRemap_cR₀]; simp [cR_n]
    · refine hedge (cQ₀ (extra := extra) u v ⟨0, by omega⟩) (cR₀ (extra := extra) u v ⟨1, by omega⟩)
        (cBotC₀ (extra := extra) u v ⟨0, by omega⟩)
        (cQ₀_ne_cR₀_of_ne huv (by change 0 ≠ 1; omega)) (by simpa [cQ₀, polyVert] using show u.val < m + 2 * k + extra by have := u.isLt; omega) (hlt_R _)
        (by simp [cBotC₀]) (by simp [cBotC₀])
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ?_
      intro z hz
      have := hsup z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hctrBot hz
      · left; have hu' : u.val < m + 2 * k + extra := by have := u.isLt; omega
        apply Fin.ext; simp [cRemap, cQ₀, polyVert, hu', cu_n]
      · exact absurd hxv hz
  · -- {cBotC, cR_n i, cR_n (i+1)}
    by_cases hi0 : i.val = 0
    · refine hedge (cQ₀ (extra := extra) u v ⟨0, by omega⟩) (cR₀ (extra := extra) u v ⟨1, by omega⟩)
        (cBotC₀ (extra := extra) u v ⟨0, by omega⟩)
        (cQ₀_ne_cR₀_of_ne huv (by change 0 ≠ 1; omega)) (by simpa [cQ₀, polyVert] using show u.val < m + 2 * k + extra by have := u.isLt; omega) (hlt_R _)
        (by simp [cBotC₀]) (by simp [cBotC₀])
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ?_
      intro z hz
      have := hsup z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hctrBot hz
      · left; have hu' : u.val < m + 2 * k + extra := by have := u.isLt; omega
        apply Fin.ext; simp [cRemap, cQ₀, polyVert, hu', cR_n, hi0, cu_n]
      · right; rw [cRemap_cR₀]; simp [hi0]
    · have hi1 : 1 ≤ i.val := by omega
      have hi_lt : i.val < k + 1 := i.isLt
      refine hedge (cR₀ (extra := extra) u v ⟨i.val, by omega⟩) (cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩)
        (cBotD₀ (extra := extra) u v ⟨i.val - 1, by omega⟩)
        (cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)) (hlt_R _) (hlt_R _)
        (by simp [cBotD₀, show i.val - 1 + 1 = i.val by omega])
        (by simp [cBotD₀, show i.val - 1 + 2 = i.val + 1 by omega])
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))) ?_
      intro z hz
      have := hsup z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hctrBot hz
      · left; rw [cRemap_cR₀]
      · right; rw [cRemap_cR₀]

private lemma dropWeights_boundary_mem_and_phi {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    {y : Fin (OldN m k extra) → ℝ} (hy : y ∈ RealSet (cTin (k' := k) (extra := extra) u v))
    (hret : ∀ w, ¬ retainedOld w → y w = 0) :
    dropWeights (k := k) (extra := extra) u y ∈ RealSet (newStrip (k := k) (extra := extra) u v) ∧
    phiNew (k := k) (extra := extra) u v (dropWeights (k := k) (extra := extra) u y) =
      phiOld (k := k) (extra := extra) u v y := by
  obtain ⟨h0, hsum, f, hf, hsup⟩ := hy
  have hQ_zero : ∀ j : Fin (k + 2), 1 ≤ j.val → j.val ≤ k → y (cQ₀ (extra := extra) u v j) = 0 := by
    intro j hj1 hj2
    apply hret
    have hval : (cQ₀ (k' := k) (extra := extra) u v j).val = m + 2 * k + extra + (j.val - 1) := by
      simp [cQ₀, polyVert, show j.val ≠ 0 by omega, show j.val ≠ k + 1 by omega]
    simp only [retainedOld, hval, not_or]; constructor <;> omega
  -- Helper: given an edge {a₀, b₀} with a₀, b₀ < m + 2k + extra and cRemap a₀, cRemap b₀ in some t_n ∈ newStrip
  have hedge : ∀ (a₀ b₀ : Fin (OldN m k extra)) (t_n : Finset (Fin (NewN m k extra))),
      a₀ ≠ b₀ → a₀.val < m + 2 * k + extra → b₀.val < m + 2 * k + extra →
      cRemap (k' := k) (extra := extra) u a₀ ∈ t_n → cRemap (k' := k) (extra := extra) u b₀ ∈ t_n →
      t_n ∈ newStrip (k := k) (extra := extra) u v →
      (∀ w, y w ≠ 0 → w = a₀ ∨ w = b₀) →
      dropWeights (k := k) (extra := extra) u y ∈ RealSet (newStrip (k := k) (extra := extra) u v) ∧
      phiNew (k := k) (extra := extra) u v (dropWeights (k := k) (extra := extra) u y) =
        phiOld (k := k) (extra := extra) u v y := by
    intro a₀ b₀ t_n hab ha_lt hb_lt ha_mem hb_mem ht_n hsup2
    set a_n := cRemap (k' := k) (extra := extra) u a₀
    set b_n := cRemap (k' := k) (extra := extra) u b₀
    have ha_val : a_n.val = a₀.val := by simp [a_n, cRemap, ha_lt]
    have hb_val : b_n.val = b₀.val := by simp [b_n, cRemap, hb_lt]
    have hab_n : a_n ≠ b_n := fun h => hab (Fin.ext (by rw [← ha_val, ← hb_val]; exact congrArg Fin.val h))
    have hunmap_a : cUnmap (k' := k) (extra := extra) u a_n = a₀ := by
      apply Fin.ext; simp [cUnmap, ha_val, ha_lt]
    have hunmap_b : cUnmap (k' := k) (extra := extra) u b_n = b₀ := by
      apply Fin.ext; simp [cUnmap, hb_val, hb_lt]
    have hpos_a : posNew (k := k) (extra := extra) u v a_n = posOld (k := k) (extra := extra) u v a₀ :=
      (posOld_eq_posNew_of_lt u v a₀ a_n ha_lt ha_val).symm
    have hpos_b : posNew (k := k) (extra := extra) u v b_n = posOld (k := k) (extra := extra) u v b₀ :=
      (posOld_eq_posNew_of_lt u v b₀ b_n hb_lt hb_val).symm
    have hdrop_sup : ∀ z, dropWeights (k := k) (extra := extra) u y z ≠ 0 → z = a_n ∨ z = b_n := by
      intro z hz
      by_cases hr : retainedNew z
      · simp only [dropWeights, if_pos hr] at hz
        rcases hsup2 _ hz with heq | heq
        · left
          by_cases hz_lt : z.val < m + 2 * k + extra
          · exact Fin.ext (by have := congrArg Fin.val heq; simp [cUnmap, hz_lt] at this; rw [ha_val, ← this])
          · have := congrArg Fin.val heq; simp [cUnmap, hz_lt, show z.val < m + 2 * k + extra + 3 from hr] at this; omega
        · right
          by_cases hz_lt : z.val < m + 2 * k + extra
          · exact Fin.ext (by have := congrArg Fin.val heq; simp [cUnmap, hz_lt] at this; rw [hb_val, ← this])
          · have := congrArg Fin.val heq; simp [cUnmap, hz_lt, show z.val < m + 2 * k + extra + 3 from hr] at this; omega
      · simp [dropWeights, hr] at hz
    have hsum_eq : ∀ (g_n : Fin (NewN m k extra) → ℝ) (g₀ : Fin (OldN m k extra) → ℝ),
        g_n a_n = g₀ a₀ → g_n b_n = g₀ b₀ →
        ∑ z, dropWeights (k := k) (extra := extra) u y z * g_n z = ∑ w, y w * g₀ w := by
      intro g_n g₀ hga hgb
      have h1 : ∑ z, dropWeights (k := k) (extra := extra) u y z * g_n z =
          dropWeights (k := k) (extra := extra) u y a_n * g_n a_n +
          dropWeights (k := k) (extra := extra) u y b_n * g_n b_n := by
        have hsub : ∑ z, dropWeights (k := k) (extra := extra) u y z * g_n z =
            ∑ z ∈ ({a_n, b_n} : Finset _), dropWeights (k := k) (extra := extra) u y z * g_n z := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          have : dropWeights (k := k) (extra := extra) u y z = 0 := by
            by_contra h; rcases hdrop_sup z h with rfl | rfl <;> simp at hz
          simp [this]
        rw [hsub, Finset.sum_pair hab_n]
      have h2 : ∑ w, y w * g₀ w = y a₀ * g₀ a₀ + y b₀ * g₀ b₀ := by
        have hsub : ∑ w, y w * g₀ w = ∑ w ∈ ({a₀, b₀} : Finset _), y w * g₀ w := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
          have : y w = 0 := by by_contra h; rcases hsup2 w h with rfl | rfl <;> simp at hw
          simp [this]
        rw [hsub, Finset.sum_pair hab]
      rw [h1, h2, hga, hgb]
      simp [dropWeights, retainedNew, show a_n.val < m + 2 * k + extra + 3 by omega,
        show b_n.val < m + 2 * k + extra + 3 by omega, hunmap_a, hunmap_b]
    refine ⟨⟨fun z => by unfold dropWeights; split_ifs; exacts [h0 _, le_refl 0], ?_, t_n, ht_n, ?_⟩, ?_⟩
    · have h1 := hsum_eq (fun _ => 1) (fun _ => 1) rfl rfl
      simp only [mul_one] at h1
      exact h1.trans hsum
    · intro z hz; rcases hdrop_sup z hz with rfl | rfl; exacts [ha_mem, hb_mem]
    · unfold phiNew phiOld
      exact Prod.ext
        (hsum_eq _ _ (congrArg Prod.fst hpos_a) (congrArg Prod.fst hpos_b))
        (hsum_eq _ _ (congrArg Prod.snd hpos_a) (congrArg Prod.snd hpos_b))
  have hlt_L : ∀ i : Fin (k + 2), (cL₀ (k' := k) (extra := extra) u v i).val < m + 2 * k + extra := by
    intro i; have hu := u.isLt; have hv := v.isLt; have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [cL₀, topBdry, h0]; omega
    · by_cases hk' : i.val = k + 1
      · simp [cL₀, topBdry, h0, hk']; omega
      · simp [cL₀, topBdry, h0, hk']; omega
  have hlt_R : ∀ i : Fin (k + 2), (cR₀ (k' := k) (extra := extra) u v i).val < m + 2 * k + extra := by
    intro i; have hu := u.isLt; have hv := v.isLt; have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [cR₀, botBdry, h0]; omega
    · by_cases hk' : i.val = k + 1
      · simp [cR₀, botBdry, h0, hk']; omega
      · simp [cR₀, botBdry, h0, hk']; omega
  simp only [cTin, cTinTop, cTinBot, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hf
  rcases hf with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · -- cTopA₀ i = {Q_i, Q_{i+1}, L_{i+1}}; Q_{i+1} has weight 0 (and if i ≥ 1, Q_i has weight 0 too)
    have hi : i.val < k := i.isLt
    have hQ1 : y (cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩) = 0 := hQ_zero _ (by dsimp; omega) (by dsimp; omega)
    refine hedge (cL₀ (extra := extra) u v ⟨i.val, by omega⟩) (cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩)
      ({cTopC m k extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)
      (cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)) (hlt_L _) (hlt_L _)
      (by rw [cRemap_cL₀]; simp) (by rw [cRemap_cL₀]; simp)
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩))) ?_
    intro w hw
    have := hsup w hw; simp only [cTopA₀, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · by_cases hi0 : i.val = 0
      · left; simp [cQ₀, cL₀, polyVert, topBdry, hi0]
      · exact absurd (hQ_zero _ (by dsimp; omega) (by dsimp; omega)) hw
    · exact absurd hQ1 hw
    · right; rfl
  · -- cTopB₀ i = {Q_{i+1}, L_{i+2}, L_{i+1}}; Q_{i+1} has weight 0
    have hi : i.val < k := i.isLt
    have hQ1 : y (cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩) = 0 := hQ_zero _ (by dsimp; omega) (by dsimp; omega)
    refine hedge (cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩) (cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩)
      ({cTopC m k extra, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 2, by omega⟩} : Finset _)
      (cL₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)) (hlt_L _) (hlt_L _)
      (by rw [cRemap_cL₀]; simp) (by rw [cRemap_cL₀]; simp)
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩))) ?_
    intro w hw
    have := hsup w hw; simp only [cTopB₀, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd hQ1 hw
    · right; rfl
    · left; rfl
  · -- cBotC₀ i = {Q_{i+1}, Q_i, R_{i+1}}
    have hi : i.val < k := i.isLt
    have hQ1 : y (cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩) = 0 := hQ_zero _ (by dsimp; omega) (by dsimp; omega)
    refine hedge (cR₀ (extra := extra) u v ⟨i.val, by omega⟩) (cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩)
      ({cBotC m k extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _)
      (cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)) (hlt_R _) (hlt_R _)
      (by rw [cRemap_cR₀]; simp) (by rw [cRemap_cR₀]; simp)
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩))) ?_
    intro w hw
    have := hsup w hw; simp only [cBotC₀, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd hQ1 hw
    · by_cases hi0 : i.val = 0
      · left; simp [cQ₀, cR₀, polyVert, botBdry, hi0]
      · exact absurd (hQ_zero _ (by dsimp; omega) (by dsimp; omega)) hw
    · right; rfl
  · -- cBotD₀ i = {Q_{i+1}, R_{i+1}, R_{i+2}}
    have hi : i.val < k := i.isLt
    have hQ1 : y (cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩) = 0 := hQ_zero _ (by dsimp; omega) (by dsimp; omega)
    refine hedge (cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩) (cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩)
      ({cBotC m k extra, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 2, by omega⟩} : Finset _)
      (cR₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)) (hlt_R _) (hlt_R _)
      (by rw [cRemap_cR₀]; simp) (by rw [cRemap_cR₀]; simp)
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩))) ?_
    intro w hw
    have := hsup w hw; simp only [cBotD₀, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd hQ1 hw
    · left; rfl
    · right; rfl

private lemma oldArc_mem_and_phi {m k extra : ℕ} (hk : 1 ≤ k) {u v : Fin m} (huv : u ≠ v)
    (t : Set.Icc (0 : ℝ) 1) {x : Fin (NewN m k extra) → ℝ}
    (ha : onArc (k := k) (extra := extra) u v t x) :
    oldArc (k := k) (extra := extra) u v t ∈ RealSet (cTin (k' := k) (extra := extra) u v) ∧
    phiOld (k := k) (extra := extra) u v (oldArc (k := k) (extra := extra) u v t) =
      phiNew (k := k) (extra := extra) u v x := by
  set s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  set j : ℕ := min k ⌊s⌋₊
  set r : ℝ := s - (j : ℝ)
  have hs0 : 0 ≤ s := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  have hs_le : s ≤ ((k + 1 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg (k + 1))
    simpa [s] using this
  have hr0 : 0 ≤ r := by
    have hj_le : (j : ℝ) ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right k ⌊s⌋₊
    linarith [Nat.floor_le hs0]
  have hr1 : r ≤ 1 := by
    by_cases hfl : ⌊s⌋₊ < k
    · have hj_eq : j = ⌊s⌋₊ := by omega
      have hlt : s < (j : ℝ) + 1 := hj_eq ▸ Nat.lt_floor_add_one s
      linarith
    · have hj_eq : j = k := by omega
      have : (j : ℝ) = (k : ℝ) := by exact_mod_cast hj_eq
      push_cast at hs_le
      linarith
  set q0 := cQ₀ (k' := k) (extra := extra) u v ⟨j, by omega⟩
  set q1 := cQ₀ (k' := k) (extra := extra) u v ⟨j + 1, by omega⟩
  have hq01 : q0 ≠ q1 := cQ₀_ne_of_ne huv (by intro h; simp [Fin.ext_iff] at h)
  have hmem_face : ∃ f ∈ cTin (k' := k) (extra := extra) u v, q0 ∈ f ∧ q1 ∈ f := by
    by_cases hjk : j < k
    · refine ⟨cTopA₀ (extra := extra) u v ⟨j, hjk⟩,
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        by simp [cTopA₀, q0], by simp [cTopA₀, q1]⟩
    · have hj_eq : j = k := by omega
      refine ⟨cTopB₀ (extra := extra) u v ⟨k - 1, by omega⟩,
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        by simp [cTopB₀, q0, hj_eq, show k - 1 + 1 = k by omega], ?_⟩
      have hq1' : q1 = cL₀ (k' := k) (extra := extra) u v ⟨k + 1, by omega⟩ := by
        simpa [q1, hj_eq] using (cL₀_eq_cQ₀_last (k := k) (extra := extra) u v).symm
      rw [hq1']; simp [cTopB₀, show k - 1 + 2 = k + 1 by omega]
  have hsup_old : ∀ w, oldArc (k := k) (extra := extra) u v t w ≠ 0 → w ∈ ({q0, q1} : Finset _) := by
    intro w hw; unfold oldArc at hw; dsimp only at hw
    by_cases h0 : w = q0
    · simp [h0]
    by_cases h1 : w = q1
    · simp [h1]
    rw [if_neg h0, if_neg h1] at hw
    exact absurd rfl hw
  have hsum_old : ∀ g : Fin (OldN m k extra) → ℝ,
      ∑ w, oldArc (k := k) (extra := extra) u v t w * g w = (1 - r) * g q0 + r * g q1 := by
    intro g
    have hsub : ∑ w, oldArc (k := k) (extra := extra) u v t w * g w =
        ∑ w ∈ ({q0, q1} : Finset _), oldArc (k := k) (extra := extra) u v t w * g w := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
      have : oldArc (k := k) (extra := extra) u v t w = 0 := by by_contra h; exact hw (hsup_old w h)
      simp [this]
    rw [hsub, Finset.sum_pair hq01]
    unfold oldArc; dsimp only
    rw [if_pos rfl, if_neg hq01.symm, if_pos rfl]
  have hUV : cu_n (k' := k) (extra := extra) u ≠ cv_n (k' := k) (extra := extra) v :=
    fun h => huv (Fin.ext (congrArg (Fin.val : Fin (NewN m k extra) → ℕ) h))
  have hsum_new : ∀ g : Fin (NewN m k extra) → ℝ,
      ∑ z, x z * g z = (1 - t.1) * g (cu_n (k' := k) (extra := extra) u) +
        t.1 * g (cv_n (k' := k) (extra := extra) v) := by
    intro g
    have hsub : ∑ z, x z * g z =
        ∑ z ∈ ({cu_n (k' := k) (extra := extra) u, cv_n (k' := k) (extra := extra) v} : Finset _), x z * g z := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [ha.2.2 z hz.1 hz.2, zero_mul]
    rw [hsub, Finset.sum_pair hUV, ha.1, ha.2.1]
  obtain ⟨f, hf, hq0f, hq1f⟩ := hmem_face
  refine ⟨⟨fun w => by unfold oldArc; dsimp only; split_ifs <;> linarith, ?_, f, hf, fun w hw => by
    have := hsup_old w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exacts [hq0f, hq1f]⟩, ?_⟩
  · have := hsum_old (fun _ => 1); simpa using this
  · unfold phiOld phiNew
    rw [hsum_old, hsum_old, hsum_new, hsum_new,
      posOld_cQ huv, posOld_cQ huv, posNew_cu, posNew_cv huv]
    ext <;> dsimp [r, s] <;> push_cast <;> ring

private theorem prove_H2 :
    ∀ {m k extra : ℕ} (_ : 1 ≤ k) {u v : Fin m} (_ : u ≠ v),
      ∃ e : RealSet (newStrip (k := k) (extra := extra) u v) ≃ₜ
          RealSet (cTin (k' := k) (extra := extra) u v),
        (∀ x, newBoundary (k := k) (extra := extra) u v x.1 → (e x).1 = liftWeights u x.1) ∧
        (∀ y, (∀ w, ¬ retainedOld w → y.1 w = 0) → (e.symm y).1 = dropWeights u y.1) ∧
        (∀ t x, onArc (k := k) (extra := extra) u v t x.1 → (e x).1 = oldArc u v t) := by
  intro m k extra hk u v huv
  let hN := homeoNew (m := m) (k := k) (extra := extra) hk huv
  let hO := homeoOld (m := m) (k := k) (extra := extra) hk huv
  refine ⟨hN.trans hO.symm, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hmem, hphi⟩ := liftWeights_boundary_mem_and_phi hk huv x.2 hx
    have hEq : hO ⟨liftWeights (k := k) (extra := extra) u x.1, hmem⟩ = hN x :=
      Subtype.ext hphi
    have := congrArg (fun p => (hO.symm p).1) hEq
    simpa [Homeomorph.trans_apply] using this.symm
  · intro y hy
    obtain ⟨hmem, hphi⟩ := dropWeights_boundary_mem_and_phi hk huv y.2 hy
    have hEq : hN ⟨dropWeights (k := k) (extra := extra) u y.1, hmem⟩ = hO y :=
      Subtype.ext hphi
    have := congrArg (fun p => (hN.symm p).1) hEq
    simpa [Homeomorph.trans_apply] using this.symm
  · intro t x hx
    obtain ⟨hmem, hphi⟩ := oldArc_mem_and_phi hk huv t hx
    have hEq : hO ⟨oldArc (k := k) (extra := extra) u v t, hmem⟩ = hN x :=
      Subtype.ext hphi
    have := congrArg (fun p => (hO.symm p).1) hEq
    simpa [Homeomorph.trans_apply] using this.symm

end Mo424953H2

theorem OMA.solution :
    OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1.H2 :=
  @Mo424953H2.prove_H2

