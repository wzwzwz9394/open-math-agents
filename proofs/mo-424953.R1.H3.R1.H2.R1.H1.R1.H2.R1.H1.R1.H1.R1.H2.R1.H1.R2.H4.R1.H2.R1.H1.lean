import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open private OldChartData OldN RealSet moment oldVertex oldPath cQ₀ cTin cTinTop cTinBot
  cTopA₀ cTopB₀ cBotC₀ cBotD₀ q_position old_path_position pathPoint orient oldPath_value q_value
  from OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1
open Set
open scoped BigOperators Classical

namespace OMA.OldStrip

private noncomputable def mass {ι : Type*} (v : ι) (a : ℝ) (w : ι) : ℝ :=
  if w = v then a else 0

private theorem mass_zero {ι : Type*} (v w : ι) : mass v 0 w = 0 := by
  simp [mass]

private theorem weights3 {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → ℝ × ℝ)
    {x : ι → ℝ} {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : ∀ w, x w ≠ 0 → w ∈ ({a, b, c} : Finset ι))
    (h₁ : ∑ w, x w = 1) :
    x a + x b + x c = 1 ∧
    (∑ w, x w * (P w).1) = x a * (P a).1 + x b * (P b).1 + x c * (P c).1 ∧
    (∑ w, x w * (P w).2) = x a * (P a).2 + x b * (P b).2 + x c * (P c).2 ∧
    ∀ w, x w = mass a (x a) w + mass b (x b) w + mass c (x c) w := by
  have hz (w : ι) (hw : w ∉ ({a, b, c} : Finset ι)) : x w = 0 := by
    by_contra h
    exact hw (hs w h)
  have sum_on (f : ι → ℝ) (hf : ∀ w ∉ ({a, b, c} : Finset ι), f w = 0) :
      ∑ w, f w = f a + f b + f c := by
    calc
      ∑ w, f w = ∑ w ∈ ({a, b, c} : Finset ι), f w :=
        (Finset.sum_subset (Finset.subset_univ _) (fun w _ hw => hf w hw)).symm
      _ = _ := by simp [Finset.sum_insert, hab, hac, hbc, add_assoc]
  refine ⟨(sum_on x hz).symm.trans h₁, sum_on _ (fun w hw => by simp [hz w hw]),
    sum_on _ (fun w hw => by simp [hz w hw]), fun w => ?_⟩
  by_cases ha : w = a
  · subst w
    simp [mass, hab, hac]
  by_cases hb : w = b
  · subst w
    simp [mass, hab.symm, hbc]
  by_cases hc : w = c
  · subst w
    simp [mass, hac.symm, hbc.symm]
  rw [hz w (by simp [ha, hb, hc])]
  simp [mass, ha, hb, hc]

-- The two column masses are 1 - t and t. The diagonal assigns min t z
-- to the right rim, except in the last column where the right rim is absent.
private noncomputable def recoverWeights {ι : Type*} (Q : ℕ → ι) (L : Bool → ℕ → ι)
    (k j : ℕ) (side : Bool) (t z : ℝ) (w : ι) : ℝ :=
  let r := if j < k then min t z else 0
  let l := z - r
  mass (Q j) (1 - t - l) w + mass (Q (j + 1)) (t - r) w +
    mass (L side j) l w + mass (L side (j + 1)) r w

private theorem recoverWeights_a {ι : Type*} (Q : ℕ → ι) (L : Bool → ℕ → ι)
    {k j : ℕ} (hj : j < k) (side : Bool) {a b c : ℝ}
    (hs : a + b + c = 1) (hb : 0 ≤ b) (w : ι) :
    recoverWeights Q L k j side (b + c) c w =
      mass (Q j) a w + mass (Q (j + 1)) b w + mass (L side (j + 1)) c w := by
  simp only [recoverWeights, if_pos hj, min_eq_right (show c ≤ b + c by linarith), sub_self,
    mass_zero, sub_zero, add_zero]
  rw [show 1 - (b + c) = a by linarith, show b + c - c = b by ring]

private theorem recoverWeights_b {ι : Type*} (Q : ℕ → ι) (L : Bool → ℕ → ι)
    {k j : ℕ} (hj : j < k) (side : Bool) {a b c : ℝ}
    (hs : a + b + c = 1) (hb : 0 ≤ b) (w : ι) :
    recoverWeights Q L k j side c (b + c) w =
      mass (Q j) a w + mass (L side j) b w + mass (L side (j + 1)) c w := by
  simp only [recoverWeights, if_pos hj, min_eq_left (show c ≤ b + c by linarith), sub_self,
    mass_zero, add_zero]
  rw [show b + c - c = b by ring, show 1 - c - b = a by linarith]

private theorem recoverWeights_last {ι : Type*} (Q : ℕ → ι) (L : Bool → ℕ → ι)
    (k : ℕ) (side : Bool) {a b c : ℝ} (hs : a + b + c = 1) (w : ι) :
    recoverWeights Q L k k side c b w =
      mass (Q k) a w + mass (L side k) b w + mass (Q (k + 1)) c w := by
  simp only [recoverWeights, lt_irrefl, if_false, sub_zero, mass_zero, add_zero]
  rw [show 1 - c - b = a by linarith]
  ac_rfl

private theorem recoverWeights_zero {ι : Type*} (Q : ℕ → ι) (L : Bool → ℕ → ι)
    {k j : ℕ} (s s' : Bool) {t : ℝ} (ht : 0 ≤ t) (w : ι) :
    recoverWeights Q L k j s t 0 w = recoverWeights Q L k j s' t 0 w := by
  simp [recoverWeights, min_eq_right ht, mass_zero]

private theorem recoverWeights_glue {ι : Type*} (Q : ℕ → ι) (L : Bool → ℕ → ι)
    {k j : ℕ} (hj : j < k) (side : Bool) {z : ℝ}
    (h0 : 0 ≤ z) (h1 : z ≤ 1) (w : ι) :
    recoverWeights Q L k j side 1 z w = recoverWeights Q L k (j + 1) side 0 z w := by
  simp [recoverWeights, hj, min_eq_right h1, min_eq_left h0, mass_zero]

private def signedHeight (side : Bool) (z : ℝ) : ℝ := if side then z else -z

-- Different columns can give the same coordinate only at a shared edge.
-- Opposite sides agree only on the spine, where the rim weights vanish.
private theorem recoverWeights_unique {ι : Type*} (Q : ℕ → ι) (L : Bool → ℕ → ι)
    {k j j' : ℕ} (hj : j ≤ k) (hj' : j' ≤ k)
    (s s' : Bool) {t t' z z' : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (ht' : 0 ≤ t') (ht₁' : t' ≤ 1)
    (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hz' : 0 ≤ z')
    (hx : (j : ℝ) + t = (j' : ℝ) + t')
    (hy : signedHeight s z = signedHeight s' z') (w : ι) :
    recoverWeights Q L k j s t z w = recoverWeights Q L k j' s' t' z' w := by
  have sameSide {r r' : Bool} (hr : r = r') (hzz : z = z') :
      recoverWeights Q L k j r t z w = recoverWeights Q L k j' r' t' z' w := by
    subst r'
    subst z'
    rcases lt_trichotomy j j' with hlt | he | hgt
    · have hle : j + 1 ≤ j' := by omega
      have hleR : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast hle
      have heR : (j : ℝ) + 1 = (j' : ℝ) := by linarith
      have heN : j + 1 = j' := by exact_mod_cast heR
      have htEq : t = 1 := by linarith
      have htEq' : t' = 0 := by linarith
      rw [htEq, htEq', ← heN]
      exact recoverWeights_glue Q L (by omega) r hz hz₁ w
    · subst j'
      rw [show t = t' by linarith]
    · have hle : j' + 1 ≤ j := by omega
      have hleR : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hle
      have heR : (j' : ℝ) + 1 = (j : ℝ) := by linarith
      have heN : j' + 1 = j := by exact_mod_cast heR
      have htEq : t = 0 := by linarith
      have htEq' : t' = 1 := by linarith
      rw [htEq, htEq', ← heN]
      exact (recoverWeights_glue Q L (by omega) r hz hz₁ w).symm
  have hzz : z = z' := by
    cases s <;> cases s' <;> simp [signedHeight] at hy <;> linarith
  by_cases hs : s = s'
  · exact sameSide hs hzz
  · have hz0 : z = 0 := by
      cases s <;> cases s' <;> simp [signedHeight] at hy hs <;> linarith
    have hz0' : z' = 0 := hzz.symm.trans hz0
    calc
      _ = recoverWeights Q L k j' s t' z' w := sameSide rfl hzz
      _ = _ := by rw [hz0']; exact recoverWeights_zero Q L s s' ht' w

private def Fits {ι : Type*} [Fintype ι]
    (Q : ℕ → ι) (L : Bool → ℕ → ι) (k : ℕ) (P : ι → ℝ × ℝ)
    (x : ι → ℝ) (j : ℕ) (side : Bool) : Prop :=
  ∃ t z : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧
    (∑ w, x w * (P w).1) = (j : ℝ) + t ∧
    (∑ w, x w * (P w).2) = signedHeight side z ∧
    ∀ w, x w = recoverWeights Q L k j side t z w

private theorem read_a {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℕ → ι) (L : Bool → ℕ → ι) (P : ι → ℝ × ℝ)
    {x : ι → ℝ} (hx : ∀ w, 0 ≤ x w) (hsum : ∑ w, x w = 1)
    {k j : ℕ} (hj : j < k) (side : Bool)
    (ha : P (Q j) = ((j : ℝ), 0))
    (hb : P (Q (j + 1)) = ((j : ℝ) + 1, 0))
    (hc : P (L side (j + 1)) = ((j : ℝ) + 1, signedHeight side 1))
    (hs : ∀ w, x w ≠ 0 → w ∈ ({Q j, Q (j + 1), L side (j + 1)} : Finset ι)) :
    Fits Q L k P x j side := by
  let a := Q j
  let b := Q (j + 1)
  let c := L side (j + 1)
  change P a = _ at ha
  change P b = _ at hb
  change P c = _ at hc
  have hab : a ≠ b := by
    intro he
    have hp := congrArg P he
    rw [ha, hb] at hp
    have hcoord := congrArg Prod.fst hp
    simp at hcoord
  have hac : a ≠ c := by
    intro he
    have hp := congrArg P he
    rw [ha, hc] at hp
    have hcoord := congrArg Prod.fst hp
    simp at hcoord
  have hbc : b ≠ c := by
    intro he
    have hp := congrArg P he
    rw [hb, hc] at hp
    have hcoord := congrArg Prod.snd hp
    cases side <;> simp [signedHeight] at hcoord
  obtain ⟨hs₀, hs₁, hs₂, hmass⟩ := weights3 P hab hac hbc hs hsum
  have hxa := hx a
  have hxb := hx b
  have hxc := hx c
  refine ⟨x b + x c, x c, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hs₁, ha, hb, hc]
    dsimp only
    linear_combination (j : ℝ) * hs₀
  · rw [hs₂, ha, hb, hc]
    cases side <;> simp [signedHeight]
  · intro w
    rw [hmass]
    exact (recoverWeights_a Q L hj side hs₀ hxb w).symm

private theorem read_b {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℕ → ι) (L : Bool → ℕ → ι) (P : ι → ℝ × ℝ)
    {x : ι → ℝ} (hx : ∀ w, 0 ≤ x w) (hsum : ∑ w, x w = 1)
    {k j : ℕ} (hj : j < k) (side : Bool)
    (ha : P (Q j) = ((j : ℝ), 0))
    (hb : P (L side j) = ((j : ℝ), signedHeight side 1))
    (hc : P (L side (j + 1)) = ((j : ℝ) + 1, signedHeight side 1))
    (hs : ∀ w, x w ≠ 0 → w ∈ ({Q j, L side j, L side (j + 1)} : Finset ι)) :
    Fits Q L k P x j side := by
  let a := Q j
  let b := L side j
  let c := L side (j + 1)
  change P a = _ at ha
  change P b = _ at hb
  change P c = _ at hc
  have hab : a ≠ b := by
    intro he
    have hp := congrArg P he
    rw [ha, hb] at hp
    have hcoord := congrArg Prod.snd hp
    cases side <;> simp [signedHeight] at hcoord
  have hac : a ≠ c := by
    intro he
    have hp := congrArg P he
    rw [ha, hc] at hp
    have hcoord := congrArg Prod.fst hp
    simp at hcoord
  have hbc : b ≠ c := by
    intro he
    have hp := congrArg P he
    rw [hb, hc] at hp
    have hcoord := congrArg Prod.fst hp
    simp at hcoord
  obtain ⟨hs₀, hs₁, hs₂, hmass⟩ := weights3 P hab hac hbc hs hsum
  have hxa := hx a
  have hxb := hx b
  have hxc := hx c
  refine ⟨x c, x b + x c, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hs₁, ha, hb, hc]
    dsimp only
    linear_combination (j : ℝ) * hs₀
  · rw [hs₂, ha, hb, hc]
    cases side <;> simp [signedHeight] <;> ring
  · intro w
    rw [hmass]
    exact (recoverWeights_b Q L hj side hs₀ hxb w).symm

private theorem read_last {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℕ → ι) (L : Bool → ℕ → ι) (P : ι → ℝ × ℝ)
    {x : ι → ℝ} (hx : ∀ w, 0 ≤ x w) (hsum : ∑ w, x w = 1)
    {k j : ℕ} (he : j = k) (side : Bool)
    (ha : P (Q j) = ((j : ℝ), 0))
    (hb : P (L side j) = ((j : ℝ), signedHeight side 1))
    (hc : P (Q (j + 1)) = ((j : ℝ) + 1, 0))
    (hs : ∀ w, x w ≠ 0 → w ∈ ({Q j, L side j, Q (j + 1)} : Finset ι)) :
    Fits Q L k P x j side := by
  let a := Q j
  let b := L side j
  let c := Q (j + 1)
  change P a = _ at ha
  change P b = _ at hb
  change P c = _ at hc
  have hab : a ≠ b := by
    intro he
    have hp := congrArg P he
    rw [ha, hb] at hp
    have hcoord := congrArg Prod.snd hp
    cases side <;> simp [signedHeight] at hcoord
  have hac : a ≠ c := by
    intro he
    have hp := congrArg P he
    rw [ha, hc] at hp
    have hcoord := congrArg Prod.fst hp
    simp at hcoord
  have hbc : b ≠ c := by
    intro he
    have hp := congrArg P he
    rw [hb, hc] at hp
    have hcoord := congrArg Prod.fst hp
    simp at hcoord
  obtain ⟨hs₀, hs₁, hs₂, hmass⟩ := weights3 P hab hac hbc hs hsum
  have hxa := hx a
  have hxb := hx b
  have hxc := hx c
  refine ⟨x c, x b, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hs₁, ha, hb, hc]
    dsimp only
    linear_combination (j : ℝ) * hs₀
  · rw [hs₂, ha, hb, hc]
    cases side <;> simp [signedHeight]
  · intro w
    rw [hmass, ← he]
    exact (recoverWeights_last Q L j side hs₀ w).symm

private def stripIndex (k j : ℕ) : Fin (k + 2) :=
  ⟨j % (k + 2), Nat.mod_lt _ (by omega)⟩

private theorem stripIndex_lt {k j : ℕ} (h : j < k + 2) :
    stripIndex k j = ⟨j, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

private abbrev spine {m k extra : ℕ} (u v : Fin m) (j : ℕ) : Fin (OldN m k extra) :=
  cQ₀ (extra := extra) u v (stripIndex k j)

private abbrev rim {m k extra : ℕ} (u v : Fin m) (s : Bool) (j : ℕ) :
    Fin (OldN m k extra) :=
  oldPath (extra := extra) s u v (stripIndex k j)

private theorem spine_position {m k extra j : ℕ} {u v : Fin m}
    (huv : u ≠ v) (hj : j < k + 2) :
    oldVertex u v (spine (k := k) (extra := extra) u v j) = ((j : ℝ), 0) := by
  rw [spine, stripIndex_lt hj, q_position huv]

private theorem rim_position {m k extra j : ℕ} {u v : Fin m}
    (huv : u ≠ v) (s : Bool) (h₀ : 0 < j) (h₁ : j ≤ k) :
    oldVertex u v (rim (k := k) (extra := extra) u v s j) =
      ((j : ℝ), signedHeight s 1) := by
  rw [rim, stripIndex_lt (show j < k + 2 by omega), old_path_position s huv]
  have hne : j ≠ k + 1 := by omega
  cases s <;> simp [orient, pathPoint, signedHeight, h₀.ne', hne]

private theorem rim_end {m k extra : ℕ} (u v : Fin m) (s : Bool) :
    rim (k := k) (extra := extra) u v s (k + 1) = spine u v (k + 1) := by
  apply Fin.ext
  simp only [rim, spine, oldPath_value, q_value, stripIndex_lt (show k + 1 < k + 2 by omega)]
  simp

private theorem read_strip {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {x : Fin (OldN m k extra) → ℝ} (hx : x ∈ RealSet (cTin (k' := k) (extra := extra) u v)) :
    ∃ (j : ℕ) (s : Bool), j ≤ k ∧
      Fits (spine u v) (rim u v) k (oldVertex u v) x j s := by
  obtain ⟨h₀, hsum, f, hf, hs⟩ := hx
  simp only [cTin, cTinTop, cTinBot, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hf
  let Q := spine (k := k) (extra := extra) u v
  let L := rim (k := k) (extra := extra) u v
  have hQ {i : ℕ} (hi : i < k + 2) :
      oldVertex u v (Q i) = ((i : ℝ), 0) := spine_position huv hi
  have hL (s : Bool) {i : ℕ} (hpos : 0 < i) (hi : i ≤ k) :
      oldVertex u v (L s i) = ((i : ℝ), signedHeight s 1) := rim_position huv s hpos hi
  have takeA (i : Fin k) (s : Bool)
      (h : ∀ w, x w ≠ 0 → w ∈ ({Q i.val, Q (i.val + 1), L s (i.val + 1)} : Finset _)) :
      ∃ (j : ℕ) (s : Bool), j ≤ k ∧ Fits Q L k (oldVertex u v) x j s := by
    have hi := i.isLt
    have hq := hQ (i := i.val + 1) (by omega)
    have hl := hL s (i := i.val + 1) (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at hq hl
    exact ⟨i.val, s, hi.le, read_a Q L _ h₀ hsum hi s (hQ (by omega)) hq hl h⟩
  have takeB (i : Fin k) (s : Bool)
      (h : ∀ w, x w ≠ 0 → w ∈ ({Q (i.val + 1), L s (i.val + 1), L s (i.val + 2)} : Finset _)) :
      ∃ (j : ℕ) (s : Bool), j ≤ k ∧ Fits Q L k (oldVertex u v) x j s := by
    have hi := i.isLt
    let j := i.val + 1
    have hj : j ≤ k := by dsimp [j]; omega
    have hj₀ : 0 < j := by dsimp [j]; omega
    have ha := hQ (i := j) (by omega)
    have hb := hL s hj₀ hj
    change ∀ w, x w ≠ 0 → w ∈ ({Q j, L s j, L s (j + 1)} : Finset _) at h
    by_cases hh : j < k
    · have hc := hL s (i := j + 1) (by omega) (by omega)
      rw [Nat.cast_add, Nat.cast_one] at hc
      exact ⟨j, s, hj, read_b Q L _ h₀ hsum hh s ha hb hc h⟩
    · have he : j = k := by omega
      have hend : L s (j + 1) = Q (j + 1) :=
        show rim (extra := extra) u v s (j + 1) = spine u v (j + 1) by
          rw [he]
          exact rim_end u v s
      rw [hend] at h
      have hc := hQ (i := j + 1) (by omega)
      rw [Nat.cast_add, Nat.cast_one] at hc
      exact ⟨j, s, hj, read_last Q L _ h₀ hsum he s ha hb hc h⟩
  rcases hf with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
  all_goals
    have hi := i.isLt
    have hi₀ : i.val < k + 2 := by omega
    have hi₁ : i.val + 1 < k + 2 := by omega
    have hi₂ : i.val + 2 < k + 2 := by omega
  · apply takeA i true
    intro w hw
    specialize hs w hw
    simpa only [Q, L, spine, rim, stripIndex_lt hi₀, stripIndex_lt hi₁,
      oldPath, if_true, cTopA₀] using hs
  · apply takeB i true
    intro w hw
    specialize hs w hw
    simp only [Q, L, spine, rim, stripIndex_lt hi₁, stripIndex_lt hi₂, oldPath, if_true,
      cTopB₀, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    tauto
  · apply takeA i false
    intro w hw
    specialize hs w hw
    simp only [Q, L, spine, rim, stripIndex_lt hi₀, stripIndex_lt hi₁, oldPath,
      Bool.false_eq_true, if_false, cBotC₀, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    tauto
  · apply takeB i false
    intro w hw
    specialize hs w hw
    simpa only [Q, L, spine, rim, stripIndex_lt hi₁, stripIndex_lt hi₂,
      oldPath, Bool.false_eq_true, if_false, cBotD₀] using hs

end OMA.OldStrip

open OMA.OldStrip in
theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2_R1.H1 := by
  change OldChartData
  intro m k extra _ u v huv x hx y hy hxy
  obtain ⟨j, s, hj, t, z, ht, ht₁, hz, hz₁, hx₁, hx₂, hpx⟩ := read_strip huv hx
  obtain ⟨j', s', hj', t', z', ht', ht₁', hz', _, hy₁, hy₂, hpy⟩ := read_strip huv hy
  have he₁ : (j : ℝ) + t = (j' : ℝ) + t' :=
    hx₁.symm.trans ((congrArg Prod.fst hxy).trans hy₁)
  have he₂ : signedHeight s z = signedHeight s' z' :=
    hx₂.symm.trans ((congrArg Prod.snd hxy).trans hy₂)
  funext w
  rw [hpx, hpy]
  exact recoverWeights_unique _ _ hj hj' s s' ht ht₁ ht' ht₁' hz hz₁ hz' he₁ he₂ w
