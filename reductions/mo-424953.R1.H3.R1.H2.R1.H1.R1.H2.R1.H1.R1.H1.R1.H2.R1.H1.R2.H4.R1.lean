import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1

private abbrev IsInteriorVertex {m : ℕ} (S : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ S ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

private abbrev oneSkeleton {m : ℕ} (S : Finset (Finset (Fin m))) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m
private abbrev vA (M : ℕ) : Fin (M + 3) := ⟨M, by omega⟩
private abbrev vB (M : ℕ) : Fin (M + 3) := ⟨M + 1, by omega⟩
private abbrev vC (M : ℕ) : Fin (M + 3) := ⟨M + 2, by omega⟩
private abbrev outerTri (M : ℕ) : Finset (Fin (M + 3)) := {vA M, vB M, vC M}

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

private lemma cUnmap_cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3))
    (hw : w.val < (m + 2 * k' + extra) ∨ (m + 2 * k' + extra + k') ≤ w.val) :
    cUnmap (k' := k') (extra := extra) u (cRemap (k' := k') (extra := extra) u w) = w := by
  rcases hw with h1 | h2
  · have hr : cRemap (k' := k') (extra := extra) u w = ⟨w.val, by omega⟩ := by
      dsimp only [cRemap]; rw [dif_pos h1]
    rw [hr]; apply Fin.ext; dsimp only [cUnmap]; rw [dif_pos h1]
  · have h1 : ¬ w.val < (m + 2 * k' + extra) := by omega
    have hr : cRemap (k' := k') (extra := extra) u w =
        ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩ := by
      dsimp only [cRemap]; rw [dif_neg h1, dif_pos h2]
    rw [hr]; apply Fin.ext; dsimp only [cUnmap]
    rw [dif_neg (by omega), dif_pos (by have := w.isLt; omega)]; dsimp; omega

private lemma cRemap_cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5)))
    (hz : z.val < (m + 2 * k' + extra) + 3) :
    cRemap (k' := k') (extra := extra) u (cUnmap (k' := k') (extra := extra) u z) = z := by
  by_cases h1 : z.val < (m + 2 * k' + extra)
  · have hu : cUnmap (k' := k') (extra := extra) u z = ⟨z.val, by omega⟩ := by
      dsimp only [cUnmap]; rw [dif_pos h1]
    rw [hu]; apply Fin.ext; dsimp only [cRemap]; rw [dif_pos h1]
  · have hu : cUnmap (k' := k') (extra := extra) u z =
        ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩ := by
      dsimp only [cUnmap]; rw [dif_neg h1, dif_pos hz]
    rw [hu]; apply Fin.ext; dsimp only [cRemap]
    rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega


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

private theorem realUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : Finset (Finset ι)) : RealSet (F ∪ G) = RealSet F ∪ RealSet G := by
  ext x
  constructor
  · rintro ⟨h0, h1, t, ht, hs⟩
    rcases Finset.mem_union.mp ht with ht | ht
    · exact Or.inl ⟨h0, h1, t, ht, hs⟩
    · exact Or.inr ⟨h0, h1, t, ht, hs⟩
  · rintro (⟨h0, h1, t, ht, hs⟩ | ⟨h0, h1, t, ht, hs⟩)
    · exact ⟨h0, h1, t, Finset.mem_union_left _ ht, hs⟩
    · exact ⟨h0, h1, t, Finset.mem_union_right _ ht, hs⟩

private theorem sumRelabel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {r : α → β} {t : Finset α} (hr : Set.InjOn r (↑t : Set α))
    (x : α → ℝ) (y : β → ℝ)
    (hx : ∀ a, x a ≠ 0 → a ∈ t) (hy : ∀ b, y b ≠ 0 → b ∈ t.image r)
    (he : ∀ a ∈ t, y (r a) = x a) :
    ∑ b, y b = ∑ a, x a := by
  calc
    ∑ b, y b = ∑ b ∈ t.image r, y b := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
        by by_contra hn; exact hb (hy b hn)
    _ = ∑ a ∈ t, y (r a) := Finset.sum_image hr
    _ = ∑ a ∈ t, x a := Finset.sum_congr rfl he
    _ = ∑ a, x a := Finset.sum_subset (Finset.subset_univ _) fun a _ ha =>
      by by_contra hn; exact ha (hx a hn)

private theorem glueContinuous {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s t : Set A} {p q : Set B}
    (hs : IsClosed s) (ht : IsClosed t)
    (f : s ≃ₜ p) (g : t ≃ₜ q)
    (hg : ∀ (x : A) (hxs : x ∈ s) (hxt : x ∈ t), (f ⟨x, hxs⟩).1 = (g ⟨x, hxt⟩).1) :
    ∃ F : ↥(s ∪ t) → ↥(p ∪ q), Continuous F ∧
      (∀ (x : ↥(s ∪ t)) (hx : x.1 ∈ s), (F x).1 = (f ⟨x.1, hx⟩).1) ∧
      (∀ (x : ↥(s ∪ t)) (hx : x.1 ∈ t), (F x).1 = (g ⟨x.1, hx⟩).1) := by
  classical
  let F : ↥(s ∪ t) → ↥(p ∪ q) := fun x =>
    if h : x.1 ∈ s then ⟨(f ⟨x.1, h⟩).1, Or.inl (f ⟨x.1, h⟩).2⟩
    else
      let h' : x.1 ∈ t := x.2.resolve_left h
      ⟨(g ⟨x.1, h'⟩).1, Or.inr (g ⟨x.1, h'⟩).2⟩
  have hF₁ (x : ↥(s ∪ t)) (hx : x.1 ∈ s) : (F x).1 = (f ⟨x.1, hx⟩).1 := by
    simp only [F, dif_pos hx]
  have hF₂ (x : ↥(s ∪ t)) (hx : x.1 ∈ t) : (F x).1 = (g ⟨x.1, hx⟩).1 := by
    by_cases h : x.1 ∈ s
    · exact (hF₁ x h).trans (hg x.1 h hx)
    · simp only [F, dif_neg h]
  refine ⟨F, ?_, hF₁, hF₂⟩
  apply Continuous.subtype_mk
  let S : Set (↥(s ∪ t)) := Subtype.val ⁻¹' s
  let T : Set (↥(s ∪ t)) := Subtype.val ⁻¹' t
  have hS : ContinuousOn (fun x => (F x).1) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : S → s := fun x => ⟨x.1.1, x.2⟩
    have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hEq : (fun x : S => (F x.1).1) = fun x => (f (e x)).1 :=
      funext fun x => hF₁ x.1 x.2
    change Continuous (fun x : S => (F x.1).1)
    rw [hEq]
    exact continuous_subtype_val.comp (f.continuous.comp he)
  have hT : ContinuousOn (fun x => (F x).1) T := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : T → t := fun x => ⟨x.1.1, x.2⟩
    have he : Continuous e := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hEq : (fun x : T => (F x.1).1) = fun x => (g (e x)).1 :=
      funext fun x => hF₂ x.1 x.2
    change Continuous (fun x : T => (F x.1).1)
    rw [hEq]
    exact continuous_subtype_val.comp (g.continuous.comp he)
  have hU : S ∪ T = univ := eq_univ_iff_forall.mpr fun x => x.2
  exact continuousOn_univ.mp (hU ▸ hS.union_of_isClosed hT
    (hs.preimage continuous_subtype_val) (ht.preimage continuous_subtype_val))

private theorem glue {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s t : Set A} {p q : Set B}
    (hs : IsClosed s) (ht : IsClosed t) (hp : IsClosed p) (hq : IsClosed q)
    (f : s ≃ₜ p) (g : t ≃ₜ q)
    (he : ∀ (x : A) (hxs : x ∈ s) (hxt : x ∈ t), (f ⟨x, hxs⟩).1 = (g ⟨x, hxt⟩).1)
    (hei : ∀ (y : B) (hyp : y ∈ p) (hyq : y ∈ q),
      (f.symm ⟨y, hyp⟩).1 = (g.symm ⟨y, hyq⟩).1) :
    ∃ F : ↥(s ∪ t) ≃ₜ ↥(p ∪ q),
      (∀ (x : ↥(s ∪ t)) (hx : x.1 ∈ s), (F x).1 = (f ⟨x.1, hx⟩).1) ∧
      (∀ (x : ↥(s ∪ t)) (hx : x.1 ∈ t), (F x).1 = (g ⟨x.1, hx⟩).1) := by
  obtain ⟨F, hF, h₁, h₂⟩ := glueContinuous hs ht f g he
  obtain ⟨G, hG, h₃, h₄⟩ := glueContinuous hp hq f.symm g.symm hei
  refine ⟨⟨⟨F, G, ?_, ?_⟩, hF, hG⟩, h₁, h₂⟩
  · intro x
    apply Subtype.ext
    rcases x.2 with hx | hx
    · have hy : (F x).1 ∈ p := h₁ x hx ▸ (f ⟨x.1, hx⟩).2
      rw [h₃ _ hy]
      exact congrArg Subtype.val (congrArg f.symm (Subtype.ext (h₁ x hx)))
        |>.trans (congrArg Subtype.val (f.symm_apply_apply ⟨x.1, hx⟩))
    · have hy : (F x).1 ∈ q := h₂ x hx ▸ (g ⟨x.1, hx⟩).2
      rw [h₄ _ hy]
      exact congrArg Subtype.val (congrArg g.symm (Subtype.ext (h₂ x hx)))
        |>.trans (congrArg Subtype.val (g.symm_apply_apply ⟨x.1, hx⟩))
  · intro y
    apply Subtype.ext
    rcases y.2 with hy | hy
    · have hx : (G y).1 ∈ s := h₃ y hy ▸ (f.symm ⟨y.1, hy⟩).2
      rw [h₁ _ hx]
      exact congrArg Subtype.val (congrArg f (Subtype.ext (h₃ y hy)))
        |>.trans (congrArg Subtype.val (f.apply_symm_apply ⟨y.1, hy⟩))
    · have hx : (G y).1 ∈ t := h₄ y hy ▸ (g.symm ⟨y.1, hy⟩).2
      rw [h₂ _ hx]
      exact congrArg Subtype.val (congrArg g (Subtype.ext (h₄ y hy)))
        |>.trans (congrArg Subtype.val (g.apply_symm_apply ⟨y.1, hy⟩))

private abbrev OldN (m k extra : ℕ) := (m + 2 * k + extra + k) + 3
private abbrev NewN (m k extra : ℕ) := (m + 2 * k + extra + 5)

private abbrev retainedOld {m k extra : ℕ} (w : Fin (OldN m k extra)) : Prop :=
  w.val < (m + 2 * k + extra) ∨ (m + 2 * k + extra + k) ≤ w.val

private abbrev retainedNew {m k extra : ℕ} (z : Fin (NewN m k extra)) : Prop :=
  z.val < (m + 2 * k + extra) + 3

private theorem remap_retained {m k extra : ℕ} (u : Fin m) (w : Fin (OldN m k extra))
    (hw : retainedOld w) : retainedNew (cRemap (k' := k) (extra := extra) u w) := by
  rcases hw with h | h
  · change (cRemap (k' := k) (extra := extra) u w).val < _
    simp [cRemap, h]
    omega
  · by_cases h₁ : w.val < m + 2 * k + extra
    · change (cRemap (k' := k) (extra := extra) u w).val < _
      simp [cRemap, h₁]
      omega
    · change (cRemap (k' := k) (extra := extra) u w).val < _
      simp [cRemap, h₁, h]
      have hb : w.val < m + 2 * k + extra + k + 3 := w.isLt
      omega

private theorem unmap_retained {m k extra : ℕ} (u : Fin m) (z : Fin (NewN m k extra))
    (hz : retainedNew z) : retainedOld (cUnmap (k' := k) (extra := extra) u z) := by
  by_cases h : z.val < m + 2 * k + extra
  · exact Or.inl (by simpa [cUnmap, h] using h)
  · right
    simp [cUnmap, h, hz]

private abbrev liftWeights {m k extra : ℕ} (u : Fin m) (x : Fin (NewN m k extra) → ℝ)
    (w : Fin (OldN m k extra)) : ℝ :=
  if retainedOld w then x (cRemap (k' := k) (extra := extra) u w) else 0

private abbrev dropWeights {m k extra : ℕ} (u : Fin m) (y : Fin (OldN m k extra) → ℝ)
    (z : Fin (NewN m k extra)) : ℝ :=
  if retainedNew z then y (cUnmap (k' := k) (extra := extra) u z) else 0

private theorem relabel {m k extra : ℕ} (u : Fin m)
    (F : Finset (Finset (Fin (OldN m k extra))))
    (hF : ∀ t ∈ F, ∀ w ∈ t, retainedOld w) :
    let F' := F.image (Finset.image (cRemap (k' := k) (extra := extra) u))
    ∃ e : RealSet F' ≃ₜ RealSet F,
      (∀ x, (e x).1 = liftWeights u x.1) ∧ (∀ y, (e.symm y).1 = dropWeights u y.1) := by
  classical
  let r := cRemap (k' := k) (extra := extra) u
  let s := cUnmap (k' := k) (extra := extra) u
  let F' := F.image (Finset.image r)
  change ∃ e : RealSet F' ≃ₜ RealSet F, _
  have hinj (t) (ht : t ∈ F) : Set.InjOn r ↑t := by
    intro a ha b hb e
    exact (cUnmap_cRemap u a (hF t ht a ha)).symm.trans
      ((congrArg s e).trans (cUnmap_cRemap u b (hF t ht b hb)))
  have hR (t) (ht : t ∈ F) : ∀ z ∈ t.image r, retainedNew z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact remap_retained u w (hF t ht w hw)
  have hLift (x : RealSet F') : liftWeights u x.1 ∈ RealSet F := by
    obtain ⟨h0, hsum, f, hf, hs⟩ := x.2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    have hsupport (w) (hw : liftWeights u x.1 w ≠ 0) : w ∈ t := by
      by_cases h : retainedOld w
      · obtain ⟨a, ha, har⟩ := Finset.mem_image.mp (hs (r w) (by
          simpa only [liftWeights, if_pos h] using hw))
        have he : a = w := by
          exact (cUnmap_cRemap u a (hF t ht a ha)).symm.trans
            ((congrArg s har).trans (cUnmap_cRemap u w h))
        exact he ▸ ha
      · exact False.elim (hw (if_neg h))
    refine ⟨fun w => ?_, ?_, t, ht, hsupport⟩
    · by_cases h : retainedOld w
      · simpa only [liftWeights, if_pos h] using h0 (r w)
      · simp only [liftWeights, if_neg h, le_refl]
    · rw [← sumRelabel (hinj t ht) (liftWeights u x.1) x.1 hsupport hs
        (fun w hw => (if_pos (hF t ht w hw)).symm)]
      exact hsum
  have hDrop (y : RealSet F) : dropWeights u y.1 ∈ RealSet F' := by
    obtain ⟨h0, hsum, t, ht, hs⟩ := y.2
    have hsupport (z) (hz : dropWeights u y.1 z ≠ 0) : z ∈ t.image r := by
      by_cases h : retainedNew z
      · have hw : s z ∈ t := hs (s z) (by simpa only [dropWeights, if_pos h] using hz)
        exact Finset.mem_image.mpr ⟨s z, hw, cRemap_cUnmap u z h⟩
      · exact False.elim (hz (if_neg h))
    refine ⟨fun z => ?_, ?_, t.image r, Finset.mem_image_of_mem _ ht, hsupport⟩
    · by_cases h : retainedNew z
      · simpa only [dropWeights, if_pos h] using h0 (s z)
      · simp only [dropWeights, if_neg h, le_refl]
    · rw [sumRelabel (hinj t ht) y.1 (dropWeights u y.1) hs hsupport (fun w hw => by
        change (if retainedNew (r w) then y.1 (s (r w)) else 0) = _
        rw [if_pos (remap_retained u w (hF t ht w hw))]
        exact congrArg y.1 (cUnmap_cRemap u w (hF t ht w hw)))]
      exact hsum
  let lift : RealSet F' → RealSet F := fun x => ⟨_, hLift x⟩
  let drop : RealSet F → RealSet F' := fun y => ⟨_, hDrop y⟩
  refine ⟨⟨⟨lift, drop, ?_, ?_⟩, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · intro x
    apply Subtype.ext
    funext z
    change dropWeights u (liftWeights u x.1) z = x.1 z
    by_cases h : retainedNew z
    · simp only [dropWeights, if_pos h, liftWeights, if_pos (unmap_retained u z h),
        cRemap_cUnmap u z h]
    · obtain ⟨_, _, f, hf, hs⟩ := x.2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
      exact (if_neg h).trans (by by_contra hn; exact h (hR t ht z (hs z (Ne.symm hn))))
  · intro y
    apply Subtype.ext
    funext w
    change liftWeights u (dropWeights u y.1) w = y.1 w
    by_cases h : retainedOld w
    · simp only [liftWeights, if_pos h, dropWeights, if_pos (remap_retained u w h),
        cUnmap_cRemap u w h]
    · obtain ⟨_, _, t, ht, hs⟩ := y.2
      exact (if_neg h).trans (by by_contra hn; exact h (hF t ht w (hs w (Ne.symm hn))))
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro w
    change Continuous (fun x : RealSet F' => liftWeights u x.1 w)
    by_cases h : retainedOld w
    · simpa only [liftWeights, if_pos h, Function.comp_def, r] using (continuous_apply (r w)).comp
        (continuous_subtype_val : Continuous (Subtype.val : RealSet F' → _))
    · simpa only [liftWeights, if_neg h] using
        (continuous_const : Continuous fun _ : RealSet F' => (0 : ℝ))
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro z
    change Continuous (fun y : RealSet F => dropWeights u y.1 z)
    by_cases h : retainedNew z
    · simpa only [dropWeights, if_pos h, Function.comp_def, s] using (continuous_apply (s z)).comp
        (continuous_subtype_val : Continuous (Subtype.val : RealSet F → _))
    · simpa only [dropWeights, if_neg h] using
        (continuous_const : Continuous fun _ : RealSet F => (0 : ℝ))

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

private theorem newExt_boundary {m k extra : ℕ} {u v : Fin m}
    {F : Finset (Finset (Fin (OldN m k extra)))}
    (hF : ∀ f ∈ F, ∀ w ∈ f, retainedOld w)
    (hnot : ∀ t ∈ F, ¬ (cu₀ (k' := k) (extra := extra) u ∈ t ∧
      cv₀ (k' := k) (extra := extra) v ∈ t))
    {x : Fin (NewN m k extra) → ℝ}
    (hx : x ∈ RealSet (F.image (Finset.image (cRemap (k' := k) (extra := extra) u)))) :
    newBoundary (k := k) (extra := extra) u v x := by
  obtain ⟨_, _, f, hf, hs⟩ := hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
  refine ⟨fun z hz => ?_, ?_⟩
  · by_contra hn
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hs z hn)
    exact hz (remap_retained u w (hF t ht w hw))
  · by_contra hn
    push Not at hn
    have unmap_endpoint (a : Fin m) :
        cUnmap (k' := k) (extra := extra) u (cu_n (k' := k) (extra := extra) a) =
          cu₀ (k' := k) (extra := extra) a := by
      have h : a.val < m + 2 * k + extra := by have := a.isLt; omega
      exact dif_pos h
    have endpoint (a : Fin m) (h : x (cu_n (k' := k) (extra := extra) a) ≠ 0) :
        cu₀ (k' := k) (extra := extra) a ∈ t := by
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp (hs _ h)
      have hwe : w = cu₀ (k' := k) (extra := extra) a := by
        rw [← cUnmap_cRemap u w (hF t ht w hw), he, unmap_endpoint]
      exact hwe ▸ hw
    exact hnot t ht ⟨endpoint u hn.1, endpoint v hn.2⟩

private theorem arc_mem_strip {m k extra : ℕ} {u v : Fin m}
    {x : Fin (NewN m k extra) → ℝ} {t : Set.Icc (0 : ℝ) 1}
    (hx : (∀ z, 0 ≤ x z) ∧ ∑ z, x z = 1)
    (ha : onArc (k := k) (extra := extra) u v t x) :
    x ∈ RealSet (newStrip (k := k) (extra := extra) u v) := by
  refine ⟨hx.1, hx.2,
    {cTopC m k extra, cu_n (k' := k) (extra := extra) u, cv_n (k' := k) (extra := extra) v},
    Finset.mem_union_left _ (Finset.mem_insert_self _ _), ?_⟩
  intro z hz
  by_cases hu : z = cu_n (k' := k) (extra := extra) u
  · simp [hu]
  by_cases hv : z = cv_n (k' := k) (extra := extra) v
  · simp [hv]
  exact (hz (ha.2.2 z hu hv)).elim

private theorem strip_no_outer {m k extra : ℕ} {u v : Fin m}
    {x : Fin (OldN m k extra) → ℝ}
    (hx : x ∈ RealSet (cTin (k' := k) (extra := extra) u v))
    (hh : ∀ w, w.val < m + 2 * k + extra + k → x w = 0) : False := by
  obtain ⟨_, hsum, f, hf, hs⟩ := hx
  have ht (w) (hw : w ∈ f) : w.val < m + 2 * k + extra + k := by
    simp only [cTin, cTinTop, cTinBot, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hf
    rcases hf with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)
    all_goals
      simp only [cTopA₀, cTopB₀, cBotC₀, cBotD₀, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      all_goals
        first
        | exact (polyVert (extra := extra) u v _).isLt
        | exact (topBdry (extra := extra) u v _).isLt
        | exact (botBdry (extra := extra) u v _).isLt
  have hz (w) : x w = 0 := by
    by_contra hn
    exact hn (hh w (ht w (hs w hn)))
  simp [hz] at hsum

-- The link of each internal arc vertex is exhausted by the prescribed strip faces.
def H1 : Prop :=
  ∀ {m k extra : ℕ} (_ : 1 ≤ k) {u v : Fin m} (_ : u ≠ v)
    {T : Finset (Finset (Fin (OldN m k extra)))}
    (_ : cTin (k' := k) (extra := extra) u v ⊆ T)
    (_ : IsSphereTriangulation (OldN m k extra) (insert (outerTri (m + 2 * k + extra + k)) T)),
    ∀ f ∈ T \ cTin (k' := k) (extra := extra) u v, ∀ w ∈ f, retainedOld w

-- Both strips have the same piecewise affine disk model, with the stated boundary parameters.
def H2 : Prop :=
  ∀ {m k extra : ℕ} (_ : 1 ≤ k) {u v : Fin m} (_ : u ≠ v),
    ∃ e : RealSet (newStrip (k := k) (extra := extra) u v) ≃ₜ
        RealSet (cTin (k' := k) (extra := extra) u v),
      (∀ x, newBoundary (k := k) (extra := extra) u v x.1 → (e x).1 = liftWeights u x.1) ∧
      (∀ y, (∀ w, ¬ retainedOld w → y.1 w = 0) → (e.symm y).1 = dropWeights u y.1) ∧
      (∀ t x, onArc (k := k) (extra := extra) u v t x.1 → (e x).1 = oldArc u v t)

theorem main : H1 → H2 →
    OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H4 := by
  intro h₁ h₂ m k extra hk u v huv T hTin hnot hsphere
  let S := cTin (k' := k) (extra := extra) u v
  let R := newStrip (k := k) (extra := extra) u v
  let F := T \ S
  let G := F.image (Finset.image (cRemap (k' := k) (extra := extra) u))
  have hF : ∀ f ∈ F, ∀ w ∈ f, retainedOld w := h₁ hk huv hTin hsphere
  obtain ⟨E, hE, hEi⟩ := relabel u F hF
  obtain ⟨P, hP, hPi, hPa⟩ := h₂ (extra := extra) hk huv
  have hNew (x) (hx : x ∈ RealSet G) (hy : x ∈ RealSet R) :
      (E ⟨x, hx⟩).1 = (P ⟨x, hy⟩).1 := by
    rw [hE, hP]
    exact newExt_boundary hF (fun f hf => hnot f (Finset.mem_sdiff.mp hf).1) hx
  have hOld (y) (hy : y ∈ RealSet F) (hx : y ∈ RealSet S) :
      (E.symm ⟨y, hy⟩).1 = (P.symm ⟨y, hx⟩).1 := by
    rw [hEi, hPi]
    intro w hw
    obtain ⟨_, _, f, hf, hsupport⟩ := hy
    by_contra hn
    exact hw (hF f hf w (hsupport w hn))
  obtain ⟨K, hKG, hKR⟩ := glue (realClosed G) (realClosed R) (realClosed F) (realClosed S)
    E P hNew hOld
  have ht : F ∪ S = T := by
    ext f
    simp only [F, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hTin h
    · intro hf
      by_cases hh : f ∈ S
      · exact Or.inr hh
      · exact Or.inl ⟨hf, hh⟩
  let A := (Homeomorph.setCongr (realUnion G R))
  have hB : RealSet F ∪ RealSet S = RealSet T :=
    (realUnion F S).symm.trans (congrArg (fun J => RealSet J) ht)
  let B := Homeomorph.setCongr hB
  let Θ := A.trans (K.trans B)
  change ∃ _ : RealSet (G ∪ cTtop_n (k' := k) (extra := extra) u v ∪
    cTbot_n (k' := k) (extra := extra) u v) ≃ₜ RealSet T, _
  have hC : RealSet (G ∪ cTtop_n (k' := k) (extra := extra) u v ∪
        cTbot_n (k' := k) (extra := extra) u v) = RealSet (G ∪ R) :=
    congrArg (fun J : Finset (Finset (Fin (NewN m k extra))) => RealSet J)
      (Finset.union_assoc _ _ _)
  let C := Homeomorph.setCongr hC
  refine ⟨C.trans Θ, ?_, ?_, ?_⟩
  · intro x hx w
    have h : x.1 ∈ RealSet G := ⟨x.2.1, x.2.2.1, hx⟩
    change (K (A (C x))).1 w = _
    rw [hKG _ h, hE]
    rfl
  · intro t x hxu hxv hx
    have ha : onArc (k := k) (extra := extra) u v t x.1 := ⟨hxu, hxv, hx⟩
    have h : x.1 ∈ RealSet R := arc_mem_strip ⟨x.2.1, x.2.2.1⟩ ha
    change ∀ w, (K (A (C x))).1 w = oldArc (k := k) (extra := extra) u v t w
    intro w
    rw [hKR _ h, hPa _ _ ha]
  · intro x hx z
    have h : x.1 ∈ RealSet G := by
      rcases (A (C x)).2 with h | h
      · exact h
      · exfalso
        apply strip_no_outer (u := u) (v := v)
          (x := (K (A (C x))).1) (hKR _ h ▸ (P ⟨x.1, h⟩).2)
        exact hx
    change x.1 z = dropWeights (k := k) (extra := extra) u (K (A (C x))).1 z
    rw [hKG _ h]
    have he := congrFun (hEi (E ⟨x.1, h⟩)) z
    rw [E.symm_apply_apply] at he
    exact he

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1
