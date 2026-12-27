import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

-- === MOD 117: GNW.DiscL2Util ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*}
lemma HangsOn.l2u_hang_of_adj {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {y z : V}
    (hy : y ∈ X) (hz : z ∉ X) (hadj : G.adj y z) :
    ∀ y', G.ReachIn X y y' → ∀ w, G.adj y' w → w ∈ X ∨ w = z := by
  obtain ⟨-, h⟩ := hX y hy
  have e : z = rt y := (h y (G.reachIn_refl X y) z hadj).resolve_left hz
  rw [e]; exact h
lemma l2u_hang_prop {G : PGraph V} {X : Set V} {b c r : V} (hc : c ∈ X) (hb : b ∈ X)
    (hadj : G.adj b c) (hH : ∀ y', G.ReachIn X b y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r) :
    ∀ y', G.ReachIn X c y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r := by
  intro y' hy' w hw
  exact hH y' (Relation.ReflTransGen.head (show G.adjIn X b c from ⟨hadj, hb, hc⟩) hy') w hw
lemma HangsOn.l2u_root_eq {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {y y' z r : V}
    (hy : y ∈ X) (hH : ∀ y', G.ReachIn X y y' → ∀ w, G.adj y' w → w ∈ X ∨ w = r)
    (hyy' : G.ReachIn X y y') (hz : G.adj y' z) (hzX : z ∉ X) : r = rt y := by
  have h1 := (hH y' hyy' z hz).resolve_left hzX
  have h2 := ((hX y hy).2 y' hyy' z hz).resolve_left hzX
  exact h1.symm.trans h2
lemma l2u_exit {G : PGraph V} {X A : Set V} {y v : V} (hy : y ∈ X) (hr : G.ReachIn A y v)
    (hv : v ∉ X) : ∃ y' z, G.ReachIn X y y' ∧ G.adj y' z ∧ z ∉ X := by
  have key : ∀ w, G.ReachIn A y w → (w ∈ X ∧ G.ReachIn X y w) ∨
      ∃ y' z, G.ReachIn X y y' ∧ G.adj y' z ∧ z ∉ X := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hy, G.reachIn_refl X y⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hbX, hb⟩ | h
      · by_cases hcX : c ∈ X
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb ⟨hbc.1, hbX, hcX⟩⟩
        · exact Or.inr ⟨b, c, hb, hbc.1, hcX⟩
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h
lemma HangsOn.l2u_reach_out {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {A : Set V} {u y : V}
    (hu : u ∉ X) (hr : G.ReachIn A u y) (hy : y ∉ X) : H.ReachIn {z | z ∈ A ∧ z ∉ X} u y := by
  have key : ∀ w, G.ReachIn A u w → (w ∉ X ∧ H.ReachIn {z | z ∈ A ∧ z ∉ X} u w) ∨
      (w ∈ X ∧ ∃ r, r ∉ X ∧ H.ReachIn {z | z ∈ A ∧ z ∉ X} u r ∧
        ∀ y', G.ReachIn X w y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r) := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hu, H.reachIn_refl _ u⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbcadj, hbA, hcA⟩ := hbc
      rcases ih with ⟨hbX, hb⟩ | ⟨hbX, r, hrX, hr, hH'⟩
      · by_cases hcX : c ∈ X
        · exact Or.inr ⟨hcX, b, hbX, hb, hX.l2u_hang_of_adj hcX hbX (G.adj_symm hbcadj)⟩
        · left
          have hbH : b ∈ H.verts := (hHv b (G.adj_mem hbcadj)).2 hbX
          have hcH : c ∈ H.verts := (hHv c (G.adj_mem' hbcadj)).2 hcX
          exact ⟨hcX, Relation.ReflTransGen.tail hb
            ⟨(hH.2 b c).2 ⟨hbcadj, hbH, hcH⟩, ⟨hbA, hbX⟩, ⟨hcA, hcX⟩⟩⟩
      · rcases hH' b (G.reachIn_refl X b) c hbcadj with hcX | hcr
        · exact Or.inr ⟨hcX, r, hrX, hr, l2u_hang_prop hcX hbX hbcadj hH'⟩
        · left
          rw [hcr]
          exact ⟨hrX, hr⟩
  rcases key y hr with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h hy
lemma HangsOn.l2u_merged_root {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (SD : G.SubData) {u0 v0 : V} (h0 : G.adj u0 v0) (hv0 : v0 ∉ X) {a b : V}
    (h : G.Merged SD u0 v0 a b) (hb : b ∈ X) :
    ∃ r u', r ∉ X ∧ G.Merged SD u0 v0 u' r ∧
      ∀ y', G.ReachIn X b y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r := by
  revert hb
  induction h with
  | base => intro hb; exact absurd hb hv0
  | @step a b h ih =>
    intro hc
    have hab : G.adj a b := G.merged_adj SD h0 h
    have hbc : G.adj b (G.rot b a) := G.rot_adj (G.adj_symm hab)
    by_cases hb : b ∈ X
    · obtain ⟨r, u', hr, hM, hH⟩ := ih hb
      exact ⟨r, u', hr, hM, l2u_hang_prop hc hb hbc hH⟩
    · exact ⟨b, a, hb, h, hX.l2u_hang_of_adj hc hb (G.adj_symm hbc)⟩
  | @cross a b h _ ih =>
    intro ha
    have hab : G.adj a b := G.merged_adj SD h0 h
    by_cases hb : b ∈ X
    · obtain ⟨r, u', hr, hM, hH⟩ := ih hb
      exact ⟨r, u', hr, hM, l2u_hang_prop ha hb (G.adj_symm hab) hH⟩
    · exact ⟨b, a, hb, h, hX.l2u_hang_of_adj ha hb hab⟩
end PGraph
namespace PDisc
variable {V : Type*}
theorem outerPath' {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree) {Wp : List V}
    (hW : D.Γ.IsPathFT Wp (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩)) (hWω : D.ω ∉ Wp)
    (hWt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ Wp) :
    ∃ (Pd : Finset V) (E : ExtData V m), OuterSpec D Pd E ∧ OuterSide D Pd E Wp := by
  obtain ⟨Pd, E, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := outerPath hm D hfree hW hWω hWt
  exact ⟨Pd, E, ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩, h7⟩
private lemma l2u_extendLast_val {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    ((P.extendLast.π i : Fin (m + 2)) : ℕ) < m := by
  have e : i = Fin.castLE (by omega) (⟨i, hi⟩ : Fin m) := Fin.ext rfl
  rw [e, Pairing.extendLast_lt]
  simp
private lemma l2u_hmi {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    (⟨m, by omega⟩ : Fin (m + 2)) ≠ i ∧ (⟨m, by omega⟩ : Fin (m + 2)) ≠ P.extendLast.π i := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : m = (i : ℕ) := congrArg Fin.val h
    omega
  · have h1 : m = ((P.extendLast.π i : Fin (m + 2)) : ℕ) := congrArg Fin.val h
    have h2 := l2u_extendLast_val P i hi
    omega
lemma Linkage.leaf_avoid_t {m : ℕ} {D : PDisc V (m + 2)} {π' : Pairing m}
    (L : D.Linkage π'.extendLast) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    D.t i ∉ L.path ⟨m, by omega⟩ :=
  L.not_mem_of_mem (l2u_hmi π' i hi).1 (l2u_hmi π' i hi).2 (L.t_mem_path i)
section outer
variable {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
lemma OuterSpec.l2u_verts (hO : OuterSpec D Pd E) (x : V) :
    x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
  rw [hO.hΓ]; exact Finset.mem_sdiff
lemma OuterSpec.l2u_adj (hO : OuterSpec D Pd E) (u v : V) :
    E.D.Γ.adj u v ↔ D.Γ.adj u v ∧ u ∉ Pd ∧ v ∉ Pd := by
  rw [hO.hΓ]
  show D.Γ.adj u v ∧ u ∈ D.Γ.verts \ Pd ∧ v ∈ D.Γ.verts \ Pd ↔ _
  constructor
  · rintro ⟨h, hu, hv⟩; exact ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩
  · rintro ⟨h, hu, hv⟩
    exact ⟨h, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' h, hv⟩⟩
lemma OuterSpec.l2u_induced (hO : OuterSpec D Pd E) : E.D.Γ.InducedIn D.Γ := by
  refine ⟨fun x hx => ((hO.l2u_verts x).1 hx).1, fun u v => ?_⟩
  rw [hO.l2u_adj, hO.l2u_verts, hO.l2u_verts]
  constructor
  · rintro ⟨h, hu, hv⟩; exact ⟨h, ⟨D.Γ.adj_mem h, hu⟩, ⟨D.Γ.adj_mem' h, hv⟩⟩
  · rintro ⟨h, ⟨-, hu⟩, ⟨-, hv⟩⟩; exact ⟨h, hu, hv⟩
lemma OuterSpec.l2u_hHv (hO : OuterSpec D Pd E) :
    ∀ x ∈ D.Γ.verts, x ∈ E.D.Γ.verts ↔ x ∉ (↑Pd : Set V) := fun x hx =>
  ⟨fun h => ((hO.l2u_verts x).1 h).2, fun h => (hO.l2u_verts x).2 ⟨hx, h⟩⟩
lemma OuterSpec.l2u_hangs (hO : OuterSpec D Pd E) :
    ∃ rt : V → V, D.Γ.HangsOn (↑Pd : Set V) rt ∧ ∀ y ∈ Pd, rt y ∈ E.Q := by
  obtain ⟨rt, hrt⟩ : ∃ rt : V → V, ∀ y ∈ Pd, rt y ∈ E.Q ∧ ∀ y', D.ReachOff {z | z ∈ E.Q} y y' →
      y' ∈ Pd ∧ ∀ z, D.Γ.adj y' z → z ∈ Pd ∨ z = rt y := by
    refine ⟨fun y => if h : y ∈ Pd then Classical.choose (hO.hroot y h) else y, fun y hy => ?_⟩
    dsimp only
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (hO.hroot y hy)
  refine ⟨rt, ?_, fun y hy => (hrt y hy).1⟩
  intro y hy
  obtain ⟨hq, hP⟩ := hrt y hy
  refine ⟨fun h => (hO.hPd _ h).2.2 hq, fun y' hr z hz => (hP y' ?_).2 z hz⟩
  refine D.Γ.reachIn_mono ?_ hr
  intro w hw
  exact ⟨(hO.hPd w hw).1, (hO.hPd w hw).2.1, (hO.hPd w hw).2.2⟩
lemma OuterSpec.l2u_reach (hO : OuterSpec D Pd E) (hfree : D.NoFree) {x : V}
    (hx : x ∈ D.Γ.verts) (hxP : x ∉ Pd) (hxω : x ≠ D.ω) :
    ∃ i, E.D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ D.ω} (D.t i) x := by
  obtain ⟨rt, hhang, -⟩ := hO.l2u_hangs
  obtain ⟨i, hi⟩ := hfree x hx hxω
  refine ⟨i, ?_⟩
  have hi' : D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} (D.t i) x := hi
  have h := hhang.l2u_reach_out hO.l2u_induced hO.l2u_hHv (hO.hPdt i) hi' hxP
  refine E.D.Γ.reachIn_mono ?_ h
  rintro z ⟨⟨hz1, hz2, -⟩, hz3⟩
  exact ⟨(hO.l2u_verts z).2 ⟨hz1, hz3⟩, hz2⟩
lemma OuterSpec.l2u_seg_of_merged (hO : OuterSpec D Pd E) (hfree : D.NoFree) (c : Fin (m + 2))
    {u x : V}
    (hM : D.Γ.Merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) (D.t c) D.ω u x)
    (hxP : x ∉ Pd) (hxω : x ≠ D.ω) : x ∈ E.D.seg c := by
  have h0 : D.Γ.adj (D.t c) D.ω := D.Γ.adj_symm (D.t_adj c)
  have hxv : x ∈ D.Γ.verts := D.Γ.adj_mem' (D.Γ.merged_adj _ h0 hM)
  have hωP : D.ω ∉ Pd := fun h => (hO.hPd _ h).2.1 rfl
  obtain ⟨i, hi⟩ := hO.l2u_reach hfree hxv hxP hxω
  have hti := E.D.t_adj i
  have htc := E.D.t_adj c
  rw [hO.hω, hO.ht] at hti htc
  have hxdeg : ∃ w, E.D.Γ.adj x w := by
    by_cases hxi : D.t i = x
    · rw [hxi] at hti
      exact ⟨D.ω, E.D.Γ.adj_symm hti⟩
    · obtain ⟨w, hw, -, -⟩ := PGraph.reachIn_last_adj hi hxi
      exact ⟨w, E.D.Γ.adj_symm hw⟩
  have hconn : E.D.Γ.ReachIn ↑E.D.Γ.verts (D.t c) x := by
    refine E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm htc) (E.D.Γ.adj_mem' htc) (E.D.Γ.adj_mem htc)) ?_
    refine E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj hti (E.D.Γ.adj_mem hti) (E.D.Γ.adj_mem' hti)) ?_
    exact E.D.Γ.reachIn_mono (fun z hz => hz.1) hi
  refine ⟨by rw [hO.hω]; exact hxω, ?_⟩
  show E.D.Γ.OnFace (E.D.t c) E.D.ω x
  rw [hO.ht, hO.hω]
  rw [hO.hΓ] at hconn hxdeg ⊢
  exact D.Γ.merged_onFace _ h0
    ⟨h0, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h0, hO.hPdt _⟩, Finset.mem_sdiff.2 ⟨D.ω_mem, hωP⟩⟩
    PGraph.Merged.base hM (Finset.mem_sdiff.2 ⟨hxv, hxP⟩) hxdeg hconn
end outer
theorem OuterSpec.restrictOld {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {π' : Pairing m} (L : D.Linkage π'.extendLast)
    (hS : OuterSide D Pd E (L.path ⟨m, by omega⟩)) :
    ∃ P : E.old.Linkage π', ∀ i : Fin m, P.path i = L.path (Fin.castLE (by omega) i) := by
  have hEv := hO.l2u_verts
  have hEind := hO.l2u_induced
  have hold : ∀ i : Fin m, ∀ x ∈ L.path (Fin.castLE (by omega) i), x ∈ E.Lset := by
    intro i
    have hiim : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
    have hA0 : ∀ y ∈ L.path (Fin.castLE (by omega) i),
        y ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ L.path ⟨m, by omega⟩}} := by
      intro y hy
      refine ⟨(L.isPath _).mem_verts hy, fun h => L.avoid _ (h ▸ hy), ?_⟩
      exact L.not_mem_of_mem (l2u_hmi π' _ hiim).1 (l2u_hmi π' _ hiim).2 hy
    have hnQP : ∀ y ∈ L.path (Fin.castLE (by omega) i), y ∉ E.Q ∧ y ∉ Pd := by
      intro y hy
      have hr : D.ReachOff {z | z ∈ L.path ⟨m, by omega⟩} (D.t (Fin.castLE (by omega) i)) y :=
        PGraph.peel_reach_prefix (L.isPath _) hy hA0
      have hyW : y ∉ L.path ⟨m, by omega⟩ := (hA0 y hy).2.2
      refine ⟨fun hq => ?_, fun hp => ?_⟩
      · rcases hS y (Or.inl hq) with h | h
        · exact hyW h
        · exact h _ hiim hr
      · rcases hS y (Or.inr hp) with h | h
        · exact hyW h
        · exact h _ hiim hr
    intro x hx
    have hr : D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}}
        (D.t (Fin.castLE (by omega) i)) x :=
      PGraph.peel_reach_prefix (L.isPath _) hx fun y hy =>
        ⟨(hEv y).2 ⟨(L.isPath _).mem_verts hy, (hnQP y hy).2⟩,
          by rw [hO.hω]; exact fun h => L.avoid _ (h ▸ hy), (hnQP y hy).1⟩
    have hr' := hEind.reachIn_of hr (fun z hz => hz.1)
    rw [← hO.ht] at hr'
    exact E.peel_mem_Lset.2 ⟨(hEv x).2 ⟨(L.isPath _).mem_verts hx, (hnQP x hx).2⟩,
      by rw [hO.hω]; exact fun h => L.avoid _ (h ▸ hx), (hnQP x hx).1, _, hiim, hr'⟩
  have hOD : E.old.Γ.InducedIn D.Γ := E.peel_old_inducedIn.trans hEind
  have hot : ∀ i : Fin m, E.old.t i = D.t (Fin.castLE (by omega) i) := by
    intro i; show E.D.t _ = _; rw [hO.ht]
  exact ⟨{ path := fun i => L.path (Fin.castLE (by omega) i)
           isPath := fun i => by
             rw [hot, hot]
             have h := L.isPath (Fin.castLE (by omega) i)
             rw [Pairing.extendLast_lt] at h
             exact hOD.isPathFT_of h fun z hz => E.peel_mem_W.2 (Or.inr (hold i z hz))
           symm := fun i => by
             have h := L.symm (Fin.castLE (by omega) i)
             rw [Pairing.extendLast_lt] at h
             exact h
           avoid := fun i => by
             show E.D.ω ∉ _
             rw [hO.hω]; exact L.avoid _
           disj := fun i j hji hjπ => by
             refine L.disj (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) ?_ ?_
             · exact fun h => hji (Fin.castLE_injective _ h)
             · rw [Pairing.extendLast_lt]; exact fun h => hjπ (Fin.castLE_injective _ h) },
    fun i => rfl⟩
theorem _root_.GNW.ExtData.noFree_old {m : ℕ} (E : ExtData V m) : E.old.NoFree :=
  E.peel_old_noFree
theorem OuterSpec.lift {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) (hfree : D.NoFree) {π : Pairing (m + 2)} (L : E.D.Linkage π) :
    ∃ L' : D.Linkage π, (∀ i, L'.path i = L.path i) ∧ L'.sel = L.sel ∧
      (L.IsTutte → L'.IsTutte) ∧ (∀ c, L.Ctrl c → L'.Ctrl c) ∧
      (∀ x k, PosOf D Pd E x k → E.qi k ∈ L.sel → x ∈ L'.sel ∨ (D.Γ.att L'.S x).card ≤ 1) := by
  have hEv := hO.l2u_verts
  have hEind := hO.l2u_induced
  have hHv := hO.l2u_hHv
  obtain ⟨rt, hhang, hrtQ⟩ := hO.l2u_hangs
  let L' : D.Linkage π := L.transfer hO.hω (fun i => by rw [hO.ht]) hEind
  have hL'S : L'.S = L.S := Linkage.transfer_S L hO.hω _ hEind
  have hSPd : ∀ s ∈ L.S, s ∉ (↑Pd : Set V) := fun s hs => ((hEv s).1 (L.S_verts hs)).2
  have hωP : D.ω ∉ Pd := fun h => (hO.hPd _ h).2.1 rfl
  refine ⟨L', fun i => rfl, rfl, ?_, ?_, ?_⟩
  · intro hT
    have hT' : E.D.Γ.IsTutte L.S := hT
    show D.Γ.IsTutte L'.S
    rw [hL'S]
    exact hhang.isTutte hEind hHv hSPd hT'
  · intro c hC
    have hC' : E.D.Γ.Controls L.S (E.D.seg c) := hC
    show D.Γ.Controls L'.S (D.seg c)
    rw [hL'S]
    have h0 : D.Γ.adj (D.t c) D.ω := D.Γ.adj_symm (D.t_adj c)
    refine hhang.controls hEind hHv hSPd hC' ?_ ?_
    · intro y hy hyP
      obtain ⟨hyω, hyf⟩ := hy
      obtain ⟨u, hu⟩ :=
        D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hyf
      exact Or.inl (hO.l2u_seg_of_merged hfree c hu hyP hyω)
    · intro y hy hyP
      obtain ⟨hyω, hyf⟩ := hy
      have hyP' : y ∈ Pd := hyP
      obtain ⟨u, hu⟩ :=
        D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hyf
      obtain ⟨r, u', hrP, hM, hH⟩ := hhang.l2u_merged_root _ h0 (fun h => hωP h) hu hyP
      obtain ⟨i, hi⟩ := hfree y (hO.hPd y hyP').1 hyω
      obtain ⟨y', z, hyy', hy'z, hzP⟩ :=
        PGraph.l2u_exit hyP (D.Γ.reachIn_symm hi) (fun h => hO.hPdt i h)
      have hr : r = rt y := hhang.l2u_root_eq hyP hH hyy' hy'z hzP
      have hrω : r ≠ D.ω := by
        intro h
        apply E.hQω
        rw [hO.hω, ← h, hr]
        exact hrtQ y hyP'
      left
      rw [← hr]
      exact hO.l2u_seg_of_merged hfree c hM hrP hrω
  · intro x k hx hk
    rcases hx.2 with hq | ⟨hxP, hroot'⟩
    · left; rw [← hq]; exact hk
    · right
      have hqS : E.qi k ∈ L'.S := L'.mem_S.2 (Or.inr hk)
      have hR : ∀ w, D.Γ.ReachIn ↑(D.Γ.verts \ L'.S) x w → D.ReachOff {z | z ∈ E.Q} x w := by
        intro w hw
        unfold PGraph.ReachIn at hw
        induction hw with
        | refl => exact D.Γ.reachIn_refl _ _
        | @tail b c _ hbc ih =>
          obtain ⟨hbP, hbadj⟩ := hroot' b ih
          have hcS : c ∉ L'.S := (Finset.mem_sdiff.1 hbc.2.2).2
          rcases hbadj c hbc.1 with hcP | hcq
          · have hbA := hO.hPd b hbP
            have hcA := hO.hPd c hcP
            exact D.Γ.reachIn_trans ih (D.Γ.reachIn_of_adj hbc.1
              (show b ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ E.Q}} from hbA)
              (show c ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ E.Q}} from hcA))
          · exact (hcS (by rw [hcq]; exact hqS)).elim
      have hsub : D.Γ.att L'.S x ⊆ {E.qi k} := by
        intro p hp
        obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
        obtain ⟨-, hwadj⟩ := hroot' w (hR w (D.Γ.mem_comp.1 hw).2)
        rcases hwadj p hwp with hpP | hpq
        · rw [hL'S] at hpS
          exact absurd hpP (hSPd p hpS)
        · exact Finset.mem_singleton.2 hpq
      exact (Finset.card_le_card hsub).trans (by simp)
end PDisc
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
theorem first_unique' {k0 k k' : ℕ} {w w' : V} (h : E.First k0 k w) (h' : E.First k0 k' w') :
    k = k' ∧ w = w' := by
  rcases E.attLt_trichotomy h.1 h'.1 with h1 | h2 | h3
  · exact absurd h1 (h'.2.2 k w h.1 h.2.1)
  · exact h2
  · exact absurd h3 (h.2.2 k' w' h'.1 h'.2.1)
theorem last_unique {k k' : ℕ} {w w' : V} (h : E.Last k w) (h' : E.Last k' w') :
    k = k' ∧ w = w' := by
  rcases E.attLt_trichotomy h.1 h'.1 with h1 | h2 | h3
  · exact absurd h1 (h.2 k' w' h'.1)
  · exact h2
  · exact absurd h3 (h'.2 k w h.1)
theorem connOn_of_reach (h : ∀ s : Fin (m + 2), (s : ℕ) < m →
    E.D.ReachOff {z | z ∈ E.Q} (E.D.t ⟨0, by omega⟩) (E.D.t s)) :
    E.D.Γ.ConnOn (E.Lset : Set V) := by
  have hm := E.hm
  have key : ∀ i : Fin (m + 2), (i : ℕ) < m → ∀ x, E.D.ReachOff {z | z ∈ E.Q} (E.D.t i) x →
      E.D.Γ.ReachIn (E.Lset : Set V) (E.D.t i) x := by
    intro i hi x hx
    refine PGraph.peel_reachIn_of_forall hx fun w hw => ?_
    have hti : E.D.t i ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}} :=
      ⟨E.D.Γ.adj_mem' (E.D.t_adj i), (E.D.Γ.adj_ne (E.D.t_adj i)).symm, E.hQt i hi⟩
    have hwA := E.D.Γ.reachIn_mem_of_mem hw hti
    exact E.peel_mem_Lset.2 ⟨hwA.1, hwA.2.1, hwA.2.2, i, hi, hw⟩
  intro x hx y hy
  obtain ⟨-, -, -, i, hi, hxi⟩ := E.peel_mem_Lset.1 hx
  obtain ⟨-, -, -, j, hj, hyj⟩ := E.peel_mem_Lset.1 hy
  have h0 : ((⟨0, by omega⟩ : Fin (m + 2)) : ℕ) < m := by show 0 < m; omega
  have hi0 := key _ h0 _ (h i hi)
  have hj0 := key _ h0 _ (h j hj)
  exact E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm (key i hi x hxi))
    (E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm hi0) (E.D.Γ.reachIn_trans hj0 (key j hj y hyj)))
end ExtData
end GNW
end

-- === MOD 118: GNW.DiscL2GeoA ===
section
open Classical
namespace GNW
namespace GeoA
variable {V : Type*}
lemma ga_merged_around (G : PGraph V) (SD : G.SubData) {u0 v0 x y : V} (h0 : G.adj u0 v0)
    (hx : x ∉ SD.W) (h : G.Merged SD u0 v0 y x) {z : V} (hz : G.adj x z) :
    G.Merged SD u0 v0 x z ∧ G.Merged SD u0 v0 z x := by
  have hyx : G.adj y x := G.merged_adj SD h0 h
  have hnK : ∀ w, ¬ SD.K x w := fun w hK => hx (SD.K_mem hK)
  have key : ∀ n, G.Merged SD u0 v0 ((G.rot x)^[n] y) x := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact PGraph.Merged.cross (PGraph.Merged.step ih) (hnK _)
  obtain ⟨n, hn⟩ := G.rot_orbit (G.adj_symm hyx) hz
  have hzx : G.Merged SD u0 v0 z x := by rw [← hn]; exact key n
  exact ⟨PGraph.Merged.cross hzx (fun hK => hnK z (SD.K_symm hK)), hzx⟩
section ext
variable {m : ℕ} (E : ExtData V m)
lemma ga_qi_mem {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.Q := by
  show E.Q.getD k E.D.ω ∈ E.Q
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk
lemma ga_qi_ne_ω {k : ℕ} (hk : k < E.Q.length) : E.qi k ≠ E.D.ω :=
  fun h => E.hQω (h ▸ ga_qi_mem E hk)
lemma ga_qi_zero : E.qi 0 = E.D.t ⟨m, by omega⟩ := by
  have h := E.hQ.2.1
  rw [List.head?_eq_getElem?] at h
  unfold ExtData.qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl
lemma ga_qi_adj {k : ℕ} (hk : k + 1 < E.Q.length) : E.D.Γ.adj (E.qi k) (E.qi (k + 1)) := by
  show E.D.Γ.adj (E.Q.getD k E.D.ω) (E.Q.getD (k + 1) E.D.ω)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
  exact List.isChain_iff_getElem.mp E.hQ.1.2.1 k hk
lemma ga_rot_ω_tm1 :
    E.D.Γ.rot E.D.ω (E.D.t ⟨m - 1, by omega⟩) = E.D.t ⟨m, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  have hm := E.hm
  rw [← E.D.tN_of_lt hn (j := m - 1) (by omega), E.D.rot_tN hn,
    E.D.tN_of_lt hn (j := m - 1 + 1) (by omega)]
  congr 1
  apply Fin.ext
  show m - 1 + 1 = m
  omega
lemma ga_merged_Q (k : ℕ) (hk : k < E.Q.length) {z : V} (hz : E.D.Γ.adj (E.qi k) z) :
    E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, by omega⟩) E.D.ω (E.qi k) z := by
  have hm1 : m - 1 < m + 2 := by omega
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, hm1⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hQW : ∀ j < E.Q.length, E.qi j ∉ (E.D.subData E.W E.W_sub).W := by
    intro j hj h
    rcases Finset.mem_insert.1 h with h | h
    · exact ga_qi_ne_ω E hj h
    · exact (Finset.mem_filter.1 h).2.2.1 (ga_qi_mem E hj)
  have hstart : E.D.Γ.Merged (E.D.subData E.W E.W_sub) (E.D.t ⟨m - 1, hm1⟩) E.D.ω
      E.D.ω (E.qi 0) := by
    have h := PGraph.Merged.step (PGraph.Merged.base (P := E.D.Γ) (D := E.D.subData E.W E.W_sub)
      (u0 := E.D.t ⟨m - 1, hm1⟩) (v0 := E.D.ω))
    rw [ga_rot_ω_tm1 E, ← ga_qi_zero E] at h
    exact h
  induction k generalizing z with
  | zero => exact (ga_merged_around _ _ h0 (hQW 0 hk) hstart hz).1
  | succ k ih =>
    have h1 := ih (by omega) (ga_qi_adj E hk)
    exact (ga_merged_around _ _ h0 (hQW _ hk) h1 hz).1
lemma ga_mem_old_seg_of_adj {w : V} (hw : w ∈ E.Lset) {k : ℕ} (hk : k < E.Q.length)
    (hadj : E.D.Γ.adj (E.qi k) w) : w ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ := by
  have hm := E.hm
  have h0 : E.D.Γ.adj (E.D.t ⟨m - 1, by omega⟩) E.D.ω := E.D.Γ.adj_symm (E.D.t_adj _)
  have hwW : w ∈ E.W := Finset.mem_insert_of_mem hw
  have hwω : w ≠ E.D.ω := (Finset.mem_filter.1 hw).2.1
  have htW : E.D.t ⟨m - 1, by omega⟩ ∈ E.W := (E.t_mem_W _).2 (by show m - 1 < m; omega)
  refine ⟨hwω, ?_⟩
  show (E.D.Γ.restrict (E.D.subData E.W E.W_sub)).OnFace (E.D.t ⟨m - 1, by omega⟩) E.D.ω w
  exact E.D.Γ.merged_onFace (E.D.subData E.W E.W_sub) h0 ⟨h0, htW, E.ω_mem_W⟩
    PGraph.Merged.base (ga_merged_Q E k hk hadj) hwW
    (E.D.sub_deg E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hwW hwω)
    (PGraph.reachIn_trans _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon htW)
      (PGraph.reachIn_symm _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hwW)))
end ext
lemma ga_split_first {Pr : V → Prop} : ∀ (l : List V), (∃ z ∈ l, Pr z) →
    ∃ l₁ z l₂, l = l₁ ++ z :: l₂ ∧ Pr z ∧ ∀ v ∈ l₁, ¬ Pr v
  | [], ⟨_, hz, _⟩ => absurd hz (by simp)
  | c :: t, ⟨z, hz, hPz⟩ => by
    by_cases hc : Pr c
    · exact ⟨[], c, t, rfl, hc, by simp⟩
    · have ht : ∃ z ∈ t, Pr z := by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hPz hc
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l₁, z', l₂, he, hz', h1⟩ := ga_split_first t ht
      refine ⟨c :: l₁, z', l₂, by simp [he], hz', fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hc
      · exact h1 v hv
lemma ga_first {G : PGraph V} {Pr : V → Prop} {l : List V} {x y : V} (hl : G.IsPathFT l x y)
    (hx : ¬ Pr x) (hz : ∃ z ∈ l, Pr z) :
    ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ (∀ v ∈ l₁, ¬ Pr v) ∧ ¬ Pr a ∧ Pr b ∧ G.adj a b := by
  obtain ⟨l₁, b, l₂, he, hb, h1⟩ := ga_split_first l hz
  rcases List.eq_nil_or_concat l₁ with h | ⟨l₀, a, rfl⟩
  · subst h
    have : b = x := by
      have h2 := hl.2.1
      rw [he] at h2
      simpa using h2
    exact absurd (this ▸ hb) hx
  · have ha : ¬ Pr a := h1 a (by simp)
    have hab : G.adj a b := by
      have hc := hl.1.2.1
      rw [he] at hc
      exact List.isChain_pair.1 (hc.subseg ⟨l₀, l₂, by simp⟩)
    exact ⟨l₀, a, b, l₂, by simp [he], fun v hv => h1 v (by simp [hv]), ha, hb, hab⟩
lemma ga_two_att (G : PGraph V) (S : Finset V) (u : V) {P : List V} {x y : V}
    (hP : G.IsPathFT P x y) (hx : x ∈ S) (hy : y ∈ S) (hmeet : ∃ z ∈ P, z ∈ G.comp S u) :
    ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ p ∈ G.att S u ∧ q ∈ G.att S u := by
  obtain ⟨l₁, p, z, l₂, hl, -, hp, hz, hpz⟩ :=
    ga_first (Pr := fun v => v ∈ G.comp S u) hP (G.not_mem_comp_of_mem hx) hmeet
  subst hl
  have hz' : z ∈ G.comp S u := hz
  have hpatt : p ∈ G.att S u := by
    rcases G.mem_comp_or_att_of_adj hz' (G.adj_symm hpz) with h | h
    · exact absurd h hp
    · exact h
  have hP2 : G.IsPathFT (z :: l₂) z y :=
    (show G.IsPathFT ([p] ++ z :: l₂) p y from hP.split.2).split.2
  obtain ⟨m₁, a, q, m₂, hm, -, ha, hq, haq⟩ :=
    ga_first (Pr := fun v => v ∉ G.comp S u) hP2 (fun h => h hz')
      ⟨y, hP2.last_mem, G.not_mem_comp_of_mem hy⟩
  have ha' : a ∈ G.comp S u := by
    by_contra h
    exact ha h
  have hqatt : q ∈ G.att S u := by
    rcases G.mem_comp_or_att_of_adj ha' haq with h | h
    · exact absurd h hq
    · exact h
  have hqz : q ∈ z :: l₂ := by rw [hm]; simp
  have hnd := hP.1.2.2.1
  have hpnot : p ∉ z :: l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  refine ⟨p, q, by simp, List.mem_append_right _ (List.mem_cons_of_mem _ hqz), ?_, hpatt, hqatt⟩
  rintro rfl
  exact hpnot hqz
end GeoA
open GeoA
namespace PDisc
variable {V : Type*}
theorem _root_.GNW.ExtData.ctrl_far {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')
    (L : E.D.Linkage π'.extendLast)
    (hsame : ∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i)
    (hnew : ∀ x ∈ L.path ⟨m, by omega⟩, x ∈ E.Q ∨ x ∉ E.Lset ∨
        (x ∉ P'.sel ∧ ∃ w ∈ E.old.Γ.comp P'.S x, ∃ q ∈ E.Q, E.D.Γ.adj w q))
    (c : Fin m) (hc : (c : ℕ) + 1 < m) (hC : P'.Ctrl c)
    (hsep : ∀ x ∈ E.D.seg (Fin.castLE (by omega) c), x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨m, by omega⟩)) :
    L.Ctrl (Fin.castLE (by omega) c) := by
  have hm := E.hm
  have hPL : ∀ x ∈ P'.sel, x ∈ L.sel := by
    intro x hx
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hx
    exact L.mem_sel.2 ⟨Fin.castLE (by omega) i, by rw [hsame]; exact hi⟩
  have hselL : ∀ x ∈ P'.sel, x ∈ E.Lset := fun x hx => E.peel_sel_Lset P' hx
  have hN : E.D.Γ.IsPathFT (L.path ⟨m, by omega⟩) (E.D.t ⟨m, by omega⟩)
      (E.D.t ⟨m + 1, by omega⟩) := by
    have h := L.isPath ⟨m, by omega⟩
    rwa [Pairing.extendLast_m] at h
  have hNsym : L.path ⟨m + 1, by omega⟩ = (L.path ⟨m, by omega⟩).reverse := by
    have h := L.symm ⟨m, by omega⟩
    rwa [Pairing.extendLast_m] at h
  have hNsel : ∀ x ∈ L.path ⟨m, by omega⟩, x ∉ P'.sel := by
    intro x hxN hxs
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hxs
    have hi' := i.isLt
    have hi2 := (π'.π i).isLt
    have hne1 : (⟨m, by omega⟩ : Fin (m + 2)) ≠ Fin.castLE (by omega) i := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      omega
    have hne2 : (⟨m, by omega⟩ : Fin (m + 2)) ≠ π'.extendLast.π (Fin.castLE (by omega) i) := by
      rw [Pairing.extendLast_lt]
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE] at h'
      omega
    exact L.disj (Fin.castLE (by omega) i) ⟨m, by omega⟩ hne1 hne2 (by rw [hsame]; exact hi) hxN
  have hNR : ∀ x ∈ L.path ⟨m, by omega⟩,
      x ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    fun x hx => ⟨hN.mem_verts hx, fun h => L.avoid _ (h ▸ hx), hNsel x hx⟩
  have hQR : ∀ x ∈ E.Q, x ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    fun x hx => ⟨E.hQ.mem_verts hx, fun h => E.hQω (h ▸ hx),
      fun h => E.peel_Lset_not_Q (hselL x h) hx⟩
  have hreachN : ∀ x ∈ L.path ⟨m, by omega⟩,
      E.D.ReachOff {z | z ∈ P'.sel} (E.D.t ⟨m, by omega⟩) x :=
    fun x hx => PGraph.peel_reach_prefix hN hx hNR
  have hreachQ : ∀ x ∈ E.Q, E.D.ReachOff {z | z ∈ P'.sel} (E.D.t ⟨m, by omega⟩) x :=
    fun x hx => PGraph.peel_reach_prefix E.hQ hx hQR
  have hsubR : ∀ y ∈ E.D.Γ.verts \ L.S,
      y ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ P'.sel}} := by
    intro y hy
    have hy' := Finset.mem_sdiff.1 hy
    exact ⟨hy'.1, fun h => hy'.2 (h ▸ L.ω_mem_S),
      fun h => hy'.2 (Finset.mem_insert_of_mem (hPL y h))⟩
  show E.D.Γ.Controls L.S (E.D.seg (Fin.castLE (by omega) c))
  rw [E.D.Γ.controls_iff]
  intro w hwseg hwS'
  have hwS : w ∉ L.S := (Finset.mem_sdiff.1 hwS').2
  have hwsel : w ∉ P'.sel := fun h => hwS (Finset.mem_insert_of_mem (hPL w h))
  have hsepw := hsep w hwseg hwsel
  have hnotQ : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → y ∉ E.Q := fun y hy hyQ =>
    hsepw (E.D.Γ.reachIn_trans hy (E.D.Γ.reachIn_symm (hreachQ y hyQ)))
  have hnotN : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → y ∉ L.path ⟨m, by omega⟩ :=
    fun y hy hyN => hsepw (E.D.Γ.reachIn_trans hy (E.D.Γ.reachIn_symm (hreachN y hyN)))
  have hcompR : ∀ z ∈ E.D.Γ.comp L.S w, E.D.ReachOff {z | z ∈ P'.sel} w z := by
    intro z hz
    exact E.D.Γ.reachIn_mono (fun y hy => hsubR y hy) (E.D.Γ.mem_comp.1 hz).2
  have hattsel : ∀ p ∈ E.D.Γ.att L.S w, p ∈ P'.sel := by
    intro p hp
    have hpω : p ≠ E.D.ω := fun h => L.ω_not_mem_att w (h ▸ hp)
    obtain ⟨hpS, z, hz, hzp⟩ := E.D.Γ.mem_att.1 hp
    have hzR := hcompR z hz
    have hzR' := hsubR z (E.D.Γ.comp_subset _ _ hz)
    have hpsel : p ∈ L.sel := (L.mem_S.1 hpS).resolve_left hpω
    obtain ⟨j, hj⟩ := L.mem_sel.1 hpsel
    have hj' := j.isLt
    rcases (show (j : ℕ) < m ∨ (j : ℕ) = m ∨ (j : ℕ) = m + 1 by omega) with h | h | h
    · have e : j = Fin.castLE (by omega) (⟨j, h⟩ : Fin m) := Fin.ext rfl
      rw [e, hsame] at hj
      exact P'.mem_sel.2 ⟨_, hj⟩
    · exfalso
      rw [show j = ⟨m, by omega⟩ from Fin.ext h] at hj
      exact hnotN p (E.D.Γ.reachIn_trans hzR (E.D.Γ.reachIn_of_adj hzp hzR' (hNR p hj))) hj
    · exfalso
      rw [show j = ⟨m + 1, by omega⟩ from Fin.ext h, hNsym, List.mem_reverse] at hj
      exact hnotN p (E.D.Γ.reachIn_trans hzR (E.D.Γ.reachIn_of_adj hzp hzR' (hNR p hj))) hj
  have hLinv : ∀ y, E.D.ReachOff {z | z ∈ P'.sel} w y → (w ∈ E.Lset ↔ y ∈ E.Lset) := by
    intro y hy
    unfold PDisc.ReachOff PGraph.ReachIn at hy
    induction hy with
    | refl => exact Iff.rfl
    | @tail b d hwb hbd ih =>
      have hwd := Relation.ReflTransGen.tail hwb hbd
      obtain ⟨hadj, ⟨-, hbω, -⟩, ⟨-, hdω, -⟩⟩ := hbd
      have hbQ : b ∉ E.Q := hnotQ b hwb
      have hdQ : d ∉ E.Q := hnotQ d hwd
      rw [ih]
      exact ⟨fun hb => E.peel_Lset_adj hb hadj hdω hdQ,
        fun hd => E.peel_Lset_adj hd (E.D.Γ.adj_symm hadj) hbω hbQ⟩
  by_cases hne : (E.D.Γ.att L.S w).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨-, z0, hz0, hz0p⟩ := E.D.Γ.mem_att.1 hp0
  have hz0ω : z0 ≠ E.D.ω := fun h => E.D.Γ.not_mem_of_mem_comp hz0 (h ▸ L.ω_mem_S)
  have hz0L : z0 ∈ E.Lset := E.peel_Lset_adj (hselL p0 (hattsel p0 hp0)) (E.D.Γ.adj_symm hz0p)
    hz0ω (hnotQ z0 (hcompR z0 hz0))
  have hwL : w ∈ E.Lset := (hLinv z0 (hcompR z0 hz0)).2 hz0L
  have hcompL : ∀ z ∈ E.D.Γ.comp L.S w, z ∈ E.Lset := fun z hz => (hLinv z (hcompR z hz)).1 hwL
  have holdv : ∀ z ∈ E.D.Γ.comp L.S w, z ∈ E.old.Γ.verts \ P'.S := by
    intro z hz
    have hzS := E.D.Γ.not_mem_of_mem_comp hz
    refine Finset.mem_sdiff.2 ⟨(show z ∈ E.W from Finset.mem_insert_of_mem (hcompL z hz)),
      fun h => hzS ?_⟩
    rcases P'.mem_S.1 h with h | h
    · rw [h]; exact L.ω_mem_S
    · exact Finset.mem_insert_of_mem (hPL z h)
  have holdr : ∀ z ∈ E.D.Γ.comp L.S w, E.old.Γ.ReachIn ↑(E.old.Γ.verts \ P'.S) w z := by
    intro z hz
    have h := E.D.Γ.reachIn_comp (E.D.Γ.mem_comp.1 hz).2
    have h1 := E.peel_old_inducedIn.reachIn_of h
      (fun y hy => (Finset.mem_sdiff.1 (holdv y hy)).1)
    exact E.old.Γ.reachIn_mono (fun y hy => holdv y hy) h1
  have hsub : E.D.Γ.att L.S w ⊆ E.old.Γ.att P'.S w := by
    intro p hp
    have hpsel := hattsel p hp
    obtain ⟨-, z, hz, hzp⟩ := E.D.Γ.mem_att.1 hp
    have hpW : p ∈ E.W := Finset.mem_insert_of_mem (hselL p hpsel)
    exact E.old.Γ.mem_att.2 ⟨P'.mem_S.2 (Or.inr hpsel), z,
      E.old.Γ.mem_comp.2 ⟨holdv z hz, holdr z hz⟩,
      ⟨hzp, (Finset.mem_sdiff.1 (holdv z hz)).1, hpW⟩⟩
  have hwold : w ∈ E.old.Γ.verts \ P'.S := holdv w (E.D.Γ.mem_comp_self hwS')
  have hwseg' : w ∈ E.old.seg c :=
    E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by omega) (by omega) E.t_mem_W E.peel_hcon
      (Finset.mem_insert_of_mem hwL) (Fin.castLE (by omega) c) hc hwseg
  calc (E.D.Γ.att L.S w).card ≤ (E.old.Γ.att P'.S w).card := Finset.card_le_card hsub
    _ ≤ 2 := hC w hwold ⟨w, E.old.Γ.mem_comp_self hwold, hwseg'⟩
theorem _root_.GNW.ExtData.attEdge_mem_oldSeg {m : ℕ} (E : ExtData V m) {k : ℕ} {w : V}
    (h : E.AttEdge k w) : w ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
  ga_mem_old_seg_of_adj E h.2.1 h.1 h.2.2
theorem OuterSpec.toOld_of_sep {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a s : Fin (m + 2)} (hsa : s < a) (ham : (a : ℕ) < m)
    {P R : List V} {y : V} (hP : D.Γ.IsPathFT P (D.t a) (D.t ⟨m + 1, by omega⟩)) (hPω : D.ω ∉ P)
    (hR : D.Γ.IsPathFT R (D.t s) y) (hRω : D.ω ∉ R) (hdisj : List.Disjoint P R) :
    (∀ x ∈ R, x ∉ E.Q ∧ x ∉ Pd ∧ x ∈ E.Lset) ∧ E.old.Γ.IsPathFT R (D.t s) y := by
  have hsa' : (s : ℕ) < a := hsa
  have hRP : ∀ x ∈ R, x ∉ P := fun x hx hxP => hdisj hxP hx
  have hRQ : ∀ x ∈ R, x ∉ E.Q := by
    intro x hx hxQ
    have hr : D.ReachOff {z | z ∈ P} x (D.t s) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hR hx
        (fun z hz => ⟨hR.mem_verts hz, fun h => hRω (h ▸ hz), hRP z hz⟩))
    exact D.seg_separate (a := a) (c := ⟨m + 1, by omega⟩)
      (Fin.lt_def.2 (by show (a : ℕ) < m + 1; omega)) hP hPω
      (j := ⟨m, by omega⟩) (j' := s)
      ⟨Fin.le_def.2 (by show (a : ℕ) ≤ m; omega), Fin.lt_def.2 (by show m < m + 1; omega)⟩
      (Or.inr hsa) (hO.hQ x hxQ) (D.t_mem_seg s) (hRP x hx) (hRP _ hR.first_mem) hr
  have hRPd : ∀ x ∈ R, x ∉ Pd := by
    intro x hx hxPd
    obtain ⟨r, -, hr⟩ := hO.hroot x hxPd
    have hreach : D.ReachOff {z | z ∈ E.Q} x (D.t s) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hR hx
        (fun z hz => ⟨hR.mem_verts hz, fun h => hRω (h ▸ hz), hRQ z hz⟩))
    exact hO.hPdt s (hr _ hreach).1
  have hRE : E.D.Γ.IsPathFT R (D.t s) y := by
    rw [hO.hΓ]
    refine ⟨(D.Γ.restrict_isPath_iff _).2 ⟨hR.1, fun x hx => ?_, fun u v huv => ?_⟩, hR.2.1,
      hR.2.2⟩
    · exact Finset.mem_sdiff.2 ⟨hR.mem_verts hx, hRPd x hx⟩
    · have hu : u ∈ R := huv.subset (by simp)
      have hv : v ∈ R := huv.subset (by simp)
      exact ⟨List.isChain_pair.1 (hR.1.2.1.subseg huv),
        Finset.mem_sdiff.2 ⟨hR.mem_verts hu, hRPd u hu⟩,
        Finset.mem_sdiff.2 ⟨hR.mem_verts hv, hRPd v hv⟩⟩
  have hRω' : ∀ x ∈ R, x ≠ E.D.ω := by
    intro x hx h
    rw [hO.hω] at h
    exact hRω (h ▸ hx)
  have hRL : ∀ x ∈ R, x ∈ E.Lset := by
    intro x hx
    refine E.peel_mem_Lset.2 ⟨hRE.mem_verts hx, hRω' x hx, hRQ x hx, s, by omega, ?_⟩
    rw [hO.ht]
    exact PGraph.peel_reach_prefix hRE hx (fun z hz => ⟨hRE.mem_verts hz, hRω' z hz, hRQ z hz⟩)
  refine ⟨fun x hx => ⟨hRQ x hx, hRPd x hx, hRL x hx⟩, ?_⟩
  exact E.peel_old_inducedIn.isPathFT_of hRE (fun z hz => Finset.mem_insert_of_mem (hRL z hz))
theorem OuterSpec.tightPrefix {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a : Fin (m + 2)} (ham : (a : ℕ) < m) {A : List V}
    (hA : D.Γ.IsPathFT A (D.t a) (D.t ⟨m + 1, by omega⟩)) (hAω : D.ω ∉ A) :
    ∃ A'' z'', A'' <+: A ∧ E.old.Γ.IsPathFT A'' (D.t a) z'' ∧
      z'' ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ ∧
      ∀ x ∈ A'', x ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ → x = z'' := by
  have hEv : ∀ x, x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts \ Pd := by
    intro x; rw [hO.hΓ]; exact Iff.rfl
  have hEadj : ∀ x x', E.D.Γ.adj x x' ↔
      (D.Γ.adj x x' ∧ x ∈ D.Γ.verts \ Pd ∧ x' ∈ D.Γ.verts \ Pd) := by
    intro x x'; rw [hO.hΓ]; exact Iff.rfl
  have hED : E.D.Γ.InducedIn D.Γ := by
    rw [hO.hΓ]
    exact D.Γ.inducedIn_restrict _ (fun _ _ h hu hv => ⟨h, hu, hv⟩)
  have hInd : E.old.Γ.InducedIn D.Γ := E.peel_old_inducedIn.trans hED
  have htaL : D.t a ∈ E.Lset := by
    rw [← hO.ht]; exact E.peel_t_mem_Lset a ham
  have hlastL : D.t ⟨m + 1, by omega⟩ ∉ E.Lset := by
    intro h
    apply E.peel_Lset_not_Q h
    rw [← hO.ht]
    exact E.hQ.last_mem
  obtain ⟨l₁, p, q, l₂, hsplit, hl₁, hpL', hqL, hpq⟩ :=
    ga_first (Pr := fun v => v ∉ E.Lset) hA (fun h => h htaL)
      ⟨_, hA.last_mem, hlastL⟩
  have hpL : p ∈ E.Lset := by
    by_contra h
    exact hpL' h
  have hpPd : p ∈ D.Γ.verts \ Pd := (hEv p).1 (E.peel_Lset_verts hpL)
  have hqA : q ∈ A := by rw [hsplit]; simp
  have hqPd : q ∉ Pd := by
    intro hq
    obtain ⟨r, hrQ, hr⟩ := hO.hroot q hq
    rcases (hr q (D.Γ.reachIn_refl _ q)).2 p (D.Γ.adj_symm hpq) with h | h
    · exact (Finset.mem_sdiff.1 hpPd).2 h
    · exact E.peel_Lset_not_Q hpL (h ▸ hrQ)
  have hqω : q ≠ E.D.ω := by
    rw [hO.hω]; rintro rfl; exact hAω hqA
  have hqQ : q ∈ E.Q := by
    by_contra hqQ
    exact hqL (E.peel_Lset_adj hpL ((hEadj p q).2 ⟨hpq, hpPd,
      Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' hpq, hqPd⟩⟩) hqω hqQ)
  obtain ⟨kq, hkq, hkqe⟩ := List.mem_iff_getElem.1 hqQ
  have hqi : E.qi kq = q := by
    show E.Q.getD kq E.D.ω = q
    rw [List.getD_eq_getElem _ _ hkq]; exact hkqe
  have hpseg : p ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
    ga_mem_old_seg_of_adj E hpL hkq
      (by rw [hqi]; exact (hEadj q p).2 ⟨D.Γ.adj_symm hpq,
        Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' hpq, hqPd⟩, hpPd⟩)
  have hl₁L : ∀ v ∈ l₁ ++ [p], v ∈ E.Lset := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · by_contra h
      exact hl₁ v hv h
    · rw [List.mem_singleton.1 hv]; exact hpL
  have hA1 : D.Γ.IsPathFT (l₁ ++ [p]) (D.t a) p := by
    have h := hA
    rw [hsplit] at h
    exact h.split.1
  have hold1 : E.old.Γ.IsPathFT (l₁ ++ [p]) (D.t a) p :=
    hInd.isPathFT_of hA1 (fun v hv => Finset.mem_insert_of_mem (hl₁L v hv))
  obtain ⟨n₁, z'', n₂, he, hz'', hn₁⟩ :=
    ga_split_first (Pr := fun v => v ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩) (l₁ ++ [p])
      ⟨p, by simp, hpseg⟩
  refine ⟨n₁ ++ [z''], z'', ?_, ?_, hz'', ?_⟩
  · have h1 : n₁ ++ [z''] <+: l₁ ++ [p] := ⟨n₂, by rw [he]; simp⟩
    have h2 : l₁ ++ [p] <+: A := ⟨q :: l₂, by rw [hsplit]; simp⟩
    exact h1.trans h2
  · rw [he] at hold1
    exact hold1.split.1
  · intro x hx hxs
    rcases List.mem_append.1 hx with hx | hx
    · exact absurd hxs (hn₁ x hx)
    · exact List.mem_singleton.1 hx
theorem OuterSpec.tight_end {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
    (hO : OuterSpec D Pd E) {a : Fin (m + 2)} (ham : (a : ℕ) < m) {A : List V} {z : V}
    (hA : D.Γ.IsPathFT A (D.t a) z) (hAω : D.ω ∉ A) (hz : z ∈ D.seg ⟨m, by omega⟩)
    (htight : ∀ x ∈ A, x ∈ D.seg ⟨m, by omega⟩ → x = z) :
    ∃ iz, iz < E.Q.length ∧ E.qi iz = z := by
  have hzPd : z ∉ Pd := by
    intro hzPd
    have hzQ : z ∉ E.Q := (hO.hPd z hzPd).2.2
    have hAQ : ∀ x ∈ A, x ∉ E.Q := by
      intro x hx hxQ
      have e := htight x hx (hO.hQ x hxQ)
      rw [e] at hxQ
      exact hzQ hxQ
    obtain ⟨r, -, hr⟩ := hO.hroot z hzPd
    have hreach : D.ReachOff {w | w ∈ E.Q} z (D.t a) :=
      D.Γ.reachIn_symm (PGraph.peel_reach_prefix hA hA.last_mem
        (fun w hw => ⟨hA.mem_verts hw, fun h => hAω (h ▸ hw), hAQ w hw⟩))
    exact hO.hPdt a (hr _ hreach).1
  have hzQ : z ∈ E.Q := (hO.hseg z hz).resolve_right hzPd
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hzQ
  refine ⟨k, hk, ?_⟩
  show E.Q.getD k E.D.ω = z
  rw [List.getD_eq_getElem _ _ hk]
  exact hkz
theorem noCommon {k : ℕ} (hk : 2 ≤ k) (D : PDisc V (2 * k)) (Ld : D.Linkage (Pairing.direct k))
    {π : Pairing (2 * k)} (L : D.Linkage π) (hT : L.IsTutte) :
    ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨2 * k - 1, by omega⟩) →
      (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨k - 1, by omega⟩) → False := by
  intro u hu ⟨w1, hw1, hs1⟩ ⟨w2, hw2, hs2⟩
  have hπ0 : (Pairing.direct k).π ⟨0, by omega⟩ = ⟨2 * k - 1, by omega⟩ :=
    Fin.ext (by show directNat k 0 = 2 * k - 1; unfold directNat; omega)
  have hπ1 : (Pairing.direct k).π ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ :=
    Fin.ext (by show directNat k (k - 1) = k; unfold directNat; omega)
  have hP1 : D.Γ.IsPathFT (Ld.path ⟨0, by omega⟩) (D.t ⟨0, by omega⟩)
      (D.t ⟨2 * k - 1, by omega⟩) := by
    have h := Ld.isPath ⟨0, by omega⟩
    rwa [hπ0] at h
  have hP2 : D.Γ.IsPathFT (Ld.path ⟨k - 1, by omega⟩) (D.t ⟨k - 1, by omega⟩)
      (D.t ⟨k, by omega⟩) := by
    have h := Ld.isPath ⟨k - 1, by omega⟩
    rwa [hπ1] at h
  have hdisj : List.Disjoint (Ld.path ⟨0, by omega⟩) (Ld.path ⟨k - 1, by omega⟩) := by
    refine Ld.disj _ _ ?_ ?_
    · intro h
      have h' := congrArg Fin.val h
      simp only at h'
      omega
    · rw [hπ0]
      intro h
      have h' := congrArg Fin.val h
      simp only at h'
      omega
  have hcompA : ∀ P : List V, (∀ z ∈ P, z ∉ D.Γ.comp L.S u) → ∀ z ∈ D.Γ.comp L.S u,
      z ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P}} := by
    intro P hP z hz
    exact ⟨D.Γ.mem_verts_of_mem_comp hz,
      fun h => D.Γ.not_mem_comp_of_mem L.ω_mem_S (h ▸ hz), fun h => hP z h hz⟩
  have hmeet1 : ∃ z ∈ Ld.path ⟨0, by omega⟩, z ∈ D.Γ.comp L.S u := by
    by_contra hne
    push_neg at hne
    exact D.seg_separate (a := ⟨0, by omega⟩) (c := ⟨2 * k - 1, by omega⟩)
      (Fin.mk_lt_mk.2 (by omega)) hP1 (Ld.avoid _)
      (j := ⟨k - 1, by omega⟩) (j' := ⟨2 * k - 1, by omega⟩)
      ⟨Fin.mk_le_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl le_rfl) hs2 hs1
      (fun h => hne w2 h hw2) (fun h => hne w1 h hw1)
      (D.Γ.reachIn_mono (fun z hz => hcompA _ hne z hz) (D.Γ.reachIn_of_mem_comp hw2 hw1))
  have hmeet2 : ∃ z ∈ Ld.path ⟨k - 1, by omega⟩, z ∈ D.Γ.comp L.S u := by
    by_contra hne
    push_neg at hne
    exact D.seg_separate (a := ⟨k - 1, by omega⟩) (c := ⟨k, by omega⟩)
      (Fin.mk_lt_mk.2 (by omega)) hP2 (Ld.avoid _)
      (j := ⟨k - 1, by omega⟩) (j' := ⟨2 * k - 1, by omega⟩)
      ⟨le_rfl, Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl (Fin.mk_le_mk.2 (by omega))) hs2 hs1
      (fun h => hne w2 h hw2) (fun h => hne w1 h hw1)
      (D.Γ.reachIn_mono (fun z hz => hcompA _ hne z hz) (D.Γ.reachIn_of_mem_comp hw2 hw1))
  obtain ⟨p1, q1, hp1, hq1, hpq1, hp1a, hq1a⟩ :=
    ga_two_att D.Γ L.S u hP1 (L.t_mem_S _) (L.t_mem_S _) hmeet1
  obtain ⟨p2, q2, hp2, hq2, hpq2, hp2a, hq2a⟩ :=
    ga_two_att D.Γ L.S u hP2 (L.t_mem_S _) (L.t_mem_S _) hmeet2
  have hne : ∀ x ∈ Ld.path ⟨0, by omega⟩, ∀ y ∈ Ld.path ⟨k - 1, by omega⟩, x ≠ y :=
    fun x hx y hy h => hdisj hx (h ▸ hy)
  have h4 : ({p1, q1, p2, q2} : Finset V) ⊆ D.Γ.att L.S u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have n1 : p1 ∉ ({q1, p2, q2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpq1, hne _ hp1 _ hp2, hne _ hp1 _ hq2⟩
  have n2 : q1 ∉ ({p2, q2} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ hq1 _ hp2, hne _ hq1 _ hq2⟩
  have hc4 : ({p1, q1, p2, q2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
      Finset.card_pair_eq_two_iff.2 hpq2]
  have h1 := Finset.card_le_card h4
  have h2 := hT u hu
  omega
end PDisc
end GNW
end

-- === MOD 119: GNW.DiscL2GeoB ===
section
open Classical
namespace GNW
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
lemma gb_mem_C {n : ℕ} {M : List V} {x : V} (h : x ∈ E.sepC1 n M) :
    x = E.D.ω ∨ (∃ j ≤ n, x = E.qi j) ∨ x ∈ M := by
  unfold sepC1 at h
  rcases List.mem_cons.1 h with rfl | h
  · exact Or.inl rfl
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 (List.mem_reverse.1 h)
    exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
  · exact Or.inr (Or.inr h)
lemma gb_qi_mem_C {n j : ℕ} (hj : j ≤ n) (M : List V) : E.qi j ∈ E.sepC1 n M := by
  unfold sepC1
  exact List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_reverse.2 (E.mem_qseg.2 ⟨j, Nat.zero_le _, hj, rfl⟩)))
lemma gb_ω_mem_C (n : ℕ) (M : List V) : E.D.ω ∈ E.sepC1 n M := by
  unfold sepC1
  exact List.mem_cons_self
lemma gb_prev_mem_C {n k : ℕ} (hk : k ≤ n) (M : List V) : E.prev k ∈ E.sepC1 n M := by
  rcases E.sep_prev_cases k with h | ⟨-, h⟩ <;> rw [h]
  · exact E.gb_ω_mem_C n M
  · exact E.gb_qi_mem_C (by omega) M
lemma gb_spos_prev {n : ℕ} {M : List V} (h : E.sepC1 n M ≠ []) {k : ℕ} (hk : k ≤ n) :
    PGraph.cycAt _ h (k + 1 + (E.sepC1 n M).length - 1) = E.prev k := by
  rw [sep_cycAt_back h (q := k + 1) (by omega) rfl, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [E.sep_spos_ω' h]
    simp [ExtData.prev]
  · rw [E.sep_prev_eq hk0]
    exact E.sep_spos_qi h (by omega) (by omega)
lemma gb_spos_last {n : ℕ} {M : List V} (h : E.sepC1 n M ≠ []) {y b : V}
    (hM : E.D.Γ.IsPathFT M y b) : PGraph.cycAt _ h (0 + (E.sepC1 n M).length - 1) = b := by
  apply sep_cycAt_of_getElem?
  have hpos : 0 < (E.sepC1 n M).length := List.length_pos_of_ne_nil h
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), ← List.getLast?_eq_getElem?]
  unfold sepC1
  rw [← List.cons_append, List.getLast?_append, hM.2.2]
  rfl
lemma gb_inArc_ω (i : Fin (m + 2)) (hi1 : (i : ℕ) ≠ m - 1) (hi2 : (i : ℕ) ≠ m) :
    E.D.Γ.InArc E.D.ω (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m - 1, by omega⟩) (E.D.t i) := by
  have hm := E.hm
  have hn : 0 < m + 2 := by omega
  have hi := i.isLt
  have key : ∀ j, (E.D.Γ.rot E.D.ω)^[j] (E.D.t ⟨m, by omega⟩) = E.D.tN hn (m + j) := by
    intro j
    rw [← E.D.tN_of_lt hn (j := m) (by omega), E.D.rot_iterate_tN]
  obtain ⟨d, hd0, hdm, hdi⟩ : ∃ d, 0 < d ∧ d ≤ m ∧ (m + d) % (m + 2) = (i : ℕ) := by
    by_cases h : (i : ℕ) = m + 1
    · exact ⟨1, by omega, by omega, by rw [h]; exact Nat.mod_eq_of_lt (by omega)⟩
    · refine ⟨(i : ℕ) + 2, by omega, by omega, ?_⟩
      rw [show m + ((i : ℕ) + 2) = (i : ℕ) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
  refine ⟨d, hd0, ?_, ?_⟩
  · rw [key, ← E.D.tN_val hn i]
    exact E.D.tN_eq_of_mod hn (by rw [hdi, Nat.mod_eq_of_lt hi])
  · intro j' hj' he
    rw [key, ← E.D.tN_of_lt hn (j := m - 1) (by omega)] at he
    unfold PDisc.tN at he
    have h2 := congrArg Fin.val (E.D.t_inj he)
    simp only at h2
    rw [Nat.mod_eq_of_lt (show m - 1 < m + 2 by omega)] at h2
    rcases Nat.lt_or_ge j' 2 with h3 | h3
    · rw [Nat.mod_eq_of_lt (by omega)] at h2
      omega
    · rw [show m + j' = (j' - 2) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h2
      omega
theorem gb_sides {n : ℕ} (hn : n < E.Q.length) {M : List V} {y : V}
    (hM : E.D.Γ.IsPathFT M y (E.D.t ⟨m - 1, by omega⟩)) (hMQ : ∀ x ∈ M, x ∉ E.Q)
    (hMω : E.D.ω ∉ M) (hy : E.D.Γ.adj (E.qi n) y) :
    ∃ side : V → Prop,
      (∀ u v, E.D.Γ.adj u v → u ∉ E.sepC1 n M → v ∉ E.sepC1 n M → (side u ↔ side v)) ∧
      (∀ i : Fin (m + 2), (i : ℕ) ≠ m - 1 → (i : ℕ) ≠ m → E.D.t i ∉ E.sepC1 n M →
        side (E.D.t i)) ∧
      (∀ k < n, ∀ w, E.D.Γ.adj (E.qi k) w → w ∉ E.sepC1 n M → ¬ side w) ∧
      (∀ w, E.D.Γ.adj (E.qi n) w → w ∉ E.sepC1 n M → E.aIdx n w < E.aIdx n y → ¬ side w) := by
  have hm := E.hm
  have hQ := (E.sep_qseg_isPathFT (Nat.zero_le n) hn).reverse
  have hN := sep_append_adj hQ hM hy (fun x hx hxM =>
    hMQ x hxM (E.sep_qseg_mem_Q hn (List.mem_reverse.1 hx)))
  have hωN : E.D.ω ∉ (E.qseg 0 n).reverse ++ M := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact E.hQω (E.sep_qseg_mem_Q hn (List.mem_reverse.1 h))
    · exact hMω h
  have hMlen : 0 < M.length := List.length_pos_of_ne_nil hM.1.ne_nil
  have hC : E.D.Γ.IsCycle (E.sepC1 n M) := by
    refine E.sep_ωcons_isCycle hN hωN (by rw [E.qi_zero]; exact E.D.t_adj _)
      (E.D.Γ.adj_symm (E.D.t_adj _)) ?_
    rw [List.length_append, List.length_reverse, E.sep_qseg_length]
    omega
  have hne := hC.1.1
  obtain ⟨side, hs1, hs2, -, -⟩ := E.D.Γ.cycle_sides hC
  refine ⟨side, hs1, ?_, ?_, ?_⟩
  · intro i hi1 hi2 hiC
    have hω0 : PGraph.cycAt _ hne 0 = E.D.ω := E.sep_spos_ω' hne
    have h1 : PGraph.cycAt _ hne (0 + 1) = E.D.t ⟨m, by omega⟩ := by
      rw [E.sep_spos_qi hne (p := 0 + 1) (j := 0) rfl (Nat.zero_le _), E.qi_zero]
    have hL : PGraph.cycAt _ hne (0 + (E.sepC1 n M).length - 1) = E.D.t ⟨m - 1, by omega⟩ :=
      E.gb_spos_last hne hM
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne 0) (E.D.t i) := by rw [hω0]; exact E.D.t_adj i
    have h := (hs2 0 (E.D.t i) hadj hiC).1
    rw [hω0, h1, hL] at h
    exact h (E.gb_inArc_ω i hi1 hi2)
  · intro k hk w hw hwC
    have hkq : k < E.Q.length := by omega
    have hpos := E.sep_spos_qi hne (p := k + 1) (j := k) rfl (by omega)
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne (k + 1)) w := by rw [hpos]; exact hw
    have h := (hs2 (k + 1) w hadj hwC).2
    rw [hpos, E.gb_spos_prev hne (k := k) (by omega),
      E.sep_spos_qi hne (p := k + 1 + 1) (j := k + 1) rfl (by omega),
      ← E.sep_nxt_eq (by omega)] at h
    apply h
    have hprevC := E.gb_prev_mem_C (n := n) (k := k) (by omega) M
    have hnxtC : E.nxt k ∈ E.sepC1 n M := by
      rw [E.sep_nxt_eq (by omega)]; exact E.gb_qi_mem_C (by omega) M
    have hO : E.OutEdge k w :=
      ⟨hkq, hw, fun e => hwC (by rw [e]; exact hprevC), fun e => hwC (by rw [e]; exact hnxtC)⟩
    exact ExtRot.inArc_of_idx (E.adj_prev hkq) (E.adj_prev hkq) (E.adj_nxt hkq) hw
      (by show E.aIdx k (E.prev k) < E.aIdx k w; rw [E.aIdx_prev]; exact E.aIdx_pos hO)
      (E.aIdx_lt_nxt hO)
  · intro w hw hwC hlt
    have hpos := E.sep_spos_qi hne (p := n + 1) (j := n) rfl le_rfl
    have hadj : E.D.Γ.adj (PGraph.cycAt _ hne (n + 1)) w := by rw [hpos]; exact hw
    have h := (hs2 (n + 1) w hadj hwC).2
    rw [hpos, E.gb_spos_prev hne (k := n) le_rfl, E.sep_spos_w hM.2.1 hne rfl] at h
    apply h
    have hb := E.adj_prev hn
    have hprevC := E.gb_prev_mem_C (n := n) (k := n) le_rfl M
    have h0 : 0 < E.aIdx n w := by
      rcases Nat.eq_zero_or_pos (E.aIdx n w) with h0 | h0
      · exfalso
        have hs := ExtRot.idx_spec hb hw
        rw [← E.sep_aIdx_eq, h0, Function.iterate_zero, id_eq] at hs
        exact hwC (by rw [← hs]; exact hprevC)
      · exact h0
    exact ExtRot.inArc_of_idx hb hb hy hw
      (by show E.aIdx n (E.prev n) < E.aIdx n w; rw [E.aIdx_prev]; exact h0) hlt
theorem gb_order (hm2 : 2 ≤ m) {iz : ℕ} (hiz : iz < E.Q.length) {M : List V} {u0 : V}
    (hM : E.D.Γ.IsPathFT M u0 (E.D.t ⟨m - 1, by omega⟩)) (hMQ : ∀ x ∈ M, x ∉ E.Q)
    (hMω : E.D.ω ∉ M) (hu0 : E.D.Γ.adj (E.qi iz) u0) (hu0L : u0 ∈ E.Lset)
    {k0 ku : ℕ} {u : V} (hF : E.First k0 ku u) (hk0 : k0 ≤ iz)
    {T : Set V} (hT : ∀ x ∈ T, x ∉ M ∧ x ∈ E.Lset) (hu : u ∈ T)
    (ht0 : E.D.t ⟨0, by omega⟩ ∈ T) (hr : E.D.Γ.ReachIn T u (E.D.t ⟨0, by omega⟩)) : False := by
  obtain ⟨side, hs1, hs2, hs3, hs4⟩ := E.gb_sides hiz hM hMQ hMω hu0
  have hTC : ∀ x ∈ T, x ∉ E.sepC1 iz M := by
    intro x hx hxC
    obtain ⟨hxM, hxL⟩ := hT x hx
    rcases E.gb_mem_C hxC with h | ⟨k, hk, h⟩ | h
    · exact E.Lset_ne_ω hxL h
    · exact E.Lset_not_Q hxL (by rw [h]; exact E.qi_mem (by omega))
    · exact hxM h
  have hst : side (E.D.t ⟨0, by omega⟩) :=
    hs2 ⟨0, by omega⟩ (by show 0 ≠ m - 1; omega) (by show 0 ≠ m; omega) (hTC _ ht0)
  have hsu : ¬ side u := by
    obtain ⟨⟨hku, huL, hadj⟩, -, hfirst⟩ := hF
    have hnot := hfirst iz u0 ⟨hiz, hu0L, hu0⟩ hk0
    have huC := hTC u hu
    rcases Nat.lt_or_ge ku iz with hlt | hge
    · exact hs3 ku hlt u hadj huC
    · have e : ku = iz := by
        by_contra hne
        exact hnot (Or.inl (by omega))
      rw [e] at hadj hku
      refine hs4 u hadj huC ?_
      rcases Nat.lt_trichotomy (E.aIdx iz u) (E.aIdx iz u0) with h | h | h
      · exact h
      · exact absurd (E.aIdx_inj hiz hadj hu0 h)
          (fun e' => (hT u hu).1 (by rw [e']; exact hM.first_mem))
      · exact (hnot (Or.inr ⟨e.symm, by rw [e]; exact h⟩)).elim
  exact hsu ((sep_side_iff hs1 hr hTC).2 hst)
end ExtData
namespace PDisc
variable {V : Type*}
lemma gb_tail {G : PGraph V} {l : List V} {a b : V} (h : G.IsPathFT l a b) (hab : a ≠ b) :
    ∃ y M, l = a :: M ∧ G.adj a y ∧ G.IsPathFT M y b := by
  obtain ⟨M, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  cases M with
  | nil => exact absurd (by simpa using h.2.2) hab
  | cons y M' =>
    refine ⟨y, y :: M', rfl, (List.isChain_cons_cons.1 h.1.isChain).1, ?_, rfl, ?_⟩
    · simpa using h.1.drop (n := 1) (by simp)
    · have h2 := h.2.2
      rwa [List.getLast?_cons_cons] at h2
lemma gb_exit {G : PGraph V} {X A : Set V} {x v : V} (hx : x ∈ X) (hr : G.ReachIn A x v)
    (hv : v ∉ X) : ∃ y w, G.ReachIn (A ∩ X) x y ∧ G.adj y w ∧ y ∈ X ∧ w ∉ X := by
  have key : ∀ c, G.ReachIn A x c → (c ∈ X ∧ G.ReachIn (A ∩ X) x c) ∨
      ∃ y w, G.ReachIn (A ∩ X) x y ∧ G.adj y w ∧ y ∈ X ∧ w ∉ X := by
    intro c hc
    unfold PGraph.ReachIn at hc
    induction hc with
    | refl => exact Or.inl ⟨hx, PGraph.reachIn_refl _ _ _⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hbX, hb⟩ | h
      · by_cases hcX : c ∈ X
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb ⟨hbc.1, ⟨hbc.2.1, hbX⟩, ⟨hbc.2.2, hcX⟩⟩⟩
        · exact Or.inr ⟨b, c, hb, hbc.1, hbX, hcX⟩
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h
section outer
variable {m : ℕ} {D : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
lemma gb_induced (hO : OuterSpec D Pd E) : E.D.Γ.InducedIn D.Γ := by
  rw [hO.hΓ]
  exact D.Γ.inducedIn_restrict _ (fun u v h hu hv => ⟨h, hu, hv⟩)
lemma gb_vert (hO : OuterSpec D Pd E) {x : V} : x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
  rw [hO.hΓ]
  exact Finset.mem_sdiff
theorem gb_avoid_Pd (hO : OuterSpec D Pd E) {l : List V} {a b : V} (hl : D.Γ.IsPathFT l a b)
    (hlω : D.ω ∉ l) (ha : a ∉ Pd) (hlQ : ∀ x ∈ l, x ∈ E.Q → x = b) : ∀ x ∈ l, x ∉ Pd := by
  intro x hx hxP
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := hl.exists_split hx
  have hxQ : x ∉ E.Q := (hO.hPd x hxP).2.2
  have hbl : b ∈ x :: l₂ := h2.last_mem
  have hnd := hl.1.nodup
  have hpre : ∀ w ∈ l₁ ++ [x], w ∉ E.Q := by
    intro w hw hwQ
    have hwl : w ∈ l₁ ++ x :: l₂ := by
      rcases List.mem_append.1 hw with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
    have hwb := hlQ w hwl hwQ
    rcases List.mem_append.1 hw with hw | hw
    · rw [hwb] at hw
      exact List.disjoint_of_nodup_append hnd hw hbl
    · rw [List.mem_singleton.1 hw] at hwQ
      exact hxQ hwQ
  have hr : D.ReachOff {z | z ∈ E.Q} x a := by
    refine D.Γ.reachIn_symm (h1.reachIn ?_)
    intro w hw
    refine ⟨h1.mem_verts hw, fun e => hlω ?_, hpre w hw⟩
    rw [← e]
    rcases List.mem_append.1 hw with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨r, -, hroot⟩ := hO.hroot x hxP
  exact ha (hroot a hr).1
lemma gb_pos_of_seg (hO : OuterSpec D Pd E) {x : V} (hx : x ∈ D.seg ⟨m, by omega⟩) :
    ∃ p, PosOf D Pd E x p := by
  rcases hO.hseg x hx with h | h
  · obtain ⟨k, hk, rfl⟩ := E.mem_Q.1 h
    exact ⟨k, hk, Or.inl rfl⟩
  · obtain ⟨r, hr, hprop⟩ := hO.hroot x h
    obtain ⟨k, hk, rfl⟩ := E.mem_Q.1 hr
    exact ⟨k, hk, Or.inr ⟨h, hprop⟩⟩
lemma gb_pos_mem (hO : OuterSpec D Pd E) {y : V} {p : ℕ} (h : PosOf D Pd E y p) :
    y ∈ D.Γ.verts ∧ y ≠ D.ω := by
  obtain ⟨hp, h | ⟨hyP, -⟩⟩ := h
  · rw [← h]
    exact ⟨(gb_induced hO).1 (E.qi_verts hp), fun e => E.qi_ne_ω hp (e.trans hO.hω.symm)⟩
  · exact ⟨(hO.hPd y hyP).1, (hO.hPd y hyP).2.1⟩
theorem gb_route (hO : OuterSpec D Pd E) (hfree : D.NoFree) {x : V} {p : ℕ}
    (hx : PosOf D Pd E x p) {T : Set V} (hT : ∀ y p', p ≤ p' → PosOf D Pd E y p' → y ∈ T) :
    D.Γ.ReachIn T x (E.qi (E.Q.length - 1)) := by
  have hind := gb_induced hO
  obtain ⟨hp, hx'⟩ := hx
  have hQr : D.Γ.ReachIn T (E.qi p) (E.qi (E.Q.length - 1)) :=
    hind.reachIn (E.sep_qi_reach (A := T) (a := p) (b := E.Q.length - 1) (by omega) (by omega)
      (fun j h1 h2 => hT _ j h1 ⟨by omega, Or.inl rfl⟩))
  rcases hx' with h | ⟨hxP, hprop⟩
  · rw [← h]; exact hQr
  · obtain ⟨hxv, hxω, -⟩ := hO.hPd x hxP
    obtain ⟨i, hi⟩ := hfree x hxv hxω
    obtain ⟨y, w, hry, hyw, hyP, hwP⟩ :=
      gb_exit (X := (Pd : Set V)) hxP (D.Γ.reachIn_symm hi) (hO.hPdt i)
    have hoff : ∀ y', D.Γ.ReachIn ({z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ∩ ↑Pd) x y' →
        D.ReachOff {z | z ∈ E.Q} x y' := by
      intro y' h
      refine D.Γ.reachIn_mono ?_ h
      rintro v ⟨⟨hv, hvω, -⟩, hvP⟩
      exact ⟨hv, hvω, (hO.hPd v hvP).2.2⟩
    have hw : w = E.qi p := ((hprop y (hoff y hry)).2 w hyw).resolve_left hwP
    have hpos : ∀ y', D.Γ.ReachIn ({z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ∩ ↑Pd) x y' →
        y' ∈ T := by
      intro y' hy'
      refine hT y' p le_rfl ⟨hp, Or.inr ⟨(hprop y' (hoff y' hy')).1, fun y'' h'' =>
        hprop y'' (D.Γ.reachIn_trans (hoff y' hy') h'')⟩⟩
    have h1 : D.Γ.ReachIn T x y := PGraph.peel_reachIn_of_forall hry hpos
    have hwT : E.qi p ∈ T := hT _ p le_rfl ⟨hp, Or.inl rfl⟩
    rw [hw] at hyw
    exact D.Γ.reachIn_trans h1
      (D.Γ.reachIn_trans (D.Γ.reachIn_of_adj hyw (hpos y hry) hwT) hQr)
theorem gb_reach_pos (hO : OuterSpec D Pd E) {q : ℕ} (hq : q < E.Q.length) (hq1 : 1 ≤ q)
    {A : List V} (hA : D.Γ.IsPathFT A (D.t ⟨m - 1, by omega⟩) (E.qi q)) (hAω : D.ω ∉ A)
    (hAQ : ∀ x ∈ A, x ∈ E.Q → x = E.qi q) (hAPd : ∀ x ∈ A, x ∉ Pd) {x : V}
    (hx : D.Γ.ReachIn {w | w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ A} (E.qi 0) x) {p : ℕ}
    (hp : PosOf D Pd E x p) : p ≤ q := by
  have hm := E.hm
  have hind := gb_induced hO
  have hvert : ∀ v, v ∈ E.D.Γ.verts ↔ v ∈ D.Γ.verts ∧ v ∉ Pd := fun v => gb_vert hO
  have hω : E.D.ω = D.ω := hO.hω
  have hAE : E.D.Γ.IsPathFT A (E.D.t ⟨m - 1, by omega⟩) (E.qi q) := by
    rw [hO.ht]
    exact hind.isPathFT_of hA (fun z hz => (hvert z).2 ⟨hA.mem_verts hz, hAPd z hz⟩)
  have htq : E.qi q ≠ E.D.t ⟨m - 1, by omega⟩ := by
    intro h
    exact E.hQt ⟨m - 1, by omega⟩ (by show m - 1 < m; omega) (h ▸ E.qi_mem hq)
  obtain ⟨y, M, hAr, hy, hM⟩ := gb_tail hAE.reverse htq
  have hMA : ∀ v ∈ M, v ∈ A := fun v hv =>
    List.mem_reverse.1 (by rw [hAr]; exact List.mem_cons_of_mem _ hv)
  have hqM : E.qi q ∉ M := by
    have hnd := hAE.reverse.1.nodup
    rw [hAr] at hnd
    exact (List.nodup_cons.1 hnd).1
  have hMQ : ∀ v ∈ M, v ∉ E.Q := by
    intro v hv hvQ
    have := hAQ v (hMA v hv) hvQ
    exact hqM (by rw [← this]; exact hv)
  have hMω : E.D.ω ∉ M := fun h => hAω (hω ▸ hMA _ h)
  obtain ⟨side, hs1, hs2, hs3, -⟩ := E.gb_sides hq hM hMQ hMω hy
  have hcC : ∀ c, c ≠ D.ω → c ∉ A → c ∈ E.sepC1 q M → ∃ k < q, c = E.qi k := by
    intro c hcω hcA hc
    rcases E.gb_mem_C hc with h | ⟨k, hk, h⟩ | h
    · exact absurd (h.trans hω) hcω
    · rcases hk.lt_or_eq with hk | hk
      · exact ⟨k, hk, h⟩
      · exact absurd (by rw [h, hk]; exact hA.last_mem) hcA
    · exact absurd (hMA c h) hcA
  have hqC : ∀ p', q < p' → p' < E.Q.length → E.qi p' ∉ E.sepC1 q M := by
    intro p' h1 h2 hmem
    rcases E.gb_mem_C hmem with h | ⟨k, hk, h⟩ | h
    · exact E.qi_ne_ω h2 h
    · have := E.qi_inj h2 (by omega) h
      omega
    · have h3 := hAQ _ (hMA _ h) (E.qi_mem h2)
      have := E.qi_inj h2 hq h3
      omega
  have hhigh : ∀ p', q < p' → p' < E.Q.length → side (E.qi p') := by
    intro p' h1 h2
    have hr := E.sep_qi_reach (A := {v | v ∉ E.sepC1 q M}) (a := p') (b := E.Q.length - 1)
      (by omega) (by omega) (fun j hj1 hj2 => hqC j (by omega) (by omega))
    have hlast := E.qi_last
    have hst : side (E.D.t ⟨m + 1, by omega⟩) :=
      hs2 ⟨m + 1, by omega⟩ (by show m + 1 ≠ m - 1; omega) (by show m + 1 ≠ m; omega)
        (by rw [← hlast]; exact hqC _ (by omega) (by omega))
    rw [← hlast] at hst
    exact (ExtData.sep_side_iff hs1 hr (fun v hv => hv)).2 hst
  have key : ∀ v, D.Γ.ReachIn {w | w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ A} (E.qi 0) v →
      (∃ k < q, v = E.qi k) ∨
      (v ∈ Pd ∧ ∃ k < q, ∃ y', D.ReachOff {z | z ∈ E.Q} v y' ∧ D.Γ.adj y' (E.qi k)) ∨
      (v ∈ E.D.Γ.verts ∧ v ∉ E.sepC1 q M ∧ ¬ side v) := by
    intro v hv
    unfold PGraph.ReachIn at hv
    induction hv with
    | refl => exact Or.inl ⟨0, by omega, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hadj, ⟨hbv, hbω, hbA⟩, ⟨hcv, hcω, hcA⟩⟩ := hbc
      rcases ih with ⟨k, hk, rfl⟩ | ⟨hbP, k, hk, y', hry, hya⟩ | ⟨hbE, hbC, hbs⟩
      · by_cases hcP : c ∈ Pd
        · exact Or.inr (Or.inl ⟨hcP, k, hk, c, D.Γ.reachIn_refl _ _, D.Γ.adj_symm hadj⟩)
        · have hcE : c ∈ E.D.Γ.verts := (hvert c).2 ⟨hcv, hcP⟩
          by_cases hcC' : c ∈ E.sepC1 q M
          · exact Or.inl (hcC c hcω hcA hcC')
          · refine Or.inr (Or.inr ⟨hcE, hcC', hs3 k hk c ?_ hcC'⟩)
            exact (hind.2 _ _).2 ⟨hadj, E.qi_verts (by omega), hcE⟩
      · obtain ⟨r, -, hroot⟩ := hO.hroot b hbP
        have hr : E.qi k = r := ((hroot y' hry).2 _ hya).resolve_left
          (fun h => (hO.hPd _ h).2.2 (E.qi_mem (by omega)))
        rcases (hroot b (D.Γ.reachIn_refl _ _)).2 c hadj with hcP | hcr
        · refine Or.inr (Or.inl ⟨hcP, k, hk, y', ?_, hya⟩)
          have hbQ := (hO.hPd b hbP).2.2
          have hcQ := (hO.hPd c hcP).2.2
          exact D.Γ.reachIn_trans
            (D.Γ.reachIn_of_adj (D.Γ.adj_symm hadj) ⟨hcv, hcω, hcQ⟩ ⟨hbv, hbω, hbQ⟩) hry
        · exact Or.inl ⟨k, hk, by rw [hcr, ← hr]⟩
      · by_cases hcP : c ∈ Pd
        · exfalso
          obtain ⟨r, hrQ, hroot⟩ := hO.hroot c hcP
          have hbr : b = r := ((hroot c (D.Γ.reachIn_refl _ _)).2 b (D.Γ.adj_symm hadj)).resolve_left
            (fun h => ((hvert b).1 hbE).2 h)
          obtain ⟨p', hp', hrp⟩ := E.mem_Q.1 hrQ
          have hbq : b = E.qi p' := hbr.trans hrp.symm
          have hqp : q < p' := by
            by_contra hle
            exact hbC (by rw [hbq]; exact E.gb_qi_mem_C (by omega) M)
          exact hbs (by rw [hbq]; exact hhigh p' hqp hp')
        · have hcE : c ∈ E.D.Γ.verts := (hvert c).2 ⟨hcv, hcP⟩
          by_cases hcC' : c ∈ E.sepC1 q M
          · exact Or.inl (hcC c hcω hcA hcC')
          · refine Or.inr (Or.inr ⟨hcE, hcC', fun hsc => hbs ((hs1 b c ?_ hbC hcC').2 hsc)⟩)
            exact (hind.2 _ _).2 ⟨hadj, hbE, hcE⟩
  by_contra hpq
  push_neg at hpq
  obtain ⟨hplt, hp'⟩ := hp
  rcases key x hx with ⟨k, hk, rfl⟩ | ⟨hxP, k, hk, y', hry, hya⟩ | ⟨hxE, hxC, hxs⟩
  · rcases hp' with h | ⟨hxP, -⟩
    · have := E.qi_inj hplt (by omega) h
      omega
    · exact (hO.hPd _ hxP).2.2 (E.qi_mem (by omega))
  · rcases hp' with h | ⟨-, hprop⟩
    · exact (hO.hPd _ hxP).2.2 (by rw [← h]; exact E.qi_mem hplt)
    · rcases (hprop y' hry).2 _ hya with h | h
      · exact (hO.hPd _ h).2.2 (E.qi_mem (by omega))
      · have := E.qi_inj (by omega) hplt h
        omega
  · rcases hp' with h | ⟨hxP, -⟩
    · exact hxs (by rw [← h]; exact hhigh p hpq hplt)
    · exact ((hvert x).1 hxE).2 hxP
end outer
lemma gb_noFree_rot {m : ℕ} (E : ExtData V m) (k : Fin m) : (E.old.rotate k).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi⟩ := E.peel_old_noFree x hx hxω
  refine ⟨(finRotate m ^ (k : ℕ)).symm i, ?_⟩
  show E.old.ReachOff ∅ (E.old.t ((finRotate m ^ (k : ℕ)) ((finRotate m ^ (k : ℕ)).symm i))) x
  rw [Equiv.apply_symm_apply]
  exact hi
theorem marker_transfer (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (A : ℕ → List V) (z : V) (hA : AFam (j + 1) K A z)
    {k0 iz : ℕ} (hiz : iz < E.Q.length) (hz : E.qi iz = z) (hk0 : k0 ≤ iz)
    {ku : ℕ} {u : V} (hF : E.First k0 ku u)
    (Pd' : Finset V) (E' : ExtData V (2 * j + 2))
    (hO' : OuterSpec (E.old.rotate ⟨1, by omega⟩) Pd' E')
    (A'' : List V) (z'' : V) (hpre : A'' <+: A (j + 2))
    (hA'' : E.old.Γ.IsPathFT A'' (K.t ⟨2 * j + 2, by omega⟩) z'')
    (hz'' : z'' ∈ E.old.seg ⟨2 * j + 3, by omega⟩)
    (ht'' : ∀ x ∈ A'', x ∈ E.old.seg ⟨2 * j + 3, by omega⟩ → x = z'') :
    Marker (E.old.rotate ⟨1, by omega⟩) Pd' E' z'' u := by
  have hD1t : ∀ (x : ℕ) (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2),
      (x + 1) % (2 * (j + 1) + 2) = b → (E.old.rotate ⟨1, by omega⟩).t ⟨x, hx⟩ = K.t ⟨b, hb⟩ := by
    intro x hx b hb e
    show E.D.t (Fin.castLE _ ((finRotate _ ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ))
      ⟨x, hx⟩)) = K.t ⟨b, hb⟩
    rw [hO.ht]
    congr 1
    apply Fin.ext
    simp only [Fin.val_castLE]
    rw [Pairing.val_rot]
    exact e
  have hD1seg : (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ =
      E.old.seg ⟨2 * j + 3, by omega⟩ := by
    show E.old.seg ((finRotate _ ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ))
      ⟨2 * j + 2, by omega⟩) = _
    congr 1
    apply Fin.ext
    rw [Pairing.val_rot]
    show (2 * j + 2 + 1) % (2 * (j + 1) + 2) = 2 * j + 3
    rw [Nat.mod_eq_of_lt (by omega)]
  have hEt : ∀ (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2), E.D.t ⟨b, hb⟩ = K.t ⟨b, hb⟩ := by
    intro b hb; rw [hO.ht]
  have hAi := hA.tight
  have hAiω : K.ω ∉ A (j + 1 + 2) := hA.avoid (j + 1 + 2) (by omega) (by omega)
  have hAiQ : ∀ x ∈ A (j + 1 + 2), x ∈ E.Q → x = z :=
    fun x hx hxQ => hA.tight' x hx (hO.hQ x hxQ)
  have hAiPd : ∀ x ∈ A (j + 1 + 2), x ∉ Pd := gb_avoid_Pd hO hAi hAiω (hO.hPdt _) hAiQ
  have hind := gb_induced hO
  have hvert : ∀ v, v ∈ E.D.Γ.verts ↔ v ∈ K.Γ.verts ∧ v ∉ Pd := fun v => gb_vert hO
  have htm1 : E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ = K.t ⟨2 * (j + 1) + 1, by omega⟩ := by
    rw [hO.ht]; exact congrArg K.t (Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * (j + 1) + 1; omega))
  have hAiE : E.D.Γ.IsPathFT (A (j + 1 + 2)) (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) (E.qi iz) := by
    rw [htm1, hz]
    exact hind.isPathFT_of hAi (fun x hx => (hvert x).2 ⟨hAi.mem_verts hx, hAiPd x hx⟩)
  have hzt : E.qi iz ≠ E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    intro h
    exact E.hQt ⟨2 * (j + 1) + 2 - 1, by omega⟩ (by show 2 * (j + 1) + 2 - 1 < 2 * (j + 1) + 2; omega)
      (h ▸ E.qi_mem hiz)
  obtain ⟨u0, M, hAr, hzu0, hM⟩ := gb_tail hAiE.reverse hzt
  have hMA : ∀ x ∈ M, x ∈ A (j + 1 + 2) := fun x hx =>
    List.mem_reverse.1 (by rw [hAr]; exact List.mem_cons_of_mem _ hx)
  have hzM : E.qi iz ∉ M := by
    have hnd := hAiE.reverse.1.nodup
    rw [hAr] at hnd
    exact (List.nodup_cons.1 hnd).1
  have hMQ : ∀ x ∈ M, x ∉ E.Q := by
    intro x hx hxQ
    have := hAiQ x (hMA x hx) hxQ
    exact hzM (by rw [hz, ← this]; exact hx)
  have hω : E.D.ω = K.ω := hO.hω
  have hMω : E.D.ω ∉ M := fun h => hAiω (hω ▸ hMA _ h)
  have hML : ∀ x ∈ M, x ∈ E.Lset := by
    intro x hx
    have hr : E.D.Γ.ReachIn {w | w ∈ E.D.Γ.verts ∧ w ≠ E.D.ω ∧ w ∉ {z | z ∈ E.Q}}
        (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) x :=
      PGraph.peel_reach_prefix hM.reverse (List.mem_reverse.2 hx) (fun w hw =>
        ⟨hM.mem_verts (List.mem_reverse.1 hw),
          fun e => hMω (by rw [← e]; exact List.mem_reverse.1 hw),
          hMQ w (List.mem_reverse.1 hw)⟩)
    refine E.peel_mem_Lset.2 ⟨hM.mem_verts hx, fun e => hMω (by rw [← e]; exact hx), hMQ x hx,
      ⟨2 * (j + 1) + 2 - 1, by omega⟩, (by show 2 * (j + 1) + 2 - 1 < 2 * (j + 1) + 2; omega), hr⟩
  have hu0L : u0 ∈ E.Lset := hML u0 hM.first_mem
  have hA''A : ∀ x ∈ A'', x ∈ A (j + 2) := fun x hx => hpre.subset hx
  have hA''ω : E.D.ω ∉ A'' := fun h => hA.avoid (j + 2) (by omega) (by omega) (hω ▸ hA''A _ h)
  have hA''Ai : ∀ x ∈ A'', x ∉ A (j + 1 + 2) := fun x hx hx' =>
    hA.disj (j + 2) (j + 1 + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hA''A x hx) hx'
  have hA''Q : ∀ x ∈ A'', x ∈ E'.Q → x = z'' :=
    fun x hx hxQ => ht'' x hx (hD1seg ▸ hO'.hQ x hxQ)
  have ht1 : (E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 - 1, by omega⟩ = K.t ⟨2 * j + 2, by omega⟩ :=
    hD1t _ _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hA''D1 : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT A''
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 - 1, by omega⟩) z'' := by
    rw [ht1]; exact hA''
  have hA''Pd : ∀ x ∈ A'', x ∉ Pd' :=
    gb_avoid_Pd hO' hA''D1 hA''ω (hO'.hPdt _) hA''Q
  have hz''1 : z'' ∈ (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ := by
    rw [hD1seg]; exact hz''
  have hz''Q : z'' ∈ E'.Q :=
    ((hO'.hseg z'' hz''1).resolve_right (hA''Pd z'' hA''.last_mem))
  obtain ⟨q, hq, hqz⟩ := E'.mem_Q.1 hz''Q
  have hq0 : E'.qi 0 = E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    rw [E'.qi_zero, hO'.ht, htm1]
    exact hD1t _ _ _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exfalso
      rw [h, hq0] at hqz
      exact hA''Ai z'' hA''.last_mem (by rw [← hqz, htm1]; exact hAi.first_mem)
    · exact h
  have hII : ∀ x ∈ M, ∀ p, PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' x p → p ≤ q := by
    intro x hx p hp
    have hr : E.D.Γ.ReachIn {w | w ∈ E.old.Γ.verts ∧ w ≠ E.D.ω ∧ w ∉ A''}
        (E.D.t ⟨2 * (j + 1) + 2 - 1, by omega⟩) x :=
      PGraph.peel_reach_prefix hM.reverse (List.mem_reverse.2 hx) (fun w hw =>
        ⟨Finset.mem_insert_of_mem (hML w (List.mem_reverse.1 hw)),
          fun e => hMω (by rw [← e]; exact List.mem_reverse.1 hw),
          fun h => hA''Ai w h (hMA w (List.mem_reverse.1 hw))⟩)
    have hr' := E.peel_old_inducedIn.reachIn_of hr (fun w hw => hw.1)
    rw [← hq0] at hr'
    exact gb_reach_pos hO' hq hq1 (A := A'') (by rw [← hqz] at hA''D1; exact hA''D1) hA''ω
      (fun x hx hxQ => (hA''Q x hx hxQ).trans hqz.symm) hA''Pd hr' hp
  obtain ⟨⟨hku, huL, hadj⟩, -, -⟩ := id hF
  have hu_seg := E.mem_old_seg_of_adj huL hku hadj
  have hidx : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * j + 3; omega)
  rw [hidx, ← hD1seg] at hu_seg
  obtain ⟨p, hp⟩ := gb_pos_of_seg hO' hu_seg
  refine ⟨p, q, hq, hqz, ?_, hp⟩
  by_contra hpq
  push_neg at hpq
  by_cases huM : u ∈ M
  · exact absurd (hII u huM p hp) (by omega)
  have hTmem : ∀ y p', PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' y p' → y ∈ E.Lset := by
    intro y p' h
    obtain ⟨hyv, hyω⟩ := gb_pos_mem hO' h
    exact (E.peel_mem_W.1 hyv).resolve_left hyω
  let T : Set V := {x | ∃ p', q < p' ∧ PosOf (E.old.rotate ⟨1, by omega⟩) Pd' E' x p'}
  have hT : ∀ x ∈ T, x ∉ M ∧ x ∈ E.Lset := by
    rintro x ⟨p', hp', hpos⟩
    exact ⟨fun hxM => absurd (hII x hxM p' hpos) (by omega), hTmem x p' hpos⟩
  have hlast : E'.qi (E'.Q.length - 1) = E.D.t ⟨0, by omega⟩ := by
    rw [E'.qi_last, hO'.ht, hEt]
    exact hD1t _ _ _ _ (by rw [show 2 * j + 2 + 1 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self])
  have hplen := hp.1
  have ht0 : E.D.t ⟨0, by omega⟩ ∈ T :=
    ⟨E'.Q.length - 1, by omega, by omega, Or.inl hlast⟩
  have hroute := gb_route hO' (gb_noFree_rot E _) hp (T := T)
    (fun y p' hpp' hpos => ⟨p', by omega, hpos⟩)
  rw [hlast] at hroute
  exact E.gb_order (by omega) hiz hM hMQ hMω hzu0 hu0L hF hk0 hT ⟨p, hpq, hp⟩ ht0
    (E.peel_old_inducedIn.reachIn hroute)
end PDisc
end GNW
end

-- === MOD 120: GNW.DiscL2GeoC ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
lemma gc_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := gc_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy
lemma gc_chain_side (G : PGraph V) (Cm : V → Prop) (side : V → Prop)
    (h1 : ∀ u v, G.adj u v → ¬ Cm u → ¬ Cm v → (side u ↔ side v)) :
    ∀ (l : List V) (x y : V), (x :: l).IsChain G.adj → (x :: l).getLast? = some y →
      (∀ z ∈ x :: l, ¬ Cm z) → (side x ↔ side y)
  | [], x, y, _, hy, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hy; subst hy; rfl
  | b :: t, x, y, hc, hy, hC => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hy
    have := gc_chain_side G Cm side h1 t b y hc.2 hy (fun z hz => hC z (List.mem_cons_of_mem _ hz))
    exact (h1 x b hc.1 (hC x (by simp)) (hC b (by simp))).trans this
lemma gc_path_hit (G : PGraph V) (Cm : V → Prop) (side : V → Prop)
    (h1 : ∀ u v, G.adj u v → ¬ Cm u → ¬ Cm v → (side u ↔ side v)) {l : List V} {x y : V}
    (hl : G.IsPathFT l x y) (hx : side x) (hy : ¬ side y) : ∃ z ∈ l, Cm z := by
  by_contra hno
  push_neg at hno
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
  exact hy ((gc_chain_side G Cm side h1 t x y hl.1.isChain hl.2.2 hno).1 hx)
section Qfacts
variable {m : ℕ} (E : ExtData V m)
lemma gc_qi {k : ℕ} (hk : k < E.Q.length) : E.qi k = E.Q[k] :=
  List.getD_eq_getElem E.Q E.D.ω hk
lemma gc_qi_mem {k : ℕ} (hk : k < E.Q.length) : E.qi k ∈ E.Q := by
  rw [gc_qi E hk]; exact List.getElem_mem hk
lemma gc_qi_inj {j k : ℕ} (hj : j < E.Q.length) (hk : k < E.Q.length) (h : E.qi j = E.qi k) :
    j = k := by
  rw [gc_qi E hj, gc_qi E hk] at h
  exact (E.hQ.1.2.2.1.getElem_inj_iff).1 h
lemma gc_mem_Q {x : V} (hx : x ∈ E.Q) : ∃ k < E.Q.length, E.qi k = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨k, hk, gc_qi E hk⟩
lemma gc_qi_ne_ω {k : ℕ} (hk : k < E.Q.length) : E.qi k ≠ E.D.ω :=
  fun h => E.hQω (h ▸ gc_qi_mem E hk)
lemma gc_Q_split {k : ℕ} (hk : k < E.Q.length) :
    E.Q = E.Q.take k ++ E.qi k :: E.Q.drop (k + 1) := by
  rw [gc_qi E hk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
lemma gc_pre {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.IsPathFT (E.Q.take k ++ [E.qi k]) (E.D.t ⟨m, by omega⟩) (E.qi k) := by
  have h := E.hQ
  rw [gc_Q_split E hk] at h
  exact h.split.1
lemma gc_suf {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.IsPathFT (E.qi k :: E.Q.drop (k + 1)) (E.qi k) (E.D.t ⟨m + 1, by omega⟩) := by
  have h := E.hQ
  rw [gc_Q_split E hk] at h
  exact h.split.2
lemma gc_mem_pre {k : ℕ} (hk : k < E.Q.length) {x : V} (hx : x ∈ E.Q.take k ++ [E.qi k]) :
    ∃ j, j ≤ k ∧ j < E.Q.length ∧ E.qi j = x := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_take] at hj
    refine ⟨j, by omega, by omega, ?_⟩
    rw [gc_qi E (by omega), List.getElem_take]
  · exact ⟨k, le_rfl, hk, (List.mem_singleton.1 hx).symm⟩
lemma gc_mem_suf {k : ℕ} (hk : k < E.Q.length) {x : V} (hx : x ∈ E.qi k :: E.Q.drop (k + 1)) :
    ∃ j, k ≤ j ∧ j < E.Q.length ∧ E.qi j = x := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨k, le_rfl, hk, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.length_drop] at hj
    refine ⟨k + 1 + j, by omega, by omega, ?_⟩
    rw [gc_qi E (by omega), List.getElem_drop]
lemma gc_Lset_not_Q {x : V} (hx : x ∈ E.Lset) : x ∉ E.Q := (Finset.mem_filter.1 hx).2.2.1
lemma gc_Lset_ne_ω {x : V} (hx : x ∈ E.Lset) : x ≠ E.D.ω := (Finset.mem_filter.1 hx).2.1
lemma gc_Lset_verts {x : V} (hx : x ∈ E.Lset) : x ∈ E.D.Γ.verts := (Finset.mem_filter.1 hx).1
lemma gc_rot_ω_tm : E.D.Γ.rot E.D.ω (E.D.t ⟨m, by omega⟩) = E.D.t ⟨m + 1, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  rw [← E.D.tN_of_lt hn (j := m) (by omega), E.D.rot_tN hn, E.D.tN_of_lt hn (by omega)]
lemma gc_rot_iter_last {j : ℕ} (hj : j < m + 1) :
    (E.D.Γ.rot E.D.ω)^[j + 1] (E.D.t ⟨m + 1, by omega⟩) = E.D.t ⟨j, by omega⟩ := by
  have hn : 0 < m + 2 := by omega
  rw [← E.D.tN_of_lt hn (j := m + 1) (by omega), E.D.rot_iterate_tN hn,
    E.D.tN_eq_of_mod hn (j := j) (by rw [show m + 1 + (j + 1) = j + (m + 2) by omega,
      Nat.add_mod_right]), E.D.tN_of_lt hn]
lemma gc_onFace_qi {k : ℕ} (hk : k < E.Q.length) :
    E.D.Γ.OnFace E.D.ω (E.D.t ⟨m + 1, by omega⟩) (E.qi k) := by
  refine ⟨E.Q.length - 1 - k + 1, ?_⟩
  have h := E.facial.1 (E.Q.length - 1 - k) (by omega)
  rw [List.getD_reverse (l := E.Q) (E.Q.length - 1 - k) (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 - k) = k by omega] at h
  have hs := E.D.Γ.dartSeq_shift (E.D.t ⟨m, by omega⟩) E.D.ω 1 (E.Q.length - 1 - k + 1)
  have h1 : E.D.Γ.dartSeq (E.D.t ⟨m, by omega⟩) E.D.ω 1 = (E.D.ω, E.D.t ⟨m + 1, by omega⟩) := by
    show (E.D.ω, E.D.Γ.rot E.D.ω (E.D.t ⟨m, by omega⟩)) = _
    rw [gc_rot_ω_tm]
  rw [h1] at hs
  unfold PGraph.faceSeq
  rw [← hs, show 1 + (E.Q.length - 1 - k + 1) = E.Q.length - 1 - k + 2 by omega]
  exact h
public def gcNxt (k : ℕ) : V := if k + 1 < E.Q.length then E.qi (k + 1) else E.D.ω
lemma gc_faceSeq_qi {j : ℕ} (hj : j < E.Q.length) :
    E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1 - j) = E.qi j := by
  have h := E.facial.1 (E.Q.length - 1 - j) (by omega)
  rw [show E.Q.length - 1 - j + 2 = E.Q.length + 1 - j by omega,
    List.getD_reverse (l := E.Q) (E.Q.length - 1 - j) (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 - j) = j by omega] at h
  exact h
lemma gc_rot_nxt {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.rot (E.qi k) (gcNxt E k) = E.prev k := by
  have key : E.D.Γ.rot (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1))
      (E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k)) =
      E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) := rfl
  have h1 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 1) = E.qi k := by
    rw [show E.Q.length - k + 1 = E.Q.length + 1 - k by omega]; exact gc_faceSeq_qi E hk
  have h2 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k) = gcNxt E k := by
    unfold gcNxt
    split_ifs with h
    · rw [show E.Q.length - k = E.Q.length + 1 - (k + 1) by omega]; exact gc_faceSeq_qi E h
    · rw [show E.Q.length - k = 1 by omega]; rfl
  have h3 : E.D.Γ.faceSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length - k + 2) = E.prev k := by
    unfold ExtData.prev
    split_ifs with h
    · subst h
      rw [Nat.sub_zero]
      show (E.D.Γ.dartSeq (E.D.t ⟨m, by omega⟩) E.D.ω (E.Q.length + 1)).2 = E.D.ω
      rw [E.facial.2]
    · rw [show E.Q.length - k + 2 = E.Q.length + 1 - (k - 1) by omega]
      exact gc_faceSeq_qi E (by omega)
  rw [h1, h2, h3] at key
  exact key
lemma gc_qi_zero : E.qi 0 = E.D.t ⟨m, by omega⟩ := by
  have h := E.hQ.2.1
  rw [List.head?_eq_getElem?] at h
  unfold ExtData.qi
  rw [List.getD_eq_getElem?_getD, h]
  rfl
lemma gc_adj_prev {k : ℕ} (hk : k < E.Q.length) : E.D.Γ.adj (E.qi k) (E.prev k) := by
  unfold ExtData.prev
  split_ifs with h
  · subst h; rw [gc_qi_zero]; exact E.D.Γ.adj_symm (E.D.t_adj _)
  · have hc := List.isChain_iff_getElem.mp E.hQ.1.2.1 (k - 1) (by omega)
    rw [← gc_qi E (by omega), ← gc_qi E (by omega), show k - 1 + 1 = k by omega] at hc
    exact E.D.Γ.adj_symm hc
lemma gc_prev_not_Lset (k : ℕ) : E.prev k ∉ E.Lset := by
  intro h
  unfold ExtData.prev at h
  split_ifs at h with h0
  · exact gc_Lset_ne_ω E h rfl
  · by_cases hk : k - 1 < E.Q.length
    · exact gc_Lset_not_Q E h (gc_qi_mem E hk)
    · have : E.qi (k - 1) = E.D.ω := List.getD_eq_default _ _ (by omega)
      exact gc_Lset_ne_ω E h this
lemma gc_nxt_not_Lset (k : ℕ) : gcNxt E k ∉ E.Lset := by
  intro h
  unfold gcNxt at h
  split_ifs at h with h0
  · exact gc_Lset_not_Q E h (gc_qi_mem E h0)
  · exact gc_Lset_ne_ω E h rfl
end Qfacts
section Sides
variable {m : ℕ} (E : ExtData V m)
theorem gc_sides {e : Fin (m + 2)} (he : (e : ℕ) < m + 1) {P : List V}
    (hP : E.D.Γ.IsPathFT P (E.D.t ⟨m + 1, by omega⟩) (E.D.t e)) (hPω : E.D.ω ∉ P) :
    ∃ side : V → Prop,
      (∀ u v, E.D.Γ.adj u v → u ∉ E.D.ω :: P → v ∉ E.D.ω :: P → (side u ↔ side v)) ∧
      (∀ k < E.Q.length, E.qi k ∉ E.D.ω :: P → ¬ side (E.qi k)) ∧
      (∀ i : Fin (m + 2), (i : ℕ) < e → E.D.t i ∉ E.D.ω :: P → side (E.D.t i)) ∧
      (∀ l1 l2 p v n x, E.D.ω :: P = l1 ++ p :: v :: n :: l2 → E.D.Γ.adj v x →
        x ∉ E.D.ω :: P → E.D.Γ.InArc v p n x → ¬ side x) ∧
      (∀ l1 p x, E.D.ω :: P = l1 ++ [p, E.D.t e] → E.D.Γ.adj (E.D.t e) x →
        x ∉ E.D.ω :: P → E.D.Γ.InArc (E.D.t e) p E.D.ω x → ¬ side x) := by
  have hne : E.D.t ⟨m + 1, by omega⟩ ≠ E.D.t e := by
    intro h; have := congrArg Fin.val (E.D.t_inj h); simp at this; omega
  have hlen := hP.two_le_length hne
  have hC : E.D.Γ.IsCycle (E.D.ω :: P) := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hP.2.1
    refine ⟨⟨List.cons_ne_nil _ _, ?_, List.nodup_cons.2 ⟨hPω, hP.1.nodup⟩, ?_⟩, ?_,
      E.D.ω, E.D.t e, rfl, ?_, E.D.Γ.adj_symm (E.D.t_adj e)⟩
    · exact List.isChain_cons_cons.2 ⟨E.D.t_adj _, hP.1.isChain⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact E.D.ω_mem
      · exact hP.mem_verts hx
    · simp only [List.length_cons] at hlen ⊢; omega
    · rw [List.getLast?_cons_cons]; exact hP.2.2
  obtain ⟨side, h1, h2, -, h4⟩ := E.D.Γ.cycle_sides hC
  set C := E.D.ω :: P with hCdef
  have hCne : C ≠ [] := hC.1.1
  have hL : C.length = P.length + 1 := rfl
  have c0 : PGraph.cycAt C hC.1.1 0 = E.D.ω := by
    rw [PGraph.cycAt_of_lt _ (by rw [hL]; omega)]; rfl
  have c1 : PGraph.cycAt C hC.1.1 (0 + 1) = E.D.t ⟨m + 1, by omega⟩ := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hP.2.1
    rw [PGraph.cycAt_of_lt _ (by rw [hL]; omega)]
    simp only [hCdef, ht, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
  have cl : PGraph.cycAt C hC.1.1 (0 + C.length - 1) = E.D.t e := by
    rw [Nat.zero_add, PGraph.cycAt_of_lt _ (by omega)]
    have h2' : C[C.length - 1]? = some (E.D.t e) := by
      rw [← List.getLast?_eq_getElem?]
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hP.2.1
      rw [hCdef, ht, List.getLast?_cons_cons, ← ht]; exact hP.2.2
    rw [List.getElem?_eq_getElem (by omega)] at h2'
    exact Option.some.inj h2'
  refine ⟨side, fun u v huv hu hv => h1 u v huv hu hv, ?_, ?_, ?_, ?_⟩
  · intro k hk hkC
    have := h4 0 (E.qi k)
    rw [c0, c1] at this
    exact this (gc_onFace_qi E hk) hkC
  · intro i hi hiC
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 0) (E.D.t i) := by rw [c0]; exact E.D.t_adj i
    have := (h2 0 (E.D.t i) hadj hiC).1
    rw [c0, c1, cl] at this
    apply this
    refine ⟨(i : ℕ) + 1, by omega, ?_, ?_⟩
    · rw [gc_rot_iter_last E (by omega)]
    · intro j' hj' heq
      rcases Nat.eq_zero_or_pos j' with h0 | h0
      · subst h0
        have := congrArg Fin.val (E.D.t_inj heq); simp at this; omega
      · obtain ⟨j, rfl⟩ : ∃ j, j' = j + 1 := ⟨j' - 1, by omega⟩
        rw [gc_rot_iter_last E (by omega)] at heq
        have := congrArg Fin.val (E.D.t_inj heq); simp at this; omega
  · intro l1 l2 p v n x hdec hvx hxC harc
    have hlen' : C.length = l1.length + 3 + l2.length := by
      have := congrArg List.length hdec
      simp only [List.length_append, List.length_cons] at this; omega
    have hget : ∀ i (hi : i < C.length), C[i] = (l1 ++ p :: v :: n :: l2)[i]'(by
        rw [← hdec]; exact hi) := fun i hi => List.getElem_of_eq hdec hi
    have cv : PGraph.cycAt C hC.1.1 (l1.length + 1) = v := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have cn : PGraph.cycAt C hC.1.1 (l1.length + 1 + 1) = n := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega), List.getElem_append_right (by omega)]
      simp only [show l1.length + 1 + 1 - l1.length = 2 by omega]
      rfl
    have cp : PGraph.cycAt C hC.1.1 (l1.length + 1 + C.length - 1) = p := by
      rw [PGraph.cycAt_congr _ (k' := l1.length) (by
          rw [show l1.length + 1 + C.length - 1 = l1.length + C.length by omega,
            Nat.add_mod_right]),
        PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 (l1.length + 1)) x := by rw [cv]; exact hvx
    have := (h2 (l1.length + 1) x hadj hxC).2
    rw [cv, cn, cp] at this
    exact this harc
  · intro l1 p x hdec hvx hxC harc
    have hlen' : C.length = l1.length + 2 := by
      have := congrArg List.length hdec
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    have hget : ∀ i (hi : i < C.length), C[i] = (l1 ++ [p, E.D.t e])[i]'(by
        rw [← hdec]; exact hi) := fun i hi => List.getElem_of_eq hdec hi
    have cv : PGraph.cycAt C hC.1.1 (l1.length + 1) = E.D.t e := by
      rw [PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have cn : PGraph.cycAt C hC.1.1 (l1.length + 1 + 1) = E.D.ω := by
      rw [PGraph.cycAt_congr _ (k' := 0) (by rw [show l1.length + 1 + 1 = C.length by omega,
        Nat.mod_self, Nat.zero_mod]), c0]
    have cp : PGraph.cycAt C hC.1.1 (l1.length + 1 + C.length - 1) = p := by
      rw [PGraph.cycAt_congr _ (k' := l1.length) (by
          rw [show l1.length + 1 + C.length - 1 = l1.length + C.length by omega,
            Nat.add_mod_right]),
        PGraph.cycAt_of_lt _ (by omega), hget _ (by omega)]
      simp [List.getElem_append_right]
    have hadj : E.D.Γ.adj (PGraph.cycAt C hC.1.1 (l1.length + 1)) x := by rw [cv]; exact hvx
    have := (h2 (l1.length + 1) x hadj hxC).2
    rw [cv, cn, cp] at this
    exact this harc
end Sides
section Anchor
variable {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')
lemma gc_old_inducedIn : E.old.Γ.InducedIn E.D.Γ :=
  PDisc.sub_inducedIn _ _ _ _ _ _ _
lemma gc_anchors_sel {w : V} (h : w ∈ P'.sel) : E.anchors P' w = {w} := by
  unfold ExtData.anchors; rw [if_pos h]
lemma gc_anchors_nsel {w : V} (h : w ∉ P'.sel) : E.anchors P' w = E.old.Γ.att P'.S w := by
  unfold ExtData.anchors; rw [if_neg h]
lemma gc_W_Lset {y : V} (hy : y ∈ E.old.Γ.verts) (hyω : y ≠ E.D.ω) : y ∈ E.Lset := by
  have hy' : y ∈ insert E.D.ω E.Lset := hy
  rcases Finset.mem_insert.1 hy' with h | h
  · exact absurd h hyω
  · exact h
lemma gc_not_S {y : V} (hys : y ∉ P'.sel) (hyω : y ≠ E.D.ω) : y ∉ P'.S := by
  intro h
  rcases Finset.mem_insert.1 h with h | h
  · exact hyω h
  · exact hys h
lemma gc_anchor_mem {y r : V} (hy : E.anchors P' y = {r}) : y ∈ E.old.Γ.verts ∧ y ≠ E.D.ω := by
  by_cases hys : y ∈ P'.sel
  · exact ⟨P'.sel_verts hys, fun h => P'.ω_not_mem_sel (show E.D.ω ∈ P'.sel by rw [← h]; exact hys)⟩
  · rw [gc_anchors_nsel E P' hys] at hy
    have hr : r ∈ E.old.Γ.att P'.S y := by rw [hy]; exact Finset.mem_singleton_self r
    obtain ⟨-, w, hw, -⟩ := E.old.Γ.mem_att.1 hr
    have hy' := E.old.Γ.mem_of_mem_comp hw
    refine ⟨(Finset.mem_sdiff.1 hy').1, fun h => (Finset.mem_sdiff.1 hy').2 ?_⟩
    rw [h]; exact P'.ω_mem_S
lemma gc_thru {y r s0 : V} (hy : E.anchors P' y = {r}) {c : List V}
    (hc : E.old.Γ.IsPathFT c s0 y) (hs0 : s0 ∈ P'.S) : r ∈ c := by
  by_cases hys : y ∈ P'.sel
  · rw [gc_anchors_sel E P' hys, Finset.singleton_inj] at hy
    rw [← hy]; exact hc.last_mem
  obtain ⟨hyv, hyω⟩ := gc_anchor_mem E P' hy
  rw [gc_anchors_nsel E P' hys] at hy
  have hyS := gc_not_S E P' hys hyω
  have key : ∀ (l : List V) (x : V), (x :: l).IsChain E.old.Γ.adj →
      (∀ z ∈ x :: l, z ∈ E.old.Γ.verts) → (x :: l).getLast? = some y →
      (∀ z ∈ x :: l, z ∈ E.old.Γ.comp P'.S y) ∨ ∃ p ∈ x :: l, p ∈ E.old.Γ.att P'.S y := by
    intro l
    induction l with
    | nil =>
      intro x _ _ hx
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      subst hx
      left; intro z hz
      rw [List.mem_singleton.1 hz]
      exact E.old.Γ.mem_comp_self (Finset.mem_sdiff.2 ⟨hyv, hyS⟩)
    | cons b t ih =>
      intro x hch hv hx
      rw [List.isChain_cons_cons] at hch
      rw [List.getLast?_cons_cons] at hx
      rcases ih b hch.2 (fun z hz => hv z (List.mem_cons_of_mem _ hz)) hx with hall | ⟨p, hp, hpa⟩
      · have hb := hall b (by simp)
        by_cases hxS : x ∈ P'.S
        · right
          exact ⟨x, by simp, E.old.Γ.mem_att_of_adj hb (E.old.Γ.adj_symm hch.1) hxS⟩
        · left
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact E.old.Γ.mem_comp_of_adj hb (E.old.Γ.adj_symm hch.1) hxS
          · exact hall z hz
      · right; exact ⟨p, List.mem_cons_of_mem _ hp, hpa⟩
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hc.2.1
  rcases key t s0 hc.1.isChain (fun z hz => hc.mem_verts hz) hc.2.2 with hall | ⟨p, hp, hpa⟩
  · exact absurd (hall s0 (by simp)) (E.old.Γ.not_mem_comp_of_mem hs0)
  · rw [hy] at hpa; rw [← Finset.mem_singleton.1 hpa]; exact hp
lemma gc_reach_anchor {w r : V} (hw : E.anchors P' w = {r}) :
    E.old.Γ.ReachIn {z | z ∈ E.old.Γ.verts ∧ E.anchors P' z = {r}} w r := by
  by_cases hws : w ∈ P'.sel
  · rw [gc_anchors_sel E P' hws, Finset.singleton_inj] at hw
    rw [hw]; exact Relation.ReflTransGen.refl
  obtain ⟨hwv, hwω⟩ := gc_anchor_mem E P' hw
  have hw' := hw
  rw [gc_anchors_nsel E P' hws] at hw'
  have hwS := gc_not_S E P' hws hwω
  have hr : r ∈ E.old.Γ.att P'.S w := by rw [hw']; exact Finset.mem_singleton_self r
  obtain ⟨hrS, u, hu, hur⟩ := E.old.Γ.mem_att.1 hr
  have hrsel : r ∈ P'.sel := by
    rcases Finset.mem_insert.1 hrS with h | h
    · exfalso; rw [h] at hr; exact P'.ω_not_mem_att w hr
    · exact h
  have hsub : (↑(E.old.Γ.comp P'.S w) : Set V) ⊆
      {z | z ∈ E.old.Γ.verts ∧ E.anchors P' z = {r}} := by
    intro z hz
    have hz' : z ∈ E.old.Γ.comp P'.S w := hz
    refine ⟨E.old.Γ.mem_verts_of_mem_comp hz', ?_⟩
    have hzs : z ∉ P'.sel := fun h =>
      E.old.Γ.not_mem_of_mem_comp hz' (Finset.mem_insert_of_mem h)
    rw [gc_anchors_nsel E P' hzs, E.old.Γ.att_eq_of_mem hz', hw']
  have hwc : w ∈ E.old.Γ.comp P'.S w := E.old.Γ.mem_comp_self (Finset.mem_sdiff.2 ⟨hwv, hwS⟩)
  refine Relation.ReflTransGen.tail (E.old.Γ.reachIn_mono hsub (E.old.Γ.reachIn_of_mem_comp hwc hu))
    ⟨hur, hsub hu, ?_⟩
  exact ⟨P'.sel_verts hrsel, gc_anchors_sel E P' hrsel⟩
lemma gc_group_path {w1 wL r : V} (h1 : E.anchors P' w1 = {r}) (hL : E.anchors P' wL = {r}) :
    ∃ γ, E.D.Γ.IsPathFT γ wL w1 ∧ ∀ x ∈ γ, x ∈ E.Lset ∧ E.anchors P' x = {r} := by
  have hreach := E.old.Γ.reachIn_trans (gc_reach_anchor E P' hL)
    (E.old.Γ.reachIn_symm (gc_reach_anchor E P' h1))
  obtain ⟨hv, -⟩ := gc_anchor_mem E P' hL
  obtain ⟨γ, hγ, hγA⟩ := E.old.Γ.exists_isPathFT_of_reachIn hreach hv ⟨hv, hL⟩
  refine ⟨γ, (gc_old_inducedIn E).isPathFT hγ, fun x hx => ?_⟩
  obtain ⟨hxv, hxa⟩ := hγA x hx
  exact ⟨gc_W_Lset E hxv (gc_anchor_mem E P' hxa).2, hxa⟩
end Anchor
section Entry
variable {m : ℕ} {K : PDisc V (m + 2)} {Pd : Finset V} {E : ExtData V m}
lemma gc_DK (hO : OuterSpec K Pd E) : E.D.Γ.InducedIn K.Γ := by
  rw [hO.hΓ]; exact K.Γ.inducedIn_restrict _ (fun _ _ h hu hv => ⟨h, hu, hv⟩)
lemma gc_Dverts (hO : OuterSpec K Pd E) : E.D.Γ.verts = K.Γ.verts \ Pd := by
  rw [hO.hΓ]; rfl
lemma gc_old_path (hO : OuterSpec K Pd E) {s : Fin (m + 2)} (hs : (s : ℕ) < m) {l : List V}
    {y : V} (hl : K.Γ.IsPathFT l (K.t s) y) (hω : K.ω ∉ l) (hQ : ∀ x ∈ l, x ∉ E.Q) :
    (∀ x ∈ l, x ∈ E.Lset) ∧ E.D.Γ.IsPathFT l (K.t s) y := by
  have hnPd : ∀ x ∈ l, x ∉ Pd := by
    intro x hx hxPd
    obtain ⟨l1, l2, hl12, h1, -⟩ := hl.exists_split hx
    have hsub : ∀ z ∈ l1 ++ [x], z ∈ l := by
      intro z hz; rw [hl12]
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ hz
      · rw [List.mem_singleton.1 hz]; exact List.mem_append_right _ (by simp)
    have hr : K.ReachOff {z | z ∈ E.Q} (K.t s) x := by
      apply h1.reachIn
      intro z hz
      have hz' := hsub z hz
      exact ⟨hl.mem_verts hz', fun h => hω (h ▸ hz'), hQ z hz'⟩
    obtain ⟨r, -, hroot⟩ := hO.hroot x hxPd
    exact hO.hPdt s (hroot _ (K.Γ.reachIn_symm hr)).1
  have hD : E.D.Γ.IsPathFT l (K.t s) y := by
    refine (gc_DK hO).isPathFT_of hl (fun x hx => ?_)
    rw [gc_Dverts hO]
    exact Finset.mem_sdiff.2 ⟨hl.mem_verts hx, hnPd x hx⟩
  refine ⟨fun x hx => ?_, hD⟩
  obtain ⟨l1, l2, hl12, h1, -⟩ := hD.exists_split hx
  have hsub : ∀ z ∈ l1 ++ [x], z ∈ l := by
    intro z hz; rw [hl12]
    rcases List.mem_append.1 hz with hz | hz
    · exact List.mem_append_left _ hz
    · rw [List.mem_singleton.1 hz]; exact List.mem_append_right _ (by simp)
  have hωD : E.D.ω = K.ω := hO.hω
  refine Finset.mem_filter.2 ⟨hD.mem_verts hx, fun h => hω (by rw [← hωD, ← h]; exact hx),
    hQ x hx, s, hs, ?_⟩
  rw [congrFun hO.ht s]
  apply h1.reachIn
  intro z hz
  have hz' := hsub z hz
  exact ⟨hD.mem_verts hz', fun h => hω (by rw [← hωD, ← h]; exact hz'), hQ z hz'⟩
lemma gc_entry (hO : OuterSpec K Pd E) {s : Fin (m + 2)} (hs : (s : ℕ) < m) {l : List V} {y : V}
    (hl : K.Γ.IsPathFT l (K.t s) y) (hω : K.ω ∉ l) (hhit : ∃ x ∈ l, x ∈ E.Q) :
    ∃ c q, c ++ [q] <+: l ∧ q ∈ E.Q ∧ (∀ x ∈ c, x ∈ E.Lset) ∧
      E.D.Γ.IsPathFT (c ++ [q]) (K.t s) q ∧
      ∃ u, E.old.Γ.IsPathFT c (K.t s) u ∧ E.D.Γ.adj u q := by
  obtain ⟨l1, a, l2, hl12, ha, h1⟩ := gc_first_split (· ∈ E.Q) l hhit
  subst hl12
  have hpre := hl.split.1
  have hl1ne : l1 ≠ [] := by
    rintro rfl
    have : a = K.t s := by simpa using hl.2.1
    exact E.hQt s hs (by rw [congrFun hO.ht s, ← this]; exact ha)
  obtain ⟨c, u, hcu0⟩ := (List.eq_nil_or_concat l1).resolve_left hl1ne
  rw [List.concat_eq_append] at hcu0
  subst hcu0
  have hcu : K.Γ.IsPathFT (c ++ [u]) (K.t s) u := by
    have h := hpre
    rw [List.append_assoc, List.singleton_append] at h
    exact h.split.1
  obtain ⟨hcL, hcD⟩ := gc_old_path hO hs hcu (fun h => hω (List.mem_append_left _ h))
    (fun x hx => h1 x hx)
  have hcO : E.old.Γ.IsPathFT (c ++ [u]) (K.t s) u :=
    (gc_old_inducedIn E).isPathFT_of hcD (fun x hx => Finset.mem_insert_of_mem (hcL x hx))
  have haD : a ∈ E.D.Γ.verts := E.hQ.mem_verts ha
  have hpreD : E.D.Γ.IsPathFT (c ++ [u] ++ [a]) (K.t s) a := by
    refine (gc_DK hO).isPathFT_of hpre (fun x hx => ?_)
    rcases List.mem_append.1 hx with hx | hx
    · exact gc_Lset_verts E (hcL x hx)
    · rw [List.mem_singleton.1 hx]; exact haD
  have hua : E.D.Γ.adj u a :=
    hpreD.1.adj_of_usesEdge (Or.inl ⟨c, [], by simp⟩)
  exact ⟨c ++ [u], a, ⟨l2, by simp⟩, ha, hcL, hpreD, u, hcO, hua⟩
end Entry
section Rot
variable {m : ℕ} (E : ExtData V m)
lemma gc_aIdx_eq {k : ℕ} {w : V} (h : ∃ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = w) :
    E.aIdx k w = Nat.find h := by
  unfold ExtData.aIdx; rw [dif_pos h]
lemma gc_arc_last {k : ℕ} (hk : k < E.Q.length) {u w : V} (hu : E.D.Γ.adj (E.qi k) u)
    (hw : E.D.Γ.adj (E.qi k) w) (hwL : w ∈ E.Lset) (huw : u ≠ w)
    (hle : E.aIdx k u ≤ E.aIdx k w) : E.D.Γ.InArc (E.qi k) (gcNxt E k) w u := by
  have hb := gc_adj_prev E hk
  have exu := E.D.Γ.rot_orbit hb hu
  have exw := E.D.Γ.rot_orbit hb hw
  rw [gc_aIdx_eq E exu, gc_aIdx_eq E exw] at hle
  set a := Nat.find exu with ha
  set c := Nat.find exw with hc
  have hau : (E.D.Γ.rot (E.qi k))^[a] (E.prev k) = u := Nat.find_spec exu
  have hcw : (E.D.Γ.rot (E.qi k))^[c] (E.prev k) = w := Nat.find_spec exw
  have hcmin : ∀ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = w → c ≤ j :=
    fun j h => Nat.find_min' exw h
  clear_value a c
  have hlt : a < c := by
    rcases Nat.lt_or_ge a c with h | h
    · exact h
    · exfalso; apply huw
      rw [← hau, ← hcw, show a = c by omega]
  refine ⟨a + 1, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, gc_rot_nxt E hk]; exact hau
  · intro j' hj' heq
    rcases Nat.eq_zero_or_pos j' with h0 | h0
    · subst h0
      simp only [Function.iterate_zero, id_eq] at heq
      rw [← heq] at hwL
      exact gc_nxt_not_Lset E k hwL
    · obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
      rw [Function.iterate_succ_apply, gc_rot_nxt E hk] at heq
      have := hcmin i heq
      omega
lemma gc_arc_first {k : ℕ} (hk : k < E.Q.length) {u w : V} (hu : E.D.Γ.adj (E.qi k) u)
    (hw : E.D.Γ.adj (E.qi k) w) (hwL : w ∈ E.Lset) (huL : u ∈ E.Lset) (huw : u ≠ w)
    (hle : E.aIdx k w ≤ E.aIdx k u) : E.D.Γ.InArc (E.qi k) w (E.prev k) u := by
  have hb := gc_adj_prev E hk
  have exu := E.D.Γ.rot_orbit hb hu
  have exw := E.D.Γ.rot_orbit hb hw
  rw [gc_aIdx_eq E exu, gc_aIdx_eq E exw] at hle
  set a := Nat.find exu with ha
  set c := Nat.find exw with hc
  have hau : (E.D.Γ.rot (E.qi k))^[a] (E.prev k) = u := Nat.find_spec exu
  have hcw : (E.D.Γ.rot (E.qi k))^[c] (E.prev k) = w := Nat.find_spec exw
  have hamin : ∀ j, (E.D.Γ.rot (E.qi k))^[j] (E.prev k) = u → a ≤ j :=
    fun j h => Nat.find_min' exu h
  clear_value a c
  have hlt : c < a := by
    rcases Nat.lt_or_ge c a with h | h
    · exact h
    · exfalso; apply huw
      rw [← hau, ← hcw, show a = c by omega]
  refine ⟨a - c, by omega, ?_, ?_⟩
  · rw [← hcw, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hau
  · intro j' hj' heq
    rw [← hcw, ← Function.iterate_add_apply] at heq
    rcases Nat.eq_zero_or_pos (j' + c) with h0 | h0
    · have hc0 : c = 0 := by omega
      rw [hc0] at hcw
      simp only [Function.iterate_zero, id_eq] at hcw
      rw [← hcw] at hwL
      exact gc_prev_not_Lset E k hwL
    · have h2 : (E.D.Γ.rot (E.qi k))^[a - (j' + c)] (E.prev k) = u := by
        rw [← heq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact hau
      have := hamin _ h2
      omega
end Rot
lemma gc_last_spec {m : ℕ} (E : ExtData V m) {kL : ℕ} {w : V} (hL : E.Last kL w) :
    ∀ k u, E.AttEdge k u → k ≤ kL ∧ (k = kL → E.aIdx kL u ≤ E.aIdx kL w) := by
  intro k u hku
  have h := hL.2 k u hku
  unfold ExtData.AttLt at h
  push_neg at h
  refine ⟨h.1, fun hk => ?_⟩
  have := h.2 hk.symm
  rwa [hk] at this
lemma gc_first_spec {m : ℕ} (E : ExtData V m) {k1 : ℕ} {u : V} (hF : E.First 0 k1 u) :
    ∀ k w, E.AttEdge k w → k1 ≤ k ∧ (k = k1 → E.aIdx k1 u ≤ E.aIdx k w) := by
  intro k w hkw
  have h := hF.2.2 k w hkw (Nat.zero_le _)
  unfold ExtData.AttLt at h
  push_neg at h
  exact h
theorem gc_core (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {r : V} {k1 kL : ℕ} {w1 wL : V}
    (h1 : E.AttEdge k1 w1) (hLe : E.AttEdge kL wL) (hr1 : E.anchors P' w1 = {r})
    (hrL : E.anchors P' wL = {r})
    (hlast : ∀ k u, E.AttEdge k u → k ≤ kL ∧ (k = kL → E.aIdx kL u ≤ E.aIdx kL wL))
    (hfirst : ∀ iz u, iz < E.Q.length → E.qi iz = z → E.AttEdge iz u →
      k1 < iz ∨ (k1 = iz ∧ E.aIdx k1 w1 ≤ E.aIdx iz u)) : False := by
  have ht : ∀ i, E.D.t i = K.t i := congrFun hO.ht
  have hA1 : K.Γ.IsPathFT (A 1) (K.t ⟨0, by omega⟩) (K.t ⟨2 * 0 + 2 + 1, by omega⟩) :=
    hA.full 1 le_rfl le_rfl
  have hA2 : K.Γ.IsPathFT (A 2) (K.t ⟨1, by omega⟩) z := hA.tight
  have hω1 : K.ω ∉ A 1 := hA.avoid 1 le_rfl (by norm_num)
  have hω2 : K.ω ∉ A 2 := hA.avoid 2 (by norm_num) le_rfl
  have hdisj : List.Disjoint (A 1) (A 2) :=
    hA.disj 1 2 le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num)
  have htight : ∀ x ∈ A 2, x ∈ E.Q → x = z := fun x hx hxQ => hA.tight' x hx (hO.hQ x hxQ)
  have hhit2 : ∃ x ∈ A 2, x ∈ E.Q := by
    by_contra hno
    push_neg at hno
    obtain ⟨hL2, -⟩ := gc_old_path hO (s := ⟨1, by omega⟩) (by norm_num) hA2 hω2 hno
    have hzL := hL2 z hA2.last_mem
    rcases hO.hseg z hA.zseg with h | h
    · exact gc_Lset_not_Q E hzL h
    · have hzv := gc_Lset_verts E hzL
      rw [gc_Dverts hO] at hzv
      exact (Finset.mem_sdiff.1 hzv).2 h
  obtain ⟨c2, q2, hpre2, hq2, hc2L, hc2D, u2, hc2O, hu2⟩ :=
    gc_entry hO (s := ⟨1, by omega⟩) (by norm_num) hA2 hω2 hhit2
  have hq2z : q2 = z := htight q2 (hpre2.subset (by simp)) hq2
  obtain ⟨iz, hiz, hqiz⟩ := gc_mem_Q E hq2
  subst hqiz
  have hhit1 : ∃ x ∈ A 1, x ∈ E.Q :=
    ⟨_, hA1.last_mem, by rw [← ht]; exact E.hQ.last_mem⟩
  obtain ⟨c1, q1, hpre1, hq1, hc1L, hc1D, u1, hc1O, hu1⟩ :=
    gc_entry hO (s := ⟨0, by omega⟩) (by norm_num) hA1 hω1 hhit1
  obtain ⟨it0, hit0, hqit0⟩ := gc_mem_Q E hq1
  subst hqit0
  have hc1A : ∀ x ∈ c1, x ∈ A 1 := fun x hx => hpre1.subset (List.mem_append_left _ hx)
  have hc2A : ∀ x ∈ c2, x ∈ A 2 := fun x hx => hpre2.subset (List.mem_append_left _ hx)
  have hq1A : E.qi it0 ∈ A 1 := hpre1.subset (by simp)
  have hq2A : E.qi iz ∈ A 2 := hpre2.subset (by simp)
  have hc12 : ∀ x ∈ c1, x ∉ c2 := fun x h1 h2 => hdisj (hc1A x h1) (hc2A x h2)
  have hu1L : u1 ∈ E.Lset := hc1L u1 hc1O.last_mem
  have hu2L : u2 ∈ E.Lset := hc2L u2 hc2O.last_mem
  have hatt1 : E.AttEdge it0 u1 := ⟨hit0, hu1L, E.D.Γ.adj_symm hu1⟩
  have hatt2 : E.AttEdge iz u2 := ⟨hiz, hu2L, E.D.Γ.adj_symm hu2⟩
  have ht0S : K.t ⟨0, by omega⟩ ∈ P'.S := by rw [← ht]; exact P'.t_mem_S ⟨0, by norm_num⟩
  have ht1S : K.t ⟨1, by omega⟩ ∈ P'.S := by rw [← ht]; exact P'.t_mem_S ⟨1, by norm_num⟩
  have hizit : iz < it0 := by
    by_contra hge
    push_neg at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · have hsuf := gc_suf E hiz
      have hc2r := hc2D.reverse
      rw [← ht] at hc2r
      have hP2 := E.D.Γ.isPathFT_append hsuf.reverse hc2r (by
        intro x hx1 hx2
        rw [List.mem_reverse] at hx1 hx2
        rcases List.mem_append.1 hx2 with hx2 | hx2
        · obtain ⟨j, -, hj, rfl⟩ := gc_mem_suf E hiz hx1
          exact absurd (gc_qi_mem E hj) (gc_Lset_not_Q E (hc2L _ hx2))
        · exact List.mem_singleton.1 hx2)
      set P2 := (E.qi iz :: E.Q.drop (iz + 1)).reverse ++ ((c2 ++ [E.qi iz]).reverse).tail
        with hP2def
      have hmemP2 : ∀ x ∈ P2, (∃ j, iz ≤ j ∧ j < E.Q.length ∧ E.qi j = x) ∨ x ∈ c2 := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl (gc_mem_suf E hiz (List.mem_reverse.1 hx))
        · rcases List.mem_append.1 (List.mem_reverse.1 (List.mem_of_mem_tail hx)) with hx | hx
          · exact Or.inr hx
          · exact Or.inl ⟨iz, le_rfl, hiz, (List.mem_singleton.1 hx).symm⟩
      have hωP2 : E.D.ω ∉ P2 := by
        intro h
        rcases hmemP2 _ h with ⟨j, -, hj, hjq⟩ | h
        · exact gc_qi_ne_ω E hj hjq
        · exact gc_Lset_ne_ω E (hc2L _ h) rfl
      obtain ⟨side, s1, s2, s3, -, -⟩ := gc_sides E (e := ⟨1, by omega⟩) (by norm_num) hP2 hωP2
      have hoff : ∀ x ∈ c1, x ∉ E.D.ω :: P2 := by
        intro x hx hxC
        rcases List.mem_cons.1 hxC with h | h
        · exact gc_Lset_ne_ω E (hc1L x hx) h
        · rcases hmemP2 x h with ⟨j, -, hj, hjq⟩ | h
          · exact gc_Lset_not_Q E (hc1L _ hx) (hjq ▸ gc_qi_mem E hj)
          · exact hc12 x hx h
      have hq1off : E.qi it0 ∉ E.D.ω :: P2 := by
        intro hxC
        rcases List.mem_cons.1 hxC with h | h
        · exact gc_qi_ne_ω E hit0 h
        · rcases hmemP2 _ h with ⟨j, hj1, hj, hjq⟩ | h
          · have := gc_qi_inj E hj hit0 hjq; omega
          · exact gc_Lset_not_Q E (hc2L _ h) (gc_qi_mem E hit0)
      have hs0 : side (E.D.t ⟨0, by omega⟩) :=
        s3 ⟨0, by omega⟩ (by norm_num) (by rw [ht]; exact hoff _ hc1O.first_mem)
      have hsq : ¬ side (E.qi it0) := s2 it0 hit0 hq1off
      have hc1D' := hc1D
      rw [← ht] at hc1D'
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P2) side s1 hc1D' hs0 hsq
      rcases List.mem_append.1 hx with hx | hx
      · exact hoff x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hq1off hxC
    · exact hdisj hq1A (by rw [heq]; exact hq2A)
  obtain ⟨hit0kL, hit0eq⟩ := hlast it0 u1 hatt1
  have hfz := hfirst iz u2 hiz hq2z hatt2
  have hk1iz : k1 ≤ iz := by rcases hfz with h | h <;> omega
  have hizL : iz < kL := by omega
  obtain ⟨hk1, hw1L, hadj1⟩ := h1
  obtain ⟨hkL, hwLL, hadjL⟩ := hLe
  obtain ⟨γ, hγ, hγA⟩ := gc_group_path E P' hr1 hrL
  have hγL : ∀ x ∈ γ, x ∈ E.Lset := fun x hx => (hγA x hx).1
  have hsufL := gc_suf E hkL
  have hpreK := gc_pre E hk1
  have hγ' : E.D.Γ.IsPathFT (E.qi kL :: γ) (E.qi kL) w1 :=
    hγ.cons hadjL (fun h => gc_Lset_not_Q E (hγL _ h) (gc_qi_mem E hkL))
  have hPa : E.D.Γ.IsPathFT ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γ)
      (E.D.t ⟨2 * 0 + 2 + 1, by omega⟩) w1 :=
    E.D.Γ.isPathFT_append hsufL.reverse hγ' (by
      intro x hx1 hx2
      rw [List.mem_reverse] at hx1
      rcases List.mem_cons.1 hx2 with h | h
      · exact h
      · obtain ⟨j, -, hj, rfl⟩ := gc_mem_suf E hkL hx1
        exact absurd (gc_qi_mem E hj) (gc_Lset_not_Q E (hγL _ h)))
  have hpre' : E.D.Γ.IsPathFT (w1 :: (E.Q.take k1 ++ [E.qi k1]).reverse) w1
      (E.D.t ⟨2 * 0 + 2, by omega⟩) :=
    hpreK.reverse.cons (E.D.Γ.adj_symm hadj1) (fun h => gc_Lset_not_Q E hw1L (by
      obtain ⟨j, -, hj, hjq⟩ := gc_mem_pre E hk1 (List.mem_reverse.1 h)
      exact hjq ▸ gc_qi_mem E hj))
  set P1 := ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γ) ++ (E.Q.take k1 ++ [E.qi k1]).reverse
    with hP1def
  have hP1 : E.D.Γ.IsPathFT P1 (E.D.t ⟨2 * 0 + 2 + 1, by omega⟩) (E.D.t ⟨2 * 0 + 2, by omega⟩) :=
    E.D.Γ.isPathFT_append hPa hpre' (by
      intro x hx1 hx2
      rcases List.mem_cons.1 hx2 with h | h
      · exact h
      · obtain ⟨j, hj1, hj, hjq⟩ := gc_mem_pre E hk1 (List.mem_reverse.1 h)
        rcases List.mem_append.1 hx1 with h' | h'
        · obtain ⟨j', hj'1, hj', hjj⟩ := gc_mem_suf E hkL (List.mem_reverse.1 h')
          have := gc_qi_inj E hj' hj (hjj.trans hjq.symm); omega
        · exact absurd (hjq ▸ gc_qi_mem E hj) (gc_Lset_not_Q E (hγL _ h')))
  have hmemP1 : ∀ x ∈ P1, (∃ j, kL ≤ j ∧ j < E.Q.length ∧ E.qi j = x) ∨ x ∈ γ ∨
      (∃ j, j ≤ k1 ∧ j < E.Q.length ∧ E.qi j = x) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl (gc_mem_suf E hkL (List.mem_reverse.1 hx))
      · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (gc_mem_pre E hk1 (List.mem_reverse.1 hx)))
  have hLoff : ∀ x, x ∈ E.Lset → x ∉ γ → x ∉ E.D.ω :: P1 := by
    intro x hxL hxγ hxC
    rcases List.mem_cons.1 hxC with h | h
    · exact gc_Lset_ne_ω E hxL h
    · rcases hmemP1 x h with ⟨j, -, hj, hjq⟩ | h | ⟨j, -, hj, hjq⟩
      · exact gc_Lset_not_Q E hxL (hjq ▸ gc_qi_mem E hj)
      · exact hxγ h
      · exact gc_Lset_not_Q E hxL (hjq ▸ gc_qi_mem E hj)
  have hQoff : ∀ j, j < E.Q.length → k1 < j → j < kL → E.qi j ∉ E.D.ω :: P1 := by
    intro j hj h1j hjL hxC
    rcases List.mem_cons.1 hxC with h | h
    · exact gc_qi_ne_ω E hj h
    · rcases hmemP1 _ h with ⟨j', hj'1, hj', hjj⟩ | h | ⟨j', hj'1, hj', hjj⟩
      · have := gc_qi_inj E hj' hj hjj; omega
      · exact gc_Lset_not_Q E (hγL _ h) (gc_qi_mem E hj)
      · have := gc_qi_inj E hj' hj hjj; omega
  have hωP1 : E.D.ω ∉ P1 := by
    intro h
    rcases hmemP1 _ h with ⟨j, -, hj, hjq⟩ | h | ⟨j, -, hj, hjq⟩
    · exact gc_qi_ne_ω E hj hjq
    · exact gc_Lset_ne_ω E (hγL _ h) rfl
    · exact gc_qi_ne_ω E hj hjq
  obtain ⟨side, s1, s2, s3, s4, s5⟩ :=
    gc_sides E (e := ⟨2 * 0 + 2, by omega⟩) (by norm_num) hP1 hωP1
  have hit2 : ∃ x ∈ c2, x ∈ γ := by
    by_contra hno
    push_neg at hno
    have hc2off : ∀ x ∈ c2, x ∉ E.D.ω :: P1 := fun x hx => hLoff x (hc2L x hx) (hno x hx)
    have hst1 : side (E.D.t ⟨1, by omega⟩) :=
      s3 ⟨1, by omega⟩ (by norm_num) (by rw [ht]; exact hc2off _ hc2O.first_mem)
    rcases hfz with hlt | ⟨heq, hidx⟩
    · have hzoff := hQoff iz hiz hlt hizL
      have hc2D' := hc2D
      rw [← ht] at hc2D'
      obtain ⟨x, hx, hxC⟩ :=
        gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc2D' hst1 (s2 iz hiz hzoff)
      rcases List.mem_append.1 hx with hx | hx
      · exact hc2off x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hzoff hxC
    · rw [← heq] at hidx
      have hu2' : E.D.Γ.adj (E.qi k1) u2 := by rw [heq]; exact E.D.Γ.adj_symm hu2
      have hu2w1 : u2 ≠ w1 := fun h => hno u2 hc2O.last_mem (h ▸ hγ.last_mem)
      have harc := gc_arc_first E hk1 hu2' hadj1 hw1L hu2L hu2w1 hidx
      obtain ⟨γi, hγi⟩ := List.getLast?_eq_some_iff.1 hγ.2.2
      have hnu2 : ¬ side u2 := by
        rcases Nat.eq_zero_or_pos k1 with hk0 | hk0
        · have hp0 : E.prev k1 = E.D.ω := by unfold ExtData.prev; rw [if_pos hk0]
          have hq0 : E.qi k1 = E.D.t ⟨2 * 0 + 2, by omega⟩ := by rw [hk0]; exact gc_qi_zero E
          rw [hp0, hq0] at harc
          rw [hq0] at hu2'
          refine s5 (E.D.ω :: ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γi)) w1 u2 ?_ hu2'
            (hc2off _ hc2O.last_mem) harc
          rw [hP1def, hγi, hk0, gc_qi_zero E]
          simp
        · have hp : E.prev k1 = E.qi (k1 - 1) := by
            unfold ExtData.prev; rw [if_neg (by omega)]
          have htk : E.Q.take k1 = E.Q.take (k1 - 1) ++ [E.qi (k1 - 1)] := by
            rw [gc_qi E (by omega)]
            conv_lhs => rw [show k1 = k1 - 1 + 1 by omega]
            exact List.take_succ_eq_append_getElem (by omega)
          refine s4 (E.D.ω :: ((E.qi kL :: E.Q.drop (kL + 1)).reverse ++ γi))
            (E.Q.take (k1 - 1)).reverse w1 (E.qi k1) (E.prev k1) u2 ?_ hu2'
            (hc2off _ hc2O.last_mem) harc
          rw [hP1def, hγi, hp, htk]
          simp
      have hc2D'' := (gc_old_inducedIn E).isPathFT hc2O
      rw [← ht] at hc2D''
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc2D'' hst1 hnu2
      exact hc2off x hx hxC
  have hit1 : ∃ x ∈ c1, x ∈ γ := by
    by_contra hno
    push_neg at hno
    have hc1off : ∀ x ∈ c1, x ∉ E.D.ω :: P1 := fun x hx => hLoff x (hc1L x hx) (hno x hx)
    have hst0 : side (E.D.t ⟨0, by omega⟩) :=
      s3 ⟨0, by omega⟩ (by norm_num) (by rw [ht]; exact hc1off _ hc1O.first_mem)
    rcases lt_or_eq_of_le hit0kL with hlt | heq
    · have hqoff := hQoff it0 hit0 (by omega) hlt
      have hc1D' := hc1D
      rw [← ht] at hc1D'
      obtain ⟨x, hx, hxC⟩ :=
        gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc1D' hst0 (s2 it0 hit0 hqoff)
      rcases List.mem_append.1 hx with hx | hx
      · exact hc1off x hx hxC
      · rw [List.mem_singleton.1 hx] at hxC; exact hqoff hxC
    · have hidx := hit0eq heq
      have hu1' : E.D.Γ.adj (E.qi kL) u1 := by rw [← heq]; exact E.D.Γ.adj_symm hu1
      have hu1wL : u1 ≠ wL := fun h => hno u1 hc1O.last_mem (h ▸ hγ.first_mem)
      have harc := gc_arc_last E hkL hu1' hadjL hwLL hu1wL hidx
      obtain ⟨γt, hγt⟩ := List.head?_eq_some_iff.1 hγ.2.1
      have hnu1 : ¬ side u1 := by
        rcases Nat.lt_or_ge (kL + 1) E.Q.length with hlt | hge
        · have hn : gcNxt E kL = E.qi (kL + 1) := by unfold gcNxt; rw [if_pos hlt]
          have hd : E.Q.drop (kL + 1) = E.qi (kL + 1) :: E.Q.drop (kL + 1 + 1) := by
            rw [gc_qi E hlt]; exact List.drop_eq_getElem_cons hlt
          refine s4 (E.D.ω :: (E.Q.drop (kL + 1 + 1)).reverse)
            (γt ++ (E.Q.take k1 ++ [E.qi k1]).reverse) (gcNxt E kL) (E.qi kL) wL u1 ?_ hu1'
            (hc1off _ hc1O.last_mem) harc
          rw [hP1def, hγt, hn, hd]
          simp
        · have hn : gcNxt E kL = E.D.ω := by unfold gcNxt; rw [if_neg (by omega)]
          have hd : E.Q.drop (kL + 1) = [] := List.drop_eq_nil_of_le (by omega)
          refine s4 [] (γt ++ (E.Q.take k1 ++ [E.qi k1]).reverse) (gcNxt E kL) (E.qi kL) wL u1
            ?_ hu1' (hc1off _ hc1O.last_mem) harc
          rw [hP1def, hγt, hn, hd]
          simp
      have hc1D'' := (gc_old_inducedIn E).isPathFT hc1O
      rw [← ht] at hc1D''
      obtain ⟨x, hx, hxC⟩ := gc_path_hit E.D.Γ (· ∈ E.D.ω :: P1) side s1 hc1D'' hst0 hnu1
      exact hc1off x hx hxC
  have hthru : ∀ {c : List V} {s0 u : V}, E.old.Γ.IsPathFT c s0 u → s0 ∈ P'.S →
      (∃ x ∈ c, x ∈ γ) → r ∈ c := by
    intro c s0 u hc hs0 ⟨x, hxc, hxγ⟩
    obtain ⟨la, lb, hlab, hpa, -⟩ := hc.exists_split hxc
    have := gc_thru E P' (hγA x hxγ).2 hpa hs0
    rw [hlab]
    rcases List.mem_append.1 this with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (by simp)
  exact hdisj (hc1A r (hthru hc1O ht0S hit1)) (hc2A r (hthru hc2O ht1S hit2))
theorem core_hcE (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {k0 iz : ℕ} (hiz : iz < E.Q.length)
    (hz : E.qi iz = z) (hk0 : k0 ≤ iz) {kL : ℕ} {w' : V} (hL : E.Last kL w')
    (hw' : w' ∈ P'.sel ∨ (E.old.Γ.att P'.S w').card ≤ 1) : ¬ E.StrictIn P' w' k0 := by
  rintro ⟨⟨k1, w1, hE1, hG1, hk1⟩, -⟩
  obtain ⟨r, hrL, hr1⟩ : ∃ r, E.anchors P' w' = {r} ∧ E.anchors P' w1 = {r} := by
    rcases hG1 with h | ⟨hns, -, h2, -⟩
    · exact h
    · exfalso
      rcases hw' with h | h
      · exact hns h
      · rw [gc_anchors_nsel E P' hns] at h2; omega
  refine gc_core K Pd E hO A z hA P' hE1 hL.1 hr1 hrL (gc_last_spec E hL) ?_
  intro iz' u' hiz' hz' _
  left
  have := gc_qi_inj E hiz' hiz (hz'.trans hz.symm)
  omega
theorem core_hcSE (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    {π' : Pairing (2 * 0 + 2)} (P' : E.old.Linkage π') {k1 : ℕ} {u : V} (hF : E.First 0 k1 u)
    (hu : u ∈ P'.sel ∨ (E.old.Γ.att P'.S u).card ≤ 1) {kL : ℕ} {w' : V} (hL : E.Last kL w')
    (hw' : w' ∈ P'.sel ∨ (E.old.Γ.att P'.S w').card ≤ 1) : ¬ E.SameGroup P' u w' := by
  intro hSG
  obtain ⟨r, hr1, hrL⟩ : ∃ r, E.anchors P' u = {r} ∧ E.anchors P' w' = {r} := by
    rcases hSG with h | ⟨hns, -, h2, -⟩
    · exact h
    · exfalso
      rcases hu with h | h
      · exact hns h
      · rw [gc_anchors_nsel E P' hns] at h2; omega
  refine gc_core K Pd E hO A z hA P' hF.1 hL.1 hr1 hrL (gc_last_spec E hL) ?_
  intro iz' u' _ _ hatt
  obtain ⟨h1, h2⟩ := gc_first_spec E hF iz' u' hatt
  rcases lt_or_eq_of_le h1 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h2 h.symm⟩
end PDisc
end GNW
end

-- === MOD 121: GNW.PlanarThomasYuShim ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
theorem faceCycle_noCross' {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < n) {p q : List V}
    (hp : P.IsPathFT p (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 k))
    (hq : P.IsPathFT q (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 l)) : ∃ z, z ∈ p ∧ z ∈ q :=
  P.faceCycle_noCross hC hij hjk hkl hl hp hq
theorem twoConnected_faceCycle' (h2 : P.TwoConnected) {u v : V} (h : P.adj u v) :
    ∃ n, P.IsFaceCycle u v n :=
  P.twoConnected_faceCycle h2 h
theorem ozeki_I' {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozeki_I h0 hx hy hyf hxy hab hpath
theorem ozeki_I0' {u0 v0 x y : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hreach : P.ReachIn ↑P.verts x y) :
    ∃ l, P.IsPathFT l x y ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozeki_I0 h0 hx hy hyf hxy hreach
theorem ozeki_IIb' {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) :=
  P.ozeki_IIb h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q
end PGraph
end GNW
end

-- === MOD 122: GNW.PlanarThomasYu ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
theorem ty_step1 {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {i j k : ℕ} (hi : 0 < i)
    (hij : i ≤ j) (hjk : j < k) (hk : k < n) :
    ∃ X : P.TYSet, X.u0 = u0 ∧ X.v0 = v0 ∧ X.n = n ∧ X.i = i ∧ X.j = j ∧
      UsesEdge X.T (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) ∧ X.Ex = ∅ := by
  have hn3 := hC.three_le
  set S : Finset V := (P.segList u0 v0 i j).toFinset with hSdef
  have hSmem : ∀ z, z ∈ S ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ P.faceSeq u0 v0 t = z := by
    intro z; rw [hSdef, List.mem_toFinset, P.mem_segList]
  have hnotS : ∀ t, t < n → (t < i ∨ j < t) → P.faceSeq u0 v0 t ∉ S := by
    intro t ht hti hS
    obtain ⟨s, hs1, hs2, hst⟩ := (hSmem _).1 hS
    have := hC.seq_inj (by omega) ht hst
    omega
  have hnotS' : ∀ t, j < t → t ≤ n → P.faceSeq u0 v0 t ∉ S := by
    intro t h1 h2
    rcases Nat.lt_or_ge t n with h | h
    · exact hnotS t h (Or.inr h1)
    · have : t = n := by omega
      subst this; rw [hC.seq_n]; exact hnotS 0 (by omega) (Or.inl hi)
  set D := P.tyDelD S with hD
  have hK : ∀ m, j + 1 ≤ m → m < n → D.K (P.faceSeq u0 v0 m) (P.faceSeq u0 v0 (m + 1)) :=
    fun m h1 h2 => ⟨hC.adj_seq m, hnotS' m (by omega) h2.le, hnotS' (m + 1) (by omega) (by omega)⟩
  have hfs : ∀ t, j + 1 + t ≤ n → (P.deleteVerts S).faceSeq (P.faceSeq u0 v0 (j + 1))
      (P.faceSeq u0 v0 (j + 1 + 1)) t = P.faceSeq u0 v0 (j + 1 + t) :=
    P.tyf_restrict_faceSeq_seg D u0 v0 hK
  have hds : ∀ t, j + 1 + t < n → (P.deleteVerts S).dartSeq (P.faceSeq u0 v0 (j + 1))
      (P.faceSeq u0 v0 (j + 1 + 1)) t =
        (P.faceSeq u0 v0 (j + 1 + t), P.faceSeq u0 v0 (j + 1 + t + 1)) :=
    P.tyf_restrict_dartSeq_seg D u0 v0 hK
  have h0 : (P.deleteVerts S).adj (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1)) :=
    hK (j + 1) le_rfl (by omega)
  have hx : (P.deleteVerts S).OnFace (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1))
      (P.faceSeq u0 v0 0) := by
    refine ⟨n - (j + 1), ?_⟩
    rw [hfs _ (by omega), show j + 1 + (n - (j + 1)) = n by omega, hC.seq_n]
  have hcj1 : P.faceSeq u0 v0 (j + 1) ∉ S := hnotS' _ (by omega) (by omega)
  have hy : P.faceSeq u0 v0 (j + 1) ∈ (P.deleteVerts S).verts :=
    Finset.mem_sdiff.2 ⟨hC.seq_mem _, hcj1⟩
  have hxy : P.faceSeq u0 v0 0 ≠ P.faceSeq u0 v0 (j + 1) :=
    hC.seq_ne (by omega) (by omega) (by omega)
  have hab : (P.deleteVerts S).DartOnFace (P.faceSeq u0 v0 (j + 1)) (P.faceSeq u0 v0 (j + 1 + 1))
      (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) := by
    refine ⟨k - (j + 1), ?_⟩
    rw [hds _ (by omega), show j + 1 + (k - (j + 1)) = k by omega]
  have hseg := segList_isPathFT hC (a := j + 1) (b := n) (by omega) (by omega)
  have hpathG : (P.deleteVerts S).IsPathFT (P.segList u0 v0 (j + 1) n).reverse
      (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 (j + 1)) := by
    rw [P.deleteVerts_isPathFT_iff]
    refine ⟨?_, ?_⟩
    · have := hseg.reverse; rwa [hC.seq_n] at this
    · intro z hz
      rw [List.mem_reverse, P.mem_segList] at hz
      obtain ⟨t, h1, h2, rfl⟩ := hz
      exact hnotS' t (by omega) h2
  have huse : UsesEdge (P.segList u0 v0 (j + 1) n).reverse (P.faceSeq u0 v0 k)
      (P.faceSeq u0 v0 (k + 1)) :=
    (segList_usesEdge hC (by omega) (by omega)).reverse
  obtain ⟨T, hTp, hTe, hTt, hTc⟩ :=
    (P.deleteVerts S).ozeki_I' h0 hx hy ⟨0, rfl⟩ hxy hab ⟨_, hpathG, huse⟩
  obtain ⟨hT, hTS⟩ := (P.deleteVerts_isPathFT_iff S).1 hTp
  have hverts : (P.deleteVerts S).verts = P.verts \ S := rfl
  have hw' : ∀ w ∈ P.verts \ (S ∪ T.toFinset), w ∈ (P.deleteVerts S).verts \ T.toFinset := by
    intro w hw
    rw [hverts]
    simp only [Finset.mem_sdiff, Finset.mem_union] at hw ⊢
    tauto
  have hT1 : ∀ w ∈ P.verts \ (S ∪ T.toFinset), (P.att (S ∪ T.toFinset) w \ S).card ≤ 3 := by
    intro w hw
    have := hTt w (hw' w hw)
    rwa [P.tyf_deleteVerts_att] at this
  have hT2 : ∀ w ∈ P.verts \ (S ∪ T.toFinset),
      (∃ z ∈ P.comp (S ∪ T.toFinset) w, (∃ s ∈ S, P.adj z s) ∨
        (∃ t, j + 1 < t ∧ t < n ∧ z = P.faceSeq u0 v0 t)) →
      (P.att (S ∪ T.toFinset) w \ S).card ≤ 2 := by
    rintro w hw ⟨z, hz, hcase⟩
    rw [← P.tyf_deleteVerts_att]
    rcases ((P.deleteVerts S).att T.toFinset w).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he, Finset.card_empty]; omega
    apply hTc w (hw' w hw)
    have hz' : z ∈ (P.deleteVerts S).comp T.toFinset w := by rw [P.tyf_deleteVerts_comp]; exact hz
    refine ⟨z, hz', ?_⟩
    show (P.deleteVerts S).OnFace _ _ z
    rcases hcase with ⟨s, hs, hzs⟩ | ⟨t, ht1, ht2, rfl⟩
    · obtain ⟨y, hy1, hy2, rfl⟩ := (hSmem s).1 hs
      have hzR := Finset.mem_sdiff.1 (P.comp_subset _ _ hz)
      have hzW : z ∈ D.W := Finset.mem_sdiff.2 ⟨hzR.1, fun h => hzR.2 (Finset.mem_union_left _ h)⟩
      obtain ⟨hpT, w1, hw1, hw1p⟩ := (P.deleteVerts S).mem_att.1 hp
      have hcompv : ∀ x ∈ (P.deleteVerts S).comp T.toFinset w, x ∈ (P.deleteVerts S).verts :=
        fun x hx => (Finset.mem_sdiff.1 ((P.deleteVerts S).comp_subset _ _ hx)).1
      have hr1 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts z w1 :=
        (P.deleteVerts S).reachIn_mono (fun x hx => hcompv x hx)
          ((P.deleteVerts S).reachIn_of_mem_comp hz' hw1)
      have hr2 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts w1 p :=
        (P.deleteVerts S).reachIn_of_adj hw1p (hcompv w1 hw1)
          ((P.deleteVerts S).adj_mem' hw1p)
      obtain ⟨T1, T2, -, -, hp2⟩ := hTp.exists_split (List.mem_toFinset.1 hpT)
      have hr3 : (P.deleteVerts S).ReachIn ↑(P.deleteVerts S).verts p (P.faceSeq u0 v0 (j + 1)) :=
        hp2.reachIn (fun x hx => hp2.mem_verts hx)
      have hreach := (P.deleteVerts S).reachIn_trans hr1 ((P.deleteVerts S).reachIn_trans hr2 hr3)
      have hzT : z ≠ P.faceSeq u0 v0 (j + 1) := by
        intro h
        apply hzR.2
        rw [h]
        exact Finset.mem_union_right _ (List.mem_toFinset.2 hT.last_mem)
      have hdeg : ∃ w', D.K z w' := by
        unfold ReachIn at hreach
        rcases Relation.ReflTransGen.cases_head hreach with h | ⟨b, hb, -⟩
        · exact absurd h hzT
        · exact ⟨b, hb.1⟩
      have hm1 : P.Merged D u0 v0 (P.faceSeq u0 v0 (y - 1)) (P.faceSeq u0 v0 y) := by
        have h := P.merged_dartSeq D u0 v0 (y - 1)
        change P.Merged D u0 v0 (P.faceSeq u0 v0 (y - 1)) (P.faceSeq u0 v0 (y - 1 + 1)) at h
        rwa [show y - 1 + 1 = y by omega] at h
      have hm2 := P.tyf_merged_around D hm1 (fun h => (Finset.mem_sdiff.1 h).2 hs) hC.1 (P.adj_symm hzs)
      exact P.merged_onFace D hC.1 (hK (j + 1) le_rfl (by omega))
        (P.merged_dartSeq D u0 v0 (j + 1)) hm2 hzW hdeg ((P.deleteVerts S).reachIn_symm hreach)
    · refine ⟨t - (j + 1), ?_⟩
      rw [hfs _ (by omega)]
      congr 1; omega
  exact ⟨⟨u0, v0, n, i, j, T, hC, hi, hij, by omega, hT, hTS, hT1, hT2, ∅⟩, rfl, rfl, rfl, rfl,
    rfl, hTe, rfl⟩
theorem thomasYu_2_6 (h2 : P.TwoConnected) {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    {i j k : ℕ} (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < n) :
    ∃ l, P.IsPathFT l u0 (P.faceSeq u0 v0 i) ∧
      UsesEdge l (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 (j + 1)) ∧
      UsesEdge l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 (k + 1)) ∧
      P.IsTutte l.toFinset ∧ P.Controls l.toFinset (P.faceSeg u0 v0 i n) := by
  rcases Nat.eq_or_lt_of_le hjk with rfl | hjk'
  · have hn3 := hC.three_le
    have hseg := segList_isPathFT hC (a := i) (b := n) (by omega) (by omega)
    have hp : P.IsPathFT (P.segList u0 v0 i n).reverse u0 (P.faceSeq u0 v0 i) := by
      have h := hseg.reverse
      rw [hC.seq_n] at h
      exact h
    have hu : UsesEdge (P.segList u0 v0 i n).reverse (P.faceSeq u0 v0 j)
        (P.faceSeq u0 v0 (j + 1)) :=
      (segList_usesEdge hC (by omega) (by omega)).reverse
    obtain ⟨l, hl, hle, hlt, hlc⟩ := P.ozeki_I' hC.1 ⟨0, rfl⟩ (hC.seq_mem i) ⟨i, rfl⟩
      (hC.seq_ne_zero hi (by omega)).symm ⟨j, rfl⟩ ⟨_, hp, hu⟩
    refine ⟨l, hl, hle, hle, hlt, hlc.mono ?_⟩
    rintro z ⟨t, -, -, rfl⟩
    exact ⟨t, rfl⟩
  · obtain ⟨X, rfl, rfl, rfl, rfl, rfl, hTf, hEx⟩ := P.ty_step1 hC hi hij hjk' hk
    have hJ : X.GrpOK := by
      intro m hm him hg
      refine X.grp_path_exists hm him hg ⟨?_, ?_⟩ ?_
      · intro u0 v0 z₁ z₂ i j h0 hij hseg hz₁ hz₂ hq₁ hq₂
        exact ozeki_IIb' _ h0 hij hseg hz₁ hz₂ hq₁ hq₂
      · intro u0 v0 x y h0 hx hy hyf hxy hr
        exact ozeki_I0' _ h0 hx hy hyf hxy hr
      · intro z _ hz; rw [hEx] at hz; exact absurd hz (Set.notMem_empty z)
    obtain ⟨ht, hc⟩ := X.fin_tutte_controls hJ
    exact ⟨X.L, X.L_path hJ, X.L_usesEdge hJ, hTf.append_right _, ht, hc⟩
theorem thomasYu_2_7 (h2 : P.TwoConnected) {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    {j₁ j₂ j₃ : ℕ} (h₁ : j₁ < n) (h₂ : j₂ < n) (h₃ : j₃ < n) :
    ∃ l, P.IsCycle l ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₂) (P.faceSeq u0 v0 (j₂ + 1)) ∧
      CycleUsesEdge l (P.faceSeq u0 v0 j₃) (P.faceSeq u0 v0 (j₃ + 1)) ∧
      P.IsTutte l.toFinset ∧ P.Controls l.toFinset {z | P.OnFace u0 v0 z} := by
  have hn3 := hC.three_le
  have hC' := hC.shift j₁
  have rel : ∀ s, s < n → ∃ r, r < n ∧
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r = P.faceSeq u0 v0 s ∧
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1) =
        P.faceSeq u0 v0 (s + 1) ∧ (r = 0 → s = j₁) := by
    intro s hs
    rcases Nat.lt_or_ge s j₁ with h | h
    · refine ⟨s + n - j₁, by omega, ?_, ?_, fun h0 => by omega⟩
      · rw [tyf_faceSeq_shift, show j₁ + (s + n - j₁) = s + n by omega, hC.seq_add_n]
      · rw [tyf_faceSeq_shift, show j₁ + (s + n - j₁ + 1) = (s + 1) + n by omega, hC.seq_add_n]
    · refine ⟨s - j₁, by omega, ?_, ?_, fun h0 => by omega⟩
      · rw [tyf_faceSeq_shift]; congr 1; omega
      · rw [tyf_faceSeq_shift]; congr 1; omega
  obtain ⟨r₂, hr₂, hc₂, hc₂', hz₂⟩ := rel j₂ h₂
  obtain ⟨r₃, hr₃, hc₃, hc₃', hz₃⟩ := rel j₃ h₃
  set s₂ := if r₂ = 0 then 1 else r₂ with hs₂
  set s₃ := if r₃ = 0 then 1 else r₃ with hs₃
  have hs₂1 : 1 ≤ s₂ ∧ s₂ < n := by rw [hs₂]; split_ifs <;> omega
  have hs₃1 : 1 ≤ s₃ ∧ s₃ < n := by rw [hs₃]; split_ifs <;> omega
  obtain ⟨l, hl, hl1, hl2, hlt, hlc⟩ := thomasYu_2_6 P h2 hC' (i := 1) (j := min s₂ s₃)
    (k := max s₂ s₃) one_pos (by omega) (by omega) (by omega)
  have huse : ∀ s, (s = s₂ ∨ s = s₃) → UsesEdge l
      (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) s)
      (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (s + 1)) := by
    rintro s (rfl | rfl)
    · rcases le_total s₂ s₃ with h | h
      · rw [min_eq_left h] at hl1; exact hl1
      · rw [max_eq_left h] at hl2; exact hl2
    · rcases le_total s₂ s₃ with h | h
      · rw [max_eq_right h] at hl2; exact hl2
      · rw [min_eq_right h] at hl1; exact hl1
  have hhead : l.head? = some (P.faceSeq u0 v0 j₁) := hl.2.1
  have hlast : l.getLast? = some (P.faceSeq u0 v0 (j₁ + 1)) := hl.2.2
  have hne : P.faceSeq u0 v0 j₁ ≠ P.faceSeq u0 v0 (j₁ + 1) := by
    have := hC'.seq_ne_zero (s := 1) one_pos (by omega)
    exact fun h => this h.symm
  have hlen2 := hl.two_le_length hne
  have hlen : 3 ≤ l.length := by
    by_contra hlt3
    have hl2' : l.length = 2 := by omega
    have hu := huse s₂ (Or.inl rfl)
    obtain ⟨x, y, rfl⟩ : ∃ x y, l = [x, y] := by
      match l, hl2' with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    have e0 : P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) 0 = P.faceSeq u0 v0 j₁ :=
      rfl
    have e1 : P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) 1 =
        P.faceSeq u0 v0 (j₁ + 1) := rfl
    rcases hu with h | h
    · have h' := h.eq_of_length (by simp)
      simp only [List.cons.injEq, and_true] at h'
      rw [← e0] at h'
      have := hC'.seq_inj (by omega) (by omega) h'.1
      omega
    · have h' := h.eq_of_length (by simp)
      simp only [List.cons.injEq, and_true] at h'
      rw [← e0, ← e1] at h'
      have a1 := h'.2
      have a2 := h'.1
      have hs1 : s₂ = 1 := hC'.seq_inj (by omega) (by omega) a1
      rw [hs1] at a2
      have := hC'.seq_inj (by omega) (by omega) a2
      omega
  have hcyc : P.IsCycle l :=
    ⟨hl.1, hlen, _, _, hhead, hlast, P.adj_symm (hC.adj_seq j₁)⟩
  have hcu1 : CycleUsesEdge l (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) :=
    Or.inr (Or.inl ⟨hhead, hlast⟩)
  have hcuk : ∀ s r, r < n →
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r = P.faceSeq u0 v0 s →
      P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1) =
        P.faceSeq u0 v0 (s + 1) → (r = 0 → s = j₁) →
      (r = 0 ∨ UsesEdge l (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) r)
        (P.faceSeq (P.faceSeq u0 v0 j₁) (P.faceSeq u0 v0 (j₁ + 1)) (r + 1))) →
      CycleUsesEdge l (P.faceSeq u0 v0 s) (P.faceSeq u0 v0 (s + 1)) := by
    intro s r _ hc hc' hz h
    rcases h with h | h
    · rw [hz h]; exact hcu1
    · rw [← hc, ← hc']; exact Or.inl h
  have hcu2 := hcuk j₂ r₂ hr₂ hc₂ hc₂' hz₂ (by
    by_cases h : r₂ = 0
    · exact Or.inl h
    · right; have e : s₂ = r₂ := by rw [hs₂, if_neg h]
      rw [← e]; exact huse s₂ (Or.inl rfl))
  have hcu3 := hcuk j₃ r₃ hr₃ hc₃ hc₃' hz₃ (by
    by_cases h : r₃ = 0
    · exact Or.inl h
    · right; have e : s₃ = r₃ := by rw [hs₃, if_neg h]
      rw [← e]; exact huse s₃ (Or.inr rfl))
  refine ⟨l, hcyc, hcu1, hcu2, hcu3, hlt, hlc.mono ?_⟩
  intro z hz
  obtain ⟨s, hs, rfl⟩ := (hC.onFace_iff z).1 hz
  obtain ⟨r, hr, hcr, -, -⟩ := rel s hs
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · refine ⟨n, by omega, le_rfl, ?_⟩
    rw [hC'.seq_n, ← hcr, h0]
  · exact ⟨r, hpos, hr.le, hcr⟩
end PGraph
end GNW
end

-- === MOD 123: GNW.DiscBase2 ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
public abbrev b2off (G : PGraph V) (r : V) : Set V := {y | y ∈ G.verts ∧ y ≠ r}
lemma b2_fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp
lemma b2_reach_avoid {G : PGraph V} {X : Finset V} {r : V} {A B : Set V}
    (hX : ∀ y ∈ X, ∀ c, G.adj y c → c ∈ X ∨ c = r)
    (hAB : ∀ y ∈ A, y ∉ X → y ∈ B) {a b : V} (h : G.ReachIn A a b) (ha : a ∉ X) (hb : b ∉ X) :
    G.ReachIn B a b := by
  have key : ∀ c, G.ReachIn A a c → (c ∉ X ∧ G.ReachIn B a c) ∨ (c ∈ X ∧ G.ReachIn B a r) := by
    intro c hc
    unfold PGraph.ReachIn at hc
    induction hc with
    | refl => exact Or.inl ⟨ha, G.reachIn_refl _ _⟩
    | @tail b' c' _ hbc ih =>
      rcases ih with ⟨hbX, hb'⟩ | ⟨hbX, hr⟩
      · by_cases hcX : c' ∈ X
        · rcases hX c' hcX b' (G.adj_symm hbc.1) with h' | h'
          · exact absurd h' hbX
          · subst h'; exact Or.inr ⟨hcX, hb'⟩
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hb'
            ⟨hbc.1, hAB _ hbc.2.1 hbX, hAB _ hbc.2.2 hcX⟩⟩
      · by_cases hcX : c' ∈ X
        · exact Or.inr ⟨hcX, hr⟩
        · rcases hX b' hbX c' hbc.1 with h' | h'
          · exact absurd h' hcX
          · subst h'; exact Or.inl ⟨hcX, hr⟩
  rcases key b h with ⟨-, h'⟩ | ⟨h', -⟩
  · exact h'
  · exact absurd h' hb
lemma b2_hang (G : PGraph V) (r s : V) :
    ∀ y ∈ G.verts.filter (fun x => x ≠ r ∧ ¬ G.ReachIn (b2off G r) s x), ∀ c, G.adj y c →
      c ∈ G.verts.filter (fun x => x ≠ r ∧ ¬ G.ReachIn (b2off G r) s x) ∨ c = r := by
  intro y hy c hyc
  by_cases hcr : c = r
  · exact Or.inr hcr
  · left
    obtain ⟨hyv, hyr, hys⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨G.adj_mem' hyc, hcr, fun hc => hys ?_⟩
    exact Relation.ReflTransGen.tail hc ⟨G.adj_symm hyc, ⟨G.adj_mem' hyc, hcr⟩, ⟨hyv, hyr⟩⟩
lemma b2_att_insert (G : PGraph V) {S : Finset V} {z u : V} (hz : ∀ y, G.adj z y → y ∈ S)
    (hu : u ≠ z) : G.att (insert z S) u = G.att S u := by
  refine (G.comp_att_eq_of_disjoint (Finset.subset_insert z S) ?_).2
  intro y hy hyc
  rcases Finset.mem_insert.1 hy with hyz | hyS
  · subst hyz
    obtain ⟨-, hr⟩ := G.mem_comp.1 hyc
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr hu
    exact (Finset.mem_sdiff.1 hwA).2 (hz w (G.adj_symm hw))
  · exact G.not_mem_comp_of_mem hyS hyc
lemma b2_infix_three {a b x y z : V} (h : [a, b] <:+: [x, y, z]) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = z) := by
  obtain ⟨s, t, hst⟩ := h
  rcases s with _ | ⟨s0, _ | ⟨s1, s⟩⟩
  · simp at hst
    exact Or.inl ⟨hst.1, hst.2.1⟩
  · simp at hst
    exact Or.inr ⟨hst.2.1, hst.2.2.1⟩
  · have := congrArg List.length hst
    simp at this
    omega
lemma b2_tail_eq {G : PGraph V} {l₁ l₂ : List V} {x y z : V} (h : G.IsPathFT (l₁ ++ z :: l₂) x y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hnb : ∀ a, G.adj z a → a = x ∨ a = y) : l₂ = [y] := by
  have h2 := h.split.2
  cases l₂ with
  | nil =>
    exfalso
    have := h2.2.2
    simp at this
    exact hzy this
  | cons b t =>
    have hzb : G.adj z b := (List.isChain_cons_cons.1 h2.1.isChain).1
    have hb : G.IsPathFT (b :: t) b y :=
      ⟨h2.1.subseg (List.suffix_cons z (b :: t)).isInfix (by simp), rfl,
        by rw [← h2.2.2, List.getLast?_cons_cons]⟩
    rcases hnb b hzb with hbx | hby
    · exfalso
      subst hbx
      have hhead := h.2.1
      cases l₁ with
      | nil =>
        simp at hhead
        exact hzx hhead
      | cons c l₁' =>
        simp at hhead
        subst hhead
        have hnd : (c :: (l₁' ++ z :: c :: t)).Nodup := h.1.nodup
        exact (List.nodup_cons.1 hnd).1 (by simp)
    · subst hby
      exact hb.eq_singleton
lemma b2_eq_three {G : PGraph V} {l : List V} {x y z : V} (h : G.IsPathFT l x y) (hz : z ∈ l)
    (hzx : z ≠ x) (hzy : z ≠ y) (hnb : ∀ a, G.adj z a → a = x ∨ a = y) : l = [x, z, y] := by
  obtain ⟨l₁, l₂, rfl, -, -⟩ := h.exists_split hz
  have h2 := b2_tail_eq h hzx hzy hnb
  have hr : G.IsPathFT (l₂.reverse ++ z :: l₁.reverse) y x := by
    have := h.reverse
    simpa using this
  have h1 := b2_tail_eq hr hzy hzx (fun a ha => (hnb a ha).symm)
  have h1' : l₁ = [x] := by
    have := congrArg List.reverse h1
    simpa using this
  subst h2; subst h1'; rfl
lemma b2_usesEdge_mem {l : List V} {a b : V} (h : UsesEdge l a b) : a ∈ l ∧ b ∈ l := by
  rcases h with h | h
  · exact ⟨h.subset (by simp), h.subset (by simp)⟩
  · exact ⟨h.subset (by simp), h.subset (by simp)⟩
lemma b2_seg_verts {n : ℕ} (D : PDisc V n) {i : Fin n} {x : V} (hx : x ∈ D.seg i) :
    x ∈ D.Γ.verts := by
  obtain ⟨-, k, rfl⟩ := hx
  exact D.Γ.adj_mem (D.Γ.adj_faceSeq (D.Γ.adj_symm (D.t_adj i)) k)
lemma b2_seg_root {n : ℕ} (D : PDisc V n) (i : Fin n) {X : Finset V} {r : V}
    (hX : ∀ y ∈ X, ∀ c, D.Γ.adj y c → c ∈ X ∨ c = r) (htX : ∀ j, D.t j ∉ X) {u : V}
    (huX : u ∈ X) (hu : u ∈ D.seg i) : r ∈ D.seg i := by
  obtain ⟨-, k, hk⟩ := hu
  have hex : ∃ k, D.Γ.faceSeq (D.t i) D.ω k ∈ X := ⟨k, by rw [hk]; exact huX⟩
  have hk0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hk0
    exact htX i hk0
  obtain ⟨k1, hk1⟩ : ∃ k1, Nat.find hex = k1 + 1 := Nat.exists_eq_succ_of_ne_zero hpos
  have hprev : D.Γ.faceSeq (D.t i) D.ω k1 ∉ X := Nat.find_min hex (by omega)
  rw [hk1] at hk0
  have hadj := D.Γ.adj_faceSeq (D.Γ.adj_symm (D.t_adj i)) k1
  rcases hX _ hk0 _ (D.Γ.adj_symm hadj) with h | h
  · exact absurd h hprev
  · refine ⟨?_, k1, h⟩
    intro hrω
    rw [h, hrω] at hadj
    obtain ⟨j, hj⟩ := D.t_all _ hadj
    exact htX j (by rw [hj]; exact hk0)
public noncomputable def b2Link (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (l : List V)
    (hl : D.Γ.IsPathFT l (D.t 1) (D.t 0)) (hω : D.ω ∉ l) : D.Linkage π where
  path i := if i = 0 then l.reverse else l
  isPath i := by
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl
    · rw [if_pos rfl, hπ]; exact hl.reverse
    · rw [if_neg (by decide), hπ1]; exact hl
  symm i := by
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl
    · rw [hπ, if_neg (by decide), if_pos rfl, List.reverse_reverse]
    · rw [hπ1, if_pos rfl, if_neg (by decide)]
  avoid i := by
    split_ifs
    · simpa using hω
    · exact hω
  disj i j h1 h2 := by
    exfalso
    have hπ1 : π.π 1 = 0 := by have := π.invol 0; rwa [hπ] at this
    rcases b2_fin2 i with rfl | rfl <;> rcases b2_fin2 j with rfl | rfl
    · exact h1 rfl
    · exact h2 hπ.symm
    · exact h2 hπ1.symm
    · exact h1 rfl
lemma b2Link_sel (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (l : List V)
    (hl : D.Γ.IsPathFT l (D.t 1) (D.t 0)) (hω : D.ω ∉ l) :
    (b2Link D hπ l hl hω).sel = l.toFinset := by
  ext x
  rw [Linkage.mem_sel]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.mem_toFinset]
    change x ∈ (if i = 0 then l.reverse else l) at hi
    split_ifs at hi
    · exact List.mem_reverse.1 hi
    · exact hi
  · intro hx
    refine ⟨1, ?_⟩
    change x ∈ (if (1 : Fin 2) = 0 then l.reverse else l)
    rw [if_neg (by decide)]
    exact List.mem_toFinset.1 hx
theorem b2_twoConn (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (h2 : D.Γ.TwoConnected)
    {u w : V} (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ u ∈ L.sel ∧ w ∈ L.sel := by
  have htω : ∀ j, D.t j ≠ D.ω := fun j => (D.Γ.adj_ne (D.t_adj j)).symm
  have hadj : D.Γ.adj (D.t 1) D.ω := D.Γ.adj_symm (D.t_adj 1)
  obtain ⟨n, hC⟩ := D.Γ.twoConnected_faceCycle h2 hadj
  have hn3 := hC.three_le
  have hc1 : D.Γ.faceSeq (D.t 1) D.ω 1 = D.ω := rfl
  have hc2 : D.Γ.faceSeq (D.t 1) D.ω 2 = D.t 0 := by
    show D.Γ.rot D.ω (D.t 1) = D.t 0
    rw [D.t_rot]
    congr 1
  have hidx : ∀ x ∈ D.seg 1, ∃ j, 2 ≤ j ∧ j < n ∧
      (x = D.Γ.faceSeq (D.t 1) D.ω j ∨ x = D.Γ.faceSeq (D.t 1) D.ω (j + 1)) := by
    intro x hx
    obtain ⟨hxω, hxf⟩ := hx
    obtain ⟨a, ha, rfl⟩ := (hC.onFace_iff x).1 hxf
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a
      · refine ⟨n - 1, by omega, by omega, Or.inr ?_⟩
        rw [show n - 1 + 1 = n by omega, hC.seq_n]
      · exact absurd hc1 hxω
    · exact ⟨a, h, ha, Or.inl rfl⟩
  have hne : ∀ j, 2 ≤ j → j < n → D.Γ.faceSeq (D.t 1) D.ω j ≠ D.ω ∧
      D.Γ.faceSeq (D.t 1) D.ω (j + 1) ≠ D.ω := by
    intro j hj2 hjn
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← hc1] at e
      have := hC.seq_inj hjn (by omega) e
      omega
    · rcases Nat.lt_or_ge (j + 1) n with h | h
      · rw [← hc1] at e
        have := hC.seq_inj h (by omega) e
        omega
      · rw [show j + 1 = n by omega, hC.seq_n] at e
        exact htω 1 e
  obtain ⟨j1, hj1, hj1n, hju⟩ := hidx u hu
  obtain ⟨j2, hj2, hj2n, hjw⟩ := hidx w hw
  obtain ⟨l, hl, he1, he2, hlt, hlc⟩ := PGraph.thomasYu_2_6 D.Γ h2 hC (i := 2) (j := min j1 j2)
    (k := max j1 j2) (by norm_num) (le_min hj1 hj2) (min_le_max) (max_lt hj1n hj2n)
  rw [hc2] at hl
  have huse : ∀ j, (j = j1 ∨ j = j2) →
      UsesEdge l (D.Γ.faceSeq (D.t 1) D.ω j) (D.Γ.faceSeq (D.t 1) D.ω (j + 1)) := by
    rintro j (rfl | rfl)
    · rcases le_total j j2 with h | h
      · rw [min_eq_left h] at he1; exact he1
      · rw [max_eq_left h] at he2; exact he2
    · rcases le_total j1 j with h | h
      · rw [max_eq_right h] at he2; exact he2
      · rw [min_eq_right h] at he1; exact he1
  have hωnb : ∀ a, D.Γ.adj D.ω a → a = D.t 1 ∨ a = D.t 0 := by
    intro a ha
    obtain ⟨i, rfl⟩ := D.t_all a ha
    rcases b2_fin2 i with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hωl : D.ω ∉ l := by
    intro hωl
    have h3 := b2_eq_three hl hωl (htω 1).symm (htω 0).symm hωnb
    have hu1 := huse j1 (Or.inl rfl)
    rw [h3] at hu1
    obtain ⟨hn1, hn2⟩ := hne j1 hj1 hj1n
    rcases hu1 with h | h <;> rcases b2_infix_three h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hn2 e2
    · exact hn1 e1
    · exact hn1 e2
    · exact hn2 e1
  have hmem : ∀ x ∈ D.seg 1, ∀ j, 2 ≤ j → j < n → (j = j1 ∨ j = j2) →
      (x = D.Γ.faceSeq (D.t 1) D.ω j ∨ x = D.Γ.faceSeq (D.t 1) D.ω (j + 1)) → x ∈ l := by
    intro x _ j _ _ hj hx
    have := b2_usesEdge_mem (huse j hj)
    rcases hx with rfl | rfl
    · exact this.1
    · exact this.2
  let L : D.Linkage π := b2Link D hπ l hl hωl
  have hsel : L.sel = l.toFinset := b2Link_sel D hπ l hl hωl
  have hS : L.S = insert D.ω l.toFinset := by
    show insert D.ω L.sel = _
    rw [hsel]
  have hωS : ∀ y, D.Γ.adj D.ω y → y ∈ l.toFinset := by
    intro y hy
    rw [List.mem_toFinset]
    rcases hωnb y hy with rfl | rfl
    · exact hl.first_mem
    · exact hl.last_mem
  have hout : ∀ x, x ∈ D.Γ.verts \ L.S → x ≠ D.ω ∧ x ∈ D.Γ.verts \ l.toFinset := by
    intro x hx
    rw [hS] at hx
    obtain ⟨hxv, hxS⟩ := Finset.mem_sdiff.1 hx
    exact ⟨fun e => hxS (e ▸ Finset.mem_insert_self _ _),
      Finset.mem_sdiff.2 ⟨hxv, fun h => hxS (Finset.mem_insert_of_mem h)⟩⟩
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · show D.Γ.IsTutte L.S
    intro x hx
    obtain ⟨hxω, hx'⟩ := hout x hx
    rw [hS, b2_att_insert D.Γ hωS hxω]
    exact hlt x hx'
  · show D.Γ.Controls L.S (D.seg 1)
    rw [D.Γ.controls_iff]
    intro x hxs hx
    obtain ⟨hxω, hx'⟩ := hout x hx
    rw [hS, b2_att_insert D.Γ hωS hxω]
    refine (D.Γ.controls_iff.1 hlc) x ?_ hx'
    obtain ⟨j, hj2, hjn, hxj⟩ := hidx x hxs
    rcases hxj with rfl | rfl
    · exact ⟨j, hj2, hjn.le, rfl⟩
    · exact ⟨j + 1, by omega, by omega, rfl⟩
  · rw [hsel, List.mem_toFinset]
    exact hmem u hu j1 hj1 hj1n (Or.inl rfl) hju
  · rw [hsel, List.mem_toFinset]
    exact hmem w hw j2 hj2 hj2n (Or.inr rfl) hjw
public def b2Mark {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (x : V) : Prop :=
  x ∈ L.sel ∨ (D.Γ.att L.S x).card ≤ 1
theorem b2_reduce (D : PDisc V 2) {π : Pairing 2} (X : Finset V) (r : V) (hXv : X ⊆ D.Γ.verts)
    (hXne : X.Nonempty) (hrX : r ∉ X) (hX : ∀ y ∈ X, ∀ c, D.Γ.adj y c → c ∈ X ∨ c = r)
    (hωX : D.ω ∉ X) (htX : ∀ j, D.t j ∉ X)
    (hcon : ∀ x ∈ D.Γ.verts, x ∉ X → x ≠ D.ω →
      ∃ i : Fin 2, D.Γ.ReachIn (b2off D.Γ D.ω) (D.t i) x)
    (h01 : D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1))
    (IH : ∀ D' : PDisc V 2, D'.Γ.verts.card < D.Γ.verts.card →
      D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) →
      ∀ u w, u ∈ D'.seg 1 → w ∈ D'.seg 1 →
        ∃ L : D'.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w)
    (u w : V) (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w := by
  have hW : D.Γ.verts \ X ⊆ D.Γ.verts := Finset.sdiff_subset
  have hωW : D.ω ∈ D.Γ.verts \ X := Finset.mem_sdiff.2 ⟨D.ω_mem, hωX⟩
  have htv : ∀ j, D.t j ∈ D.Γ.verts := fun j => D.Γ.adj_mem' (D.t_adj j)
  have htW : ∀ i : Fin 2, D.t i ∈ D.Γ.verts \ X ↔ (i : ℕ) < 2 :=
    fun i => ⟨fun _ => i.isLt, fun _ => Finset.mem_sdiff.2 ⟨htv i, htX i⟩⟩
  have hshort : ∀ a b, D.Γ.ReachIn (b2off D.Γ D.ω) a b → a ∉ X → b ∉ X →
      D.Γ.ReachIn {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω} a b :=
    fun a b h ha hb => b2_reach_avoid (B := {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω}) hX
      (fun y hy hyX => ⟨Finset.mem_sdiff.2 ⟨hy.1, hyX⟩, hy.2⟩) h ha hb
  have hcon' : ∀ x ∈ D.Γ.verts \ X, x ≠ D.ω → ∃ i : Fin 2, (i : ℕ) < 2 ∧
      D.Γ.ReachIn {z | z ∈ D.Γ.verts \ X ∧ z ≠ D.ω} (D.t i) x := by
    intro x hx hxω
    obtain ⟨hxv, hxX⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨i, hi⟩ := hcon x hxv hxX hxω
    exact ⟨i, i.isLt, hshort _ _ hi (htX i) hxX⟩
  let D' : PDisc V 2 := D.sub (D.Γ.verts \ X) hW hωW (m := 2) (by norm_num) le_rfl htW
  have hI : D'.Γ.InducedIn D.Γ := D.sub_inducedIn (D.Γ.verts \ X) hW hωW (by norm_num) le_rfl htW
  have hcard : D'.Γ.verts.card < D.Γ.verts.card :=
    Finset.card_lt_card (Finset.sdiff_ssubset hXv hXne)
  have h01' : D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) :=
    hI.reachIn_of (hshort _ _ h01 (htX 0) (htX 1)) (fun z hz => hz.1)
  have hseg' : ∀ x ∈ D.Γ.verts \ X, x ∈ D.seg 1 → x ∈ D'.seg 1 := fun x hx hxs =>
    D.sub_seg_ge (D.Γ.verts \ X) hW hωW (by norm_num) le_rfl htW hcon' hx 1 (by decide) hxs
  have hrseg : ∀ x ∈ D.seg 1, x ∈ X → r ∈ D'.seg 1 := by
    intro x hxs hxX
    have hr := b2_seg_root D 1 hX htX hxX hxs
    exact hseg' r (Finset.mem_sdiff.2 ⟨b2_seg_verts D hr, hrX⟩) hr
  have hfseg : ∀ x ∈ D.seg 1, (if x ∈ X then r else x) ∈ D'.seg 1 := by
    intro x hxs
    split_ifs with hxX
    · exact hrseg x hxs hxX
    · exact hseg' x (Finset.mem_sdiff.2 ⟨b2_seg_verts D hxs, hxX⟩) hxs
  obtain ⟨L', hT', hC', hmu', hmw'⟩ := IH D' hcard h01' _ _ (hfseg u hu) (hfseg w hw)
  let L : D.Linkage π := L'.transfer rfl (fun i => rfl) hI
  have hS : L.S = L'.S := Linkage.transfer_S (D₂ := D) L' rfl (fun i => rfl) hI
  have hsel : L.sel = L'.sel := rfl
  have hHang : D.Γ.HangsOn ↑X (fun _ => r) := fun y hy =>
    ⟨hrX, fun y' hy' c hc => hX y' (D.Γ.reachIn_mem_of_mem hy' hy) c hc⟩
  have hHv : ∀ x ∈ D.Γ.verts, x ∈ D'.Γ.verts ↔ x ∉ (↑X : Set V) := by
    intro x hx
    show x ∈ D.Γ.verts \ X ↔ x ∉ (↑X : Set V)
    simp [hx]
  have hSX : ∀ s ∈ L'.S, s ∉ (↑X : Set V) := fun s hs =>
    (Finset.mem_sdiff.1 (show s ∈ D.Γ.verts \ X from L'.S_verts hs)).2
  have hmark : ∀ x ∈ D.Γ.verts, b2Mark L' (if x ∈ X then r else x) → b2Mark L x := by
    intro x hxv hx'
    unfold b2Mark at hx' ⊢
    rw [hS, hsel]
    by_cases hxX : x ∈ X
    · rw [if_pos hxX] at hx'
      right
      rcases hHang.att_of_mem hSX (show x ∈ (↑X : Set V) from hxX) with h | h
      · exact (Finset.card_le_card h).trans (by simp)
      · have hrS : r ∉ L'.S := D.Γ.not_mem_of_mem_comp h
        have hrv : r ∈ D.Γ.verts := D.Γ.mem_verts_of_mem_comp h
        rw [← D.Γ.att_eq_of_mem h,
          hHang.att_eq hI hHv hSX (show r ∈ D'.Γ.verts from Finset.mem_sdiff.2 ⟨hrv, hrX⟩)]
        rcases hx' with h' | h'
        · exact absurd (Finset.mem_insert_of_mem h') hrS
        · exact h'
    · rw [if_neg hxX] at hx'
      rcases hx' with h' | h'
      · exact Or.inl h'
      · right
        rw [hHang.att_eq hI hHv hSX (show x ∈ D'.Γ.verts from Finset.mem_sdiff.2 ⟨hxv, hxX⟩)]
        exact h'
  refine ⟨L, ?_, ?_, hmark u (b2_seg_verts D hu) hmu', hmark w (b2_seg_verts D hw) hmw'⟩
  · show D.Γ.IsTutte L.S
    rw [hS]
    exact hHang.isTutte hI hHv hSX hT'
  · show D.Γ.Controls L.S (D.seg 1)
    rw [hS]
    refine hHang.controls hI hHv hSX hC' ?_ ?_
    · intro y hy hyX
      exact Or.inl (hseg' y (Finset.mem_sdiff.2 ⟨b2_seg_verts D hy, hyX⟩) hy)
    · intro y hy hyX
      exact Or.inl (hrseg y hy hyX)
theorem b2_aux {π : Pairing 2} (hπ : π.π 0 = 1) : ∀ (N : ℕ) (D : PDisc V 2),
    D.Γ.verts.card ≤ N → D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1) →
    ∀ u w, u ∈ D.seg 1 → w ∈ D.seg 1 →
      ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w := by
  intro N
  induction N with
  | zero =>
    intro D hN
    exfalso
    have := Finset.card_pos.2 ⟨D.ω, D.ω_mem⟩
    omega
  | succ N ih =>
    intro D hN h01 u w hu hw
    have IH : ∀ D' : PDisc V 2, D'.Γ.verts.card < D.Γ.verts.card →
        D'.Γ.ReachIn (b2off D'.Γ D'.ω) (D'.t 0) (D'.t 1) →
        ∀ u w, u ∈ D'.seg 1 → w ∈ D'.seg 1 →
          ∃ L : D'.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧ b2Mark L u ∧ b2Mark L w :=
      fun D' hc => ih D' (by omega)
    have htv : ∀ j, D.t j ∈ D.Γ.verts := fun j => D.Γ.adj_mem' (D.t_adj j)
    have htω : ∀ j, D.t j ≠ D.ω := fun j => (D.Γ.adj_ne (D.t_adj j)).symm
    by_cases h2 : D.Γ.TwoConnected
    · obtain ⟨L, hT, hC, hu', hw'⟩ := b2_twoConn D hπ h2 hu hw
      exact ⟨L, hT, hC, Or.inl hu', Or.inl hw'⟩
    by_cases hconn : ∀ x ∈ D.Γ.verts, x ≠ D.ω → D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) x
    ·
      have hcard3 : 3 ≤ D.Γ.verts.card := by
        have : 2 < D.Γ.verts.card := Finset.two_lt_card_iff.2 ⟨D.ω, D.t 0, D.t 1, D.ω_mem,
          htv 0, htv 1, (htω 0).symm, (htω 1).symm, fun h => absurd (D.t_inj h) (by decide)⟩
        omega
      have hreach0 : ∀ x ∈ D.Γ.verts, D.Γ.ReachIn ↑D.Γ.verts (D.t 0) x := by
        intro x hx
        by_cases hxω : x = D.ω
        · rw [hxω]
          exact D.Γ.reachIn_of_adj (D.Γ.adj_symm (D.t_adj 0)) (htv 0) D.ω_mem
        · exact D.Γ.reachIn_mono (fun y hy => hy.1) (hconn x hx hxω)
      have hconnected : D.Γ.Connected := fun a ha b hb =>
        D.Γ.reachIn_trans (D.Γ.reachIn_symm (hreach0 a ha)) (hreach0 b hb)
      have hcut : ¬ ∀ z ∈ D.Γ.verts, (D.Γ.deleteVerts {z}).Connected :=
        fun h => h2 ⟨hcard3, hconnected, h⟩
      push_neg at hcut
      obtain ⟨z, hzv, hz⟩ := hcut
      have hab : ∃ a b, a ∈ D.Γ.verts ∧ a ≠ z ∧ b ∈ D.Γ.verts ∧ b ≠ z ∧
          ¬ D.Γ.ReachIn (b2off D.Γ z) a b := by
        unfold PGraph.Connected at hz
        push_neg at hz
        obtain ⟨a, ha, b, hb, hab⟩ := hz
        have ha' := Finset.mem_sdiff.1 ha
        have hb' := Finset.mem_sdiff.1 hb
        refine ⟨a, b, ha'.1, by simpa using ha'.2, hb'.1, by simpa using hb'.2, fun hr => hab ?_⟩
        refine (D.Γ.inducedIn_deleteVerts {z}).reachIn_of (D.Γ.reachIn_mono ?_ hr) (fun y hy => hy)
        intro y hy
        exact Finset.mem_sdiff.2 ⟨hy.1, by simpa using hy.2⟩
      obtain ⟨a, b, hav, haz, hbv, hbz, hab⟩ := hab
      have hzω : z ≠ D.ω := by
        intro hzω
        rw [hzω] at hab
        exact hab (D.Γ.reachIn_trans (D.Γ.reachIn_symm (hconn a hav (hzω ▸ haz)))
          (hconn b hbv (hzω ▸ hbz)))
      have hωoff : D.ω ∈ b2off D.Γ z := ⟨D.ω_mem, hzω.symm⟩
      have hnotX : ∀ x ∈ D.Γ.verts, x ≠ z →
          x ∉ D.Γ.verts.filter (fun x => x ≠ z ∧ ¬ D.Γ.ReachIn (b2off D.Γ z) D.ω x) →
          D.Γ.ReachIn (b2off D.Γ z) D.ω x := by
        intro x hx hxz hxX
        by_contra hc
        exact hxX (Finset.mem_filter.2 ⟨hx, hxz, hc⟩)
      refine b2_reduce D (D.Γ.verts.filter (fun x => x ≠ z ∧ ¬ D.Γ.ReachIn (b2off D.Γ z) D.ω x))
        z (Finset.filter_subset _ _) ?_ ?_ (b2_hang D.Γ z D.ω) ?_ ?_ ?_ h01 IH u w hu hw
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have ha' := hnotX a hav haz (by rw [hne]; simp)
        have hb' := hnotX b hbv hbz (by rw [hne]; simp)
        exact hab (D.Γ.reachIn_trans (D.Γ.reachIn_symm ha') hb')
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro h
        exact (Finset.mem_filter.1 h).2.2 (D.Γ.reachIn_refl _ _)
      · intro j h
        obtain ⟨-, hjz, hjr⟩ := Finset.mem_filter.1 h
        exact hjr (D.Γ.reachIn_of_adj (D.t_adj j) hωoff ⟨htv j, hjz⟩)
      · intro x hx _ hxω
        exact ⟨0, hconn x hx hxω⟩
    ·
      push_neg at hconn
      obtain ⟨x0, hx0v, hx0ω, hx0r⟩ := hconn
      refine b2_reduce D
        (D.Γ.verts.filter (fun x => x ≠ D.ω ∧ ¬ D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) x))
        D.ω (Finset.filter_subset _ _) ⟨x0, Finset.mem_filter.2 ⟨hx0v, hx0ω, hx0r⟩⟩ ?_
        (b2_hang D.Γ D.ω (D.t 0)) ?_ ?_ ?_ h01 IH u w hu hw
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro h
        exact (Finset.mem_filter.1 h).2.1 rfl
      · intro j h
        obtain ⟨-, -, hjr⟩ := Finset.mem_filter.1 h
        rcases b2_fin2 j with rfl | rfl
        · exact hjr (D.Γ.reachIn_refl _ _)
        · exact hjr h01
      · intro x hx hxX hxω
        refine ⟨0, ?_⟩
        by_contra hc
        exact hxX (Finset.mem_filter.2 ⟨hx, hxω, hc⟩)
theorem base2 (D : PDisc V 2) {π : Pairing 2} (hπ : π.π 0 = 1) (L0 : D.Linkage π) (u w : V)
    (hu : u ∈ D.seg 1) (hw : w ∈ D.seg 1) :
    ∃ L : D.Linkage π, L.IsTutte ∧ L.Ctrl 1 ∧
      (u ∈ L.sel ∨ (D.Γ.att L.S u).card ≤ 1) ∧ (w ∈ L.sel ∨ (D.Γ.att L.S w).card ≤ 1) := by
  have h01 : D.Γ.ReachIn (b2off D.Γ D.ω) (D.t 0) (D.t 1) := by
    have hp := L0.isPath 0
    rw [hπ] at hp
    exact hp.reachIn (fun z hz => ⟨hp.mem_verts hz, fun e => L0.avoid 0 (e ▸ hz)⟩)
  exact b2_aux hπ _ D le_rfl h01 u w hu hw
end PDisc
end GNW
end

-- === MOD 124: GNW.DiscL2Main ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
lemma direct_val (k : ℕ) (x : Fin (2 * k)) : ((Pairing.direct k).π x : ℕ) = 2 * k - 1 - x := rfl
lemma parP_val (j : ℕ) (x : Fin (2 * j + 2 + 2)) :
    ((parP j).π x : ℕ) = if (x : ℕ) < 2 * j + 2 then 2 * j + 1 - x
      else if (x : ℕ) = 2 * j + 2 then 2 * j + 3 else 2 * j + 2 := by
  have hx := x.isLt
  simp only [parP, Pairing.extendLast]
  by_cases h1 : (x : ℕ) < 2 * (j + 1)
  · rw [dif_pos h1, if_pos (by omega)]
    simp only [Fin.coe_castLE]
    show 2 * (j + 1) - 1 - (x : ℕ) = _
    omega
  · rw [dif_neg h1]
    by_cases h2 : (x : ℕ) = 2 * (j + 1)
    · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]
      show 2 * (j + 1) + 1 = _
      omega
    · rw [if_neg h2, if_neg (by omega), if_neg (by omega)]
      show 2 * (j + 1) = _
      omega
lemma rot1_val {n : ℕ} (h : 1 < n) (x : Fin n) :
    ((finRotate n ^ ((⟨1, h⟩ : Fin n) : ℕ)) x : ℕ) = (x + 1) % n :=
  Pairing.val_rot 1 x
lemma parP_rot1 (j : ℕ) (i : Fin (2 * (j + 1) + 2)) :
    (finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)) ((parP j).π i) =
      (Pairing.direct (j + 2)).π
        ((finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)) i) := by
  apply Fin.ext
  rw [rot1_val, direct_val, rot1_val, parP_val]
  have hi := i.isLt
  split_ifs with h1 h2
  · rw [Nat.mod_eq_of_lt (show 2 * j + 1 - (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega),
      Nat.mod_eq_of_lt (show (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega)]
    omega
  · rw [show 2 * j + 3 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (show (i : ℕ) + 1 < 2 * (j + 1) + 2 by omega)]
    omega
  · rw [show (i : ℕ) + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (show 2 * j + 2 + 1 < 2 * (j + 1) + 2 by omega)]
    omega
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
public def L2Step (V : Type*) (j : ℕ) : Prop :=
  ∀ (K : PDisc V (2 * j + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * j + 2)),
    K.NoFree → OuterSpec K Pd E →
    ∀ (Lp : K.Linkage (parP j)), OuterSide K Pd E (Lp.path ⟨2 * j + 2, by omega⟩) →
    ∀ (A : ℕ → List V) (z : V), AFam j K A z →
    ∀ (v : Option V), (∀ x ∈ v, Marker K Pd E z x) →
    ∃ L : K.Linkage (parP j), L.IsTutte ∧ L.Ctrl ⟨2 * j + 2, by omega⟩ ∧ L.Ctrl (tIdx j) ∧
      ∀ x ∈ v, x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1
lemma Linkage.mem_sel_of_mem {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {x : V}
    {i : Fin n} (h : x ∈ L.path i) : x ∈ L.sel :=
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, List.mem_toFinset.2 h⟩
lemma Linkage.not_mem_path_of_not_sel {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)
    {x : V} (h : x ∉ L.sel) (i : Fin n) : x ∉ L.path i := fun hx => h (L.mem_sel_of_mem hx)
lemma sep_of_first_path (j : ℕ) (E : ExtData V (2 * (j + 1) + 2))
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (c : ℕ) (hc : c < 2 * j + 3) :
    ∀ x ∈ E.D.seg ⟨c, by omega⟩, x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨2 * (j + 1) + 2, by omega⟩) := by
  intro x hx hxs hr
  have hP0 := P'.isPath ⟨0, by omega⟩
  have hP0' : E.D.Γ.IsPathFT (P'.path ⟨0, by omega⟩) (E.D.t ⟨0, by omega⟩)
      (E.D.t ⟨2 * j + 3, by omega⟩) := by
    have h1 := PGraph.IsPathFT.of_restrict hP0
    have e : E.old.t ((Pairing.direct (j + 2)).π ⟨0, by omega⟩) = E.D.t ⟨2 * j + 3, by omega⟩ := by
      show E.D.t (Fin.castLE _ _) = _
      congr 1
      all_goals first | rfl | (apply Fin.ext; simp only [Fin.coe_castLE, direct_val] <;> omega)
    rw [e] at h1
    exact h1
  have hω : E.D.ω ∉ P'.path ⟨0, by omega⟩ := P'.avoid _
  have hyP : E.D.t ⟨2 * (j + 1) + 2, by omega⟩ ∉ P'.path ⟨0, by omega⟩ := by
    intro h
    have hW : E.D.t ⟨2 * (j + 1) + 2, by omega⟩ ∈ E.W := (P'.isPath _).mem_verts h
    have := (E.t_mem_W _).1 hW
    simp at this
  refine seg_separate E.D (a := ⟨0, by omega⟩) (c := ⟨2 * j + 3, by omega⟩)
    (Fin.mk_lt_mk.2 (by omega)) hP0' hω (j := ⟨c, by omega⟩) (j' := ⟨2 * (j + 1) + 2, by omega⟩)
    ⟨Fin.mk_le_mk.2 (by omega), Fin.mk_lt_mk.2 (by omega)⟩ (Or.inl (Fin.mk_le_mk.2 (by omega)))
    hx (E.D.t_mem_seg _) (P'.not_mem_path_of_not_sel hxs _) hyP ?_
  refine PGraph.reachIn_mono _ ?_ hr
  intro y hy
  exact ⟨hy.1, hy.2.1, fun h => hy.2.2 (P'.mem_sel_of_mem h)⟩
lemma step_tail (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (hT : P'.IsTutte)
    (hC : P'.Ctrl ⟨2 * j + 3, by omega⟩) (hCT : P'.Ctrl ⟨j, by omega⟩)
    (keep : Option ℕ) (hkeep : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0) :
    ∃ L : K.Linkage (parP (j + 1)), L.IsTutte ∧ L.Ctrl ⟨2 * (j + 1) + 2, by omega⟩ ∧
      L.Ctrl (tIdx (j + 1)) ∧
      ∀ k0 ∈ keep, ∀ x, PosOf K Pd E x k0 → x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1 := by
  have hC' : P'.Ctrl ⟨2 * (j + 1) + 2 - 1, by omega⟩ := by
    have e : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [e]; exact hC
  obtain ⟨L, hsame, hnew, hLT, hLC, hLkeep, -, -⟩ :=
    E.extend P' hT hC' keep hkeep False False (fun h => h.elim) (fun h => h.elim)
      (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  have hLCT : L.Ctrl (Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2))) :=
    E.ctrl_far P' L hsame hnew ⟨j, by omega⟩ (by simp; omega) hCT
      (sep_of_first_path j E P' j (by omega))
  obtain ⟨L', -, -, hTut, hctrl, hmark⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, hctrl _ hLC, ?_, ?_⟩
  · have e : tIdx (j + 1) = Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2)) := by
      apply Fin.ext; simp [tIdx]
    rw [e]; exact hctrl _ hLCT
  · intro k0 hk0 x hx
    exact hmark x k0 hx (L.mem_sel_of_mem (hLkeep k0 hk0))
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
lemma aSrc_succ {j l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j + 1) :
    (aSrc j l + 1) % (2 * (j + 1) + 2) = aSrc (j + 1) l := by
  unfold aSrc
  rw [Nat.mod_eq_of_lt (by omega)]; omega
lemma aTgt_succ {j l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ j + 1) :
    (aTgt j l + 1) % (2 * (j + 1) + 2) = aTgt (j + 1) l := by
  unfold aTgt
  by_cases hl : l ≤ j
  · rw [if_pos hl, if_pos (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg hl, if_pos (by omega), show 2 * j + 3 + 1 = 2 * (j + 1) + 2 by omega, Nat.mod_self]
    omega
section rot
variable (j : ℕ) (E : ExtData V (2 * (j + 1) + 2))
public abbrev r1 : Equiv.Perm (Fin (2 * (j + 1) + 2)) :=
  finRotate (2 * (j + 1) + 2) ^ ((⟨1, by omega⟩ : Fin (2 * (j + 1) + 2)) : ℕ)
lemma r1_val (x : Fin (2 * (j + 1) + 2)) : (r1 j x : ℕ) = (x + 1) % (2 * (j + 1) + 2) :=
  rot1_val (by omega) x
lemma r1_symm_eq {x y : Fin (2 * (j + 1) + 2)} (h : ((y : ℕ) + 1) % (2 * (j + 1) + 2) = x) :
    (r1 j).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [r1_val]; exact h.symm
lemma rotOld_t {K : PDisc V (2 * (j + 1) + 2 + 2)} (hEt : E.D.t = K.t) (x : ℕ)
    (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2 + 2)
    (e : (x + 1) % (2 * (j + 1) + 2) = b) :
    (E.old.rotate ⟨1, by omega⟩).t ⟨x, hx⟩ = K.t ⟨b, hb⟩ := by
  show E.D.t (Fin.castLE _ (r1 j ⟨x, hx⟩)) = K.t ⟨b, hb⟩
  rw [hEt]; congr 1; apply Fin.ext; simp only [Fin.coe_castLE]; rw [r1_val]; exact e
lemma rotOld_seg (x : ℕ) (hx : x < 2 * (j + 1) + 2) (b : ℕ) (hb : b < 2 * (j + 1) + 2)
    (e : (x + 1) % (2 * (j + 1) + 2) = b) :
    (E.old.rotate ⟨1, by omega⟩).seg ⟨x, hx⟩ = E.old.seg ⟨b, hb⟩ := by
  show E.old.seg (r1 j ⟨x, hx⟩) = _
  congr 1; apply Fin.ext; rw [r1_val]; exact e
public noncomputable def rotFwd (P0 : E.old.Linkage (Pairing.direct (j + 2))) :
    (E.old.rotate ⟨1, by omega⟩).Linkage (parP j) :=
  P0.relabel rfl rfl (r1 j) (fun _ => rfl) (parP_rot1 j)
lemma rotFwd_path (P0 : E.old.Linkage (Pairing.direct (j + 2))) (i : Fin (2 * (j + 1) + 2)) :
    (rotFwd j E P0).path i = P0.path (r1 j i) := rfl
lemma rotBack (L' : (E.old.rotate ⟨1, by omega⟩).Linkage (parP j)) (hT : L'.IsTutte)
    (hC : L'.Ctrl ⟨2 * j + 2, by omega⟩) (hCT : L'.Ctrl (tIdx j)) :
    ∃ P' : E.old.Linkage (Pairing.direct (j + 2)), P'.IsTutte ∧ P'.Ctrl ⟨2 * j + 3, by omega⟩ ∧
      P'.Ctrl ⟨j, by omega⟩ ∧ P'.sel = L'.sel ∧ P'.S = L'.S := by
  have ht : ∀ i, E.old.t i = (E.old.rotate ⟨1, by omega⟩).t ((r1 j).symm i) := by
    intro i
    show E.old.t i = E.old.t ((r1 j) ((r1 j).symm i))
    rw [Equiv.apply_symm_apply]
  have hP : ∀ i, (r1 j).symm ((Pairing.direct (j + 2)).π i) = (parP j).π ((r1 j).symm i) := by
    intro i
    rw [Equiv.symm_apply_eq, parP_rot1, Equiv.apply_symm_apply]
  refine ⟨L'.relabel (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) rfl rfl (r1 j).symm ht hP,
    (L'.relabel_isTutte _ _ _ _ _).2 hT, ?_, ?_, L'.relabel_sel _ _ _ _ _, L'.relabel_S _ _ _ _ _⟩
  · refine (Linkage.relabel_ctrl (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) L' rfl rfl (r1 j).symm ht hP ⟨2 * j + 3, by omega⟩).2 ?_
    rw [r1_symm_eq j (y := ⟨2 * j + 2, by omega⟩) (by
      show (2 * j + 2 + 1) % (2 * (j + 1) + 2) = 2 * j + 3
      rw [Nat.mod_eq_of_lt (by omega)])]
    exact hC
  · refine (Linkage.relabel_ctrl (D₂ := E.old) (P₂ := Pairing.direct (j + 2)) L' rfl rfl (r1 j).symm ht hP ⟨j, by omega⟩).2 ?_
    by_cases hj : j = 0
    · subst hj
      rw [r1_symm_eq 0 (y := ⟨3, by omega⟩) (by show (3 + 1) % 4 = 0; rfl)]
      exact hCT
    · rw [r1_symm_eq j (y := ⟨j - 1, by omega⟩) (by
        show (j - 1 + 1) % (2 * (j + 1) + 2) = j
        rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      have e : tIdx j = ⟨j - 1, by omega⟩ := by unfold tIdx; rw [if_neg hj]
      rw [← e]; exact hCT
end rot
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
lemma Linkage.ctrl_cast {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {i i' : Fin n}
    (h : (i : ℕ) = i') (hc : L.Ctrl i) : L.Ctrl i' := by
  obtain rfl : i = i' := Fin.ext h
  exact hc
lemma nextFam (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V)
    (hA : AFam (j + 1) K A z) :
    ∃ A'' z'', A'' <+: A (j + 2) ∧ E.old.Γ.IsPathFT A'' (K.t ⟨2 * j + 2, by omega⟩) z'' ∧
      z'' ∈ E.old.seg ⟨2 * j + 3, by omega⟩ ∧
      (∀ x ∈ A'', x ∈ E.old.seg ⟨2 * j + 3, by omega⟩ → x = z'') ∧
      AFam j (E.old.rotate ⟨1, by omega⟩) (fun l => if l = j + 2 then A'' else A l) z'' := by
  have hAj2 : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := hA.full (j + 2) (by omega) (by omega)
    have e1 : (⟨aSrc (j + 1) (j + 2), aSrc_lt (by omega)⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * j + 2, by omega⟩ := Fin.ext (by show aSrc (j + 1) (j + 2) = 2 * j + 2; unfold aSrc; omega)
    have e2 : (⟨aTgt (j + 1) (j + 2), aTgt_lt _ _⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * (j + 1) + 2 + 1, by omega⟩ := Fin.ext (by
          show aTgt (j + 1) (j + 2) = 2 * (j + 1) + 2 + 1
          unfold aTgt; split_ifs <;> omega)
    rw [e1, e2] at h; exact h
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht''⟩ :=
    hO.tightPrefix (a := ⟨2 * j + 2, by omega⟩) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
      (hA.avoid (j + 2) (by omega) (by omega))
  have eseg : (⟨2 * (j + 1) + 2 - 1, by omega⟩ : Fin (2 * (j + 1) + 2)) = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by show 2 * (j + 1) + 2 - 1 = 2 * j + 3; omega)
  rw [eseg] at hz''seg ht''
  refine ⟨A'', z'', hpre, hA''p, hz''seg, ht'', ?_⟩
  have hAold : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 1), E.old.Γ.IsPathFT (A l)
      (K.t ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩) (K.t ⟨aTgt (j + 1) l, aTgt_lt _ _⟩) :=
    fun l h1 h2 =>
      (hO.toOld_of_sep (a := ⟨2 * j + 2, by omega⟩) (s := ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩)
        (Fin.mk_lt_mk.2 (by unfold aSrc; omega)) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
        (hA.avoid _ (by omega) (by omega)) (hA.full l h1 (by omega)) (hA.avoid l h1 (by omega))
        (hA.disj (j + 2) l (by omega) (by omega) h1 (by omega) (by omega))).2
  have hseg1 : (E.old.rotate ⟨1, by omega⟩).seg ⟨2 * j + 2, by omega⟩ = E.old.seg ⟨2 * j + 3, by omega⟩ :=
    rotOld_seg j E (2 * j + 2) _ (2 * j + 3) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l h1 h2
    have hl : l ≠ j + 2 := by omega
    simp only [hl, ↓reduceIte]
    rw [rotOld_t j E hO.ht (aSrc j l) _ (aSrc (j + 1) l) (aSrc_lt (by omega)) (aSrc_succ h1 h2),
      rotOld_t j E hO.ht (aTgt j l) _ (aTgt (j + 1) l) (aTgt_lt _ _) (aTgt_succ h1 h2)]
    exact hAold l h1 h2
  · simp only [↓reduceIte]
    rw [rotOld_t j E hO.ht (2 * j + 1) _ (2 * j + 2) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])]
    exact hA''p
  · rw [hseg1]; exact hz''seg
  · intro x hx hxs
    simp only [↓reduceIte] at hx
    rw [hseg1] at hxs
    exact ht'' x hx hxs
  · intro l h1 h2
    by_cases hl : l = j + 2
    · simp only [hl, ↓reduceIte]
      show E.D.ω ∉ A''
      rw [hO.hω]
      exact fun h => hA.avoid (j + 2) (by omega) (by omega) (hpre.subset h)
    · simp only [hl, ↓reduceIte]
      show E.D.ω ∉ A l
      rw [hO.hω]
      exact hA.avoid l h1 (by omega)
  · intro l l' h1 h2 h1' h2' hll'
    by_cases hl : l = j + 2 <;> by_cases hl' : l' = j + 2
    · exact absurd (hl.trans hl'.symm) hll'
    · simp only [hl, hl', ↓reduceIte]
      have hd := hA.disj (j + 2) l' (by omega) (by omega) h1' (by omega) (by omega)
      exact fun x hx1 hx2 => hd (hpre.subset hx1) hx2
    · simp only [hl, hl', ↓reduceIte]
      have hd := hA.disj l (j + 2) h1 (by omega) (by omega) (by omega) (by omega)
      exact fun x hx1 hx2 => hd hx1 (hpre.subset hx2)
    · simp only [hl, hl', ↓reduceIte]
      exact hA.disj l l' h1 (by omega) h1' (by omega) hll'
theorem l2step_succ (j : ℕ) (ih : L2Step V j) : L2Step V (j + 1) := by
  intro K Pd E hfree hO Lp hside A z hA v hv
  have hK'free : (E.old.rotate ⟨1, by omega⟩).NoFree := noFree_rotate _ _ E.noFree_old
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct (j + 2)) Lp hside
  have hπ : (parP j).π ⟨2 * j + 2, by omega⟩ = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT ((rotFwd j E P0).path ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 + 1, by omega⟩) := by
    have h := (rotFwd j E P0).isPath ⟨2 * j + 2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd', E', hO', hside'⟩ := outerPath' (m := 2 * j + 2) (by omega)
    (E.old.rotate ⟨1, by omega⟩) hK'free hW ((rotFwd j E P0).avoid _)
    (fun i hi => (rotFwd j E P0).leaf_avoid_t (π' := Pairing.direct (j + 1)) i hi)
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht'', hA'⟩ := nextFam j K Pd E hO A z hA
  rcases v with _ | x
  · obtain ⟨L', hT', hC', hCT', -⟩ :=
      ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' none (by simp)
    obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
    obtain ⟨L, h1, h2, h3, -⟩ := step_tail j K Pd E hfree hO P' hPT hPC hPCT none (by simp)
    exact ⟨L, h1, h2, h3, by simp⟩
  · obtain ⟨k0, iz, hiz, hz, hk0, hpos⟩ := hv x rfl
    by_cases hF : ∃ ku u, E.First k0 ku u
    · obtain ⟨ku, u, hFu⟩ := hF
      have hmk := marker_transfer j K Pd E hfree hO A z hA hiz hz hk0 hFu Pd' E' hO' A'' z''
        hpre hA''p hz''seg ht''
      obtain ⟨L', hT', hC', hCT', hu⟩ :=
        ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' (some u) (by simpa using hmk)
      obtain ⟨P', hPT, hPC, hPCT, hsel, hS⟩ := rotBack j E L' hT' hC' hCT'
      have hkeep : k0 < E.Q.length ∧ E.KeepOK P' k0 := by
        refine ⟨hpos.1, E.keepOK_of_first P' hPT (P'.ctrl_cast (by simp; omega) hPC) k0 hpos.1 ?_⟩
        intro k w hw
        obtain ⟨-, rfl⟩ := E.first_unique' hw hFu
        rintro ⟨hns, hcard⟩
        rcases hu w rfl with h | h
        · exact hns (hsel ▸ h)
        · have h' : (E.old.Γ.att L'.S w).card ≤ 1 := h
          rw [hS] at hcard
          omega
      obtain ⟨L, h1, h2, h3, h4⟩ :=
        step_tail j K Pd E hfree hO P' hPT hPC hPCT (some k0) (by simpa using hkeep)
      refine ⟨L, h1, h2, h3, ?_⟩
      intro y hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact h4 k0 rfl _ hpos
    · obtain ⟨L', hT', hC', hCT', -⟩ :=
        ih _ Pd' E' hK'free hO' (rotFwd j E P0) hside' _ z'' hA' none (by simp)
      obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
      have hkeep : k0 < E.Q.length ∧ E.KeepOK P' k0 :=
        ⟨hpos.1, E.keepOK_of_first P' hPT (P'.ctrl_cast (by simp; omega) hPC) k0 hpos.1
          (fun k w hw => absurd ⟨k, w, hw⟩ hF)⟩
      obtain ⟨L, h1, h2, h3, h4⟩ :=
        step_tail j K Pd E hfree hO P' hPT hPC hPCT (some k0) (by simpa using hkeep)
      refine ⟨L, h1, h2, h3, ?_⟩
      intro y hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact h4 k0 rfl _ hpos
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
lemma reachOff_of_oldPath {m : ℕ} (E : ExtData V m) {l : List V} {x y : V}
    (hl : E.old.Γ.IsPathFT l x y) (hω : E.D.ω ∉ l) : E.D.ReachOff {z | z ∈ E.Q} x y := by
  refine (PGraph.IsPathFT.of_restrict hl).reachIn ?_
  intro w hw
  have hW : w ∈ E.W := hl.mem_verts hw
  have hwω : w ≠ E.D.ω := fun h => hω (h ▸ hw)
  rcases Finset.mem_insert.1 hW with h | h
  · exact absurd h hwω
  · have h' := Finset.mem_filter.1 h
    exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
lemma fin2_one : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
lemma base_tail (K : PDisc V (2 * 0 + 2 + 2)) (Pd : Finset V) (E : ExtData V (2 * 0 + 2))
    (hfree : K.NoFree) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V) (hA : AFam 0 K A z)
    (P0 : E.old.Linkage (Pairing.direct 1)) (keep : Option ℕ)
    (hkm : ∀ k0 ∈ keep, ∃ iz, iz < E.Q.length ∧ E.qi iz = z ∧ k0 ≤ iz ∧ k0 < E.Q.length) :
    ∃ L : K.Linkage (parP 0), L.IsTutte ∧ L.Ctrl ⟨2 * 0 + 2, by omega⟩ ∧ L.Ctrl (tIdx 0) ∧
      ∀ k0 ∈ keep, ∀ x, PosOf K Pd E x k0 → x ∈ L.sel ∨ (K.Γ.att L.S x).card ≤ 1 := by
  have hseg1 : ∀ k w, E.AttEdge k w → w ∈ E.old.seg 1 := fun k w h => E.attEdge_mem_oldSeg h
  have ht0 : E.old.t 0 ∈ E.old.seg 1 := by
    have h := E.old.t_succ_mem_seg 1
    have e : finRotate 2 (1 : Fin 2) = 0 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rw [e] at h; exact h
  obtain ⟨u1, hu1, hu1F⟩ : ∃ u1 ∈ E.old.seg 1, ∀ k0 ∈ keep, ∀ ku u, E.First k0 ku u → u = u1 := by
    rcases keep with _ | k0
    · exact ⟨E.old.t 0, ht0, by simp⟩
    · by_cases h : ∃ ku u, E.First k0 ku u
      · obtain ⟨ku, u, hu⟩ := h
        refine ⟨u, hseg1 _ _ hu.1, fun k0' hk0' ku' u' hu' => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hk0'
        subst hk0'
        exact (E.first_unique' hu' hu).2
      · refine ⟨E.old.t 0, ht0, fun k0' hk0' ku u hu => ?_⟩
        simp only [Option.mem_def, Option.some.injEq] at hk0'
        subst hk0'
        exact absurd ⟨ku, u, hu⟩ h
  obtain ⟨w', hw', hw'L⟩ : ∃ w' ∈ E.old.seg 1, ∀ kL w, E.Last kL w → w = w' := by
    by_cases h : ∃ kL w, E.Last kL w
    · obtain ⟨kL, w, hw⟩ := h
      exact ⟨w, hseg1 _ _ hw.1, fun kL' w'' hw'' => (E.last_unique hw'' hw).2⟩
    · exact ⟨E.old.t 0, ht0, fun kL w hw => absurd ⟨kL, w, hw⟩ h⟩
  obtain ⟨P', hPT, hPC, hst1, hst2⟩ :=
    E.old.base2 (π := Pairing.direct 1) (Fin.ext rfl) P0 u1 w' hu1 hw'
  have hstat : ∀ x, (x ∈ P'.sel ∨ (E.old.Γ.att P'.S x).card ≤ 1) → ¬ E.TwoAnchor P' x :=
    fun x h ⟨h1, h2⟩ => h.elim h1 (by omega)
  have hC1 : P'.Ctrl ⟨2 * 0 + 2 - 1, by omega⟩ := hPC
  have hkeep' : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0 := by
    intro k0 hk0
    obtain ⟨iz, -, -, -, hlt⟩ := hkm k0 hk0
    refine ⟨hlt, E.keepOK_of_first P' hPT hC1 k0 hlt ?_⟩
    intro k w hw
    rw [hu1F k0 hk0 k w hw]
    exact hstat _ hst1
  have hconn : E.D.Γ.ConnOn (E.Lset : Set V) := by
    apply E.connOn_of_reach
    intro s hs
    have hs' : (s : ℕ) = 0 ∨ (s : ℕ) = 1 := by omega
    rcases hs' with h | h
    · have e : s = ⟨0, by omega⟩ := Fin.ext h
      rw [e]; exact PGraph.reachIn_refl _ _ _
    · have e : s = ⟨1, by omega⟩ := Fin.ext h
      rw [e]
      have hp := P0.isPath 0
      exact reachOff_of_oldPath E hp (P0.avoid 0)
  have hEnd : E.EndOK P' := ⟨hconn, fun k w hw => by rw [hw'L k w hw]; exact hstat _ hst2⟩
  obtain ⟨L, hsame, hnew, hLT, hLC, hLkeep, -, hLE⟩ :=
    E.extend P' hPT hC1 keep hkeep' False True (fun h => h.elim) (fun _ => hEnd)
      (fun h => h.elim)
      (fun _ k0 hk0 k w hw => by
        obtain ⟨iz, hiz, hz, hk0', -⟩ := hkm k0 hk0
        have e := hw'L k w hw
        subst e
        exact core_hcE K Pd E hfree hO A z hA P' hiz hz hk0' hw hst2)
      (fun h => h.elim)
  obtain ⟨L', -, -, hTut, hctrl, hmark⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, hctrl _ hLC, hctrl _ (hLE trivial), ?_⟩
  intro k0 hk0 x hx
  exact hmark x k0 hx (L.mem_sel_of_mem (hLkeep k0 hk0))
theorem l2step_zero : L2Step V 0 := by
  intro K Pd E hfree hO Lp hside A z hA v hv
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct 1) Lp hside
  rcases v with _ | x
  · obtain ⟨L, h1, h2, h3, -⟩ := base_tail K Pd E hfree hO A z hA P0 none (by simp)
    exact ⟨L, h1, h2, h3, by simp⟩
  · obtain ⟨k0, iz, hiz, hz, hk0, hpos⟩ := hv x rfl
    obtain ⟨L, h1, h2, h3, h4⟩ := base_tail K Pd E hfree hO A z hA P0 (some k0)
      (by simpa using ⟨iz, hiz, hz, hk0, hpos.1⟩)
    refine ⟨L, h1, h2, h3, ?_⟩
    intro y hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact h4 k0 rfl _ hpos
theorem l2step_all (j : ℕ) : L2Step V j := by
  induction j with
  | zero => exact l2step_zero
  | succ j ih => exact l2step_succ j ih
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
public def L2Final (V : Type*) (j : ℕ) : Prop :=
  ∀ (K : PDisc V (2 * j + 2 + 2)), K.NoFree → ∀ (Lp : K.Linkage (parP j)) (A : ℕ → List V) (z : V),
    AFam j K A z →
    ∃ L : K.Linkage (parP j), L.IsTutte ∧ L.Ctrl ⟨2 * j + 1, by omega⟩ ∧ L.Ctrl (tIdx j)
lemma final_conn (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hO : OuterSpec K Pd E) (A : ℕ → List V) (z : V)
    (hA : AFam (j + 1) K A z) (P0 : E.old.Linkage (Pairing.direct (j + 2))) :
    E.D.Γ.ConnOn (E.Lset : Set V) := by
  set R : ℕ → ℕ → Prop := fun x y => ∀ (hx : x < 2 * (j + 1) + 2 + 2) (hy : y < 2 * (j + 1) + 2 + 2),
    E.D.ReachOff {w | w ∈ E.Q} (E.D.t ⟨x, hx⟩) (E.D.t ⟨y, hy⟩) with hR
  have Rsymm : ∀ x y, R x y → R y x := fun x y h hx hy => PGraph.reachIn_symm _ (h hy hx)
  have Rtrans : ∀ x y w, y < 2 * (j + 1) + 2 + 2 → R x y → R y w → R x w :=
    fun x y w hy h1 h2 hx hw => PGraph.reachIn_trans _ (h1 hx hy) (h2 hy hw)
  have Rrefl : ∀ x, R x x := fun x hx _ => PGraph.reachIn_refl _ _ _
  have Rpair : ∀ x, x < 2 * (j + 1) + 2 → R x (2 * j + 3 - x) := by
    intro x hx h1 h2
    have hp := P0.isPath ⟨x, hx⟩
    have e1 : E.old.t ⟨x, hx⟩ = E.D.t ⟨x, h1⟩ := rfl
    have e2 : E.old.t ((Pairing.direct (j + 2)).π ⟨x, hx⟩) = E.D.t ⟨2 * j + 3 - x, h2⟩ := by
      show E.D.t (Fin.castLE _ _) = _
      congr 1
      all_goals first | rfl | (apply Fin.ext; simp only [Fin.coe_castLE, direct_val] <;> omega)
    rw [e1, e2] at hp
    exact reachOff_of_oldPath E hp (P0.avoid _)
  have hAj2 : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := hA.full (j + 2) (by omega) (by omega)
    have e1 : (⟨aSrc (j + 1) (j + 2), aSrc_lt (by omega)⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * j + 2, by omega⟩ := Fin.ext (by show aSrc (j + 1) (j + 2) = 2 * j + 2; unfold aSrc; omega)
    have e2 : (⟨aTgt (j + 1) (j + 2), aTgt_lt _ _⟩ : Fin (2 * (j + 1) + 2 + 2)) =
        ⟨2 * (j + 1) + 2 + 1, by omega⟩ := Fin.ext (by
          show aTgt (j + 1) (j + 2) = 2 * (j + 1) + 2 + 1
          unfold aTgt; split_ifs <;> omega)
    rw [e1, e2] at h; exact h
  have RA : ∀ l, 1 ≤ l → l ≤ j + 1 → R (aSrc (j + 1) l) (aTgt (j + 1) l) := by
    intro l h1 h2 hx hy
    have hp := (hO.toOld_of_sep (a := ⟨2 * j + 2, by omega⟩) (s := ⟨aSrc (j + 1) l, aSrc_lt (by omega)⟩)
        (Fin.mk_lt_mk.2 (by unfold aSrc; omega)) (by show 2 * j + 2 < 2 * (j + 1) + 2; omega) hAj2
        (hA.avoid _ (by omega) (by omega)) (hA.full l h1 (by omega)) (hA.avoid l h1 (by omega))
        (hA.disj (j + 2) l (by omega) (by omega) h1 (by omega) (by omega))).2
    rw [← hO.ht] at hp
    refine reachOff_of_oldPath E hp ?_
    rw [hO.hω]; exact hA.avoid l h1 (by omega)
  have Rdown : ∀ d p, j + 1 - p = d → p ≤ j + 1 → R (j + 1) p := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hpd hp
      rcases Nat.lt_or_ge d 2 with hd | hd
      · rcases (show d = 0 ∨ d = 1 by omega) with h0 | h1
        · have : p = j + 1 := by omega
          subst this; exact Rrefl _
        · rw [show p = j by omega]
          have h := RA 1 le_rfl (by omega)
          have e1 : aSrc (j + 1) 1 = j + 1 := by unfold aSrc; omega
          have e2 : aTgt (j + 1) 1 = j := by unfold aTgt; rw [if_pos (by omega)]; omega
          rw [e1, e2] at h; exact h
      ·
        have h := RA d (by omega) (by omega)
        have e1 : aSrc (j + 1) d = 2 * j + 1 - p := by unfold aSrc; omega
        have e2 : aTgt (j + 1) d = p := by unfold aTgt; rw [if_pos (by omega)]; omega
        rw [e1, e2] at h
        have hpair := Rpair (2 * j + 1 - p) (by omega)
        rw [show 2 * j + 3 - (2 * j + 1 - p) = p + 2 by omega] at hpair
        have hup := ih (d - 2) (by omega) (p + 2) (by omega) (by omega)
        exact Rtrans _ _ _ (by omega) hup (Rtrans _ _ _ (by omega) (Rsymm _ _ hpair) h)
  apply E.connOn_of_reach
  intro s hs
  have hs' : (s : ℕ) < 2 * (j + 1) + 2 := hs
  have h0 : R 0 (s : ℕ) := by
    have hj0 : R 0 (j + 1) := Rsymm _ _ (Rdown (j + 1) 0 (by omega) (by omega))
    rcases Nat.lt_or_ge (s : ℕ) (j + 2) with hsl | hsl
    · exact Rtrans _ _ _ (by omega) hj0 (Rdown (j + 1 - s) s rfl (by omega))
    · have hq := Rdown (j + 1 - (2 * j + 3 - s)) (2 * j + 3 - s) rfl (by omega)
      have hpair := Rpair (2 * j + 3 - s) (by omega)
      rw [show 2 * j + 3 - (2 * j + 3 - s) = (s : ℕ) by omega] at hpair
      exact Rtrans _ _ _ (by omega) hj0 (Rtrans _ _ _ (by omega) hq hpair)
  exact h0 (by omega) s.isLt
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
lemma final_tail (j : ℕ) (K : PDisc V (2 * (j + 1) + 2 + 2)) (Pd : Finset V)
    (E : ExtData V (2 * (j + 1) + 2)) (hfree : K.NoFree) (hO : OuterSpec K Pd E)
    (P' : E.old.Linkage (Pairing.direct (j + 2))) (hT : P'.IsTutte)
    (hC : P'.Ctrl ⟨2 * j + 3, by omega⟩) (hCT : P'.Ctrl ⟨j, by omega⟩) (hS : E.StartOK P') :
    ∃ L : K.Linkage (parP (j + 1)), L.IsTutte ∧ L.Ctrl ⟨2 * (j + 1) + 1, by omega⟩ ∧
      L.Ctrl (tIdx (j + 1)) := by
  have hC' : P'.Ctrl ⟨2 * (j + 1) + 2 - 1, by omega⟩ := P'.ctrl_cast (by simp; omega) hC
  obtain ⟨L, hsame, hnew, hLT, -, -, hLS, -⟩ :=
    E.extend P' hT hC' none (by simp) True False (fun _ => hS) (fun h => h.elim)
      (fun _ k0 hk0 => by simp at hk0) (fun h => h.elim) (fun _ h => h.elim)
  have hLCT : L.Ctrl (Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2))) :=
    E.ctrl_far P' L hsame hnew ⟨j, by omega⟩ (by simp; omega) hCT
      (sep_of_first_path j E P' j (by omega))
  obtain ⟨L', -, -, hTut, hctrl, -⟩ := hO.lift hfree L
  refine ⟨L', hTut hLT, L'.ctrl_cast (by simp only [] <;> omega) (hctrl _ (hLS trivial)), ?_⟩
  have e : tIdx (j + 1) = Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (2 * (j + 1) + 2)) := by
    apply Fin.ext; simp [tIdx]
  rw [e]; exact hctrl _ hLCT
theorem l2final_succ (j : ℕ) : L2Final V (j + 1) := by
  intro K hfree Lp A z hA
  have hπ : (parP (j + 1)).π ⟨2 * (j + 1) + 2, by omega⟩ = ⟨2 * (j + 1) + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW : K.Γ.IsPathFT (Lp.path ⟨2 * (j + 1) + 2, by omega⟩) (K.t ⟨2 * (j + 1) + 2, by omega⟩)
      (K.t ⟨2 * (j + 1) + 2 + 1, by omega⟩) := by
    have h := Lp.isPath ⟨2 * (j + 1) + 2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd, E, hO, hside⟩ := outerPath' (m := 2 * (j + 1) + 2) (by omega) K hfree hW
    (Lp.avoid _) (fun i hi => Lp.leaf_avoid_t (π' := Pairing.direct (j + 2)) i hi)
  obtain ⟨iz, hiz, hz⟩ := hO.tight_end (a := ⟨2 * (j + 1) + 1, by omega⟩)
    (by show 2 * (j + 1) + 1 < 2 * (j + 1) + 2; omega) hA.tight
    (hA.avoid _ (by omega) (by omega)) hA.zseg hA.tight'
  have hK'free : (E.old.rotate ⟨1, by omega⟩).NoFree := noFree_rotate _ _ E.noFree_old
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct (j + 2)) Lp hside
  have hπ' : (parP j).π ⟨2 * j + 2, by omega⟩ = ⟨2 * j + 3, by omega⟩ :=
    Fin.ext (by rw [parP_val]; simp)
  have hW' : (E.old.rotate ⟨1, by omega⟩).Γ.IsPathFT ((rotFwd j E P0).path ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2, by omega⟩)
      ((E.old.rotate ⟨1, by omega⟩).t ⟨2 * j + 2 + 1, by omega⟩) := by
    have h := (rotFwd j E P0).isPath ⟨2 * j + 2, by omega⟩
    rw [hπ'] at h; exact h
  obtain ⟨Pd', E', hO', hside'⟩ := outerPath' (m := 2 * j + 2) (by omega)
    (E.old.rotate ⟨1, by omega⟩) hK'free hW' ((rotFwd j E P0).avoid _)
    (fun i hi => (rotFwd j E P0).leaf_avoid_t (π' := Pairing.direct (j + 1)) i hi)
  obtain ⟨A'', z'', hpre, hA''p, hz''seg, ht'', hA'⟩ := nextFam j K Pd E hO A z hA
  have hconn := final_conn j K Pd E hO A z hA P0
  by_cases hF : ∃ ku u, E.First 0 ku u
  · obtain ⟨ku, u, hFu⟩ := hF
    have hmk := marker_transfer j K Pd E hfree hO A z hA hiz hz (Nat.zero_le _) hFu Pd' E' hO'
      A'' z'' hpre hA''p hz''seg ht''
    obtain ⟨L', hT', hC', hCT', hu⟩ := l2step_all j _ Pd' E' hK'free hO' (rotFwd j E P0) hside'
      _ z'' hA' (some u) (by simpa using hmk)
    obtain ⟨P', hPT, hPC, hPCT, hsel, hS⟩ := rotBack j E L' hT' hC' hCT'
    refine final_tail j K Pd E hfree hO P' hPT hPC hPCT ⟨hconn, ?_⟩
    intro k w hw
    obtain ⟨-, rfl⟩ := E.first_unique' hw hFu
    rintro ⟨hns, hcard⟩
    rcases hu w rfl with h | h
    · exact hns (hsel ▸ h)
    · have h' : (E.old.Γ.att L'.S w).card ≤ 1 := h
      rw [hS] at hcard
      omega
  · obtain ⟨L', hT', hC', hCT', -⟩ := l2step_all j _ Pd' E' hK'free hO' (rotFwd j E P0) hside'
      _ z'' hA' none (by simp)
    obtain ⟨P', hPT, hPC, hPCT, -, -⟩ := rotBack j E L' hT' hC' hCT'
    exact final_tail j K Pd E hfree hO P' hPT hPC hPCT
      ⟨hconn, fun k w hw => absurd ⟨k, w, hw⟩ hF⟩
theorem l2final_zero : L2Final V 0 := by
  intro K hfree Lp A z hA
  have hπ : (parP 0).π ⟨2, by omega⟩ = ⟨3, by omega⟩ := Fin.ext (by rw [parP_val]; simp)
  have hW : K.Γ.IsPathFT (Lp.path ⟨2 * 0 + 2, by omega⟩) (K.t ⟨2 * 0 + 2, by omega⟩)
      (K.t ⟨2 * 0 + 2 + 1, by omega⟩) := by
    have h := Lp.isPath ⟨2, by omega⟩
    rw [hπ] at h; exact h
  obtain ⟨Pd, E, hO, hside⟩ := outerPath' (m := 2 * 0 + 2) (by omega) K hfree hW
    (Lp.avoid _) (fun i hi => Lp.leaf_avoid_t (π' := Pairing.direct 1) i hi)
  obtain ⟨P0, -⟩ := hO.restrictOld (π' := Pairing.direct 1) Lp hside
  have hseg1 : ∀ k w, E.AttEdge k w → w ∈ E.old.seg 1 := fun k w h => E.attEdge_mem_oldSeg h
  have ht0 : E.old.t 0 ∈ E.old.seg 1 := by
    have h := E.old.t_succ_mem_seg 1
    have e : finRotate 2 (1 : Fin 2) = 0 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rw [e] at h; exact h
  obtain ⟨u1, hu1, hu1F⟩ : ∃ u1 ∈ E.old.seg 1, ∀ ku u, E.First 0 ku u → u = u1 := by
    by_cases h : ∃ ku u, E.First 0 ku u
    · obtain ⟨ku, u, hu⟩ := h
      exact ⟨u, hseg1 _ _ hu.1, fun ku' u' hu' => (E.first_unique' hu' hu).2⟩
    · exact ⟨E.old.t 0, ht0, fun ku u hu => absurd ⟨ku, u, hu⟩ h⟩
  obtain ⟨w', hw', hw'L⟩ : ∃ w' ∈ E.old.seg 1, ∀ kL w, E.Last kL w → w = w' := by
    by_cases h : ∃ kL w, E.Last kL w
    · obtain ⟨kL, w, hw⟩ := h
      exact ⟨w, hseg1 _ _ hw.1, fun kL' w'' hw'' => (E.last_unique hw'' hw).2⟩
    · exact ⟨E.old.t 0, ht0, fun kL w hw => absurd ⟨kL, w, hw⟩ h⟩
  obtain ⟨P', hPT, hPC, hst1, hst2⟩ :=
    E.old.base2 (π := Pairing.direct 1) (Fin.ext rfl) P0 u1 w' hu1 hw'
  have hstat : ∀ x, (x ∈ P'.sel ∨ (E.old.Γ.att P'.S x).card ≤ 1) → ¬ E.TwoAnchor P' x :=
    fun x h ⟨h1, h2⟩ => h.elim h1 (by omega)
  have hC1 : P'.Ctrl ⟨2 * 0 + 2 - 1, by omega⟩ := hPC
  have hconn : E.D.Γ.ConnOn (E.Lset : Set V) := by
    apply E.connOn_of_reach
    intro s hs
    have hs' : (s : ℕ) = 0 ∨ (s : ℕ) = 1 := by omega
    rcases hs' with h | h
    · have e : s = ⟨0, by omega⟩ := Fin.ext h
      rw [e]; exact PGraph.reachIn_refl _ _ _
    · have e : s = ⟨1, by omega⟩ := Fin.ext h
      rw [e]
      exact reachOff_of_oldPath E (P0.isPath 0) (P0.avoid 0)
  have hStart : E.StartOK P' := ⟨hconn, fun k w hw => by rw [hu1F k w hw]; exact hstat _ hst1⟩
  have hEnd : E.EndOK P' := ⟨hconn, fun k w hw => by rw [hw'L k w hw]; exact hstat _ hst2⟩
  obtain ⟨L, -, -, hLT, -, -, hLS, hLE⟩ :=
    E.extend P' hPT hC1 none (by simp) True True (fun _ => hStart) (fun _ => hEnd)
      (fun _ k0 hk0 => by simp at hk0) (fun _ k0 hk0 => by simp at hk0)
      (fun _ _ k w k' w'' hF hL => by
        have e1 := hu1F k w hF
        have e2 := hw'L k' w'' hL
        subst e1 e2
        exact core_hcSE K Pd E hfree hO A z hA P' hF hst1 hL hst2)
  obtain ⟨L', -, -, hTut, hctrl, -⟩ := hO.lift hfree L
  exact ⟨L', hTut hLT, hctrl _ (hLS trivial), hctrl _ (hLE trivial)⟩
theorem l2final_all (j : ℕ) : L2Final V j := by
  cases j with
  | zero => exact l2final_zero
  | succ j => exact l2final_succ j
end PDisc
end GNW
end

-- === MOD 125: GNW.DiscL2Top ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
lemma l2_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := l2_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy
lemma exists_tight_prefix {G : PGraph V} {l : List V} {x y : V} (hl : G.IsPathFT l x y)
    (S : Set V) (hy : y ∈ S) :
    ∃ l' z, l' <+: l ∧ G.IsPathFT l' x z ∧ z ∈ S ∧ ∀ w ∈ l', w ∈ S → w = z := by
  obtain ⟨l1, a, l2, hsplit, ha, h1⟩ := l2_first_split (· ∈ S) l ⟨y, hl.last_mem, hy⟩
  subst hsplit
  refine ⟨l1 ++ [a], a, ⟨l2, by simp⟩, hl.split.1, ha, ?_⟩
  intro w hw hwS
  rcases List.mem_append.1 hw with hw | hw
  · exact absurd hwS (h1 w hw)
  · exact List.mem_singleton.1 hw
section reduceFree
variable {n : ℕ} (D : PDisc V n)
public noncomputable def freeW : Finset V :=
  insert D.ω (D.Γ.verts.filter fun x => x ≠ D.ω ∧ ∃ i, D.ReachOff ∅ (D.t i) x)
lemma freeW_sub : D.freeW ⊆ D.Γ.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact D.ω_mem
  · exact (Finset.mem_filter.1 hx).1
lemma t_ne_ω' (i : Fin n) : D.t i ≠ D.ω := fun h => D.Γ.adj_ne (D.t_adj i) h.symm
lemma freeW_t (i : Fin n) : D.t i ∈ D.freeW ↔ (i : ℕ) < n := by
  refine ⟨fun _ => i.isLt, fun _ => Finset.mem_insert_of_mem (Finset.mem_filter.2
    ⟨D.Γ.adj_mem' (D.t_adj i), D.t_ne_ω' i, i, Relation.ReflTransGen.refl⟩)⟩
lemma mem_freeW_of_reach {i : Fin n} {x : V} (h : D.ReachOff ∅ (D.t i) x) : x ∈ D.freeW := by
  by_cases hx : D.t i = x
  · rw [← hx]; exact (D.freeW_t i).2 i.isLt
  · obtain ⟨h1, -⟩ := D.Γ.reachIn_mem_right h hx
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h1.1, h1.2.1, i, h⟩)
lemma freeW_hcon : ∀ x ∈ D.freeW, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < n ∧
    D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) x := by
  intro x hx hxω
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hxω
  obtain ⟨-, -, i, hr⟩ := Finset.mem_filter.1 h
  refine ⟨i, i.isLt, ?_⟩
  have key : ∀ y, D.ReachOff ∅ (D.t i) y → D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) y := by
    intro y hy
    unfold ReachOff PGraph.ReachIn at hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hb hbc ih =>
      refine Relation.ReflTransGen.tail ih ⟨hbc.1, ⟨D.mem_freeW_of_reach hb, hbc.2.1.2.1⟩,
        ⟨D.mem_freeW_of_reach (Relation.ReflTransGen.tail hb hbc), hbc.2.2.2.1⟩⟩
  exact key x hr
lemma freeW_closed {x y : V} (hx : x ∈ D.freeW) (hxω : x ≠ D.ω) (hxy : D.Γ.adj x y)
    (hyω : y ≠ D.ω) : y ∈ D.freeW := by
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hxω
  obtain ⟨-, -, i, hr⟩ := Finset.mem_filter.1 h
  exact D.mem_freeW_of_reach (Relation.ReflTransGen.tail hr
    ⟨hxy, (D.Γ.reachIn_mem_of_mem hr ⟨D.Γ.adj_mem' (D.t_adj i), D.t_ne_ω' i, by simp⟩),
      ⟨D.Γ.adj_mem' hxy, hyω, by simp⟩⟩)
public noncomputable def freeSub (hn : 0 < n) : PDisc V n :=
  D.sub D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t
lemma freeW_reach {A : Set V} (hA : ∀ z ∈ A, z ≠ D.ω) {x y : V} (hx : x ∈ D.freeW)
    (hxω : x ≠ D.ω) (h : D.Γ.ReachIn A x y) : y ∈ D.freeW := by
  have key : y ∈ D.freeW ∧ y ≠ D.ω := by
    unfold PGraph.ReachIn at h
    induction h with
    | refl => exact ⟨hx, hxω⟩
    | @tail b c _ hbc ih =>
      exact ⟨D.freeW_closed ih.1 ih.2 hbc.1 (hA c hbc.2.2), hA c hbc.2.2⟩
  exact key.1
lemma free_att (hn : 0 < n) {S : Finset V} (hSW : S ⊆ D.freeW) (hωS : D.ω ∈ S) {u : V}
    (hu : u ∈ D.Γ.verts \ S) :
    (u ∈ D.freeW ∧ (D.freeSub hn).Γ.comp S u = D.Γ.comp S u ∧
      (D.freeSub hn).Γ.att S u = D.Γ.att S u) ∨ (u ∉ D.freeW ∧ D.Γ.att S u = ∅) := by
  have hind : (D.freeSub hn).Γ.InducedIn D.Γ :=
    sub_inducedIn D D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t
  have hA : ∀ z ∈ (↑(D.Γ.verts \ S) : Set V), z ≠ D.ω := fun z hz h =>
    (Finset.mem_sdiff.1 hz).2 (h ▸ hωS)
  have huω : u ≠ D.ω := hA u hu
  by_cases huW : u ∈ D.freeW
  · left
    have hcomp : ∀ w ∈ D.Γ.comp S u, w ∈ (D.freeSub hn).Γ.verts := fun w hw =>
      D.freeW_reach hA huW huω (D.Γ.mem_comp.1 hw).2
    obtain ⟨h1, h2⟩ := hind.comp_att_eq huW hcomp
    refine ⟨huW, h1, ?_⟩
    rw [h2]
    apply Finset.filter_true_of_mem
    intro p hp
    exact hSW (D.Γ.att_subset S u hp)
  · right
    refine ⟨huW, ?_⟩
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
    have hwW : w ∉ D.freeW := by
      intro hwW
      have hwω : w ≠ D.ω := hA w (D.Γ.comp_subset S u hw)
      exact huW (D.freeW_reach hA hwW hwω (D.Γ.reachIn_symm (D.Γ.mem_comp.1 hw).2))
    by_cases hpω : p = D.ω
    · subst hpω
      obtain ⟨i, hi⟩ := D.t_all w (D.Γ.adj_symm hwp)
      exact hwW (hi ▸ (D.freeW_t i).2 i.isLt)
    · exact hwW (D.freeW_closed (hSW hpS) hpω (D.Γ.adj_symm hwp)
        (hA w (D.Γ.comp_subset S u hw)))
end reduceFree
theorem reduceFree {n : ℕ} (hn : 0 < n) (D : PDisc V n) :
    ∃ D' : PDisc V n, D'.NoFree ∧ D'.Γ.InducedIn D.Γ ∧ D'.ω = D.ω ∧ (∀ i, D'.t i = D.t i) ∧
      (∀ {π : Pairing n} (L : D.Linkage π), ∃ L' : D'.Linkage π, ∀ i, L'.path i = L.path i) ∧
      (∀ {π : Pairing n} (L' : D'.Linkage π), ∃ L : D.Linkage π, (∀ i, L.path i = L'.path i) ∧
        (L'.IsTutte → L.IsTutte) ∧ (∀ c, L'.Ctrl c → L.Ctrl c)) := by
  have hind : (D.freeSub hn).Γ.InducedIn D.Γ :=
    sub_inducedIn D D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl D.freeW_t
  have hω : (D.freeSub hn).ω = D.ω := rfl
  have ht : ∀ i, (D.freeSub hn).t i = D.t i := fun i => congrArg D.t (Fin.ext rfl)
  refine ⟨D.freeSub hn, ?_, hind, hω, ht, ?_, ?_⟩
  ·
    intro x hx hxω
    obtain ⟨i, -, hr⟩ := D.freeW_hcon x hx hxω
    refine ⟨i, ?_⟩
    show (D.freeSub hn).Γ.ReachIn _ ((D.freeSub hn).t i) x
    rw [ht i]
    have key : ∀ y, D.Γ.ReachIn {z | z ∈ D.freeW ∧ z ≠ D.ω} (D.t i) y →
        (D.freeSub hn).Γ.ReachIn {z | z ∈ (D.freeSub hn).Γ.verts ∧ z ≠ (D.freeSub hn).ω ∧
          z ∉ (∅ : Set V)} (D.t i) y := by
      intro y hy
      unfold PGraph.ReachIn at hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.tail ih ⟨⟨hbc.1, hbc.2.1.1, hbc.2.2.1⟩,
          ⟨hbc.2.1.1, hbc.2.1.2, by simp⟩, ⟨hbc.2.2.1, hbc.2.2.2, by simp⟩⟩
    exact key x hr
  · intro π L
    refine ⟨L.restrictTo (D₁ := D.freeSub hn) hω ht hind ?_, fun i => rfl⟩
    intro i x hx
    show x ∈ D.freeW
    have hp := L.isPath i
    obtain ⟨l1, l2, hsplit, h1, -⟩ := hp.exists_split hx
    refine D.mem_freeW_of_reach (i := i) ?_
    refine h1.reachIn ?_
    intro z hz
    have hz' : z ∈ L.path i := by
      rw [hsplit]
      rcases List.mem_append.1 hz with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (by simp)
    exact ⟨hp.mem_verts hz', fun h => L.avoid i (h ▸ hz'), by simp⟩
  · intro π L'
    have hS : (L'.transfer hω ht hind).S = L'.S := L'.transfer_S hω ht hind
    have hSW : L'.S ⊆ D.freeW := fun x hx => L'.S_verts hx
    have hωS : D.ω ∈ L'.S := L'.ω_mem_S
    refine ⟨L'.transfer hω ht hind, fun i => rfl, ?_, ?_⟩
    · intro hT u hu
      rw [hS] at hu ⊢
      rcases D.free_att hn hSW hωS hu with ⟨huW, -, ha⟩ | ⟨-, ha⟩
      · rw [← ha]
        exact hT u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
      · rw [ha]; simp
    · intro c hC u hu hex
      rw [hS] at hu hex ⊢
      rcases D.free_att hn hSW hωS hu with ⟨huW, hc, ha⟩ | ⟨-, ha⟩
      · rw [← ha]
        obtain ⟨w, hw, hwc⟩ := hex
        rw [← hc] at hw
        have hwW : w ∈ D.freeW := (D.freeSub hn).Γ.mem_verts_of_mem_comp hw
        have hwc' : w ∈ (D.freeSub hn).seg c := by
          rcases Nat.lt_or_ge ((c : ℕ) + 1) n with h | h
          · have := D.sub_seg_lt D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl
              D.freeW_t D.freeW_hcon hwW c h hwc
            exact this
          · have := D.sub_seg_ge D.freeW D.freeW_sub (Finset.mem_insert_self _ _) hn le_rfl
              D.freeW_t D.freeW_hcon hwW c h hwc
            have e : (⟨n - 1, by omega⟩ : Fin n) = c := Fin.ext (by have := c.isLt; simp; omega)
            rw [e] at this
            exact this
        exact hC u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩) ⟨w, hw, hwc'⟩
      · rw [ha]; simp
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
lemma mod_two_cases {a n : ℕ} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
public def rTop (j : ℕ) : Fin (2 * (j + 2)) := ⟨(j + 4) % (2 * (j + 2)), Nat.mod_lt _ (by omega)⟩
public abbrev eTop (j : ℕ) : Equiv.Perm (Fin (2 * (j + 2))) := finRotate (2 * (j + 2)) ^ ((rTop j : ℕ))
lemma eTop_val (j : ℕ) (x : Fin (2 * (j + 2))) :
    (eTop j x : ℕ) = ((x : ℕ) + j + 4) % (2 * (j + 2)) := by
  rw [Pairing.val_rot]
  unfold rTop
  simp only
  rw [Nat.add_mod_mod, Nat.add_assoc]
lemma foldNat_val (k : ℕ) (hk : 2 ≤ k) (x : Fin (2 * k)) :
    ((Pairing.fold k hk).π x : ℕ) = foldNat k x := rfl
set_option maxHeartbeats 2000000 in
lemma fold_rot (j : ℕ) (i : Fin (2 * (j + 2))) :
    eTop j ((parP j).π i) = (Pairing.fold (j + 2) (by omega)).π (eTop j i) := by
  apply Fin.ext
  rw [eTop_val, foldNat_val, eTop_val]
  have hi := i.isLt
  have hp := parP_val j i
  generalize hpv : (((parP j).π i : Fin (2 * j + 2 + 2)) : ℕ) = pv at hp
  rw [mod_two_cases (show (i : ℕ) + j + 4 < 2 * (2 * (j + 2)) by omega)]
  have hpvlt : pv < 2 * (j + 2) := by rw [← hpv]; exact ((parP j).π i).isLt
  rw [mod_two_cases (show pv + j + 4 < 2 * (2 * (j + 2)) by omega)]
  unfold foldNat
  split_ifs at hp ⊢ <;> first | contradiction | omega
lemma eTop_symm_eq (j : ℕ) {x y : Fin (2 * (j + 2))} (h : ((y : ℕ) + j + 4) % (2 * (j + 2)) = x) :
    (eTop j).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [eTop_val]; exact h.symm
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
theorem lemma2_aux (j : ℕ) (D : PDisc V (2 * (j + 2))) (Ld : D.Linkage (Pairing.direct (j + 2)))
    (Lf : D.Linkage (Pairing.fold (j + 2) (by omega))) :
    ∃ L : D.Linkage (Pairing.fold (j + 2) (by omega)), L.IsTutte ∧
      L.Ctrl ⟨2 * (j + 2) - 1, by omega⟩ ∧ L.Ctrl ⟨j + 2 - 1, by omega⟩ := by
  obtain ⟨D', hfree', -, -, -, hdown, hup⟩ := reduceFree (n := 2 * (j + 2)) (by omega) D
  obtain ⟨Ld', -⟩ := hdown Ld
  obtain ⟨Lf', -⟩ := hdown Lf
  have hKfree : (D'.rotate (rTop j)).NoFree := noFree_rotate _ _ hfree'
  have hKt : ∀ x, (D'.rotate (rTop j)).t x = D'.t (eTop j x) := fun x => rfl
  let Lp : (D'.rotate (rTop j)).Linkage (parP j) :=
    Lf'.relabel (D₂ := D'.rotate (rTop j)) rfl rfl (eTop j) hKt (fold_rot j)
  have hlast : D'.Γ.IsPathFT (Ld'.path ⟨j + 1, by omega⟩) (D'.t ⟨j + 1, by omega⟩)
      (D'.t ⟨j + 2, by omega⟩) := by
    have h := Ld'.isPath ⟨j + 1, by omega⟩
    have e : (Pairing.direct (j + 2)).π ⟨j + 1, by omega⟩ = ⟨j + 2, by omega⟩ :=
      Fin.ext (by rw [direct_val]; simp; omega)
    rw [e] at h; exact h
  have hKseg : (D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩ = D'.seg ⟨j + 2, by omega⟩ := by
    show D'.seg (eTop j ⟨2 * j + 2, by omega⟩) = _
    congr 1; apply Fin.ext; rw [eTop_val]
    rw [mod_two_cases (by simp; omega)]; simp; split_ifs <;> omega
  have hzseg0 : D'.t ⟨j + 2, by omega⟩ ∈ (D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩ := by
    rw [hKseg]; exact D'.t_mem_seg _
  obtain ⟨A'', z, hpre, hA''p, hzS, htS⟩ :=
    exists_tight_prefix hlast ((D'.rotate (rTop j)).seg ⟨2 * j + 2, by omega⟩) hzseg0
  let A : ℕ → List V := fun l => if l = j + 2 then A'' else
    if h : l - 1 < 2 * (j + 2) then Ld'.path ⟨l - 1, h⟩ else []
  have hsub : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 2), ∀ x ∈ A l, x ∈ Ld'.path ⟨l - 1, by omega⟩ := by
    intro l h1 h2 x hx
    by_cases hl : l = j + 2
    · subst hl
      simp only [A, ↓reduceIte] at hx
      exact hpre.subset hx
    · have hl' : l - 1 < 2 * (j + 2) := by omega
      simp only [A, hl, hl', ↓reduceIte, ↓reduceDIte] at hx
      exact hx
  have hA : AFam j (D'.rotate (rTop j)) A z := by
    refine ⟨?_, ?_, hzS, ?_, ?_, ?_⟩
    · intro l h1 h2
      have hl : l ≠ j + 2 := by omega
      have hl' : l - 1 < 2 * (j + 2) := by omega
      simp only [A, hl, hl', ↓reduceIte, ↓reduceDIte]
      have h := Ld'.isPath ⟨l - 1, hl'⟩
      have e1 : (D'.rotate (rTop j)).t ⟨aSrc j l, aSrc_lt h2⟩ = D'.t ⟨l - 1, hl'⟩ := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val]
        unfold aSrc; simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega
      have e2 : (D'.rotate (rTop j)).t ⟨aTgt j l, aTgt_lt j l⟩ =
          D'.t ((Pairing.direct (j + 2)).π ⟨l - 1, hl'⟩) := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val, direct_val]
        unfold aTgt; simp only
        split_ifs with h3
        · rw [mod_two_cases (by omega)]; split_ifs <;> omega
        · rw [mod_two_cases (by omega)]; split_ifs <;> omega
      rw [e1, e2]; exact h
    · simp only [A, ↓reduceIte]
      have e : (D'.rotate (rTop j)).t ⟨2 * j + 1, by omega⟩ = D'.t ⟨j + 1, by omega⟩ := by
        rw [hKt]; congr 1; apply Fin.ext; rw [eTop_val]
        simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega
      rw [e]; exact hA''p
    · intro x hx hxs
      simp only [A, ↓reduceIte] at hx
      exact htS x hx hxs
    · intro l h1 h2 hω
      exact Ld'.avoid ⟨l - 1, by omega⟩ (hsub l h1 h2 _ hω)
    · intro l l' h1 h2 h1' h2' hll'
      have hd := Ld'.disj ⟨l - 1, by omega⟩ ⟨l' - 1, by omega⟩
        (fun h => hll' (by have := congrArg Fin.val h; simp at this; omega))
        (fun h => by have := congrArg Fin.val h; rw [direct_val] at this; simp at this; omega)
      exact fun x hx1 hx2 => hd (hsub l h1 h2 x hx1) (hsub l' h1' h2' x hx2)
  obtain ⟨L, hLT, hLB, hLTT⟩ := l2final_all j (D'.rotate (rTop j)) hKfree Lp A z hA
  have ht'' : ∀ i, D'.t i = (D'.rotate (rTop j)).t ((eTop j).symm i) := by
    intro i; rw [hKt, Equiv.apply_symm_apply]
  have hP' : ∀ i, (eTop j).symm ((Pairing.fold (j + 2) (by omega)).π i) =
      (parP j).π ((eTop j).symm i) := by
    intro i; rw [Equiv.symm_apply_eq, fold_rot, Equiv.apply_symm_apply]
  let L' : D'.Linkage (Pairing.fold (j + 2) (by omega)) :=
    L.relabel (D₂ := D') rfl rfl (eTop j).symm ht'' hP'
  have hL'T : L'.IsTutte :=
    (Linkage.relabel_isTutte (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP').2 hLT
  have hL'1 : L'.Ctrl ⟨2 * (j + 2) - 1, by omega⟩ := by
    refine (Linkage.relabel_ctrl (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP' _).2 ?_
    rw [eTop_symm_eq j (y := tIdx j) (by
      unfold tIdx; split_ifs with hj
      · subst hj; rfl
      · simp only
        rw [mod_two_cases (by omega)]; split_ifs <;> omega)]
    exact hLTT
  have hL'2 : L'.Ctrl ⟨j + 2 - 1, by omega⟩ := by
    refine (Linkage.relabel_ctrl (D₂ := D') (P₂ := Pairing.fold (j + 2) (by omega)) L rfl rfl
      (eTop j).symm ht'' hP' _).2 ?_
    rw [eTop_symm_eq j (y := ⟨2 * j + 1, by omega⟩) (by
      simp only
      rw [mod_two_cases (by omega)]; split_ifs <;> omega)]
    exact hLB
  obtain ⟨L'', -, hT'', hC''⟩ := hup L'
  exact ⟨L'', hT'' hL'T, hC'' _ hL'1, hC'' _ hL'2⟩
end PDisc
end GNW
end

-- === MOD 126: GNW.DiscCor3 ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
public def NoCommon {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (a b : Fin n) : Prop :=
  ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg a) →
    (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg b) → False
section relabel
variable {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i))
lemma Linkage.relabel_noCommon (a b : Fin n) :
    NoCommon (L.relabel hΓ hω e ht hP) a b ↔ NoCommon L (e a) (e b) := by
  unfold NoCommon
  rw [L.relabel_S hΓ hω e ht hP, seg_relabel hΓ hω e ht, seg_relabel hΓ hω e ht, hΓ]
end relabel
public noncomputable def Linkage.congrP {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : D.Linkage P' :=
  L.relabel rfl rfl (Equiv.refl _) (fun _ => rfl) (fun i => by simpa using h i)
lemma Linkage.congrP_path {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (i : Fin n) : (L.congrP h).path i = L.path i := rfl
lemma Linkage.congrP_S {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : (L.congrP h).S = L.S :=
  L.relabel_S rfl rfl (Equiv.refl _) (fun _ => rfl) _
lemma Linkage.congrP_isTutte {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) : (L.congrP h).IsTutte ↔ L.IsTutte :=
  L.relabel_isTutte rfl rfl (Equiv.refl _) (fun _ => rfl) _
lemma Linkage.congrP_ctrl {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (c : Fin n) : (L.congrP h).Ctrl c ↔ L.Ctrl c :=
  L.relabel_ctrl rfl rfl (Equiv.refl _) (fun _ => rfl) _ c
lemma Linkage.congrP_noCommon {n : ℕ} {D : PDisc V n} {P P' : Pairing n} (L : D.Linkage P)
    (h : ∀ i, P'.π i = P.π i) (a b : Fin n) : NoCommon (L.congrP h) a b ↔ NoCommon L a b :=
  L.relabel_noCommon rfl rfl (Equiv.refl _) (fun _ => rfl) _ a b
lemma noCommon_of_path {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) (i : Fin n)
    {a c : Fin n} (hac : a < c) (hpath : D.Γ.IsPathFT (L.path i) (D.t a) (D.t c))
    {j j' : Fin n} (hj : a ≤ j ∧ j < c) (hj' : c ≤ j' ∨ j' < a) : NoCommon L j j' := by
  intro u hu ⟨w, hw, hwj⟩ ⟨w', hw', hwj'⟩
  have hwS := D.Γ.not_mem_of_mem_comp hw
  have hw'S := D.Γ.not_mem_of_mem_comp hw'
  have hnot : ∀ z, z ∉ L.S → z ∉ L.path i := fun z hz hzi =>
    hz (Finset.mem_insert_of_mem (L.mem_sel_of_mem hzi))
  refine seg_separate D hac hpath (L.avoid i) hj hj' hwj hwj' (hnot w hwS) (hnot w' hw'S) ?_
  have hr := D.Γ.reachIn_of_mem_comp hw hw'
  refine PGraph.reachIn_mono _ ?_ hr
  intro z hz
  have hzS := D.Γ.not_mem_of_mem_comp hz
  refine ⟨D.Γ.mem_verts_of_mem_comp hz, fun h => hzS ?_, hnot z hzS⟩
  rw [h]; exact Finset.mem_insert_self _ _
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
lemma c3_first_split (p : V → Prop) : ∀ (l : List V), (∃ x ∈ l, p x) →
    ∃ l1 a l2, l = l1 ++ a :: l2 ∧ p a ∧ ∀ x ∈ l1, ¬ p x
  | [], h => by simp at h
  | b :: t, h => by
    by_cases hb : p b
    · exact ⟨[], b, t, rfl, hb, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx hb
      · obtain ⟨l1, a, l2, rfl, ha, h1⟩ := c3_first_split p t ⟨x, hx, hpx⟩
        refine ⟨b :: l1, a, l2, rfl, ha, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact h1 y hy
lemma c3_chain_prop (G : PGraph V) (p q : V → Prop)
    (hstep : ∀ a b, p a → q a → q b → G.adj a b → p b) :
    ∀ (l : List V) (x : V), (x :: l).IsChain G.adj → p x → (∀ z ∈ x :: l, q z) →
      ∀ z ∈ x :: l, p z
  | [], x, _, hx, _, z, hz => by
    rw [List.mem_singleton.1 hz]; exact hx
  | b :: t, x, hc, hx, hq, z, hz => by
    rw [List.isChain_cons_cons] at hc
    have hb : p b := hstep x b hx (hq x (by simp)) (hq b (by simp)) hc.1
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact c3_chain_prop G p q hstep t b hc.2 hb (fun w hw => hq w (List.mem_cons_of_mem _ hw)) z hz
lemma sep_of_noCommon {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π') (c : Fin m)
    (hc : (c : ℕ) + 1 < m) (hNC : NoCommon P' ⟨m - 1, by have := E.hm; omega⟩ c)
    {a b : Fin m} (hac : a ≤ c) (hcb : c < b) {R : List V}
    (hR : E.old.Γ.IsPathFT R (E.old.t a) (E.old.t b)) (hRω : E.D.ω ∉ R) :
    ∀ x ∈ E.D.seg (Fin.castLE (by omega) c), x ∉ P'.sel →
      ¬ E.D.ReachOff {z | z ∈ P'.sel} x (E.D.t ⟨m, by omega⟩) := by
  intro x hx hxs hr
  have hR' : E.D.Γ.IsPathFT R (E.D.t (Fin.castLE (by omega) a)) (E.D.t (Fin.castLE (by omega) b)) :=
    PGraph.IsPathFT.of_restrict hR
  have hRL : ∀ y ∈ R, y ∈ E.Lset := by
    intro y hy
    have hW : y ∈ E.W := hR.mem_verts hy
    rcases Finset.mem_insert.1 hW with h | h
    · exact absurd (h ▸ hy) hRω
    · exact h
  have hsepR : ∀ y ∈ E.D.seg ⟨m, by omega⟩, x ∉ R → y ∉ R → ¬ E.D.ReachOff {z | z ∈ R} x y := by
    intro y hy hxR hyR
    refine seg_separate E.D (a := Fin.castLE (by omega) a) (c := Fin.castLE (by omega) b)
      (Fin.mk_lt_mk.2 (lt_of_le_of_lt hac hcb)) hR' hRω (j := Fin.castLE (by omega) c)
      (j' := ⟨m, by omega⟩) ⟨Fin.mk_le_mk.2 hac, Fin.mk_lt_mk.2 hcb⟩
      (Or.inl (Fin.mk_le_mk.2 (Nat.le_of_lt b.isLt))) hx hy hxR hyR
  have hxv : x ∈ E.D.Γ.verts := by
    obtain ⟨-, k, rfl⟩ := hx
    exact E.D.Γ.adj_mem (E.D.Γ.dartSeq_adj (E.D.Γ.adj_symm (E.D.t_adj _)) k)
  have hxω : x ≠ E.D.ω := hx.1
  obtain ⟨l, hl, hlA⟩ := E.D.Γ.exists_isPathFT_of_reachIn hr hxv ⟨hxv, hxω, hxs⟩
  have htm : E.D.t ⟨m, by omega⟩ ∈ E.Q := E.hQ.first_mem
  obtain ⟨l1, y, l2, hsplit, hyQ, hl1⟩ :=
    c3_first_split (fun z => z ∈ E.Q) l ⟨_, hl.last_mem, htm⟩
  rw [hsplit] at hl hlA
  have hpre := hl.split.1
  have hyseg : y ∈ E.D.seg ⟨m, by omega⟩ := (E.mem_seg_m).2 hyQ
  have hq : ∀ z ∈ l1, z ∉ E.Q ∧ z ≠ E.D.ω :=
    fun z hz => ⟨hl1 z hz, (hlA z (List.mem_append_left _ hz)).2.1⟩
  cases l1 with
  | nil =>
    have hyx : y = x := by have := hpre.2.1; simpa using this
    rw [hyx] at hyQ hyseg
    exact hsepR x hyseg (fun h => E.Lset_not_Q (hRL x h) hyQ) (fun h => E.Lset_not_Q (hRL x h) hyQ)
      (PGraph.reachIn_refl _ _ _)
  | cons x0 l1' =>
    have hx0 : x0 = x := by have := hpre.2.1; simpa using this
    subst hx0
    have hch : (x0 :: l1').IsChain E.D.Γ.adj :=
      hpre.1.isChain.subseg (List.prefix_append _ _).isInfix
    by_cases hxL : x0 ∈ E.Lset
    · have hallL : ∀ z ∈ x0 :: l1', z ∈ E.Lset := by
        refine c3_chain_prop E.D.Γ (fun z => z ∈ E.Lset) (fun z => z ∉ E.Q ∧ z ≠ E.D.ω) ?_ l1' x0
          hch hxL hq
        intro u v hu _ hv huv
        rcases E.Lset_adj hu huv with h | h | h
        · exact h
        · exact absurd h hv.1
        · exact absurd h hv.2
      obtain ⟨zl, hzl⟩ : ∃ zl, (x0 :: l1').getLast? = some zl :=
        ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have hzlm : zl ∈ x0 :: l1' := List.mem_of_getLast? hzl
      have hadj : E.D.Γ.adj zl y := by
        have := hpre.1.isChain
        obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.1 hzl
        rw [hs] at this
        exact (List.isChain_append.1 this).2.2 zl (by simp) y (by simp)
      obtain ⟨k, hk, hky⟩ := (E.mem_Q).1 hyQ
      have hzseg : zl ∈ E.old.seg ⟨m - 1, by have := E.hm; omega⟩ :=
        E.mem_old_seg_of_adj (hallL zl hzlm) hk (hky ▸ E.D.Γ.adj_symm hadj)
      have hxold : x0 ∈ E.old.seg c :=
        E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W
          E.bx_hcon (Finset.mem_insert_of_mem hxL) (Fin.castLE (by omega) c) (by simpa using hc) hx
      have hxS : x0 ∈ E.old.Γ.verts \ P'.S := (E.bx_W_sdiff_S P').2 ⟨hxL, hxs⟩
      have hzcomp : zl ∈ E.old.Γ.comp P'.S x0 := by
        rw [E.mem_old_comp P' hxL hxs]
        refine ⟨hallL zl hzlm, fun h => (hlA zl (List.mem_append_left _ hzlm)).2.2 h, ?_⟩
        have hpath : E.D.Γ.IsPathFT (x0 :: l1') x0 zl :=
          ⟨hpre.1.subseg (List.prefix_append _ _).isInfix (by simp), rfl, hzl⟩
        exact hpath.reachIn (fun z hz => ⟨hallL z hz,
          fun h => (hlA z (List.mem_append_left _ hz)).2.2 h⟩)
      exact hNC x0 hxS ⟨zl, hzcomp, hzseg⟩ ⟨x0, E.old.Γ.mem_comp_self hxS, hxold⟩
    · have hnotL : ∀ z ∈ x0 :: l1', z ∉ E.Lset := by
        refine c3_chain_prop E.D.Γ (fun z => z ∉ E.Lset) (fun z => z ∉ E.Q ∧ z ≠ E.D.ω) ?_ l1' x0
          hch hxL hq
        intro u v hu hu' _ huv hvL
        rcases E.Lset_adj hvL (E.D.Γ.adj_symm huv) with h | h | h
        · exact hu h
        · exact hu'.1 h
        · exact hu'.2 h
      have hyR : y ∉ R := fun h => E.Lset_not_Q (hRL y h) hyQ
      refine hsepR y hyseg (fun h => hnotL x0 (by simp) (hRL x0 h)) hyR ?_
      refine hpre.reachIn ?_
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact ⟨(hlA z (List.mem_append_left _ hz)).1, (hlA z (List.mem_append_left _ hz)).2.1,
          fun h => hnotL z hz (hRL z h)⟩
      · rw [List.mem_singleton.1 hz]
        exact ⟨hl.mem_verts (by simp), fun h => E.hQω (h ▸ hyQ), hyR⟩
end PDisc
end GNW
end

-- === MOD 127: GNW.DiscCor3Arith ===
section
open Classical
namespace GNW
namespace C3
public abbrev sfold (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) : Pairing (2 * K) :=
  Pairing.stripFold K 0 0 (Nat.zero_le 1) (Nat.zero_le 1) s e hs hse heK
private lemma stripNat_cases (K e1 j : ℕ) :
    (j < K ∧ stripNat K e1 j = 2 * K + e1 - 1 - j) ∨
    (K ≤ j ∧ j < K + e1 ∧ stripNat K e1 j = j) ∨
    (K + e1 ≤ j ∧ j < 2 * K + e1 ∧ stripNat K e1 j = 2 * K + e1 - 1 - j) ∨
    (2 * K + e1 ≤ j ∧ stripNat K e1 j = j) := by
  unfold stripNat
  split_ifs <;> omega
private lemma stripFoldNat_cases (K e1 s e j : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    (j + 1 = s ∧ stripFoldNat K e1 s e j = s) ∨
    (j = s ∧ stripFoldNat K e1 s e j = s - 1) ∨
    (s + 1 ≤ j ∧ j + 1 ≤ e ∧ stripFoldNat K e1 s e j = 2 * K + e1 + 1 - j) ∨
    (j + e = 2 * K + e1 + 1 ∧ stripFoldNat K e1 s e j = 2 * K + e1 - e) ∨
    (j + e = 2 * K + e1 ∧ stripFoldNat K e1 s e j = 2 * K + e1 - e + 1) ∨
    (2 * K + e1 + 2 ≤ j + e ∧ j + s ≤ 2 * K + e1 ∧
      stripFoldNat K e1 s e j = 2 * K + e1 + 1 - j) ∨
    ((j + 2 ≤ s ∨ (e ≤ j ∧ j + e < 2 * K + e1) ∨ 2 * K + e1 < j + s) ∧
      stripFoldNat K e1 s e j = stripNat K e1 j) := by
  unfold stripFoldNat
  split_ifs
  all_goals first
    | exact Or.inl ⟨by omega, rfl⟩
    | exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))))
private lemma directNat_eq (k j : ℕ) : directNat k j = 2 * k - 1 - j := rfl
private lemma mod_cases_two (x m : ℕ) (h : x < 2 * m) :
    (x < m ∧ x % m = x) ∨ (m ≤ x ∧ x % m = x - m) := by
  by_cases hx : x < m
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
private def extNat (m : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < m then f x else if x = m then m + 1 else m
private lemma extNat_cases (m : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (x < m ∧ extNat m f x = f x) ∨ (x = m ∧ extNat m f x = m + 1) ∨
    (m < x ∧ extNat m f x = m) := by
  unfold extNat
  split_ifs <;> omega
private lemma extendLast_val {m : ℕ} (P : Pairing m) (f : ℕ → ℕ)
    (hf : ∀ i : Fin m, (P.π i : ℕ) = f i) (i : Fin (m + 2)) :
    (P.extendLast.π i : ℕ) = extNat m f i := by
  unfold extNat
  split_ifs with h h'
  · rw [← hf ⟨i, h⟩]
    simp [Pairing.extendLast, h]
  · simp [Pairing.extendLast, h']
  · simp [Pairing.extendLast, h, h']
private lemma rot_val {n : ℕ} (P : Pairing n) (k j : Fin n) (f : ℕ → ℕ) (x c y : ℕ)
    (hf : ∀ i : Fin n, (P.π i : ℕ) = f i) (hx : (j : ℕ) = x) (hk : (k : ℕ) = c) (hy : y < n)
    (h : ∀ a b : ℕ, a < n → b < n → x < n → (a = x + c ∨ a + n = x + c) →
      (b = y + c ∨ b + n = y + c) → f a = b) :
    ((P.rotate k).π j : ℕ) = y := by
  have e : (P.rotate k).π j = ⟨y, hy⟩ := by
    rw [Pairing.rotate_π_eq_iff, Fin.ext_iff, hf]
    have h1 := Pairing.rot_val_cases k j
    have h2 := Pairing.rot_val_cases k ⟨y, hy⟩
    have hj := j.isLt
    dsimp only at h2
    exact h _ _ (Fin.isLt _) (Fin.isLt _) (by omega) (by omega) (by omega)
  rw [e]
private lemma rot_eq {n : ℕ} (P Q : Pairing n) (k j : Fin n) (f g : ℕ → ℕ) (x c : ℕ)
    (hf : ∀ i : Fin n, (P.π i : ℕ) = f i) (hg : (Q.π j : ℕ) = g x) (hx : (j : ℕ) = x)
    (hk : (k : ℕ) = c)
    (h : ∀ a b : ℕ, a < n → b < n → x < n → g x < n → (a = x + c ∨ a + n = x + c) →
      (b = g x + c ∨ b + n = g x + c) → f a = b) :
    (P.rotate k).π j = Q.π j := by
  have hy : g x < n := by rw [← hg]; exact (Q.π j).isLt
  apply Fin.ext
  rw [hg]
  exact rot_val P k j f x c (g x) hf hx hk hy (fun a b ha hb hx' => h a b ha hb hx' hy)
lemma strip00_π (K : ℕ) (j : Fin (2 * K)) :
    (Pairing.strip K 0 0 (Nat.zero_le 1) (Nat.zero_le 1)).π j = (Pairing.direct K).π j := by
  apply Fin.ext
  show stripNat K 0 j = directNat K j
  have hj := j.isLt
  have h1 := stripNat_cases K 0 j
  have h2 := directNat_eq K j
  omega
lemma sfold_full_π (K : ℕ) (hK : 2 ≤ K) (j : Fin (2 * K)) :
    (sfold K 1 K le_rfl (by omega) le_rfl).π j = (Pairing.fold K hK).π j := by
  apply Fin.ext
  show stripFoldNat K 0 1 K j = foldNat K j
  have hj := j.isLt
  have h1 := stripFoldNat_cases K 0 1 K j le_rfl (by omega) le_rfl
  have h2 := stripNat_cases K 0 j
  unfold foldNat
  split_ifs <;> omega
lemma rot1_direct_π (K' : ℕ) (hK : 1 ≤ K') (j : Fin (2 * K' + 2)) :
    ((Pairing.direct (K' + 1)).rotate ⟨1, by omega⟩).π j =
      ((Pairing.direct K').extendLast).π j := by
  refine rot_eq _ _ _ _ (directNat (K' + 1)) (extNat (2 * K') (directNat K')) (j : ℕ) 1
    ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · refine extendLast_val _ _ ?_ j
    intro i; rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have h3 := extNat_cases (2 * K') (directNat K') j
    have h4 := directNat_eq (K' + 1) a
    have h5 := directNat_eq K' j
    omega
lemma rot1_sfold_π (K' s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K' + 1)
    (j : Fin (2 * K' + 2)) :
    ((sfold (K' + 1) s e (by omega) hse heK).rotate ⟨1, by omega⟩).π j =
      ((sfold K' (s - 1) (e - 1) (by omega) (by omega) (by omega)).extendLast).π j := by
  refine rot_eq _ _ _ _ (stripFoldNat (K' + 1) 0 s e)
    (extNat (2 * K') (stripFoldNat K' 0 (s - 1) (e - 1))) (j : ℕ) 1 ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · refine extendLast_val _ _ ?_ j
    intro i; rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have A := stripFoldNat_cases (K' + 1) 0 s e a (by omega) hse heK
    have B := stripNat_cases (K' + 1) 0 a
    have C := stripFoldNat_cases K' 0 (s - 1) (e - 1) j (by omega) (by omega) (by omega)
    have D := stripNat_cases K' 0 j
    have E := extNat_cases (2 * K') (stripFoldNat K' 0 (s - 1) (e - 1)) j
    omega
lemma rot1_inBlock (K' s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K' + 1) (j : ℕ)
    (hj : j < 2 * K') :
    InBlock (K' + 1) 0 s e ((j + 1) % (2 * K' + 2)) ↔ InBlock K' 0 (s - 1) (e - 1) j := by
  rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 * K' + 2)]
  unfold InBlock
  constructor <;> intro h <;> omega
lemma outer_notInBlock (K s e : ℕ) (hs : 2 ≤ s) (hse : s < e) (heK : e ≤ K) :
    ¬ InBlock K 0 s e (2 * K - 1) ∧ ¬ InBlock K 0 s e 0 := by
  unfold InBlock
  constructor <;> omega
lemma rotK_direct_π (K : ℕ) (hK : 1 ≤ K) (j : Fin (2 * K)) :
    ((Pairing.direct K).rotate ⟨K, by omega⟩).π j = (Pairing.direct K).π j := by
  refine rot_eq _ _ _ _ (directNat K) (directNat K) (j : ℕ) K ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have h3 := directNat_eq K a
    have h4 := directNat_eq K j
    omega
lemma rotK_sfold_π (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : Fin (2 * K)) :
    ((sfold K s e hs hse heK).rotate ⟨K, by omega⟩).π j =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π j := by
  refine rot_eq _ _ _ _ (stripFoldNat K 0 s e) (stripFoldNat K 0 (K + 1 - e) (K + 1 - s))
    (j : ℕ) K ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · rfl
  · intro a b ha hb hx _ h1 h2
    have A := stripFoldNat_cases K 0 s e a hs hse heK
    have B := stripNat_cases K 0 a
    have C := stripFoldNat_cases K 0 (K + 1 - e) (K + 1 - s) j (by omega) (by omega) (by omega)
    have D := stripNat_cases K 0 j
    omega
lemma rotK_inBlock (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : ℕ) (hj : j < 2 * K) :
    InBlock K 0 s e ((j + K) % (2 * K)) ↔ InBlock K 0 (K + 1 - e) (K + 1 - s) j := by
  rcases mod_cases_two (j + K) (2 * K) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2] <;> unfold InBlock <;> constructor <;> intro h <;> omega
lemma strip_sT (K e1 : ℕ) (he1 : e1 ≤ 1) :
    (Pairing.strip K e1 1 he1 le_rfl).π ⟨2 * K + e1, by omega⟩ = ⟨2 * K + e1, by omega⟩ := by
  apply Fin.ext
  show stripNat K e1 (2 * K + e1) = 2 * K + e1
  have h1 := stripNat_cases K e1 (2 * K + e1)
  omega
lemma sfold_sT (K e1 s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    (Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).π ⟨2 * K + e1, by omega⟩ =
      ⟨2 * K + e1, by omega⟩ := by
  apply Fin.ext
  show stripFoldNat K e1 s e (2 * K + e1) = 2 * K + e1
  have A := stripFoldNat_cases K e1 s e (2 * K + e1) hs hse heK
  have B := stripNat_cases K e1 (2 * K + e1)
  omega
lemma strip_dropT_π (K e1 : ℕ) (he1 : e1 ≤ 1) (j : Fin (2 * K + e1)) :
    ((Pairing.strip K e1 1 he1 le_rfl).dropSelf (strip_sT K e1 he1)).π j =
      (Pairing.strip K e1 0 he1 (Nat.zero_le 1)).π j :=
  Fin.ext rfl
lemma sfold_dropT_π (K e1 s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (j : Fin (2 * K + e1)) :
    ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf
        (sfold_sT K e1 s e he1 hs hse heK)).π j =
      (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π j :=
  Fin.ext rfl
lemma strip_sB (K : ℕ) (hK : 1 ≤ K) :
    ((Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate ⟨K + 1, by omega⟩).π ⟨2 * K, by omega⟩ =
      ⟨2 * K, by omega⟩ := by
  apply Fin.ext
  refine rot_val _ _ _ (stripNat K 1) (2 * K) (K + 1) (2 * K) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have h3 := stripNat_cases K 1 a
    omega
lemma sfold_sB (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) :
    ((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate
        ⟨K + 1, by omega⟩).π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := by
  apply Fin.ext
  refine rot_val _ _ _ (stripFoldNat K 1 s e) (2 * K) (K + 1) (2 * K) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have A := stripFoldNat_cases K 1 s e a hs hse heK
    have B := stripNat_cases K 1 a
    omega
lemma strip_dropB_π (K : ℕ) (hK : 1 ≤ K) (j : Fin (2 * K)) :
    (((Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate ⟨K + 1, by omega⟩).dropSelf
        (strip_sB K hK)).π j = (Pairing.direct K).π j := by
  apply Fin.ext
  refine (Pairing.dropSelf_π _ _ j).trans ?_
  have hj := j.isLt
  have h0 := directNat_eq K j
  refine rot_val _ _ _ (stripNat K 1) (j : ℕ) (K + 1) (directNat K j) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · omega
  · intro a b ha hb hx h1 h2
    have h3 := stripNat_cases K 1 a
    omega
lemma sfold_dropB_π (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : Fin (2 * K)) :
    (((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate
        ⟨K + 1, by omega⟩).dropSelf (sfold_sB K s e hs hse heK)).π j =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π j := by
  apply Fin.ext
  refine (Pairing.dropSelf_π _ _ j).trans ?_
  have hj := j.isLt
  have C := stripFoldNat_cases K 0 (K + 1 - e) (K + 1 - s) j (by omega) (by omega) (by omega)
  have D := stripNat_cases K 0 j
  refine rot_val _ _ _ (stripFoldNat K 1 s e) (j : ℕ) (K + 1)
    (stripFoldNat K 0 (K + 1 - e) (K + 1 - s) j) ?_ ?_ ?_ ?_ ?_
  · intro i; rfl
  · rfl
  · rfl
  · generalize stripFoldNat K 0 (K + 1 - e) (K + 1 - s) (j : ℕ) = v3 at C ⊢
    generalize stripNat K 0 (j : ℕ) = v4 at C D
    omega
  · intro a b ha hb hx h1 h2
    have A := stripFoldNat_cases K 1 s e a hs hse heK
    have B := stripNat_cases K 1 a
    generalize stripFoldNat K 1 s e a = v1 at A ⊢
    generalize stripNat K 1 a = v2 at A B
    generalize stripFoldNat K 0 (K + 1 - e) (K + 1 - s) (j : ℕ) = v3 at C h2
    generalize stripNat K 0 (j : ℕ) = v4 at C D
    omega
lemma rotB_inBlock (K s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (j : ℕ) (hj : j < 2 * K) :
    InBlock K 1 s e ((j + (K + 1)) % (2 * K + 1)) ↔ InBlock K 0 (K + 1 - e) (K + 1 - s) j := by
  rcases mod_cases_two (j + (K + 1)) (2 * K + 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h2] <;> unfold InBlock <;> constructor <;> intro h <;> omega
end C3
end GNW
end

-- === MOD 128: GNW.DiscCor3Skip ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
private lemma sk_t_ne_ω {n : ℕ} (D : PDisc V n) (i : Fin n) : D.t i ≠ D.ω := fun h =>
  D.Γ.adj_irrefl D.ω (by have := D.t_adj i; rw [h] at this; exact this)
theorem skipDisc_noFree {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) : (D.skipDisc hm).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi, hr⟩ := D.skipR_hcon x hx hxω
  refine ⟨⟨i, hi⟩, ?_⟩
  have ht : (D.skipDisc hm).t ⟨i, hi⟩ = D.t i := congrArg D.t (Fin.ext rfl)
  rw [ht]
  have h2 := (D.skipDisc_inducedIn hm).reachIn_of hr (fun z hz => hz.1)
  refine (D.skipDisc hm).Γ.reachIn_mono ?_ h2
  intro z hz
  exact ⟨hz.1, hz.2, fun h => h⟩
private lemma sk_path_R {m : ℕ} (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L : D.Linkage P) :
    ∀ i : Fin (m + 1), (i : ℕ) < m → ∀ z ∈ L.path i, z ∈ D.skipR := by
  have h1' : P.π (Fin.last m) = Fin.last m := h1
  intro i hi z hz
  have hP := L.isPath i
  have hsm : D.t (Fin.last m) ∈ L.path (Fin.last m) := (L.isPath (Fin.last m)).first_mem
  have hne1 : Fin.last m ≠ i := fun e => by
    have := congrArg Fin.val e
    rw [Fin.val_last] at this
    omega
  have hne2 : Fin.last m ≠ P.π i := fun e => by
    have h3 := congrArg P.π e
    rw [h1', P.invol] at h3
    exact hne1 h3
  have hsnot : ∀ y ∈ L.path i, y ≠ D.t (Fin.last m) := fun y hy hys =>
    L.disj i (Fin.last m) hne1 hne2 hy (by rw [hys]; exact hsm)
  obtain ⟨l1, l2, hsplit, hpre, -⟩ := hP.exists_split hz
  have hsub : ∀ y ∈ l1 ++ [z], y ∈ L.path i := by
    intro y hy
    rw [hsplit]
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ hy
    · rw [List.mem_singleton] at hy
      rw [hy]
      simp
  have hA : ∀ y ∈ l1 ++ [z], y ∈ D.skipA := fun y hy =>
    D.mem_skipA.2 ⟨hP.mem_verts (hsub y hy),
      fun e => L.avoid i (by rw [← e]; exact hsub y hy), hsnot y (hsub y hy)⟩
  exact D.mem_skipR.2 ⟨hP.mem_verts hz, fun e => L.avoid i (by rw [← e]; exact hz),
    hsnot z hz, i, hi, hpre.reachIn hA⟩
theorem skip_restrict {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L : D.Linkage P) :
    ∃ L0 : (D.skipDisc hm).Linkage (P.dropSelf h1), ∀ j : Fin m, L0.path j = L.path ⟨j, by omega⟩ := by
  have hind := D.skipDisc_inducedIn hm
  have hLR := sk_path_R D P h1 L
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  refine ⟨
    { path := fun j => L.path ⟨j, by omega⟩
      isPath := fun j => by
        refine hind.isPathFT_of ?_
          (fun z hz => D.mem_skipDisc_of_mem hm (hLR ⟨j, by omega⟩ j.isLt z hz))
        have h := L.isPath ⟨j, by omega⟩
        have e : P.π ⟨j, by omega⟩ = Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π j) :=
          Fin.ext (hπv j).symm
        rw [e] at h
        exact h
      symm := fun j => by
        have e : (⟨((P.dropSelf h1).π j : ℕ), by omega⟩ : Fin (m + 1)) = P.π ⟨j, by omega⟩ :=
          Fin.ext (hπv j)
        show L.path ⟨((P.dropSelf h1).π j : ℕ), by omega⟩ = (L.path ⟨j, by omega⟩).reverse
        rw [e]
        exact L.symm _
      avoid := fun j => L.avoid _
      disj := fun i j hji hjπ => L.disj ⟨i, by omega⟩ ⟨j, by omega⟩
        (fun e => hji (Fin.ext (Fin.mk.inj e)))
        (fun e => hjπ (Fin.ext (by
          have h3 : (j : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := congrArg Fin.val e
          rw [hπv]
          exact h3))) }, fun j => rfl⟩
theorem skip_lift {m : ℕ} (hm : 0 < m) (D : PDisc V (m + 1)) (P : Pairing (m + 1))
    (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (L'' : (D.skipDisc hm).Linkage (P.dropSelf h1))
    (hT : L''.IsTutte) (hC : L''.Ctrl ⟨m - 1, by omega⟩) :
    ∃ L : D.Linkage P, L.IsTutte ∧ (∀ j : Fin m, L.path ⟨j, by omega⟩ = L''.path j) ∧
      ∀ c : Fin m, (c : ℕ) + 1 < m → L''.Ctrl c → NoCommon L'' ⟨m - 1, by omega⟩ c →
        L.Ctrl ⟨c, by omega⟩ := by
  have h1' : P.π (Fin.last m) = Fin.last m := h1
  have hind := D.skipDisc_inducedIn hm
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  have hTW : L''.S ⊆ D.skipW := by
    intro x hx
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset] at hx
    rcases hx with hx | ⟨j, hj⟩
    · rw [hx]; exact D.ω_mem_skipW
    · exact (L''.isPath j).mem_verts hj
  have hωT : D.ω ∈ L''.S := by
    show D.ω ∈ insert D.ω L''.sel
    exact Finset.mem_insert_self _ _
  obtain ⟨L', hL'⟩ : ∃ L' : D.Linkage P, ∀ i, L'.path i =
      if h : (i : ℕ) < m then L''.path ⟨i, h⟩ else [D.t (Fin.last m)] := by
    refine ⟨{ path := fun i => if h : (i : ℕ) < m then L''.path ⟨i, h⟩ else [D.t (Fin.last m)]
              isPath := ?_, symm := ?_, avoid := ?_, disj := ?_ }, fun _ => rfl⟩
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        have h := hind.isPathFT (L''.isPath ⟨i, hi⟩)
        have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, hi⟩) = P.π i :=
          Fin.ext (hπv ⟨i, hi⟩)
        rw [show (D.skipDisc hm).t ((P.dropSelf h1).π ⟨i, hi⟩) = D.t (P.π i)
          from congrArg D.t e] at h
        exact h
      · rw [dif_neg hi]
        have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        exact PGraph.isPathFT_singleton (D.Γ.adj_mem' (D.t_adj _))
    · intro i
      by_cases hi : (i : ℕ) < m
      · have hπi : ((P.π i : Fin (m + 1)) : ℕ) < m := by
          have h3 := ((P.dropSelf h1).π ⟨i, hi⟩).isLt
          rw [hπv] at h3
          exact h3
        rw [dif_pos hi, dif_pos hπi]
        have e : (⟨(P.π i : ℕ), hπi⟩ : Fin m) = (P.dropSelf h1).π ⟨i, hi⟩ :=
          Fin.ext (hπv ⟨i, hi⟩).symm
        rw [e]
        exact L''.symm _
      · have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        simp
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        exact L''.avoid _
      · rw [dif_neg hi]
        simp only [List.mem_singleton]
        exact (sk_t_ne_ω D _).symm
    · intro i j hji hjπ
      have hil := i.isLt
      have hjl := j.isLt
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
      · rw [dif_pos hi, dif_pos hj]
        refine L''.disj ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hji (Fin.ext (Fin.mk.inj e)))
          (fun e => hjπ (Fin.ext ?_))
        have h3 := congrArg Fin.val e
        change (j : ℕ) = ((P.dropSelf h1).π ⟨i, hi⟩ : ℕ) at h3
        rw [hπv] at h3
        exact h3
      · rw [dif_pos hi, dif_neg hj]
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((L''.isPath _).mem_verts hx)
      · rw [dif_neg hi, dif_pos hj]
        intro x hx' hx
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((L''.isPath _).mem_verts hx)
      · exfalso
        exact hji (Fin.ext (by omega))
  have hS : L'.S = insert (D.t (Fin.last m)) L''.S := by
    ext x
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset, hL', skipDisc_ω]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inr (Or.inl h)
      · by_cases him : (i : ℕ) < m
        · rw [dif_pos him] at hi
          exact Or.inr (Or.inr ⟨_, hi⟩)
        · rw [dif_neg him, List.mem_singleton] at hi
          exact Or.inl hi
    · rintro (h | h | ⟨j, hj⟩)
      · refine Or.inr ⟨Fin.last m, ?_⟩
        rw [dif_neg (show ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m by simp), h]
        exact List.mem_singleton_self _
      · exact Or.inl h
      · refine Or.inr ⟨⟨j, by omega⟩, ?_⟩
        rw [dif_pos j.isLt]
        exact hj
  refine ⟨L', ?_, ?_, ?_⟩
  ·
    show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    have hu' := Finset.mem_sdiff.1 hu
    by_cases huR : u ∈ D.skipR
    · obtain ⟨hc, hsub, hsub'⟩ := D.skip_comp_att_in hm hTW hωT huR
      have huT : u ∈ (D.skipDisc hm).Γ.verts \ L''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm huR,
          fun h => hu'.2 (Finset.mem_insert_of_mem h)⟩
      by_cases hsa : D.t (Fin.last m) ∈ D.Γ.att (insert (D.t (Fin.last m)) L''.S) u
      · obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          huR w hw
        have h2' : ((D.skipDisc hm).Γ.att L''.S u).card ≤ 2 :=
          hC u huT ⟨w, by rw [hc]; exact hw, D.skip_seg hm hwR hws⟩
        calc (D.Γ.att (insert (D.t (Fin.last m)) L''.S) u).card
            ≤ (insert (D.t (Fin.last m)) ((D.skipDisc hm).Γ.att L''.S u)).card :=
              Finset.card_le_card hsub
          _ ≤ ((D.skipDisc hm).Γ.att L''.S u).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by omega
      · exact le_trans (Finset.card_le_card (hsub' hsa)) (hT u huT)
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT huR)) (by simp)
  ·
    intro j
    rw [hL']
    exact dif_pos j.isLt
  ·
    intro c hc1 hCc hNC
    show D.Γ.Controls L'.S (D.seg ⟨c, by omega⟩)
    rw [hS, PGraph.controls_iff]
    intro x hx hxS
    have hxS' := Finset.mem_sdiff.1 hxS
    by_cases hxR : x ∈ D.skipR
    · obtain ⟨hcomp, -, hsub'⟩ := D.skip_comp_att_in hm hTW hωT hxR
      have hxT : x ∈ (D.skipDisc hm).Γ.verts \ L''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm hxR,
          fun h => hxS'.2 (Finset.mem_insert_of_mem h)⟩
      have hxseg : x ∈ (D.skipDisc hm).seg c :=
        D.sub_seg_lt D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t
          D.skipR_hcon (Finset.mem_insert_of_mem hxR) ⟨c, by omega⟩ hc1 hx
      have hsa : D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) L''.S) x := by
        intro hsa
        obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          hxR w hw
        exact hNC x hxT ⟨w, by rw [hcomp]; exact hw, D.skip_seg hm hwR hws⟩
          ⟨x, (D.skipDisc hm).Γ.mem_comp_self hxT, hxseg⟩
      calc (D.Γ.att (insert (D.t (Fin.last m)) L''.S) x).card
          ≤ ((D.skipDisc hm).Γ.att L''.S x).card := Finset.card_le_card (hsub' hsa)
        _ ≤ 2 := (PGraph.controls_iff _).1 hCc x hxseg hxT
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT hxR)) (by simp)
end PDisc
end GNW
end

-- === MOD 129: GNW.DiscCor3Main ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
open C3
public def Cor3S (V : Type*) (K : ℕ) : Prop :=
  ∀ (s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K) (D : PDisc V (2 * K)), D.NoFree →
    ∀ (Lp : D.Linkage (Pairing.direct K)) (Lf : D.Linkage (sfold K s e hs hse heK)),
      (∀ j : Fin (2 * K), ¬ InBlock K 0 s e j → Lp.path j = Lf.path j) →
      ∃ L : D.Linkage (sfold K s e hs hse heK), L.IsTutte ∧
        L.Ctrl ⟨2 * K - 1, by omega⟩ ∧ L.Ctrl ⟨K - 1, by omega⟩ ∧
        NoCommon L ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩
lemma noCommon_comm {n : ℕ} {D : PDisc V n} {P : Pairing n} {L : D.Linkage P} {a b : Fin n}
    (h : NoCommon L a b) : NoCommon L b a :=
  fun u hu h1 h2 => h u hu h2 h1
theorem cor3S_full (K : ℕ) (hK : 2 ≤ K) (D : PDisc V (2 * K))
    (Lp : D.Linkage (Pairing.direct K)) (Lf : D.Linkage (sfold K 1 K le_rfl (by omega) le_rfl)) :
    ∃ L : D.Linkage (sfold K 1 K le_rfl (by omega) le_rfl), L.IsTutte ∧
      L.Ctrl ⟨2 * K - 1, by omega⟩ ∧ L.Ctrl ⟨K - 1, by omega⟩ ∧
      NoCommon L ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  let Lf' : D.Linkage (Pairing.fold (j + 2) (by omega)) :=
    Lf.congrP (fun i => (sfold_full_π (j + 2) hK i).symm)
  obtain ⟨L, hT, hC1, hC2⟩ := lemma2_aux j D Lp Lf'
  have hNC : NoCommon L ⟨2 * (j + 2) - 1, by omega⟩ ⟨j + 2 - 1, by omega⟩ :=
    noCommon (by omega) D Lp L hT
  have h' : ∀ i, (sfold (j + 2) 1 (j + 2) le_rfl (by omega) le_rfl).π i =
      (Pairing.fold (j + 2) (by omega)).π i := fun i => sfold_full_π (j + 2) hK i
  refine ⟨L.congrP h', (L.congrP_isTutte h').2 hT, (L.congrP_ctrl h' _).2 hC1,
    (L.congrP_ctrl h' _).2 hC2, (L.congrP_noCommon h' _ _).2 hNC⟩
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
open C3
lemma c3_rot_val {n : ℕ} (k : Fin n) (i : Fin n) :
    (((finRotate n ^ (k : ℕ)) i : Fin n) : ℕ) = ((i : ℕ) + k) % n :=
  Pairing.val_rot _ i
lemma c3_rot_symm_eq {n : ℕ} (k : Fin n) {x y : Fin n} (h : ((y : ℕ) + k) % n = x) :
    (finRotate n ^ (k : ℕ)).symm x = y := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [c3_rot_val]; exact h.symm
theorem cor3S_outer (K' : ℕ) (ih : Cor3S V K') (s e : ℕ) (hs : 2 ≤ s) (hse : s < e)
    (heK : e ≤ K' + 1) (D : PDisc V (2 * (K' + 1))) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.direct (K' + 1)))
    (Lf : D.Linkage (sfold (K' + 1) s e (by omega) hse heK))
    (hsame : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (sfold (K' + 1) s e (by omega) hse heK), L.IsTutte ∧
      L.Ctrl ⟨2 * (K' + 1) - 1, by omega⟩ ∧ L.Ctrl ⟨K' + 1 - 1, by omega⟩ ∧
      NoCommon L ⟨2 * (K' + 1) - 1, by omega⟩ ⟨K' + 1 - 1, by omega⟩ := by
  have hK' : 2 ≤ K' := by omega
  have hm : 1 ≤ 2 * K' := by omega
  set r : Fin (2 * (K' + 1)) := ⟨1, by omega⟩ with hr
  set ρ := finRotate (2 * (K' + 1)) ^ ((r : Fin (2 * (K' + 1))) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * (K' + 1)), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + 1) % (2 * (K' + 1)) :=
    fun i => c3_rot_val r i
  let Dr : PDisc V (2 * K' + 2) := D.rotate r
  have hfr : Dr.NoFree := noFree_rotate D r hfree
  let Pp : Pairing (2 * K') := Pairing.direct K'
  let Pf : Pairing (2 * K') := sfold K' (s - 1) (e - 1) (by omega) (by omega) (by omega)
  have hPp : ∀ i, Pp.extendLast.π i = ((Pairing.direct (K' + 1)).rotate r).π i :=
    fun i => (rot1_direct_π K' (by omega) i).symm
  have hPf : ∀ i, Pf.extendLast.π i = ((sfold (K' + 1) s e (by omega) hse heK).rotate r).π i :=
    fun i => (rot1_sfold_π K' s e hs hse heK i).symm
  let Lpr : Dr.Linkage Pp.extendLast := (Lp.rotate r).congrP hPp
  let Lfr : Dr.Linkage Pf.extendLast := (Lf.rotate r).congrP hPf
  have hLpr : ∀ i, Lpr.path i = Lp.path (ρ i) := fun i => rfl
  have hLfr : ∀ i, Lfr.path i = Lf.path (ρ i) := fun i => rfl
  have hleaf : Lpr.path ⟨2 * K', by omega⟩ = Lfr.path ⟨2 * K', by omega⟩ := by
    rw [hLpr, hLfr]
    apply hsame
    have hv : ((ρ ⟨2 * K', by omega⟩ : Fin _) : ℕ) = 2 * (K' + 1) - 1 := by
      rw [hρv]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv]
    exact (outer_notInBlock (K' + 1) s e hs hse heK).1
  have hW : Dr.Γ.IsPathFT (Lpr.path ⟨2 * K', by omega⟩) (Dr.t ⟨2 * K', by omega⟩)
      (Dr.t ⟨2 * K' + 1, by omega⟩) := by
    have h := Lpr.isPath ⟨2 * K', by omega⟩
    rwa [Pairing.extendLast_m] at h
  obtain ⟨Pd, E, hO, hSide⟩ := outerPath' (m := 2 * K') hm Dr hfr hW (Lpr.avoid _)
    (Linkage.leaf_avoid_t Lpr)
  have hSide' : OuterSide Dr Pd E (Lfr.path ⟨2 * K', by omega⟩) := by rw [← hleaf]; exact hSide
  obtain ⟨P0, hP0⟩ := hO.restrictOld Lpr hSide
  obtain ⟨F0, hF0⟩ := hO.restrictOld Lfr hSide'
  have hsame0 : ∀ j : Fin (2 * K'), ¬ InBlock K' 0 (s - 1) (e - 1) j → P0.path j = F0.path j := by
    intro j hj
    rw [hP0, hF0, hLpr, hLfr]
    apply hsame
    have hv : ((ρ (Fin.castLE (by omega) j) : Fin _) : ℕ) = ((j : ℕ) + 1) % (2 * K' + 2) := by
      rw [hρv]; rfl
    rw [hv, rot1_inBlock K' s e hs hse heK j j.isLt]
    exact hj
  obtain ⟨P', hT, hC1, hC2, hNC⟩ :=
    ih (s - 1) (e - 1) (by omega) (by omega) (by omega) E.old E.noFree_old P0 F0 hsame0
  have hC1' : P'.Ctrl ⟨2 * K' - 1, by have := E.hm; omega⟩ := hC1
  obtain ⟨L, hsameL, hnew, hLT, hLC, -, -, -⟩ :=
    E.extend P' hT hC1' none (fun k0 hk0 => by simp at hk0) False False (fun h => h.elim)
      (fun h => h.elim) (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  have hdir : (Pairing.direct K').π ⟨K' - 1, by omega⟩ = ⟨K', by omega⟩ := by
    apply Fin.ext; rw [direct_val]; simp only; omega
  have hR : E.old.Γ.IsPathFT (P0.path ⟨K' - 1, by omega⟩) (E.old.t ⟨K' - 1, by omega⟩)
      (E.old.t ⟨K', by omega⟩) := by
    have h := P0.isPath ⟨K' - 1, by omega⟩
    rwa [hdir] at h
  have hsep := sep_of_noCommon E P' ⟨K' - 1, by omega⟩ (by simp only; omega) hNC
    (a := ⟨K' - 1, by omega⟩) (b := ⟨K', by omega⟩) le_rfl (by simp only [Fin.mk_lt_mk]; omega)
    hR (P0.avoid _)
  have hLB : L.Ctrl (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) :=
    E.ctrl_far P' L hsameL hnew ⟨K' - 1, by omega⟩ (by simp only; omega) hC2 hsep
  obtain ⟨L2, hpath2, -, hTut, hctrl, -⟩ := hO.lift hfr L
  have hL2T : L2.IsTutte := hTut hLT
  have hL2A : L2.Ctrl ⟨2 * K', by omega⟩ := hctrl _ hLC
  have hL2B : L2.Ctrl (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) := hctrl _ hLB
  have hL2N : NoCommon L2 ⟨2 * K', by omega⟩
      (Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K'))) := by
    have hp : Dr.Γ.IsPathFT (L2.path ⟨2 * K', by omega⟩) (Dr.t ⟨2 * K', by omega⟩)
        (Dr.t ⟨2 * K' + 1, by omega⟩) := by
      have h := L2.isPath ⟨2 * K', by omega⟩
      rwa [Pairing.extendLast_m] at h
    exact noCommon_of_path L2 ⟨2 * K', by omega⟩ (by simp only [Fin.mk_lt_mk]; omega) hp
      ⟨le_rfl, by simp only [Fin.mk_lt_mk]; omega⟩
      (Or.inr (by simp only [Fin.lt_def, Fin.coe_castLE]; omega))
  have ht : ∀ i, D.t i = Dr.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((sfold (K' + 1) s e (by omega) hse heK).π i) =
      Pf.extendLast.π (ρ.symm i) := by
    intro i
    rw [hPf, Pairing.rotate_π, Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * (K' + 1) - 1, by omega⟩ = ⟨2 * K', by omega⟩ :=
    c3_rot_symm_eq r (by
      show (2 * K' + 1) % (2 * (K' + 1)) = 2 * (K' + 1) - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have eB : ρ.symm ⟨K' + 1 - 1, by omega⟩ =
      Fin.castLE (by omega) (⟨K' - 1, by omega⟩ : Fin (2 * K')) :=
    c3_rot_symm_eq r (by
      show (K' - 1 + 1) % (2 * (K' + 1)) = K' + 1 - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  refine ⟨L2.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L2.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hL2T, ?_, ?_, ?_⟩
  · exact (L2.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hL2A)
  · exact (L2.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eB]; exact hL2B)
  · exact (L2.relabel_noCommon (D₂ := D) rfl rfl ρ.symm ht hP _ _).2
      (by rw [eA, eB]; exact hL2N)
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
open C3
theorem cor3S_inner (K' : ℕ) (ih : Cor3S V K') (e : ℕ) (hse : 1 < e) (he : e < K' + 1)
    (D : PDisc V (2 * (K' + 1))) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.direct (K' + 1)))
    (Lf : D.Linkage (sfold (K' + 1) 1 e le_rfl hse he.le))
    (hsame : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 1 e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (sfold (K' + 1) 1 e le_rfl hse he.le), L.IsTutte ∧
      L.Ctrl ⟨2 * (K' + 1) - 1, by omega⟩ ∧ L.Ctrl ⟨K' + 1 - 1, by omega⟩ ∧
      NoCommon L ⟨2 * (K' + 1) - 1, by omega⟩ ⟨K' + 1 - 1, by omega⟩ := by
  set r : Fin (2 * (K' + 1)) := ⟨(K' + 1), by omega⟩ with hr
  set ρ := finRotate (2 * (K' + 1)) ^ ((r : Fin (2 * (K' + 1))) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * (K' + 1)), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + (K' + 1)) % (2 * (K' + 1)) :=
    fun i => c3_rot_val r i
  let DK : PDisc V (2 * (K' + 1)) := D.rotate r
  have hfK : DK.NoFree := noFree_rotate D r hfree
  have hs' : 2 ≤ (K' + 1) + 1 - e := by omega
  have hPp : ∀ i, (Pairing.direct (K' + 1)).π i = ((Pairing.direct (K' + 1)).rotate r).π i :=
    fun i => (rotK_direct_π (K' + 1) (by omega) i).symm
  have hPf : ∀ i, (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)).π i =
      ((sfold (K' + 1) 1 e le_rfl hse he.le).rotate r).π i :=
    fun i => (rotK_sfold_π (K' + 1) 1 e le_rfl hse he.le i).symm
  let LpK : DK.Linkage (Pairing.direct (K' + 1)) := (Lp.rotate r).congrP hPp
  let LfK : DK.Linkage (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)) :=
    (Lf.rotate r).congrP hPf
  have hsameK : ∀ j : Fin (2 * (K' + 1)), ¬ InBlock (K' + 1) 0 ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) j →
      LpK.path j = LfK.path j := by
    intro j hj
    show Lp.path (ρ j) = Lf.path (ρ j)
    apply hsame
    rw [hρv, rotK_inBlock (K' + 1) 1 e le_rfl hse he.le j j.isLt]
    exact hj
  obtain ⟨L, hT, hC1, hC2, hNC⟩ :=
    cor3S_outer K' ih ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) hs' (by omega) (by omega) DK hfK LpK LfK hsameK
  have ht : ∀ i, D.t i = DK.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((sfold (K' + 1) 1 e le_rfl hse he.le).π i) =
      (sfold (K' + 1) ((K' + 1) + 1 - e) ((K' + 1) + 1 - 1) (by omega) (by omega) (by omega)).π (ρ.symm i) := by
    intro i
    rw [hPf, Pairing.rotate_π, Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * (K' + 1) - 1, by omega⟩ = ⟨(K' + 1) - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show ((K' + 1) - 1 + (K' + 1)) % (2 * (K' + 1)) = 2 * (K' + 1) - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have eB : ρ.symm ⟨(K' + 1) - 1, by omega⟩ = ⟨2 * (K' + 1) - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show (2 * (K' + 1) - 1 + (K' + 1)) % (2 * (K' + 1)) = (K' + 1) - 1
      rw [show 2 * (K' + 1) - 1 + (K' + 1) = ((K' + 1) - 1) + 2 * (K' + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)])
  refine ⟨L.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hT, ?_, ?_, ?_⟩
  · exact (L.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hC2)
  · exact (L.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eB]; exact hC1)
  · exact (L.relabel_noCommon (D₂ := D) rfl rfl ρ.symm ht hP _ _).2
      (by rw [eA, eB]; exact noCommon_comm hNC)
theorem cor3S_all : ∀ K, Cor3S V K := by
  intro K
  induction K with
  | zero => intro s e hs hse heK; omega
  | succ K' ih =>
    intro s e hs hse heK D hfree Lp Lf hsame
    by_cases h2 : 2 ≤ s
    · exact cor3S_outer K' ih s e h2 hse heK D hfree Lp Lf hsame
    · obtain rfl : s = 1 := by omega
      by_cases hek : e = K' + 1
      · subst hek
        exact cor3S_full (K' + 1) (by omega) D Lp Lf
      · exact cor3S_inner K' ih e hse (by omega) D hfree Lp Lf hsame
end PDisc
end GNW
namespace GNW
namespace PDisc
variable {V : Type*}
open C3
public def Cor3T (V : Type*) (K e1 : ℕ) : Prop :=
  ∀ (s e : ℕ) (he1 : e1 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (D : PDisc V (2 * K + e1)), D.NoFree →
    ∀ (Lp : D.Linkage (Pairing.strip K e1 0 he1 (Nat.zero_le 1)))
      (Lf : D.Linkage (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK)),
      (∀ j : Fin (2 * K + e1), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) →
      ∃ L : D.Linkage (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK), L.IsTutte ∧
        L.Ctrl ⟨2 * K + e1 - 1, by omega⟩
theorem cor3T_zero (K : ℕ) : Cor3T V K 0 := by
  intro s e he1 hs hse heK D hfree Lp Lf hsame
  have h' : ∀ i, (Pairing.direct K).π i = (Pairing.strip K 0 0 he1 (Nat.zero_le 1)).π i :=
    fun i => (strip00_π K i).symm
  obtain ⟨L, hT, hC1, -, -⟩ := cor3S_all K s e hs hse heK D hfree (Lp.congrP h') Lf hsame
  exact ⟨L, hT, Linkage.ctrl_cast L (by simp) hC1⟩
theorem cor3T_one (K : ℕ) : Cor3T V K 1 := by
  intro s e he1 hs hse heK D hfree Lp Lf hsame
  have hK : 2 ≤ K := by omega
  have hm : 0 < 2 * K := by omega
  set r : Fin (2 * K + 1) := ⟨K + 1, by omega⟩ with hr
  set ρ := finRotate (2 * K + 1) ^ ((r : Fin (2 * K + 1)) : ℕ) with hρ
  have hρv : ∀ i : Fin (2 * K + 1), ((ρ i : Fin _) : ℕ) = ((i : ℕ) + (K + 1)) % (2 * K + 1) :=
    fun i => c3_rot_val r i
  let DB : PDisc V (2 * K + 1) := D.rotate r
  have hfB : DB.NoFree := noFree_rotate D r hfree
  let Pp := (Pairing.strip K 1 0 le_rfl (Nat.zero_le 1)).rotate r
  let Pf := (Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).rotate r
  have h1p : Pp.π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := strip_sB K (by omega)
  have h1f : Pf.π ⟨2 * K, by omega⟩ = ⟨2 * K, by omega⟩ := sfold_sB K s e hs hse heK
  obtain ⟨Lp0, hLp0⟩ := skip_restrict hm DB Pp h1p (Lp.rotate r)
  obtain ⟨Lf0, hLf0⟩ := skip_restrict hm DB Pf h1f (Lf.rotate r)
  have hPp : ∀ i, (Pairing.direct K).π i = (Pp.dropSelf h1p).π i :=
    fun i => (strip_dropB_π K (by omega) i).symm
  have hPf : ∀ i, (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π i =
      (Pf.dropSelf h1f).π i := fun i => (sfold_dropB_π K s e hs hse heK i).symm
  have hsame' : ∀ j : Fin (2 * K), ¬ InBlock K 0 (K + 1 - e) (K + 1 - s) j →
      (Lp0.congrP hPp).path j = (Lf0.congrP hPf).path j := by
    intro j hj
    rw [Linkage.congrP_path, Linkage.congrP_path, hLp0, hLf0]
    show Lp.path (ρ ⟨j, by omega⟩) = Lf.path (ρ ⟨j, by omega⟩)
    apply hsame
    rw [hρv]
    exact fun h => hj ((rotB_inBlock K s e hs hse heK j j.isLt).1 h)
  obtain ⟨L'', hT, hC1, hC2, hNC⟩ := cor3S_all K (K + 1 - e) (K + 1 - s) (by omega) (by omega)
    (by omega) (DB.skipDisc hm) (skipDisc_noFree hm DB) (Lp0.congrP hPp) (Lf0.congrP hPf) hsame'
  have hPf' : ∀ i, (Pf.dropSelf h1f).π i =
      (sfold K (K + 1 - e) (K + 1 - s) (by omega) (by omega) (by omega)).π i :=
    fun i => (hPf i).symm
  let L3 := L''.congrP hPf'
  have hT3 : L3.IsTutte := (L''.congrP_isTutte hPf').2 hT
  have hC13 : L3.Ctrl ⟨2 * K - 1, by omega⟩ := (L''.congrP_ctrl hPf' _).2 hC1
  have hC23 : L3.Ctrl ⟨K - 1, by omega⟩ := (L''.congrP_ctrl hPf' _).2 hC2
  have hNC3 : NoCommon L3 ⟨2 * K - 1, by omega⟩ ⟨K - 1, by omega⟩ :=
    (L''.congrP_noCommon hPf' _ _).2 hNC
  obtain ⟨L4, hT4, -, hfar⟩ := skip_lift hm DB Pf h1f L3 hT3 hC13
  have hC4 : L4.Ctrl ⟨K - 1, by omega⟩ :=
    hfar ⟨K - 1, by omega⟩ (by simp only; omega) hC23 hNC3
  have ht : ∀ i, D.t i = DB.t (ρ.symm i) := by
    intro i; show D.t i = D.t (ρ (ρ.symm i)); rw [Equiv.apply_symm_apply]
  have hP : ∀ i, ρ.symm ((Pairing.stripFold K 1 0 le_rfl (Nat.zero_le 1) s e hs hse heK).π i) =
      Pf.π (ρ.symm i) := by
    intro i
    show _ = (finRotate (2 * K + 1) ^ ((r : Fin (2 * K + 1)) : ℕ)).symm _
    rw [Equiv.apply_symm_apply]
  have eA : ρ.symm ⟨2 * K + 1 - 1, by omega⟩ = ⟨K - 1, by omega⟩ :=
    c3_rot_symm_eq r (by
      show (K - 1 + (K + 1)) % (2 * K + 1) = 2 * K + 1 - 1
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  refine ⟨L4.relabel (D₂ := D) rfl rfl ρ.symm ht hP,
    (L4.relabel_isTutte (D₂ := D) rfl rfl ρ.symm ht hP).2 hT4, ?_⟩
  exact (L4.relabel_ctrl (D₂ := D) rfl rfl ρ.symm ht hP _).2 (by rw [eA]; exact hC4)
theorem cor3T_all (K e1 : ℕ) (he1 : e1 ≤ 1) : Cor3T V K e1 := by
  obtain rfl | rfl : e1 = 0 ∨ e1 = 1 := by omega
  · exact cor3T_zero K
  · exact cor3T_one K
theorem cor3_noFree {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2)) (hfree : D.NoFree)
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte := by
  obtain rfl | rfl : e2 = 0 ∨ e2 = 1 := by omega
  · obtain ⟨L, hT, -⟩ := cor3T_all K e1 he1 s e he1 hs hse heK D hfree Lp Lf hsame
    exact ⟨L, hT⟩
  · have hm : 0 < 2 * K + e1 := by omega
    have h1p := strip_sT K e1 he1
    have h1f := sfold_sT K e1 s e he1 hs hse heK
    obtain ⟨Lp0, hLp0⟩ := skip_restrict hm D _ h1p Lp
    obtain ⟨Lf0, hLf0⟩ := skip_restrict hm D _ h1f Lf
    have hPp : ∀ i, (Pairing.strip K e1 0 he1 (Nat.zero_le 1)).π i =
        ((Pairing.strip K e1 1 he1 le_rfl).dropSelf h1p).π i :=
      fun i => (strip_dropT_π K e1 he1 i).symm
    have hPf : ∀ i, (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π i =
        ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf h1f).π i :=
      fun i => (sfold_dropT_π K e1 s e he1 hs hse heK i).symm
    have hsame' : ∀ j : Fin (2 * K + e1), ¬ InBlock K e1 s e j →
        (Lp0.congrP hPp).path j = (Lf0.congrP hPf).path j := by
      intro j hj
      rw [Linkage.congrP_path, Linkage.congrP_path, hLp0, hLf0]
      exact hsame _ hj
    obtain ⟨L'', hT, hC⟩ := cor3T_all K e1 he1 s e he1 hs hse heK (D.skipDisc hm)
      (skipDisc_noFree hm D) (Lp0.congrP hPp) (Lf0.congrP hPf) hsame'
    have hPf' : ∀ i, ((Pairing.stripFold K e1 1 he1 le_rfl s e hs hse heK).dropSelf h1f).π i =
        (Pairing.stripFold K e1 0 he1 (Nat.zero_le 1) s e hs hse heK).π i := fun i => (hPf i).symm
    obtain ⟨L, hLT, -, -⟩ := skip_lift hm D _ h1f (L''.congrP hPf')
      ((L''.congrP_isTutte hPf').2 hT) ((L''.congrP_ctrl hPf' _).2 hC)
    exact ⟨L, hLT⟩
theorem cor3_main {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2))
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte := by
  obtain ⟨D', hfree', -, -, -, hdown, hup⟩ := reduceFree (by omega) D
  obtain ⟨Lp', hLp'⟩ := hdown Lp
  obtain ⟨Lf', hLf'⟩ := hdown Lf
  obtain ⟨L', hT'⟩ := cor3_noFree he1 he2 hs hse heK D' hfree' Lp' Lf' (fun j hj => by
    rw [hLp', hLf']; exact hsame j hj)
  obtain ⟨L, -, hT, -⟩ := hup L'
  exact ⟨L, hT hT'⟩
end PDisc
end GNW
end

-- === MOD 130: GNW.DiscLemma2 ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
theorem lemma2 {k : ℕ} (hk : 2 ≤ k) (D : PDisc V (2 * k)) (Ld : D.Linkage (Pairing.direct k))
    (Lf : D.Linkage (Pairing.fold k hk)) :
    ∃ L : D.Linkage (Pairing.fold k hk), L.IsTutte ∧ L.Ctrl ⟨2 * k - 1, by omega⟩ ∧
      L.Ctrl ⟨k - 1, by omega⟩ ∧
      ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨2 * k - 1, by omega⟩) →
        (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨k - 1, by omega⟩) → False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨L, hT, hC1, hC2⟩ := lemma2_aux j D Ld Lf
  exact ⟨L, hT, hC1, hC2, noCommon (by omega) D Ld L hT⟩
theorem cor3 {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2))
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte :=
  cor3_main he1 he2 hs hse heK D Lp Lf hsame
end PDisc
end GNW
end

-- === MOD 131: GNW.DiscBridgeList ===
section
open Classical
namespace GNW
namespace PathList
variable {V : Type*}
public noncomputable def nbr (l : List V) (v : V) : Finset V := l.toFinset.filter fun w => UsesEdge l v w
theorem mem_nbr {l : List V} {v w : V} : w ∈ nbr l v ↔ UsesEdge l v w := by
  unfold nbr
  rw [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_right, h⟩⟩
theorem usesEdge_rel {R : V → V → Prop} {l : List V} (hl : l.IsChain R) {v w : V}
    (h : UsesEdge l v w) : R v w ∨ R w v := by
  rcases h with h | h
  · exact Or.inl (List.isChain_pair.1 (hl.subseg h))
  · exact Or.inr (List.isChain_pair.1 (hl.subseg h))
theorem not_usesEdge_singleton {a v w : V} : ¬ UsesEdge [a] v w := by
  rintro (h | h) <;> simpa using h.length_le
theorem infix_pair_cons_cons {a b x y : V} {l : List V} :
    [x, y] <:+: a :: b :: l ↔ (x = a ∧ y = b) ∨ [x, y] <:+: b :: l := by
  rw [List.infix_cons_iff]
  simp [List.cons_prefix_cons]
theorem usesEdge_cons_cons {a b v w : V} {l : List V} :
    UsesEdge (a :: b :: l) v w ↔ (v = a ∧ w = b) ∨ (v = b ∧ w = a) ∨ UsesEdge (b :: l) v w := by
  unfold UsesEdge
  rw [infix_pair_cons_cons, infix_pair_cons_cons]
  tauto
theorem card_nbr : ∀ {l : List V}, l.Nodup → ∀ {v : V}, v ∈ l →
    (nbr l v).card =
      (if l.head? = some v then 0 else 1) + (if l.getLast? = some v then 0 else 1)
  | [], _, v, hv => by simp at hv
  | [a], _, v, hv => by
    rw [List.mem_singleton] at hv
    subst hv
    have : nbr [v] v = ∅ := by
      ext w
      rw [mem_nbr]
      simp only [Finset.notMem_empty, iff_false]
      exact not_usesEdge_singleton
    simp [this]
  | a :: b :: l, hnd, v, hv => by
    have ha : a ∉ b :: l := (List.nodup_cons.1 hnd).1
    have hnd' : (b :: l).Nodup := (List.nodup_cons.1 hnd).2
    have hlast : (a :: b :: l).getLast? = (b :: l).getLast? := List.getLast?_cons_cons
    by_cases hva : v = a
    · subst hva
      have : nbr (v :: b :: l) v = {b} := by
        ext w
        rw [mem_nbr, Finset.mem_singleton, usesEdge_cons_cons]
        constructor
        · rintro (⟨-, h⟩ | ⟨h1, -⟩ | h)
          · exact h
          · exact absurd (h1 ▸ (by simp : b ∈ b :: l)) ha
          · exact absurd h.mem_left ha
        · rintro rfl
          exact Or.inl ⟨rfl, rfl⟩
      rw [this, Finset.card_singleton, hlast]
      have hl2 : (b :: l).getLast? ≠ some v := fun h => ha (List.mem_of_getLast? h)
      simp [hl2]
    · have hv' : v ∈ b :: l := (List.mem_cons.1 hv).resolve_left hva
      have ih := card_nbr hnd' hv'
      have hav : ¬ (a :: b :: l).head? = some v := by
        simp only [List.head?_cons, Option.some.injEq]
        exact Ne.symm hva
      by_cases hvb : v = b
      · subst hvb
        have : nbr (a :: v :: l) v = insert a (nbr (v :: l) v) := by
          ext w
          rw [Finset.mem_insert, mem_nbr, mem_nbr, usesEdge_cons_cons]
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩ | h)
            · exact absurd h hva
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inr (Or.inl ⟨rfl, h⟩)
            · exact Or.inr (Or.inr h)
        have han : a ∉ nbr (v :: l) v := fun h => ha (mem_nbr.1 h).mem_right
        rw [this, Finset.card_insert_of_notMem han, ih, hlast, if_neg hav]
        simp only [List.head?_cons, if_true]
        omega
      · have : nbr (a :: b :: l) v = nbr (b :: l) v := by
          ext w
          rw [mem_nbr, mem_nbr, usesEdge_cons_cons]
          constructor
          · rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
            · exact absurd h hva
            · exact absurd h hvb
            · exact h
          · intro h
            exact Or.inr (Or.inr h)
        have hbv : ¬ (b :: l).head? = some v := by
          simp only [List.head?_cons, Option.some.injEq]
          exact Ne.symm hvb
        rw [this, ih, hlast, if_neg hav, if_neg hbv]
theorem eq_singleton {l : List V} (hl : l.Nodup) {x : V} (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l = [x] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h1
  cases t with
  | nil => rfl
  | cons b t =>
    exfalso
    rw [List.getLast?_cons_cons] at h2
    exact (List.nodup_cons.1 hl).1 (List.mem_of_getLast? h2)
theorem reach_of_mem {R : V → V → Prop} : ∀ {l : List V}, l.IsChain R → ∀ {x y : V},
    l.head? = some x → y ∈ l → Relation.ReflTransGen R x y
  | [], _, _, _, hx, _ => by simp at hx
  | [a], _, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    rw [List.mem_singleton] at hy
    subst hx hy
    exact Relation.ReflTransGen.refl
  | a :: b :: l, hl, x, y, hx, hy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.isChain_cons_cons] at hl
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hl.1 (reach_of_mem hl.2 rfl hy)
theorem mem_of_closed {R : V → V → Prop} (hR : ∀ {a b}, R a b → R b a) {A : Set V}
    (hA : ∀ {a b}, a ∈ A → R a b → b ∈ A) : ∀ {l : List V}, l.IsChain R → ∀ {x : V},
    x ∈ l → x ∈ A → ∀ y ∈ l, y ∈ A
  | [], _, _, hx, _, _, _ => by simp at hx
  | [a], _, x, hx, hxA, y, hy => by
    rw [List.mem_singleton] at hx hy
    rw [hy, ← hx]
    exact hxA
  | a :: b :: l, hl, x, hx, hxA, y, hy => by
    rw [List.isChain_cons_cons] at hl
    have hb : b ∈ A := by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hA hxA hl.1
      · exact mem_of_closed hR hA hl.2 hx hxA b (by simp)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hA hb (hR hl.1)
    · exact mem_of_closed hR hA hl.2 (by simp) hb y hy
end PathList
end GNW
end

-- === MOD 132: GNW.DiscBridgeBase ===
section
open Classical
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public structure Compat (K : Disc M) (PD : PDisc M.Vertex K.n) : Prop where
  adj : ∀ v w, PD.Γ.adj v w ↔ M.Adj v w
  mem : ∀ v, v ∈ PD.Γ.verts
  ω_eq : PD.ω = K.ω
  t_eq : ∀ i, PD.t i = K.t i
namespace Bridge
variable (K : Disc M)
omit [Fintype D] [DecidableEq D] in
theorem head_α (d : D) : M.head (M.α d) = M.vert d := by
  simp [CMap.head]
omit [Fintype D] [DecidableEq D] in
theorem vert_α (d : D) : M.vert (M.α d) = M.head d := rfl
omit [Fintype D] [DecidableEq D] in
theorem vert_σ_pow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vert_σ, ih]
theorem vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by
  simp [Disc.tDart, Disc.ω, vert_σ_pow]
theorem t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (vert_tDart K i)
theorem t_inj : Function.Injective K.t := fun i j h => K.term_inj i j h
omit [Fintype D] [DecidableEq D] in
theorem freach_symm {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, head_α d⟩ ih
include K in
theorem card_darts_to {v : M.Vertex} (W : Finset M.Vertex) (hW : ∀ w ∈ W, M.Adj v w) :
    (Finset.univ.filter fun d => M.vert d = v ∧ M.head d ∈ W).card = W.card := by
  refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
  · intro d hd
    exact (Finset.mem_filter.1 hd).2.2
  · intro d₁ h₁ d₂ h₂ h
    rw [Finset.mem_filter] at h₁ h₂
    exact K.noMulti _ _ (h₁.2.1.trans h₂.2.1.symm) h
  · intro w hw
    obtain ⟨d, hd, hdw⟩ := hW w hw
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hdw ▸ hw⟩, hdw⟩
end Bridge
end Disc
end GNW
end

-- === MOD 133: GNW.DiscBridgeA ===
section
open Classical
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace Bridge
variable (M) in
public def RelOf (C : Finset D) (v w : M.Vertex) : Prop := ∃ d ∈ C, M.vert d = v ∧ M.head d = w
omit [Fintype D] [DecidableEq D] in
theorem relOf_mono {C C' : Finset D} (h : C ⊆ C') {v w : M.Vertex} (hr : RelOf M C v w) :
    RelOf M C' v w := by
  obtain ⟨d, hd, h1, h2⟩ := hr
  exact ⟨d, h hd, h1, h2⟩
omit [Fintype D] [DecidableEq D] in
theorem relOf_symm {C : Finset D} (hC : ∀ d ∈ C, M.α d ∈ C) {v w : M.Vertex}
    (hr : RelOf M C v w) : RelOf M C w v := by
  obtain ⟨d, hd, h1, h2⟩ := hr
  exact ⟨M.α d, hC d hd, by rw [vert_α, h2], by rw [head_α, h1]⟩
variable (M) in
public def PathIn (C : Finset D) (l : List M.Vertex) (x y : M.Vertex) : Prop :=
  l.IsChain (RelOf M C) ∧ l.Nodup ∧ l.head? = some x ∧ l.getLast? = some y
omit [Fintype D] [DecidableEq D] in
theorem PathIn.reverse {C : Finset D} (hC : ∀ d ∈ C, M.α d ∈ C) {l : List M.Vertex}
    {x y : M.Vertex} (h : PathIn M C l x y) : PathIn M C l.reverse y x :=
  ⟨List.isChain_reverse.2 (h.1.imp fun _ _ hab => relOf_symm hC hab), List.nodup_reverse.2 h.2.1,
    by rw [List.head?_reverse, h.2.2.2], by rw [List.getLast?_reverse, h.2.2.1]⟩
omit [Fintype D] [DecidableEq D] in
theorem exists_pathIn {C : Finset D} {x y : M.Vertex}
    (h : Relation.ReflTransGen (RelOf M C) x y) : ∃ l, PathIn M C l x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[y], List.isChain_singleton _, List.nodup_singleton _, rfl, rfl⟩
  | @head a c hac _ ih =>
    obtain ⟨l, hc, hnd, hh, hl⟩ := ih
    by_cases hal : a ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
      refine ⟨a :: l₂, hc.subseg (List.suffix_append _ _).isInfix,
        hnd.sublist (List.suffix_append _ _).sublist, rfl, ?_⟩
      rw [← hl, List.getLast?_append]
      cases h' : (a :: l₂).getLast? with
      | none => simp at h'
      | some z => rfl
    · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
      refine ⟨a :: c :: t, List.isChain_cons_cons.2 ⟨hac, hc⟩, List.nodup_cons.2 ⟨hal, hnd⟩, rfl, ?_⟩
      rw [List.getLast?_cons_cons]
      exact hl
theorem mem_cases {α : Type*} {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R → ∀ {x : α},
    x ∈ l → l.head? = some x ∨ ∃ a, R a x
  | [], _, _, hx => by simp at hx
  | [a], _, x, hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact Or.inl rfl
  | a :: b :: l, hl, x, hx => by
    rw [List.isChain_cons_cons] at hl
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl rfl
    · rcases mem_cases hl.2 hx with h | h
      · simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact Or.inr ⟨a, hl.1⟩
      · exact Or.inr h
public noncomputable def compDarts (K : Disc M) (F : Finset D) (i : Fin K.n) : Finset D :=
  F.filter fun d => M.FReach F (K.t i) (M.vert d)
variable {K : Disc M} {F : Finset D}
theorem compDarts_sub {i : Fin K.n} : compDarts K F i ⊆ F := Finset.filter_subset _ _
theorem compDarts_α (hF : ∀ d ∈ F, M.α d ∈ F) {i : Fin K.n} :
    ∀ d ∈ compDarts K F i, M.α d ∈ compDarts K F i := by
  intro d hd
  rw [compDarts, Finset.mem_filter] at hd ⊢
  exact ⟨hF d hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩
theorem reach_compDarts {i : Fin K.n} {y : M.Vertex} (h : M.FReach F (K.t i) y) :
    Relation.ReflTransGen (RelOf M (compDarts K F i)) (K.t i) y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    obtain ⟨d, hd, h1, h2⟩ := hbc
    refine ih.tail ⟨d, Finset.mem_filter.2 ⟨hd, ?_⟩, h1, h2⟩
    rw [h1]
    exact hb
theorem compDarts_π {P : Pairing K.n} (hF : K.IsLinkage P F) (i : Fin K.n) :
    compDarts K F (P.π i) = compDarts K F i := by
  ext d
  simp only [compDarts, Finset.mem_filter]
  have h1 := hF.conn i
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨hd, h1.trans h⟩
  · rintro ⟨hd, h⟩
    exact ⟨hd, (freach_symm hF.α_mem h1).trans h⟩
variable (M) in
public noncomputable def pathOf (C : Finset D) (x y : M.Vertex) : List M.Vertex :=
  if h : ∃ l, PathIn M C l x y then h.choose else [x]
omit [Fintype D] [DecidableEq D] in
theorem pathOf_spec {C : Finset D} {x y : M.Vertex} (h : ∃ l, PathIn M C l x y) :
    PathIn M C (pathOf M C x y) x y := by
  unfold pathOf
  rw [dif_pos h]
  exact h.choose_spec
variable (K) in
public noncomputable def lpath (P : Pairing K.n) (F : Finset D) (i : Fin K.n) : List M.Vertex :=
  if i ≤ P.π i then pathOf M (compDarts K F i) (K.t i) (K.t (P.π i))
  else (pathOf M (compDarts K F i) (K.t (P.π i)) (K.t i)).reverse
variable {P : Pairing K.n}
theorem lpath_spec (hF : K.IsLinkage P F) (i : Fin K.n) :
    PathIn M (compDarts K F i) (lpath K P F i) (K.t i) (K.t (P.π i)) := by
  have hα := compDarts_α (K := K) (i := i) hF.α_mem
  have hex : ∃ l, PathIn M (compDarts K F i) l (K.t i) (K.t (P.π i)) :=
    exists_pathIn (reach_compDarts (hF.conn i))
  unfold lpath
  split_ifs with h
  · exact pathOf_spec hex
  · obtain ⟨l, hl⟩ := hex
    exact (pathOf_spec ⟨l.reverse, hl.reverse hα⟩).reverse hα
theorem lpath_chainF (hF : K.IsLinkage P F) (i : Fin K.n) :
    (lpath K P F i).IsChain (RelOf M F) :=
  (lpath_spec hF i).1.imp fun _ _ h => relOf_mono compDarts_sub h
theorem lpath_symm (hF : K.IsLinkage P F) (i : Fin K.n) :
    lpath K P F (P.π i) = (lpath K P F i).reverse := by
  have hπ := compDarts_π hF i
  have hinv := P.invol i
  rcases lt_trichotomy i (P.π i) with h | h | h
  · have h1 : ¬ P.π i ≤ P.π (P.π i) := by rw [hinv]; exact not_le.2 h
    have h2 : i ≤ P.π i := h.le
    unfold lpath
    rw [if_neg h1, if_pos h2, hπ, hinv]
  · have hs := lpath_spec hF i
    rw [← h] at hs ⊢
    rw [PathList.eq_singleton hs.2.1 hs.2.2.1 hs.2.2.2]
    rfl
  · have h1 : P.π i ≤ P.π (P.π i) := by rw [hinv]; exact h.le
    have h2 : ¬ i ≤ P.π i := not_le.2 h
    unfold lpath
    rw [if_pos h1, if_neg h2, hπ, hinv, List.reverse_reverse]
theorem lpath_avoid (hF : K.IsLinkage P F) (i : Fin K.n) : K.ω ∉ lpath K P F i := by
  intro hω
  obtain ⟨hc, -, hh, -⟩ := lpath_spec hF i
  rcases mem_cases hc hω with h | ⟨a, d, hd, -, h2⟩
  · rw [hh] at h
    exact t_ne_ω K i (Option.some.inj h)
  · exact hF.avoid (M.α d) (hF.α_mem d (compDarts_sub hd)) h2
omit [Fintype D] [DecidableEq D] in
theorem relF_of_nbr (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex} (hl : l.IsChain (RelOf M F))
    {x w : M.Vertex} (hw : w ∈ PathList.nbr l x) : RelOf M F x w := by
  rcases PathList.usesEdge_rel hl (PathList.mem_nbr.1 hw) with h | h
  · exact h
  · exact relOf_symm hFα h
theorem darts_nbr_sub (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) (x : M.Vertex) :
    (Finset.univ.filter fun d => M.vert d = x ∧ M.head d ∈ PathList.nbr l x) ⊆
      F.filter (fun d => M.vert d = x) := by
  intro d hd
  rw [Finset.mem_filter] at hd
  obtain ⟨d', hd', h1, h2⟩ := relF_of_nbr hFα hl hd.2.2
  have : d = d' := K.noMulti d d' (hd.2.1.trans h1.symm) h2.symm
  subst this
  exact Finset.mem_filter.2 ⟨hd', hd.2.1⟩
theorem card_nbr_le_deg (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) (x : M.Vertex) :
    (PathList.nbr l x).card ≤ M.degIn F x := by
  rw [← card_darts_to K (PathList.nbr l x) (fun w hw => by
    obtain ⟨d, -, h1, h2⟩ := relF_of_nbr hFα hl hw
    exact ⟨d, h1, h2⟩)]
  exact Finset.card_le_card (darts_nbr_sub K hFα hl x)
theorem head_mem_nbr (K : Disc M) (hFα : ∀ d ∈ F, M.α d ∈ F) {l : List M.Vertex}
    (hl : l.IsChain (RelOf M F)) {x : M.Vertex} (hle : M.degIn F x ≤ (PathList.nbr l x).card)
    {d : D} (hd : d ∈ F) (hdx : M.vert d = x) : M.head d ∈ PathList.nbr l x := by
  have hsub := darts_nbr_sub K hFα hl x
  have hcard := card_darts_to K (PathList.nbr l x) (fun w hw => by
    obtain ⟨d, -, h1, h2⟩ := relF_of_nbr hFα hl hw
    exact ⟨d, h1, h2⟩)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hle)
  have hmem : d ∈ F.filter (fun d => M.vert d = x) := Finset.mem_filter.2 ⟨hd, hdx⟩
  rw [← heq] at hmem
  exact (Finset.mem_filter.1 hmem).2.2
theorem deg_le_card_nbr (hF : K.IsLinkage P F) (i : Fin K.n) {x : M.Vertex}
    (hx : x ∈ lpath K P F i) : M.degIn F x ≤ (PathList.nbr (lpath K P F i) x).card := by
  obtain ⟨-, hnd, hh, hl⟩ := lpath_spec hF i
  rw [PathList.card_nbr hnd hx, hh, hl]
  by_cases h1 : K.t i = x
  · subst h1
    rw [hF.deg_t i]
    by_cases hπ : P.π i = i
    · simp [hπ]
    · have : K.t (P.π i) ≠ K.t i := fun h => hπ (t_inj K h)
      simp [hπ, this]
  · by_cases h2 : K.t (P.π i) = x
    · subst h2
      rw [hF.deg_t (P.π i), P.invol i]
      have : ¬ i = P.π i := fun h => h1 (by rw [← h])
      simp [this, h1]
    · simp only [Option.some.injEq, h1, h2, if_false]
      exact hF.deg_le x
theorem lpath_closed (hF : K.IsLinkage P F) (i : Fin K.n) {x : M.Vertex}
    (hx : x ∈ lpath K P F i) {d : D} (hd : d ∈ F) (hdx : M.vert d = x) :
    M.head d ∈ lpath K P F i :=
  (PathList.mem_nbr.1 (head_mem_nbr K hF.α_mem (lpath_chainF hF i) (deg_le_card_nbr hF i hx) hd
    hdx)).mem_right
theorem lpath_disj (hF : K.IsLinkage P F) (i j : Fin K.n) (hji : j ≠ i) (hjπ : j ≠ P.π i) :
    List.Disjoint (lpath K P F i) (lpath K P F j) := by
  intro x hxi hxj
  have hA : ∀ {a b : M.Vertex}, a ∈ {z | z ∈ lpath K P F i} → RelOf M F a b →
      b ∈ {z | z ∈ lpath K P F i} := by
    intro a b ha hab
    obtain ⟨d, hd, h1, h2⟩ := hab
    rw [← h2]
    exact lpath_closed hF i ha hd h1
  have hall := PathList.mem_of_closed (relOf_symm hF.α_mem) hA (lpath_chainF hF j) hxj hxi
  have hsj := lpath_spec hF j
  have htj : K.t j ∈ lpath K P F i :=
    hall _ (List.mem_of_mem_head? (by rw [hsj.2.2.1]; rfl))
  have hsi := lpath_spec hF i
  have hle := card_nbr_le_deg K hF.α_mem (lpath_chainF hF i) (K.t j)
  rw [hF.deg_t j, PathList.card_nbr hsi.2.1 htj, hsi.2.2.1, hsi.2.2.2] at hle
  have h1 : K.t i ≠ K.t j := fun h => hji (t_inj K h).symm
  have h2 : K.t (P.π i) ≠ K.t j := fun h => hjπ (t_inj K h).symm
  simp only [Option.some.injEq, h1, h2, if_false] at hle
  split_ifs at hle <;> omega
theorem lpath_congr {P P' : Pairing K.n} {F F' : Finset D} {i : Fin K.n}
    (hπ : P.π i = P'.π i)
    (hC : ∀ d, (d ∈ F ∧ M.FReach F (K.t i) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t i) (M.vert d))) :
    lpath K P F i = lpath K P' F' i := by
  have : compDarts K F i = compDarts K F' i := by
    ext d
    simp only [compDarts, Finset.mem_filter]
    exact hC d
  unfold lpath
  rw [hπ, this]
end Bridge
variable {K : Disc M} {PD : PDisc M.Vertex K.n}
public noncomputable def linkageOf (hc : K.Compat PD) {P : Pairing K.n} {F : Finset D}
    (hF : K.IsLinkage P F) : PD.Linkage P where
  path := Bridge.lpath K P F
  isPath i := by
    obtain ⟨hch, hnd, hh, hl⟩ := Bridge.lpath_spec hF i
    simp only [hc.t_eq]
    refine ⟨⟨?_, hch.imp fun a b h => ?_, hnd, fun x _ => hc.mem x⟩, hh, hl⟩
    · intro h
      rw [h] at hh
      simp at hh
    · obtain ⟨d, -, h1, h2⟩ := h
      exact (hc.adj a b).2 ⟨d, h1, h2⟩
  symm i := Bridge.lpath_symm hF i
  avoid i := by
    rw [hc.ω_eq]
    exact Bridge.lpath_avoid hF i
  disj i j h1 h2 := Bridge.lpath_disj hF i j h1 h2
theorem linkageOf_path (hc : K.Compat PD) {P : Pairing K.n} {F : Finset D}
    (hF : K.IsLinkage P F) (i : Fin K.n) : (linkageOf hc hF).path i = Bridge.lpath K P F i := rfl
end Disc
end GNW
end

-- === MOD 134: GNW.DiscBridgeB ===
section
open Classical
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public noncomputable def edgesOf {n : ℕ} {PD : PDisc M.Vertex n} {P : Pairing n} (L : PD.Linkage P) :
    Finset D :=
  Finset.univ.filter fun d => ∃ i, UsesEdge (L.path i) (M.vert d) (M.head d)
variable {K : Disc M} {PD : PDisc M.Vertex K.n}
namespace BridgeB
theorem mem_edgesOf {P : Pairing K.n} (L : PD.Linkage P) (d : D) :
    d ∈ edgesOf L ↔ ∃ i, UsesEdge (L.path i) (M.vert d) (M.head d) := by
  unfold edgesOf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
theorem usesEdge_of_mem {P : Pairing K.n} (L : PD.Linkage P) {i j : Fin K.n} {v w : M.Vertex}
    (hv : v ∈ L.path i) (h : UsesEdge (L.path j) v w) : UsesEdge (L.path i) v w := by
  by_cases hji : j = i
  · rwa [hji] at h
  by_cases hjπ : j = P.π i
  · rw [hjπ, L.symm] at h
    exact usesEdge_reverse.1 h
  · exact absurd h.mem_left (fun hvj => L.disj i j hji hjπ hv hvj)
theorem head?_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).head? = some (K.t i) := by
  rw [(L.isPath i).2.1, hc.t_eq]
theorem getLast?_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).getLast? = some (K.t (P.π i)) := by
  rw [(L.isPath i).2.2, hc.t_eq]
theorem t_mem_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    K.t i ∈ L.path i := by
  have h := (L.isPath i).first_mem
  rwa [hc.t_eq] at h
theorem t_π_mem_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    K.t (P.π i) ∈ L.path i := by
  have h := (L.isPath i).last_mem
  rwa [hc.t_eq] at h
theorem degIn_of_mem (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) {i : Fin K.n}
    {v : M.Vertex} (hv : v ∈ L.path i) :
    M.degIn (edgesOf L) v = (PathList.nbr (L.path i) v).card := by
  have hW : ∀ w ∈ PathList.nbr (L.path i) v, M.Adj v w := fun w hw =>
    (hc.adj v w).1 ((L.isPath i).1.adj_of_usesEdge (PathList.mem_nbr.1 hw))
  rw [← Bridge.card_darts_to K _ hW]
  unfold CMap.degIn
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edgesOf, PathList.mem_nbr]
  constructor
  · rintro ⟨⟨j, hj⟩, hdv⟩
    rw [hdv] at hj
    exact ⟨hdv, usesEdge_of_mem L hv hj⟩
  · rintro ⟨hdv, hw⟩
    rw [← hdv] at hw
    exact ⟨⟨i, hw⟩, hdv⟩
theorem degIn_of_not_mem {P : Pairing K.n} (L : PD.Linkage P) {v : M.Vertex}
    (hv : ∀ i, v ∉ L.path i) : M.degIn (edgesOf L) v = 0 := by
  unfold CMap.degIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd hdv
  obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
  exact hv i (hdv ▸ hi.mem_left)
theorem isChain_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n) :
    (L.path i).IsChain (fun a b => ∃ d ∈ edgesOf L, M.vert d = a ∧ M.head d = b) :=
  (List.isChain_isInfix (L.path i)).imp fun a b hab => by
    obtain ⟨d, hda, hdb⟩ := (hc.adj a b).1 ((L.isPath i).1.adj_of_usesEdge (Or.inl hab))
    exact ⟨d, (mem_edgesOf L d).2 ⟨i, by rw [hda, hdb]; exact Or.inl hab⟩, hda, hdb⟩
theorem freach_path (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (i : Fin K.n)
    {y : M.Vertex} (hy : y ∈ L.path i) : M.FReach (edgesOf L) (K.t i) y :=
  PathList.reach_of_mem (isChain_path hc L i) (head?_path hc L i) hy
theorem α_mem {P : Pairing K.n} (L : PD.Linkage P) : ∀ d ∈ edgesOf L, M.α d ∈ edgesOf L := by
  intro d hd
  obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
  exact (mem_edgesOf L _).2 ⟨i, by rw [Bridge.vert_α, Bridge.head_α]; exact hi.symm⟩
theorem mem_sdiff_cl {V : Type*} {s t : Finset V} {a : V} : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t :=
  Finset.mem_sdiff
theorem mem_insert_cl {V : Type*} {s : Finset V} {a b : V} : a ∈ insert b s ↔ a = b ∨ a ∈ s :=
  Finset.mem_insert
theorem mem_sel_iff {P : Pairing K.n} (L : PD.Linkage P) (v : M.Vertex) :
    v ∈ L.sel ↔ ∃ i, v ∈ L.path i := by
  unfold PDisc.Linkage.sel
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
end BridgeB
open BridgeB in
theorem isLinkage_edgesOf (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) :
    K.IsLinkage P (edgesOf L) where
  α_mem := α_mem L
  avoid := by
    intro d hd hω
    obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
    apply L.avoid i
    rw [hc.ω_eq, ← hω]
    exact hi.mem_left
  deg_le := by
    intro v
    by_cases hv : ∃ i, v ∈ L.path i
    · obtain ⟨i, hi⟩ := hv
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi]
      split_ifs <;> omega
    · push_neg at hv
      rw [degIn_of_not_mem L hv]
      omega
  deg_t := by
    intro i
    rw [degIn_of_mem hc L (t_mem_path hc L i),
      PathList.card_nbr (L.isPath i).1.nodup (t_mem_path hc L i),
      head?_path hc L i, getLast?_path hc L i]
    by_cases h : P.π i = i
    · simp [h]
    · have h' : K.t (P.π i) ≠ K.t i := fun e => h (Bridge.t_inj K e)
      simp [h, h']
  deg_ne_one := by
    intro v hvt
    by_cases hv : ∃ i, v ∈ L.path i
    · obtain ⟨i, hi⟩ := hv
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi,
        head?_path hc L i, getLast?_path hc L i]
      have h1 : ¬ some (K.t i) = some v := fun e => hvt i (Option.some.inj e).symm
      have h2 : ¬ some (K.t (P.π i)) = some v := fun e => hvt (P.π i) (Option.some.inj e).symm
      rw [if_neg h1, if_neg h2]
      omega
    · push_neg at hv
      rw [degIn_of_not_mem L hv]
      omega
  conn := fun i => freach_path hc L i (t_π_mem_path hc L i)
  noCycle := by
    intro d hd
    obtain ⟨i, hi⟩ := (mem_edgesOf L d).1 hd
    exact ⟨i, Bridge.freach_symm (α_mem L) (freach_path hc L i hi.mem_left)⟩
open BridgeB in
theorem sel_edgesOf_iff (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P) (v : M.Vertex) :
    K.Sel (edgesOf L) v ↔ v ∈ L.sel := by
  rw [mem_sel_iff]
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · by_contra hn
      push_neg at hn
      exact h (degIn_of_not_mem L hn)
    · exact ⟨i, t_mem_path hc L i⟩
  · rintro ⟨i, hi⟩
    by_cases hvt : v = K.t i
    · exact Or.inr ⟨i, hvt⟩
    · left
      rw [degIn_of_mem hc L hi, PathList.card_nbr (L.isPath i).1.nodup hi, head?_path hc L i]
      have h1 : ¬ some (K.t i) = some v := fun e => hvt (Option.some.inj e).symm
      rw [if_neg h1]
      omega
theorem isTutte_edgesOf (hc : K.Compat PD) {P : Pairing K.n} (L : PD.Linkage P)
    (hT : L.IsTutte) : K.IsTutte (edgesOf L) := by
  intro v hvω hvs
  have hS : ∀ u, ¬ K.Sel (edgesOf L) u → u ≠ K.ω → u ∈ PD.Γ.verts ∧ u ∉ L.S := by
    intro u hu huω
    refine ⟨hc.mem u, ?_⟩
    unfold PDisc.Linkage.S
    rw [BridgeB.mem_insert_cl, hc.ω_eq, ← sel_edgesOf_iff hc L]
    rintro (h | h)
    · exact huω h
    · exact hu h
  have hcomp : ∀ w, K.SameComp (edgesOf L) v w → w ∈ PD.Γ.comp L.S v := by
    intro w hw
    unfold Disc.SameComp at hw
    induction hw with
    | refl => exact PD.Γ.mem_comp_self (BridgeB.mem_sdiff_cl.2 (hS v hvs hvω))
    | tail _ hst ih =>
      obtain ⟨d, ⟨-, hd2⟩, rfl, rfl, -, hnc⟩ := hst
      exact PD.Γ.mem_comp_of_adj ih ((hc.adj _ _).2 ⟨d, rfl, rfl⟩) (hS _ hnc hd2).2
  have hsub : K.attach (edgesOf L) v ⊆ ↑(PD.Γ.att L.S v) := by
    rintro u ⟨hu, w, d, hw, -, hdw, hdu⟩
    rw [Finset.mem_coe, PGraph.mem_att]
    refine ⟨?_, w, hcomp w hw, (hc.adj _ _).2 ⟨d, hdw, hdu⟩⟩
    unfold PDisc.Linkage.S
    exact BridgeB.mem_insert_cl.2 (Or.inr ((sel_edgesOf_iff hc L u).1 hu))
  calc (K.attach (edgesOf L) v).ncard
      ≤ (↑(PD.Γ.att L.S v) : Set M.Vertex).ncard := Set.ncard_le_ncard hsub
    _ = (PD.Γ.att L.S v).card := Set.ncard_coe_finset _
    _ ≤ 3 := hT v (BridgeB.mem_sdiff_cl.2 (hS v hvs hvω))
end Disc
end GNW
end

-- === MOD 135: GNW.DiscBridgeSpans ===
section
open Classical
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
theorem spansFC_sameComp_unsel {F : Finset D} {v w : M.Vertex} (hv : v ≠ K.ω)
    (hs : ¬ K.Sel F v) (h : K.SameComp F v w) : w ≠ K.ω ∧ ¬ K.Sel F w := by
  induction h with
  | refl => exact ⟨hv, hs⟩
  | tail _ hst _ =>
    obtain ⟨d, hd, _, hhead, _, hc⟩ := hst
    exact ⟨hhead ▸ hd.2, hc⟩
theorem spansFC_reach_closed {α : Type*} {H : SimpleGraph α} (Q : α → Prop)
    (hQ : ∀ x y, H.Adj x y → Q x → Q y) {a b : α} (h : H.Reachable a b) (ha : Q a) : Q b := by
  obtain ⟨q⟩ := h
  revert ha
  induction q with
  | nil => exact id
  | cons hadj _ ih => exact fun ha => ih (hQ _ _ hadj ha)
theorem spans_of_fourConn_core {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    (hG : G.IsKVertexConnected 4) (P : Pairing K.n) (F : Finset D) (hF : K.IsLinkage P F)
    (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (hbig : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      4 ≤ ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u).card) :
    K.Spans F := by
  intro v hvω
  by_contra hsel
  set Z : Set V0 := {u | ∃ w, K.SameComp F v w ∧ p w = u} with hZ
  set N : Set V0 := {u | u ∉ Z ∧ ∃ z ∈ Z, G.Adj z u} with hN
  have hNsub : N ⊆ p '' (K.attach F v) := by
    rintro u ⟨huZ, z, ⟨w, hw, rfl⟩, hadj⟩
    obtain ⟨hwω, hws⟩ := spansFC_sameComp_unsel K hvω hsel hw
    obtain ⟨d, hdv, hdd, hdu⟩ := (hcopy w hwω hws).2 u hadj
    by_cases hh : K.Sel F (M.head d)
    · exact ⟨M.head d, ⟨hh, w, d, hw, hdd, hdv, rfl⟩, hdu⟩
    · exfalso
      apply huZ
      exact ⟨M.head d, Relation.ReflTransGen.tail hw ⟨d, hdd, hdv, rfl, hws, hh⟩, hdu⟩
  have hNcard : N.encard ≤ 3 := by
    calc N.encard ≤ (p '' K.attach F v).encard := Set.encard_le_encard hNsub
      _ ≤ (K.attach F v).encard := Set.encard_image_le p _
      _ = ((K.attach F v).ncard : ℕ∞) := (Set.toFinite _).cast_ncard_eq.symm
      _ ≤ 3 := by exact_mod_cast hT v hvω hsel
  have h34 : (3 : ℕ∞) < ((4 : ℕ) : ℕ∞) := by
    exact_mod_cast (show (3 : ℕ) < 4 by norm_num)
  have hconn := hG.2 N (lt_of_le_of_lt hNcard h34)
  obtain ⟨u0, hu0Z, hu0N⟩ : ∃ u0, u0 ∉ Z ∧ u0 ∉ N := by
    by_contra hcon
    push_neg at hcon
    have h2 := hbig v hvω hsel
    set T := (Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u with hTdef
    have hTsub : (↑T : Set V0) ⊆ N := by
      intro u hu
      apply hcon
      rintro ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2 w hw rfl
    have h1 : (T.card : ℕ∞) ≤ 3 := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hTsub).trans hNcard
    have h3 : T.card ≤ 3 := by exact_mod_cast h1
    omega
  have hpvN : p v ∉ N := fun h => h.1 ⟨v, Relation.ReflTransGen.refl, rfl⟩
  have hreach := hconn.preconnected (⟨p v, hpvN⟩ : ↥Nᶜ) ⟨u0, hu0N⟩
  refine hu0Z (spansFC_reach_closed (H := G.induce Nᶜ) (fun x => x.1 ∈ Z) ?_ hreach
    ⟨v, Relation.ReflTransGen.refl, rfl⟩)
  intro x y hxy hx
  by_contra hy
  exact y.2 ⟨hy, x.1, hx, hxy⟩
end Disc
end GNW
end

-- === MOD 136: GNW.DiscBridgePDisc ===
section
open Classical
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
namespace Bridge
theorem tDart_inj : Function.Injective K.tDart := fun i j h => t_inj K (by simp [Disc.t, h])
theorem n_pos' : 0 < K.n := by
  rw [← K.deg_ω]
  exact Finset.card_pos.2 ⟨K.x0, by simp⟩
theorem exists_tDart' {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [Disc.ω] using vert_tDart K i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ (tDart_inj K)]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [Disc.ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩
theorem pow_n_x0 : (M.σ ^ K.n) K.x0 = K.x0 := by
  have hv : M.vert ((M.σ ^ K.n) K.x0) = K.ω := by simp [Disc.ω, vert_σ_pow]
  obtain ⟨i, hi⟩ := exists_tDart' K hv
  have hlt := i.isLt
  have h2 : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
    apply (M.σ ^ (i : ℕ)).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
    exact hi.symm
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by simp [Disc.tDart, h0]
    rw [← hi, this]
  · exfalso
    have : K.tDart ⟨K.n - i, by omega⟩ = K.tDart ⟨0, n_pos' K⟩ := by
      simp [Disc.tDart, h2]
    have := congrArg Fin.val (tDart_inj K this)
    simp at this
    omega
theorem pow_mod_x0 (k : ℕ) : (M.σ ^ (k % K.n)) K.x0 = (M.σ ^ k) K.x0 := by
  have h : ∀ m : ℕ, (M.σ ^ (K.n * m)) K.x0 = K.x0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_n_x0, ih]
  conv_rhs => rw [← Nat.mod_add_div k K.n, pow_add, Equiv.Perm.mul_apply, h]
theorem pairing_eq {n : ℕ} {P Q : Pairing n} (h : ∀ j, (P.π j : ℕ) = Q.π j) : P = Q := by
  cases P
  cases Q
  congr 1
  funext j
  exact Fin.ext (h j)
end Bridge
theorem isSimple (K : Disc M) : M.IsSimple := ⟨K.noLoop, K.noMulti⟩
public noncomputable def toPDisc : PDisc M.Vertex K.n where
  Γ := M.toPGraph K.isSimple K.sphere
  ω := K.ω
  t := K.t
  ω_mem := Finset.mem_univ _
  t_adj i := show M.Adj K.ω (K.t i) from ⟨K.tDart i, Bridge.vert_tDart K i, rfl⟩
  t_all v h := by
    obtain ⟨d, hd, rfl⟩ := (show M.Adj K.ω v from h)
    obtain ⟨i, rfl⟩ := Bridge.exists_tDart' K hd
    exact ⟨i, rfl⟩
  t_inj := Bridge.t_inj K
  t_rot i := by
    show M.pRot K.ω (M.head (K.tDart i)) = K.t (finRotate K.n i)
    have h := K.isSimple.pRot_dart (K.tDart i)
    rw [Bridge.vert_tDart] at h
    rw [h]
    simp only [Disc.t, Disc.tDart]
    rw [Pairing.val_finRotate, Bridge.pow_mod_x0, pow_succ', Equiv.Perm.mul_apply]
theorem compat_toPDisc : K.Compat K.toPDisc :=
  ⟨fun _ _ => Iff.rfl, fun _ => Finset.mem_univ _, rfl, fun _ => rfl⟩
end Disc
end GNW
end

-- === MOD 137: GNW.DiscBridgeRev ===
section
open Classical
namespace GNW
public def stripFoldRevNat (K e1 s e j : ℕ) : ℕ :=
  if j = 2 * K + e1 - s then 2 * K + e1 - s - 1
  else if j = 2 * K + e1 - s - 1 then 2 * K + e1 - s
  else if s ≤ j + 1 ∧ j + 3 ≤ e then 2 * K + e1 - j - 3
  else if j + s + 2 ≤ 2 * K + e1 ∧ 2 * K + e1 ≤ j + e then 2 * K + e1 - j - 3
  else if j = e - 2 then e - 1
  else if j = e - 1 then e - 2
  else stripNat K e1 j
lemma stripFoldRevNat_lt {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) : stripFoldRevNat K e1 s e j < 2 * K + e1 + e2 := by
  unfold stripFoldRevNat stripNat; split_ifs <;> omega
set_option maxHeartbeats 4000000 in
lemma stripFoldRevNat_stripFoldRevNat {K e1 e2 s e j : ℕ} (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (hj : j < 2 * K + e1 + e2) :
    stripFoldRevNat K e1 s e (stripFoldRevNat K e1 s e j) = j := by
  generalize hy : stripFoldRevNat K e1 s e j = y
  unfold stripFoldRevNat stripNat at hy ⊢
  split_ifs at hy <;> split_ifs <;> omega
public def Pairing.stripFoldRev (K e1 e2 : ℕ) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (s e : ℕ) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ K) : Pairing (2 * K + e1 + e2) where
  π j := ⟨stripFoldRevNat K e1 s e j, stripFoldRevNat_lt hs hse heK j.isLt⟩
  invol j := Fin.ext (stripFoldRevNat_stripFoldRevNat hs hse heK j.isLt)
namespace DiscRev
public def reflNat (N j : ℕ) : ℕ := if j < N then N - 1 - j else j
lemma succ_mod {x n : ℕ} (h : x < n) : (x + 1) % n = if x + 1 < n then x + 1 else 0 := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · have : x + 1 = n := by omega
    rw [this, Nat.mod_self]
lemma reflNat_rot {N e2 x : ℕ} (he2 : e2 ≤ 1) (hx : x < N + e2) :
    (reflNat N ((x + 1) % (N + e2)) + 1) % (N + e2) = reflNat N x := by
  rw [succ_mod hx]
  set y := (if x + 1 < N + e2 then x + 1 else 0) with hy
  have hyl : reflNat N y < N + e2 := by rw [hy]; unfold reflNat; split_ifs <;> omega
  rw [succ_mod hyl, hy]
  unfold reflNat
  split_ifs <;> omega
lemma strip_refl {K e1 e2 j : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hj : j < 2 * K + e1 + e2) :
    stripNat K e1 j = reflNat (2 * K + e1) (stripNat K e1 (reflNat (2 * K + e1) j)) := by
  generalize ha : reflNat (2 * K + e1) j = a
  generalize hb : stripNat K e1 a = b
  unfold reflNat at ha ⊢
  unfold stripNat at hb ⊢
  split_ifs at ha <;> split_ifs at hb <;> split_ifs <;> omega
set_option maxHeartbeats 8000000 in
lemma stripFold_refl {K e1 e2 s e j : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (hj : j < 2 * K + e1 + e2) :
    stripFoldNat K e1 s e j =
      reflNat (2 * K + e1) (stripFoldRevNat K e1 s e (reflNat (2 * K + e1) j)) := by
  generalize ha : reflNat (2 * K + e1) j = a
  generalize hb : stripFoldRevNat K e1 s e a = b
  unfold reflNat at ha ⊢
  unfold stripFoldRevNat stripNat at hb
  unfold stripFoldNat stripNat
  split_ifs at ha <;> split_ifs at hb <;> split_ifs <;> omega
set_option maxHeartbeats 8000000 in
lemma stripFoldRev_refl {K e1 e2 s e j : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ K) (hj : j < 2 * K + e1 + e2) :
    stripFoldRevNat K e1 s e j =
      reflNat (2 * K + e1) (stripFoldNat K e1 s e (reflNat (2 * K + e1) j)) := by
  generalize ha : reflNat (2 * K + e1) j = a
  generalize hb : stripFoldNat K e1 s e a = b
  unfold reflNat at ha ⊢
  unfold stripFoldNat stripNat at hb
  unfold stripFoldRevNat stripNat
  split_ifs at ha <;> split_ifs at hb <;> split_ifs <;> omega
lemma inBlock_refl {K e1 e2 s e j : ℕ} (he2 : e2 ≤ 1) (hse : s < e) (heK : e ≤ K)
    (hj : j < 2 * K + e1 + e2) :
    InBlock K e1 s e (reflNat (2 * K + e1) j) ↔ InBlock K e1 s e j := by
  unfold InBlock reflNat
  split_ifs <;> constructor <;> intro h <;> omega
public def reflFin (K e1 e2 : ℕ) (he2 : e2 ≤ 1) (j : Fin (2 * K + e1 + e2)) : Fin (2 * K + e1 + e2) :=
  ⟨reflNat (2 * K + e1) j, by have := j.isLt; unfold reflNat; split_ifs <;> omega⟩
lemma reflFin_val {K e1 e2 : ℕ} (he2 : e2 ≤ 1) (j : Fin (2 * K + e1 + e2)) :
    (reflFin K e1 e2 he2 j : ℕ) = reflNat (2 * K + e1) j := rfl
lemma reflFin_invol {K e1 e2 : ℕ} (he2 : e2 ≤ 1) (j : Fin (2 * K + e1 + e2)) :
    reflFin K e1 e2 he2 (reflFin K e1 e2 he2 j) = j := by
  apply Fin.ext
  rw [reflFin_val, reflFin_val]
  have := j.isLt
  unfold reflNat
  split_ifs <;> omega
lemma reflFin_rot {K e1 e2 : ℕ} (he2 : e2 ≤ 1) (i : Fin (2 * K + e1 + e2)) :
    finRotate _ (reflFin K e1 e2 he2 (finRotate _ i)) = reflFin K e1 e2 he2 i := by
  apply Fin.ext
  rw [Pairing.val_finRotate, reflFin_val, reflFin_val, Pairing.val_finRotate]
  exact reflNat_rot he2 i.isLt
variable {V : Type*}
public noncomputable def mirrorG (P : PGraph V) : PGraph V where
  verts := P.verts
  adj := P.adj
  adj_symm := P.adj_symm
  adj_irrefl := P.adj_irrefl
  adj_mem := P.adj_mem
  rot := P.rotInv
  rot_adj := fun h => P.rotInv_adj h
  rot_inj := fun {v u w} hu hw h => by
    have := congrArg (P.rot v) h
    rwa [P.rot_rotInv hu, P.rot_rotInv hw] at this
  rot_orbit := fun {v u w} hu hw => by
    obtain ⟨m, hm⟩ := P.rot_orbit hw hu
    refine ⟨m, ?_⟩
    rw [← hm]
    clear hm
    induction m generalizing w with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply (f := P.rotInv v), Function.iterate_succ_apply' (f := P.rot v),
        P.rotInv_rot (P.rot_iterate_adj hw m)]
      exact ih hw
  jordan := by
    intro E hEs hEadj hEv
    obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hEv
    refine ⟨fun u v => s v u, ?_, ?_⟩
    · intro u v huv
      have hvu := P.adj_symm huv
      have h := hface (P.adj_symm (P.rotInv_adj hvu))
      rw [P.rot_rotInv hvu] at h
      exact h.symm
    · intro u v huv
      rw [ne_comm]
      exact hflip huv
namespace PDiscR
variable {n : ℕ}
public noncomputable def reflect (D : PDisc V n) (r : Fin n → Fin n) (hr : ∀ j, r (r j) = j)
    (hrot : ∀ i, finRotate n (r (finRotate n i)) = r i) : PDisc V n where
  Γ := mirrorG D.Γ
  ω := D.ω
  t i := D.t (r i)
  ω_mem := D.ω_mem
  t_adj i := D.t_adj (r i)
  t_all v h := by
    obtain ⟨i, hi⟩ := D.t_all v h
    exact ⟨r i, by rw [hr]; exact hi⟩
  t_inj a b h := by
    have h' : r a = r b := D.t_inj h
    rw [← hr a, h', hr]
  t_rot i := by
    show D.Γ.rotInv D.ω (D.t (r i)) = D.t (r (finRotate n i))
    rw [← hrot i, ← D.t_rot, D.Γ.rotInv_rot (D.t_adj _)]
variable {D : PDisc V n} {r : Fin n → Fin n} {hr : ∀ j, r (r j) = j}
  {hrot : ∀ i, finRotate n (r (finRotate n i)) = r i}
public noncomputable def toReflect {P : Pairing n} (L : D.Linkage P) (Q : Pairing n)
    (hQ : ∀ j, Q.π j = r (P.π (r j))) : (reflect D r hr hrot).Linkage Q where
  path j := L.path (r j)
  isPath j := by
    show D.Γ.IsPathFT (L.path (r j)) (D.t (r j)) (D.t (r (Q.π j)))
    rw [hQ, hr]
    exact L.isPath (r j)
  symm j := by
    show L.path (r (Q.π j)) = (L.path (r j)).reverse
    rw [hQ, hr]
    exact L.symm (r j)
  avoid j := L.avoid (r j)
  disj i j h1 h2 := L.disj (r i) (r j) (fun h => h1 (by rw [← hr j, h, hr]))
    (fun h => h2 (by rw [hQ, ← h, hr]))
public noncomputable def ofReflect {Q : Pairing n} (L : (reflect D r hr hrot).Linkage Q) (P : Pairing n)
    (hP : ∀ j, P.π j = r (Q.π (r j))) : D.Linkage P where
  path j := L.path (r j)
  isPath j := by
    have h := L.isPath (r j)
    change D.Γ.IsPathFT (L.path (r j)) (D.t (r (r j))) (D.t (r (Q.π (r j)))) at h
    rw [hr, ← hP] at h
    exact h
  symm j := by
    show L.path (r (P.π j)) = (L.path (r j)).reverse
    rw [hP, hr]
    exact L.symm (r j)
  avoid j := L.avoid (r j)
  disj i j h1 h2 := L.disj (r i) (r j) (fun h => h1 (by rw [← hr j, h, hr]))
    (fun h => h2 (by rw [hP, ← h, hr]))
lemma toReflect_path {P : Pairing n} (L : D.Linkage P) (Q : Pairing n)
    (hQ : ∀ j, Q.π j = r (P.π (r j))) (j : Fin n) :
    (toReflect (hr := hr) (hrot := hrot) L Q hQ).path j = L.path (r j) := rfl
lemma sel_ofReflect {Q : Pairing n} (L : (reflect D r hr hrot).Linkage Q) (P : Pairing n)
    (hP : ∀ j, P.π j = r (Q.π (r j))) : (ofReflect L P hP).sel = L.sel := by
  ext x
  simp only [PDisc.Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨r j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨r j, ?_⟩
    show x ∈ L.path (r (r j))
    rw [hr]
    exact hj
lemma isTutte_ofReflect {Q : Pairing n} (L : (reflect D r hr hrot).Linkage Q) (P : Pairing n)
    (hP : ∀ j, P.π j = r (Q.π (r j))) (hT : L.IsTutte) : (ofReflect L P hP).IsTutte := by
  show D.Γ.IsTutte (insert D.ω (ofReflect L P hP).sel)
  rw [sel_ofReflect]
  exact hT
end PDiscR
end DiscRev
namespace PDisc
open DiscRev
variable {V : Type*}
theorem cor3_rev {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2))
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFoldRev K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFoldRev K e1 e2 he1 he2 s e hs hse heK), L.IsTutte := by
  have hr := reflFin_invol (K := K) (e1 := e1) he2
  have hrot := reflFin_rot (K := K) (e1 := e1) he2
  let r := reflFin K e1 e2 he2
  let Lp' := PDiscR.toReflect (hr := hr) (hrot := hrot) Lp (Pairing.strip K e1 e2 he1 he2)
    (fun j => Fin.ext (strip_refl he1 he2 j.isLt))
  let Lf' := PDiscR.toReflect (hr := hr) (hrot := hrot) Lf
    (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK)
    (fun j => Fin.ext (stripFold_refl he1 he2 hs hse heK j.isLt))
  have hsame' : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp'.path j = Lf'.path j := by
    intro j hj
    exact hsame (r j) (by rw [reflFin_val, inBlock_refl he2 hse heK j.isLt]; exact hj)
  obtain ⟨L', hT⟩ := cor3 he1 he2 hs hse heK _ Lp' Lf' hsame'
  exact ⟨PDiscR.ofReflect L' _ (fun j => Fin.ext (stripFoldRev_refl he1 he2 hs hse heK j.isLt)),
    PDiscR.isTutte_ofReflect L' _ _ hT⟩
end PDisc
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
theorem cor3_rev {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldRevNat Kk e1 s e j)
    (F F' : Finset D) (hF : K.IsLinkage P F) (hF' : K.IsLinkage P' F')
    (hsame : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d))) :
    ∃ F'', K.IsLinkage P' F'' ∧ K.IsTutte F'' := by
  have hc := K.compat_toPDisc
  have hπ : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → P.π j = P'.π j := by
    intro j hj
    apply Fin.ext
    rw [hP, hP']
    unfold InBlock at hj
    unfold stripFoldRevNat
    split_ifs <;> omega
  have hsame' : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j →
      (linkageOf hc hF).path j = (linkageOf hc hF').path j :=
    fun j hj => Bridge.lpath_congr (hπ j hj) (hsame j hj)
  obtain ⟨x0, n, hsph, hdeg, hhead, hterm, hloop, hmulti⟩ := K
  change n = 2 * Kk + e1 + e2 at hn
  subst hn
  obtain rfl : P = Pairing.strip Kk e1 e2 he1 he2 := Bridge.pairing_eq fun j => hP j
  obtain rfl : P' = Pairing.stripFoldRev Kk e1 e2 he1 he2 s e hs hse heK :=
    Bridge.pairing_eq fun j => hP' j
  obtain ⟨L, hT⟩ :=
    PDisc.cor3_rev he1 he2 hs hse heK _ (linkageOf hc hF) (linkageOf hc hF') hsame'
  exact ⟨edgesOf L, isLinkage_edgesOf hc L, isTutte_edgesOf hc L hT⟩
end Disc
end GNW
end

-- === MOD 138: GNW.DiscPublic ===
section
open Classical
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
theorem lemma1 (P : Pairing K.n) (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) (F : Finset D)
    (hF : K.IsLinkage P F) : ∃ F', K.IsLinkage P F' ∧ K.IsTutte F' := by
  obtain ⟨L', hT, -⟩ := PDisc.lemma1 K.toPDisc P hnc hl (linkageOf K.compat_toPDisc hF)
  exact ⟨edgesOf L', isLinkage_edgesOf K.compat_toPDisc L', isTutte_edgesOf K.compat_toPDisc L' hT⟩
theorem cor3 {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F F' : Finset D) (hF : K.IsLinkage P F) (hF' : K.IsLinkage P' F')
    (hsame : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d))) :
    ∃ F'', K.IsLinkage P' F'' ∧ K.IsTutte F'' := by
  have hc := K.compat_toPDisc
  have hπ : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → P.π j = P'.π j := by
    intro j hj
    apply Fin.ext
    rw [hP, hP']
    unfold InBlock at hj
    unfold stripFoldNat
    split_ifs <;> omega
  have hsame' : ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j →
      (linkageOf hc hF).path j = (linkageOf hc hF').path j :=
    fun j hj => Bridge.lpath_congr (hπ j hj) (hsame j hj)
  obtain ⟨x0, n, hsph, hdeg, hhead, hterm, hloop, hmulti⟩ := K
  change n = 2 * Kk + e1 + e2 at hn
  subst hn
  obtain rfl : P = Pairing.strip Kk e1 e2 he1 he2 := Bridge.pairing_eq fun j => hP j
  obtain rfl : P' = Pairing.stripFold Kk e1 e2 he1 he2 s e hs hse heK :=
    Bridge.pairing_eq fun j => hP' j
  obtain ⟨L, hT⟩ := PDisc.cor3 he1 he2 hs hse heK _ (linkageOf hc hF) (linkageOf hc hF') hsame'
  exact ⟨edgesOf L, isLinkage_edgesOf hc L, isTutte_edgesOf hc L hT⟩
theorem spans_of_fourConn {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    (hG : G.IsKVertexConnected 4) (P : Pairing K.n) (F : Finset D) (hF : K.IsLinkage P F)
    (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (hbig : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      4 ≤ ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u).card) :
    K.Spans F :=
  K.spans_of_fourConn_core G hG P F hF hT p hcopy hbig
end Disc
end GNW
end

-- === MOD 139: GNW.DiscFourEuler ===
section
open Classical Module
namespace GNW
lemma zmod2_eq_zero_or_eq_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide
lemma zmod2_ite_add_ite (a b : Bool) (x : ZMod 2) (h : x = 1 ↔ a ≠ b) :
    (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) = x := by
  revert a b x; decide
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
lemma fbd_const_one : M.fbd (fun _ => (1 : ZMod 2)) = 0 := by
  funext e
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  rw [fbd_edge]
  exact zmod2_add_self 1
lemma vsum_single (v : M.Vertex) : M.vsum (Pi.single v 1) = 1 := by
  change ∑ w, (Pi.single v (1 : ZMod 2) : M.Vertex → ZMod 2) w = 1
  exact Fintype.sum_pi_single' v 1
lemma vsum_bd (g : M.Edge → ZMod 2) : M.vsum (M.bd g) = 0 := by
  have key : M.vsum ∘ₗ M.bd = 0 := by
    refine LinearMap.pi_ext fun e x => ?_
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rcases zmod2_eq_zero_or_eq_one x with rfl | rfl
    · simp
    · rw [LinearMap.comp_apply, bd_single_edge, map_add, vsum_single, vsum_single,
        LinearMap.zero_apply, zmod2_add_self]
  have := LinearMap.congr_fun key g
  simpa using this
theorem euler_eq_two_of_ker_bd_le [Nonempty D] (hc : M.Connected)
    (h : LinearMap.ker M.bd ≤ LinearMap.range M.fbd) : M.euler = 2 := by
  obtain ⟨d0⟩ := ‹Nonempty D›
  have h1 := LinearMap.finrank_range_add_finrank_ker M.fbd
  have h2 := LinearMap.finrank_range_add_finrank_ker M.bd
  have h3 := LinearMap.finrank_range_add_finrank_ker M.vsum
  have h4 : finrank (ZMod 2) (LinearMap.ker M.fbd) ≤ 1 := by
    refine (Submodule.finrank_mono (M.ker_fbd_le hc)).trans ?_
    refine (finrank_span_le_card ({fun _ => (1 : ZMod 2)} : Set (M.Face → ZMod 2))).trans ?_
    simp
  have hone : (fun _ => (1 : ZMod 2) : M.Face → ZMod 2) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrFun h0 (M.face d0))
  have h4' : 1 ≤ finrank (ZMod 2) (LinearMap.ker M.fbd) := by
    have hle : Submodule.span (ZMod 2) {(fun _ => (1 : ZMod 2) : M.Face → ZMod 2)} ≤
        LinearMap.ker M.fbd := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact M.fbd_const_one
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hone] at this
  have h5 : finrank (ZMod 2) (LinearMap.range M.vsum) ≤ 1 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have h5' : 1 ≤ finrank (ZMod 2) (LinearMap.range M.vsum) := by
    have hle : Submodule.span (ZMod 2) {(1 : ZMod 2)} ≤ LinearMap.range M.vsum := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨Pi.single (M.vert d0) 1, M.vsum_single _⟩
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton one_ne_zero] at this
  have h6 : finrank (ZMod 2) (LinearMap.ker M.vsum) ≤ finrank (ZMod 2) (LinearMap.range M.bd) :=
    Submodule.finrank_mono (M.ker_vsum_le hc)
  have h6' : finrank (ZMod 2) (LinearMap.range M.bd) ≤ finrank (ZMod 2) (LinearMap.ker M.vsum) := by
    apply Submodule.finrank_mono
    rintro _ ⟨g, rfl⟩
    exact M.vsum_bd g
  have h7 : finrank (ZMod 2) (LinearMap.ker M.bd) ≤ finrank (ZMod 2) (LinearMap.range M.fbd) :=
    Submodule.finrank_mono h
  have h7' : finrank (ZMod 2) (LinearMap.range M.fbd) ≤ finrank (ZMod 2) (LinearMap.ker M.bd) :=
    Submodule.finrank_mono M.range_fbd_le
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2 h3
  simp only [euler, numV, numE, numF, Nat.card_eq_fintype_card]
  omega
end CMap
namespace PGraph
variable {V : Type*} {G : SimpleGraph V}
public def rotDart (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) : G.Dart :=
  ⟨(d.fst, P.rot d.fst d.snd), (hadj _ _).1 (P.rot_adj ((hadj _ _).2 d.adj))⟩
lemma rotDart_injective (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) :
    Function.Injective (P.rotDart hadj) := by
  intro d e h
  have h1 : d.fst = e.fst := by have := congrArg (fun x : G.Dart => x.fst) h; exact this
  have h2 : P.rot d.fst d.snd = P.rot e.fst e.snd := by
    have := congrArg (fun x : G.Dart => x.snd) h; exact this
  rw [← h1] at h2
  have he : P.adj d.fst e.snd := by rw [h1]; exact (hadj _ _).2 e.adj
  exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 (P.rot_inj ((hadj _ _).2 d.adj) he h2))
lemma rotDart_iterate (P : PGraph V) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) (n : ℕ) :
    ((P.rotDart hadj)^[n] d).toProd = (d.fst, (P.rot d.fst)^[n] d.snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : ((P.rotDart hadj)^[n] d).fst = d.fst := by
      have := congrArg Prod.fst ih; exact this
    have h2 : ((P.rotDart hadj)^[n] d).snd = (P.rot d.fst)^[n] d.snd := by
      have := congrArg Prod.snd ih; exact this
    show (((P.rotDart hadj)^[n] d).fst,
      P.rot ((P.rotDart hadj)^[n] d).fst ((P.rotDart hadj)^[n] d).snd) = _
    rw [h1, h2]
public noncomputable def toRotSys [Fintype V] [DecidableRel G.Adj] (P : PGraph V)
    (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) : G.RotationSystem where
  σ := Equiv.ofBijective (P.rotDart hadj) (P.rotDart_injective hadj).bijective_of_finite
  fst_σ _ := rfl
  sameCycle d e h := by
    have he : P.adj d.fst e.snd := by rw [h]; exact (hadj _ _).2 e.adj
    obtain ⟨n, hn⟩ := P.rot_orbit ((hadj _ _).2 d.adj) he
    refine ⟨n, ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, Equiv.coe_ofBijective]
    exact SimpleGraph.Dart.ext _ _ ((P.rotDart_iterate hadj d n).trans (Prod.ext h hn))
lemma toRotSys_σ_snd [Fintype V] [DecidableRel G.Adj] (P : PGraph V)
    (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) (d : G.Dart) :
    ((P.toRotSys hadj).σ d).snd = P.rot d.fst d.snd := rfl
theorem ker_bd_le_range_fbd_of_rot [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : PGraph V) (ρ : G.RotationSystem) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v)
    (hρ : ∀ d, (ρ.σ d).snd = P.rot d.fst d.snd) :
    LinearMap.ker ρ.toCMap.bd ≤ LinearMap.range ρ.toCMap.fbd := by
  intro z hz
  rw [LinearMap.mem_ker] at hz
  obtain ⟨E, hE_def⟩ : ∃ E : V → V → Prop, ∀ u v,
      E u v ↔ ∃ h : G.Adj u v, z (ρ.toCMap.edge ⟨(u, v), h⟩) = 1 := ⟨_, fun _ _ => Iff.rfl⟩
  have hEs : ∀ {u v}, E u v → E v u := by
    intro u v huv
    obtain ⟨h, h1⟩ := (hE_def u v).1 huv
    refine (hE_def v u).2 ⟨h.symm, ?_⟩
    have : ρ.toCMap.edge ⟨(v, u), h.symm⟩ = ρ.toCMap.edge ⟨(u, v), h⟩ :=
      ρ.toCMap.edge_α ⟨(u, v), h⟩
    rw [this]; exact h1
  have hEadj : ∀ {u v}, E u v → P.adj u v := fun huv => (hadj _ _).2 ((hE_def _ _).1 huv).1
  have hEv : ∀ v, Even (P.verts.filter (fun u => E v u)).card := by
    intro v
    have hvs : P.verts.filter (fun u => E v u) = Finset.univ.filter (fun u => E v u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨P.adj_mem' (hEadj h), h⟩⟩
    have hS : (Finset.univ : Finset V).filter (fun u => E v u) =
        (Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1)).image
          (fun d => d.snd) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hE_def]
      constructor
      · rintro ⟨h, h1⟩
        exact ⟨⟨(v, u), h⟩, ⟨rfl, h1⟩, rfl⟩
      · rintro ⟨d, ⟨hdv, h1⟩, rfl⟩
        have hadj' : G.Adj v d.snd := by rw [← hdv]; exact d.adj
        refine ⟨hadj', ?_⟩
        have hd : (⟨(v, d.snd), hadj'⟩ : G.Dart) = d :=
          SimpleGraph.Dart.ext _ _ (Prod.ext hdv.symm rfl)
        rw [hd]; exact h1
    have hinj : Set.InjOn (fun d : G.Dart => d.snd)
        ↑(Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1)) := by
      intro d hd e he h
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2.1
      have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2.1
      exact SimpleGraph.Dart.ext _ _ (Prod.ext (hd'.trans he'.symm) h)
    rw [hvs, hS, Finset.card_image_of_injOn hinj, ← ZMod.natCast_eq_zero_iff_even]
    by_cases hnb : ∃ w, G.Adj v w
    · obtain ⟨w, hw⟩ := hnb
      have hb := congrFun hz (ρ.toCMap.vert ⟨(v, w), hw⟩)
      rw [CMap.bd_apply, Pi.zero_apply] at hb
      refine Eq.trans ?_ hb
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : d.fst = v
      · rw [if_pos ((ρ.vert_eq_vert_iff d ⟨(v, w), hw⟩).2 h1)]
        rcases zmod2_eq_zero_or_eq_one (z (ρ.toCMap.edge d)) with h2 | h2 <;> simp [h1, h2]
      · rw [if_neg (fun h => h1 ((ρ.vert_eq_vert_iff d ⟨(v, w), hw⟩).1 h))]
        simp [h1]
    · have hS0 : Finset.univ.filter (fun d : G.Dart => d.fst = v ∧ z (ρ.toCMap.edge d) = 1) = ∅ := by
        refine Finset.filter_false_of_mem fun d _ hd => hnb ⟨d.snd, ?_⟩
        rw [← hd.1]; exact d.adj
      rw [hS0, Finset.card_empty, Nat.cast_zero]
  obtain ⟨s, hface, hflip⟩ := P.jordan E hEs hEadj hEv
  have hf : ∀ d, (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) (ρ.toCMap.φ d) =
      (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) d := by
    intro d
    have e1 : (ρ.σ d.symm).fst = d.snd := ρ.fst_σ d.symm
    have e2 : (ρ.σ d.symm).snd = P.rot d.snd d.fst := hρ d.symm
    show (if s (ρ.σ d.symm).fst (ρ.σ d.symm).snd then (1 : ZMod 2) else 0) =
      if s d.fst d.snd then 1 else 0
    rw [e1, e2, hface ((hadj _ _).2 d.adj)]
  obtain ⟨g, hg⟩ : ∃ g : ρ.toCMap.Face → ZMod 2,
      ∀ d, g (ρ.toCMap.face d) = if s d.fst d.snd then 1 else 0 :=
    ⟨Quotient.lift (s := ρ.toCMap.faceSetoid)
      (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0)
      (fun _ _ hab => GNW.sameCycle_invariant
        (fun d : G.Dart => if s d.fst d.snd then (1 : ZMod 2) else 0) hf hab), fun _ => rfl⟩
  refine ⟨g, ?_⟩
  funext e
  obtain ⟨d, rfl⟩ := ρ.toCMap.edge_surjective e
  rw [CMap.fbd_edge, hg, hg]
  have hE : z (ρ.toCMap.edge d) = 1 ↔ s d.fst d.snd ≠ s d.snd d.fst := by
    rw [hflip ((hadj _ _).2 d.adj), hE_def]
    exact ⟨fun h => ⟨d.adj, h⟩, fun ⟨_, h⟩ => h⟩
  exact zmod2_ite_add_ite (s d.fst d.snd) (s d.snd d.fst) _ hE
end PGraph
theorem planar_of_pgraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (P : PGraph V)
    (hv : P.verts = Finset.univ) (hadj : ∀ u v, P.adj u v ↔ G.Adj u v) : G.IsPlanar := by
  have hV' : 2 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have hiso := hG.exists_adj_of_two_le_card hV'
  have : Nonempty G.Dart := by
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hw⟩ := hiso v
    exact ⟨⟨(v, w), hw⟩⟩
  refine ⟨G, le_rfl, hG, P.toRotSys hadj, ?_⟩
  rw [(P.toRotSys hadj).euler_eq_toCMap_euler_of_connected hG hV']
  exact (P.toRotSys hadj).toCMap.euler_eq_two_of_ker_bd_le
    ((P.toRotSys hadj).toCMap_connected_of_connected hG)
    (P.ker_bd_le_range_fbd_of_rot (P.toRotSys hadj) hadj (P.toRotSys_σ_snd hadj))
end GNW
end

-- === MOD 140: GNW.DiscFourMap ===
section
open Classical
namespace GNW
namespace PGraph
variable {V W : Type*}
section lift
variable (P : PGraph V) (f : V → W)
public noncomputable def mapOnLift {α : Sort*} (g : V → V → α) (d : W → W → α) (x y : W) : α :=
  if h : (∃ v, v ∈ P.verts ∧ f v = x) ∧ (∃ u, u ∈ P.verts ∧ f u = y) then
    g (Classical.choose h.1) (Classical.choose h.2)
  else d x y
lemma mapOnLift_apply {α : Sort*} (g : V → V → α) (d : W → W → α)
    (hf : Set.InjOn f ↑P.verts) {v u : V} (hv : v ∈ P.verts) (hu : u ∈ P.verts) :
    P.mapOnLift f g d (f v) (f u) = g v u := by
  have h : (∃ v', v' ∈ P.verts ∧ f v' = f v) ∧ (∃ u', u' ∈ P.verts ∧ f u' = f u) :=
    ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩⟩
  have h1 : Classical.choose h.1 = v :=
    hf (Classical.choose_spec h.1).1 hv (Classical.choose_spec h.1).2
  have h2 : Classical.choose h.2 = u :=
    hf (Classical.choose_spec h.2).1 hu (Classical.choose_spec h.2).2
  unfold mapOnLift
  rw [dif_pos h, h1, h2]
lemma mapOnLift_of_not_mem {α : Sort*} (g : V → V → α) (d : W → W → α) {x y : W}
    (h : (∀ v ∈ P.verts, f v ≠ x) ∨ (∀ u ∈ P.verts, f u ≠ y)) :
    P.mapOnLift f g d x y = d x y := by
  unfold mapOnLift
  rw [dif_neg]
  rintro ⟨⟨v, hv, hvx⟩, ⟨u, hu, huy⟩⟩
  rcases h with h | h
  · exact h v hv hvx
  · exact h u hu huy
public noncomputable def mapOnRot : W → W → W :=
  P.mapOnLift f (fun v u => f (P.rot v u)) (fun _ y => y)
lemma mapOnRot_apply (hf : Set.InjOn f ↑P.verts) {v u : V} (hv : v ∈ P.verts)
    (hu : u ∈ P.verts) : P.mapOnRot f (f v) (f u) = f (P.rot v u) :=
  P.mapOnLift_apply f _ _ hf hv hu
lemma mapOnRot_iterate (hf : Set.InjOn f ↑P.verts) {v u : V} (h : P.adj v u) (n : ℕ) :
    (P.mapOnRot f (f v))^[n] (f u) = f ((P.rot v)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      P.mapOnRot_apply f hf (P.adj_mem h) (P.adj_mem' (P.rot_iterate_adj h n))]
    exact (congrArg f (Function.iterate_succ_apply' (P.rot v) n u)).symm
end lift
variable [DecidableEq W] (P : PGraph V)
public noncomputable def mapOn (f : V → W) (hf : Set.InjOn f ↑P.verts) : PGraph W where
  verts := P.verts.image f
  adj x y := ∃ u v, f u = x ∧ f v = y ∧ P.adj u v
  adj_symm := by
    rintro x y ⟨u, v, rfl, rfl, h⟩
    exact ⟨v, u, rfl, rfl, P.adj_symm h⟩
  adj_irrefl := by
    rintro x ⟨u, v, rfl, hv, h⟩
    rw [hf (P.adj_mem' h) (P.adj_mem h) hv] at h
    exact P.adj_irrefl u h
  adj_mem := by
    rintro x y ⟨u, v, rfl, rfl, h⟩
    exact Finset.mem_image_of_mem f (P.adj_mem h)
  rot := P.mapOnRot f
  rot_adj := by
    rintro x y ⟨v, u, rfl, rfl, h⟩
    exact ⟨v, P.rot v u, rfl, (P.mapOnRot_apply f hf (P.adj_mem h) (P.adj_mem' h)).symm,
      P.rot_adj h⟩
  rot_inj := by
    rintro x y z ⟨v, u, rfl, rfl, hu⟩ ⟨v', w, hv', rfl, hw⟩ h
    obtain rfl := hf (P.adj_mem hw) (P.adj_mem hu) hv'
    rw [P.mapOnRot_apply f hf (P.adj_mem hu) (P.adj_mem' hu),
      P.mapOnRot_apply f hf (P.adj_mem hu) (P.adj_mem' hw)] at h
    exact congrArg f (P.rot_inj hu hw
      (hf (P.adj_mem' (P.rot_adj hu)) (P.adj_mem' (P.rot_adj hw)) h))
  rot_orbit := by
    rintro x y z ⟨v, u, rfl, rfl, hu⟩ ⟨v', w, hv', rfl, hw⟩
    obtain rfl := hf (P.adj_mem hw) (P.adj_mem hu) hv'
    obtain ⟨n, hn⟩ := P.rot_orbit hu hw
    exact ⟨n, by rw [P.mapOnRot_iterate f hf hu, hn]⟩
  jordan := by
    intro E hEs hEadj hEv
    have hE's : ∀ {u v : V}, (u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) →
        (v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) :=
      fun h => ⟨h.2.1, h.1, hEs h.2.2⟩
    have hE'adj : ∀ {u v : V}, (u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) → P.adj u v := by
      rintro u v ⟨hu, hv, h⟩
      obtain ⟨u', v', hu', hv', h'⟩ := hEadj h
      rw [hf (P.adj_mem h') hu hu', hf (P.adj_mem' h') hv hv'] at h'
      exact h'
    have hE'v : ∀ v : V, Even (P.verts.filter
        (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u))).card := by
      intro v
      by_cases hv : v ∈ P.verts
      · have hset : P.verts.filter (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) =
            P.verts.filter (fun u => E (f v) (f u)) :=
          Finset.filter_congr (fun x hx => ⟨fun h => h.2.2, fun h => ⟨hv, hx, h⟩⟩)
        rw [hset]
        have := hEv (f v)
        rw [Finset.filter_image,
          Finset.card_image_of_injOn (Set.InjOn.mono (Finset.coe_subset.2
            (Finset.filter_subset _ _)) hf)] at this
        exact this
      · have hset : P.verts.filter (fun u => v ∈ P.verts ∧ u ∈ P.verts ∧ E (f v) (f u)) = ∅ :=
          Finset.filter_false_of_mem (fun x _ h => hv h.1)
        rw [hset, Finset.card_empty]
        exact ⟨0, rfl⟩
    obtain ⟨s, hface, hflip⟩ :=
      P.jordan (fun u v => u ∈ P.verts ∧ v ∈ P.verts ∧ E (f u) (f v)) hE's hE'adj
        (fun v => by convert hE'v v)
    refine ⟨P.mapOnLift f s (fun _ _ => false), ?_, ?_⟩
    · rintro x y ⟨u, v, rfl, rfl, h⟩
      rw [P.mapOnRot_apply f hf (P.adj_mem' h) (P.adj_mem h),
        P.mapOnLift_apply f _ _ hf (P.adj_mem' h) (P.adj_mem' (P.rot_adj (P.adj_symm h))),
        P.mapOnLift_apply f _ _ hf (P.adj_mem h) (P.adj_mem' h)]
      exact hface h
    · rintro x y ⟨u, v, rfl, rfl, h⟩
      rw [P.mapOnLift_apply f _ _ hf (P.adj_mem h) (P.adj_mem' h),
        P.mapOnLift_apply f _ _ hf (P.adj_mem' h) (P.adj_mem h)]
      exact (hflip h).trans ⟨fun h' => h'.2.2, fun h' => ⟨P.adj_mem h, P.adj_mem' h, h'⟩⟩
@[simp] lemma mapOn_verts (f : V → W) (hf : Set.InjOn f ↑P.verts) :
    (P.mapOn f hf).verts = P.verts.image f := rfl
lemma mapOn_adj (f : V → W) (hf : Set.InjOn f ↑P.verts) (x y : W) :
    (P.mapOn f hf).adj x y ↔ ∃ u v, f u = x ∧ f v = y ∧ P.adj u v := Iff.rfl
section api
variable (f : V → W) (hf : Set.InjOn f ↑P.verts)
@[simp] lemma mapOn_rot : (P.mapOn f hf).rot = P.mapOnRot f := rfl
lemma mapOn_mem_verts_iff (x : W) : x ∈ (P.mapOn f hf).verts ↔ ∃ v ∈ P.verts, f v = x := by
  simp
lemma mapOn_mem_verts {v : V} (hv : v ∈ P.verts) : f v ∈ (P.mapOn f hf).verts :=
  Finset.mem_image_of_mem f hv
lemma mapOn_mem_verts_apply {v : V} (hv : v ∈ P.verts) :
    f v ∈ (P.mapOn f hf).verts ↔ v ∈ P.verts :=
  ⟨fun _ => hv, fun _ => P.mapOn_mem_verts f hf hv⟩
lemma mapOn_adj_of_adj {u v : V} (h : P.adj u v) : (P.mapOn f hf).adj (f u) (f v) :=
  ⟨u, v, rfl, rfl, h⟩
lemma mapOn_adj_apply {u v : V} (hu : u ∈ P.verts) (hv : v ∈ P.verts) :
    (P.mapOn f hf).adj (f u) (f v) ↔ P.adj u v := by
  constructor
  · rintro ⟨u', v', hu', hv', h⟩
    rw [hf (P.adj_mem h) hu hu', hf (P.adj_mem' h) hv hv'] at h
    exact h
  · exact P.mapOn_adj_of_adj f hf
public def _milestoneProp_5 : Prop := ∀ {V W : Type} [DecidableEq W] (P : PGraph V) (f : V → W) (hf : Set.InjOn f ↑P.verts) {u : V} (hu : u ∈ P.verts) (y : W), (P.mapOn f hf).adj (f u) y ↔ ∃ v, f v = y ∧ P.adj u v
lemma mapOn_rot_apply {v u : V} (hv : v ∈ P.verts) (hu : u ∈ P.verts) :
    (P.mapOn f hf).rot (f v) (f u) = f (P.rot v u) :=
  P.mapOnRot_apply f hf hv hu
lemma mapOn_rot_iterate {v u : V} (h : P.adj v u) (n : ℕ) :
    ((P.mapOn f hf).rot (f v))^[n] (f u) = f ((P.rot v)^[n] u) :=
  P.mapOnRot_iterate f hf h n
lemma mapOn_card_verts : (P.mapOn f hf).verts.card = P.verts.card :=
  Finset.card_image_of_injOn hf
end api
end PGraph
end GNW
end

-- === MOD 141: GNW.DiscFourTri ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*}
public noncomputable def dftIns (P : PGraph V) (a b a' b' : V) (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b) : PGraph V where
  verts := P.verts
  adj := P.insAdj a b
  adj_symm := fun h => insAdj_symm h
  adj_irrefl := insAdj_irrefl hab
  adj_mem := fun {u v} h => by
    rcases h with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact P.adj_mem h
    · exact h1 ▸ P.adj_mem ha
    · exact h1 ▸ P.adj_mem hb
  rot := P.insRot a b a' b'
  rot_adj := fun h => insRot_adj hab ha hb h
  rot_inj := fun hu hw h => insRot_inj hab hnadj ha hb hu hw h
  rot_orbit := fun hu hw => insRot_orbit hab hnadj ha hb hu hw
  jordan := fun E hEs hEa hEv => insertEdge_jordan hab hnadj ha hb hface E hEs hEa hEv
section dftIns
variable (P : PGraph V) {a b a' b' : V} (hab : a ≠ b) (hnadj : ¬ P.adj a b)
    (ha : P.adj a a') (hb : P.adj b b') (hface : P.DartOnFace a' a b' b)
include hab hnadj ha hb hface
@[simp] lemma dftIns_verts : (P.dftIns a b a' b' hab hnadj ha hb hface).verts = P.verts := rfl
@[simp] lemma dftIns_adj : (P.dftIns a b a' b' hab hnadj ha hb hface).adj = P.insAdj a b := rfl
@[simp] lemma dftIns_rot :
    (P.dftIns a b a' b' hab hnadj ha hb hface).rot = P.insRot a b a' b' := rfl
lemma dft_exists_ins : ∃ Q : PGraph V, Q.verts = P.verts ∧ Q.adj = P.insAdj a b ∧
    Q.rot = P.insRot a b a' b' :=
  ⟨P.dftIns a b a' b' hab hnadj ha hb hface, rfl, rfl, rfl⟩
end dftIns
lemma dft_insSeq {P Q : PGraph V} {a b a' b' : V} (hQ : Q.rot = P.insRot a b a' b')
    (hab : a ≠ b) (hnadj : ¬ P.adj a b) (hb : P.adj b b') {m : ℕ}
    (hm : P.dartSeq b' b m = (a', a))
    (hmin : ∀ t, 0 < t → t < m → P.dartSeq b' b t ≠ (a', a)) :
    ∀ t, 1 ≤ t → t ≤ m → Q.dartSeq a b t = P.dartSeq b' b t := by
  have hab' : a ≠ b' := by rintro rfl; exact hnadj (P.adj_symm hb)
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ htm
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      show (b, Q.rot b a) = (b, P.rot b b')
      rw [hQ, insRot_b_a hab hab']
    · rw [Q.ins_dartSeq_succ, P.ins_dartSeq_succ, ih (by omega) (by omega), hQ,
        insSeg_rot hab hnadj hb hm hmin hpos (by omega)]
lemma dft_onFace_enter (H : PGraph V) {a b x : V} (hab : H.adj a b) (h : H.OnFace a b x) :
    ∃ w, H.adj w x ∧ H.DartOnFace a b w x := by
  obtain ⟨n, hn⟩ := h
  have key : ∃ k, (H.dartSeq a b k).2 = x := by
    rcases n with _ | n
    · obtain ⟨q, hq0, hq⟩ := H.ins_dartSeq_period hab
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      refine ⟨q', ?_⟩
      have : (H.dartSeq a b (q' + 1)).1 = a := by rw [hq]
      rw [← hn]; exact this
    · exact ⟨n, hn⟩
  obtain ⟨k, hk⟩ := key
  refine ⟨(H.dartSeq a b k).1, ?_, k, Prod.ext rfl hk⟩
  have := H.ins_dartSeq_adj hab k
  rw [hk] at this
  exact this
lemma dft_tri_iff {R : V → V → Prop} {x1 x2 x3 u v : V} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    (h23 : x2 ≠ x3) :
    (((R u v ∨ (u = x1 ∧ v = x2) ∨ (u = x2 ∧ v = x1)) ∨ (u = x3 ∧ v = x1) ∨ (u = x1 ∧ v = x3)) ∨
      (u = x2 ∧ v = x3) ∨ (u = x3 ∧ v = x2)) ↔
      (R u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  constructor
  · rintro (((h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    all_goals
      right
      refine ⟨?_, by simp, by simp⟩
      first
        | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h23 | exact h23.symm
  · rintro (h | ⟨hne, hu, hv⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | simp
theorem dft_core (H : PGraph V) {w1 x1 w2 x2 w3 x3 : V} (hw1 : H.adj w1 x1) {p j k : ℕ}
    (hp : H.dartSeq w1 x1 p = (w1, x1))
    (hpmin : ∀ t, 0 < t → t < p → H.dartSeq w1 x1 t ≠ (w1, x1))
    (hj0 : 0 < j) (hjk : j < k) (hkp : k < p)
    (hj : H.dartSeq w1 x1 j = (w2, x2)) (hk : H.dartSeq w1 x1 k = (w3, x3))
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (n12 : ¬ H.adj x1 x2) (n13 : ¬ H.adj x1 x3) (n23 : ¬ H.adj x2 x3) :
    ∃ H' : PGraph V, H'.verts = H.verts ∧ ∀ u v, H'.adj u v ↔
      (H.adj u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  have hw2 : H.adj w2 x2 := by
    have := H.ins_dartSeq_adj hw1 j; rw [hj] at this; exact this
  have hw3 : H.adj w3 x3 := by
    have := H.ins_dartSeq_adj hw1 k; rw [hk] at this; exact this
  have hf1 : H.DartOnFace w1 x1 w2 x2 := ⟨j, hj⟩
  obtain ⟨H1, hv1, ha1, hr1⟩ :=
    H.dft_exists_ins h12 n12 (H.adj_symm hw1) (H.adj_symm hw2) hf1
  have hA1 : ∀ u v, H1.adj u v ↔ H.adj u v ∨ (u = x1 ∧ v = x2) ∨ (u = x2 ∧ v = x1) :=
    fun u v => Iff.of_eq (congrFun (congrFun ha1 u) v)
  have hm1 : H.dartSeq w2 x2 (p - j) = (w1, x1) := by
    have := H.ins_dartSeq_add w1 x1 j (p - j)
    rw [hj, Nat.add_sub_cancel' (by omega : j ≤ p), hp] at this
    exact this.symm
  have hmin1 : ∀ t, 0 < t → t < p - j → H.dartSeq w2 x2 t ≠ (w1, x1) := by
    intro t ht0 htp e
    apply hpmin (j + t) (by omega) (by omega)
    rw [H.ins_dartSeq_add, hj]; exact e
  have hseq1 := dft_insSeq hr1 h12 n12 (H.adj_symm hw2) hm1 hmin1
  have hd3 : H1.dartSeq x1 x2 (k - j) = (w3, x3) := by
    rw [hseq1 (k - j) (by omega) (by omega)]
    have := H.ins_dartSeq_add w1 x1 j (k - j)
    rw [hj, Nat.add_sub_cancel' hjk.le, hk] at this
    exact this.symm
  have hd1 : H1.dartSeq x1 x2 (p - j) = (w1, x1) := by
    rw [hseq1 (p - j) (by omega) le_rfl, hm1]
  have hf2 : H1.DartOnFace w3 x3 w1 x1 := by
    refine ⟨p - k, ?_⟩
    have := H1.ins_dartSeq_add x1 x2 (k - j) (p - k)
    rw [hd3, show k - j + (p - k) = p - j by omega, hd1] at this
    exact this.symm
  have n31 : ¬ H1.adj x3 x1 := by
    rw [hA1]
    rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact n13 (H.adj_symm h)
    · exact h13 h.symm
    · exact h23 h.symm
  have hx1w1 : H1.adj x1 w1 := (hA1 _ _).2 (Or.inl (H.adj_symm hw1))
  have hx3w3 : H1.adj x3 w3 := (hA1 _ _).2 (Or.inl (H.adj_symm hw3))
  obtain ⟨H2, hv2, ha2, hr2⟩ := H1.dft_exists_ins (Ne.symm h13) n31 hx3w3 hx1w1 hf2
  have hA2 : ∀ u v, H2.adj u v ↔ H1.adj u v ∨ (u = x3 ∧ v = x1) ∨ (u = x1 ∧ v = x3) :=
    fun u v => Iff.of_eq (congrFun (congrFun ha2 u) v)
  have hstep : H1.dartSeq w1 x1 1 = (x1, x2) := by
    show (x1, H1.rot x1 w1) = (x1, x2)
    rw [hr1, insRot_a_a']
  have hex2 : ∃ m, 0 < m ∧ H1.dartSeq w1 x1 m = (w3, x3) := by
    refine ⟨1 + (k - j), by omega, ?_⟩
    rw [H1.ins_dartSeq_add, hstep]; exact hd3
  obtain ⟨m2, ⟨hm20, hm2⟩, hmin2⟩ : ∃ m, (0 < m ∧ H1.dartSeq w1 x1 m = (w3, x3)) ∧
      ∀ t, 0 < t → t < m → H1.dartSeq w1 x1 t ≠ (w3, x3) :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun t ht0 htm e => Nat.find_min hex2 htm ⟨ht0, e⟩⟩
  have hseq2 := dft_insSeq hr2 (Ne.symm h13) n31 hx1w1 hm2 hmin2
  have hf3 : H2.DartOnFace x1 x2 w3 x3 := by
    refine ⟨m2 - 1, ?_⟩
    have := H2.ins_dartSeq_add x3 x1 1 (m2 - 1)
    rw [hseq2 1 le_rfl (by omega), hstep, show 1 + (m2 - 1) = m2 by omega,
      hseq2 m2 (by omega) le_rfl, hm2] at this
    exact this.symm
  have n23' : ¬ H2.adj x2 x3 := by
    rw [hA2, hA1]
    rintro ((h | ⟨h, -⟩ | ⟨-, h⟩) | ⟨h, -⟩ | ⟨h, -⟩)
    · exact n23 h
    · exact h12 h.symm
    · exact h13 h.symm
    · exact h23 h
    · exact h12 h.symm
  have hx2x1 : H2.adj x2 x1 := (hA2 _ _).2 (Or.inl ((hA1 _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hx3w3' : H2.adj x3 w3 := (hA2 _ _).2 (Or.inl hx3w3)
  obtain ⟨H3, hv3, ha3, -⟩ := H2.dft_exists_ins h23 n23' hx2x1 hx3w3' hf3
  refine ⟨H3, hv3.trans (hv2.trans hv1), fun u v => ?_⟩
  refine (Iff.of_eq (congrFun (congrFun ha3 u) v)).trans ?_
  show H2.adj u v ∨ (u = x2 ∧ v = x3) ∨ (u = x3 ∧ v = x2) ↔ _
  rw [hA2, hA1]
  exact dft_tri_iff h12 h13 h23
theorem exists_addTriangle (H : PGraph V) {a b x1 x2 x3 : V} (hab : H.adj a b)
    (h1 : H.OnFace a b x1) (h2 : H.OnFace a b x2) (h3 : H.OnFace a b x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (n12 : ¬ H.adj x1 x2) (n13 : ¬ H.adj x1 x3) (n23 : ¬ H.adj x2 x3) :
    ∃ H' : PGraph V, H'.verts = H.verts ∧ ∀ u v, H'.adj u v ↔
      (H.adj u v ∨ (u ≠ v ∧ (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3))) := by
  obtain ⟨w1, hw1, f1⟩ := dft_onFace_enter H hab h1
  obtain ⟨w2, -, f2⟩ := dft_onFace_enter H hab h2
  obtain ⟨w3, -, f3⟩ := dft_onFace_enter H hab h3
  obtain ⟨j0, hj0⟩ := H.ins_dartOnFace_trans (H.ins_dartOnFace_symm hab f1) f2
  obtain ⟨k0, hk0⟩ := H.ins_dartOnFace_trans (H.ins_dartOnFace_symm hab f1) f3
  have hex := H.ins_dartSeq_period hw1
  obtain ⟨p, ⟨hp0, hp⟩, hpmin⟩ : ∃ p, (0 < p ∧ H.dartSeq w1 x1 p = (w1, x1)) ∧
      ∀ t, 0 < t → t < p → H.dartSeq w1 x1 t ≠ (w1, x1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht0 htp e => Nat.find_min hex htp ⟨ht0, e⟩⟩
  have hj : H.dartSeq w1 x1 (j0 % p) = (w2, x2) := (H.ins_dartSeq_mod hp j0).symm.trans hj0
  have hk : H.dartSeq w1 x1 (k0 % p) = (w3, x3) := (H.ins_dartSeq_mod hp k0).symm.trans hk0
  have hjp : j0 % p < p := Nat.mod_lt _ hp0
  have hkp : k0 % p < p := Nat.mod_lt _ hp0
  have hjne : j0 % p ≠ 0 := by
    intro e
    rw [e] at hj
    exact h12 (Prod.mk.inj (show (w1, x1) = (w2, x2) from hj)).2
  have hkne : k0 % p ≠ 0 := by
    intro e
    rw [e] at hk
    exact h13 (Prod.mk.inj (show (w1, x1) = (w3, x3) from hk)).2
  have hjk : j0 % p ≠ k0 % p := by
    intro e
    rw [e, hk] at hj
    exact h23 (Prod.mk.inj hj).2.symm
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · exact dft_core H hw1 hp hpmin (Nat.pos_of_ne_zero hjne) hlt hkp hj hk h12 h13 h23 n12 n13 n23
  · obtain ⟨H', hv, hadj⟩ := dft_core H hw1 hp hpmin (Nat.pos_of_ne_zero hkne) hlt hjp hk hj
      h13 h12 h23.symm n13 n12 (fun h => n23 (H.adj_symm h))
    exact ⟨H', hv, fun u v => (hadj u v).trans (by tauto)⟩
end PGraph
end GNW
end

-- === MOD 142: GNW.DiscFourFace ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (Γ : PGraph V)
public noncomputable def attData (C X : Finset V) (hC : C ⊆ Γ.verts) (hX : X ⊆ Γ.verts)
    (hN : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∪ X) : Γ.SubData where
  W := C ∪ X
  K u v := Γ.adj u v ∧ (u ∈ C ∨ v ∈ C)
  K_symm := fun ⟨h, h'⟩ => ⟨Γ.adj_symm h, h'.symm⟩
  K_adj := fun h => h.1
  K_mem := by
    rintro u v ⟨h, hu | hv⟩
    · exact Finset.mem_union_left _ hu
    · exact hN v hv u (Γ.adj_symm h)
  W_sub := Finset.union_subset hC hX
lemma attF_merged_dartSeq (D : Γ.SubData) {u0 v0 a b : V} (h : Γ.Merged D u0 v0 a b) (n : ℕ) :
    Γ.Merged D u0 v0 (Γ.dartSeq a b n).1 (Γ.dartSeq a b n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact Merged.step ih
lemma attF_merged_unstep (D : Γ.SubData) {u0 v0 a b : V} (hab : Γ.adj a b)
    (h : Γ.Merged D u0 v0 b (Γ.rot b a)) : Γ.Merged D u0 v0 a b := by
  obtain ⟨p, hp, hpe⟩ := Γ.dartSeq_periodic hab
  have h1 := Γ.attF_merged_dartSeq D h (p - 1)
  have he : Γ.dartSeq b (Γ.rot b a) (p - 1) = (a, b) := by
    have := Γ.dartSeq_shift a b 1 (p - 1)
    rw [show 1 + (p - 1) = p by omega, hpe] at this
    exact this.symm
  rw [he] at h1
  exact h1
lemma attF_merged_fwd (D : Γ.SubData) {u0 v0 z u : V} (hu : Γ.Merged D u0 v0 u z) :
    ∀ j, 0 < j → (∀ i, 0 < i → i < j → ¬ D.K z ((Γ.rot z)^[i] u)) →
      Γ.Merged D u0 v0 z ((Γ.rot z)^[j] u) := by
  intro j
  induction j with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ j ih =>
    intro _ hK
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; exact Merged.step hu
    · have h1 := ih hj (fun i hi _ => hK i hi (by omega))
      have h2 := Merged.cross h1 (hK j hj (by omega))
      rw [Function.iterate_succ_apply']
      exact Merged.step h2
lemma attF_merged_bwd (D : Γ.SubData) {u0 v0 z u : V} (hzu : Γ.adj z u) :
    ∀ j, 0 < j → (∀ i, 0 < i → i < j → ¬ D.K z ((Γ.rot z)^[i] u)) →
      Γ.Merged D u0 v0 z ((Γ.rot z)^[j] u) → Γ.Merged D u0 v0 u z := by
  intro j
  induction j with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ j ih =>
    intro _ hK hm
    rw [Function.iterate_succ_apply'] at hm
    have hw : Γ.adj z ((Γ.rot z)^[j] u) := Γ.rot_iterate_adj hzu j
    have h1 := Γ.attF_merged_unstep D (Γ.adj_symm hw) hm
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; exact h1
    · have hnK : ¬ D.K ((Γ.rot z)^[j] u) z := fun h => hK j hj (by omega) (D.K_symm h)
      exact ih hj (fun i hi _ => hK i hi (by omega)) (Merged.cross h1 hnK)
lemma attF_merged_free (D : Γ.SubData) {u0 v0 z u : V} (hu : Γ.Merged D u0 v0 u z)
    (huz : Γ.adj u z) (hfree : ∀ w, ¬ D.K z w) {w : V} (hw : Γ.adj z w) :
    Γ.Merged D u0 v0 z w := by
  obtain ⟨n, hn⟩ := Γ.rot_orbit (Γ.adj_symm huz) hw
  obtain ⟨p, hp, hpu⟩ := Γ.rot_period (Γ.adj_symm huz)
  have := Γ.attF_merged_fwd D hu (n + p) (by omega) (fun i _ _ => hfree _)
  rwa [Function.iterate_add_apply, hpu, hn] at this
lemma attF_reachIn_lift (Q : PGraph V) {A B : Set V} (hstep : ∀ a b, Γ.adjIn A a b → Q.adjIn B a b)
    {u v : V} (h : Γ.ReachIn A u v) : Q.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hstep _ _ hbc)
private lemma attF_bool_absurd {a : Bool} (h : a = !a) : False := by
  revert h; cases a <;> decide
private lemma attF_bool_eq {a b c : Bool} (h1 : a ≠ c) (h2 : a = !b) : b = c := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> decide
section attFside
variable {Γ} {E : V → V → Prop} {s : V → V → Bool}
  (hface : ∀ {u v}, Γ.adj u v → s v (Γ.rot v u) = s u v)
  (hflip : ∀ {u v}, Γ.adj u v → (s u v ≠ s v u ↔ E u v))
include hflip in
lemma attF_side_symm {x y : V} (h : Γ.adj x y) (hE : ¬ E x y) : s y x = s x y := by
  by_contra hne; exact hE ((hflip h).1 (Ne.symm hne))
include hflip in
lemma attF_side_neg {x y : V} (h : Γ.adj x y) (hE : E x y) : s y x = !s x y := by
  have h1 := (hflip h).2 hE
  revert h1; cases s x y <;> cases s y x <;> decide
include hface hflip in
lemma attF_side_const {x y w : V} (hy : Γ.adj x y) (hw : Γ.adj x w)
    (hx : ∀ w, Γ.adj x w → ¬ E x w) : s x w = s x y := by
  obtain ⟨n, rfl⟩ := Γ.rot_orbit hy hw
  clear hw
  induction n with
  | zero => rfl
  | succ n ih =>
    have hadj := Γ.rot_iterate_adj hy n
    rw [Function.iterate_succ_apply', hface (Γ.adj_symm hadj),
      attF_side_symm hflip hadj (hx _ hadj)]
    exact ih
include hface hflip in
lemma attF_side_arc {z y y' : V} (hzy : Γ.adj z y) (hzy' : Γ.adj z y') (hne : y ≠ y')
    (hE : ∀ w, E z w ↔ (w = y ∨ w = y')) :
    ∃ n, 0 < n ∧ (Γ.rot z)^[n] y = y' ∧ (∀ j, 0 < j → j < n → ¬ E z ((Γ.rot z)^[j] y)) ∧
      ∀ j, 0 < j → j ≤ n → s z ((Γ.rot z)^[j] y) = !s z y := by
  obtain ⟨p, hp, hpy⟩ := Γ.rot_period hzy
  have hex : ∃ n, 0 < n ∧ E z ((Γ.rot z)^[n] y) :=
    ⟨p, hp, by rw [hpy]; exact (hE y).2 (Or.inl rfl)⟩
  have hn : 0 < Nat.find hex ∧ E z ((Γ.rot z)^[Nat.find hex] y) := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < Nat.find hex → ¬ E z ((Γ.rot z)^[j] y) :=
    fun j hj hjn hEj => Nat.find_min hex hjn ⟨hj, hEj⟩
  have hval : ∀ j, 0 < j → j ≤ Nat.find hex → s z ((Γ.rot z)^[j] y) = !s z y := by
    intro j
    induction j with
    | zero => intro h; exact absurd h (lt_irrefl 0)
    | succ j ih =>
      intro _ hjn
      have hadj := Γ.rot_iterate_adj hzy j
      rw [Function.iterate_succ_apply', hface (Γ.adj_symm hadj)]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        exact attF_side_neg hflip hzy ((hE y).2 (Or.inl rfl))
      · rw [attF_side_symm hflip hadj (hmin j hj (by omega))]
        exact ih hj (by omega)
  refine ⟨Nat.find hex, hn.1, ?_, hmin, hval⟩
  rcases (hE _).1 hn.2 with h | h
  · exfalso
    obtain ⟨k, hk⟩ := Γ.rot_orbit hzy hzy'
    have hper : Function.IsPeriodicPt (Γ.rot z) (Nat.find hex) y := h
    have hk' : (Γ.rot z)^[k % Nat.find hex] y = y' := by
      rw [hper.iterate_mod_apply]; exact hk
    rcases Nat.eq_zero_or_pos (k % Nat.find hex) with h0 | h0
    · rw [h0] at hk'; exact hne hk'
    · exact hmin _ h0 (Nat.mod_lt _ hn.1) ((hE _).2 (Or.inr hk'))
  · exact h
end attFside
theorem attach_sameFace (C X : Finset V) (hC : C ⊆ Γ.verts) (hX : X ⊆ Γ.verts)
    (hN : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∪ X) (hCX : Disjoint C X)
    (hCconn : ∀ c ∈ C, ∀ c' ∈ C, Γ.ReachIn ↑C c c')
    (hXC : ∀ x ∈ X, ∃ c ∈ C, Γ.adj x c) (hXne : X.Nonempty)
    (E : V → V → Prop) (hEs : ∀ {u v}, E u v → E v u) (hEadj : ∀ {u v}, E u v → Γ.adj u v)
    (hEv : ∀ v, Even (Γ.verts.filter (fun u => E v u)).card)
    (hEC : ∀ {u v}, E u v → u ∉ C)
    (r r0 : V) (hr0 : Γ.adj r r0) (hrC : r ∉ C) (hrN : ∀ w, Γ.adj r w → w ∉ C)
    (hdeg : ∀ z, Relation.ReflTransGen E r z → z ≠ r → (∃ w ∈ C, Γ.adj z w) →
      ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, E z w ↔ (w = y1 ∨ w = y2))
    (hXr : ∀ x ∈ X, Relation.ReflTransGen E r x ∨ Γ.adj r x) :
    ∃ a b, (Γ.restrict (Γ.attData C X hC hX hN)).adj a b ∧
      ∀ x ∈ X, (Γ.restrict (Γ.attData C X hC hX hN)).OnFace a b x := by
  set D := Γ.attData C X hC hX hN with hD
  have hKD : ∀ a b, D.K a b ↔ (Γ.adj a b ∧ (a ∈ C ∨ b ∈ C)) := fun _ _ => Iff.rfl
  have hnK : ∀ {u v}, u ∉ C → v ∉ C → ¬ D.K u v := by
    intro u v hu hv hK
    rcases ((hKD u v).1 hK).2 with h | h
    · exact hu h
    · exact hv h
  have hEK : ∀ {u v}, E u v → ¬ D.K u v := fun h => hnK (hEC h) (hEC (hEs h))
  have hfreeK : ∀ z, z ∉ C → ¬ (∃ w ∈ C, Γ.adj z w) → ∀ w, ¬ D.K z w := by
    intro z hz hzw w hK
    obtain ⟨hadj, h | h⟩ := (hKD z w).1 hK
    · exact hz h
    · exact hzw ⟨w, h, hadj⟩
  obtain ⟨s, hface, hflip⟩ := Γ.jordan E hEs hEadj hEv
  obtain ⟨x0, hx0⟩ := hXne
  obtain ⟨c0, hc0, hx0c0⟩ := hXC x0 hx0
  have hnoE : ∀ c ∈ C, ∀ w, Γ.adj c w → ¬ E c w := fun c hc w _ h => hEC h hc
  have hσC' : ∀ c, Γ.ReachIn ↑C c0 c → ∀ w, Γ.adj c w → s c w = s c0 x0 := by
    intro c hr
    unfold ReachIn at hr
    induction hr with
    | refl =>
      intro w hw
      exact attF_side_const hface hflip (Γ.adj_symm hx0c0) hw (hnoE c0 hc0)
    | @tail b c' _ hbc ih =>
      intro w hw
      have hbC : b ∈ C := hbc.2.1
      have hc'C : c' ∈ C := hbc.2.2
      rw [attF_side_const hface hflip (Γ.adj_symm hbc.1) hw (hnoE c' hc'C),
        attF_side_symm hflip hbc.1 (hnoE b hbC c' hbc.1)]
      exact ih c' hbc.1
  have hσN : ∀ z w, w ∈ C → Γ.adj z w → s z w = s c0 x0 := by
    intro z w hw hzw
    rw [attF_side_symm hflip (Γ.adj_symm hzw) (hnoE w hw z (Γ.adj_symm hzw))]
    exact hσC' w (hCconn c0 hc0 w hw) z (Γ.adj_symm hzw)
  have key3 : ∀ z y1 y2, z ∉ C → y1 ≠ y2 → (∀ w, E z w ↔ (w = y1 ∨ w = y2)) →
      Γ.Merged D r r0 y1 z → Γ.Merged D r r0 z y2 := by
    intro z y1 y2 hz hne hE h1
    have hE1 : E z y1 := (hE y1).2 (Or.inl rfl)
    have hE2 : E z y2 := (hE y2).2 (Or.inr rfl)
    have ha1 := hEadj hE1
    have ha2 := hEadj hE2
    have hE' : ∀ w, E z w ↔ (w = y2 ∨ w = y1) := fun w => (hE w).trans Or.comm
    obtain ⟨n1, hn1, hy12, -, hv1⟩ := attF_side_arc hface hflip ha1 ha2 hne hE
    obtain ⟨n2, hn2, hy21, -, hv2⟩ := attF_side_arc hface hflip ha2 ha1 (Ne.symm hne) hE'
    have hKs : ∀ w, D.K z w → s z w = s c0 x0 := by
      intro w hK
      obtain ⟨hadj, h | h⟩ := (hKD z w).1 hK
      · exact absurd h hz
      · exact hσN z w h hadj
    by_cases hσ : s z y1 = s c0 x0
    · have := Γ.attF_merged_fwd D h1 n1 hn1 (fun i hi hin hK => by
        have h1' := hv1 i hi hin.le
        rw [hKs _ hK, ← hσ] at h1'
        exact attF_bool_absurd h1')
      rwa [hy12] at this
    · have h21 : s z y2 = s c0 x0 := by
        have h' := hv2 n2 hn2 le_rfl
        rw [hy21] at h'
        exact attF_bool_eq hσ h'
      have hm : Γ.Merged D r r0 z ((Γ.rot z)^[n2] y2) := by
        rw [hy21]; exact Merged.cross h1 (hEK (hEs hE1))
      have := Γ.attF_merged_bwd D ha2 n2 hn2 (fun i hi hin hK => by
        have h2' := hv2 i hi hin.le
        rw [hKs _ hK, ← h21] at h2'
        exact attF_bool_absurd h2') hm
      exact Merged.cross this (hEK (hEs hE2))
  have hr0' : Γ.Merged D r r0 r0 r := Merged.cross Merged.base (hnK hrC (hrN r0 hr0))
  have hfr : ∀ w, ¬ D.K r w := hfreeK r hrC (fun ⟨w, hw, hrw⟩ => hrN w hrw hw)
  have hreach : ∀ z, Relation.ReflTransGen E r z → ∀ y, E z y → Γ.Merged D r r0 y z := by
    intro z hz
    induction hz with
    | refl =>
      intro y hy
      exact Merged.cross (Γ.attF_merged_free D hr0' (Γ.adj_symm hr0) hfr (hEadj hy)) (hEK hy)
    | @tail z' z hz' hE ih =>
      intro y hy
      have hzz' : Γ.Merged D r r0 z' z := Merged.cross (ih z hE) (hEK (hEs hE))
      have hzC : z ∉ C := hEC (hEs hE)
      by_cases hc : ∃ w ∈ C, Γ.adj z w
      · have hzr : z ≠ r := by
          rintro rfl
          obtain ⟨w, hw, hrw⟩ := hc
          exact hrN w hrw hw
        obtain ⟨y1, y2, h12, hiff⟩ := hdeg z (Relation.ReflTransGen.tail hz' hE) hzr hc
        by_cases hyz : y = z'
        · rw [hyz]; exact hzz'
        · have hz'1 := (hiff z').1 (hEs hE)
          have hy1 := (hiff y).1 hy
          have hiff' : ∀ w, E z w ↔ (w = z' ∨ w = y) := by
            intro w
            rw [hiff w]
            rcases hz'1 with h1 | h1 <;> rcases hy1 with h2 | h2 <;> subst h1 <;> subst h2 <;>
              first | exact absurd rfl hyz | tauto
          exact Merged.cross (key3 z z' y hzC (Ne.symm hyz) hiff' hzz') (hEK hy)
      · exact Merged.cross
          (Γ.attF_merged_free D hzz' (hEadj hE) (hfreeK z hzC hc) (hEadj hy)) (hEK hy)
  have hhead : ∀ x ∈ X, ∃ u, Γ.Merged D r r0 u x := by
    intro x hx
    rcases hXr x hx with h | h
    · rcases Relation.ReflTransGen.cases_tail h with h' | ⟨z', -, hE⟩
      · exfalso
        obtain ⟨c, hc, hxc⟩ := hXC x hx
        rw [h'] at hxc
        exact hrN c hxc hc
      · exact ⟨z', hreach x h z' (hEs hE)⟩
    · exact ⟨r, Γ.attF_merged_free D hr0' (Γ.adj_symm hr0) hfr h⟩
  obtain ⟨u, hu⟩ := hhead x0 hx0
  have hux : Γ.adj u x0 := Γ.merged_adj D hr0 hu
  have hKx0 : D.K x0 c0 := (hKD x0 c0).2 ⟨hx0c0, Or.inr hc0⟩
  have hex : ∃ k, 0 < k ∧ D.K x0 ((Γ.rot x0)^[k] u) := by
    obtain ⟨n, hn⟩ := Γ.rot_orbit (Γ.adj_symm hux) hx0c0
    obtain ⟨p, hp, hpu⟩ := Γ.rot_period (Γ.adj_symm hux)
    refine ⟨n + p, by omega, ?_⟩
    rw [Function.iterate_add_apply, hpu, hn]; exact hKx0
  have hab : D.K x0 ((Γ.rot x0)^[Nat.find hex] u) := (Nat.find_spec hex).2
  have h1 := Γ.merged_subRot D hu hex
  refine ⟨x0, (Γ.rot x0)^[Nat.find hex] u, hab, ?_⟩
  intro x hx
  obtain ⟨u', hu'⟩ := hhead x hx
  obtain ⟨c, hc, hxc⟩ := hXC x hx
  have hW : ∀ y, y ∈ C ∪ X → y ∈ (↑D.W : Set V) := fun y hy => hy
  have hconn : (Γ.restrict D).ReachIn ↑D.W x0 x := by
    have h2 : (Γ.restrict D).ReachIn ↑D.W c0 c :=
      Γ.attF_reachIn_lift (Γ.restrict D) (fun a b ⟨hab, ha, hb⟩ =>
        ⟨(hKD a b).2 ⟨hab, Or.inl ha⟩, hW a (Finset.mem_union_left _ ha),
          hW b (Finset.mem_union_left _ hb)⟩) (hCconn c0 hc0 c hc)
    have h3 : (Γ.restrict D).adjIn ↑D.W x0 c0 :=
      ⟨hKx0, hW x0 (Finset.mem_union_right _ hx0), hW c0 (Finset.mem_union_left _ hc0)⟩
    have h4 : (Γ.restrict D).adjIn ↑D.W c x :=
      ⟨(hKD c x).2 ⟨Γ.adj_symm hxc, Or.inl hc⟩, hW c (Finset.mem_union_left _ hc),
        hW x (Finset.mem_union_right _ hx)⟩
    exact (Relation.ReflTransGen.head h3 h2).tail h4
  exact Γ.merged_onFace D hr0 hab h1 hu' (hW x (Finset.mem_union_right _ hx))
    ⟨c, (hKD x c).2 ⟨hxc, Or.inr hc⟩⟩ hconn
end PGraph
end GNW
end

-- === MOD 143: GNW.DiscFourLink ===
section
open Classical
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
include K in
lemma mapSimple : M.IsSimple := ⟨K.noLoop, K.noMulti⟩
lemma lnk_vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by
  simp [tDart, ω, CMap.vert_σ_pow]
lemma lnk_t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (K.lnk_vert_tDart i)
lemma lnk_t_inj : Function.Injective K.t := fun i j h => K.term_inj i j h
lemma lnk_tDart_inj : Function.Injective K.tDart :=
  fun i j h => K.term_inj i j (congrArg M.head h)
lemma lnk_exists_tDart {d : D} (hd : M.vert d = K.ω) : ∃ i, K.tDart i = d := by
  have hsub : Finset.univ.image K.tDart ⊆ Finset.univ.filter fun d => M.vert d = M.vert K.x0 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    simpa [ω] using K.lnk_vert_tDart i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [K.deg_ω, Finset.card_image_of_injective _ K.lnk_tDart_inj]; simp)
  have : d ∈ Finset.univ.image K.tDart := by rw [heq]; simpa [ω] using hd
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
  exact ⟨i, hi⟩
lemma adj_ω_eq_t {w : M.Vertex} (h : M.Adj K.ω w) : ∃ i, w = K.t i := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨i, rfl⟩ := K.lnk_exists_tDart hd
  exact ⟨i, rfl⟩
lemma adj_ω_t (i : Fin K.n) : M.Adj K.ω (K.t i) := ⟨K.tDart i, K.lnk_vert_tDart i, rfl⟩
public def linkE (P : Pairing K.n) (F : Finset D) (u v : M.Vertex) : Prop :=
  (∃ d ∈ F, M.vert d = u ∧ M.head d = v) ∨ (u = K.ω ∧ ∃ i, P.π i ≠ i ∧ v = K.t i) ∨
    (v = K.ω ∧ ∃ i, P.π i ≠ i ∧ u = K.t i)
variable {K} {P : Pairing K.n} {F : Finset D}
lemma lnk_degIn_pos {d : D} (hd : d ∈ F) : M.degIn F (M.vert d) ≠ 0 := by
  unfold CMap.degIn
  exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hd, rfl⟩)
lemma lnk_exists_of_degIn {v : M.Vertex} (h : M.degIn F v ≠ 0) : ∃ d ∈ F, M.vert d = v := by
  unfold CMap.degIn at h
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2⟩
lemma lnk_eq_of_deg_le_one {v : M.Vertex} (h : M.degIn F v ≤ 1) {d e : D} (hd : d ∈ F)
    (hdv : M.vert d = v) (he : e ∈ F) (hev : M.vert e = v) : d = e :=
  Finset.card_le_one.1 h d (Finset.mem_filter.2 ⟨hd, hdv⟩) e (Finset.mem_filter.2 ⟨he, hev⟩)
omit [Fintype D] [DecidableEq D] in
lemma lnk_fReach_symm (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, M.head_α d⟩ ih
lemma lnk_head_ne_ω (hF : K.IsLinkage P F) {d : D} (hd : d ∈ F) : M.head d ≠ K.ω :=
  hF.avoid _ (hF.α_mem d hd)
lemma lnk_degIn_ω (hF : K.IsLinkage P F) : M.degIn F K.ω = 0 := by
  unfold CMap.degIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd h
  exact hF.avoid d hd h
lemma not_sel_ω (hF : K.IsLinkage P F) : ¬ K.Sel F K.ω := by
  rintro (h | ⟨i, hi⟩)
  · exact h (lnk_degIn_ω hF)
  · exact K.lnk_t_ne_ω i hi.symm
lemma linkE_symm (hF : K.IsLinkage P F) {u v : M.Vertex} (h : K.linkE P F u v) :
    K.linkE P F v u := by
  rcases h with ⟨d, hd, rfl, rfl⟩ | ⟨rfl, i, hi, rfl⟩ | ⟨rfl, i, hi, rfl⟩
  · exact Or.inl ⟨M.α d, hF.α_mem d hd, rfl, M.head_α d⟩
  · exact Or.inr (Or.inr ⟨rfl, i, hi, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
lemma linkE_adj {u v : M.Vertex} (h : K.linkE P F u v) : M.Adj u v := by
  rcases h with ⟨d, -, rfl, rfl⟩ | ⟨rfl, i, -, rfl⟩ | ⟨rfl, i, -, rfl⟩
  · exact ⟨d, rfl, rfl⟩
  · exact K.adj_ω_t i
  · exact CMap.adj_symm (K.adj_ω_t i)
lemma lnk_fReach_linkE {v w : M.Vertex} (h : M.FReach F v w) :
    Relation.ReflTransGen (K.linkE P F) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (Or.inl hst)
lemma lnk_nbr_ω (hF : K.IsLinkage P F) :
    (Finset.univ.filter fun u => K.linkE P F K.ω u) =
      (Finset.univ.filter fun i => P.π i ≠ i).image K.t := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro (⟨d, hd, hdv, -⟩ | ⟨-, i, hi, rfl⟩ | ⟨rfl, i, -, h⟩)
    · exact absurd hdv (hF.avoid d hd)
    · exact ⟨i, hi, rfl⟩
    · exact absurd h.symm (K.lnk_t_ne_ω i)
  · rintro ⟨i, hi, rfl⟩
    exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
lemma lnk_even_ω (hF : K.IsLinkage P F) :
    Even ((Finset.univ.filter fun u => K.linkE P F K.ω u).card) := by
  rw [lnk_nbr_ω hF, Finset.card_image_of_injective _ K.lnk_t_inj]
  have h2 := Equiv.Perm.two_dvd_card_support (σ := Function.Involutive.toPerm P.π P.invol)
    (by
      refine Equiv.Perm.ext fun x => ?_
      rw [sq, Equiv.Perm.mul_apply]
      exact P.invol x)
  have hs : (Finset.univ.filter fun i => P.π i ≠ i) =
      (Function.Involutive.toPerm P.π P.invol).support := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_support]
    exact Iff.rfl
  rw [hs]
  exact even_iff_two_dvd.2 h2
lemma lnk_card_ne_ω (hF : K.IsLinkage P F) {v : M.Vertex} (hv : v ≠ K.ω) :
    (Finset.univ.filter fun u => K.linkE P F v u).card = 0 ∨
      (Finset.univ.filter fun u => K.linkE P F v u).card = 2 := by
  by_cases ht : ∃ i, v = K.t i
  · obtain ⟨i, rfl⟩ := ht
    have hdeg := hF.deg_t i
    by_cases hπ : P.π i = i
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hu
      rcases hu with ⟨d, hd, hdv, -⟩ | ⟨h, -⟩ | ⟨-, j, hj, hji⟩
      · have := lnk_degIn_pos (M := M) hd
        rw [hdv, hdeg] at this
        simp only [hπ, ↓reduceIte] at this
        exact this rfl
      · exact hv h
      · obtain rfl := K.lnk_t_inj hji
        exact hj hπ
    · right
      simp only [hπ, ↓reduceIte] at hdeg
      obtain ⟨d, hd, hdv⟩ :=
        lnk_exists_of_degIn (show M.degIn F (K.t i) ≠ 0 by rw [hdeg]; exact one_ne_zero)
      have huniq : ∀ e ∈ F, M.vert e = K.t i → e = d := fun e he hev =>
        lnk_eq_of_deg_le_one hdeg.le he hev hd hdv
      have hS : (Finset.univ.filter fun u => K.linkE P F (K.t i) u) = {M.head d, K.ω} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (⟨e, he, hev, rfl⟩ | ⟨h, -⟩ | ⟨rfl, -⟩)
          · left; rw [huniq e he hev]
          · exact absurd h (K.lnk_t_ne_ω i)
          · right; rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨d, hd, hdv, rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, i, hπ, rfl⟩)
      rw [hS]
      exact Finset.card_pair_eq_two_iff.2 (lnk_head_ne_ω hF hd)
  · simp only [not_exists] at ht
    have hS : (Finset.univ.filter fun u => K.linkE P F v u) =
        (F.filter fun d => M.vert d = v).image M.head := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro (⟨d, hd, hdv, rfl⟩ | ⟨h, -⟩ | ⟨-, i, -, h⟩)
        · exact ⟨d, ⟨hd, hdv⟩, rfl⟩
        · exact absurd h hv
        · exact absurd h (ht i)
      · rintro ⟨d, ⟨hd, hdv⟩, rfl⟩
        exact Or.inl ⟨d, hd, hdv, rfl⟩
    have hc : ((F.filter fun d => M.vert d = v).image M.head).card = M.degIn F v := by
      rw [Finset.card_image_of_injOn]
      · rfl
      · intro d hd e he h
        exact K.noMulti _ _ ((Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2.trans
          (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2.symm) h
    rw [hS, hc]
    have h1 := hF.deg_le v
    have h2 := hF.deg_ne_one v ht
    omega
lemma linkE_even (hF : K.IsLinkage P F) (v : M.Vertex) :
    Even ((Finset.univ.filter fun u => K.linkE P F v u).card) := by
  by_cases hv : v = K.ω
  · subst hv
    exact lnk_even_ω hF
  · rcases lnk_card_ne_ω hF hv with h | h
    · rw [h]; exact ⟨0, rfl⟩
    · rw [h]; exact ⟨1, rfl⟩
lemma linkE_sel (hF : K.IsLinkage P F) {u v : M.Vertex} (h : K.linkE P F u v) :
    K.Sel F u ∨ u = K.ω := by
  rcases h with ⟨d, hd, rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, i, -, rfl⟩
  · exact Or.inl (Or.inl (lnk_degIn_pos hd))
  · exact Or.inr rfl
  · exact Or.inl (Or.inr ⟨i, rfl⟩)
lemma linkE_deg2 (hF : K.IsLinkage P F) {z : M.Vertex} (hz : z ≠ K.ω)
    (h : ∃ w, K.linkE P F z w) :
    ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, K.linkE P F z w ↔ (w = y1 ∨ w = y2) := by
  obtain ⟨w, hw⟩ := h
  have hne : (Finset.univ.filter fun u => K.linkE P F z u).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
  have h2 : (Finset.univ.filter fun u => K.linkE P F z u).card = 2 := by
    rcases lnk_card_ne_ω hF hz with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨y1, y2, hy, hS⟩ := Finset.card_eq_two.1 h2
  refine ⟨y1, y2, hy, fun x => ?_⟩
  have hm : x ∈ (Finset.univ.filter fun u => K.linkE P F z u) ↔
      x ∈ ({y1, y2} : Finset M.Vertex) := by rw [hS]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] using hm
lemma linkE_reach (hF : K.IsLinkage P F) {x : M.Vertex} (hx : K.Sel F x) :
    Relation.ReflTransGen (K.linkE P F) K.ω x ∨ M.Adj K.ω x := by
  by_cases ht : ∃ i, x = K.t i
  · obtain ⟨i, rfl⟩ := ht
    by_cases hπ : P.π i = i
    · exact Or.inr (K.adj_ω_t i)
    · exact Or.inl (Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, i, hπ, rfl⟩)))
  simp only [not_exists] at ht
  have hdeg : M.degIn F x ≠ 0 := by
    rcases hx with h | ⟨i, hi⟩
    · exact h
    · exact absurd hi (ht i)
  obtain ⟨d, hd, rfl⟩ := lnk_exists_of_degIn hdeg
  obtain ⟨i, hi⟩ := hF.noCycle d hd
  rcases Relation.ReflTransGen.cases_tail hi with h | ⟨c, -, e, he, -, hec⟩
  · exact absurd h.symm (ht i)
  · have hdeg' : M.degIn F (K.t i) ≠ 0 := by
      have := lnk_degIn_pos (M := M) (hF.α_mem e he)
      rwa [CMap.vert_α, hec] at this
    have hπ : P.π i ≠ i := by
      intro hπ
      apply hdeg'
      rw [hF.deg_t i]
      simp only [hπ, ↓reduceIte]
    have hstep : K.linkE P F K.ω (K.t i) := Or.inr (Or.inl ⟨rfl, i, hπ, rfl⟩)
    exact Or.inl (Relation.ReflTransGen.head hstep
      (lnk_fReach_linkE (lnk_fReach_symm hF.α_mem hi)))
end Disc
end GNW
end

-- === MOD 144: GNW.DiscFourMain ===
section
open Classical
namespace GNW
lemma induceCompl_reach_of_step {V0 : Type*} (G : SimpleGraph V0) (S : Set V0) (Q : V0 → Prop)
    {x y : V0} (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ) (hQx : Q x)
    (hstep : ∀ u v, Q u → u ∉ S → v ∉ S → G.Adj u v → Q v)
    (hr : (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩) : Q y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ z : ↥Sᶜ, Relation.ReflTransGen (G.induce Sᶜ).Adj ⟨x, hx⟩ z → Q z.1 := by
    intro z hz
    induction hz with
    | refl => exact hQx
    | @tail b c _ hbc ih => exact hstep b.1 c.1 ih b.2 c.2 hbc
  exact key _ hr
lemma mem_union_classical {V : Type*} {C X : Finset V} {w : V} : w ∈ C ∪ X ↔ w ∈ C ∨ w ∈ X :=
  Finset.mem_union
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
lemma sameComp_ne_ω_not_sel {F : Finset D} {v w : M.Vertex} (hv : v ≠ K.ω) (hs : ¬ K.Sel F v)
    (h : K.SameComp F v w) : w ≠ K.ω ∧ ¬ K.Sel F w := by
  change Relation.ReflTransGen _ v w at h
  induction h with
  | refl => exact ⟨hv, hs⟩
  | tail _ hbc _ =>
    obtain ⟨d, hd, -, rfl, -, hc⟩ := hbc
    exact ⟨hd.2, hc⟩
theorem planar_of_small_outside {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    [DecidableRel G.Adj] (hG : G.IsKVertexConnected 4) (P : Pairing K.n)
    (F : Finset D) (hF : K.IsLinkage P F) (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (h3 : ∃ a b c, a ≠ K.ω ∧ b ≠ K.ω ∧ c ≠ K.ω ∧ K.Sel F a ∧ K.Sel F b ∧ K.Sel F c ∧
      p a ≠ p b ∧ p b ≠ p c ∧ p a ≠ p c)
    {v0 : M.Vertex} (hv0 : v0 ≠ K.ω) (hs0 : ¬ K.Sel F v0)
    (hsmall : ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v0 w → p w ≠ u).card
      < 4) :
    G.IsPlanar := by
  have hunsel : ∀ w, K.SameComp F v0 w → w ≠ K.ω ∧ ¬ K.Sel F w := fun w hw =>
    K.sameComp_ne_ω_not_sel hv0 hs0 hw
  have hv0C : K.SameComp F v0 v0 := Relation.ReflTransGen.refl
  obtain ⟨O, hOcard, hmemO⟩ : ∃ O : Finset V0, O.card < 4 ∧
      ∀ u, u ∈ O ↔ ∀ w, K.SameComp F v0 w → p w ≠ u :=
    ⟨_, hsmall, fun u => by simp⟩
  have hCO : ∀ w, K.SameComp F v0 w → p w ∉ O := fun w hw h => (hmemO _).1 h w hw rfl
  have hselO : ∀ a, a ≠ K.ω → K.Sel F a → p a ∈ O := by
    intro a ha hsa
    rw [hmemO]
    intro w hw heq
    obtain ⟨hwω, hws⟩ := hunsel w hw
    have := (hcopy w hwω hws).1 a ha heq.symm
    exact hws (this ▸ hsa)
  obtain ⟨a, b, c, haω, hbω, hcω, hsa, hsb, hsc, hab, hbc, hac⟩ := h3
  have hO3 : O.card = 3 := by
    have hsub : ({p a, p b, p c} : Finset V0) ⊆ O := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [hselO a haω hsa, hselO b hbω hsb, hselO c hcω hsc]
    have h3' : ({p a, p b, p c} : Finset V0).card = 3 :=
      Finset.card_eq_three.2 ⟨p a, p b, p c, hab, hac, hbc, rfl⟩
    have := Finset.card_le_card hsub
    omega
  have hadjO : ∀ o ∈ O, ∃ w, K.SameComp F v0 w ∧ G.Adj (p w) o := by
    intro o ho
    by_contra hno
    push_neg at hno
    have hS := hG.2 (↑(O.erase o) : Set V0) (by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem ho, hO3]
      exact ENat.natCast_lt_natCast.2 (by norm_num))
    have hv0S : p v0 ∈ (↑(O.erase o) : Set V0)ᶜ := fun h =>
      hCO v0 hv0C (Finset.mem_of_mem_erase h)
    have hoS : o ∈ (↑(O.erase o) : Set V0)ᶜ := fun h => (Finset.mem_erase.1 h).1 rfl
    have hstep : ∀ u v, u ∉ O → u ∉ (↑(O.erase o) : Set V0) → v ∉ (↑(O.erase o) : Set V0) →
        G.Adj u v → v ∉ O := by
      intro u v hu _ hvS huv hvO
      rw [hmemO] at hu
      push_neg at hu
      obtain ⟨w, hw, rfl⟩ := hu
      have hvo : v = o := by
        by_contra hne
        exact hvS (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hvO⟩))
      subst hvo
      exact hno w hw huv
    exact induceCompl_reach_of_step G _ (fun y => y ∉ O) hv0S hoS (hCO v0 hv0C) hstep
      (hS.preconnected _ _) ho
  obtain ⟨X, hXcard, hmemX⟩ : ∃ X : Finset M.Vertex, X.card ≤ 3 ∧
      ∀ x, x ∈ X ↔ x ∈ K.attach F v0 := by
    refine ⟨Finset.univ.filter (· ∈ K.attach F v0), ?_, fun x => by simp⟩
    rw [← Set.ncard_coe_finset]
    convert hT v0 hv0 hs0 using 2
    ext x
    simp
  have hXsel : ∀ x ∈ X, K.Sel F x ∧ x ≠ K.ω := by
    intro x hx
    obtain ⟨hs, w, d, -, hd, -, rfl⟩ := (hmemX x).1 hx
    exact ⟨hs, hd.2⟩
  have hXO : ∀ x ∈ X, p x ∈ O := fun x hx => hselO x (hXsel x hx).2 (hXsel x hx).1
  have hOX : ∀ o ∈ O, ∃ x ∈ X, p x = o := by
    intro o ho
    obtain ⟨w, hw, hadj⟩ := hadjO o ho
    obtain ⟨hwω, hws⟩ := hunsel w hw
    obtain ⟨d, hdv, hdd, hdo⟩ := (hcopy w hwω hws).2 o hadj
    refine ⟨M.head d, ?_, hdo⟩
    rw [hmemX]
    by_cases hsel : K.Sel F (M.head d)
    · exact ⟨hsel, w, d, hw, hdd, hdv, rfl⟩
    · exfalso
      have hh : K.SameComp F v0 (M.head d) :=
        Relation.ReflTransGen.tail hw ⟨d, hdd, hdv, rfl, hws, hsel⟩
      exact (hmemO o).1 ho _ hh hdo
  have hXimg : X.image p = O := by
    ext o
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hXO x hx
    · intro ho
      exact hOX o ho
  have hXinj : Set.InjOn p ↑X := by
    rw [← Finset.card_image_iff, hXimg]
    have h1 := Finset.card_image_le (s := X) (f := p)
    rw [hXimg] at h1
    omega
  have hX3 : X.card = 3 := by
    rw [← Finset.card_image_of_injOn hXinj, hXimg, hO3]
  obtain ⟨C, hmemC⟩ : ∃ C : Finset M.Vertex, ∀ w, w ∈ C ↔ K.SameComp F v0 w :=
    ⟨Finset.univ.filter (K.SameComp F v0), fun w => by simp⟩
  have hCunsel : ∀ w ∈ C, w ≠ K.ω ∧ ¬ K.Sel F w := fun w hw => hunsel w ((hmemC w).1 hw)
  have hCX : Disjoint C X := by
    rw [Finset.disjoint_left]
    intro w hwC hwX
    exact (hCunsel w hwC).2 (hXsel w hwX).1
  have hXnC : ∀ x ∈ X, x ∉ C := fun x hx hxC => Finset.disjoint_left.1 hCX hxC hx
  have hinj : ∀ u w, (u ∈ C ∨ u ∈ X) → (w ∈ C ∨ w ∈ X) → p u = p w → u = w := by
    intro u w hu' hw' huw
    rcases hu' with hu | hu <;> rcases hw' with hw | hw
    · exact ((hcopy u (hCunsel u hu).1 (hCunsel u hu).2).1 w (hCunsel w hw).1 huw.symm).symm
    · exact absurd (hXO w hw) (by rw [← huw]; exact hCO u ((hmemC u).1 hu))
    · exact absurd (hXO u hu) (by rw [huw]; exact hCO w ((hmemC w).1 hw))
    · exact hXinj hu hw huw
  have hsurj : ∀ y : V0, ∃ u, (u ∈ C ∨ u ∈ X) ∧ p u = y := by
    intro y
    by_cases hy : y ∈ O
    · obtain ⟨x, hx, rfl⟩ := hOX y hy
      exact ⟨x, Or.inr hx, rfl⟩
    · rw [hmemO] at hy
      push_neg at hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨w, Or.inl ((hmemC w).2 hw), rfl⟩
  set Γ : PGraph M.Vertex := M.toPGraph K.mapSimple K.sphere with hΓ
  have hωC : ∀ w, M.Adj K.ω w → w ∉ C := by
    intro w hw hwC
    obtain ⟨i, rfl⟩ := K.adj_ω_eq_t hw
    exact (hCunsel _ hwC).2 (Or.inr ⟨i, rfl⟩)
  have hCv : C ⊆ Γ.verts := fun x _ => Finset.mem_univ x
  have hXv : X ⊆ Γ.verts := fun x _ => Finset.mem_univ x
  have hN0 : ∀ c ∈ C, ∀ w, Γ.adj c w → w ∈ C ∨ w ∈ X := by
    intro c' hc w hcw
    obtain ⟨d, rfl, rfl⟩ := hcw
    obtain ⟨hcω, hcs⟩ := hCunsel _ hc
    have hhω : M.head d ≠ K.ω := by
      intro h
      apply hωC (M.vert d) _ hc
      rw [← h]
      exact CMap.adj_symm (M.adj_vert_head d)
    have hdd : K.IsDiscDart d := ⟨hcω, hhω⟩
    by_cases hs : K.Sel F (M.head d)
    · exact Or.inr ((hmemX _).2 ⟨hs, M.vert d, d, (hmemC _).1 hc, hdd, rfl, rfl⟩)
    · exact Or.inl ((hmemC _).2
        (Relation.ReflTransGen.tail ((hmemC _).1 hc) ⟨d, hdd, rfl, rfl, hcs, hs⟩))
  have hN := fun c (hc : c ∈ C) w (hcw : Γ.adj c w) => mem_union_classical.2 (hN0 c hc w hcw)
  have hreachC : ∀ w, K.SameComp F v0 w → Γ.ReachIn ↑C v0 w := by
    intro w hw
    have hw' : Relation.ReflTransGen _ v0 w := hw
    induction hw' with
    | refl => exact Γ.reachIn_refl _ _
    | @tail y z hy hyz ih =>
      have hz : K.SameComp F v0 z := Relation.ReflTransGen.tail hy hyz
      obtain ⟨d, -, rfl, rfl, -, -⟩ := hyz
      exact Γ.reachIn_trans (ih hy) (Γ.reachIn_of_adj (M.adj_vert_head d)
        (Finset.mem_coe.2 ((hmemC _).2 hy)) (Finset.mem_coe.2 ((hmemC _).2 hz)))
  have hCconn : ∀ c ∈ C, ∀ c' ∈ C, Γ.ReachIn ↑C c c' := fun c1 h1 c2 h2 =>
    Γ.reachIn_trans (Γ.reachIn_symm (hreachC c1 ((hmemC c1).1 h1))) (hreachC c2 ((hmemC c2).1 h2))
  have hXC : ∀ x ∈ X, ∃ c ∈ C, Γ.adj x c := by
    intro x hx
    obtain ⟨-, w, d, hw, -, rfl, rfl⟩ := (hmemX x).1 hx
    exact ⟨M.vert d, (hmemC _).2 hw, CMap.adj_symm (M.adj_vert_head d)⟩
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hEv : ∀ v, Even (Γ.verts.filter (fun u => K.linkE P F v u)).card := fun v => by
    have hv : Γ.verts = Finset.univ := rfl
    rw [hv]
    convert linkE_even hF v
  have hEC : ∀ {u v : M.Vertex}, K.linkE P F u v → u ∉ C := by
    intro u v h huC
    rcases linkE_sel hF h with hs | rfl
    · exact (hCunsel u huC).2 hs
    · exact (hCunsel _ huC).1 rfl
  have hrC : K.ω ∉ C := fun h => (hCunsel _ h).1 rfl
  have hdeg : ∀ z, Relation.ReflTransGen (K.linkE P F) K.ω z → z ≠ K.ω →
      (∃ w ∈ C, Γ.adj z w) → ∃ y1 y2, y1 ≠ y2 ∧ ∀ w, K.linkE P F z w ↔ (w = y1 ∨ w = y2) := by
    intro z hz hzω _
    apply linkE_deg2 hF hzω
    rcases Relation.ReflTransGen.cases_tail hz with h | ⟨y, -, hyz⟩
    · exact absurd h hzω
    · exact ⟨y, linkE_symm hF hyz⟩
  have hXr : ∀ x ∈ X, Relation.ReflTransGen (K.linkE P F) K.ω x ∨ Γ.adj K.ω x :=
    fun x hx => linkE_reach hF (hXsel x hx).1
  obtain ⟨i0⟩ : Nonempty (Fin K.n) := by
    rcases hsa with hdeg' | ⟨i, -⟩
    · obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 hdeg'
      obtain ⟨i, -⟩ := hF.noCycle d (Finset.mem_filter.1 hd).1
      exact ⟨i⟩
    · exact ⟨i⟩
  obtain ⟨a0, b0, hab0, hface⟩ := Γ.attach_sameFace C X hCv hXv hN hCX hCconn hXC hXne
    (K.linkE P F) (linkE_symm hF) linkE_adj hEv hEC K.ω (K.t i0) (K.adj_ω_t i0) hrC hωC hdeg hXr
  set H := Γ.restrict (Γ.attData C X hCv hXv hN) with hH
  have hHadj : ∀ u v, H.adj u v ↔ Γ.adj u v ∧ (u ∈ C ∨ v ∈ C) := fun _ _ => Iff.rfl
  have hnX : ∀ u ∈ X, ∀ v ∈ X, ¬ H.adj u v := by
    intro u hu v hv h
    rcases ((hHadj u v).1 h).2 with h' | h'
    exacts [hXnC u hu h', hXnC v hv h']
  obtain ⟨x1, x2, x3, h12, h13, h23, hXeq⟩ := Finset.card_eq_three.1 hX3
  have hx1 : x1 ∈ X := by rw [hXeq]; simp
  have hx2 : x2 ∈ X := by rw [hXeq]; simp
  have hx3 : x3 ∈ X := by rw [hXeq]; simp
  obtain ⟨H', hH'v, hH'adj⟩ := H.exists_addTriangle hab0 (hface x1 hx1) (hface x2 hx2)
    (hface x3 hx3) h12 h13 h23 (hnX _ hx1 _ hx2) (hnX _ hx1 _ hx3) (hnX _ hx2 _ hx3)
  have hHv : ∀ u, u ∈ H.verts ↔ u ∈ C ∨ u ∈ X := fun u => mem_union_classical (C := C) (X := X)
  have hinj' : Set.InjOn p ↑H'.verts := by
    intro u hu w hw huw
    rw [Finset.mem_coe, hH'v, hHv] at hu hw
    exact hinj u w hu hw huw
  have hP'v : (H'.mapOn p hinj').verts = Finset.univ := by
    rw [PGraph.mapOn_verts]
    refine Finset.eq_univ_of_forall fun y => ?_
    obtain ⟨u, hu, rfl⟩ := hsurj y
    exact Finset.mem_image.2 ⟨u, by rw [hH'v, hHv]; exact hu, rfl⟩
  let Gp : SimpleGraph V0 :=
    { Adj := (H'.mapOn p hinj').adj
      symm := ⟨fun _ _ h => (H'.mapOn p hinj').adj_symm h⟩
      loopless := ⟨fun v h => (H'.mapOn p hinj').adj_irrefl v h⟩ }
  have hCedge : ∀ u ∈ C, ∀ w, (w ∈ C ∨ w ∈ X) → G.Adj (p u) (p w) → H.adj u w := by
    intro u hu w hw h
    obtain ⟨huω, hus⟩ := hCunsel u hu
    obtain ⟨d, rfl, -, hdw⟩ := (hcopy u huω hus).2 (p w) h
    have hdC : M.head d ∈ C ∨ M.head d ∈ X := hN0 _ hu _ (M.adj_vert_head d)
    have : M.head d = w := hinj _ _ hdC hw hdw
    subst this
    exact (hHadj _ _).2 ⟨M.adj_vert_head d, Or.inl hu⟩
  have hle : G ≤ Gp := by
    intro y y' hyy'
    show (H'.mapOn p hinj').adj y y'
    rw [PGraph.mapOn_adj]
    obtain ⟨u, hu, rfl⟩ := hsurj y
    obtain ⟨w, hw, rfl⟩ := hsurj y'
    refine ⟨u, w, rfl, rfl, (hH'adj u w).2 ?_⟩
    have hpuw : p u ≠ p w := hyy'.ne
    rcases hu with huC | huX
    · exact Or.inl (hCedge u huC w hw hyy')
    · rcases hw with hwC | hwX
      · exact Or.inl (H.adj_symm (hCedge w hwC u (Or.inr huX) hyy'.symm))
      · refine Or.inr ⟨fun h => hpuw (congrArg p h), ?_, ?_⟩
        · rw [hXeq] at huX
          simpa using huX
        · rw [hXeq] at hwX
          simpa using hwX
  have hGconn : G.Connected := by
    have h0 := hG.2 ∅ (by simp)
    have hsurj0 : Function.Surjective
        (SimpleGraph.Embedding.induce (G := G) (∅ : Set V0)ᶜ).toHom := by
      intro v
      exact ⟨⟨v, by simp⟩, rfl⟩
    exact h0.map _ hsurj0
  have hcard : 2 ≤ Fintype.card V0 := by
    have h := hG.1
    rw [ENat.card_eq_coe_fintype_card] at h
    have : 4 < Fintype.card V0 := by exact_mod_cast h
    omega
  obtain ⟨Hp, hGpH, hHc, ρ, hρ⟩ := planar_of_pgraph Gp (hGconn.mono hle) hcard
    (H'.mapOn p hinj') hP'v (fun _ _ => Iff.rfl)
  exact ⟨Hp, le_trans hle hGpH, hHc, ρ, hρ⟩
end Disc
end GNW
end

-- === MOD 145: GNW.DiscFour ===
section
open Classical
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
theorem spans_of_fourConn_nonplanar {V0 : Type*} [Fintype V0] [DecidableEq V0] (G : SimpleGraph V0)
    [DecidableRel G.Adj] (hG : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (P : Pairing K.n)
    (F : Finset D) (hF : K.IsLinkage P F) (hT : K.IsTutte F) (p : M.Vertex → V0)
    (hedge : ∀ d, K.IsDiscDart d → G.Adj (p (M.vert d)) (p (M.head d)))
    (hcopy : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      (∀ w, w ≠ K.ω → p w = p v → w = v) ∧
      ∀ u, G.Adj (p v) u → ∃ d, M.vert d = v ∧ K.IsDiscDart d ∧ p (M.head d) = u)
    (h3 : ∃ a b c, a ≠ K.ω ∧ b ≠ K.ω ∧ c ≠ K.ω ∧ K.Sel F a ∧ K.Sel F b ∧ K.Sel F c ∧
      p a ≠ p b ∧ p b ≠ p c ∧ p a ≠ p c) :
    K.Spans F := by
  by_cases hbig : ∀ v, v ≠ K.ω → ¬ K.Sel F v →
      4 ≤ ((Finset.univ : Finset V0).filter fun u => ∀ w, K.SameComp F v w → p w ≠ u).card
  · exact K.spans_of_fourConn G hG P F hF hT p hcopy hbig
  · push_neg at hbig
    obtain ⟨v0, hv0, hs0, hlt⟩ := hbig
    exact absurd (K.planar_of_small_outside G hG P F hF hT p hcopy h3 hv0 hs0 hlt) hnp
end Disc
end GNW
end

-- === MOD 146: GNW.TorusCylSpans ===
section
open SimpleGraph Function
namespace GNW.CMap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem _root_.SimpleGraph.RotationSystem.toCMap_isSimple (ρ : G.RotationSystem) :
    ρ.toCMap.IsSimple := by
  refine ⟨fun d h => ?_, fun d e hv hh => ?_⟩
  · exact d.adj.ne ((ρ.head_eq_vert_iff d d).1 h).symm
  · have h1 : d.fst = e.fst := (ρ.vert_eq_vert_iff d e).1 hv
    have h2 : d.snd = e.snd := by
      have := congrArg ρ.vertexToV hh
      simpa using this
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
namespace CylDisc
variable {ρ : G.RotationSystem} {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA)
lemma spn_hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
lemma _root_.GNW.CMap.CylArc.spn_fst_σ (CA : CylArc S) (d : G.Dart) : (CA.disc.σ d).fst = d.fst :=
  (ρ.vert_eq_vert_iff _ _).1 (CA.vert_eq_of_disc_vert_eq (CA.disc.vert_σ d))
public def spnLab : G.Dart ⊕ (Fin (CD.m' + 1) × Bool) → V
  | Sum.inl d => d.fst
  | Sum.inr (i, false) => (CD.c i).fst
  | Sum.inr (_, true) => (CD.c 0).fst
lemma spnLab_σ (x : G.Dart ⊕ (Fin (CD.m' + 1) × Bool)) :
    CD.spnLab ((CA.disc.addApex CD.m' CD.c).σ x) = CD.spnLab x := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases h : ∃ i, d = CD.c i
    · obtain ⟨i, rfl⟩ := h
      rw [CA.disc.addApex_σ_inl_c CD.spn_hc i]
      rfl
    · rw [not_exists] at h
      rw [CA.disc.addApex_σ_inl_of h]
      exact CA.spn_fst_σ d
  · rw [CA.disc.addApex_σ_inr_false CD.spn_hc i]
    exact CA.spn_fst_σ (CD.c i)
  · rw [CA.disc.addApex_σ_inr_true i]
    rfl
public def spnProj : (CA.disc.addApex CD.m' CD.c).Vertex → V :=
  Quotient.lift (s := (CA.disc.addApex CD.m' CD.c).vertexSetoid) CD.spnLab
    (fun _ _ h => label_eq_of_sameCycle CD.spnLab_σ h)
lemma spnProj_vert_inl (d : G.Dart) :
    CD.spnProj ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl d)) = d.fst := rfl
lemma spnProj_head_inl (d : G.Dart) :
    CD.spnProj ((CA.disc.addApex CD.m' CD.c).head (Sum.inl d)) = d.snd := rfl
end CylDisc
theorem CylDisc.spans_of (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1))
    (hP : ∀ j : Fin (CD.m' + 1), (j.val < CD.Kk ∨ (CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1)) →
      P.π j ≠ j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hT : (CD.K ρ.toCMap_isSimple hZ).IsTutte F) : (CD.K ρ.toCMap_isSimple hZ).Spans F := by
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K ρ.toCMap_isSimple hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j : Fin (CD.m' + 1), (CD.K ρ.toCMap_isSimple hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple ρ.toCMap_isSimple) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hhl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).head (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.head d) := fun d => CA.disc.addApex_head_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K ρ.toCMap_isSimple hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  have hinl : ∀ w, w ≠ (CD.K ρ.toCMap_isSimple hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  have hdisc : ∀ e : G.Dart, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart (Sum.inl e) := fun e => by
    show _ ∧ _
    exact ⟨by rw [hvl]; exact hneω _, by rw [hhl]; exact hneω _⟩
  refine Disc.spans_of_fourConn_nonplanar (CD.K ρ.toCMap_isSimple hZ) G h4 hnp P F hF hT
    CD.spnProj ?_ ?_ ?_
  ·
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
      exact d.adj
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  ·
    intro v hv hsel
    obtain ⟨d, rfl⟩ := hinl v hv
    have hns : ¬ CA.Split d := by
      intro hd
      obtain ⟨j, hj⟩ := CD.split d hd
      exact hsel (Or.inr ⟨j, by rw [ht j, hvl, hj]⟩)
    refine ⟨fun w hw hp => ?_, fun u hu => ?_⟩
    · obtain ⟨e, rfl⟩ := hinl w hw
      rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
      have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp.symm
      rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
    · rw [CD.spnProj_vert_inl] at hu
      let e : G.Dart := ⟨(d.fst, u), hu⟩
      have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 rfl
      refine ⟨Sum.inl e, ?_, hdisc e, CD.spnProj_head_inl e⟩
      rw [hvl, hvl, CA.disc_vert_eq_of_not_split hns h1]
  ·
    obtain ⟨d0, hd0⟩ := ρ.toCMap.vert_surjective (S.vertex 0)
    have hs0 : CA.Split d0 := Or.inl ⟨0, hd0⟩
    obtain ⟨dh, hdh, hH⟩ := CD.high_ex d0 hs0
    obtain ⟨dl, hdl, hL⟩ := CD.low_ex d0 hs0
    have hdh0 : ρ.toCMap.vert dh = S.vertex 0 := hdh.trans hd0
    have hdl0 : ρ.toCMap.vert dl = S.vertex 0 := hdl.trans hd0
    obtain ⟨j, hj⟩ := CD.split dh ((CA.split_iff_of_vert_eq hdh).2 hs0)
    obtain ⟨j', hj'⟩ := CD.split dl ((CA.split_iff_of_vert_eq hdl).2 hs0)
    have hjK : j.val < CD.Kk := by
      by_contra hcon
      by_cases hlow : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
      · exact (CD.low j hlow.1 hlow.2 dh hj).1 0 hdh0 (hH.1 0 hdh0)
      · exact (CD.mixed j (by omega) dh hj).1 hH
    have hj'K : CD.Kk + CD.e1 ≤ j'.val ∧ j'.val < 2 * CD.Kk + CD.e1 := by
      by_contra hcon
      by_cases hhigh : j'.val < CD.Kk
      · exact hL.1 0 hdl0 ((CD.high j' hhigh dl hj').1 0 hdl0)
      · exact (CD.mixed j' (by omega) dl hj').2 hL
    have hdeg : ∀ i, P.π i ≠ i → ∃ e : G.Dart, Sum.inl e ∈ F ∧
        CA.disc.vert e = CA.disc.vert (CD.c (-i)) := by
      intro i hi
      have h1 : (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K ρ.toCMap_isSimple hZ).t i) = 1 := by
        have h0 := hF.deg_t i
        split_ifs at h0 with h
        · exact absurd h hi
        · exact h0
      have h2 : 0 < (CA.disc.addApex CD.m' CD.c).degIn F ((CD.K ρ.toCMap_isSimple hZ).t i) := by
        rw [h1]; exact one_pos
      unfold CMap.degIn at h2
      obtain ⟨x, hx⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hx
      obtain ⟨hxF, hxv⟩ := hx
      rcases x with e | ⟨k, _ | _⟩
      · refine ⟨e, hxF, ?_⟩
        rw [ht i, hvl] at hxv
        exact CA.disc.apexIncl_injective hc hxv
      · exact absurd (CA.disc.addApex_head_inr_false k) (hF.avoid _ (hF.α_mem _ hxF))
      · exact absurd (CA.disc.addApex_vert_inr_true k) (hF.avoid _ hxF)
    have hπj : P.π j ≠ j := hP j (Or.inl hjK)
    have hπj' : P.π j' ≠ j' := hP j' (Or.inr hj'K)
    obtain ⟨e1, he1F, he1⟩ := hdeg j hπj
    obtain ⟨e2, he2F, he2⟩ := hdeg j' hπj'
    have hv1 : ρ.toCMap.vert e1 = S.vertex 0 :=
      (CA.vert_eq_of_disc_vert_eq (he1.trans hj.symm)).trans hdh0
    have hv2 : ρ.toCMap.vert e2 = S.vertex 0 :=
      (CA.vert_eq_of_disc_vert_eq (he2.trans hj'.symm)).trans hdl0
    have hfst : e1.fst = e2.fst := (ρ.vert_eq_vert_iff e1 e2).1 (hv1.trans hv2.symm)
    have hne : e1 ≠ e2 := by
      rintro rfl
      have h1 : -j = -j' := CD.hcv (he1.symm.trans he2)
      have h2 : j = j' := neg_injective h1
      subst h2
      omega
    have hsnd : e1.snd ≠ e2.snd := fun h => hne (SimpleGraph.Dart.ext _ _ (Prod.ext hfst h))
    have hselh : ∀ e : G.Dart, Sum.inl e ∈ F →
        (CD.K ρ.toCMap_isSimple hZ).Sel F ((CA.disc.addApex CD.m' CD.c).head (Sum.inl e)) := by
      intro e he
      refine Or.inl ?_
      unfold CMap.degIn
      rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨_, Finset.mem_filter.2 ⟨hF.α_mem _ he, rfl⟩⟩
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl e1),
      (CA.disc.addApex CD.m' CD.c).head (Sum.inl e1),
      (CA.disc.addApex CD.m' CD.c).head (Sum.inl e2), (hdisc e1).1, (hdisc e1).2, (hdisc e2).2,
      Or.inr ⟨j, by rw [ht j, hvl, he1]⟩, hselh e1 he1F, hselh e2 he2F, ?_, ?_, ?_⟩
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
      exact e1.adj.ne
    · rw [CD.spnProj_head_inl, CD.spnProj_head_inl]
      exact hsnd
    · rw [CD.spnProj_vert_inl, CD.spnProj_head_inl, hfst]
      exact e2.adj.ne
theorem CylDisc.spans (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage CD.pairing F)
    (hT : (CD.K ρ.toCMap_isSimple hZ).IsTutte F) : (CD.K ρ.toCMap_isSimple hZ).Spans F :=
  CD.spans_of h4 hnp ρ hZ CD.pairing (fun j hj h => by
    have := (CD.pairing_fix_iff j).1 h
    omega) F hF hT
end GNW.CMap
end

-- === MOD 147: GNW.TorusSpan ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exists_spanning_family (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) {a : ℤ × ℤ} (ha : a ≠ 0)
    (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ A' : Finset G.Dart, ρ.toCMap.IsFamily A' ∧ (∀ v : ρ.toCMap.Vertex, ∃ d ∈ A', ρ.toCMap.vert d = v) ∧
      τ.cls A' = τ.cls A ∧ (ρ.toCMap.famCycles A').card = (ρ.toCMap.famCycles A).card ∧
      ∀ C ∈ ρ.toCMap.famCycles A', τ.cls C = a := by
  obtain ⟨CA, hpos⟩ := exists_cylArc hT hτ hA S hS hSN S' hS' hS'N hcross
  have hZ : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSN
  obtain ⟨CD⟩ := CA.exists_cylDisc hS
  have hMs := ρ.toCMap_isSimple
  obtain ⟨F0, hF0⟩ := CD.exists_linkage hMs hZ hτ hA hSN hpos
  obtain ⟨F, hF, hTu⟩ := (CD.K hMs hZ).lemma1 CD.pairing CD.pairing_noncrossing CD.pairing_leaves F0 hF0
  have hspan := CD.spans h4 hnp ρ hZ F hF hTu
  exact CD.glue hT hMs hS hZ hτ hA ha hcyc hSN hpos F hF hspan
end GNW.CMap.TorusCoords
end

-- === MOD 148: GNW.TorusFoldOrder ===
section
open Equiv Function Fin.NatCast
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
public def AK (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (A ∪ A.image M.α).map ⟨Sum.inl, Sum.inl_injective⟩
public def foldPairing (s e : ℕ) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) : Pairing (CD.m' + 1) where
  π j := ⟨stripFoldNat CD.Kk CD.e1 s e j, by
    have h := stripFoldNat_lt (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) (j := j) hs hse heK
      (by have := j.isLt; have := CD.hn; omega)
    have := CD.hn; omega⟩
  invol j := by
    apply Fin.ext
    exact stripFoldNat_stripFoldNat (K := CD.Kk) (e1 := CD.e1) (e2 := CD.e2) hs hse heK
      (by have := j.isLt; have := CD.hn; omega)
section FinArith
open Fin.NatCast
lemma fo_mk_mod {n a : ℕ} (h : a % (n + 1) < n + 1) :
    (⟨a % (n + 1), h⟩ : Fin (n + 1)) = (a : Fin (n + 1)) := by
  apply Fin.ext; rw [Fin.val_natCast]
lemma fo_cast_add_mul {n A k : ℕ} : ((A + (n + 1) * k : ℕ) : Fin (n + 1)) = (A : Fin (n + 1)) := by
  apply Fin.ext; rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mul_mod_self_left]
lemma fo_sub {n : ℕ} (p : Fin (n + 1)) {t : ℕ} (ht : t ≤ n) :
    p - (t : Fin (n + 1)) = ((p.val + (n + 1 - t) : ℕ) : Fin (n + 1)) := by
  apply Fin.ext
  rw [Fin.val_natCast, Fin.sub_def]
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show t < n + 1 by omega)]
  rw [Nat.add_comm]
lemma fo_add {n : ℕ} (p : Fin (n + 1)) (t : ℕ) :
    p + 1 + (t : Fin (n + 1)) = ((p.val + 1 + t : ℕ) : Fin (n + 1)) := by
  push_cast; simp
end FinArith
lemma fo_eS_eE (hS : S.IsSimple) (CA : CylArc S) : CA.eS + CA.eE ≤ CA.m + 1 := by
  have h1 := CA.eS_le
  have h2 := CA.eE_le
  by_cases hm : CA.m = 0
  · by_contra hcon
    have heS : CA.eS = 1 := by omega
    have heE : CA.eE = 1 := by omega
    obtain ⟨i, hi⟩ := CA.exists_of_eS_eq_one heS
    obtain ⟨i', hi'⟩ := CA.exists_of_eE_eq_one heE
    have hlast : Fin.last CA.m = 0 := by apply Fin.ext; simp [hm]
    rw [hlast] at hi'
    have hZ : S.cut.vert (CA.arc.inC 0) = S.cut.vert (CA.arc.outC 0) :=
      (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex 0)
    have hne := CA.arc.ne 0
    have hM := VFCurve.vert_eq_of_cut_vert_eq hZ
    have hvo : ∀ j, M.vert (S.outC j) = S.vertex j := fun j => VFCurve.vert_outC S j
    have hvi : ∀ j, M.vert (S.inC j) = S.vertex j := fun j => rfl
    rcases hi with hi | hi <;> rcases hi' with hi' | hi' <;> rw [hi, hi'] at hM hZ hne
    · rw [hvi, hvi] at hM
      have := hS.1 hM; subst this; exact hne rfl
    · rw [hvi, hvo] at hM
      have := hS.1 hM; subst this; exact VFCurve.cut_vert_inC_ne_outC hS i hZ
    · rw [hvo, hvi] at hM
      have := hS.1 hM; subst this; exact VFCurve.cut_vert_inC_ne_outC hS i hZ.symm
    · rw [hvo, hvo] at hM
      have := hS.1 hM; subst this; exact hne rfl
  · omega
set_option maxHeartbeats 800000 in
theorem order (hS : S.IsSimple) :
    (∀ j, (∃ i, CD.c j = S.inC i ∨ CD.c j = S.outC i) ∨
      ∃ k, CD.c j = CA.arc.inC k ∨ CD.c j = CA.arc.outC k) ∧
    (∀ k, (∃ j, CD.c j = CA.arc.inC k) ∧ ∃ j, CD.c j = CA.arc.outC k) ∧
    (∀ i, (∃ j, CD.c j = S.inC i) ∧ ∃ j, CD.c j = S.outC i) ∧
    (∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1) (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1),
      CD.Kk < n + 1 + i → i ≤ n + 1 →
      M.vert (CD.c (-⟨i - 1, hi⟩)) = S.vertex ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      M.vert (CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩)) =
        S.vertex ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) ∧
    (CA.bL = S.hIn → ∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1)
      (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
      CD.c (-⟨i - 1, hi⟩) = S.outC ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩) = S.inC ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) := by
  classical
  obtain ⟨hNd, hLS, hRE, heS1, heE1, hKkA⟩ := CA.arith
  have hNeq := CA.N_eq
  have hm1 := fo_eS_eE hS CA
  have hN2 := CA.two_le_N
  have hN := CD.hN
  have hKk := CD.hKk
  have he1 := CD.he1eq
  have hc : ∀ j : Fin (CD.m' + 1), CD.c (-j) = CA.ee j.val := CD.c_eq
  have hc' : ∀ j : Fin (CD.m' + 1), CD.c j = CA.ee (-j).val := fun j => by rw [← hc, neg_neg]
  have hee : ∀ j, CA.ee j = CA.w ((CA.r0 + j) % CA.N) := fun j => rfl
  have hvo : ∀ x, M.vert (S.outC x) = S.vertex x := fun x => VFCurve.vert_outC S x
  have hvi : ∀ x, M.vert (S.inC x) = S.vertex x := fun x => rfl
  have harcv : ∀ k, M.vert (CA.arc.outC k) = M.vert (CA.arc.inC k) := fun k =>
    (VFCurve.vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k))).symm
  have hgetj : ∀ x, CA.IsCutC x → ∃ j, CD.c j = x := by
    intro x hx
    obtain ⟨s, hs, hws⟩ := CA.exists_w hS hx
    obtain ⟨j, hj, hjs⟩ := CA.exists_idx hs
    refine ⟨-⟨j, by omega⟩, ?_⟩
    rw [hc ⟨j, by omega⟩, hee, hjs, hws]
  have hE3' : CA.bL = S.hIn → ∃ r₀ r₁ : ℕ, ∀ (i : ℕ) (hi : i - 1 < CD.m' + 1)
      (hi' : 2 * CD.Kk + CD.e1 - i < CD.m' + 1), CD.Kk < n + 1 + i → i ≤ n + 1 →
      CD.c (-⟨i - 1, hi⟩) = S.outC ⟨(r₀ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ∧
      CD.c (-⟨2 * CD.Kk + CD.e1 - i, hi'⟩) =
        S.inC ⟨(r₁ + i) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro hbL
    have hoL : CA.oL = false := CA.oL_eq_of_bL hS (hbL.trans VFCurve.hole_false_eq_hIn.symm)
    have hr0 := CA.r0_false hoL
    obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * (CA.m + 1) := ⟨_, rfl⟩
    have hPge : CA.m + 1 ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    refine ⟨CA.pR.val + CA.eS + P - (CA.m + 1), CA.pL.val + CA.eS, ?_⟩
    intro i hi hi' hlo hhi
    have hi1 : 1 ≤ i := by omega
    constructor
    · rw [hc ⟨i - 1, hi⟩]
      simp only [Fin.val_mk]
      rw [hee, CA.pos_false_lt hoL (by omega)]
      by_cases hpos : CA.eS + (i - 1) ≤ CA.m
      · have heE : CA.eE = 1 := by omega
        have hk : CA.eS + (i - 1) = (Fin.last CA.m).val := by simp; omega
        rw [CA.w_outC_fin hk, CA.outC_last_eq_holeC hS heE, hoL]
        show S.outC (CA.pR - ((0 : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_sub _ (Nat.zero_le n)]
        have e : CA.pR.val + CA.eS + P - (CA.m + 1) + i = CA.pR.val + (n + 1 - 0) + (n + 1) * (CA.m + 1) - (n + 1) := by
          rw [← hP]; omega
        rw [e]
        have e2 : CA.pR.val + (n + 1 - 0) + (n + 1) * (CA.m + 1) - (n + 1) =
            CA.pR.val + (n + 1 - 0) + (n + 1) * CA.m := by
          rw [Nat.mul_succ]; omega
        rw [e2, fo_cast_add_mul]
      · have h2 : CA.eS + (i - 1) ≤ CA.m + CA.lenR := by omega
        rw [CA.w_holeR (by omega) h2 rfl, hoL]
        show S.outC (CA.pR - ((CA.m + CA.lenR - (CA.eS + (i - 1)) + CA.eE : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_sub _ (by omega)]
        have e : CA.pR.val + CA.eS + P - (CA.m + 1) + i =
            CA.pR.val + (n + 1 - (CA.m + CA.lenR - (CA.eS + (i - 1)) + CA.eE)) + (n + 1) * (CA.m + 1) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
    · have he1' : CD.e1 = CA.eE := he1
      have hj : 2 * CD.Kk + CD.e1 - i = 2 * CA.Kk + CA.eE - i := by rw [hKk, he1']
      rw [hc ⟨2 * CD.Kk + CD.e1 - i, hi'⟩]
      simp only [Fin.val_mk]
      rw [hee, hj]
      rw [CA.pos_false_lt hoL (by omega)]
      by_cases hL : i ≤ CA.lenL
      · rw [CA.w_holeL (by omega) rfl, hoL]
        show S.inC (CA.pL + 1 + ((CA.N - 1 - (CA.eS + (2 * CA.Kk + CA.eE - i)) + CA.eS : ℕ) :
          Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_add]
        congr 1
        omega
      · have heS : CA.eS = 1 := by omega
        have hk : 2 * CA.m + 1 + CA.lenR - (CA.eS + (2 * CA.Kk + CA.eE - i)) = (0 : Fin (CA.m + 1)).val := by
          simp; omega
        rw [CA.w_inC_fin (by omega) (by omega) hk, CA.inC_zero_eq_holeC hS heS, hoL]
        show S.inC (CA.pL + 1 + ((0 : ℕ) : Fin (n + 1))) = _
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pL.val + CA.eS + i = CA.pL.val + 1 + 0 + (n + 1) * 1 := by omega
        rw [e, fo_cast_add_mul]
  refine ⟨fun j => ?_, fun k => ⟨hgetj _ (Or.inr ⟨k, Or.inl rfl⟩), hgetj _ (Or.inr ⟨k, Or.inr rfl⟩)⟩,
    fun i => ⟨hgetj _ (Or.inl ⟨i, Or.inl rfl⟩), hgetj _ (Or.inl ⟨i, Or.inr rfl⟩)⟩, ?_, hE3'⟩
  · rw [hc' j, hee]
    exact CA.w_isCut hS (Nat.mod_lt _ (by omega))
  cases hoL : CA.oL with
  | false =>
    have hbL : CA.bL = S.hIn := by
      rw [CA.bL_eq_hole hS, hoL]; rfl
    obtain ⟨r₀, r₁, h⟩ := hE3' hbL
    refine ⟨r₀, r₁, fun i hi hi' hlo hhi => ?_⟩
    obtain ⟨h1, h2⟩ := h i hi hi' hlo hhi
    rw [h1, h2, hvo, hvi]
    exact ⟨rfl, rfl⟩
  | true =>
    have hr0 := CA.r0_true hoL
    obtain ⟨P, hP⟩ : ∃ P, P = (n + 1) * (CA.m + 2) := ⟨_, rfl⟩
    have hPge : CA.m + 2 ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    refine ⟨CA.pL.val, CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2), fun i hi hi' hlo hhi => ?_⟩
    have hi1 : 1 ≤ i := by omega
    constructor
    · rw [hc ⟨i - 1, hi⟩]
      simp only [Fin.val_mk]
      rw [hee]
      by_cases hL : i - 1 < CA.lenL
      · rw [CA.pos_true_lt hoL hL, CA.w_holeL (by omega) rfl, hoL]
        show M.vert (S.outC (CA.pL - ((CA.N - 1 - (CA.N - CA.lenL + (i - 1)) + CA.eS : ℕ) :
          Fin (n + 1)))) = _
        rw [hvo]
        congr 1
        rw [fo_mk_mod, fo_sub _ (by omega)]
        congr 1
        omega
      · have heS : CA.eS = 1 := by omega
        have hk : i - 1 - CA.lenL = (0 : Fin (CA.m + 1)).val := by simp; omega
        rw [CA.pos_true_ge hoL (by omega) (by omega), CA.w_outC_fin hk, harcv,
          CA.inC_zero_eq_holeC hS heS, hoL]
        show M.vert (S.outC (CA.pL - ((0 : ℕ) : Fin (n + 1)))) = _
        rw [hvo]
        congr 1
        rw [fo_mk_mod, fo_sub _ (Nat.zero_le n)]
        congr 1
        omega
    · have he1' : CD.e1 = CA.eE := he1
      have hj : 2 * CD.Kk + CD.e1 - i = 2 * CA.Kk + CA.eE - i := by rw [hKk, he1']
      rw [hc ⟨2 * CD.Kk + CD.e1 - i, hi'⟩]
      simp only [Fin.val_mk]
      rw [hee, hj]
      rw [CA.pos_true_ge hoL (by omega) (by omega)]
      by_cases hR : 2 * CA.Kk + CA.eE - i - CA.lenL ≤ CA.m + CA.lenR
      · rw [CA.w_holeR (by omega) hR rfl, hoL]
        show M.vert (S.inC (CA.pR + 1 + ((CA.m + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) + CA.eE : ℕ) :
          Fin (n + 1)))) = _
        rw [hvi]
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2) + i =
            CA.pR.val + 1 + (CA.m + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) + CA.eE) +
              (n + 1) * (CA.m + 2) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
      · have heE : CA.eE = 1 := by omega
        have hk : 2 * CA.m + 1 + CA.lenR - (2 * CA.Kk + CA.eE - i - CA.lenL) = (Fin.last CA.m).val := by
          simp; omega
        rw [CA.w_inC_fin (by omega) (by omega) hk, ← harcv, CA.outC_last_eq_holeC hS heE, hoL]
        show M.vert (S.inC (CA.pR + 1 + ((0 : ℕ) : Fin (n + 1)))) = _
        rw [hvi]
        congr 1
        rw [fo_mk_mod, fo_add]
        have e : CA.pR.val + 1 + CA.eS + CA.eE + P - (CA.m + 2) + i =
            CA.pR.val + 1 + 0 + (n + 1) * (CA.m + 2) := by
          rw [← hP]; omega
        rw [e, fo_cast_add_mul]
end CylDisc
end GNW.CMap
end

-- === MOD 149: GNW.TorusFoldGap ===
section
namespace GNW
theorem exists_gap_short {P : ℕ} (hP : 0 < P) (E : ℕ → Prop) [DecidablePred E]
    (fin fout : ℕ → ℤ) (hE : ∀ t, E (t + P) ↔ E t) (hfin : ∀ t, fin (t + P) = fin t)
    (hfout : ∀ t, fout (t + P) = fout t)
    (hfin01 : ∀ t, 0 ≤ fin t ∧ fin t ≤ 1) (hfout01 : ∀ t, 0 ≤ fout t ∧ fout t ≤ 1)
    (hsum : ∑ t ∈ (Finset.range P).filter E, (fout t - fin t) ≠ 0) :
    ∃ p e, E p ∧ E e ∧ p < e ∧ e ≤ p + P ∧ (∀ s, p < s → s < e → ¬ E s) ∧ fout p ≠ fin e ∧
      ((e - p : ℕ) : ℤ) * |∑ t ∈ (Finset.range P).filter E, (fout t - fin t)| ≤ P := by
  classical
  set T := (Finset.range P).filter E with hT
  set Sg := ∑ t ∈ T, (fout t - fin t) with hSg
  have hEk : ∀ t k, E (t + k * P) ↔ E t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hE, ih]
  have hfink : ∀ t k, fin (t + k * P) = fin t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hfin, ih]
  have hEmod : ∀ t, E t ↔ E (t % P) := by
    intro t
    have h := hEk (t % P) (t / P)
    rw [show t % P + t / P * P = t by rw [mul_comm]; exact Nat.mod_add_div t P] at h
    exact h
  have hfinmod : ∀ t, fin t = fin (t % P) := by
    intro t
    have h := hfink (t % P) (t / P)
    rw [show t % P + t / P * P = t by rw [mul_comm]; exact Nat.mod_add_div t P] at h
    exact h
  have hmemT : ∀ t, t ∈ T ↔ t < P ∧ E t := by
    intro t; simp [hT]
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hSg, h, Finset.sum_empty] at hsum
    exact hsum rfl
  obtain ⟨t₀, ht₀⟩ := hTne
  have ht₀E : E t₀ := ((hmemT t₀).1 ht₀).2
  have hex : ∀ t, ∃ e, t < e ∧ E e := by
    intro t
    refine ⟨t₀ + (t + 1) * P, ?_, (hEk t₀ (t + 1)).2 ht₀E⟩
    have : t + 1 ≤ (t + 1) * P := Nat.le_mul_of_pos_right _ hP
    omega
  set nxt : ℕ → ℕ := fun t => Nat.find (hex t) with hnxtdef
  have hnxt : ∀ t, t < nxt t ∧ E (nxt t) := fun t => Nat.find_spec (hex t)
  have hnxt_min : ∀ t s, t < s → s < nxt t → ¬ E s := fun t s h1 h2 hs =>
    Nat.find_min (hex t) h2 ⟨h1, hs⟩
  have hnxt_le : ∀ t s, t < s → E s → nxt t ≤ s := fun t s h1 hs =>
    Nat.find_min' (hex t) ⟨h1, hs⟩
  have hnxt_P : ∀ t, E t → nxt t ≤ t + P := fun t ht =>
    hnxt_le t (t + P) (by omega) ((hE t).2 ht)
  set g : ℕ → ℕ := fun t => nxt t % P with hgdef
  have hg_mem : ∀ t ∈ T, g t ∈ T := by
    intro t _
    rw [hmemT]
    exact ⟨Nat.mod_lt _ hP, (hEmod _).1 (hnxt t).2⟩
  have hlt_of : ∀ t ∈ T, ∀ t' ∈ T, t < t' → nxt t < nxt t' ∧ nxt t' < nxt t + P := by
    intro t ht t' ht' hlt
    have h1 := (hmemT t).1 ht
    have h2 := (hmemT t').1 ht'
    have a1 : nxt t ≤ t' := hnxt_le t t' hlt h2.2
    have a2 : t' < nxt t' := (hnxt t').1
    have a3 : nxt t' ≤ t + P := hnxt_le t' (t + P) (by omega) ((hE t).2 h1.2)
    have a4 : t < nxt t := (hnxt t).1
    omega
  have hmod_ne : ∀ a b : ℕ, a < b → b < a + P → a % P ≠ b % P := by
    intro a b h1 h2 h
    have hd : P ∣ b - a := (Nat.modEq_iff_dvd' h1.le).1 h
    have hpos : 0 < b - a := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  have hg_inj : Set.InjOn g T := by
    intro t ht t' ht' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨b1, b2⟩ := hlt_of t ht t' ht' hlt
      exact hmod_ne _ _ b1 b2 h
    · obtain ⟨b1, b2⟩ := hlt_of t' ht' t ht hlt
      exact hmod_ne _ _ b1 b2 h.symm
  have himg : T.image g = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      exact hg_mem t ht
    · rw [Finset.card_image_of_injOn hg_inj]
  have hsum_g : ∀ F : ℕ → ℤ, ∑ t ∈ T, F (g t) = ∑ u ∈ T, F u := by
    intro F
    conv_rhs => rw [← himg]
    rw [Finset.sum_image hg_inj]
  have hW : ∑ t ∈ T, (fin (nxt t) - fout t) = -Sg := by
    have e1 : ∑ t ∈ T, fin (nxt t) = ∑ t ∈ T, fin t := by
      rw [← hsum_g fin]
      exact Finset.sum_congr rfl fun t _ => hfinmod (nxt t)
    rw [Finset.sum_sub_distrib, e1, hSg, Finset.sum_sub_distrib]
    ring
  obtain ⟨tm, htmT, htm_max⟩ : ∃ tm ∈ T, ∀ t ∈ T, t ≤ tm :=
    ⟨T.max' ⟨t₀, ht₀⟩, T.max'_mem _, fun t ht => T.le_max' t ht⟩
  have hdiv : ∀ t ∈ T, nxt t / P = if t = tm then 1 else 0 := by
    intro t ht
    have h1 := (hmemT t).1 ht
    have hle := hnxt_P t h1.2
    split_ifs with htm
    · subst htm
      have hge : P ≤ nxt t := by
        by_contra hcon
        push_neg at hcon
        have := htm_max (nxt t) ((hmemT _).2 ⟨hcon, (hnxt t).2⟩)
        have := (hnxt t).1
        omega
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · have hlt : t < tm := lt_of_le_of_ne (htm_max t ht) htm
      have := hnxt_le t tm hlt ((hmemT tm).1 htmT).2
      have := ((hmemT tm).1 htmT).1
      exact Nat.div_eq_of_lt (by omega)
  have hL : ∑ t ∈ T, ((nxt t : ℤ) - t) = P := by
    have e1 : ∀ t, (nxt t : ℤ) = (g t : ℤ) + P * (nxt t / P : ℕ) := by
      intro t
      have h := (Nat.mod_add_div (nxt t) P).symm
      simp only [hgdef]
      exact_mod_cast h
    have e2 : ∑ t ∈ T, (g t : ℤ) = ∑ t ∈ T, (t : ℤ) := hsum_g (fun u => (u : ℤ))
    have e3 : ∑ t ∈ T, ((nxt t / P : ℕ) : ℤ) = 1 := by
      rw [Finset.sum_congr rfl fun t ht => by rw [hdiv t ht]]
      push_cast
      rw [Finset.sum_ite_eq' T tm (fun _ => (1 : ℤ)), ite_eq_left_iff.2 (fun h => absurd htmT h)]
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, ← Finset.mul_sum, e3]
    ring
  set sg : ℤ := if 0 < Sg then -1 else 1 with hsg
  have hsgabs : sg * (-Sg) = |Sg| := by
    rw [hsg]
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.1 h)]; ring
  have hw_bd : ∀ t, sg * (fin (nxt t) - fout t) ≤ 1 := by
    intro t
    have := hfin01 (nxt t)
    have := hfout01 t
    rw [hsg]; split_ifs <;> linarith
  set Gs := T.filter fun t => sg * (fin (nxt t) - fout t) = 1 with hGs
  have hcount : |Sg| ≤ Gs.card := by
    rw [← hsgabs, ← hW, Finset.mul_sum]
    calc ∑ t ∈ T, sg * (fin (nxt t) - fout t)
        ≤ ∑ t ∈ T, (if sg * (fin (nxt t) - fout t) = 1 then (1 : ℤ) else 0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with h
          · rw [h]
          · have h1 := hw_bd t
            have h2 : sg * (fin (nxt t) - fout t) ≠ 1 := h
            have hint : ∀ z : ℤ, z ≤ 1 → z ≠ 1 → z ≤ 0 := fun z a b => by omega
            exact hint _ h1 h2
      _ = Gs.card := by rw [Finset.sum_boole, hGs]
  have hSgpos : 0 < |Sg| := abs_pos.2 hsum
  have hGne : Gs.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast lt_of_lt_of_le hSgpos hcount
  have hex_short : ∃ t ∈ Gs, ((nxt t : ℤ) - t) * |Sg| ≤ P := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∑ t ∈ Gs, (P : ℤ) < ∑ t ∈ Gs, ((nxt t : ℤ) - t) * |Sg| :=
      Finset.sum_lt_sum_of_nonempty hGne fun t ht => hcon t ht
    have hsub : ∑ t ∈ Gs, ((nxt t : ℤ) - t) ≤ ∑ t ∈ T, ((nxt t : ℤ) - t) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro t _ _
      have := (hnxt t).1
      omega
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hlt
    have h1 : (Gs.card : ℤ) * P ≥ |Sg| * P := by
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    have h2 : (∑ t ∈ Gs, ((nxt t : ℤ) - t)) * |Sg| ≤ P * |Sg| := by
      rw [hL] at hsub
      exact mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
    nlinarith
  obtain ⟨t, htG, hshort⟩ := hex_short
  have htT : t ∈ T := (Finset.mem_filter.1 htG).1
  have htw : sg * (fin (nxt t) - fout t) = 1 := (Finset.mem_filter.1 htG).2
  have htP := (hmemT t).1 htT
  refine ⟨t, nxt t, htP.2, (hnxt t).2, (hnxt t).1, hnxt_P t htP.2, fun s h1 h2 => hnxt_min t s h1 h2,
    ?_, ?_⟩
  · intro h
    rw [h, sub_self, mul_zero] at htw
    exact zero_ne_one htw
  · rw [Nat.cast_sub (hnxt t).1.le]
    exact hshort
end GNW
end

-- === MOD 150: GNW.TorusFoldArc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace CylArc
variable {n : ℕ} {S : M.VFCurve n} (CA : CylArc S)
public noncomputable def a0 : ℕ :=
  (Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).card
end CylArc
namespace CylArcAux
variable {n n' : ℕ} {S : M.VFCurve n} {S' : M.VFCurve n'}
lemma evIn_bounds (t : ℕ) : 0 ≤ evIn S S' t ∧ evIn S S' t ≤ 1 := by
  unfold evIn VFCurve.inSec VFCurve.holeInd
  split_ifs <;> norm_num
lemma evOut_bounds (t : ℕ) : 0 ≤ evOut S S' t ∧ evOut S S' t ≤ 1 := by
  unfold evOut VFCurve.inSec VFCurve.holeInd
  split_ifs <;> norm_num
namespace Gap
variable (G : Gap S S')
lemma two_a0_le (hS : S.IsSimple) (hS' : S'.IsSimple) : 2 * (G.toCylArc hS hS').a0 ≤ G.e - G.p := by
  classical
  have hpe := G.hpe
  have hb := G.b_eq
  have h0 : G.p % 2 = 0 → ∀ k : Fin (G.m + 1), k.val = 0 →
      ¬ ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i := by
    intro hp k hk hall
    obtain ⟨i, hi⟩ := G.start_vertex hp
    apply hall i
    show M.vert (G.aIn k.val) = S.vertex i
    rw [G.vert_aIn hS k.val (Nat.lt_succ_iff.1 k.isLt), hk, add_zero]
    exact hi
  have hm : G.e % 2 = 0 → ∀ k : Fin (G.m + 1), k.val = G.m →
      ¬ ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i := by
    intro he k hk hall
    obtain ⟨i, hi⟩ := G.end_vertex he
    apply hall i
    show M.vert (G.aIn k.val) = S.vertex i
    rw [G.vert_aIn hS k.val (Nat.lt_succ_iff.1 k.isLt), hk, ← hb]
    exact hi
  set F := Finset.univ.filter fun k : Fin (G.m + 1) =>
    ∀ i, M.vert ((G.toCylArc hS hS').arc.inC k) ≠ S.vertex i with hF
  have hcardF : (G.toCylArc hS hS').a0 = F.card := rfl
  rw [hcardF]
  set lo : ℕ := if G.p % 2 = 0 then 1 else 0 with hlo
  set hi : ℕ := if G.e % 2 = 0 then G.m else G.m + 1 with hhi
  have hsub : F ⊆ Finset.univ.filter fun k : Fin (G.m + 1) => lo ≤ k.val ∧ k.val < hi := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    have hkm := Nat.lt_succ_iff.1 k.isLt
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hlo]; split_ifs with hp
      · by_contra hc
        exact h0 hp k (by omega) hk'
      · omega
    · rw [hhi]; split_ifs with he
      · by_contra hc
        exact hm he k (by omega) hk'
      · omega
  have hcard_le : F.card ≤ hi - lo := by
    refine (Finset.card_le_card hsub).trans ?_
    have : (Finset.univ.filter fun k : Fin (G.m + 1) => lo ≤ k.val ∧ k.val < hi) ⊆
        (Finset.Ico lo hi).attach.image (fun x => (⟨x.1 % (G.m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
          Fin (G.m + 1))) := by
      intro k hk
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
      refine Finset.mem_image.2 ⟨⟨k.val, Finset.mem_Ico.2 ⟨h1, h2⟩⟩, Finset.mem_attach _ _, ?_⟩
      apply Fin.ext
      exact Nat.mod_eq_of_lt k.isLt
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_attach, Nat.card_Ico]
  have hnb := G.not_both
  rcases Nat.mod_two_eq_zero_or_one G.p with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one G.e with he | he
  · have e1 := G.p_even hp; have e2 := G.e_even he
    have hm1 : 1 ≤ G.m := by
      by_contra hc; exact hnb (by omega) ⟨hp, he⟩
    have hl : lo = 1 := by rw [hlo, if_pos hp]
    have hh : hi = G.m := by rw [hhi, if_pos he]
    omega
  · have e1 := G.p_even hp; have e2 := G.e_odd he
    have hl : lo = 1 := by rw [hlo, if_pos hp]
    have hh : hi = G.m + 1 := by rw [hhi, if_neg (by omega)]
    omega
  · have e1 := G.p_odd hp; have e2 := G.e_even he
    have hl : lo = 0 := by rw [hlo, if_neg (by omega)]
    have hh : hi = G.m := by rw [hhi, if_pos he]
    omega
  · have e1 := G.p_odd hp; have e2 := G.e_odd he
    have hl : lo = 0 := by rw [hlo, if_neg (by omega)]
    have hh : hi = G.m + 1 := by rw [hhi, if_neg (by omega)]
    omega
end Gap
end CylArcAux
namespace TorusCoords
variable {τ : M.TorusCoords}
theorem exists_cylArc_short (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {n : ℕ} (S : M.VFCurve n) (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : M.VFCurve n') (hS' : S'.IsSimple)
    (hS'N : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hcross : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    ∃ CA : CylArc S, CA.APos A ∧
      (CA.a0 : ℤ) * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 := by
  obtain ⟨Q, hQ0⟩ := M.exists_sigmaPotential ((M.balanced_iff_balancedN A).1 hA.balanced)
  have hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c) := fun c => by
    rw [M.flow_eq_flowN]; exact hQ0 c
  have hanti : det (τ.curveCls S') (τ.curveCls S) = - det (τ.curveCls S) (τ.curveCls S') := by
    unfold det; ring
  have hSig : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) = det (τ.curveCls S) (τ.curveCls S') := by
    rw [← CylArcAux.crossing_eq_sum S S' hS, hτ.1 n' S' S.holeSet (VFCurve.holeSet_balanced hS),
      VFCurve.cls_holeSet hS τ]
  have hsum : ∑ t ∈ (Finset.range (2 * (n' + 1))).filter (CylArcAux.Ev S S'),
      (CylArcAux.evOut S S' t - CylArcAux.evIn S S' t) ≠ 0 := by
    rw [hSig]
    intro h
    apply hcross
    rw [hanti, h, neg_zero]
  obtain ⟨p, e, hp, he, hpe, hle, hgap, hne, hbd⟩ := exists_gap_short (by omega)
    (CylArcAux.Ev S S') (CylArcAux.evIn S S') (CylArcAux.evOut S S') (CylArcAux.Ev_add S S')
    (CylArcAux.evIn_add S S') (CylArcAux.evOut_add S S') CylArcAux.evIn_bounds
    CylArcAux.evOut_bounds hsum
  let G : CylArcAux.Gap S S' := ⟨p, e, hp, he, hpe, hle, hgap, hne⟩
  refine ⟨G.toCylArc hS hS', G.apos hτ hA hSN hS'N hS hS' hQ, ?_⟩
  have h2 := G.two_a0_le hS hS'
  rw [hSig] at hbd
  have habs : |det (τ.curveCls S') (τ.curveCls S)| = |det (τ.curveCls S) (τ.curveCls S')| := by
    rw [hanti, abs_neg]
  rw [habs]
  have hep : ((e - p : ℕ) : ℤ) = (e : ℤ) - p := Nat.cast_sub hpe.le
  have h2' : 2 * ((G.toCylArc hS hS').a0 : ℤ) ≤ (e : ℤ) - p := by
    have : ((2 * (G.toCylArc hS hS').a0 : ℕ) : ℤ) ≤ ((G.e - G.p : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this
    rw [show G.e = e from rfl, show G.p = p from rfl, hep] at this
    exact this
  rw [hep] at hbd
  have habs0 : 0 ≤ |det (τ.curveCls S) (τ.curveCls S')| := abs_nonneg _
  push_cast at hbd
  nlinarith
end TorusCoords
end GNW.CMap
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := GNW.PGraph._milestoneProp_5

def H2 : Prop := GNW.PGraph._milestoneProp_5 → GNW.GrunbaumNashWilliams.{0}

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 (@h1)

end OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1
