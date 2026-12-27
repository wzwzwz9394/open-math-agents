import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

-- === MOD 92: GNW.DiscExtendSep ===
section
open Classical
namespace GNW
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
public def OutEdge (k : ℕ) (y : V) : Prop :=
  k < E.Q.length ∧ E.D.Γ.adj (E.qi k) y ∧ y ≠ E.prev k ∧ y ≠ E.nxt k
public def OutLt (k : ℕ) (y : V) (k' : ℕ) (y' : V) : Prop :=
  k < k' ∨ (k = k' ∧ E.aIdx k y < E.aIdx k' y')
public def AttLe (k : ℕ) (w : V) (k' : ℕ) (w' : V) : Prop :=
  E.AttLt k w k' w' ∨ (k = k' ∧ w = w')
section SepGen
variable {G : PGraph V}
lemma sep_reachIn_restrict {B : Set V} {u v : V} (h : G.ReachIn B u v) :
    G.ReachIn {y | y ∈ B ∧ G.ReachIn B u y} u v := by
  have key : ∀ y, G.ReachIn B u y → G.ReachIn {y | y ∈ B ∧ G.ReachIn B u y} u y := by
    intro y hy
    unfold PGraph.ReachIn at hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hbc.1, ⟨hbc.2.1, hab⟩, ⟨hbc.2.2, Relation.ReflTransGen.tail hab hbc⟩⟩
  exact key v h
lemma sep_side_iff {C : List V} {side : V → Prop}
    (hs : ∀ u v, G.adj u v → u ∉ C → v ∉ C → (side u ↔ side v)) {A : Set V}
    {u v : V} (h : G.ReachIn A u v) (hA : ∀ y ∈ A, y ∉ C) : side u ↔ side v := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hbc ih => exact ih.trans (hs _ _ hbc.1 (hA _ hbc.2.1) (hA _ hbc.2.2))
lemma sep_append_adj {l₁ l₂ : List V} {x u v y : V} (h₁ : G.IsPathFT l₁ x u)
    (h₂ : G.IsPathFT l₂ v y) (huv : G.adj u v) (hd : ∀ z ∈ l₁, z ∉ l₂) :
    G.IsPathFT (l₁ ++ l₂) x y := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h₂.2.1
  have hv : v ∉ l₁ := fun h => hd v h h₂.first_mem
  have h := G.isPathFT_append (h₁.concat huv hv) h₂ (by
    intro z hz1 hz2
    rcases List.mem_append.1 hz1 with hz | hz
    · exact absurd hz2 (hd z hz)
    · exact List.mem_singleton.1 hz)
  simpa using h
lemma sep_onFace_shift {u v x : V} (h : G.adj u v) (hx : G.OnFace u v x) :
    G.OnFace v (G.rot v u) x := by
  obtain ⟨n, rfl⟩ := hx
  have h1 : G.DartOnFace u v (G.dartSeq u v n).1 (G.dartSeq u v n).2 := ⟨n, rfl⟩
  have h2 : G.DartOnFace v (G.rot v u) u v := G.dartOnFace_symm h (G.dartOnFace_one u v)
  obtain ⟨k, hk⟩ := G.dartOnFace_trans h2 h1
  exact ⟨k, by simp only [PGraph.faceSeq]; rw [hk]⟩
end SepGen
lemma sep_cycAt_of_getElem? {C : List V} (h : C ≠ []) {k : ℕ} {x : V}
    (hx : C[k % C.length]? = some x) : PGraph.cycAt C h k = x := by
  have hl : k % C.length < C.length := Nat.mod_lt _ (List.length_pos_of_ne_nil h)
  rw [List.getElem?_eq_getElem hl] at hx
  unfold PGraph.cycAt
  rw [List.get_eq_getElem]
  exact Option.some.inj hx
lemma sep_cycAt_len {C : List V} (h : C ≠ []) {p : ℕ} (hp : p = C.length) :
    PGraph.cycAt C h p = PGraph.cycAt C h 0 :=
  PGraph.cycAt_congr h (by rw [hp, Nat.mod_self, Nat.zero_mod])
lemma sep_cycAt_back {C : List V} (h : C ≠ []) {p q : ℕ} (hq : 1 ≤ q) (hp : p = q + C.length - 1) :
    PGraph.cycAt C h p = PGraph.cycAt C h (q - 1) :=
  PGraph.cycAt_congr h (by
    rw [hp, show q + C.length - 1 = q - 1 + C.length by omega, Nat.add_mod_right])
lemma sep_aIdx_eq (k : ℕ) (y : V) :
    E.aIdx k y = ExtRot.idx E.D.Γ (E.qi k) (E.prev k) y := rfl
lemma attEdge_outEdge {k : ℕ} {w : V} (h : E.AttEdge k w) : E.OutEdge k w :=
  ⟨h.1, h.2.2, fun e => E.prev_not_mem_Lset k (e ▸ h.2.1),
    fun e => E.nxt_not_mem_Lset k (e ▸ h.2.1)⟩
lemma aIdx_prev {k : ℕ} : E.aIdx k (E.prev k) = 0 := by
  rw [E.sep_aIdx_eq]; exact ExtRot.idx_self
lemma aIdx_pos {k : ℕ} {y : V} (h : E.OutEdge k y) : 0 < E.aIdx k y := by
  rcases Nat.eq_zero_or_pos (E.aIdx k y) with h0 | h0
  · exfalso
    have hs := ExtRot.idx_spec (E.adj_prev h.1) h.2.1
    rw [← E.sep_aIdx_eq, h0, Function.iterate_zero, id_eq] at hs
    exact h.2.2.1 hs.symm
  · exact h0
lemma aIdx_lt_nxt {k : ℕ} {y : V} (h : E.OutEdge k y) : E.aIdx k y < E.aIdx k (E.nxt k) := by
  rw [E.sep_aIdx_eq, E.sep_aIdx_eq]
  have hb := E.adj_prev h.1
  have hn := E.adj_nxt h.1
  have h1 := (ExtRot.rot_eq_iff hb hn).1 (E.rot_nxt h.1)
  have h2 := ExtRot.idx_lt hb h.2.1
  have h3 : ExtRot.idx E.D.Γ (E.qi k) (E.prev k) y ≠
      ExtRot.idx E.D.Γ (E.qi k) (E.prev k) (E.nxt k) :=
    fun e => h.2.2.2 (ExtRot.idx_inj hb h.2.1 hn e)
  omega
lemma aIdx_inj {k : ℕ} {y y' : V} (hk : k < E.Q.length) (hy : E.D.Γ.adj (E.qi k) y)
    (hy' : E.D.Γ.adj (E.qi k) y') (h : E.aIdx k y = E.aIdx k y') : y = y' :=
  ExtRot.idx_inj (E.adj_prev hk) hy hy' h
lemma attLt_trichotomy {k k' : ℕ} {w w' : V} (h : E.AttEdge k w) (h' : E.AttEdge k' w') :
    E.AttLt k w k' w' ∨ (k = k' ∧ w = w') ∨ E.AttLt k' w' k w := by
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy (E.aIdx k w) (E.aIdx k w') with h1 | h2 | h3
    · exact Or.inl (Or.inr ⟨rfl, h1⟩)
    · exact Or.inr (Or.inl ⟨rfl, E.aIdx_inj h.1 h.2.2 h'.2.2 h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h3⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))
lemma sep_prev_cases (k : ℕ) : E.prev k = E.D.ω ∨ (1 ≤ k ∧ E.prev k = E.qi (k - 1)) := by
  unfold prev
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr ⟨by omega, rfl⟩
lemma sep_prev_eq {k : ℕ} (hk : 1 ≤ k) : E.prev k = E.qi (k - 1) := by
  unfold prev
  rw [if_neg (by omega)]
lemma sep_nxt_cases (k : ℕ) :
    E.nxt k = E.D.ω ∨ (k + 1 < E.Q.length ∧ E.nxt k = E.qi (k + 1)) := by
  unfold nxt
  split_ifs with h
  · exact Or.inr ⟨h, rfl⟩
  · exact Or.inl rfl
lemma sep_nxt_eq {k : ℕ} (hk : k + 1 < E.Q.length) : E.nxt k = E.qi (k + 1) := by
  unfold nxt
  rw [if_pos hk]
lemma sep_nxt_last {k : ℕ} (hk : ¬ k + 1 < E.Q.length) : E.nxt k = E.D.ω := by
  unfold nxt
  rw [if_neg hk]
lemma sep_qi_reach {A : Set V} {a b : ℕ} (hab : a ≤ b) (hb : b < E.Q.length)
    (hA : ∀ j, a ≤ j → j ≤ b → E.qi j ∈ A) : E.D.Γ.ReachIn A (E.qi a) (E.qi b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact E.D.Γ.reachIn_refl A _
  | succ d ih =>
    have h1 := ih (by omega) (by omega) (fun j h1 h2 => hA j h1 (by omega))
    exact E.D.Γ.reachIn_trans h1 (E.D.Γ.reachIn_of_adj (E.qi_adj (by omega))
      (hA _ (by omega) (by omega)) (hA _ (by omega) (by omega)))
lemma sep_qi_reach_ω {A : Set V} {b : ℕ} (hb : b < E.Q.length)
    (hA : ∀ j ≤ b, E.qi j ∈ A) (hω : E.D.ω ∈ A) : E.D.Γ.ReachIn A (E.qi b) E.D.ω := by
  have h0 : E.D.Γ.adj (E.qi 0) E.D.ω := by
    rw [E.qi_zero]; exact E.D.Γ.adj_symm (E.D.t_adj _)
  exact E.D.Γ.reachIn_trans
    (E.D.Γ.reachIn_symm (E.sep_qi_reach (Nat.zero_le b) hb (fun j _ hj => hA j hj)))
    (E.D.Γ.reachIn_of_adj h0 (hA 0 (Nat.zero_le _)) hω)
lemma sep_qseg_length (k1 k3 : ℕ) : (E.qseg k1 k3).length = k3 + 1 - k1 := by
  simp [qseg]
lemma sep_qseg_getElem? {k1 k3 i : ℕ} (hi : i < k3 + 1 - k1) :
    (E.qseg k1 k3)[i]? = some (E.qi (k3 - i)) := by
  rw [qseg, List.getElem?_map, List.getElem?_range hi]
  rfl
lemma sep_qseg_mem_Q {k1 k3 : ℕ} (hk3 : k3 < E.Q.length) {x : V} (hx : x ∈ E.qseg k1 k3) :
    x ∈ E.Q := by
  obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 hx
  exact E.qi_mem (by omega)
lemma sep_qseg_isPathFT {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) :
    E.D.Γ.IsPathFT (E.qseg k1 k3) (E.qi k3) (E.qi k1) := by
  have hlen := E.sep_qseg_length k1 k3
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    rw [h] at hlen
    simp at hlen
    omega
  · unfold qseg
    rw [List.isChain_map, List.isChain_range]
    intro i hi
    have h' := E.D.Γ.adj_symm (E.qi_adj (k := k3 - (i + 1)) (by omega))
    rw [show k3 - (i + 1) + 1 = k3 - i by omega] at h'
    exact h'
  · unfold qseg
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have := E.qi_inj (by omega) (by omega) hab
    omega
  · intro x hx
    obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 hx
    exact E.qi_verts (by omega)
  · rw [List.head?_eq_getElem?, E.sep_qseg_getElem? (by omega), Nat.sub_zero]
  · rw [List.getLast?_eq_getElem?, hlen, E.sep_qseg_getElem? (by omega),
      show k3 - (k3 + 1 - k1 - 1) = k1 by omega]
lemma sep_qseg_append_isCycle {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) {O : List V}
    {o1 o3 : V} (hO : E.D.Γ.IsPathFT O o1 o3) (hOQ : ∀ x ∈ O, x ∉ E.Q)
    (h1 : E.D.Γ.adj (E.qi k1) o1) (h3 : E.D.Γ.adj (E.qi k3) o3)
    (hlen : 3 ≤ k3 + 1 - k1 + O.length) : E.D.Γ.IsCycle (E.qseg k1 k3 ++ O) := by
  have hP := sep_append_adj (E.sep_qseg_isPathFT hk hk3) hO h1
    (fun z hz hzO => hOQ z hzO (E.sep_qseg_mem_Q hk3 hz))
  refine ⟨hP.1, ?_, E.qi k3, o3, hP.2.1, hP.2.2, E.D.Γ.adj_symm h3⟩
  rw [List.length_append, E.sep_qseg_length]
  exact hlen
lemma sep_qseg_isCycle_chord {k1 k3 : ℕ} (hk : k1 + 2 ≤ k3) (hk3 : k3 < E.Q.length)
    (ha : E.D.Γ.adj (E.qi k1) (E.qi k3)) : E.D.Γ.IsCycle (E.qseg k1 k3 ++ []) := by
  rw [List.append_nil]
  have hP := E.sep_qseg_isPathFT (k1 := k1) (k3 := k3) (by omega) hk3
  refine ⟨hP.1, ?_, E.qi k3, E.qi k1, hP.2.1, hP.2.2, ha⟩
  rw [E.sep_qseg_length]
  omega
lemma sep_qpos_qi {k1 k3 : ℕ} {O : List V} (hne : E.qseg k1 k3 ++ O ≠ []) {q k : ℕ}
    (hq : q = k3 - k) (h1 : k1 ≤ k) (h3 : k ≤ k3) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne q = E.qi k := by
  apply sep_cycAt_of_getElem?
  have hl : (E.qseg k1 k3 ++ O).length = k3 + 1 - k1 + O.length := by
    rw [List.length_append, E.sep_qseg_length]
  have hq1 : q < k3 + 1 - k1 + O.length := by omega
  have hq2 : q < (E.qseg k1 k3).length := by rw [E.sep_qseg_length]; omega
  rw [hl, Nat.mod_eq_of_lt hq1, List.getElem?_append_left hq2, E.sep_qseg_getElem? (by omega),
    show k3 - q = k by omega]
lemma sep_qpos_prev {k1 k3 : ℕ} {O : List V} (hne : E.qseg k1 k3 ++ O ≠ []) {q k : ℕ}
    (hq : q = k3 - k) (h1 : k1 < k) (h3 : k ≤ k3) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne (q + 1) = E.prev k := by
  rw [E.sep_prev_eq (by omega)]
  exact E.sep_qpos_qi hne (by omega) (by omega) (by omega)
lemma sep_qpos_nxt {k1 k3 : ℕ} {O : List V} (hne : E.qseg k1 k3 ++ O ≠ []) {q k : ℕ}
    (hq : q = k3 - k) (h1 : k1 ≤ k) (h3 : k < k3) (hk3 : k3 < E.Q.length) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne (q + (E.qseg k1 k3 ++ O).length - 1) = E.nxt k := by
  rw [E.sep_nxt_eq (by omega), sep_cycAt_back hne (q := q) (by omega) rfl]
  exact E.sep_qpos_qi hne (by omega) (by omega) (by omega)
lemma sep_qpos_o1 {k1 k3 : ℕ} {O : List V} (hne : E.qseg k1 k3 ++ O ≠ []) {q : ℕ}
    (hq : q = k3 - k1) (hk : k1 ≤ k3) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne (q + 1) = (O ++ [E.qi k3]).headD E.D.ω := by
  apply sep_cycAt_of_getElem?
  rw [List.length_append, E.sep_qseg_length]
  cases O with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.append_nil]
    rw [show q + 1 = k3 + 1 - k1 by omega, Nat.mod_self, E.sep_qseg_getElem? (by omega),
      Nat.sub_zero]
    rfl
  | cons a t =>
    have hq1 : q + 1 < k3 + 1 - k1 + (a :: t).length := by simp only [List.length_cons]; omega
    have hq2 : (E.qseg k1 k3).length ≤ q + 1 := by rw [E.sep_qseg_length]; omega
    rw [Nat.mod_eq_of_lt hq1, List.getElem?_append_right hq2, E.sep_qseg_length,
      show q + 1 - (k3 + 1 - k1) = 0 by omega]
    rfl
lemma sep_qpos_o3 {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) {O : List V}
    (hne : E.qseg k1 k3 ++ O ≠ []) {q : ℕ} (hq : q = 0) :
    PGraph.cycAt (E.qseg k1 k3 ++ O) hne (q + (E.qseg k1 k3 ++ O).length - 1) =
      (E.qi k1 :: O).getLastD E.D.ω := by
  subst hq
  apply sep_cycAt_of_getElem?
  have hpos : 0 < (E.qseg k1 k3 ++ O).length := List.length_pos_of_ne_nil hne
  have hlt : (E.qseg k1 k3 ++ O).length - 1 < (E.qseg k1 k3 ++ O).length := by omega
  rw [Nat.zero_add, Nat.mod_eq_of_lt hlt, ← List.getLast?_eq_getElem?, List.getLast?_append,
    (E.sep_qseg_isPathFT hk hk3).2.2, List.getLastD_eq_getLast?, List.getLast?_cons]
  cases O.getLast? <;> rfl
lemma sep_o1_ne {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) {O : List V}
    (hC : E.D.Γ.IsCycle (E.qseg k1 k3 ++ O)) (hO : ∀ x ∈ O, x ∉ E.Q ∧ x ≠ E.D.ω) :
    (O ++ [E.qi k3]).headD E.D.ω ≠ E.prev k1 ∧ (O ++ [E.qi k3]).headD E.D.ω ≠ E.nxt k1 := by
  have hlen := hC.2.1
  rw [List.length_append, E.sep_qseg_length] at hlen
  cases O with
  | nil =>
    simp only [List.length_nil] at hlen
    show E.qi k3 ≠ E.prev k1 ∧ E.qi k3 ≠ E.nxt k1
    constructor
    · rcases E.sep_prev_cases k1 with h | ⟨h1, h⟩ <;> rw [h]
      · exact E.qi_ne_ω hk3
      · intro e
        have := E.qi_inj hk3 (by omega) e
        omega
    · rw [E.sep_nxt_eq (by omega)]
      intro e
      have := E.qi_inj hk3 (by omega) e
      omega
  | cons a t =>
    show a ≠ E.prev k1 ∧ a ≠ E.nxt k1
    have ha := hO a (by simp)
    constructor
    · rcases E.sep_prev_cases k1 with h | ⟨h1, h⟩ <;> rw [h]
      · exact ha.2
      · intro e
        exact ha.1 (by rw [e]; exact E.qi_mem (by omega))
    · rcases E.sep_nxt_cases k1 with h | ⟨h1, h⟩ <;> rw [h]
      · exact ha.2
      · intro e
        exact ha.1 (by rw [e]; exact E.qi_mem h1)
theorem sep {k1 k3 : ℕ} (hk : k1 ≤ k3) (hk3 : k3 < E.Q.length) {O : List V}
    (hC : E.D.Γ.IsCycle (E.qseg k1 k3 ++ O)) (hO : ∀ x ∈ O, x ∉ E.Q ∧ x ≠ E.D.ω)
    {k : ℕ} {w : V} (hw : E.OutEdge k w) (hwC : w ∉ E.qseg k1 k3 ++ O)
    (h1 : E.OutLt k1 ((O ++ [E.qi k3]).headD E.D.ω) k w)
    (h3 : E.OutLt k w k3 ((E.qi k1 :: O).getLastD E.D.ω)) :
    ¬ E.D.Γ.ReachIn {x | x ∉ E.qseg k1 k3 ++ O} w E.D.ω := by
  intro hreach
  have hne : E.qseg k1 k3 ++ O ≠ [] := hC.1.1
  obtain ⟨side, hs1, hs2, -, -⟩ := E.D.Γ.cycle_sides hC
  have hkk1 : k1 ≤ k := by rcases h1 with h | ⟨h, -⟩ <;> omega
  have hkk3 : k ≤ k3 := by rcases h3 with h | ⟨h, -⟩ <;> omega
  have hk1len : k1 < E.Q.length := by omega
  have hpos : 0 < (E.qseg k1 k3 ++ O).length := List.length_pos_of_ne_nil hne
  have hadj1 : E.D.Γ.adj (E.qi k1) ((O ++ [E.qi k3]).headD E.D.ω) := by
    have h := E.D.Γ.cycAt_adj hne hC (k3 - k1)
    rwa [E.sep_qpos_qi hne rfl le_rfl hk, E.sep_qpos_o1 hne rfl hk] at h
  have hadj3 : E.D.Γ.adj (E.qi k3) ((E.qi k1 :: O).getLastD E.D.ω) := by
    have h := E.D.Γ.cycAt_adj hne hC (0 + (E.qseg k1 k3 ++ O).length - 1)
    rw [E.sep_qpos_o3 hk hk3 hne rfl,
      sep_cycAt_len hne (p := 0 + (E.qseg k1 k3 ++ O).length - 1 + 1) (by omega),
      E.sep_qpos_qi hne (q := 0) (k := k3) (by omega) hk le_rfl] at h
    exact E.D.Γ.adj_symm h
  have hO1 : E.OutEdge k1 ((O ++ [E.qi k3]).headD E.D.ω) := by
    obtain ⟨hp, hn⟩ := E.sep_o1_ne hk hk3 hC hO
    exact ⟨hk1len, hadj1, hp, hn⟩
  have hb1 := E.adj_prev hk1len
  have hlow : ∀ y, (y = E.D.ω ∨ ∃ j < k1, y = E.qi j) → y ∉ E.qseg k1 k3 ++ O := by
    intro y hy hyC
    rcases List.mem_append.1 hyC with hq | ho
    · obtain ⟨j', hj1, hj3, rfl⟩ := E.mem_qseg.1 hq
      rcases hy with h | ⟨j, hj, h⟩
      · exact E.qi_ne_ω (by omega) h
      · have := E.qi_inj (by omega) (by omega) h
        omega
    · rcases hy with rfl | ⟨j, hj, rfl⟩
      · exact (hO _ ho).2 rfl
      · exact (hO _ ho).1 (E.qi_mem (by omega))
  have hpC : E.prev k1 ∉ E.qseg k1 k3 ++ O := by
    apply hlow
    rcases E.sep_prev_cases k1 with h | ⟨h1, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k1 - 1, by omega, h⟩
  have hpω : E.D.Γ.ReachIn {x | x ∉ E.qseg k1 k3 ++ O} (E.prev k1) E.D.ω := by
    rcases E.sep_prev_cases k1 with h | ⟨h1, h⟩
    · rw [h]; exact E.D.Γ.reachIn_refl _ _
    · rw [h]
      exact E.sep_qi_reach_ω (by omega) (fun j hj => hlow _ (Or.inr ⟨j, by omega, rfl⟩))
        (hlow _ (Or.inl rfl))
  have hsp : ¬ side (E.prev k1) := by
    have hpos1 := E.sep_qpos_qi hne (q := k3 - k1) (k := k1) rfl le_rfl hk
    have hpadj : E.D.Γ.adj (PGraph.cycAt _ hne (k3 - k1)) (E.prev k1) := by
      rw [hpos1]; exact hb1
    apply (hs2 (k3 - k1) (E.prev k1) hpadj hpC).2
    rw [hpos1, E.sep_qpos_o1 hne rfl hk]
    have hR : ∃ y, PGraph.cycAt _ hne (k3 - k1 + (E.qseg k1 k3 ++ O).length - 1) = y ∧
        E.D.Γ.adj (E.qi k1) y ∧ E.aIdx k1 ((O ++ [E.qi k3]).headD E.D.ω) < E.aIdx k1 y := by
      rcases hk.lt_or_eq with hlt | heq
      · exact ⟨_, E.sep_qpos_nxt hne rfl le_rfl hlt hk3, E.adj_nxt hk1len, E.aIdx_lt_nxt hO1⟩
      · rw [show k3 - k1 = 0 by omega]
        refine ⟨_, E.sep_qpos_o3 hk hk3 hne rfl, ?_, ?_⟩
        · have h := hadj3
          rw [← heq] at h
          exact h
        · rcases h1 with h1 | ⟨e1, h1⟩
          · omega
          rcases h3 with h3 | ⟨e3, h3⟩
          · omega
          rw [← e1] at h1 h3
          rw [← heq] at h3
          exact lt_trans h1 h3
    obtain ⟨y, hy, hya, hyi⟩ := hR
    rw [hy]
    exact ExtRot.inArc_of_idx_wrap hb1 hya hadj1 hb1 hyi
      (Or.inr (by show E.aIdx k1 (E.prev k1) < _; rw [E.aIdx_prev]; exact E.aIdx_pos hO1))
  have hsw : side w := by
    have hposk := E.sep_qpos_qi hne (q := k3 - k) (k := k) rfl hkk1 hkk3
    have hwadj : E.D.Γ.adj (PGraph.cycAt _ hne (k3 - k)) w := by
      rw [hposk]; exact hw.2.1
    apply (hs2 (k3 - k) w hwadj hwC).1
    rw [hposk]
    have hb := E.adj_prev hw.1
    have hpw : E.aIdx k (E.prev k) < E.aIdx k w := by rw [E.aIdx_prev]; exact E.aIdx_pos hw
    have hL : ∃ x, PGraph.cycAt _ hne (k3 - k + 1) = x ∧ E.D.Γ.adj (E.qi k) x ∧
        E.aIdx k x < E.aIdx k w := by
      rcases Nat.lt_or_ge k1 k with hlt | hge
      · exact ⟨_, E.sep_qpos_prev hne rfl hlt hkk3, hb, hpw⟩
      · have e : k1 = k := by omega
        rw [show k3 - k = k3 - k1 by omega]
        refine ⟨_, E.sep_qpos_o1 hne rfl hk, ?_, ?_⟩
        · rw [← e]; exact hadj1
        · rcases h1 with h1 | ⟨-, h1⟩
          · omega
          · rw [← e] at h1 ⊢; exact h1
    have hR : ∃ y, PGraph.cycAt _ hne (k3 - k + (E.qseg k1 k3 ++ O).length - 1) = y ∧
        E.D.Γ.adj (E.qi k) y ∧ E.aIdx k w < E.aIdx k y := by
      rcases Nat.lt_or_ge k k3 with hlt | hge
      · exact ⟨_, E.sep_qpos_nxt hne rfl hkk1 hlt hk3, E.adj_nxt hw.1, E.aIdx_lt_nxt hw⟩
      · have e : k = k3 := by omega
        rw [show k3 - k = 0 by omega]
        refine ⟨_, E.sep_qpos_o3 hk hk3 hne rfl, ?_, ?_⟩
        · rw [e]; exact hadj3
        · rcases h3 with h3 | ⟨-, h3⟩
          · omega
          · rw [e] at h3 ⊢; exact h3
    obtain ⟨x, hx, hxa, hxi⟩ := hL
    obtain ⟨y, hy, hya, hyi⟩ := hR
    rw [hx, hy]
    exact ExtRot.inArc_of_idx hb hxa hya hw.2.1 hxi hyi
  have hsω : ¬ side E.D.ω := fun h => hsp ((sep_side_iff hs1 hpω (fun y hy => hy)).2 h)
  exact hsω ((sep_side_iff hs1 hreach (fun y hy => hy)).1 hsw)
lemma sep_Lset_reach_ω {x : V} (hx : x ∈ E.Lset) :
    E.D.Γ.ReachIn {y | y = E.D.ω ∨ y ∈ E.Lset} x E.D.ω := by
  obtain ⟨hxv, hxω, hxQ, i, hi, hr⟩ := Finset.mem_filter.1 hx
  unfold PDisc.ReachOff at hr
  have hr' := sep_reachIn_restrict hr
  have h1 : E.D.Γ.ReachIn {y | y = E.D.ω ∨ y ∈ E.Lset} (E.D.t i) x := by
    refine E.D.Γ.reachIn_mono ?_ hr'
    rintro y ⟨⟨hyv, hyω, hyQ⟩, hy⟩
    exact Or.inr (Finset.mem_filter.2 ⟨hyv, hyω, hyQ, i, hi, hy⟩)
  exact E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm h1)
    (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm (E.D.t_adj i)) (Or.inr (E.t_lt_mem_Lset hi))
      (Or.inl rfl))
variable {π' : Pairing m} (P' : E.old.Linkage π')
lemma sep_sel_iff {w1 x : V} (hx : x ∈ P'.sel) :
    E.SameGroup P' w1 x ↔ E.anchors P' w1 = {x} :=
  ⟨fun h => E.sameGroup_sel P' h hx, fun h => Or.inl ⟨x, h, E.anchors_of_sel P' hx⟩⟩
lemma sep_escape_sel {w1 p : V} (hp : p ∈ P'.sel) (hng : ¬ E.SameGroup P' w1 p) :
    E.D.Γ.ReachIn {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} p E.D.ω := by
  have key : ∀ r' : V, p ≠ r' → (∀ x ∈ P'.sel, E.SameGroup P' w1 x → x = r') →
      E.D.Γ.ReachIn {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} p E.D.ω := by
    intro r' hpr hr'
    obtain ⟨i, l, hl, hlsel, hrl⟩ := E.exists_route P' hp r' hpr
    have hA : ∀ x ∈ l, x ∈ {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} := by
      intro x hx
      refine Or.inr ⟨E.sel_sub_Lset P' (hlsel x hx), fun hg => hrl ?_⟩
      rw [← hr' x (hlsel x hx) hg]
      exact hx
    exact E.D.Γ.reachIn_trans (hl.reachIn hA)
      (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm (E.D.t_adj _)) (hA _ hl.last_mem) (Or.inl rfl))
  by_cases hr : ∃ r, E.anchors P' w1 = {r}
  · obtain ⟨r, hr⟩ := hr
    refine key r (fun e => hng ((E.sep_sel_iff P' hp).2 (by rw [e]; exact hr))) ?_
    intro x hx hg
    have h := (E.sep_sel_iff P' hx).1 hg
    rw [hr] at h
    exact (Finset.singleton_inj.1 h).symm
  · refine key E.D.ω (fun e => E.ω_not_mem_sel P' (e ▸ hp)) ?_
    intro x hx hg
    exact absurd ⟨x, (E.sep_sel_iff P' hx).1 hg⟩ hr
lemma sep_escape {w1 w : V} (hw : w ∈ E.Lset) (hng : ¬ E.SameGroup P' w1 w) :
    E.D.Γ.ReachIn {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} w E.D.ω := by
  by_cases hws : w ∈ P'.sel
  · exact E.sep_escape_sel P' hws hng
  obtain ⟨p, hp, hpg⟩ : ∃ p ∈ E.anchors P' w, ¬ E.SameGroup P' w1 p := by
    by_contra hall
    push_neg at hall
    obtain ⟨p, hp⟩ := E.anchors_nonempty P' hw
    have hp1 := (E.sep_sel_iff P' (E.anchors_sub_sel P' hw hp)).1 (hall p hp)
    apply hng
    refine Or.inl ⟨p, hp1, Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq => ?_⟩⟩
    have hq1 := (E.sep_sel_iff P' (E.anchors_sub_sel P' hw hq)).1 (hall q hq)
    rw [hp1] at hq1
    exact (Finset.singleton_inj.1 hq1).symm
  obtain ⟨hpsel, z, hz, hzp⟩ := (E.mem_anchors P' hw hws).1 hp
  have hnot : ∀ y ∈ E.OComp P' w, ¬ E.SameGroup P' w1 y := fun y hy hg =>
    hng (E.sameGroup_trans P' hg (E.sameGroup_symm P' (E.sameGroup_of_OComp P' hw hws hy)))
  have hwz : E.D.Γ.ReachIn {x | x = E.D.ω ∨ (x ∈ E.Lset ∧ ¬ E.SameGroup P' w1 x)} w z := by
    have h := sep_reachIn_restrict hz.2.2
    refine E.D.Γ.reachIn_mono ?_ h
    rintro y ⟨⟨hyL, hys⟩, hy⟩
    exact Or.inr ⟨hyL, hnot y ⟨hyL, hys, hy⟩⟩
  exact E.D.Γ.reachIn_trans hwz (E.D.Γ.reachIn_trans
    (E.D.Γ.reachIn_of_adj hzp (Or.inr ⟨hz.1, hnot z hz⟩)
      (Or.inr ⟨E.sel_sub_Lset P' hpsel, hpg⟩))
    (E.sep_escape_sel P' hpsel hpg))
theorem contiguous {k1 k3 k : ℕ} {w1 w3 w : V} (h1 : E.AttEdge k1 w1) (h3 : E.AttEdge k3 w3)
    (hg : E.SameGroup P' w1 w3) (h : E.AttEdge k w) (hl : E.AttLe k1 w1 k w)
    (hr : E.AttLe k w k3 w3) : E.SameGroup P' w1 w := by
  by_contra hng
  have hl' : E.AttLt k1 w1 k w := by
    rcases hl with hl | ⟨rfl, rfl⟩
    · exact hl
    · exact absurd (E.sameGroup_refl P' h1.2.1) hng
  have hr' : E.AttLt k w k3 w3 := by
    rcases hr with hr | ⟨rfl, rfl⟩
    · exact hr
    · exact absurd hg hng
  obtain ⟨O, hO, hOg⟩ := E.D.Γ.exists_isPathFT_of_reachIn (E.sameGroup_reach P' hg)
    (E.Lset_verts h1.2.1) (E.sameGroup_refl P' h1.2.1)
  have hOg' : ∀ x ∈ O, E.SameGroup P' w1 x := hOg
  have hk13 : k1 ≤ k3 := by
    rcases hl' with h | ⟨h, -⟩ <;> rcases hr' with h' | ⟨h', -⟩ <;> omega
  have hOL : ∀ x ∈ O, x ∈ E.Lset := fun x hx => (E.sameGroup_mem_Lset P' (hOg' x hx)).2
  have hlen : 3 ≤ k3 + 1 - k1 + O.length := by
    rcases hk13.lt_or_eq with hlt | heq
    · have := List.length_pos_of_ne_nil hO.1.ne_nil
      omega
    · have hne : w1 ≠ w3 := by
        rintro rfl
        rcases hl' with h | ⟨e, h⟩ <;> rcases hr' with h' | ⟨e', h'⟩
        · omega
        · omega
        · omega
        · rw [← e] at h h'
          rw [← heq] at h'
          omega
      have := hO.two_le_length hne
      omega
  have hC := E.sep_qseg_append_isCycle hk13 h3.1 hO (fun x hx => E.Lset_not_Q (hOL x hx))
    h1.2.2 h3.2.2 hlen
  have hhead : (O ++ [E.qi k3]).headD E.D.ω = w1 := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hO.2.1
    rfl
  have hlast : (E.qi k1 :: O).getLastD E.D.ω = w3 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_cons, hO.2.2]
    rfl
  refine E.sep hk13 h3.1 hC (fun x hx => ⟨E.Lset_not_Q (hOL x hx), E.Lset_ne_ω (hOL x hx)⟩)
    (E.attEdge_outEdge h) ?_ (by rw [hhead]; exact hl') (by rw [hlast]; exact hr') ?_
  · intro hwC
    rcases List.mem_append.1 hwC with hq | ho
    · exact E.Lset_not_Q h.2.1 (E.sep_qseg_mem_Q h3.1 hq)
    · exact hng (hOg' w ho)
  · refine E.D.Γ.reachIn_mono ?_ (E.sep_escape P' h.2.1 hng)
    intro x hx
    simp only [Set.mem_ofPred_eq]
    intro hxC
    rcases List.mem_append.1 hxC with hq | ho
    · have hxQ := E.sep_qseg_mem_Q h3.1 hq
      rcases hx with rfl | ⟨hxL, -⟩
      · exact E.hQω hxQ
      · exact E.Lset_not_Q hxL hxQ
    · rcases hx with rfl | ⟨-, hxg⟩
      · exact E.Lset_ne_ω (hOL _ ho) rfl
      · exact hxg (hOg' x ho)
theorem noStraddleX {j1 j3 k : ℕ} {y1 y3 w : V} (hk : j1 < k ∧ k < j3) (hj3 : j3 < E.Q.length)
    (hy1 : E.IsX y1) (hy3 : E.IsX y3) (a1 : E.D.Γ.adj (E.qi j1) y1) (a3 : E.D.Γ.adj (E.qi j3) y3)
    (hr : E.D.Γ.ReachIn {x | E.IsX x} y1 y3) (h : E.AttEdge k w) : False := by
  obtain ⟨O, hO, hOX⟩ := E.D.Γ.exists_isPathFT_of_reachIn hr hy1.1 hy1
  have hOX' : ∀ x ∈ O, E.IsX x := hOX
  have hOpos := List.length_pos_of_ne_nil hO.1.ne_nil
  have hC := E.sep_qseg_append_isCycle (k1 := j1) (k3 := j3) (by omega) hj3 hO
    (fun x hx => (hOX' x hx).2.2.1) a1 a3 (by omega)
  refine E.sep (by omega) hj3 hC (fun x hx => ⟨(hOX' x hx).2.2.1, (hOX' x hx).2.1⟩)
    (E.attEdge_outEdge h) ?_ (Or.inl hk.1) (Or.inl hk.2) ?_
  · intro hwC
    rcases List.mem_append.1 hwC with hq | ho
    · exact E.Lset_not_Q h.2.1 (E.sep_qseg_mem_Q hj3 hq)
    · exact (hOX' w ho).2.2.2 h.2.1
  · refine E.D.Γ.reachIn_mono ?_ (E.sep_Lset_reach_ω h.2.1)
    intro x hx
    simp only [Set.mem_ofPred_eq]
    intro hxC
    rcases List.mem_append.1 hxC with hq | ho
    · have hxQ := E.sep_qseg_mem_Q hj3 hq
      rcases hx with rfl | hxL
      · exact E.hQω hxQ
      · exact E.Lset_not_Q hxL hxQ
    · rcases hx with rfl | hxL
      · exact (hOX' _ ho).2.1 rfl
      · exact (hOX' x ho).2.2.2 hxL
theorem noStraddleChord {j1 j3 k : ℕ} {w : V} (hk : j1 < k ∧ k < j3) (hj3 : j3 < E.Q.length)
    (ha : E.D.Γ.adj (E.qi j1) (E.qi j3)) (h : E.AttEdge k w) : False := by
  have hC := E.sep_qseg_isCycle_chord (by omega) hj3 ha
  refine E.sep (O := []) (by omega) hj3 hC (by simp) (E.attEdge_outEdge h) ?_
    (Or.inl hk.1) (Or.inl hk.2) ?_
  · rw [List.append_nil]
    exact fun hq => E.Lset_not_Q h.2.1 (E.sep_qseg_mem_Q hj3 hq)
  · refine E.D.Γ.reachIn_mono ?_ (E.sep_Lset_reach_ω h.2.1)
    intro x hx
    simp only [Set.mem_ofPred_eq, List.append_nil]
    intro hq
    have hxQ := E.sep_qseg_mem_Q hj3 hq
    rcases hx with rfl | hxL
    · exact E.hQω hxQ
    · exact E.Lset_not_Q hxL hxQ
lemma sep_groupPath {w1 : V} (hw1 : w1 ∈ E.Lset) (hone : ¬ E.TwoAnchor P' w1) :
    ∃ (M : List V) (i : Fin m), E.D.Γ.IsPathFT M w1 (E.D.t (Fin.castLE (by omega) i)) ∧
      ∀ y ∈ M, y ∈ E.Lset ∧ (E.SameGroup P' w1 y ∨ y ∈ P'.sel) := by
  obtain ⟨r1, hr1⟩ : ∃ r, E.anchors P' w1 = {r} := by
    by_cases hws : w1 ∈ P'.sel
    · exact ⟨w1, E.anchors_of_sel P' hws⟩
    · have he : E.anchors P' w1 = E.old.Γ.att P'.S w1 := by
        unfold anchors; rw [if_neg hws]
      have hc : (E.anchors P' w1).card ≤ 1 := by
        rw [he]
        by_contra hc
        exact hone ⟨hws, by omega⟩
      obtain ⟨r, hr⟩ := E.anchors_nonempty P' hw1
      exact ⟨r, Finset.eq_singleton_iff_unique_mem.2
        ⟨hr, fun q hq => Finset.card_le_one.1 hc q hq r hr⟩⟩
  have hr1sel : r1 ∈ P'.sel :=
    E.anchors_sub_sel P' hw1 (by rw [hr1]; exact Finset.mem_singleton_self _)
  have hg : E.SameGroup P' w1 r1 := Or.inl ⟨r1, hr1, E.anchors_of_sel P' hr1sel⟩
  obtain ⟨L1, hL1, hL1g⟩ := E.D.Γ.exists_isPathFT_of_reachIn (E.sameGroup_reach P' hg)
    (E.Lset_verts hw1) (E.sameGroup_refl P' hw1)
  have hL1g' : ∀ z ∈ L1, E.SameGroup P' w1 z := hL1g
  obtain ⟨i, R, hR, hRsel, -⟩ := E.exists_route P' hr1sel E.D.ω
    (fun e => E.ω_not_mem_sel P' (e ▸ hr1sel))
  refine ⟨L1 ++ R.tail, i, E.D.Γ.isPathFT_append hL1 hR ?_, ?_⟩
  · intro z hz1 hz2
    have h := E.sameGroup_sel P' (hL1g' z hz1) (hRsel z hz2)
    rw [hr1] at h
    exact (Finset.singleton_inj.1 h).symm
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨(E.sameGroup_mem_Lset P' (hL1g' y hy)).2, Or.inl (hL1g' y hy)⟩
    · have h := hRsel y (List.mem_of_mem_tail hy)
      exact ⟨E.sel_sub_Lset P' h, Or.inr h⟩
lemma sep_ωcons_isCycle {N : List V} {a b : V} (hN : E.D.Γ.IsPathFT N a b) (hω : E.D.ω ∉ N)
    (ha : E.D.Γ.adj E.D.ω a) (hb : E.D.Γ.adj b E.D.ω) (hlen : 2 ≤ N.length) :
    E.D.Γ.IsCycle (E.D.ω :: N) := by
  have h := hN.cons ha hω
  refine ⟨h.1, ?_, E.D.ω, b, h.2.1, h.2.2, hb⟩
  simp only [List.length_cons]
  omega
lemma sep_finRotate :
    finRotate (m + 2) ⟨m - 1, by have := E.hm; omega⟩ = ⟨m, by omega⟩ := by
  have := E.hm
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  · show m - 1 + 1 = m
    omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_last] at h'
    omega
lemma sep_spos_ω {L : List V} (h : E.D.ω :: L ≠ []) : PGraph.cycAt _ h 0 = E.D.ω := by
  apply sep_cycAt_of_getElem?
  simp
public def sepC1 (s : ℕ) (M : List V) : List V := E.D.ω :: ((E.qseg 0 s).reverse ++ M)
lemma sep_sC1_length (s : ℕ) (M : List V) : (E.sepC1 s M).length = s + 2 + M.length := by
  unfold sepC1
  rw [List.length_cons, List.length_append, List.length_reverse, E.sep_qseg_length]
  omega
lemma sep_spos_qi {s : ℕ} {M : List V} (h : E.sepC1 s M ≠ []) {p j : ℕ} (hp : p = j + 1)
    (hj : j ≤ s) : PGraph.cycAt _ h p = E.qi j := by
  apply sep_cycAt_of_getElem?
  subst hp
  have hl1 : j + 1 < s + 2 + M.length := by omega
  have hl2 : j < ((E.qseg 0 s).reverse).length := by
    rw [List.length_reverse, E.sep_qseg_length]; omega
  have hl3 : j < (E.qseg 0 s).length := by rw [E.sep_qseg_length]; omega
  rw [E.sep_sC1_length, Nat.mod_eq_of_lt hl1]
  unfold sepC1
  rw [List.getElem?_cons_succ, List.getElem?_append_left hl2, List.getElem?_reverse hl3,
    E.sep_qseg_length, E.sep_qseg_getElem? (by omega), show s - (s + 1 - 0 - 1 - j) = j by omega]
lemma sep_spos_w {s : ℕ} {M : List V} {w1 : V} (hM : M.head? = some w1)
    (h : E.sepC1 s M ≠ []) {p : ℕ} (hp : p = s + 1 + 1) : PGraph.cycAt _ h p = w1 := by
  apply sep_cycAt_of_getElem?
  subst hp
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hM
  have hl1 : s + 1 + 1 < s + 2 + (w1 :: t).length := by simp only [List.length_cons]; omega
  have hl2 : ((E.qseg 0 s).reverse).length ≤ s + 1 := by
    rw [List.length_reverse, E.sep_qseg_length]; omega
  rw [E.sep_sC1_length, Nat.mod_eq_of_lt hl1]
  unfold sepC1
  rw [List.getElem?_cons_succ, List.getElem?_append_right hl2, List.length_reverse,
    E.sep_qseg_length, show s + 1 - (s + 1 - 0) = 0 by omega, List.getElem?_cons_zero]
lemma sep_spos_ω' {s : ℕ} {M : List V} (h : E.sepC1 s M ≠ []) : PGraph.cycAt _ h 0 = E.D.ω := by
  apply sep_cycAt_of_getElem?
  unfold sepC1
  simp
lemma sep_spos_prev {s : ℕ} {M : List V} (h : E.sepC1 s M ≠ []) :
    PGraph.cycAt _ h (s + 1 + (E.sepC1 s M).length - 1) = E.prev s := by
  rw [sep_cycAt_back h (q := s + 1) (by omega) rfl, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    rw [E.sep_spos_ω' h]
    simp [ExtData.prev]
  · rw [E.sep_prev_eq hs]
    exact E.sep_spos_qi h (by omega) (by omega)
theorem startSide {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) (hone : ¬ E.TwoAnchor P' w1)
    {x z : V} (hx : x ∈ E.D.seg ⟨m - 1, by have := E.hm; omega⟩)
    (hz : (∃ j, s1 < j ∧ j < E.Q.length ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z))
    (hr : E.D.Γ.ReachIn {y | (∀ j ≤ s1, y ≠ E.qi j) ∧ y ∉ P'.sel ∧ y ≠ E.D.ω ∧
      ¬ E.SameGroup P' w1 y} z x) : False := by
  obtain ⟨⟨hs1len, hw1L, hw1adj⟩, -, hfirst⟩ := hf
  obtain ⟨M, i, hM, hMm⟩ := E.sep_groupPath P' hw1L hone
  have hQ := (E.sep_qseg_isPathFT (Nat.zero_le s1) hs1len).reverse
  have hN := sep_append_adj hQ hM hw1adj (fun y hy hyM =>
    E.Lset_not_Q (hMm y hyM).1 (E.sep_qseg_mem_Q hs1len (List.mem_reverse.1 hy)))
  have hωN : E.D.ω ∉ (E.qseg 0 s1).reverse ++ M := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact E.hQω (E.sep_qseg_mem_Q hs1len (List.mem_reverse.1 h))
    · exact E.Lset_ne_ω (hMm _ h).1 rfl
  have hMlen : 0 < M.length := List.length_pos_of_ne_nil hM.1.ne_nil
  have hC : E.D.Γ.IsCycle (E.sepC1 s1 M) := by
    refine E.sep_ωcons_isCycle hN hωN (by rw [E.qi_zero]; exact E.D.t_adj _)
      (E.D.Γ.adj_symm (E.D.t_adj _)) ?_
    rw [List.length_append, List.length_reverse, E.sep_qseg_length]
    omega
  have hne := hC.1.1
  obtain ⟨side, hs1, hs2, -, hs4⟩ := E.D.Γ.cycle_sides hC
  have hmem : ∀ y ∈ E.sepC1 s1 M, y = E.D.ω ∨ (∃ j ≤ s1, y = E.qi j) ∨
      (y ∈ E.Lset ∧ (E.SameGroup P' w1 y ∨ y ∈ P'.sel)) := by
    intro y hy
    unfold sepC1 at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inl rfl
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨j, -, hj, rfl⟩ := E.mem_qseg.1 (List.mem_reverse.1 hy)
      exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inr (hMm y hy))
  have hA : ∀ y ∈ {y | (∀ j ≤ s1, y ≠ E.qi j) ∧ y ∉ P'.sel ∧ y ≠ E.D.ω ∧
      ¬ E.SameGroup P' w1 y}, y ∉ E.sepC1 s1 M := by
    rintro y ⟨h1, h2, h3, h4⟩ hy
    rcases hmem y hy with h | ⟨j, hj, h⟩ | ⟨-, h | h⟩
    · exact h3 h
    · exact h1 j hj h
    · exact h4 h
    · exact h2 h
  have hQhigh : ∀ j, s1 < j → j < E.Q.length → E.qi j ∉ E.sepC1 s1 M := by
    intro j hj1 hj2 hy
    rcases hmem _ hy with h | ⟨j', hj', h⟩ | ⟨hL, -⟩
    · exact E.qi_ne_ω hj2 h
    · have := E.qi_inj hj2 (by omega) h
      omega
    · exact E.Lset_not_Q hL (E.qi_mem hj2)
  have hzC : z ∉ E.sepC1 s1 M := by
    rcases hz with ⟨j, hj1, hj2, rfl⟩ | ⟨k, hk, hzs, hzg⟩
    · exact hQhigh j hj1 hj2
    · intro hy
      rcases hmem z hy with h | ⟨j, hj, h⟩ | ⟨-, h | h⟩
      · exact E.Lset_ne_ω hk.2.1 h
      · exact E.Lset_not_Q hk.2.1 (by rw [h]; exact E.qi_mem (by omega))
      · exact hzg h
      · exact hzs h
  have hxC : x ∉ E.sepC1 s1 M := by
    by_cases hzx : z = x
    · rw [← hzx]; exact hzC
    · exact hA x (E.D.Γ.reachIn_mem_right hr hzx).1
  have hsx : ¬ side x := by
    refine hs4 0 x ?_ hxC
    rw [E.sep_spos_ω' hne, E.sep_spos_qi hne (p := 0 + 1) (j := 0) rfl (Nat.zero_le _), E.qi_zero]
    obtain ⟨-, hxf⟩ := hx
    have h := sep_onFace_shift (E.D.Γ.adj_symm (E.D.t_adj ⟨m - 1, by have := E.hm; omega⟩)) hxf
    rwa [E.D.t_rot, E.sep_finRotate] at h
  have hsz : ¬ side z := fun h => hsx ((sep_side_iff hs1 hr hA).1 h)
  have hO1 : E.OutEdge s1 w1 := E.attEdge_outEdge ⟨hs1len, hw1L, hw1adj⟩
  have hb := E.adj_prev hs1len
  have harc : ∀ y, E.D.Γ.adj (E.qi s1) y → y ∉ E.sepC1 s1 M →
      E.aIdx s1 w1 < E.aIdx s1 y → side y := by
    intro y hy hyC hlt
    have hposs := E.sep_spos_qi hne (p := s1 + 1) (j := s1) rfl le_rfl
    have hyadj : E.D.Γ.adj (PGraph.cycAt _ hne (s1 + 1)) y := by rw [hposs]; exact hy
    apply (hs2 (s1 + 1) y hyadj hyC).1
    rw [hposs, E.sep_spos_w hM.2.1 hne rfl, E.sep_spos_prev hne]
    exact ExtRot.inArc_of_idx_wrap hb hw1adj hb hy
      (by show E.aIdx s1 (E.prev s1) < E.aIdx s1 w1; rw [E.aIdx_prev]; exact E.aIdx_pos hO1)
      (Or.inl hlt)
  have hhigh : ∀ j, s1 < j → j < E.Q.length → side (E.qi j) := by
    intro j hj1 hj2
    have hn := E.sep_nxt_eq (k := s1) (by omega)
    have hsn : side (E.qi (s1 + 1)) := by
      rw [← hn]
      exact harc _ (E.adj_nxt hs1len) (by rw [hn]; exact hQhigh _ (by omega) (by omega))
        (E.aIdx_lt_nxt hO1)
    exact (sep_side_iff hs1
      (E.sep_qi_reach (A := {y | y ∉ E.sepC1 s1 M}) (a := s1 + 1) (b := j) (by omega) hj2
        (fun j' h1 h2 => hQhigh j' (by omega) (by omega))) (fun y hy => hy)).1 hsn
  rcases hz with ⟨j, hj1, hj2, rfl⟩ | ⟨k, hk, hzs, hzg⟩
  · exact hsz (hhigh j hj1 hj2)
  · have hnot := hfirst k z hk (Nat.zero_le k)
    have hzw : z ≠ w1 := fun e => hzg (by rw [e]; exact E.sameGroup_refl P' hw1L)
    rcases Nat.lt_or_ge s1 k with hlt | hge
    · apply hsz
      exact (hs1 _ _ hk.2.2 (hQhigh k hlt hk.1) hzC).1 (hhigh k hlt hk.1)
    · have e : k = s1 := by
        by_contra hne'
        exact hnot (Or.inl (by omega))
      rw [e] at hk hnot
      apply hsz
      refine harc z hk.2.2 hzC ?_
      rcases Nat.lt_trichotomy (E.aIdx s1 w1) (E.aIdx s1 z) with h | h | h
      · exact h
      · exact absurd (E.aIdx_inj hk.1 hw1adj hk.2.2 h).symm hzw
      · exact (hnot (Or.inr ⟨rfl, h⟩)).elim
public def sepC2 (t : ℕ) (M2 : List V) : List V :=
  E.D.ω :: (M2 ++ (E.qseg t (E.Q.length - 1)).reverse)
lemma sep_sC2_length {t : ℕ} (ht : t ≤ E.Q.length - 1) (M2 : List V) :
    (E.sepC2 t M2).length = M2.length + (E.Q.length - t) + 1 := by
  have := E.two_le_length
  unfold sepC2
  rw [List.length_cons, List.length_append, List.length_reverse, E.sep_qseg_length]
  omega
lemma sep_epos_w {t : ℕ} (ht : t ≤ E.Q.length - 1) {M2 : List V} {w1 : V}
    (hM : M2.getLast? = some w1) (h : E.sepC2 t M2 ≠ []) {p : ℕ} (hp : p = M2.length) :
    PGraph.cycAt _ h p = w1 := by
  apply sep_cycAt_of_getElem?
  subst hp
  have hpos : 0 < M2.length := by
    rcases M2 with _ | ⟨a, l⟩
    · simp at hM
    · simp
  have hl1 : M2.length < M2.length + (E.Q.length - t) + 1 := by omega
  have hl2 : M2.length - 1 < M2.length := by omega
  rw [E.sep_sC2_length ht, Nat.mod_eq_of_lt hl1]
  unfold sepC2
  rw [show M2.length = M2.length - 1 + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left hl2, ← List.getLast?_eq_getElem?, hM]
lemma sep_epos_qi {t : ℕ} (ht : t ≤ E.Q.length - 1) {M2 : List V} (h : E.sepC2 t M2 ≠ [])
    {p j : ℕ} (hp : p = M2.length + 1 + j) (hj : t + j ≤ E.Q.length - 1) :
    PGraph.cycAt _ h p = E.qi (t + j) := by
  apply sep_cycAt_of_getElem?
  subst hp
  have := E.two_le_length
  have hl1 : M2.length + 1 + j < M2.length + (E.Q.length - t) + 1 := by omega
  have hl2 : M2.length ≤ M2.length + j := by omega
  have hl3 : j < (E.qseg t (E.Q.length - 1)).length := by rw [E.sep_qseg_length]; omega
  rw [E.sep_sC2_length ht, Nat.mod_eq_of_lt hl1]
  unfold sepC2
  rw [show M2.length + 1 + j = M2.length + j + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right hl2, show M2.length + j - M2.length = j by omega,
    List.getElem?_reverse hl3, E.sep_qseg_length, E.sep_qseg_getElem? (by omega),
    show E.Q.length - 1 - (E.Q.length - 1 + 1 - t - 1 - j) = t + j by omega]
lemma sep_epos_ω {t : ℕ} {M2 : List V} (h : E.sepC2 t M2 ≠ []) {p : ℕ}
    (hp : p = (E.sepC2 t M2).length) : PGraph.cycAt _ h p = E.D.ω := by
  rw [sep_cycAt_len h hp]
  apply sep_cycAt_of_getElem?
  unfold sepC2
  simp
theorem endSide {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) (hone : ¬ E.TwoAnchor P' w1)
    {x z : V} (hx : x ∈ E.D.seg ⟨m + 1, by omega⟩)
    (hz : (∃ j, j < t1 ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z))
    (hr : E.D.Γ.ReachIn {y | (∀ j, t1 ≤ j → j < E.Q.length → y ≠ E.qi j) ∧ y ∉ P'.sel ∧
      y ≠ E.D.ω ∧ ¬ E.SameGroup P' w1 y} z x) : False := by
  obtain ⟨⟨ht1len, hw1L, hw1adj⟩, hlast⟩ := hl
  obtain ⟨M, i, hM, hMm⟩ := E.sep_groupPath P' hw1L hone
  have hn1 : E.Q.length - 1 < E.Q.length := by omega
  have ht1 : t1 ≤ E.Q.length - 1 := by omega
  have hQ := (E.sep_qseg_isPathFT ht1 hn1).reverse
  have hN := sep_append_adj hM.reverse hQ (E.D.Γ.adj_symm hw1adj) (fun y hyM hy =>
    E.Lset_not_Q (hMm y (List.mem_reverse.1 hyM)).1
      (E.sep_qseg_mem_Q hn1 (List.mem_reverse.1 hy)))
  have hωN : E.D.ω ∉ M.reverse ++ (E.qseg t1 (E.Q.length - 1)).reverse := by
    intro h
    rcases List.mem_append.1 h with h | h
    · exact E.Lset_ne_ω (hMm _ (List.mem_reverse.1 h)).1 rfl
    · exact E.hQω (E.sep_qseg_mem_Q hn1 (List.mem_reverse.1 h))
  have hMlen : 0 < M.length := List.length_pos_of_ne_nil hM.1.ne_nil
  have hC : E.D.Γ.IsCycle (E.sepC2 t1 M.reverse) := by
    refine E.sep_ωcons_isCycle hN hωN (E.D.t_adj _)
      (by rw [E.qi_last]; exact E.D.Γ.adj_symm (E.D.t_adj _)) ?_
    rw [List.length_append, List.length_reverse, List.length_reverse, E.sep_qseg_length]
    omega
  have hne := hC.1.1
  obtain ⟨side, hs1, hs2, -, hs4⟩ := E.D.Γ.cycle_sides hC
  have hMr : M.reverse.getLast? = some w1 := by rw [List.getLast?_reverse]; exact hM.2.1
  have hmem : ∀ y ∈ E.sepC2 t1 M.reverse, y = E.D.ω ∨
      (∃ j, t1 ≤ j ∧ j < E.Q.length ∧ y = E.qi j) ∨
      (y ∈ E.Lset ∧ (E.SameGroup P' w1 y ∨ y ∈ P'.sel)) := by
    intro y hy
    unfold sepC2 at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inl rfl
    rcases List.mem_append.1 hy with hy | hy
    · exact Or.inr (Or.inr (hMm y (List.mem_reverse.1 hy)))
    · obtain ⟨j, hj1, hj, rfl⟩ := E.mem_qseg.1 (List.mem_reverse.1 hy)
      exact Or.inr (Or.inl ⟨j, hj1, by omega, rfl⟩)
  have hA : ∀ y ∈ {y | (∀ j, t1 ≤ j → j < E.Q.length → y ≠ E.qi j) ∧ y ∉ P'.sel ∧
      y ≠ E.D.ω ∧ ¬ E.SameGroup P' w1 y}, y ∉ E.sepC2 t1 M.reverse := by
    rintro y ⟨h1, h2, h3, h4⟩ hy
    rcases hmem y hy with h | ⟨j, hj1, hj2, h⟩ | ⟨-, h | h⟩
    · exact h3 h
    · exact h1 j hj1 hj2 h
    · exact h4 h
    · exact h2 h
  have hQlow : ∀ j, j < t1 → E.qi j ∉ E.sepC2 t1 M.reverse := by
    intro j hj hy
    rcases hmem _ hy with h | ⟨j', hj1, hj2, h⟩ | ⟨hL, -⟩
    · exact E.qi_ne_ω (by omega) h
    · have := E.qi_inj (by omega) hj2 h
      omega
    · exact E.Lset_not_Q hL (E.qi_mem (by omega))
  have hzC : z ∉ E.sepC2 t1 M.reverse := by
    rcases hz with ⟨j, hj, rfl⟩ | ⟨k, hk, hzs, hzg⟩
    · exact hQlow j hj
    · intro hy
      rcases hmem z hy with h | ⟨j, -, hj2, h⟩ | ⟨-, h | h⟩
      · exact E.Lset_ne_ω hk.2.1 h
      · exact E.Lset_not_Q hk.2.1 (by rw [h]; exact E.qi_mem hj2)
      · exact hzg h
      · exact hzs h
  have hxC : x ∉ E.sepC2 t1 M.reverse := by
    by_cases hzx : z = x
    · rw [← hzx]; exact hzC
    · exact hA x (E.D.Γ.reachIn_mem_right hr hzx).1
  have hL := E.sep_sC2_length ht1 M.reverse
  have hsx : ¬ side x := by
    refine hs4 ((E.sepC2 t1 M.reverse).length - 1) x ?_ hxC
    rw [E.sep_epos_qi ht1 hne (p := (E.sepC2 t1 M.reverse).length - 1) (j := E.Q.length - 1 - t1)
        (by omega) (by omega),
      E.sep_epos_ω hne (p := (E.sepC2 t1 M.reverse).length - 1 + 1) (by omega), show t1 + (E.Q.length - 1 - t1) = E.Q.length - 1 by omega,
      E.qi_last]
    obtain ⟨-, hxf⟩ := hx
    exact hxf
  have hsz : ¬ side z := fun h => hsx ((sep_side_iff hs1 hr hA).1 h)
  have hO1 : E.OutEdge t1 w1 := E.attEdge_outEdge ⟨ht1len, hw1L, hw1adj⟩
  have hb := E.adj_prev ht1len
  have hpost := E.sep_epos_qi ht1 hne (p := M.reverse.length + 1) (j := 0) rfl (by omega)
  rw [Nat.add_zero] at hpost
  have harc : ∀ y, E.D.Γ.adj (E.qi t1) y → y ∉ E.sepC2 t1 M.reverse →
      E.aIdx t1 y < E.aIdx t1 w1 → side y := by
    intro y hy hyC hlt
    have hyadj : E.D.Γ.adj (PGraph.cycAt _ hne (M.reverse.length + 1)) y := by
      rw [hpost]; exact hy
    apply (hs2 (M.reverse.length + 1) y hyadj hyC).1
    have hnx : PGraph.cycAt _ hne (M.reverse.length + 1 + 1) = E.nxt t1 := by
      by_cases ht : t1 + 1 < E.Q.length
      · rw [E.sep_nxt_eq ht]
        exact E.sep_epos_qi ht1 hne (j := 1) rfl (by omega)
      · rw [E.sep_nxt_last ht]
        exact E.sep_epos_ω hne (by omega)
    rw [hpost, hnx, sep_cycAt_back hne (q := M.reverse.length + 1) (by omega) rfl,
      Nat.add_sub_cancel, E.sep_epos_w ht1 hMr hne rfl]
    exact ExtRot.inArc_of_idx_wrap hb (E.adj_nxt ht1len) hw1adj hy (E.aIdx_lt_nxt hO1)
      (Or.inr hlt)
  have hlow : ∀ j, j < t1 → side (E.qi j) := by
    intro j hj
    have hp := E.sep_prev_eq (k := t1) (by omega)
    have hsp : side (E.qi (t1 - 1)) := by
      rw [← hp]
      refine harc _ hb (by rw [hp]; exact hQlow _ (by omega)) ?_
      rw [E.aIdx_prev]
      exact E.aIdx_pos hO1
    exact (sep_side_iff hs1
      (E.sep_qi_reach (A := {y | y ∉ E.sepC2 t1 M.reverse}) (a := j) (b := t1 - 1) (by omega)
        (by omega) (fun j' h1 h2 => hQlow j' (by omega))) (fun y hy => hy)).2 hsp
  rcases hz with ⟨j, hj, rfl⟩ | ⟨k, hk, hzs, hzg⟩
  · exact hsz (hlow j hj)
  · have hnot := hlast k z hk
    have hzw : z ≠ w1 := fun e => hzg (by rw [e]; exact E.sameGroup_refl P' hw1L)
    rcases Nat.lt_or_ge k t1 with hlt | hge
    · apply hsz
      exact (hs1 _ _ hk.2.2 (hQlow k hlt) hzC).1 (hlow k hlt)
    · have e : k = t1 := by
        by_contra hne'
        exact hnot (Or.inl (by omega))
      rw [e] at hk hnot
      apply hsz
      refine harc z hk.2.2 hzC ?_
      rcases Nat.lt_trichotomy (E.aIdx t1 z) (E.aIdx t1 w1) with h | h | h
      · exact h
      · exact absurd (E.aIdx_inj hk.1 hk.2.2 hw1adj h) hzw
      · exact (hnot (Or.inr ⟨rfl, h⟩)).elim
end ExtData
end GNW
end

-- === MOD 93: GNW.DiscExtendLocalList ===
section
open Classical
namespace GNW
namespace ELoc
variable {V : Type*}
lemma lst_pair_cons_cons {a b x y : V} {l : List V} :
    [a, b] <:+: x :: y :: l ↔ (a = x ∧ b = y) ∨ [a, b] <:+: y :: l := by
  rw [List.infix_cons_iff]
  simp [List.cons_prefix_cons]
lemma lst_not_pair_singleton {a b x : V} : ¬ [a, b] <:+: [x] := by
  intro h; simpa using h.length_le
lemma lst_mem_tail_of_pair {a b x : V} {l : List V} (h : [a, b] <:+: x :: l) : b ∈ l := by
  rcases List.infix_cons_iff.1 h with h | h
  · rw [List.cons_prefix_cons] at h
    exact h.2.subset (by simp)
  · exact h.subset (by simp)
lemma lst_pair_reverse {l : List V} {x y : V} (h : [x, y] <:+: l) : [y, x] <:+: l.reverse := by
  rw [show [y, x] = [x, y].reverse by simp, List.reverse_infix]; exact h
lemma pair_unique_right {l : List V} (hl : l.Nodup) {a b c : V} (h1 : [a, b] <:+: l)
    (h2 : [a, c] <:+: l) : b = c := by
  induction l with
  | nil => simp at h1
  | cons x t ih =>
    cases t with
    | nil => exact absurd h1 lst_not_pair_singleton
    | cons y t =>
      have hx : x ∉ y :: t := (List.nodup_cons.1 hl).1
      have ht : (y :: t).Nodup := (List.nodup_cons.1 hl).2
      rcases lst_pair_cons_cons.1 h1 with ⟨e1, e2⟩ | h1
      · rcases lst_pair_cons_cons.1 h2 with ⟨-, e3⟩ | h2
        · rw [e2, e3]
        · exact absurd (e1 ▸ h2.subset (by simp)) hx
      · rcases lst_pair_cons_cons.1 h2 with ⟨e1, -⟩ | h2
        · exact absurd (e1 ▸ h1.subset (by simp)) hx
        · exact ih ht h1 h2
lemma pair_unique_left {l : List V} (hl : l.Nodup) {a b c : V} (h1 : [b, a] <:+: l)
    (h2 : [c, a] <:+: l) : b = c :=
  pair_unique_right (List.nodup_reverse.2 hl) (lst_pair_reverse h1) (lst_pair_reverse h2)
lemma pair_infix_append {l₁ l₂ : List V} {a b : V} (ha : l₁.getLast? = some a)
    (hb : l₂.head? = some b) : [a, b] <:+: l₁ ++ l₂ := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 ha
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hb
  exact ⟨s, t, by simp⟩
lemma pair_infix_getElem (l : List V) (i : ℕ) (hi : i + 1 < l.length) :
    [l[i], l[i + 1]] <:+: l := by
  induction i generalizing l with
  | zero =>
    match l, hi with
    | [], hi => simp at hi
    | [_], hi => simp at hi
    | x :: y :: t, _ => exact ⟨[], t, by simp⟩
  | succ i ih =>
    match l, hi with
    | [], hi => simp at hi
    | x :: t, hi =>
      have h := ih t (by simp only [List.length_cons] at hi; omega)
      simpa using h.trans (List.suffix_cons x t).isInfix
lemma infix_ne_head {l : List V} (hl : l.Nodup) {x y r : V} (h : [x, y] <:+: l)
    (hr : l.head? = some r) : y ≠ r := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hr
  intro e
  exact (List.nodup_cons.1 hl).1 (e ▸ lst_mem_tail_of_pair h)
lemma infix_ne_last {l : List V} (hl : l.Nodup) {y z e : V} (h : [y, z] <:+: l)
    (he : l.getLast? = some e) : y ≠ e :=
  infix_ne_head (List.nodup_reverse.2 hl) (lst_pair_reverse h) (by rw [List.head?_reverse]; exact he)
lemma usesEdge_mid {l : List V} (hl : l.Nodup) {x y z w : V} (h : [x, y, z] <:+: l)
    (hw : UsesEdge l y w) : w = x ∨ w = z := by
  have hxy : [x, y] <:+: l := (show [x, y] <:+: [x, y, z] from ⟨[], [z], rfl⟩).trans h
  have hyz : [y, z] <:+: l := (show [y, z] <:+: [x, y, z] from ⟨[x], [], rfl⟩).trans h
  rcases hw with hw | hw
  · exact Or.inr (pair_unique_right hl hw hyz)
  · exact Or.inl (pair_unique_left hl hw hxy)
lemma head_two_of_usesEdge {l : List V} (hl : l.Nodup) {r b : V} (hr : l.head? = some r)
    (hrb : r ≠ b) (h : UsesEdge l r b) : ∃ l', l = r :: b :: l' := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hr
  have hrt : r ∉ t := (List.nodup_cons.1 hl).1
  rcases h with h | h
  · rcases List.infix_cons_iff.1 h with h | h
    · rw [List.cons_prefix_cons] at h
      obtain ⟨l', hl'⟩ := h.2
      exact ⟨l', by subst hl'; rfl⟩
    · exact absurd (h.subset (by simp)) hrt
  · exact absurd (lst_mem_tail_of_pair h) hrt
variable (G : PGraph V)
lemma rot_deg2 {x y z : V} (hx : G.adj y x) (hz : G.adj y z) (hxz : x ≠ z)
    (h : ∀ w, G.adj y w → w = x ∨ w = z) : G.rot y x = z := by
  rcases h _ (G.rot_adj hx) with h1 | h1
  · obtain ⟨n, hn⟩ := G.rot_orbit hx hz
    rw [Function.iterate_fixed h1] at hn
    exact absurd hn hxz
  · exact h1
lemma dartOnFace_walk : ∀ (d : List V) (a b : V),
    (∀ x y z, [x, y, z] <:+: a :: b :: d → G.rot y x = z) →
    ∀ p q, [p, q] <:+: a :: b :: d → G.DartOnFace a b p q := by
  intro d
  induction d with
  | nil =>
    intro a b _ p q hpq
    rcases lst_pair_cons_cons.1 hpq with ⟨rfl, rfl⟩ | h
    · exact G.dartOnFace_refl _ _
    · exact absurd h lst_not_pair_singleton
  | cons c d ih =>
    intro a b hrot p q hpq
    rcases lst_pair_cons_cons.1 hpq with ⟨rfl, rfl⟩ | h
    · exact G.dartOnFace_refl _ _
    · have hc : G.rot b a = c := hrot a b c ⟨[], d, by simp⟩
      have h1 : G.DartOnFace a b b c := by rw [← hc]; exact G.dartOnFace_one a b
      have h2 := ih b c
        (fun x y z hxyz => hrot x y z (hxyz.trans (List.suffix_cons a _).isInfix)) p q h
      exact G.dartOnFace_trans h1 h2
lemma prefix_of_deg2 : ∀ (c' l' : List V) (a b : V), (a :: b :: l').Nodup →
    (a :: b :: l').IsChain G.adj →
    (∀ x y z, [x, y, z] <:+: a :: b :: c' → ∀ w, G.adj y w → w = x ∨ w = z) →
    (∀ y, (a :: b :: l').getLast? = some y → y ∉ a :: b :: c') →
    (a :: b :: c') <+: (a :: b :: l') := by
  intro c'
  induction c' with
  | nil =>
    intro l' a b _ _ _ _
    exact ⟨l', rfl⟩
  | cons c c'' ih =>
    intro l' a b hnd hch hdeg hlast
    cases l' with
    | nil =>
      exact absurd (show b ∈ a :: b :: c :: c'' by simp) (hlast b (by simp))
    | cons w l'' =>
      have hbw : G.adj b w := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hch).2).1
      have haw : w ≠ a := by
        intro e
        exact (List.nodup_cons.1 hnd).1 (by rw [← e]; simp)
      have hwc : w = c := by
        rcases hdeg a b c ⟨[], c'', by simp⟩ w hbw with e | e
        · exact absurd e haw
        · exact e
      subst hwc
      have := ih l'' b w (List.nodup_cons.1 hnd).2 (List.isChain_cons_cons.1 hch).2
        (fun x y z hxyz => hdeg x y z (hxyz.trans (List.suffix_cons a _).isInfix))
        (fun y hy hmem => hlast y (by rw [List.getLast?_cons_cons]; exact hy)
          (List.mem_cons_of_mem a hmem))
      exact (List.prefix_cons_inj a).2 this
lemma onFace_of_dartOnFace {a b c d x : V} (h : G.DartOnFace a b c d) (hx : G.OnFace c d x) :
    G.OnFace a b x := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := hx
  refine ⟨n + m, ?_⟩
  show (G.dartSeq a b (n + m)).1 = x
  rw [PGraph.dartSeq_shift, hn]
  exact hm
lemma merged_of_dartOnFace (SD : G.SubData) {u0 v0 a b c d : V} (h : G.Merged SD u0 v0 a b)
    (h' : G.DartOnFace a b c d) : G.Merged SD u0 v0 c d := by
  obtain ⟨n, hn⟩ := h'
  have key : ∀ k, G.Merged SD u0 v0 (G.dartSeq a b k).1 (G.dartSeq a b k).2 := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => exact PGraph.Merged.step ih
  have hk := key n
  rw [hn] at hk
  exact hk
lemma merged_head_of_onFace (SD : G.SubData) {u0 v0 a b x : V} (hab : G.adj a b)
    (h : G.Merged SD u0 v0 a b) (hx : G.OnFace a b x) : ∃ u, G.Merged SD u0 v0 u x := by
  obtain ⟨u, hu⟩ := G.onFace_merged SD hab hx
  exact ⟨u, ExtRot.merged_trans SD h hu⟩
public noncomputable def lsd (U' : Finset V) (c : List V) (hU : U' ⊆ G.verts)
    (hcv : ∀ x ∈ c, x ∈ G.verts) (hcc : c.IsChain G.adj) : G.SubData where
  W := U' ∪ c.toFinset
  K u v := (G.adj u v ∧ u ∈ U' ∧ v ∈ U') ∨ UsesEdge c u v
  K_symm := by
    rintro u v (⟨h, hu, hv⟩ | h)
    · exact Or.inl ⟨G.adj_symm h, hv, hu⟩
    · exact Or.inr h.symm
  K_adj := by
    rintro u v (⟨h, -, -⟩ | h)
    · exact h
    · rcases h with h | h
      · exact List.isChain_pair.1 (hcc.subseg h)
      · exact G.adj_symm (List.isChain_pair.1 (hcc.subseg h))
  K_mem := by
    rintro u v (⟨-, hu, -⟩ | h)
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 h.mem_left)
  W_sub := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hU hx
    · exact hcv x (List.mem_toFinset.1 hx)
lemma lsd_W (U' : Finset V) (c : List V) (hU : U' ⊆ G.verts) (hcv : ∀ x ∈ c, x ∈ G.verts)
    (hcc : c.IsChain G.adj) : (lsd G U' c hU hcv hcc).W = U' ∪ c.toFinset := rfl
lemma lsd_K (U' : Finset V) (c : List V) (hU : U' ⊆ G.verts) (hcv : ∀ x ∈ c, x ∈ G.verts)
    (hcc : c.IsChain G.adj) {u v : V} :
    (lsd G U' c hU hcv hcc).K u v ↔ (G.adj u v ∧ u ∈ U' ∧ v ∈ U') ∨ UsesEdge c u v := Iff.rfl
lemma mem_lsd_W (U' : Finset V) (c : List V) (hU : U' ⊆ G.verts) (hcv : ∀ x ∈ c, x ∈ G.verts)
    (hcc : c.IsChain G.adj) {x : V} : x ∈ (lsd G U' c hU hcv hcc).W ↔ x ∈ U' ∨ x ∈ c := by
  simp [lsd_W]
end ELoc
end GNW
end

-- === MOD 94: GNW.DiscExtendLocalChain ===
section
open Classical
namespace GNW
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
public def lcQs (k1 k2 : ℕ) : List V := (E.Q.drop k1).take (k2 + 1 - k1)
lemma lcc_length {k1 k2 : ℕ} (hk : k2 < E.Q.length) : (E.lcQs k1 k2).length = k2 + 1 - k1 := by
  simp only [lcQs, List.length_take, List.length_drop]
  omega
lemma lcc_getElem {k1 k2 i : ℕ} (h : i < (E.lcQs k1 k2).length) :
    (E.lcQs k1 k2)[i] = E.qi (k1 + i) := by
  have h' : k1 + i < E.Q.length := by
    simp only [lcQs, List.length_take, List.length_drop] at h
    omega
  simp only [lcQs, List.getElem_take, List.getElem_drop]
  exact (E.qi_eq_getElem h').symm
lemma lcc_infix (k1 k2 : ℕ) : E.lcQs k1 k2 <:+: E.Q :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
lemma lcc_mem_Q {k1 k2 : ℕ} {x : V} (hx : x ∈ E.lcQs k1 k2) : x ∈ E.Q :=
  (E.lcc_infix k1 k2).subset hx
lemma lcQs_empty {k1 k2 : ℕ} (h : k2 < k1) : E.lcQs k1 k2 = [] := by
  unfold lcQs
  rw [show k2 + 1 - k1 = 0 by omega, List.take_zero]
lemma lcQs_cons {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    E.lcQs k1 k2 = E.qi k1 :: E.lcQs (k1 + 1) k2 := by
  have hk1 : k1 < E.Q.length := by omega
  unfold lcQs
  rw [List.drop_eq_getElem_cons hk1, show k2 + 1 - k1 = (k2 + 1 - (k1 + 1)) + 1 by omega,
    List.take_succ_cons, E.qi_eq_getElem hk1]
lemma lcQs_concat {k1 k2 : ℕ} (h : k1 ≤ k2 + 1) (hk : k2 + 1 < E.Q.length) :
    E.lcQs k1 (k2 + 1) = E.lcQs k1 k2 ++ [E.qi (k2 + 1)] := by
  unfold lcQs
  rw [show k2 + 1 + 1 - k1 = (k2 + 1 - k1) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show k1 + (k2 + 1 - k1) = k2 + 1 by omega, List.getElem?_eq_getElem hk, Option.toList_some,
    E.qi_eq_getElem hk]
lemma lcc_self {k : ℕ} (hk : k < E.Q.length) : E.lcQs k k = [E.qi k] := by
  rw [E.lcQs_cons le_rfl hk, E.lcQs_empty (show k < k + 1 by omega)]
lemma lcc_last {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    ∃ L, E.lcQs k1 k2 = L ++ [E.qi k2] := by
  rcases k2 with _ | k2
  · obtain rfl : k1 = 0 := by omega
    exact ⟨[], by simp [E.lcc_self hk]⟩
  · exact ⟨E.lcQs k1 k2, E.lcQs_concat h hk⟩
lemma mem_lcQs {k1 k2 : ℕ} (hk : k2 < E.Q.length) {x : V} :
    x ∈ E.lcQs k1 k2 ↔ ∃ j, k1 ≤ j ∧ j ≤ k2 ∧ E.qi j = x := by
  have hlen := E.lcc_length (k1 := k1) hk
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k1 + i, by omega, by omega, (E.lcc_getElem hi).symm⟩
  · rintro ⟨j, h1, h2, rfl⟩
    have hj : j - k1 < (E.lcQs k1 k2).length := by omega
    refine ⟨j - k1, hj, ?_⟩
    rw [E.lcc_getElem, show k1 + (j - k1) = j by omega]
lemma lcQs_isPathFT {k1 k2 : ℕ} (h : k1 ≤ k2) (hk : k2 < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcQs k1 k2) (E.qi k1) (E.qi k2) := by
  have hlen := E.lcc_length (k1 := k1) hk
  have h0 : 0 < (E.lcQs k1 k2).length := by omega
  have h1 : (E.lcQs k1 k2).length - 1 < (E.lcQs k1 k2).length := by omega
  refine ⟨E.hQ.1.subseg (E.lcc_infix k1 k2) (List.ne_nil_of_length_pos h0), ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, E.lcc_getElem, Nat.add_zero]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h1, E.lcc_getElem,
      show k1 + ((E.lcQs k1 k2).length - 1) = k2 by omega]
lemma lcQs_pair {k1 k2 j : ℕ} (h1 : k1 ≤ j) (h2 : j < k2) (hk : k2 < E.Q.length) :
    [E.qi j, E.qi (j + 1)] <:+: E.lcQs k1 k2 := by
  have hlen := E.lcc_length (k1 := k1) hk
  have h := ELoc.pair_infix_getElem (E.lcQs k1 k2) (j - k1) (by omega)
  rwa [E.lcc_getElem, E.lcc_getElem, show k1 + (j - k1) = j by omega,
    show k1 + (j - k1 + 1) = j + 1 by omega] at h
public def lcStart (l0 : List V) (σ' : ℕ) : List V :=
  l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse
public def lcEnd (l0 : List V) (σ : ℕ) : List V := l0.reverse ++ E.lcQs 0 σ
variable {l0 : List V} {r : V}
lemma mem_lcStart {σ' : ℕ} {x : V} :
    x ∈ E.lcStart l0 σ' ↔ x ∈ l0 ∨ ∃ j, σ' ≤ j ∧ j < E.Q.length ∧ E.qi j = x := by
  have h2 := E.two_le_length
  rw [lcStart, List.mem_append, List.mem_reverse, List.mem_reverse,
    E.mem_lcQs (show E.Q.length - 1 < E.Q.length by omega)]
  constructor
  · rintro (h | ⟨j, h1, h2', h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, h3⟩
  · rintro (h | ⟨j, h1, h2', h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h1, by omega, h3⟩
lemma mem_lcEnd {σ : ℕ} (hσ : σ < E.Q.length) {x : V} :
    x ∈ E.lcEnd l0 σ ↔ x ∈ l0 ∨ ∃ j, j ≤ σ ∧ E.qi j = x := by
  rw [lcEnd, List.mem_append, List.mem_reverse, E.mem_lcQs hσ]
  constructor
  · rintro (h | ⟨j, -, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, h2, h3⟩
  · rintro (h | ⟨j, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, Nat.zero_le _, h2, h3⟩
lemma lcc_l0_not_Q (hrQ : r ∉ E.Q) (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {x : V} (hx : x ∈ l0) :
    x ∉ E.Q := by
  by_cases hxr : x = r
  · rw [hxr]; exact hrQ
  · exact hl0Q x hx hxr
lemma lcStart_isPathFT (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcStart l0 σ') r (E.qi σ') := by
  have h2 := E.two_le_length
  have hL := (E.lcQs_isPathFT (show σ' ≤ E.Q.length - 1 by omega)
    (show E.Q.length - 1 < E.Q.length by omega)).reverse
  have hω : E.D.ω ∉ (E.lcQs σ' (E.Q.length - 1)).reverse := fun h =>
    E.hQω (E.lcc_mem_Q (List.mem_reverse.1 h))
  have hadj : E.D.Γ.adj E.D.ω (E.qi (E.Q.length - 1)) := by
    rw [E.qi_last]; exact E.D.t_adj _
  refine PGraph.isPathFT_append _ hl0.reverse (hL.cons hadj hω) (fun z hz1 hz2 => ?_)
  rcases List.mem_cons.1 hz2 with rfl | hz2
  · rfl
  · exact absurd (E.lcc_mem_Q (List.mem_reverse.1 hz2))
      (E.lcc_l0_not_Q hrQ hl0Q (List.mem_reverse.1 hz1))
lemma lcEnd_isPathFT (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ : ℕ} (hσ : σ < E.Q.length) :
    E.D.Γ.IsPathFT (E.lcEnd l0 σ) r (E.qi σ) := by
  have hL := E.lcQs_isPathFT (Nat.zero_le σ) hσ
  have hω : E.D.ω ∉ E.lcQs 0 σ := fun h => E.hQω (E.lcc_mem_Q h)
  have hadj : E.D.Γ.adj E.D.ω (E.qi 0) := by
    rw [E.qi_zero]; exact E.D.t_adj _
  refine PGraph.isPathFT_append _ hl0.reverse (hL.cons hadj hω) (fun z hz1 hz2 => ?_)
  rcases List.mem_cons.1 hz2 with rfl | hz2
  · rfl
  · exact absurd (E.lcc_mem_Q hz2) (E.lcc_l0_not_Q hrQ hl0Q (List.mem_reverse.1 hz1))
lemma lcStart_pair (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    [E.nxt σ', E.qi σ'] <:+: E.lcStart l0 σ' := by
  unfold nxt lcStart
  split_ifs with h
  · have hp := E.lcQs_pair (k1 := σ') (le_refl σ') (show σ' < E.Q.length - 1 by omega)
      (show E.Q.length - 1 < E.Q.length by omega)
    have hp' := hp.reverse
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hp'
    exact hp'.trans (List.suffix_append _ _).isInfix
  · have hσ : σ' = E.Q.length - 1 := by omega
    rw [hσ, E.lcc_self (show E.Q.length - 1 < E.Q.length by omega), List.reverse_singleton]
    exact ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?) rfl
lemma lcEnd_rev (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) {σ : ℕ} (hσ : σ < E.Q.length) :
    ∃ d, (E.lcEnd l0 σ).reverse = E.qi σ :: E.prev σ :: d := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  unfold lcEnd prev
  rcases σ with _ | σ
  · refine ⟨t, ?_⟩
    rw [E.lcc_self hσ]
    simp
  · obtain ⟨L, hL⟩ := E.lcc_last (Nat.zero_le σ) (show σ < E.Q.length by omega)
    refine ⟨L.reverse ++ E.D.ω :: t, ?_⟩
    rw [E.lcQs_concat (Nat.zero_le _) hσ, hL]
    simp
lemma lcStart_not_usesEdge (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q) (hrω : r ≠ E.D.ω)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ' : ℕ} (hσ' : σ' < E.Q.length) :
    ¬ UsesEdge (E.lcStart l0 σ') (E.qi 0) E.D.ω := by
  have h2 := E.two_le_length
  have hnd : (l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse).Nodup :=
    (E.lcStart_isPathFT hl0 hrQ hl0Q hσ').1.nodup
  have hlast : (E.lcQs σ' (E.Q.length - 1)).reverse.head? = some (E.qi (E.Q.length - 1)) := by
    rw [List.head?_reverse]
    exact (E.lcQs_isPathFT (show σ' ≤ E.Q.length - 1 by omega)
      (show E.Q.length - 1 < E.Q.length by omega)).getLast?
  have hωq : [E.D.ω, E.qi (E.Q.length - 1)] <:+:
      l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse :=
    ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?) hlast
  have hbQ : ∀ x ∈ l0, x ∉ E.Q := fun x hx => E.lcc_l0_not_Q hrQ hl0Q hx
  show ¬ UsesEdge (l0.reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse) (E.qi 0) E.D.ω
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  cases t with
  | nil =>
    have h := hl0.getLast?
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact absurd h.symm hrω
  | cons b t =>
    have hbω : [b, E.D.ω] <:+:
        (E.D.ω :: b :: t).reverse ++ (E.lcQs σ' (E.Q.length - 1)).reverse :=
      ⟨t.reverse, (E.lcQs σ' (E.Q.length - 1)).reverse, by simp⟩
    rintro (h | h)
    · apply hbQ b (by simp)
      rw [ELoc.pair_unique_left hnd hbω h]
      exact E.qi_mem (by omega)
    · have := E.qi_inj (by omega) (by omega) (ELoc.pair_unique_right hnd h hωq)
      omega
lemma lcEnd_not_usesEdge (hl0 : E.D.Γ.IsPathFT l0 E.D.ω r) (hrQ : r ∉ E.Q) (hrω : r ≠ E.D.ω)
    (hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q) {σ : ℕ} (hσ : σ < E.Q.length) :
    ¬ UsesEdge (E.lcEnd l0 σ) E.D.ω (E.qi (E.Q.length - 1)) := by
  have h2 := E.two_le_length
  have hnd : (l0.reverse ++ E.lcQs 0 σ).Nodup := (E.lcEnd_isPathFT hl0 hrQ hl0Q hσ).1.nodup
  have hωq : [E.D.ω, E.qi 0] <:+: l0.reverse ++ E.lcQs 0 σ :=
    ELoc.pair_infix_append (by rw [List.getLast?_reverse]; exact hl0.head?)
      (E.lcQs_isPathFT (Nat.zero_le σ) hσ).head?
  have hbQ : ∀ x ∈ l0, x ∉ E.Q := fun x hx => E.lcc_l0_not_Q hrQ hl0Q hx
  show ¬ UsesEdge (l0.reverse ++ E.lcQs 0 σ) E.D.ω (E.qi (E.Q.length - 1))
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl0.head?
  cases t with
  | nil =>
    have h := hl0.getLast?
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact absurd h.symm hrω
  | cons b t =>
    have hbω : [b, E.D.ω] <:+: (E.D.ω :: b :: t).reverse ++ E.lcQs 0 σ :=
      ⟨t.reverse, E.lcQs 0 σ, by simp⟩
    rintro (h | h)
    · have := E.qi_inj (by omega) (by omega) (ELoc.pair_unique_right hnd hωq h)
      omega
    · apply hbQ b (by simp)
      rw [ELoc.pair_unique_left hnd hbω h]
      exact E.qi_mem (by omega)
end ExtData
end GNW
end

-- === MOD 95: GNW.DiscExtendLocalSetup ===
section
open Classical
namespace GNW
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
public noncomputable def lcU (σ σ' : ℕ) (R : Finset V) : Finset V := insert (E.qi σ) (insert (E.qi σ') R)
lemma mem_lcU {σ σ' : ℕ} {R : Finset V} {x : V} :
    x ∈ E.lcU σ σ' R ↔ x = E.qi σ ∨ x = E.qi σ' ∨ x ∈ R := by
  simp [lcU]
public def LComp (R : Finset V) (T : List V) (u : V) : Set V :=
  {z | z ∈ R ∧ z ∉ T ∧ E.D.Γ.ReachIn {x | x ∈ R ∧ x ∉ T} u z}
public noncomputable def LAtt (R A : Finset V) (T : List V) (u : V) : Finset V :=
  (T.toFinset ∪ A).filter fun p => ∃ z ∈ E.LComp R T u, E.D.Γ.adj z p
public def LGood (R A : Finset V) (T : List V) : Prop :=
  ∀ u ∈ R, u ∉ T → (E.LAtt R A T u).card ≤ 3 ∧
    ((∃ z ∈ E.LComp R T u, z ∈ E.Q) → ((E.LAtt R A T u).filter (· ∈ T)).card ≤ 2)
public def LSeg (R A : Finset V) (T : List V) (i : Fin (m + 2)) : Prop :=
  ∀ u ∈ R, u ∉ T → (∃ z ∈ E.LComp R T u, z ∈ E.D.seg i) → (E.LAtt R A T u).card ≤ 2
public structure LocalSetup (σ σ' : ℕ) (R A : Finset V) : Prop where
  lt : σ < σ'
  lt_len : σ' < E.Q.length
  R_verts : ∀ x ∈ R, x ∈ E.D.Γ.verts
  ω_R : E.D.ω ∉ R
  R_Q : ∀ x ∈ R, x ∈ E.Q → ∃ j, σ < j ∧ j < σ' ∧ E.qi j = x
  Q_R : ∀ j, σ < j → j < σ' → E.qi j ∈ R
  ends_R : E.qi σ ∉ R ∧ E.qi σ' ∉ R
  A_disj : ∀ x ∈ A, x ∉ R ∧ x ∉ E.Q ∧ x ≠ E.D.ω
  A_card : A.card ≤ 2
  A_adj : ∀ r ∈ A, ∃ x ∈ R, E.D.Γ.adj x r
  closed : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ' ∨ y ∈ A
  conn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ')
  exposed : ∀ r ∈ A, ∃ l, E.D.Γ.IsPathFT l E.D.ω r ∧ ∀ x ∈ l, x ≠ r → x ∉ R ∧ x ∉ A ∧ x ∉ E.Q
variable {σ σ' : ℕ} {R : Finset V}
lemma lc_qi_mem (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    E.qi j ∈ E.lcU σ σ' R := by
  rw [E.mem_lcU]
  rcases Nat.lt_or_ge σ j with h | h
  · rcases Nat.lt_or_ge j σ' with h' | h'
    · exact Or.inr (Or.inr (hQR j h h'))
    · exact Or.inr (Or.inl (by rw [show j = σ' by omega]))
  · exact Or.inl (by rw [show j = σ by omega])
lemma lc_prev_mem (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) {k : ℕ} (h1 : σ < k) (h2 : k ≤ σ') :
    E.prev k ∈ E.lcU σ σ' R := by
  have : E.prev k = E.qi (k - 1) := by unfold prev; rw [if_neg (by omega)]
  rw [this]; exact E.lc_qi_mem hQR (by omega) (by omega)
lemma lcU_verts (hRv : ∀ x ∈ R, x ∈ E.D.Γ.verts) (hσ' : σ' < E.Q.length) (hlt : σ < σ') :
    E.lcU σ σ' R ⊆ E.D.Γ.verts := by
  intro x hx
  rcases E.mem_lcU.1 hx with rfl | rfl | hx
  · exact E.qi_verts (by omega)
  · exact E.qi_verts hσ'
  · exact hRv x hx
variable (SD : E.D.Γ.SubData)
lemma lc_qwalk {lo : ℕ} (hσ' : σ' < E.Q.length) (hlo : lo ≤ σ')
    (hK : ∀ k, lo ≤ k → k ≤ σ' → SD.K (E.qi k) (E.prev k)) :
    ∀ i ≤ σ' - lo, (E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i =
      (E.qi (σ' - i), E.prev (σ' - i)) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (by omega)
    show (((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).2,
      (E.D.Γ.restrict SD).rot ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).2
        ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).1) = _
    rw [ih]
    dsimp only
    have hp : E.prev (σ' - i) = E.qi (σ' - (i + 1)) := by
      unfold prev; rw [if_neg (by omega)]; exact congrArg E.qi (by omega)
    have hn : E.nxt (σ' - (i + 1)) = E.qi (σ' - i) := by
      unfold nxt; rw [if_pos (by omega)]; exact congrArg E.qi (by omega)
    have hrot := E.rot_nxt (k := σ' - (i + 1)) (by omega)
    rw [hn] at hrot
    have hK1 : SD.K (E.qi (σ' - (i + 1))) ((E.D.Γ.rot (E.qi (σ' - (i + 1))))^[1] (E.qi (σ' - i))) := by
      rw [Function.iterate_one, hrot]; exact hK _ (by omega) (by omega)
    rw [hp, PGraph.restrict_rot, PGraph.subRot_eq_of E.D.Γ one_pos hK1 (fun k' h0 h1 => by omega),
      Function.iterate_one, hrot]
variable (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) (hlt : σ < σ') (hσ' : σ' < E.Q.length)
  (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
include hQR hlt hσ' hKU
lemma lcs_K_prev : ∀ k, σ + 1 ≤ k → k ≤ σ' → SD.K (E.qi k) (E.prev k) := by
  intro k h1 h2
  exact hKU _ _ (E.lc_qi_mem hQR (by omega) h2) (E.lc_prev_mem hQR (by omega) h2)
    (E.adj_prev (by omega))
lemma lc_faceSeq {i : ℕ} (hi : i ≤ σ' - σ) :
    (E.D.Γ.restrict SD).faceSeq (E.qi σ') (E.prev σ') i = E.qi (σ' - i) := by
  have hK := E.lcs_K_prev SD hQR hlt hσ' hKU
  rcases Nat.lt_or_ge i (σ' - σ) with h | h
  · have hw := E.lc_qwalk SD (lo := σ + 1) hσ' (by omega) hK i (by omega)
    unfold PGraph.faceSeq; rw [hw]
  · obtain ⟨j, hj⟩ : ∃ j, σ' - σ = j + 1 := ⟨σ' - σ - 1, by omega⟩
    have hi' : i = j + 1 := by omega
    subst hi'
    have hw := E.lc_qwalk SD (lo := σ + 1) hσ' (by omega) hK j (by omega)
    show ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') j).2 = _
    rw [hw]
    show E.prev (σ' - j) = _
    unfold prev; rw [if_neg (by omega)]; exact congrArg E.qi (by omega)
lemma lc_segInj : (E.D.Γ.restrict SD).SegInj (E.qi σ') (E.prev σ') 0 (σ' - σ) := by
  intro s t _ hs _ ht he
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU hs, E.lc_faceSeq SD hQR hlt hσ' hKU ht] at he
  have := E.qi_inj (by omega) (by omega) he
  omega
lemma lc_faceSeg_Q {z : V} (hz : z ∈ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ)) :
    z ∈ E.Q := by
  obtain ⟨t, -, ht, rfl⟩ := hz
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU ht]
  exact E.qi_mem (by omega)
lemma lc_mem_faceSeg {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    E.qi j ∈ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ) := by
  refine ⟨σ' - j, Nat.zero_le _, by omega, ?_⟩
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU (by omega), show σ' - (σ' - j) = j by omega]
lemma lc_onFace_qi {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') (E.qi j) := by
  refine ⟨σ' - j, ?_⟩
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU (by omega), show σ' - (σ' - j) = j by omega]
lemma lc_adj0 : (E.D.Γ.restrict SD).adj (E.qi σ') (E.prev σ') :=
  E.lcs_K_prev SD hQR hlt hσ' hKU σ' (by omega) le_rfl
variable (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
include hUW
lemma lc_qseg_path :
    (E.D.Γ.restrict SD).IsPathFT (E.lcQs σ σ').reverse (E.qi σ') (E.qi σ) := by
  have hp := (E.lcQs_isPathFT (k1 := σ) (k2 := σ') hlt.le hσ').reverse
  have hmem : ∀ x ∈ (E.lcQs σ σ').reverse, x ∈ E.lcU σ σ' R := by
    intro x hx
    obtain ⟨j, h1, h2, rfl⟩ := (E.mem_lcQs hσ').1 (List.mem_reverse.1 hx)
    exact E.lc_qi_mem hQR h1 h2
  refine ⟨(E.D.Γ.restrict_isPath_iff SD).2 ⟨hp.1, fun x hx => hUW x (hmem x hx), ?_⟩,
    hp.2.1, hp.2.2⟩
  intro a b hab
  have ha := hmem a (hab.subset (by simp))
  have hb := hmem b (hab.subset (by simp))
  exact hKU a b ha hb (hp.1.adj_of_usesEdge (Or.inl hab))
lemma lc_reach_R
    (hconn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ'))
    {x : V} (hx : x ∈ R) : (E.D.Γ.restrict SD).ReachIn ↑SD.W x (E.qi σ') := by
  have hA : ∀ y, y ∈ {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} → y ∈ E.lcU σ σ' R := by
    intro y hy; rw [E.mem_lcU]; rcases hy with h | h | h <;> tauto
  exact Relation.ReflTransGen.mono (fun a b hab => ⟨hKU _ _ (hA _ hab.2.1) (hA _ hab.2.2) hab.1,
    hUW _ (hA _ hab.2.1), hUW _ (hA _ hab.2.2)⟩) _ _ (hconn x hx)
lemma lc_deg_R (hends : E.qi σ ∉ R ∧ E.qi σ' ∉ R)
    (hconn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ'))
    {x : V} (hx : x ∈ R) : ∃ w, SD.K x w := by
  have hA : ∀ y, y ∈ {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} → y ∈ E.lcU σ σ' R := by
    intro y hy; rw [E.mem_lcU]; rcases hy with h | h | h <;> tauto
  have hne : x ≠ E.qi σ' := fun h => hends.2 (h ▸ hx)
  rcases Relation.ReflTransGen.cases_head (hconn x hx) with h | ⟨c, hc, -⟩
  · exact absurd h hne
  · exact ⟨c, hKU _ _ (hA x hc.2.1) (hA c hc.2.2) hc.1⟩
lemma lc_merged_q0 : E.D.Γ.Merged SD (E.qi σ') (E.prev σ') (E.qi 0) E.D.ω := by
  have h := E.D.Γ.merged_dartSeq SD (E.qi σ') (E.prev σ') σ'
  rw [E.dartSeq_Q hσ' le_rfl] at h
  have hp : E.prev 0 = E.D.ω := by unfold prev; rw [if_pos rfl]
  simp only [Nat.sub_self] at h
  rwa [hp] at h
lemma lc_onFace_of_merged {x u : V} (hxW : x ∈ SD.W)
    (hreach : (E.D.Γ.restrict SD).ReachIn ↑SD.W x (E.qi σ')) (hdeg : ∃ w, SD.K x w)
    (hm : E.D.Γ.Merged SD (E.qi σ') (E.prev σ') u x) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') x :=
  E.D.Γ.merged_onFace SD (E.adj_prev hσ') (E.lcs_K_prev SD hQR hlt hσ' hKU σ' (by omega) le_rfl)
    PGraph.Merged.base hm hxW hdeg ((E.D.Γ.restrict SD).reachIn_symm hreach)
omit hQR hlt hσ' hKU hUW
variable {T : List V} {Sf : Finset V} {A : Finset V}
lemma lc_sdiff (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T) {u : V} (hu : u ∈ R)
    (huT : u ∉ T) : u ∈ (E.D.Γ.restrict SD).verts \ Sf := by
  rw [Finset.mem_sdiff]
  exact ⟨hRW u hu, fun h => huT (hRS u hu h)⟩
lemma lc_comp (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y) {u z : V} (hu : u ∈ R)
    (huT : u ∉ T) (hz : z ∈ E.LComp R T u) : z ∈ (E.D.Γ.restrict SD).comp Sf u := by
  obtain ⟨hzR, hzT, hr⟩ := hz
  rw [PGraph.mem_comp]
  refine ⟨E.lc_sdiff SD hRW hRS hzR hzT, ?_⟩
  exact Relation.ReflTransGen.mono (fun a b hab => ⟨hKR a hab.2.1.1 b hab.1 (hRW b hab.2.2.1),
    E.lc_sdiff SD hRW hRS hab.2.1.1 hab.2.1.2, E.lc_sdiff SD hRW hRS hab.2.2.1 hab.2.2.2⟩) _ _ hr
lemma lc_att (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y) {u p : V} (hu : u ∈ R)
    (huT : u ∉ T) (hp : p ∈ E.LAtt R A T u) (hpS : p ∈ Sf) (hpW : p ∈ SD.W) :
    p ∈ (E.D.Γ.restrict SD).att Sf u := by
  rw [PGraph.mem_att]
  obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 hp
  exact ⟨hpS, z, E.lc_comp SD hRW hRS hKR hu huT hz, hKR z hz.1 p hzp hpW⟩
end ExtData
end GNW
end

-- === MOD 96: GNW.DiscExtendLocal ===
section
open Classical
namespace GNW
namespace ExtData
variable {V : Type*} {m : ℕ}
section aux
variable {E : ExtData V m} {σ σ' : ℕ} {R A : Finset V}
lemma lm_qσ_mem (S : E.LocalSetup σ σ' R A) : E.qi σ ∈ E.Q :=
  E.qi_mem (by have := S.lt; have := S.lt_len; omega)
lemma lm_qσ'_mem (S : E.LocalSetup σ σ' R A) : E.qi σ' ∈ E.Q := E.qi_mem S.lt_len
lemma lm_qσ_ne (S : E.LocalSetup σ σ' R A) : E.qi σ ≠ E.qi σ' := by
  intro h
  have := E.qi_inj (by have := S.lt; have := S.lt_len; omega) S.lt_len h
  have := S.lt
  omega
lemma lm_U_verts (S : E.LocalSetup σ σ' R A) : E.lcU σ σ' R ⊆ E.D.Γ.verts :=
  E.lcU_verts S.R_verts S.lt_len S.lt
lemma lm_R_U {x : V} (hx : x ∈ R) : x ∈ E.lcU σ σ' R := E.mem_lcU.2 (Or.inr (Or.inr hx))
lemma lm_σ_U : E.qi σ ∈ E.lcU σ σ' R := E.mem_lcU.2 (Or.inl rfl)
lemma lm_σ'_U : E.qi σ' ∈ E.lcU σ σ' R := E.mem_lcU.2 (Or.inr (Or.inl rfl))
lemma lm_not_U (S : E.LocalSetup σ σ' R A) {x : V} (hR : x ∉ R) (hQ : x ∉ E.Q) :
    x ∉ E.lcU σ σ' R := by
  rw [E.mem_lcU]
  rintro (rfl | rfl | h)
  · exact hQ (lm_qσ_mem S)
  · exact hQ (lm_qσ'_mem S)
  · exact hR h
lemma lm_ω_not_U (S : E.LocalSetup σ σ' R A) : E.D.ω ∉ E.lcU σ σ' R := by
  rw [E.mem_lcU]
  rintro (h | h | h)
  · exact E.qi_ne_ω (by have := S.lt; have := S.lt_len; omega) h.symm
  · exact E.qi_ne_ω S.lt_len h.symm
  · exact S.ω_R h
lemma lm_A_not_U (S : E.LocalSetup σ σ' R A) {r : V} (hr : r ∈ A) : r ∉ E.lcU σ σ' R :=
  lm_not_U S (S.A_disj r hr).1 (S.A_disj r hr).2.1
lemma lm_closed (S : E.LocalSetup σ σ' R A) {x : V} (hx : x ∈ R) {y : V} (h : E.D.Γ.adj x y) :
    y ∈ E.lcU σ σ' R ∨ y ∈ A := by
  rcases S.closed x hx y h with h | h | h | h
  · exact Or.inl (lm_R_U h)
  · exact Or.inl (h ▸ lm_σ_U)
  · exact Or.inl (h ▸ lm_σ'_U)
  · exact Or.inr h
lemma lm_mem_LAtt {T : List V} {u p : V} :
    p ∈ E.LAtt R A T u ↔ (p ∈ T ∨ p ∈ A) ∧ ∃ z ∈ E.LComp R T u, E.D.Γ.adj z p := by
  simp [LAtt]
lemma lm_LComp_R {T : List V} {u z : V} (hz : z ∈ E.LComp R T u) : z ∈ R := hz.1
lemma lm_t_rot {i j : ℕ} (hi : i < m + 2) (hj : j < m + 2) (hij : j = i + 1) :
    E.D.Γ.rot E.D.ω (E.D.t ⟨i, hi⟩) = E.D.t ⟨j, hj⟩ := by
  rw [E.D.t_rot]
  congr 1
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  · exact hij.symm
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega
lemma lm_card (SD : E.D.Γ.SubData) {Sf : Finset V} {T : List V}
    (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y)
    {u : V} (hu : u ∈ R) (huT : u ∉ T) (B : Finset V)
    (hB : ∀ p ∈ E.LAtt R A T u, p ∉ B → p ∈ Sf ∧ p ∈ SD.W) :
    (E.LAtt R A T u).card ≤ ((E.D.Γ.restrict SD).att Sf u).card + B.card := by
  have hsub : E.LAtt R A T u ⊆ (E.D.Γ.restrict SD).att Sf u ∪ B := by
    intro p hp
    by_cases hpB : p ∈ B
    · exact Finset.mem_union_right _ hpB
    · obtain ⟨h1, h2⟩ := hB p hp hpB
      exact Finset.mem_union_left _ (E.lc_att SD hRW hRS hKR hu huT hp h1 h2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
lemma lm_card_filter (SD : E.D.Γ.SubData) {Sf : Finset V} {T : List V}
    (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y)
    {u : V} (hu : u ∈ R) (huT : u ∉ T)
    (hB : ∀ p ∈ E.LAtt R A T u, p ∈ T → p ∈ Sf ∧ p ∈ SD.W) :
    ((E.LAtt R A T u).filter (· ∈ T)).card ≤ ((E.D.Γ.restrict SD).att Sf u).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hpT⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := hB p hp hpT
  exact E.lc_att SD hRW hRS hKR hu huT hp h1 h2
lemma lm_tutte (SD : E.D.Γ.SubData) {Sf : Finset V} {T : List V}
    (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hT : (E.D.Γ.restrict SD).IsTutte Sf) {u : V} (hu : u ∈ R) (huT : u ∉ T) :
    ((E.D.Γ.restrict SD).att Sf u).card ≤ 3 :=
  hT u (E.lc_sdiff SD hRW hRS hu huT)
lemma lm_ctrl (SD : E.D.Γ.SubData) {Sf : Finset V} {T : List V} {X : Set V}
    (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y)
    (hC : (E.D.Γ.restrict SD).Controls Sf X) {u : V} (hu : u ∈ R) (huT : u ∉ T)
    {z : V} (hz : z ∈ E.LComp R T u) (hzX : z ∈ X) :
    ((E.D.Γ.restrict SD).att Sf u).card ≤ 2 :=
  hC u (E.lc_sdiff SD hRW hRS hu huT) ⟨z, E.lc_comp SD hRW hRS hKR hu huT hz, hzX⟩
variable (SD : E.D.Γ.SubData)
lemma lm_face_of_merged (S : E.LocalSetup σ σ' R A)
    (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    {a b : V} (hab : E.D.Γ.adj a b) (hm : E.D.Γ.Merged SD (E.qi σ') (E.prev σ') a b)
    {z : V} (hz : z ∈ R) (hzf : E.D.Γ.OnFace a b z) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
  obtain ⟨u, hu⟩ := ELoc.merged_head_of_onFace E.D.Γ SD hab hm hzf
  exact E.lc_onFace_of_merged SD S.Q_R S.lt S.lt_len hKU hUW (hUW z (lm_R_U hz))
    (E.lc_reach_R SD S.Q_R S.lt S.lt_len hKU hUW S.conn hz)
    (E.lc_deg_R SD S.Q_R S.lt S.lt_len hKU hUW S.ends_R S.conn hz) hu
lemma lm_face_Q (S : E.LocalSetup σ σ' R A)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    {z : V} (hz : z ∈ R) (hzQ : z ∈ E.Q) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
  obtain ⟨j, h1, h2, rfl⟩ := S.R_Q z hz hzQ
  exact E.lc_onFace_qi SD S.Q_R S.lt S.lt_len hKU h1.le h2.le
lemma lm_faceSeg_Q (S : E.LocalSetup σ σ' R A)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    {z : V} (hz : z ∈ R) (hzQ : z ∈ E.Q) :
    z ∈ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ) := by
  obtain ⟨j, h1, h2, rfl⟩ := S.R_Q z hz hzQ
  exact E.lc_mem_faceSeg SD S.Q_R S.lt S.lt_len hKU h1.le h2.le
lemma lm_face_anchor (S : E.LocalSetup σ σ' R A)
    (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    (hdel : ∀ x, x ∉ R → x ∉ A → x ∉ E.Q → x ∉ SD.W) {r : V} (hr : r ∈ A) (hrW : r ∉ SD.W)
    {z : V} (hz : z ∈ R) (hzr : E.D.Γ.adj z r) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
  obtain ⟨l0, hl0, hl0p⟩ := S.exposed r hr
  have hm0 := E.lc_merged_q0 SD S.Q_R S.lt S.lt_len hKU hUW
  obtain ⟨x, -, -, hmx⟩ := ExtRot.merged_along SD (E.adj_prev S.lt_len) hl0
    (fun x hx hxr => hdel x (hl0p x hx hxr).1 (hl0p x hx hxr).2.1 (hl0p x hx hxr).2.2) hm0
    (S.A_disj r hr).2.2.symm
  have hm := (ExtRot.merged_around SD (E.adj_prev S.lt_len) hrW hmx (E.D.Γ.adj_symm hzr)).1
  exact E.lc_onFace_of_merged SD S.Q_R S.lt S.lt_len hKU hUW (hUW z (lm_R_U hz))
    (E.lc_reach_R SD S.Q_R S.lt S.lt_len hKU hUW S.conn hz)
    (E.lc_deg_R SD S.Q_R S.lt S.lt_len hKU hUW S.ends_R S.conn hz) hm
lemma lm_face_anchor_mem (S : E.LocalSetup σ σ' R A)
    (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
    (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
    (hdel : ∀ x, x ∉ R → x ∉ A → x ∉ E.Q → x ∉ SD.W) {r : V} (hr : r ∈ A) (hrW : r ∈ SD.W)
    (hKA : ∀ x ∈ R, E.D.Γ.adj x r → SD.K x r) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') r := by
  obtain ⟨l0, hl0, hl0p⟩ := S.exposed r hr
  have hm0 := E.lc_merged_q0 SD S.Q_R S.lt S.lt_len hKU hUW
  obtain ⟨x, -, -, hmx⟩ := ExtRot.merged_along SD (E.adj_prev S.lt_len) hl0
    (fun x hx hxr => hdel x (hl0p x hx hxr).1 (hl0p x hx hxr).2.1 (hl0p x hx hxr).2.2) hm0
    (S.A_disj r hr).2.2.symm
  obtain ⟨z, hz, hzr⟩ := S.A_adj r hr
  have hK : SD.K z r := hKA z hz hzr
  refine E.lc_onFace_of_merged SD S.Q_R S.lt S.lt_len hKU hUW hrW ?_ ⟨z, SD.K_symm hK⟩ hmx
  exact Relation.ReflTransGen.head ⟨SD.K_symm hK, hrW, hUW z (lm_R_U hz)⟩
    (E.lc_reach_R SD S.Q_R S.lt S.lt_len hKU hUW S.conn hz)
end aux
section chain
variable {E : ExtData V m}
lemma lm_dart_succ (G : PGraph V) {u v a b : V} {n : ℕ} (hn : G.dartSeq u v n = (a, b)) :
    G.dartSeq u v (n + 1) = (b, G.rot b a) := by
  simp [PGraph.dartSeq, hn]
lemma lm_qi_not_U {σ σ' : ℕ} {R A : Finset V} (S : E.LocalSetup σ σ' R A) {j : ℕ}
    (hj : j < E.Q.length) (h : j < σ ∨ σ' < j) : E.qi j ∉ E.lcU σ σ' R := by
  have hσ := S.lt; have hσ' := S.lt_len
  rw [E.mem_lcU]
  rintro (h1 | h1 | h1)
  · have := E.qi_inj hj (by omega) h1; omega
  · have := E.qi_inj hj hσ' h1; omega
  · obtain ⟨j', hj1, hj2, hj3⟩ := S.R_Q _ h1 (E.qi_mem hj)
    have := E.qi_inj (by omega) hj hj3; omega
lemma lm_chain_nb (SD : E.D.Γ.SubData) {U' : Finset V} {c : List V}
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ U' ∧ y ∈ U') ∨ UsesEdge c x y) (hnd : c.Nodup)
    (hint : ∀ x y z, [x, y, z] <:+: c → y ∉ U') {x y z : V} (h : [x, y, z] <:+: c) (w : V)
    (hw : (E.D.Γ.restrict SD).adj y w) : w = x ∨ w = z := by
  rcases (hK y w).1 hw with ⟨-, hy, -⟩ | hw
  · exact absurd hy (hint x y z h)
  · exact ELoc.usesEdge_mid hnd h hw
lemma lm_chain_rot (SD : E.D.Γ.SubData) {U' : Finset V} {c : List V}
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ U' ∧ y ∈ U') ∨ UsesEdge c x y) (hnd : c.Nodup)
    (hint : ∀ x y z, [x, y, z] <:+: c → y ∉ U') {x y z : V} (h : [x, y, z] <:+: c) :
    (E.D.Γ.restrict SD).rot y x = z ∧ (E.D.Γ.restrict SD).rot y z = x := by
  have hxy : [x, y] <:+: c := (List.prefix_append [x, y] [z]).isInfix.trans h
  have hyz : [y, z] <:+: c := (List.suffix_append [x] [y, z]).isInfix.trans h
  have hadx : (E.D.Γ.restrict SD).adj y x := (hK y x).2 (Or.inr (Or.inr hxy))
  have hadz : (E.D.Γ.restrict SD).adj y z := (hK y z).2 (Or.inr (Or.inl hyz))
  have hxz : x ≠ z := by
    have hnd3 : [x, y, z].Nodup := hnd.sublist h.sublist
    intro hxz; subst hxz; simp at hnd3
  have hnb := lm_chain_nb SD hK hnd hint h
  exact ⟨ELoc.rot_deg2 _ hadx hadz hxz hnb,
    ELoc.rot_deg2 _ hadz hadx hxz.symm (fun w hw => (hnb w hw).symm)⟩
lemma lm_path_of_U (SD : E.D.Γ.SubData) {U' : Finset V} {c : List V}
    (hW : ∀ x, x ∈ SD.W ↔ x ∈ U' ∨ x ∈ c)
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ U' ∧ y ∈ U') ∨ UsesEdge c x y)
    {l : List V} {x y : V} (hl : E.D.Γ.IsPathFT l x y) (hlU : ∀ z ∈ l, z ∈ U') :
    (E.D.Γ.restrict SD).IsPathFT l x y := by
  refine ⟨(PGraph.restrict_isPath_iff _ _).2 ⟨hl.1, fun z hz => ?_, fun a b hab => ?_⟩, hl.2.1, hl.2.2⟩
  · exact (hW z).2 (Or.inl (hlU z hz))
  · exact (hK a b).2 (Or.inl ⟨hl.1.adj_of_usesEdge (Or.inl hab),
      hlU a (hab.subset (by simp)), hlU b (hab.subset (by simp))⟩)
lemma lm_chain_path (SD : E.D.Γ.SubData) {U' : Finset V} {c : List V}
    (hW : ∀ x, x ∈ SD.W ↔ x ∈ U' ∨ x ∈ c)
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ U' ∧ y ∈ U') ∨ UsesEdge c x y)
    {x y : V} (hl : E.D.Γ.IsPathFT c x y) : (E.D.Γ.restrict SD).IsPathFT c x y := by
  refine ⟨(PGraph.restrict_isPath_iff _ _).2 ⟨hl.1, fun z hz => ?_, fun a b hab => ?_⟩, hl.2.1, hl.2.2⟩
  · exact (hW z).2 (Or.inr hz)
  · exact (hK a b).2 (Or.inr (Or.inl hab))
theorem lm_chain_main {σ σ' : ℕ} {R : Finset V} {r : V} (S : E.LocalSetup σ σ' R {r})
    (i : Fin (m + 2)) {c c' : List V} {c1 e f : V} (hcc : c = r :: c1 :: c')
    (hc : E.D.Γ.IsPathFT c r e) (heU : e ∈ E.lcU σ σ' R) (heR : e ∉ R)
    (hfU : f ∈ E.lcU σ σ' R) (hfc : f ∉ c)
    (hcU : ∀ y ∈ c, y ≠ r → y ≠ e → y ∉ insert r (E.lcU σ σ' R))
    (SD : E.D.Γ.SubData) (hW : ∀ x, x ∈ SD.W ↔ x ∈ insert r (E.lcU σ σ' R) ∨ x ∈ c)
    (hK : ∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ insert r (E.lcU σ σ' R) ∧
      y ∈ insert r (E.lcU σ σ' R)) ∨ UsesEdge c x y)
    {u0 v0 a b : V} (h0 : (E.D.Γ.restrict SD).adj u0 v0)
    (hrf : (E.D.Γ.restrict SD).OnFace u0 v0 r) (hff : (E.D.Γ.restrict SD).OnFace u0 v0 f)
    (hab : (E.D.Γ.restrict SD).DartOnFace u0 v0 a b) (hab' : (a = r ∧ b = c1) ∨ (a = c1 ∧ b = r))
    (hpath : ∃ l, (E.D.Γ.restrict SD).IsPathFT l r f ∧ UsesEdge l a b)
    (hX : ∀ z ∈ R, (z ∈ E.Q ∨ z ∈ E.D.seg i) → (E.D.Γ.restrict SD).OnFace u0 v0 z) :
    ∃ P : List V, E.D.Γ.IsPathFT P e f ∧ (∀ x ∈ P, x ∈ E.lcU σ σ' R) ∧
      ∀ T : List V, (∀ x, x ∈ T ↔ x ∈ P) → E.LGood R {r} T ∧ E.LSeg R {r} T i := by
  have hr1 : r ∈ ({r} : Finset V) := Finset.mem_singleton_self r
  obtain ⟨hrR, -, -⟩ := S.A_disj r hr1
  have hrU : r ∉ E.lcU σ σ' R := lm_A_not_U S hr1
  have hnd : c.Nodup := hc.1.nodup
  have hcR : ∀ y ∈ c, y ∉ R := by
    intro y hy hyR
    by_cases hyr : y = r
    · exact hrR (hyr ▸ hyR)
    by_cases hye : y = e
    · exact heR (hye ▸ hyR)
    exact hcU y hy hyr hye (Finset.mem_insert_of_mem (lm_R_U hyR))
  have hint : ∀ x y z, [x, y, z] <:+: c → y ∉ insert r (E.lcU σ σ' R) := by
    intro x y z h
    have hxy : [x, y] <:+: c := (List.prefix_append [x, y] [z]).isInfix.trans h
    have hyz : [y, z] <:+: c := (List.suffix_append [x] [y, z]).isInfix.trans h
    exact hcU y (hyz.subset (by simp)) (ELoc.infix_ne_head hnd hxy hc.2.1)
      (ELoc.infix_ne_last hnd hyz hc.2.2)
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W :=
    fun x hx => (hW x).2 (Or.inl (Finset.mem_insert_of_mem hx))
  have hrW : r ∈ SD.W := (hW r).2 (Or.inl (Finset.mem_insert_self r _))
  have hRW : ∀ x ∈ R, x ∈ SD.W := fun x hx => hUW x (lm_R_U hx)
  have hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y := by
    intro x hx y h _
    refine (hK x y).2 (Or.inl ⟨h, Finset.mem_insert_of_mem (lm_R_U hx), ?_⟩)
    rcases lm_closed S hx h with h | h
    · exact Finset.mem_insert_of_mem h
    · rw [Finset.mem_singleton] at h; rw [h]; exact Finset.mem_insert_self r _
  have hy : f ∈ (E.D.Γ.restrict SD).verts := hUW f hfU
  have hrf' : r ≠ f := fun h => hrU (h ▸ hfU)
  obtain ⟨l, hl, hlu, hlT, hlC⟩ := PGraph.ozeki_I _ h0 hrf hy hff hrf' hab hpath
  have hrc1 : r ≠ c1 := by
    intro h; rw [hcc, h] at hnd; simp at hnd
  have hlu' : UsesEdge l r c1 := by
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlu
    · exact hlu.symm
  obtain ⟨l', hl'⟩ := ELoc.head_two_of_usesEdge hl.1.nodup hl.2.1 hrc1 hlu'
  have hpre : c <+: l := by
    rw [hl', hcc]
    refine ELoc.prefix_of_deg2 _ c' l' r c1 (hl' ▸ hl.1.nodup) (hl' ▸ hl.1.isChain) ?_ ?_
    · intro x y z h w hw
      rw [← hcc] at h
      exact lm_chain_nb SD hK hnd hint h w hw
    · intro y hy
      rw [← hl', hl.2.2] at hy
      cases hy
      rw [← hcc]; exact hfc
  obtain ⟨rest, hrest⟩ := hpre
  obtain ⟨c0, hc0⟩ := List.getLast?_eq_some_iff.1 hc.2.2
  have hl2 : l = c0 ++ e :: rest := by rw [← hrest, hc0]; simp
  have hP : (E.D.Γ.restrict SD).IsPathFT (e :: rest) e f := (hl2 ▸ hl).split.2
  have hlnd : (c ++ rest).Nodup := hrest ▸ hl.1.nodup
  have hrestc : ∀ x ∈ rest, x ∉ c := by
    intro x hx hxc
    exact List.disjoint_of_nodup_append hlnd hxc hx
  have hPU : ∀ x ∈ e :: rest, x ∈ E.lcU σ σ' R := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact heU
    · rcases (hW x).1 (hl.mem_verts (hrest ▸ List.mem_append_right c hx)) with h | h
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact absurd hc.first_mem (hrestc _ hx)
        · exact h
      · exact absurd h (hrestc x hx)
  have hec : e ∈ c := hc.last_mem
  refine ⟨e :: rest, hP.of_restrict, hPU, fun T hT => ?_⟩
  have hRS : ∀ x ∈ R, x ∈ l.toFinset → x ∈ T := by
    intro x hx hxl
    rw [← hrest, List.mem_toFinset, List.mem_append] at hxl
    rcases hxl with h | h
    · exact absurd hx (hcR x h)
    · exact (hT x).2 (List.mem_cons_of_mem _ h)
  have hTW : ∀ u, ∀ p ∈ E.LAtt R {r} T u, p ∈ l.toFinset ∧ p ∈ SD.W := by
    intro u p hp
    rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, -⟩
    · have hpP := (hT p).1 hpT
      refine ⟨?_, hUW p (hPU p hpP)⟩
      rw [List.mem_toFinset, ← hrest]
      rcases List.mem_cons.1 hpP with rfl | h
      · exact List.mem_append_left _ hec
      · exact List.mem_append_right _ h
    · rw [Finset.mem_singleton] at hpA; subst hpA
      exact ⟨List.mem_toFinset.2 (hrest ▸ List.mem_append_left _ hc.first_mem), hrW⟩
  refine ⟨fun u hu huT => ?_, fun u hu huT ⟨z, hz, hzs⟩ => ?_⟩
  · have hT3 := lm_tutte SD hRW hRS hlT hu huT
    have hc3 := lm_card SD hRW hRS hKR hu huT ∅ (fun p hp _ => hTW u p hp)
    simp at hc3
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hz, hzQ⟩
    have h1 := lm_ctrl SD hRW hRS hKR hlC hu huT hz (hX z (lm_LComp_R hz) (Or.inl hzQ))
    have h2 := lm_card_filter SD hRW hRS hKR hu huT (fun p hp _ => hTW u p hp)
    omega
  · have h1 := lm_ctrl SD hRW hRS hKR hlC hu huT hz (hX z (lm_LComp_R hz) (Or.inr hzs))
    have hc3 := lm_card SD hRW hRS hKR hu huT ∅ (fun p hp _ => hTW u p hp)
    simp at hc3
    omega
end chain
variable (E : ExtData V m)
theorem lm_main_le1 {σ σ' : ℕ} {R A : Finset V} (S : E.LocalSetup σ σ' R A) (hA : A.card ≤ 1)
    (kp : Option ℕ) (hkp : ∀ k ∈ kp, σ < k ∧ k < σ') :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧ (∀ k ∈ kp, E.qi k ∈ T) ∧
      E.LGood R A T ∧
      (A = ∅ → E.LSeg R A T ⟨m - 1, by have := E.hm; omega⟩ ∧ E.LSeg R A T ⟨m + 1, by omega⟩) := by
  have hUv := lm_U_verts S
  have hcv : ∀ x ∈ ([] : List V), x ∈ E.D.Γ.verts := by simp
  have hcc : ([] : List V).IsChain E.D.Γ.adj := List.IsChain.nil
  obtain ⟨SD, hSD⟩ : ∃ SD, SD = ELoc.lsd E.D.Γ (E.lcU σ σ' R) [] hUv hcv hcc := ⟨_, rfl⟩
  have hW : ∀ x, x ∈ SD.W ↔ x ∈ E.lcU σ σ' R := by
    intro x; rw [hSD, ELoc.mem_lsd_W]; simp
  have hK : ∀ x y, SD.K x y ↔ E.D.Γ.adj x y ∧ x ∈ E.lcU σ σ' R ∧ y ∈ E.lcU σ σ' R := by
    intro x y; rw [hSD, ELoc.lsd_K]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (by simp [UsesEdge])
    · exact Or.inl
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W := fun x hx => (hW x).2 hx
  have hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y :=
    fun x y hx hy h => (hK x y).2 ⟨h, hx, hy⟩
  have hRW : ∀ x ∈ R, x ∈ SD.W := fun x hx => hUW x (lm_R_U hx)
  have hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y :=
    fun x hx y h hy => hKU x y (lm_R_U hx) ((hW y).1 hy) h
  have h0 := E.lc_adj0 SD S.Q_R S.lt S.lt_len hKU
  have hq := E.lc_qseg_path SD S.Q_R S.lt S.lt_len hKU hUW
  obtain ⟨l, hl, hlk, hlT, hlC⟩ : ∃ l, (E.D.Γ.restrict SD).IsPathFT l (E.qi σ') (E.qi σ) ∧
      (∀ k ∈ kp, E.qi k ∈ l) ∧ (E.D.Γ.restrict SD).IsTutte l.toFinset ∧
      (E.D.Γ.restrict SD).Controls l.toFinset
        {z | (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z} := by
    have hx : (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') (E.qi σ') := ⟨0, rfl⟩
    have hy : E.qi σ ∈ (E.D.Γ.restrict SD).verts := hUW _ lm_σ_U
    have hyf : (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') (E.qi σ) :=
      E.lc_onFace_qi SD S.Q_R S.lt S.lt_len hKU le_rfl S.lt.le
    have hxy : E.qi σ' ≠ E.qi σ := (lm_qσ_ne S).symm
    cases kp with
    | none =>
      obtain ⟨l, hl, h1, h2⟩ := PGraph.ozeki_I0 _ h0 hx hy hyf hxy
        (hq.reachIn (fun z hz => hq.mem_verts hz))
      exact ⟨l, hl, by simp, h1, h2⟩
    | some k =>
      obtain ⟨hk1, hk2⟩ := hkp k rfl
      have hw := E.lc_onFace_qi SD S.Q_R S.lt S.lt_len hKU hk1.le hk2.le
      have hpath : ∃ l, (E.D.Γ.restrict SD).IsPathFT l (E.qi σ') (E.qi σ) ∧ E.qi k ∈ l :=
        ⟨_, hq, List.mem_reverse.2 ((E.mem_lcQs S.lt_len).2 ⟨k, hk1.le, hk2.le, rfl⟩)⟩
      obtain ⟨l, hl, hkl, h1, h2⟩ := PGraph.ozeki_I_vertex _ h0 hx hy hyf hxy hw hpath
      refine ⟨l, hl, ?_, h1, h2⟩
      intro k' hk'
      cases hk'
      exact hkl
  have hlU : ∀ x ∈ l, x ∈ E.lcU σ σ' R := fun x hx => (hW x).1 (hl.mem_verts hx)
  have hRS : ∀ x ∈ R, x ∈ l.toFinset → x ∈ l.reverse := by
    intro x _ hx; exact List.mem_reverse.2 (List.mem_toFinset.1 hx)
  have hTW : ∀ p ∈ l.reverse, p ∈ l.toFinset ∧ p ∈ SD.W := fun p hp =>
    ⟨List.mem_toFinset.2 (List.mem_reverse.1 hp), hUW p (hlU p (List.mem_reverse.1 hp))⟩
  have hctl : ∀ u ∈ R, u ∉ l.reverse → ∀ z ∈ E.LComp R l.reverse u,
      (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z →
      ((E.D.Γ.restrict SD).att l.toFinset u).card ≤ 2 :=
    fun u hu huT z hz hzf => lm_ctrl SD hRW hRS hKR hlC hu huT hz hzf
  refine ⟨l.reverse, hl.of_restrict.reverse, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases E.mem_lcU.1 (hlU x (List.mem_reverse.1 hx)) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · intro k hk; exact List.mem_reverse.2 (hlk k hk)
  · intro u hu huT
    have hT3 := lm_tutte SD hRW hRS hlT hu huT
    refine ⟨?_, ?_⟩
    · have hA' : A = ∅ ∨ ∃ r, A = {r} := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hA with h | h
        · exact Or.inl (Finset.card_eq_zero.1 h)
        · exact Or.inr (Finset.card_eq_one.1 h)
      rcases hA' with rfl | ⟨r, rfl⟩
      · have := lm_card SD (A := ∅) hRW hRS hKR hu huT ∅ (by
          intro p hp _
          rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, -⟩
          · exact hTW p hpT
          · simp at hpA)
        simp at this; omega
      · by_cases hr : ∃ z ∈ E.LComp R l.reverse u, E.D.Γ.adj z r
        ·
          obtain ⟨z, hz, hzr⟩ := hr
          have hrW : r ∉ SD.W := fun h => lm_A_not_U S (Finset.mem_singleton_self r) ((hW r).1 h)
          have hdel : ∀ x, x ∉ R → x ∉ ({r} : Finset V) → x ∉ E.Q → x ∉ SD.W :=
            fun x hR _ hQ h => lm_not_U S hR hQ ((hW x).1 h)
          have hzf := lm_face_anchor SD S hUW hKU hdel (Finset.mem_singleton_self r) hrW
            (lm_LComp_R hz) hzr
          have h1 := hctl u hu huT z hz hzf
          have h2 := lm_card SD (A := {r}) hRW hRS hKR hu huT {r} (by
            intro p hp hpr
            rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, -⟩
            · exact hTW p hpT
            · exact absurd hpA hpr)
          simp at h2; omega
        · have := lm_card SD (A := {r}) hRW hRS hKR hu huT ∅ (by
            intro p hp _
            rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, z, hz, hzp⟩
            · exact hTW p hpT
            · rw [Finset.mem_singleton] at hpA; subst hpA
              exact absurd ⟨z, hz, hzp⟩ hr)
          simp at this; omega
    · intro ⟨z, hz, hzQ⟩
      have := lm_card_filter SD (A := A) hRW hRS hKR hu huT (fun p _ hpT => hTW p hpT)
      have := hctl u hu huT z hz (lm_face_Q SD S hKU (lm_LComp_R hz) hzQ)
      omega
  · intro hA0
    subst hA0
    have hωW : E.D.ω ∉ SD.W := fun h => lm_ω_not_U S ((hW _).1 h)
    have hseg : ∀ (i : Fin (m + 2)), E.LSeg R ∅ l.reverse i := by
      intro i u hu huT ⟨z, hz, hzs⟩
      have hm0 := E.lc_merged_q0 SD S.Q_R S.lt S.lt_len hKU hUW
      have hmi := (ExtRot.merged_around SD (E.adj_prev S.lt_len) hωW hm0 (E.D.t_adj i)).2
      have hzf := lm_face_of_merged SD S hUW hKU (E.D.Γ.adj_symm (E.D.t_adj i)) hmi
        (lm_LComp_R hz) hzs.2
      have h1 := hctl u hu huT z hz hzf
      have h2 := lm_card SD (A := ∅) hRW hRS hKR hu huT ∅ (by
        intro p hp _
        rcases (lm_mem_LAtt.1 hp) with ⟨hpTA, -⟩
        rcases hpTA with hpT | hpA
        · exact hTW p hpT
        · simp at hpA)
      simp at h2; omega
    exact ⟨hseg _, hseg _⟩
theorem lm_main_two {σ σ' : ℕ} {R A : Finset V} (S : E.LocalSetup σ σ' R A) (hA : A.card = 2) :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧ E.LGood R A T := by
  have hAv : ∀ x ∈ A, x ∈ E.D.Γ.verts := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := S.A_adj x hx
    exact E.D.Γ.adj_mem' hzx
  have hUv : E.lcU σ σ' R ∪ A ⊆ E.D.Γ.verts := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact lm_U_verts S h
    · exact hAv x h
  have hcv : ∀ x ∈ ([] : List V), x ∈ E.D.Γ.verts := by simp
  have hcc : ([] : List V).IsChain E.D.Γ.adj := List.IsChain.nil
  obtain ⟨SD, hSD⟩ : ∃ SD, SD = ELoc.lsd E.D.Γ (E.lcU σ σ' R ∪ A) [] hUv hcv hcc := ⟨_, rfl⟩
  have hW : ∀ x, x ∈ SD.W ↔ x ∈ E.lcU σ σ' R ∪ A := by
    intro x; rw [hSD, ELoc.mem_lsd_W]; simp
  have hK : ∀ x y, SD.K x y ↔ E.D.Γ.adj x y ∧ x ∈ E.lcU σ σ' R ∪ A ∧ y ∈ E.lcU σ σ' R ∪ A := by
    intro x y; rw [hSD, ELoc.lsd_K]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (by simp [UsesEdge])
    · exact Or.inl
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W := fun x hx => (hW x).2 (Finset.mem_union_left _ hx)
  have hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y :=
    fun x y hx hy h => (hK x y).2 ⟨h, Finset.mem_union_left _ hx, Finset.mem_union_left _ hy⟩
  have hRW : ∀ x ∈ R, x ∈ SD.W := fun x hx => hUW x (lm_R_U hx)
  have hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y :=
    fun x hx y h hy => (hK x y).2 ⟨h, Finset.mem_union_left _ (lm_R_U hx), (hW y).1 hy⟩
  have hdel : ∀ x, x ∉ R → x ∉ A → x ∉ E.Q → x ∉ SD.W := by
    intro x hR hA hQ h
    rcases Finset.mem_union.1 ((hW x).1 h) with h | h
    · exact lm_not_U S hR hQ h
    · exact hA h
  have hface : ∀ r ∈ A, (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') r := fun r hr =>
    lm_face_anchor_mem SD S hUW hKU hdel hr ((hW r).2 (Finset.mem_union_right _ hr))
      (fun x hx h => (hK x r).2 ⟨h, Finset.mem_union_left _ (lm_R_U hx),
        Finset.mem_union_right _ hr⟩)
  have hnotSeg : ∀ r ∈ A, r ∉ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ) :=
    fun r hr h => (S.A_disj r hr).2.1 (E.lc_faceSeg_Q SD S.Q_R S.lt S.lt_len hKU h)
  obtain ⟨z₁, z₂, hz12, rfl⟩ := Finset.card_eq_two.1 hA
  have hz₁ : z₁ ∈ ({z₁, z₂} : Finset V) := by simp
  have hz₂ : z₂ ∈ ({z₁, z₂} : Finset V) := by simp
  have h0 := E.lc_adj0 SD S.Q_R S.lt S.lt_len hKU
  obtain ⟨l, hl, hl1, hl2, hlT, hlC⟩ := PGraph.ozeki_IIb _ h0 (by have := S.lt; omega : 0 < σ' - σ)
    (E.lc_segInj SD S.Q_R S.lt S.lt_len hKU) (hface z₁ hz₁) (hface z₂ hz₂)
    (hnotSeg z₁ hz₁) (hnotSeg z₂ hz₂)
  have e0 : (E.D.Γ.restrict SD).faceSeq (E.qi σ') (E.prev σ') 0 = E.qi σ' := rfl
  have e1 : (E.D.Γ.restrict SD).faceSeq (E.qi σ') (E.prev σ') (σ' - σ) = E.qi σ := by
    rw [E.lc_faceSeq SD S.Q_R S.lt S.lt_len hKU le_rfl]
    congr 1; have := S.lt; omega
  rw [e0, e1] at hl
  have hlU : ∀ x ∈ l, x ∈ E.lcU σ σ' R := by
    intro x hx
    rcases Finset.mem_union.1 ((hW x).1 (hl.mem_verts hx)) with h | h
    · exact h
    · exfalso
      rcases Finset.mem_insert.1 h with rfl | h
      · exact hl1 hx
      · rw [Finset.mem_singleton] at h; subst h; exact hl2 hx
  set Sf : Finset V := l.toFinset ∪ {z₁, z₂} with hSf
  have hRS : ∀ x ∈ R, x ∈ Sf → x ∈ l.reverse := by
    intro x hx hxS
    rcases Finset.mem_union.1 hxS with h | h
    · exact List.mem_reverse.2 (List.mem_toFinset.1 h)
    · exact absurd hx (S.A_disj x h).1
  have hTW : ∀ u, ∀ p ∈ E.LAtt R {z₁, z₂} l.reverse u, p ∈ Sf ∧ p ∈ SD.W := by
    intro u p hp
    rcases (lm_mem_LAtt.1 hp) with ⟨hpT | hpA, -⟩
    · exact ⟨Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_reverse.1 hpT)),
        hUW p (hlU p (List.mem_reverse.1 hpT))⟩
    · exact ⟨Finset.mem_union_right _ hpA, (hW p).2 (Finset.mem_union_right _ hpA)⟩
  refine ⟨l.reverse, hl.of_restrict.reverse, ?_, ?_⟩
  · intro x hx
    rcases E.mem_lcU.1 (hlU x (List.mem_reverse.1 hx)) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · intro u hu huT
    have hT3 := lm_tutte SD hRW hRS hlT hu huT
    have hc := lm_card SD hRW hRS hKR hu huT ∅ (fun p hp _ => hTW u p hp)
    simp at hc
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hz, hzQ⟩
    have h1 := lm_ctrl SD hRW hRS hKR hlC hu huT hz (lm_faceSeg_Q SD S hKU (lm_LComp_R hz) hzQ)
    have h2 := lm_card_filter SD hRW hRS hKR hu huT (fun p hp _ => hTW u p hp)
    omega
theorem local_main {σ σ' : ℕ} {R A : Finset V} (S : E.LocalSetup σ σ' R A) (kp : Option ℕ)
    (hkp : ∀ k ∈ kp, σ < k ∧ k < σ' ∧ A.card ≤ 1) :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧ (∀ k ∈ kp, E.qi k ∈ T) ∧
      E.LGood R A T ∧
      (A = ∅ → E.LSeg R A T ⟨m - 1, by have := E.hm; omega⟩ ∧ E.LSeg R A T ⟨m + 1, by omega⟩) := by
  by_cases hA : A.card ≤ 1
  · exact E.lm_main_le1 S hA kp (fun k hk => ⟨(hkp k hk).1, (hkp k hk).2.1⟩)
  · have hA2 : A.card = 2 := by have := S.A_card; omega
    obtain ⟨T, h1, h2, h3⟩ := E.lm_main_two S hA2
    refine ⟨T, h1, h2, ?_, h3, ?_⟩
    · intro k hk; have := (hkp k hk).2.2; omega
    · intro h; rw [h] at hA2; simp at hA2
theorem lm_chain_setup {σ σ' : ℕ} {R : Finset V} {r : V} (S : E.LocalSetup σ σ' R {r})
    {c : List V} {e : V} (hcP : E.D.Γ.IsPathFT c r e) (he : e ∈ E.lcU σ σ' R) :
    ∃ SD : E.D.Γ.SubData, (∀ x, x ∈ SD.W ↔ x ∈ insert r (E.lcU σ σ' R) ∨ x ∈ c) ∧
      (∀ x y, SD.K x y ↔ (E.D.Γ.adj x y ∧ x ∈ insert r (E.lcU σ σ' R) ∧
        y ∈ insert r (E.lcU σ σ' R)) ∨ UsesEdge c x y) := by
  have hU'v : insert r (E.lcU σ σ' R) ⊆ E.D.Γ.verts := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hcP.first_mem_verts
    · exact lm_U_verts S hx
  exact ⟨ELoc.lsd E.D.Γ (insert r (E.lcU σ σ' R)) c hU'v (fun x hx => hcP.mem_verts hx)
    hcP.1.isChain, fun x => ELoc.mem_lsd_W _ _ _ _ _ _, fun x y => ELoc.lsd_K _ _ _ _ _ _⟩
theorem local_start {σ σ' : ℕ} {R : Finset V} {r : V} (S : E.LocalSetup σ σ' R {r}) :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧
      E.LGood R {r} T ∧ E.LSeg R {r} T ⟨m - 1, by have := E.hm; omega⟩ := by
  have hr1 : r ∈ ({r} : Finset V) := Finset.mem_singleton_self r
  obtain ⟨l0, hl0, hl0p⟩ := S.exposed r hr1
  obtain ⟨hrR, hrQ, hrω⟩ := S.A_disj r hr1
  have hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q := fun x hx hxr => (hl0p x hx hxr).2.2
  have hσ := S.lt
  have hσ' := S.lt_len
  have hm1 := E.hm
  obtain ⟨c, hcdef⟩ : ∃ c, c = E.lcStart l0 σ' := ⟨_, rfl⟩
  have hcP : E.D.Γ.IsPathFT c r (E.qi σ') := hcdef ▸ E.lcStart_isPathFT hl0 hrQ hl0Q hσ'
  have hrU : r ∉ E.lcU σ σ' R := lm_A_not_U S hr1
  have hcU : ∀ y ∈ c, y ≠ r → y ≠ E.qi σ' → y ∉ insert r (E.lcU σ σ' R) := by
    intro y hy hyr hyσ'
    rw [Finset.mem_insert, not_or]
    refine ⟨hyr, ?_⟩
    rw [hcdef, E.mem_lcStart] at hy
    rcases hy with hy | ⟨j, hj1, hj2, rfl⟩
    · exact lm_not_U S (hl0p y hy hyr).1 (hl0p y hy hyr).2.2
    · have : j ≠ σ' := fun h => hyσ' (h ▸ rfl)
      exact lm_qi_not_U S hj2 (Or.inr (by omega))
  obtain ⟨SD, hW, hK⟩ := E.lm_chain_setup S hcP lm_σ'_U
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W :=
    fun x hx => (hW x).2 (Or.inl (Finset.mem_insert_of_mem hx))
  have hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y :=
    fun x y hx hy h => (hK x y).2 (Or.inl ⟨h, Finset.mem_insert_of_mem hx,
      Finset.mem_insert_of_mem hy⟩)
  have hnd : c.Nodup := hcP.1.nodup
  have hint : ∀ x y z, [x, y, z] <:+: c → y ∉ insert r (E.lcU σ σ' R) := by
    intro x y z h
    have hxy : [x, y] <:+: c := (List.prefix_append [x, y] [z]).isInfix.trans h
    have hyz : [y, z] <:+: c := (List.suffix_append [x] [y, z]).isInfix.trans h
    exact hcU y (hyz.subset (by simp)) (ELoc.infix_ne_head hnd hxy hcP.2.1)
      (ELoc.infix_ne_last hnd hyz hcP.2.2)
  obtain ⟨c1, c', hcc⟩ : ∃ c1 c', c = r :: c1 :: c' := by
    have h2 := hcP.two_le_length (fun h => hrU (h ▸ lm_σ'_U))
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hcP.2.1
    rw [ht] at h2
    match t, h2 with
    | c1 :: c', _ => exact ⟨c1, c', ht⟩
  have hw1 : (E.D.Γ.restrict SD).DartOnFace r c1 (E.nxt σ') (E.qi σ') := by
    refine ELoc.dartOnFace_walk _ c' r c1 (fun x y z h => ?_) _ _ ?_
    · exact (lm_chain_rot SD hK hnd hint (hcc ▸ h)).1
    · rw [← hcc, hcdef]; exact E.lcStart_pair hl0 hσ'
  have hstep : (E.D.Γ.restrict SD).rot (E.qi σ') (E.nxt σ') = E.prev σ' := by
    show E.D.Γ.subRot SD.K (E.qi σ') (E.nxt σ') = E.prev σ'
    have hK1 : SD.K (E.qi σ') ((E.D.Γ.rot (E.qi σ'))^[1] (E.nxt σ')) := by
      rw [Function.iterate_one, E.rot_nxt hσ']
      exact hKU _ _ lm_σ'_U (E.lc_prev_mem S.Q_R hσ le_rfl) (E.adj_prev hσ')
    rw [PGraph.subRot_eq_of E.D.Γ one_pos hK1 (fun k' h1 h2 => by omega), Function.iterate_one,
      E.rot_nxt hσ']
  have hw2 : (E.D.Γ.restrict SD).DartOnFace r c1 (E.qi σ') (E.prev σ') := by
    obtain ⟨n, hn⟩ := hw1
    exact ⟨n + 1, by rw [lm_dart_succ _ hn, hstep]⟩
  have hface : ∀ z, (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z →
      (E.D.Γ.restrict SD).OnFace r c1 z := fun z hz => ELoc.onFace_of_dartOnFace _ hw2 hz
  have hseg : ∀ z ∈ R, z ∈ E.D.seg ⟨m - 1, by omega⟩ →
      (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
    intro z hz hzs
    have hm0 := E.lc_merged_q0 SD S.Q_R hσ hσ' hKU hUW
    have hnK : ¬ SD.K (E.qi 0) E.D.ω := by
      intro h
      rcases (hK _ _).1 h with ⟨-, -, hω⟩ | h
      · rcases Finset.mem_insert.1 hω with h | h
        · exact hrω h.symm
        · exact lm_ω_not_U S h
      · exact E.lcStart_not_usesEdge hl0 hrQ hrω hl0Q hσ' (hcdef ▸ h)
    have hmc := PGraph.Merged.cross hm0 hnK
    rw [E.qi_zero] at hmc
    have hd : E.D.Γ.DartOnFace (E.D.t ⟨m - 1, by omega⟩) E.D.ω E.D.ω (E.D.t ⟨m, by omega⟩) :=
      ⟨1, by
        show (E.D.ω, E.D.Γ.rot E.D.ω (E.D.t ⟨m - 1, by omega⟩)) = _
        rw [lm_t_rot (i := m - 1) (j := m) (by omega) (by omega) (by omega)]⟩
    have hd' := E.D.Γ.dartOnFace_symm (E.D.Γ.adj_symm (E.D.t_adj _)) hd
    have hm2 := ELoc.merged_of_dartOnFace _ SD hmc hd'
    exact lm_face_of_merged SD S hUW hKU (E.D.Γ.adj_symm (E.D.t_adj _)) hm2 hz hzs.2
  have hcH := lm_chain_path SD hW hK hcP
  have hqH := E.lc_qseg_path SD S.Q_R hσ hσ' hKU hUW
  have hfull := PGraph.isPathFT_append _ hcH hqH (by
    intro z hz1 hz2
    have hzU : z ∈ E.lcU σ σ' R := by
      obtain ⟨j, hj1, hj2, rfl⟩ := (E.mem_lcQs hσ').1 (List.mem_reverse.1 hz2)
      exact E.lc_qi_mem S.Q_R hj1 hj2
    by_contra hne
    exact hcU z hz1 (fun h => hrU (h ▸ hzU)) hne (Finset.mem_insert_of_mem hzU))
  have hrc1 : [r, c1] <:+: c := ⟨[], c', by rw [hcc]; rfl⟩
  have huse : UsesEdge (c ++ (E.lcQs σ σ').reverse.tail) r c1 :=
    Or.inl (hrc1.trans (List.prefix_append _ _).isInfix)
  have hqσc : E.qi σ ∉ c := by
    intro h
    exact hcU _ h (fun h' => hrQ (h' ▸ lm_qσ_mem S)) (lm_qσ_ne S)
      (Finset.mem_insert_of_mem lm_σ_U)
  obtain ⟨P, hP, hPU, hgood⟩ := E.lm_chain_main S ⟨m - 1, by omega⟩ hcc hcP lm_σ'_U S.ends_R.2
    lm_σ_U hqσc hcU SD hW hK (u0 := r) (v0 := c1) (a := r) (b := c1)
    ((hK r c1).2 (Or.inr (Or.inl hrc1))) ⟨0, rfl⟩
    (hface _ (E.lc_onFace_qi SD S.Q_R hσ hσ' hKU le_rfl hσ.le)) ⟨0, rfl⟩ (Or.inl ⟨rfl, rfl⟩)
    ⟨_, hfull, huse⟩
    (fun z hz hzX => by
      rcases hzX with hzQ | hzs
      · exact hface z (lm_face_Q SD S hKU hz hzQ)
      · exact hface z (hseg z hz hzs))
  have hT : ∀ x, x ∈ P.reverse ↔ x ∈ P := fun x => List.mem_reverse
  refine ⟨P.reverse, hP.reverse, fun x hx => ?_, (hgood _ hT).1, (hgood _ hT).2⟩
  rcases E.mem_lcU.1 (hPU x (List.mem_reverse.1 hx)) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
theorem local_end {σ σ' : ℕ} {R : Finset V} {r : V} (S : E.LocalSetup σ σ' R {r}) :
    ∃ T : List V, E.D.Γ.IsPathFT T (E.qi σ) (E.qi σ') ∧
      (∀ x ∈ T, x ∈ R ∨ x = E.qi σ ∨ x = E.qi σ') ∧
      E.LGood R {r} T ∧ E.LSeg R {r} T ⟨m + 1, by omega⟩ := by
  have hr1 : r ∈ ({r} : Finset V) := Finset.mem_singleton_self r
  obtain ⟨l0, hl0, hl0p⟩ := S.exposed r hr1
  obtain ⟨hrR, hrQ, hrω⟩ := S.A_disj r hr1
  have hl0Q : ∀ x ∈ l0, x ≠ r → x ∉ E.Q := fun x hx hxr => (hl0p x hx hxr).2.2
  have hσ := S.lt
  have hσ' := S.lt_len
  have hσl : σ < E.Q.length := by omega
  obtain ⟨c, hcdef⟩ : ∃ c, c = E.lcEnd l0 σ := ⟨_, rfl⟩
  have hcP : E.D.Γ.IsPathFT c r (E.qi σ) := hcdef ▸ E.lcEnd_isPathFT hl0 hrQ hl0Q hσl
  have hrU : r ∉ E.lcU σ σ' R := lm_A_not_U S hr1
  have hcU : ∀ y ∈ c, y ≠ r → y ≠ E.qi σ → y ∉ insert r (E.lcU σ σ' R) := by
    intro y hy hyr hyσ
    rw [Finset.mem_insert, not_or]
    refine ⟨hyr, ?_⟩
    rw [hcdef, E.mem_lcEnd hσl] at hy
    rcases hy with hy | ⟨j, hj1, rfl⟩
    · exact lm_not_U S (hl0p y hy hyr).1 (hl0p y hy hyr).2.2
    · have : j ≠ σ := fun h => hyσ (h ▸ rfl)
      exact lm_qi_not_U S (by omega) (Or.inl (by omega))
  obtain ⟨SD, hW, hK⟩ := E.lm_chain_setup S hcP lm_σ_U
  have hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W :=
    fun x hx => (hW x).2 (Or.inl (Finset.mem_insert_of_mem hx))
  have hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y :=
    fun x y hx hy h => (hK x y).2 (Or.inl ⟨h, Finset.mem_insert_of_mem hx,
      Finset.mem_insert_of_mem hy⟩)
  have hnd : c.Nodup := hcP.1.nodup
  have hint : ∀ x y z, [x, y, z] <:+: c → y ∉ insert r (E.lcU σ σ' R) := by
    intro x y z h
    have hxy : [x, y] <:+: c := (List.prefix_append [x, y] [z]).isInfix.trans h
    have hyz : [y, z] <:+: c := (List.suffix_append [x] [y, z]).isInfix.trans h
    exact hcU y (hyz.subset (by simp)) (ELoc.infix_ne_head hnd hxy hcP.2.1)
      (ELoc.infix_ne_last hnd hyz hcP.2.2)
  obtain ⟨c1, c', hcc⟩ : ∃ c1 c', c = r :: c1 :: c' := by
    have h2 := hcP.two_le_length (fun h => hrU (h ▸ lm_σ_U))
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hcP.2.1
    rw [ht] at h2
    match t, h2 with
    | c1 :: c', _ => exact ⟨c1, c', ht⟩
  obtain ⟨d, hd⟩ := E.lcEnd_rev hl0 hσl
  rw [← hcdef] at hd
  have hpσ : [E.prev σ, E.qi σ] <:+: c := by
    have h : [E.qi σ, E.prev σ] <:+: c.reverse := by rw [hd]; exact ⟨[], d, rfl⟩
    exact List.reverse_infix.1 (by simpa using h)
  have hK' : ∀ k, σ ≤ k → k ≤ σ' → SD.K (E.qi k) (E.prev k) := by
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk1
    · exact (hK _ _).2 (Or.inr (Or.inr hpσ))
    · exact hKU _ _ (E.lc_qi_mem S.Q_R hk1.le hk2) (E.lc_prev_mem S.Q_R hk1 hk2)
        (E.adj_prev (by omega))
  have hqw := E.lc_qwalk SD hσ' hσ.le hK' (σ' - σ) le_rfl
  rw [show σ' - (σ' - σ) = σ by omega] at hqw
  have hw1 : (E.D.Γ.restrict SD).DartOnFace (E.qi σ') (E.prev σ') (E.qi σ) (E.prev σ) :=
    ⟨σ' - σ, hqw⟩
  have hw2 : (E.D.Γ.restrict SD).DartOnFace (E.qi σ) (E.prev σ) c1 r := by
    refine ELoc.dartOnFace_walk _ d (E.qi σ) (E.prev σ) (fun x y z h => ?_) _ _ ?_
    · have h2 : [x, y, z] <:+: c.reverse := by rw [hd]; exact h
      have h' : [z, y, x] <:+: c := List.reverse_infix.1 (by simpa using h2)
      exact (lm_chain_rot SD hK hnd hint h').2
    · rw [← hd]
      have h := (List.reverse_infix (l₁ := [r, c1]) (l₂ := c)).2 ⟨[], c', by rw [hcc]; rfl⟩
      simpa using h
  have hw := (E.D.Γ.restrict SD).dartOnFace_trans hw1 hw2
  have hrf : (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') r := by
    obtain ⟨N, hN⟩ := hw
    exact ⟨N + 1, by show ((E.D.Γ.restrict SD).dartSeq _ _ (N + 1)).1 = r; rw [lm_dart_succ _ hN]⟩
  have hseg : ∀ z ∈ R, z ∈ E.D.seg ⟨m + 1, by omega⟩ →
      (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') z := by
    intro z hz hzs
    have hm0 := E.lc_merged_q0 SD S.Q_R hσ hσ' hKU hUW
    have hms := PGraph.Merged.step hm0
    rw [E.qi_zero, lm_t_rot (i := m) (j := m + 1) (by omega) (by omega) rfl] at hms
    have hnK : ¬ SD.K E.D.ω (E.D.t ⟨m + 1, by omega⟩) := by
      intro h
      rcases (hK _ _).1 h with ⟨-, hω, -⟩ | h
      · rcases Finset.mem_insert.1 hω with h | h
        · exact hrω h.symm
        · exact lm_ω_not_U S h
      · rw [← E.qi_last] at h
        exact E.lcEnd_not_usesEdge hl0 hrQ hrω hl0Q hσl (hcdef ▸ h)
    have hmc := PGraph.Merged.cross hms hnK
    exact lm_face_of_merged SD S hUW hKU (E.D.Γ.adj_symm (E.D.t_adj _)) hmc hz hzs.2
  have hcH := lm_chain_path SD hW hK hcP
  have hqH := (E.lc_qseg_path SD S.Q_R hσ hσ' hKU hUW).reverse
  rw [List.reverse_reverse] at hqH
  have hfull := PGraph.isPathFT_append _ hcH hqH (by
    intro z hz1 hz2
    have hzU : z ∈ E.lcU σ σ' R := by
      obtain ⟨j, hj1, hj2, rfl⟩ := (E.mem_lcQs hσ').1 hz2
      exact E.lc_qi_mem S.Q_R hj1 hj2
    by_contra hne
    exact hcU z hz1 (fun h => hrU (h ▸ hzU)) hne (Finset.mem_insert_of_mem hzU))
  have hrc1 : [r, c1] <:+: c := ⟨[], c', by rw [hcc]; rfl⟩
  have huse : UsesEdge (c ++ (E.lcQs σ σ').tail) c1 r :=
    Or.inr (hrc1.trans (List.prefix_append _ _).isInfix)
  have hqσ'c : E.qi σ' ∉ c := by
    intro h
    exact hcU _ h (fun h' => hrQ (h' ▸ lm_qσ'_mem S)) (lm_qσ_ne S).symm
      (Finset.mem_insert_of_mem lm_σ'_U)
  obtain ⟨P, hP, hPU, hgood⟩ := E.lm_chain_main S ⟨m + 1, by omega⟩ hcc hcP lm_σ_U S.ends_R.1
    lm_σ'_U hqσ'c hcU SD hW hK (u0 := E.qi σ') (v0 := E.prev σ') (a := c1) (b := r)
    (E.lc_adj0 SD S.Q_R hσ hσ' hKU) hrf ⟨0, rfl⟩ hw (Or.inr ⟨rfl, rfl⟩) ⟨_, hfull, huse⟩
    (fun z hz hzX => by
      rcases hzX with hzQ | hzs
      · exact lm_face_Q SD S hKU hz hzQ
      · exact hseg z hz hzs)
  refine ⟨P, hP, fun x hx => ?_, (hgood P (fun _ => Iff.rfl)).1, (hgood P (fun _ => Iff.rfl)).2⟩
  rcases E.mem_lcU.1 (hPU x hx) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
end ExtData
end GNW
end

-- === MOD 97: GNW.DiscExtendPiece ===
section
open Classical
namespace GNW
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')
public def Split (j : ℕ) : Prop :=
  j < E.Q.length ∧ (j = 0 ∨ j = E.Q.length - 1 ∨ ∃ w, E.AttEdge j w ∧ ¬ E.StrictIn P' w j)
public noncomputable def nextSplit (σ : ℕ) : ℕ :=
  if h : ∃ j, σ < j ∧ E.Split P' j then Nat.find h else σ
public def Bd (x : V) : Prop := x ∈ P'.S ∨ ∃ j, E.Split P' j ∧ x = E.qi j
public def GroupPiece (σ : ℕ) (w : V) : Prop :=
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ k ≤ σ) ∧
  (∃ k w', E.AttEdge k w' ∧ E.SameGroup P' w w' ∧ E.nextSplit P' σ ≤ k)
public def Seed (σ : ℕ) (x : V) : Prop :=
  (∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ x = E.qi j) ∨
  (x ∉ P'.sel ∧ (∃ k, E.AttEdge k x) ∧ E.GroupPiece P' σ x)
public noncomputable def Reg (σ : ℕ) : Finset V :=
  E.D.Γ.verts.filter fun u => ¬ E.Bd P' u ∧
    ∃ s, E.Seed P' σ s ∧ E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s u
public noncomputable def Anc (σ : ℕ) : Finset V :=
  P'.sel.filter fun p => ∃ x ∈ E.Reg P' σ, E.D.Γ.adj x p
lemma split_zero : E.Split P' 0 :=
  ⟨by have := E.two_le_length; omega, Or.inl rfl⟩
lemma split_last : E.Split P' (E.Q.length - 1) :=
  ⟨by have := E.two_le_length; omega, Or.inr (Or.inl rfl)⟩
lemma nextSplit_spec {σ : ℕ} (hσ : σ < E.Q.length - 1) :
    σ < E.nextSplit P' σ ∧ E.Split P' (E.nextSplit P' σ) ∧
      ∀ j, σ < j → j < E.nextSplit P' σ → ¬ E.Split P' j := by
  have h : ∃ j, σ < j ∧ E.Split P' j := ⟨_, hσ, E.split_last P'⟩
  have e : E.nextSplit P' σ = Nat.find h := by unfold nextSplit; exact dif_pos h
  rw [e]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
    fun j hj hjlt hs => Nat.find_min h hjlt ⟨hj, hs⟩⟩
lemma nextSplit_le {σ j : ℕ} (hσj : σ < j) (hj : E.Split P' j) : E.nextSplit P' σ ≤ j := by
  have h : ∃ j, σ < j ∧ E.Split P' j := ⟨j, hσj, hj⟩
  have e : E.nextSplit P' σ = Nat.find h := by unfold nextSplit; exact dif_pos h
  rw [e]
  exact Nat.find_min' h ⟨hσj, hj⟩
lemma groupNoSplit {k1 k2 j : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hj : k1 < j ∧ j < k2) : ¬ E.Split P' j := by
  rintro ⟨-, h0 | hL | ⟨w, hw, hns⟩⟩
  · omega
  · have := h2.1; omega
  · apply hns
    have hgw : E.SameGroup P' w1 w :=
      E.contiguous P' h1 h2 hg hw (Or.inl (Or.inl hj.1)) (Or.inl (Or.inl hj.2))
    exact ⟨⟨k1, w1, h1, E.sameGroup_symm P' hgw, hj.1⟩,
      ⟨k2, w2, h2, E.sameGroup_trans P' (E.sameGroup_symm P' hgw) hg, hj.2⟩⟩
lemma split_of_first {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) : E.Split P' s1 := by
  refine ⟨hf.1.1, Or.inr (Or.inr ⟨w1, hf.1, ?_⟩)⟩
  rintro ⟨⟨k, w', hk, -, hlt⟩, -⟩
  exact hf.2.2 k w' hk (Nat.zero_le _) (Or.inl hlt)
lemma split_of_last {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) : E.Split P' t1 := by
  refine ⟨hl.1.1, Or.inr (Or.inr ⟨w1, hl.1, ?_⟩)⟩
  rintro ⟨-, ⟨k, w', hk, -, hlt⟩⟩
  exact hl.2 k w' hk (Or.inl hlt)
lemma split_of_degenerate {k : ℕ} {w : V} (h : E.AttEdge k w)
    (hdeg : ∀ k' w', E.AttEdge k' w' → E.SameGroup P' w w' → k' = k) : E.Split P' k := by
  refine ⟨h.1, Or.inr (Or.inr ⟨w, h, ?_⟩)⟩
  rintro ⟨⟨k', w', hk', hg', hlt⟩, -⟩
  have := hdeg k' w' hk' hg'
  omega
lemma pc_exists_min {k : ℕ} {w w0 : V} (h : E.AttEdge k w0) (hg : E.SameGroup P' w w0) :
    ∃ k1 w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1 ∧ k1 ≤ k ∧ E.Split P' k1 := by
  have hex : ∃ k1, ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1 := ⟨k, w0, h, hg⟩
  obtain ⟨w1, hw1, hg1⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, w1, hw1, hg1, Nat.find_min' hex ⟨w0, h, hg⟩, hw1.1,
    Or.inr (Or.inr ⟨w1, hw1, ?_⟩)⟩
  rintro ⟨⟨k', w', hk', hg', hlt⟩, -⟩
  exact Nat.find_min hex hlt ⟨w', hk', E.sameGroup_trans P' hg1 hg'⟩
lemma pc_exists_max {k : ℕ} {w w0 : V} (h : E.AttEdge k w0) (hg : E.SameGroup P' w w0) :
    ∃ k2 w2, E.AttEdge k2 w2 ∧ E.SameGroup P' w w2 ∧ k ≤ k2 ∧ E.Split P' k2 := by
  have hkL : k ≤ E.Q.length := h.1.le
  obtain ⟨K, ⟨w2, hw2, hg2⟩, hKle, hKmax⟩ : ∃ K, (∃ w1, E.AttEdge K w1 ∧ E.SameGroup P' w w1) ∧
      k ≤ K ∧ ∀ k', K < k' → k' ≤ E.Q.length → ¬ ∃ w1, E.AttEdge k' w1 ∧ E.SameGroup P' w w1 :=
    ⟨Nat.findGreatest (fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) E.Q.length,
      Nat.findGreatest_spec (P := fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) hkL
        ⟨w0, h, hg⟩,
      Nat.le_findGreatest (P := fun k1 => ∃ w1, E.AttEdge k1 w1 ∧ E.SameGroup P' w w1) hkL
        ⟨w0, h, hg⟩,
      fun k' h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  refine ⟨K, w2, hw2, hg2, hKle, hw2.1, Or.inr (Or.inr ⟨w2, hw2, ?_⟩)⟩
  rintro ⟨-, ⟨k', w', hk', hg', hlt⟩⟩
  exact hKmax k' hlt hk'.1.le ⟨w', hk', E.sameGroup_trans P' hg2 hg'⟩
lemma pc_groupPiece_congr {σ : ℕ} {w w' : V} (h : E.GroupPiece P' σ w)
    (hg : E.SameGroup P' w w') : E.GroupPiece P' σ w' := by
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  have hg' := E.sameGroup_symm P' hg
  exact ⟨⟨k1, w1, a1, E.sameGroup_trans P' hg' g1, l1⟩,
    ⟨k2, w2, a2, E.sameGroup_trans P' hg' g2, l2⟩⟩
lemma groupPiece_of_interior {σ j : ℕ} {w : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) (h : E.AttEdge j w) : E.GroupPiece P' σ w := by
  obtain ⟨-, -, hmin⟩ := E.nextSplit_spec P' hlt
  obtain ⟨k1, w1, a1, g1, le1, s1⟩ := E.pc_exists_min P' h (E.sameGroup_refl P' h.2.1)
  obtain ⟨k2, w2, a2, g2, le2, s2⟩ := E.pc_exists_max P' h (E.sameGroup_refl P' h.2.1)
  refine ⟨⟨k1, w1, a1, g1, ?_⟩, ⟨k2, w2, a2, g2, ?_⟩⟩
  · by_contra hc
    push_neg at hc
    exact hmin k1 hc (by omega) s1
  · by_contra hc
    push_neg at hc
    exact hmin k2 (by omega) hc s2
lemma groupPiece_unique {σ : ℕ} {w w' : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (h' : E.GroupPiece P' σ w') : E.SameGroup P' w w' := by
  obtain ⟨hσ', -, -⟩ := E.nextSplit_spec P' hlt
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  obtain ⟨⟨k1', w1', a1', g1', l1'⟩, ⟨k2', w2', a2', g2', l2'⟩⟩ := h'
  rcases E.attLt_trichotomy a1 a1' with hlt1 | ⟨rfl, rfl⟩ | hlt1
  · have : E.SameGroup P' w1 w1' :=
      E.contiguous P' a1 a2 (E.sameGroup_trans P' (E.sameGroup_symm P' g1) g2) a1'
        (Or.inl hlt1) (Or.inl (Or.inl (by omega)))
    exact E.sameGroup_trans P' (E.sameGroup_trans P' g1 this) (E.sameGroup_symm P' g1')
  · exact E.sameGroup_trans P' g1 (E.sameGroup_symm P' g1')
  · have : E.SameGroup P' w1' w1 :=
      E.contiguous P' a1' a2' (E.sameGroup_trans P' (E.sameGroup_symm P' g1') g2') a1
        (Or.inl hlt1) (Or.inl (Or.inl (by omega)))
    exact E.sameGroup_trans P' g1
      (E.sameGroup_trans P' (E.sameGroup_symm P' this) (E.sameGroup_symm P' g1'))
lemma attEdge_of_groupPiece {σ k : ℕ} {w w' : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (hk : E.AttEdge k w') (hg : E.SameGroup P' w w') :
    σ ≤ k ∧ k ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  constructor
  · by_contra hc
    push_neg at hc
    exact E.groupNoSplit P' hk a2 (E.sameGroup_trans P' (E.sameGroup_symm P' hg) g2)
      ⟨hc, by omega⟩ hσ
  · by_contra hc
    push_neg at hc
    exact E.groupNoSplit P' a1 hk (E.sameGroup_trans P' (E.sameGroup_symm P' g1) hg)
      ⟨by omega, hc⟩ hs'
lemma exists_groupPiece {k1 k2 : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hk : k1 < k2) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.GroupPiece P' σ w1 := by
  obtain ⟨ka, wa, aa, ga, la, sa⟩ := E.pc_exists_min P' h1 (E.sameGroup_refl P' h1.2.1)
  obtain ⟨kb, wb, ab, gb, lb, sb⟩ := E.pc_exists_max P' h2 hg
  obtain ⟨σ, hσs, hσle, haσ⟩ : ∃ σ, E.Split P' σ ∧ σ ≤ k1 ∧ ka ≤ σ :=
    ⟨Nat.findGreatest (E.Split P') k1, Nat.findGreatest_spec (Nat.zero_le k1) (E.split_zero P'),
      Nat.findGreatest_le k1, Nat.le_findGreatest la sa⟩
  have hlt : σ < E.Q.length - 1 := by have := h2.1; omega
  exact ⟨σ, hσs, hlt, ⟨ka, wa, aa, ga, haσ⟩, ⟨kb, wb, ab, gb, E.nextSplit_le P' (by omega) sb⟩⟩
lemma strictIn_of_groupPiece {σ k0 : ℕ} {w : V} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : E.GroupPiece P' σ w) (hk : σ < k0 ∧ k0 < E.nextSplit P' σ) : E.StrictIn P' w k0 := by
  obtain ⟨⟨k1, w1, a1, g1, l1⟩, ⟨k2, w2, a2, g2, l2⟩⟩ := h
  exact ⟨⟨k1, w1, a1, g1, by omega⟩, ⟨k2, w2, a2, g2, by omega⟩⟩
lemma pc_mem_S {x : V} : x ∈ P'.S ↔ x = E.D.ω ∨ x ∈ P'.sel := by
  rw [E.S_eq P', Finset.mem_insert]
lemma pc_bd_ω : E.Bd P' E.D.ω := Or.inl ((E.pc_mem_S P').2 (Or.inl rfl))
lemma pc_bd_sel {x : V} (h : x ∈ P'.sel) : E.Bd P' x := Or.inl ((E.pc_mem_S P').2 (Or.inr h))
lemma pc_bd_split {j : ℕ} (h : E.Split P' j) : E.Bd P' (E.qi j) := Or.inr ⟨j, h, rfl⟩
lemma pc_not_bd_Q {j : ℕ} (hj : j < E.Q.length) (hns : ¬ E.Split P' j) :
    ¬ E.Bd P' (E.qi j) := by
  rintro (h | ⟨j', hs, e⟩)
  · rcases (E.pc_mem_S P').1 h with e | e
    · exact E.qi_ne_ω hj e
    · exact E.Lset_not_Q (E.sel_sub_Lset P' e) (E.qi_mem hj)
  · rw [E.qi_inj hj hs.1 e] at hns
    exact hns hs
lemma pc_not_bd_L {x : V} (hx : x ∈ E.Lset) (hs : x ∉ P'.sel) : ¬ E.Bd P' x := by
  rintro (h | ⟨j, hj, rfl⟩)
  · rcases (E.pc_mem_S P').1 h with e | e
    · exact E.Lset_ne_ω hx e
    · exact hs e
  · exact E.Lset_not_Q hx (E.qi_mem hj.1)
lemma pc_mem_reg {σ : ℕ} {x : V} : x ∈ E.Reg P' σ ↔ x ∈ E.D.Γ.verts ∧ ¬ E.Bd P' x ∧
    ∃ s, E.Seed P' σ s ∧ E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s x := by
  unfold Reg
  exact Finset.mem_filter
lemma pc_mem_anc {σ : ℕ} {p : V} :
    p ∈ E.Anc P' σ ↔ p ∈ P'.sel ∧ ∃ x ∈ E.Reg P' σ, E.D.Γ.adj x p := by
  unfold Anc
  exact Finset.mem_filter
lemma pc_chord {σ j j' : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) (hj' : j' < E.Q.length)
    (ha : E.D.Γ.adj (E.qi j) (E.qi j')) : σ ≤ j' ∧ j' ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  constructor
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hσ
    · omega
    · omega
    · exact E.noStraddleChord ⟨hc, hj.1⟩ (by omega) (E.D.Γ.adj_symm ha) hw
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hs'
    · omega
    · omega
    · exact E.noStraddleChord ⟨hj.2, hc⟩ hj' ha hw
lemma pc_xbound {σ j0 j : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj0 : σ < j0 ∧ j0 < E.nextSplit P' σ) {y0 y : V} (hy0 : E.IsX y0) (hy : E.IsX y)
    (a0 : E.D.Γ.adj (E.qi j0) y0) (a : E.D.Γ.adj (E.qi j) y) (hj : j < E.Q.length)
    (hr : E.D.Γ.ReachIn {z | E.IsX z} y0 y) : σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  constructor
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hσ
    · omega
    · omega
    · exact E.noStraddleX ⟨hc, hj0.1⟩ (by omega) hy hy0 a a0 (E.D.Γ.reachIn_symm hr) hw
  · by_contra hc
    push_neg at hc
    obtain ⟨-, h0 | hL | ⟨w, hw, -⟩⟩ := hs'
    · omega
    · omega
    · exact E.noStraddleX ⟨hj0.2, hc⟩ hj hy0 hy a0 a hr hw
public def PcInv (σ : ℕ) (u : V) : Prop :=
  (u ∈ E.Q → ∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ E.qi j = u) ∧
  (u ∈ E.Lset → u ∉ P'.sel ∧ E.GroupPiece P' σ u ∧ ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u) ∧
  (E.IsX u → ∃ y j, E.D.Γ.ReachIn {z | E.IsX z} u y ∧ σ < j ∧ j < E.nextSplit P' σ ∧
    E.D.Γ.adj (E.qi j) y)
lemma pc_inv_seed {σ : ℕ} (hlt : σ < E.Q.length - 1) {s : V} (hs : E.Seed P' σ s) :
    E.PcInv P' σ s := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
  · have hQ : E.qi j ∈ E.Q := E.qi_mem (by omega)
    exact ⟨fun _ => ⟨j, hj1, hj2, rfl⟩, fun hL => absurd hQ (E.Lset_not_Q hL),
      fun hX => absurd hQ hX.2.2.1⟩
  · exact ⟨fun hQ => absurd hQ (E.Lset_not_Q hk.2.1),
      fun _ => ⟨hsel, hgp, k, s, hk, E.self_mem_OComp P' hk.2.1 hsel⟩,
      fun hX => absurd hk.2.1 hX.2.2.2⟩
lemma pc_inv_step {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x y : V}
    (hx : E.PcInv P' σ x) (hxb : ¬ E.Bd P' x) (h : E.D.Γ.adj x y) (hy : ¬ E.Bd P' y) :
    E.PcInv P' σ y := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hxv : x ∈ E.D.Γ.verts := E.D.Γ.adj_mem h
  have hyv : y ∈ E.D.Γ.verts := E.D.Γ.adj_mem' h
  rcases E.vert_cases hxv with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') hxb
  ·
    obtain ⟨j, hj1, hj2, rfl⟩ := hx.1 hxQ
    rcases E.vert_cases hyv with rfl | hyQ | hyL | hyX
    · exact absurd (E.pc_bd_ω P') hy
    · obtain ⟨j', hj', rfl⟩ := E.mem_Q.1 hyQ
      have hb := E.pc_chord P' hσ hlt ⟨hj1, hj2⟩ hj' h
      have hne1 : j' ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j' ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j', by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩
    · have ha : E.AttEdge j y := ⟨by omega, hyL, h⟩
      exact ⟨fun hQ => absurd hQ (E.Lset_not_Q hyL),
        fun _ => ⟨fun hs => hy (E.pc_bd_sel P' hs),
          E.groupPiece_of_interior P' hσ hlt ⟨hj1, hj2⟩ ha, j, y, ha,
          E.self_mem_OComp P' hyL (fun hs => hy (E.pc_bd_sel P' hs))⟩,
        fun hX => absurd hyL hX.2.2.2⟩
    · exact ⟨fun hQ => absurd hQ hyX.2.2.1, fun hL => absurd hL hyX.2.2.2,
        fun _ => ⟨y, j, E.D.Γ.reachIn_refl _ _, hj1, hj2, h⟩⟩
  ·
    obtain ⟨hxs, hgp, k0, y0, ha0, hy0⟩ := hx.2.1 hxL
    rcases E.Lset_adj hxL h with hyL | hyQ | rfl
    · have hys : y ∉ P'.sel := fun hs => hy (E.pc_bd_sel P' hs)
      have hyO : y ∈ E.OComp P' x := by
        rcases E.OComp_adj P' (E.self_mem_OComp P' hxL hxs) h with h1 | h1 | h1
        · exact h1
        · exact absurd h1 hys
        · exact absurd h1 (E.Lset_not_Q hyL)
      have hgxy := E.sameGroup_of_OComp P' hxL hxs hyO
      refine ⟨fun hQ => absurd hQ (E.Lset_not_Q hyL),
        fun _ => ⟨hys, E.pc_groupPiece_congr P' hgp hgxy, k0, y0, ha0, ?_⟩,
        fun hX => absurd hyL hX.2.2.2⟩
      rw [E.OComp_eq P' hyO]
      exact hy0
    · obtain ⟨j, hj, rfl⟩ := E.mem_Q.1 hyQ
      have ha : E.AttEdge j x := ⟨hj, hxL, E.D.Γ.adj_symm h⟩
      have hb := E.attEdge_of_groupPiece P' hσ hlt hgp ha (E.sameGroup_refl P' hxL)
      have hne1 : j ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j, by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩
    · exact absurd (E.pc_bd_ω P') hy
  ·
    obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := hx.2.2 hxX
    rcases E.IsX_adj hxX h with hyX | hyQ
    · refine ⟨fun hQ => absurd hQ hyX.2.2.1, fun hL => absurd hL hyX.2.2.2,
        fun _ => ⟨y0, j0, ?_, hj01, hj02, ha0⟩⟩
      exact E.D.Γ.reachIn_trans (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm h) hyX hxX) hr0
    · obtain ⟨j, hj, rfl⟩ := E.mem_Q.1 hyQ
      have hy0X : E.IsX y0 := E.D.Γ.reachIn_mem_of_mem hr0 hxX
      have hb := E.pc_xbound P' hσ hlt ⟨hj01, hj02⟩ hy0X hxX ha0 (E.D.Γ.adj_symm h) hj
        (E.D.Γ.reachIn_symm hr0)
      have hne1 : j ≠ σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hσ)
      have hne2 : j ≠ E.nextSplit P' σ := fun e => hy (by rw [e]; exact E.pc_bd_split P' hs')
      exact ⟨fun _ => ⟨j, by omega, by omega, rfl⟩, fun hL => absurd hyQ (E.Lset_not_Q hL),
        fun hX => absurd hyQ hX.2.2.1⟩
lemma pc_inv_reach {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {s u : V}
    (hs : E.Seed P' σ s) (h : E.D.Γ.ReachIn {x | ¬ E.Bd P' x} s u) : E.PcInv P' σ u := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact E.pc_inv_seed P' hlt hs
  | tail _ hab ih => exact E.pc_inv_step P' hσ hlt ih hab.2.1 hab.1 hab.2.2
lemma pc_inv_of_reg {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) : E.PcInv P' σ x := by
  obtain ⟨-, -, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  exact E.pc_inv_reach P' hσ hlt hs hr
lemma mem_reg_verts {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∈ E.D.Γ.verts :=
  (Finset.mem_filter.1 hx).1
lemma reg_not_bd {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : ¬ E.Bd P' x :=
  (Finset.mem_filter.1 hx).2.1
lemma reg_not_S {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∉ P'.S := fun h =>
  E.reg_not_bd P' hx (Or.inl h)
lemma reg_step {σ : ℕ} {x y : V} (hx : x ∈ E.Reg P' σ) (h : E.D.Γ.adj x y) (hy : ¬ E.Bd P' y) :
    y ∈ E.Reg P' σ := by
  obtain ⟨-, hxb, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  exact (E.pc_mem_reg P').2 ⟨E.D.Γ.adj_mem' h, hy, s, hs,
    E.D.Γ.reachIn_trans hr (E.D.Γ.reachIn_of_adj h hxb hy)⟩
lemma pc_seed_reg {σ : ℕ} (hlt : σ < E.Q.length - 1) {s : V} (hs : E.Seed P' σ s) :
    s ∈ E.Reg P' σ := by
  obtain ⟨-, hs', hmin⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  refine (E.pc_mem_reg P').2 ⟨?_, ?_, s, hs, E.D.Γ.reachIn_refl _ _⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨-, ⟨k, hk⟩, -⟩
    · exact E.qi_verts (by omega)
    · exact E.Lset_verts hk.2.1
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, -⟩
    · exact E.pc_not_bd_Q P' (by omega) (hmin j hj1 hj2)
    · exact E.pc_not_bd_L P' hk.2.1 hsel
lemma pc_reach_reg {σ : ℕ} (hlt : σ < E.Q.length - 1) {x : V} (hx : x ∈ E.Reg P' σ) :
    ∃ s, E.Seed P' σ s ∧ s ∈ E.Reg P' σ ∧ E.D.Γ.ReachIn {z | z ∈ E.Reg P' σ} s x := by
  obtain ⟨-, -, s, hs, hr⟩ := (E.pc_mem_reg P').1 hx
  have hsR := E.pc_seed_reg P' hlt hs
  refine ⟨s, hs, hsR, ?_⟩
  clear hx
  unfold PGraph.ReachIn at hr
  induction hr with
  | refl => exact E.D.Γ.reachIn_refl _ _
  | @tail b c _ hab ih =>
    have hb : b ∈ E.Reg P' σ := E.D.Γ.reachIn_mem_of_mem ih hsR
    exact E.D.Γ.reachIn_trans ih (E.D.Γ.reachIn_of_adj hab.1 hb (E.reg_step P' hb hab.1 hab.2.2))
lemma reg_Q {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hxQ : x ∈ E.Q) :
    ∃ j, σ < j ∧ j < E.nextSplit P' σ ∧ E.qi j = x :=
  (E.pc_inv_of_reg P' hσ hlt hx).1 hxQ
lemma Q_reg {σ j : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (hj : σ < j ∧ j < E.nextSplit P' σ) : E.qi j ∈ E.Reg P' σ :=
  E.pc_seed_reg P' hlt (Or.inl ⟨j, hj.1, hj.2, rfl⟩)
lemma reg_L {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hL : x ∈ E.Lset) :
    x ∉ P'.sel ∧ E.GroupPiece P' σ x ∧ ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' x :=
  (E.pc_inv_of_reg P' hσ hlt hx).2.1 hL
lemma reg_X {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) (hX : E.IsX x) {y : V} (hy : E.D.Γ.ReachIn {z | E.IsX z} x y)
    {j : ℕ} (hj : j < E.Q.length) (hadj : E.D.Γ.adj (E.qi j) y) :
    σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := (E.pc_inv_of_reg P' hσ hlt hx).2.2 hX
  have hy0X : E.IsX y0 := E.D.Γ.reachIn_mem_of_mem hr0 hX
  have hyX : E.IsX y := E.D.Γ.reachIn_mem_of_mem hy hX
  exact E.pc_xbound P' hσ hlt ⟨hj01, hj02⟩ hy0X hyX ha0 hadj hj
    (E.D.Γ.reachIn_trans (E.D.Γ.reachIn_symm hr0) hy)
lemma pc_reg_disjoint_lt {σ1 σ2 : ℕ} (h1 : E.Split P' σ1) (h2 : E.Split P' σ2)
    (hl1 : σ1 < E.Q.length - 1) (hl2 : σ2 < E.Q.length - 1) (h12 : σ1 < σ2) {x : V}
    (hx1 : x ∈ E.Reg P' σ1) (hx2 : x ∈ E.Reg P' σ2) : False := by
  obtain ⟨hσ1', hs1', -⟩ := E.nextSplit_spec P' hl1
  obtain ⟨hσ2', hs2', -⟩ := E.nextSplit_spec P' hl2
  have hL1 := hs1'.1
  have hL2 := hs2'.1
  have hle : E.nextSplit P' σ1 ≤ σ2 := E.nextSplit_le P' h12 h2
  rcases E.vert_cases (E.mem_reg_verts P' hx1) with rfl | hxQ | hxL | hxX
  · exact E.reg_not_bd P' hx1 (E.pc_bd_ω P')
  · obtain ⟨j1, a1, b1, e1⟩ := E.reg_Q P' h1 hl1 hx1 hxQ
    obtain ⟨j2, a2, b2, e2⟩ := E.reg_Q P' h2 hl2 hx2 hxQ
    have := E.qi_inj (by omega) (by omega) (e1.trans e2.symm)
    omega
  · obtain ⟨-, ⟨⟨ka, wa, aa, ga, la⟩, -⟩, -⟩ := E.reg_L P' h1 hl1 hx1 hxL
    obtain ⟨-, ⟨-, ⟨kb, wb, ab, gb, lb⟩⟩, -⟩ := E.reg_L P' h2 hl2 hx2 hxL
    exact E.groupNoSplit P' aa ab (E.sameGroup_trans P' (E.sameGroup_symm P' ga) gb)
      ⟨by omega, by omega⟩ h2
  · obtain ⟨y0, j0, hr0, hj01, hj02, ha0⟩ := (E.pc_inv_of_reg P' h1 hl1 hx1).2.2 hxX
    have := E.reg_X P' h2 hl2 hx2 hxX hr0 (by omega) ha0
    omega
lemma reg_disjoint {σ1 σ2 : ℕ} (h1 : E.Split P' σ1) (h2 : E.Split P' σ2)
    (hl1 : σ1 < E.Q.length - 1) (hl2 : σ2 < E.Q.length - 1) (hne : σ1 ≠ σ2) {x : V}
    (hx1 : x ∈ E.Reg P' σ1) (hx2 : x ∈ E.Reg P' σ2) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact E.pc_reg_disjoint_lt P' h1 h2 hl1 hl2 h hx1 hx2
  · exact E.pc_reg_disjoint_lt P' h2 h1 hl2 hl1 h hx2 hx1
lemma pc_reg_not_adj_ω {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : ¬ E.D.Γ.adj x E.D.ω := by
  intro h
  obtain ⟨i, rfl⟩ := E.adj_ω_iff.1 (E.D.Γ.adj_symm h)
  apply E.reg_not_bd P' hx
  have hi := i.isLt
  rcases (show (i : ℕ) < m ∨ (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with h1 | h1 | h1
  · have e : i = Fin.castLE (by omega) (⟨i, h1⟩ : Fin m) := Fin.ext rfl
    rw [e]
    exact E.pc_bd_sel P' (E.t_mem_sel P' _)
  · rw [show E.D.t i = E.qi 0 by rw [E.qi_zero]; exact congrArg E.D.t (Fin.ext h1)]
    exact E.pc_bd_split P' (E.split_zero P')
  · rw [show E.D.t i = E.qi (E.Q.length - 1) by
      rw [E.qi_last]; exact congrArg E.D.t (Fin.ext h1)]
    exact E.pc_bd_split P' (E.split_last P')
lemma pc_reg_adj_qi {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x : V}
    (hx : x ∈ E.Reg P' σ) {j : ℕ} (hj : j < E.Q.length) (h : E.D.Γ.adj x (E.qi j)) :
    σ ≤ j ∧ j ≤ E.nextSplit P' σ := by
  rcases E.vert_cases (E.mem_reg_verts P' hx) with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') (E.reg_not_bd P' hx)
  · obtain ⟨j1, h1, h2, rfl⟩ := E.reg_Q P' hσ hlt hx hxQ
    exact E.pc_chord P' hσ hlt ⟨h1, h2⟩ hj h
  · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hx hxL
    exact E.attEdge_of_groupPiece P' hσ hlt hgp ⟨hj, hxL, E.D.Γ.adj_symm h⟩
      (E.sameGroup_refl P' hxL)
  · exact E.reg_X P' hσ hlt hx hxX (E.D.Γ.reachIn_refl _ x) hj (E.D.Γ.adj_symm h)
lemma reg_closed {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {x y : V}
    (hx : x ∈ E.Reg P' σ) (h : E.D.Γ.adj x y) :
    y ∈ E.Reg P' σ ∨ y = E.qi σ ∨ y = E.qi (E.nextSplit P' σ) ∨ y ∈ E.Anc P' σ := by
  by_cases hy : E.Bd P' y
  swap
  · exact Or.inl (E.reg_step P' hx h hy)
  obtain ⟨-, -, hmin⟩ := E.nextSplit_spec P' hlt
  rcases hy with hyS | ⟨j, hj, rfl⟩
  · rcases (E.pc_mem_S P').1 hyS with rfl | hysel
    · exact absurd h (E.pc_reg_not_adj_ω P' hx)
    · exact Or.inr (Or.inr (Or.inr ((E.pc_mem_anc P').2 ⟨hysel, x, hx, h⟩)))
  · have hb := E.pc_reg_adj_qi P' hσ hlt hx hj.1 h
    rcases (show j = σ ∨ j = E.nextSplit P' σ ∨ (σ < j ∧ j < E.nextSplit P' σ) by omega)
      with e | e | hin
    · exact Or.inr (Or.inl (by rw [e]))
    · exact Or.inr (Or.inr (Or.inl (by rw [e])))
    · exact absurd hj (hmin j hin.1 hin.2)
lemma anc_groupPiece {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {p : V}
    (hp : p ∈ E.Anc P' σ) :
    ∃ k w, E.AttEdge k w ∧ E.GroupPiece P' σ w ∧ p ∈ E.anchors P' w := by
  obtain ⟨hp, x, hx, hxp⟩ := (E.pc_mem_anc P').1 hp
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hpL : p ∈ E.Lset := E.sel_sub_Lset P' hp
  rcases E.vert_cases (E.mem_reg_verts P' hx) with rfl | hxQ | hxL | hxX
  · exact absurd (E.pc_bd_ω P') (E.reg_not_bd P' hx)
  · obtain ⟨j, hj1, hj2, rfl⟩ := E.reg_Q P' hσ hlt hx hxQ
    have ha : E.AttEdge j p := ⟨by omega, hpL, hxp⟩
    refine ⟨j, p, ha, E.groupPiece_of_interior P' hσ hlt ⟨hj1, hj2⟩ ha, ?_⟩
    rw [E.anchors_of_sel P' hp]
    exact Finset.mem_singleton_self _
  · obtain ⟨hxs, hgp, k, y, hk, hyO⟩ := E.reg_L P' hσ hlt hx hxL
    refine ⟨k, y, hk, E.pc_groupPiece_congr P' hgp (E.sameGroup_of_OComp P' hxL hxs hyO), ?_⟩
    rw [E.anchors_eq_of_mem P' hyO, E.mem_anchors P' hxL hxs]
    exact ⟨hp, x, E.self_mem_OComp P' hxL hxs, hxp⟩
  · rcases E.IsX_adj hxX hxp with h | h
    · exact absurd hpL h.2.2.2
    · exact absurd h (E.Lset_not_Q hpL)
lemma pc_anc_sub {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {w0 : V}
    (g0 : E.GroupPiece P' σ w0) : E.Anc P' σ ⊆ E.anchors P' w0 := by
  intro p hp
  obtain ⟨k, w, -, g, hpw⟩ := E.anc_groupPiece P' hσ hlt hp
  rw [E.sameGroup_anchors P' (E.groupPiece_unique P' hσ hlt g0 g)]
  exact hpw
lemma anc_card (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) : (E.Anc P' σ).card ≤ 2 := by
  rcases (E.Anc P' σ).eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · rw [h]
    simp
  obtain ⟨k0, w0, a0, g0, -⟩ := E.anc_groupPiece P' hσ hlt hp0
  exact (Finset.card_le_card (E.pc_anc_sub P' hσ hlt g0)).trans (E.anchors_card_le_two P' hC a0)
lemma anc_two_not_keep {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    (h : (E.Anc P' σ).card = 2) {k0 : ℕ} (hk : σ < k0 ∧ k0 < E.nextSplit P' σ) :
    ¬ E.KeepOK P' k0 := by
  obtain ⟨p0, hp0⟩ : (E.Anc P' σ).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨k1, w0, a0, g0, -⟩ := E.anc_groupPiece P' hσ hlt hp0
  have hcard : 2 ≤ (E.anchors P' w0).card := by
    have := Finset.card_le_card (E.pc_anc_sub P' hσ hlt g0)
    omega
  intro hK
  exact hK k1 w0 a0 ((E.twoAnchor_iff P' a0.2.1).2 hcard)
    (E.strictIn_of_groupPiece P' hσ hlt g0 hk)
lemma pc_memT {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {k : ℕ} (h1 : σ ≤ k)
    (h2 : k ≤ E.nextSplit P' σ) :
    E.qi k ∈ E.Reg P' σ ∨ E.qi k = E.qi σ ∨ E.qi k = E.qi (E.nextSplit P' σ) := by
  rcases (show k = σ ∨ k = E.nextSplit P' σ ∨ (σ < k ∧ k < E.nextSplit P' σ) by omega)
    with e | e | h
  · exact Or.inr (Or.inl (by rw [e]))
  · exact Or.inr (Or.inr (by rw [e]))
  · exact Or.inl (E.Q_reg P' hσ hlt h)
lemma pc_walk {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    ∀ d k, k + d = E.nextSplit P' σ → σ ≤ k →
      E.D.Γ.ReachIn {y | y ∈ E.Reg P' σ ∨ y = E.qi σ ∨ y = E.qi (E.nextSplit P' σ)}
        (E.qi k) (E.qi (E.nextSplit P' σ)) := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  intro d
  induction d with
  | zero =>
    intro k e _
    rw [Nat.add_zero] at e
    rw [e]
    exact E.D.Γ.reachIn_refl _ _
  | succ d ih =>
    intro k e hk
    exact E.D.Γ.reachIn_trans
      (E.D.Γ.reachIn_of_adj (E.qi_adj (by omega)) (E.pc_memT P' hσ hlt hk (by omega))
        (E.pc_memT P' hσ hlt (by omega) (by omega)))
      (ih (k + 1) (by omega) (by omega))
lemma pc_exposed (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) {r : V} (hr : r ∈ E.Anc P' σ) :
    ∃ l, E.D.Γ.IsPathFT l E.D.ω r ∧
      ∀ x ∈ l, x ≠ r → x ∉ E.Reg P' σ ∧ x ∉ E.Anc P' σ ∧ x ∉ E.Q := by
  have hrsel : r ∈ P'.sel := ((E.pc_mem_anc P').1 hr).1
  obtain ⟨r', hrr', hr'⟩ : ∃ r', r ≠ r' ∧ ∀ x ∈ E.Anc P' σ, x ≠ r → x = r' := by
    by_cases hex : ∃ r' ∈ E.Anc P' σ, r' ≠ r
    · obtain ⟨r', hr'A, hr'r⟩ := hex
      refine ⟨r', Ne.symm hr'r, fun x hx hxr => ?_⟩
      by_contra hxr'
      have hsub : ({r, r', x} : Finset V) ⊆ E.Anc P' σ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with e | e | e <;> rw [e] <;> assumption
      have h3 : ({r, r', x} : Finset V).card = 3 :=
        Finset.card_eq_three.2 ⟨r, r', x, Ne.symm hr'r, Ne.symm hxr, Ne.symm hxr', rfl⟩
      have := Finset.card_le_card hsub
      have := E.anc_card P' hC hσ hlt
      omega
    · push_neg at hex
      exact ⟨E.D.ω, fun e => E.ω_not_mem_sel P' (e ▸ hrsel),
        fun x hx hxr => absurd (hex x hx) hxr⟩
  obtain ⟨i, l, hl, hlsel, hr'l⟩ := E.exists_route P' hrsel r' hrr'
  refine ⟨E.D.ω :: l.reverse,
    hl.reverse.cons (E.D.t_adj _)
      (fun h => E.ω_not_mem_sel P' (hlsel _ (List.mem_reverse.1 h))), ?_⟩
  intro x hx hxr
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨fun h => E.reg_not_bd P' h (E.pc_bd_ω P'),
      fun h => E.ω_not_mem_sel P' ((E.pc_mem_anc P').1 h).1, E.hQω⟩
  · have hxs := hlsel x (List.mem_reverse.1 hx)
    refine ⟨fun h => E.reg_not_bd P' h (E.pc_bd_sel P' hxs), fun h => ?_,
      fun h => E.Lset_not_Q (E.sel_sub_Lset P' hxs) h⟩
    have e := hr' x h hxr
    subst e
    exact hr'l (List.mem_reverse.1 hx)
lemma setup (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) :
    E.LocalSetup σ (E.nextSplit P' σ) (E.Reg P' σ) (E.Anc P' σ) := by
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  exact
  { lt := hσ'
    lt_len := hs'.1
    R_verts := fun x hx => E.mem_reg_verts P' hx
    ω_R := fun h => E.reg_not_bd P' h (E.pc_bd_ω P')
    R_Q := fun x hx hxQ => E.reg_Q P' hσ hlt hx hxQ
    Q_R := fun j h1 h2 => E.Q_reg P' hσ hlt ⟨h1, h2⟩
    ends_R := ⟨fun h => E.reg_not_bd P' h (E.pc_bd_split P' hσ),
      fun h => E.reg_not_bd P' h (E.pc_bd_split P' hs')⟩
    A_disj := fun x hx => by
      have hxs := ((E.pc_mem_anc P').1 hx).1
      exact ⟨fun h => E.reg_not_bd P' h (E.pc_bd_sel P' hxs),
        E.Lset_not_Q (E.sel_sub_Lset P' hxs), fun e => E.ω_not_mem_sel P' (e ▸ hxs)⟩
    A_card := E.anc_card P' hC hσ hlt
    A_adj := fun r hr => ((E.pc_mem_anc P').1 hr).2
    closed := fun x hx y h => E.reg_closed P' hσ hlt hx h
    conn := by
      intro x hx
      obtain ⟨s, hs, hsR, hr⟩ := E.pc_reach_reg P' hlt hx
      refine E.D.Γ.reachIn_trans
        (E.D.Γ.reachIn_symm (E.D.Γ.reachIn_mono (fun y hy => Or.inl hy) hr)) ?_
      rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨-, ⟨k, hk⟩, hgp⟩
      · exact E.pc_walk P' hσ hlt (E.nextSplit P' σ - j) j (by omega) hj1.le
      · obtain ⟨hb1, hb2⟩ :=
          E.attEdge_of_groupPiece P' hσ hlt hgp hk (E.sameGroup_refl P' hk.2.1)
        exact E.D.Γ.reachIn_trans
          (E.D.Γ.reachIn_of_adj (E.D.Γ.adj_symm hk.2.2) (Or.inl hsR)
            (E.pc_memT P' hσ hlt hb1 hb2))
          (E.pc_walk P' hσ hlt (E.nextSplit P' σ - k) k (by omega) hb1)
    exposed := fun r hr => E.pc_exposed P' hC hσ hlt hr }
lemma Q_mem_some_reg {j : ℕ} (hj : j < E.Q.length) (hns : ¬ E.Split P' j) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.qi j ∈ E.Reg P' σ := by
  obtain ⟨σ, hσs, hσle, hgr⟩ : ∃ σ, E.Split P' σ ∧ σ ≤ j ∧
      ∀ k, σ < k → k ≤ j → ¬ E.Split P' k :=
    ⟨Nat.findGreatest (E.Split P') j, Nat.findGreatest_spec (Nat.zero_le j) (E.split_zero P'),
      Nat.findGreatest_le j, fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  have hσj : σ < j := lt_of_le_of_ne hσle (fun e => hns (by rw [← e]; exact hσs))
  have hjL : j ≠ E.Q.length - 1 := fun e => hns (by rw [e]; exact E.split_last P')
  have hlt : σ < E.Q.length - 1 := by omega
  obtain ⟨hσ', hs', -⟩ := E.nextSplit_spec P' hlt
  have hj' : j < E.nextSplit P' σ := by
    by_contra hc
    push_neg at hc
    exact hgr _ hσ' hc hs'
  exact ⟨σ, hσs, hlt, E.Q_reg P' hσs hlt ⟨hσj, hj'⟩⟩
lemma attEnd_mem_some_reg {k1 k2 : ℕ} {w1 w2 : V} (h1 : E.AttEdge k1 w1) (h2 : E.AttEdge k2 w2)
    (hg : E.SameGroup P' w1 w2) (hk : k1 < k2) (hw : w1 ∉ P'.sel) :
    ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ w1 ∈ E.Reg P' σ := by
  obtain ⟨σ, hσ, hlt, hgp⟩ := E.exists_groupPiece P' h1 h2 hg hk
  exact ⟨σ, hσ, hlt, E.pc_seed_reg P' hlt (Or.inr ⟨hw, ⟨k1, h1⟩, hgp⟩)⟩
lemma reg_reach {σ : ℕ} {x y : V} (hx : x ∈ E.Reg P' σ)
    (h : E.D.Γ.ReachIn {z | ¬ E.Bd P' z} x y) : y ∈ E.Reg P' σ := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact E.reg_step P' ih hab.1 hab.2.2
lemma reg_late {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hge : s1 ≤ σ) (hng : ¬ E.GroupPiece P' σ w1) {x : V}
    (hx : x ∈ E.Reg P' σ) :
    ∃ z, ((∃ j, s1 < j ∧ j < E.Q.length ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z)) ∧
      E.D.Γ.ReachIn {y | (∀ j ≤ s1, y ≠ E.qi j) ∧ y ∉ P'.sel ∧ y ≠ E.D.ω ∧
        ¬ E.SameGroup P' w1 y} z x := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  have hs1 := hf.1.1
  obtain ⟨s, hs, -, hr⟩ := E.pc_reach_reg P' hlt hx
  refine ⟨s, ?_, E.D.Γ.reachIn_mono ?_ hr⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
    · exact Or.inl ⟨j, by omega, by omega, rfl⟩
    · exact Or.inr ⟨k, hk, hsel,
        fun hg => hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))⟩
  · intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    refine ⟨fun j hj e => ?_, fun h => E.reg_not_bd P' hy (E.pc_bd_sel P' h),
      fun e => E.reg_not_bd P' hy (by rw [e]; exact E.pc_bd_ω P'), fun hg => ?_⟩
    · obtain ⟨j', hj'1, hj'2, e'⟩ := E.reg_Q P' hσ hlt hy (by rw [e]; exact E.qi_mem (by omega))
      have := E.qi_inj (by omega) (by omega) (e'.trans e)
      omega
    · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hy (E.sameGroup_mem_Lset P' hg).2
      exact hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))
lemma reg_early {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hle : E.nextSplit P' σ ≤ t1) (hng : ¬ E.GroupPiece P' σ w1)
    {x : V} (hx : x ∈ E.Reg P' σ) :
    ∃ z, ((∃ j, j < t1 ∧ E.qi j = z) ∨
      (∃ k, E.AttEdge k z ∧ z ∉ P'.sel ∧ ¬ E.SameGroup P' w1 z)) ∧
      E.D.Γ.ReachIn {y | (∀ j, t1 ≤ j → j < E.Q.length → y ≠ E.qi j) ∧ y ∉ P'.sel ∧
        y ≠ E.D.ω ∧ ¬ E.SameGroup P' w1 y} z x := by
  obtain ⟨-, hs', -⟩ := E.nextSplit_spec P' hlt
  have hσ'L := hs'.1
  obtain ⟨s, hs, -, hr⟩ := E.pc_reach_reg P' hlt hx
  refine ⟨s, ?_, E.D.Γ.reachIn_mono ?_ hr⟩
  · rcases hs with ⟨j, hj1, hj2, rfl⟩ | ⟨hsel, ⟨k, hk⟩, hgp⟩
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨k, hk, hsel,
        fun hg => hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))⟩
  · intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    refine ⟨fun j hj hjL e => ?_, fun h => E.reg_not_bd P' hy (E.pc_bd_sel P' h),
      fun e => E.reg_not_bd P' hy (by rw [e]; exact E.pc_bd_ω P'), fun hg => ?_⟩
    · obtain ⟨j', hj'1, hj'2, e'⟩ := E.reg_Q P' hσ hlt hy (by rw [e]; exact E.qi_mem hjL)
      have := E.qi_inj (by omega) hjL (e'.trans e)
      omega
    · obtain ⟨-, hgp, -⟩ := E.reg_L P' hσ hlt hy (E.sameGroup_mem_Lset P' hg).2
      exact hng (E.pc_groupPiece_congr P' hgp (E.sameGroup_symm P' hg))
lemma first_le_of_anc {s1 : ℕ} {w1 : V} (hf : E.First 0 s1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hA : (E.Anc P' σ).Nonempty) : s1 ≤ σ := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨_, _, _, ⟨⟨k1, w1', a1, -, l1⟩, -⟩, -⟩ := E.anc_groupPiece P' hσ hlt hp
  by_contra hc
  push_neg at hc
  exact hf.2.2 k1 w1' a1 (Nat.zero_le _) (Or.inl (by omega))
lemma le_last_of_anc {t1 : ℕ} {w1 : V} (hl : E.Last t1 w1) {σ : ℕ} (hσ : E.Split P' σ)
    (hlt : σ < E.Q.length - 1) (hA : (E.Anc P' σ).Nonempty) : E.nextSplit P' σ ≤ t1 := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨_, _, _, ⟨-, ⟨k2, w2, a2, -, l2⟩⟩, -⟩ := E.anc_groupPiece P' hσ hlt hp
  by_contra hc
  push_neg at hc
  exact hl.2 k2 w2 a2 (Or.inl (by omega))
end ExtData
end GNW
end

-- === MOD 98: GNW.DiscExtendGlue ===
section
open Classical
namespace GNW
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m) {π' : Pairing m} (P' : E.old.Linkage π')
section congr
variable {E}
lemma lcomp_congr {R : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T')) (u : V) :
    E.LComp R T u = E.LComp R T' u := by
  have hset : {x | x ∈ R ∧ x ∉ T} = {x | x ∈ R ∧ x ∉ T'} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hR x h1).2 h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((hR x h1).1 h)⟩
  ext z
  simp only [LComp, Set.mem_setOf_eq, hset]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 ((hR z h1).2 h), h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 ((hR z h1).1 h), h3⟩
lemma latt_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (u : V) :
    E.LAtt R A T u = E.LAtt R A T' u := by
  ext p
  simp only [LAtt, Finset.mem_filter, Finset.mem_union, List.mem_toFinset, lcomp_congr hR u]
  constructor
  · rintro ⟨h1, z, hz, hzp⟩
    refine ⟨?_, z, hz, hzp⟩
    rcases h1 with h1 | h1
    · left
      by_cases hpR : p ∈ R
      · exact (hR p hpR).1 h1
      · exact (hN z hz.1 p hzp hpR).1 h1
    · exact Or.inr h1
  · rintro ⟨h1, z, hz, hzp⟩
    refine ⟨?_, z, hz, hzp⟩
    rcases h1 with h1 | h1
    · left
      by_cases hpR : p ∈ R
      · exact (hR p hpR).2 h1
      · exact (hN z hz.1 p hzp hpR).2 h1
    · exact Or.inr h1
lemma latt_filter_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (u : V) :
    (E.LAtt R A T u).filter (· ∈ T) = (E.LAtt R A T' u).filter (· ∈ T') := by
  rw [latt_congr hR hN u]
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 h1
    by_cases hpR : p ∈ R
    · exact (hR p hpR).1 h2
    · exact (hN z hz.1 p hzp hpR).1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 h1
    by_cases hpR : p ∈ R
    · exact (hR p hpR).2 h2
    · exact (hN z hz.1 p hzp hpR).2 h2
lemma lgood_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) (h : E.LGood R A T) :
    E.LGood R A T' := by
  intro u hu huT
  have huT' : u ∉ T := fun h' => huT ((hR u hu).1 h')
  obtain ⟨h1, h2⟩ := h u hu huT'
  refine ⟨by rw [← latt_congr hR hN u]; exact h1, fun hz => ?_⟩
  rw [← latt_filter_congr hR hN u]
  exact h2 (by rw [lcomp_congr hR u]; exact hz)
lemma lseg_congr {R A : Finset V} {T T' : List V} (hR : ∀ x ∈ R, (x ∈ T ↔ x ∈ T'))
    (hN : ∀ z ∈ R, ∀ p, E.D.Γ.adj z p → p ∉ R → (p ∈ T ↔ p ∈ T')) {i : Fin (m + 2)}
    (h : E.LSeg R A T i) : E.LSeg R A T' i := by
  intro u hu huT hz
  have huT' : u ∉ T := fun h' => huT ((hR u hu).1 h')
  rw [← latt_congr hR hN u]
  exact h u hu huT' (by rw [lcomp_congr hR u]; exact hz)
end congr
lemma exists_first {k0 : ℕ} (h : ∃ k w, E.AttEdge k w ∧ k0 ≤ k) : ∃ k w, E.First k0 k w := by
  classical
  set S : Finset (ℕ × V) := ((Finset.range E.Q.length) ×ˢ E.Lset).filter
    (fun p => E.AttEdge p.1 p.2 ∧ k0 ≤ p.1) with hS
  obtain ⟨k, w, hkw, hk0⟩ := h
  have hne : S.Nonempty := ⟨(k, w), by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hkw.1, hkw.2.1⟩, hkw, hk0⟩⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun p => toLex (p.1, E.aIdx p.1 p.2)) hne
  simp only [hS, Finset.mem_filter] at hp
  refine ⟨p.1, p.2, hp.2.1, hp.2.2, fun k' w' h' hk' hlt => ?_⟩
  have hmem : (k', w') ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h'.1, h'.2.1⟩, h', hk'⟩
  have := hmin _ hmem
  rcases hlt with hlt | ⟨heq, hlt⟩
  · exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)))
  · subst heq
    exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩)))
lemma exists_last (h : ∃ k w, E.AttEdge k w) : ∃ k w, E.Last k w := by
  classical
  set S : Finset (ℕ × V) := ((Finset.range E.Q.length) ×ˢ E.Lset).filter
    (fun p => E.AttEdge p.1 p.2) with hS
  obtain ⟨k, w, hkw⟩ := h
  have hne : S.Nonempty := ⟨(k, w), by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hkw.1, hkw.2.1⟩, hkw⟩⟩
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun p => toLex (p.1, E.aIdx p.1 p.2)) hne
  simp only [hS, Finset.mem_filter] at hp
  refine ⟨p.1, p.2, hp.2, fun k' w' h' hlt => ?_⟩
  have hmem : (k', w') ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h'.1, h'.2.1⟩, h'⟩
  have := hmax _ hmem
  rcases hlt with hlt | ⟨heq, hlt⟩
  · exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)))
  · subst heq
    exact absurd this (not_le.2 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hlt⟩)))
theorem keepOK_of_first' (k0 : ℕ) (h : ∀ k w, E.First k0 k w → ¬ E.TwoAnchor P' w) :
    E.KeepOK P' k0 := by
  intro k w hkw htw hsi
  obtain ⟨⟨k1, w1, h1, hg1, hk1⟩, ⟨k2, w2, h2, hg2, hk2⟩⟩ := hsi
  obtain ⟨kf, wf, hf⟩ := E.exists_first (k0 := k0) ⟨k2, w2, h2, hk2.le⟩
  have hl : E.AttLe k1 w1 kf wf := Or.inl (Or.inl (by have := hf.2.1; omega))
  have hr : E.AttLe kf wf k2 w2 := by
    rcases E.attLt_trichotomy hf.1 h2 with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h' (hf.2.2 k2 w2 h2 hk2.le)
  have hg12 : E.SameGroup P' w1 w2 :=
    E.sameGroup_trans P' (E.sameGroup_symm P' hg1) hg2
  have hgf := E.contiguous P' h1 h2 hg12 hf.1 hl hr
  have hwf : E.SameGroup P' w wf := E.sameGroup_trans P' hg1 hgf
  apply h kf wf hf
  have hw : w ∈ E.Lset := hkw.2.1
  have hwfL : wf ∈ E.Lset := hf.1.2.1
  rw [E.twoAnchor_iff P' hwfL, ← E.sameGroup_anchors P' hwf, ← E.twoAnchor_iff P' hw]
  exact htw
public structure Hyp where
  hT : P'.IsTutte
  hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩
  keep : Option ℕ
  hkeep : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0
  wantS : Prop
  wantE : Prop
  hS : wantS → E.StartOK P'
  hE : wantE → E.EndOK P'
  hcS : wantS → ∀ k0 ∈ keep, ∀ k w, E.First 0 k w → ¬ E.StrictIn P' w k0
  hcE : wantE → ∀ k0 ∈ keep, ∀ k w, E.Last k w → ¬ E.StrictIn P' w k0
  hcSE : wantS → wantE → ∀ k w k' w', E.First 0 k w → E.Last k' w' → ¬ E.SameGroup P' w w'
variable {E P'}
public def PieceOK (H : E.Hyp P') (σ : ℕ) (T : List V) : Prop :=
  E.D.Γ.IsPathFT T (E.qi σ) (E.qi (E.nextSplit P' σ)) ∧
  (∀ x ∈ T, x ∈ E.Reg P' σ ∨ x = E.qi σ ∨ x = E.qi (E.nextSplit P' σ)) ∧
  (∀ k0 ∈ H.keep, σ < k0 → k0 < E.nextSplit P' σ → E.qi k0 ∈ T) ∧
  E.LGood (E.Reg P' σ) (E.Anc P' σ) T ∧
  (H.wantS → (E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) →
    E.LSeg (E.Reg P' σ) (E.Anc P' σ) T ⟨m - 1, by have := E.hm; omega⟩) ∧
  (H.wantE → (E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) →
    E.LSeg (E.Reg P' σ) (E.Anc P' σ) T ⟨m + 1, by omega⟩)
lemma anc_sub_anchors {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) {w : V}
    (hw : E.GroupPiece P' σ w) : E.Anc P' σ ⊆ E.anchors P' w := by
  intro p hp
  obtain ⟨k, w', hkw', hg', hp'⟩ := E.anc_groupPiece P' hσ hlt hp
  rw [E.sameGroup_anchors P' (E.groupPiece_unique P' hσ hlt hw hg')]
  exact hp'
lemma piece_exists (H : E.Hyp P') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    ∃ T, PieceOK H σ T := by
  have S := E.setup P' H.hC hσ hlt
  have hcard := E.anc_card P' H.hC hσ hlt
  by_cases c1 : H.wantS ∧ (∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) ∧
      (E.Anc P' σ).card = 1
  · obtain ⟨hwS, ⟨s1, w1, hf, hg⟩, h1⟩ := c1
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
    rw [hr] at S
    obtain ⟨T, hT, hTm, hTg, hTs⟩ := E.local_start S
    refine ⟨T, hT, hTm, ?_, by rw [hr]; exact hTg, fun _ _ => by rw [hr]; exact hTs, ?_⟩
    · intro k0 hk0 h1' h2'
      exact absurd (E.strictIn_of_groupPiece P' hσ hlt hg ⟨h1', h2'⟩) (H.hcS hwS k0 hk0 s1 w1 hf)
    · intro hwE hc
      exfalso
      rcases hc with hc | ⟨t1, w2, hl, hg2⟩
      · rw [hc] at h1; simp at h1
      · exact H.hcSE hwS hwE s1 w1 t1 w2 hf hl (E.groupPiece_unique P' hσ hlt hg hg2)
  by_cases c2 : H.wantE ∧ (∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) ∧
      (E.Anc P' σ).card = 1
  · obtain ⟨hwE, ⟨t1, w1, hl, hg⟩, h1⟩ := c2
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
    rw [hr] at S
    obtain ⟨T, hT, hTm, hTg, hTs⟩ := E.local_end S
    refine ⟨T, hT, hTm, ?_, by rw [hr]; exact hTg, ?_, fun _ _ => by rw [hr]; exact hTs⟩
    · intro k0 hk0 h1' h2'
      exact absurd (E.strictIn_of_groupPiece P' hσ hlt hg ⟨h1', h2'⟩) (H.hcE hwE k0 hk0 t1 w1 hl)
    · intro hwS hc
      exfalso
      rcases hc with hc | hc
      · rw [hc] at h1; simp at h1
      · exact c1 ⟨hwS, hc, h1⟩
  set kp : Option ℕ := if ∃ k0 ∈ H.keep, σ < k0 ∧ k0 < E.nextSplit P' σ then H.keep else none
    with hkp
  have hkp' : ∀ k ∈ kp, σ < k ∧ k < E.nextSplit P' σ ∧ (E.Anc P' σ).card ≤ 1 := by
    intro k hk
    rw [hkp] at hk
    split_ifs at hk with hc
    · obtain ⟨k0, hk0, hb⟩ := hc
      have hkk : k = k0 := by
        rw [hk] at hk0; exact (Option.some_injective _ hk0).symm ▸ rfl
      subst hkk
      refine ⟨hb.1, hb.2, ?_⟩
      by_contra h2
      exact E.anc_two_not_keep P' hσ hlt (by omega) hb (H.hkeep k hk0).2
    · simp at hk
  obtain ⟨T, hT, hTm, hTk, hTg, hTs⟩ := E.local_main S kp hkp'
  refine ⟨T, hT, hTm, ?_, hTg, ?_, ?_⟩
  · intro k0 hk0 h1 h2
    apply hTk k0
    rw [hkp, if_pos ⟨k0, hk0, h1, h2⟩]
    exact hk0
  · intro hwS hc
    rcases hc with hc | ⟨s1, w1, hf, hg⟩
    · exact (hTs hc).1
    · by_cases h0 : E.Anc P' σ = ∅
      · exact (hTs h0).1
      exfalso
      have hpos : 0 < (E.Anc P' σ).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      rcases (show (E.Anc P' σ).card = 1 ∨ (E.Anc P' σ).card = 2 by omega) with h1 | h2
      · exact c1 ⟨hwS, ⟨s1, w1, hf, hg⟩, h1⟩
      · have hsub := anc_sub_anchors hσ hlt hg
        have h2' : 2 ≤ (E.anchors P' w1).card := h2 ▸ Finset.card_le_card hsub
        exact (H.hS hwS).2 s1 w1 hf ((E.twoAnchor_iff P' hf.1.2.1).2 h2')
  · intro hwE hc
    rcases hc with hc | ⟨t1, w1, hl, hg⟩
    · exact (hTs hc).2
    · by_cases h0 : E.Anc P' σ = ∅
      · exact (hTs h0).2
      exfalso
      have hpos : 0 < (E.Anc P' σ).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      rcases (show (E.Anc P' σ).card = 1 ∨ (E.Anc P' σ).card = 2 by omega) with h1 | h2
      · exact c2 ⟨hwE, ⟨t1, w1, hl, hg⟩, h1⟩
      · have hsub := anc_sub_anchors hσ hlt hg
        have h2' : 2 ≤ (E.anchors P' w1).card := h2 ▸ Finset.card_le_card hsub
        exact (H.hE hwE).2 t1 w1 hl ((E.twoAnchor_iff P' hl.1.2.1).2 h2')
public def Built (H : E.Hyp P') (p : ℕ) (R : List V) : Prop :=
  E.D.Γ.IsPathFT R (E.qi p) (E.qi (E.Q.length - 1)) ∧
  (∀ x ∈ R, (∃ j, p ≤ j ∧ E.Split P' j ∧ x = E.qi j) ∨
    (∃ σ, p ≤ σ ∧ E.Split P' σ ∧ σ < E.Q.length - 1 ∧ x ∈ E.Reg P' σ)) ∧
  (∀ j, p ≤ j → E.Split P' j → E.qi j ∈ R) ∧
  (∀ σ, p ≤ σ → E.Split P' σ → σ < E.Q.length - 1 →
    ∃ T, PieceOK H σ T ∧ ∀ x ∈ E.Reg P' σ, (x ∈ T ↔ x ∈ R))
lemma bd_qi {j : ℕ} (hj : E.Split P' j) : E.Bd P' (E.qi j) := Or.inr ⟨j, hj, rfl⟩
lemma mem_tail_of_head {l : List V} {a x : V} (hh : l.head? = some a) (hx : x ∈ l) (hne : x ≠ a) :
    x ∈ l.tail := by
  cases l with
  | nil => simp at hx
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.1 hx with h | h
    · exact absurd h hne
    · exact h
lemma build (H : E.Hyp P') :
    ∀ d p, E.Q.length - 1 - p = d → E.Split P' p → ∃ R, Built H p R := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hd hp
  have hpl : p < E.Q.length := hp.1
  by_cases hpe : p = E.Q.length - 1
  · subst hpe
    refine ⟨[E.qi (E.Q.length - 1)], E.D.Γ.isPathFT_singleton (E.qi_verts (by omega)), ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact Or.inl ⟨_, le_rfl, E.split_last P', hx⟩
    · intro j hj hjs
      have := hjs.1
      have hje : j = E.Q.length - 1 := by omega
      subst hje; simp
    · intro σ hσ _ hσl
      omega
  have hplt : p < E.Q.length - 1 := by omega
  obtain ⟨hpp', hsp', hbetween⟩ := E.nextSplit_spec P' hplt
  set p' := E.nextSplit P' p with hp'
  have hp'l : p' < E.Q.length := hsp'.1
  obtain ⟨R', hR'p, hR'm, hR's, hR'c⟩ := ih (E.Q.length - 1 - p') (by omega) p' rfl hsp'
  obtain ⟨T, hT⟩ := piece_exists H hp hplt
  have hT0 := hT
  obtain ⟨hTp, hTm, -, -, -, -⟩ := hT0
  have hTR' : ∀ z, z ∈ T → z ∈ R' → z = E.qi p' := by
    intro z hzT hzR
    rcases hTm z hzT with hz | hz | hz
    · exfalso
      rcases hR'm z hzR with ⟨j, -, hj, rfl⟩ | ⟨σ, hσ, hσs, hσl, hzσ⟩
      · exact E.reg_not_bd P' hz (bd_qi hj)
      · exact E.reg_disjoint P' hp hσs hplt hσl (by omega) hz hzσ
    · exfalso
      subst hz
      rcases hR'm _ hzR with ⟨j, hj1, hj, hj2⟩ | ⟨σ, hσ, hσs, hσl, hzσ⟩
      · have := E.qi_inj hpl hj.1 hj2
        omega
      · exact E.reg_not_bd P' hzσ (bd_qi hp)
    · exact hz
  have hR'head : R'.head? = some (E.qi p') := hR'p.2.1
  have hmemR : ∀ x, x ∈ T ++ R'.tail ↔ x ∈ T ∨ x ∈ R'.tail := fun x => List.mem_append
  refine ⟨T ++ R'.tail, E.D.Γ.isPathFT_append hTp hR'p hTR', ?_, ?_, ?_⟩
  · intro x hx
    rcases (hmemR x).1 hx with hx | hx
    · rcases hTm x hx with h | h | h
      · exact Or.inr ⟨p, le_rfl, hp, hplt, h⟩
      · exact Or.inl ⟨p, le_rfl, hp, h⟩
      · exact Or.inl ⟨p', hpp'.le, hsp', h⟩
    · rcases hR'm x (List.mem_of_mem_tail hx) with ⟨j, hj1, hj2, hj3⟩ | ⟨σ, hσ1, hσ2, hσ3, hσ4⟩
      · exact Or.inl ⟨j, by omega, hj2, hj3⟩
      · exact Or.inr ⟨σ, by omega, hσ2, hσ3, hσ4⟩
  · intro j hj hjs
    rcases Nat.eq_or_lt_of_le hj with hj | hj
    · subst hj
      exact (hmemR _).2 (Or.inl hTp.first_mem)
    · have hpj : p' ≤ j := E.nextSplit_le P' hj hjs
      rcases Nat.eq_or_lt_of_le hpj with hpj | hpj
      · rw [← hpj]
        exact (hmemR _).2 (Or.inl hTp.last_mem)
      · refine (hmemR _).2 (Or.inr (mem_tail_of_head hR'head (hR's j hpj.le hjs) ?_))
        intro h
        have := E.qi_inj hjs.1 hp'l h
        omega
  · intro σ hσ hσs hσl
    rcases Nat.eq_or_lt_of_le hσ with hσ | hσ
    · subst hσ
      refine ⟨T, hT, fun x hx => ⟨fun h => (hmemR x).2 (Or.inl h), fun h => ?_⟩⟩
      rcases (hmemR x).1 h with h | h
      · exact h
      · exfalso
        rcases hR'm x (List.mem_of_mem_tail h) with ⟨j, -, hj, rfl⟩ | ⟨σ', hσ', hσs', hσl', hxσ'⟩
        · exact E.reg_not_bd P' hx (bd_qi hj)
        · exact E.reg_disjoint P' hσs hσs' hσl hσl' (by omega) hx hxσ'
    · have hpσ : p' ≤ σ := E.nextSplit_le P' hσ hσs
      obtain ⟨T', hT', hT'R⟩ := hR'c σ hpσ hσs hσl
      refine ⟨T', hT', fun x hx => ?_⟩
      rw [hT'R x hx]
      constructor
      · intro h
        refine (hmemR x).2 (Or.inr (mem_tail_of_head hR'head h ?_))
        rintro rfl
        exact E.reg_not_bd P' hx (bd_qi hsp')
      · intro h
        rcases (hmemR x).1 h with h | h
        · exfalso
          rcases hTm x h with h' | h' | h'
          · exact E.reg_disjoint P' hp hσs hplt hσl (by omega) h' hx
          · subst h'; exact E.reg_not_bd P' hx (bd_qi hp)
          · subst h'; exact E.reg_not_bd P' hx (bd_qi hsp')
        · exact List.mem_of_mem_tail h
variable (P')
public def newPath (Q' : List V) (i : Fin (m + 2)) : List V :=
  if h : (i : ℕ) < m then P'.path ⟨i, h⟩ else if (i : ℕ) = m then Q' else Q'.reverse
lemma newPath_lt (Q' : List V) (i : Fin m) :
    newPath (E := E) P' Q' (Fin.castLE (by omega) i) = P'.path i := by
  simp [newPath, i.isLt]
lemma newPath_m (Q' : List V) : newPath (E := E) P' Q' ⟨m, by omega⟩ = Q' := by
  simp [newPath]
lemma newPath_m1 (Q' : List V) : newPath (E := E) P' Q' ⟨m + 1, by omega⟩ = Q'.reverse := by
  simp [newPath]
lemma mem_path_sel {i : Fin m} {x : V} (hx : x ∈ P'.path i) : x ∈ P'.sel :=
  (E.mem_sel P').2 ⟨i, hx⟩
public def newLink (Q' : List V)
    (hQ' : E.D.Γ.IsPathFT Q' (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m + 1, by omega⟩))
    (hω : E.D.ω ∉ Q') (hsel : ∀ x ∈ Q', x ∉ P'.sel) : E.D.Linkage π'.extendLast where
  path := newPath (E := E) P' Q'
  isPath i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt, Pairing.extendLast_lt]
      exact E.path_isPathFT P' ⟨i, h⟩
    · by_cases h' : i = m
      · subst h'
        rw [newPath_m, Pairing.extendLast_m]
        exact hQ'
      · have e : i = m + 1 := by omega
        subst e
        rw [newPath_m1, Pairing.extendLast_m1]
        exact hQ'.reverse
  symm i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, Pairing.extendLast_lt, newPath_lt, newPath_lt]
      exact P'.symm _
    · by_cases h' : i = m
      · subst h'
        rw [Pairing.extendLast_m, newPath_m, newPath_m1]
      · have e : i = m + 1 := by omega
        subst e
        rw [Pairing.extendLast_m1, newPath_m, newPath_m1, List.reverse_reverse]
  avoid i := by
    obtain ⟨i, hi⟩ := i
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt]
      exact P'.avoid _
    · by_cases h' : i = m
      · subst h'; rw [newPath_m]; exact hω
      · have e : i = m + 1 := by omega
        subst e; rw [newPath_m1]; simpa using hω
  disj i j h1 h2 := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    have hdisjQ : ∀ (a : Fin m) (l : List V), (∀ x ∈ l, x ∈ Q') → List.Disjoint (P'.path a) l := by
      intro a l hl x hx1 hx2
      exact hsel x (hl x hx2) (mem_path_sel P' hx1)
    by_cases hi' : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, hi'⟩ : Fin m) := Fin.ext rfl
      by_cases hj' : j < m
      · have e2 : (⟨j, hj⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨j, hj'⟩ : Fin m) := Fin.ext rfl
        rw [e1, e2, newPath_lt, newPath_lt]
        apply P'.disj
        · intro h; apply h1; rw [e1, e2, h]
        · intro h; apply h2; rw [e1, Pairing.extendLast_lt, e2, h]
      · rw [e1, newPath_lt]
        apply hdisjQ
        intro x hx
        by_cases hjm : j = m
        · subst hjm; rw [newPath_m] at hx; exact hx
        · have e : j = m + 1 := by omega
          subst e; rw [newPath_m1] at hx; exact List.mem_reverse.1 hx
    · by_cases hj' : j < m
      · have e2 : (⟨j, hj⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨j, hj'⟩ : Fin m) := Fin.ext rfl
        rw [e2, newPath_lt]
        apply List.Disjoint.symm
        apply hdisjQ
        intro x hx
        by_cases him : i = m
        · subst him; rw [newPath_m] at hx; exact hx
        · have e : i = m + 1 := by omega
          subst e; rw [newPath_m1] at hx; exact List.mem_reverse.1 hx
      · exfalso
        have hji : j ≠ i := fun h => h1 (Fin.ext h)
        by_cases him : i = m
        · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = ⟨m, by omega⟩ := Fin.ext him
          rw [e1, Pairing.extendLast_m] at h2
          have hj2 : j ≠ m + 1 := fun h => h2 (Fin.ext h)
          omega
        · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
            Fin.ext (show i = m + 1 by omega)
          rw [e1, Pairing.extendLast_m1] at h2
          have hj2 : j ≠ m := fun h => h2 (Fin.ext h)
          omega
lemma newLink_path (Q' : List V) hQ' hω hsel (i : Fin (m + 2)) :
    (newLink (E := E) P' Q' hQ' hω hsel).path i = newPath (E := E) P' Q' i := rfl
lemma mem_newLink_sel (Q' : List V) hQ' hω hsel {x : V} :
    x ∈ (newLink (E := E) P' Q' hQ' hω hsel).sel ↔ x ∈ P'.sel ∨ x ∈ Q' := by
  simp only [PDisc.Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    newLink_path]
  constructor
  · rintro ⟨⟨i, hi⟩, hx⟩
    by_cases h : i < m
    · have e1 : (⟨i, hi⟩ : Fin (m + 2)) = Fin.castLE (by omega) (⟨i, h⟩ : Fin m) := Fin.ext rfl
      rw [e1, newPath_lt] at hx
      exact Or.inl ⟨⟨i, h⟩, hx⟩
    · by_cases h' : i = m
      · subst h'; rw [newPath_m] at hx; exact Or.inr hx
      · have e : i = m + 1 := by omega
        subst e; rw [newPath_m1] at hx; exact Or.inr (List.mem_reverse.1 hx)
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := hx
      exact ⟨Fin.castLE (by omega) i, by rw [newPath_lt]; exact hi⟩
    · exact ⟨⟨m, by omega⟩, by rw [newPath_m]; exact hx⟩
lemma mem_newLink_S (Q' : List V) hQ' hω hsel {x : V} :
    x ∈ (newLink (E := E) P' Q' hQ' hω hsel).S ↔ x = E.D.ω ∨ x ∈ P'.sel ∨ x ∈ Q' := by
  simp only [PDisc.Linkage.S, Finset.mem_insert, mem_newLink_sel]
section global
public noncomputable def gS (Q' : List V) : Finset V := insert E.D.ω (P'.sel ∪ Q'.toFinset)
variable {P'} {H : E.Hyp P'} {Q' : List V}
lemma mem_gS {x : V} : x ∈ gS P' Q' ↔ x = E.D.ω ∨ x ∈ P'.sel ∨ x ∈ Q' := by
  simp [gS]
lemma built_mem (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') :
    (∃ j, E.Split P' j ∧ x = E.qi j) ∨
      (∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ x ∈ E.Reg P' σ) := by
  rcases hB.2.1 x hx with ⟨j, -, hj, h⟩ | ⟨σ, -, h1, h2, h3⟩
  · exact Or.inl ⟨j, hj, h⟩
  · exact Or.inr ⟨σ, h1, h2, h3⟩
lemma built_split (hB : Built H 0 Q') {j : ℕ} (hj : E.Split P' j) : E.qi j ∈ Q' :=
  hB.2.2.1 j (Nat.zero_le _) hj
lemma built_not_bd_sel (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') : x ∉ P'.S := by
  rcases built_mem hB hx with ⟨j, hj, rfl⟩ | ⟨σ, -, -, h⟩
  · intro h
    rw [E.S_eq P', Finset.mem_insert] at h
    rcases h with h | h
    · exact E.qi_ne_ω hj.1 h
    · exact E.Lset_not_Q (E.sel_sub_Lset P' h) (E.qi_mem hj.1)
  · exact E.reg_not_S P' h
lemma built_not_sel (hB : Built H 0 Q') {x : V} (hx : x ∈ Q') : x ∉ P'.sel := fun h =>
  built_not_bd_sel hB hx (by rw [E.S_eq P']; exact Finset.mem_insert_of_mem h)
lemma built_not_ω (hB : Built H 0 Q') : E.D.ω ∉ Q' := fun h =>
  built_not_bd_sel hB h (by rw [E.S_eq P']; exact Finset.mem_insert_self _ _)
lemma built_path (hB : Built H 0 Q') :
    E.D.Γ.IsPathFT Q' (E.D.t ⟨m, by omega⟩) (E.D.t ⟨m + 1, by omega⟩) := by
  have h := hB.1
  rw [E.qi_zero, E.qi_last] at h
  exact h
lemma bd_gS (hB : Built H 0 Q') {x : V} (hx : E.Bd P' x) : x ∈ gS P' Q' := by
  rw [mem_gS]
  rcases hx with hx | ⟨j, hj, rfl⟩
  · rw [E.S_eq P', Finset.mem_insert] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (built_split hB hj))
lemma reg_gS {σ : ℕ} {x : V} (hx : x ∈ E.Reg P' σ) : x ∈ gS P' Q' ↔ x ∈ Q' := by
  rw [mem_gS]
  constructor
  · rintro (h | h | h)
    · exact absurd (by rw [E.S_eq P', h]; exact Finset.mem_insert_self _ _) (E.reg_not_S P' hx)
    · exact absurd (by rw [E.S_eq P']; exact Finset.mem_insert_of_mem h) (E.reg_not_S P' hx)
    · exact h
  · exact fun h => Or.inr (Or.inr h)
lemma built_piece (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1) :
    (∀ k0 ∈ H.keep, σ < k0 → k0 < E.nextSplit P' σ → E.qi k0 ∈ Q') ∧
    E.LGood (E.Reg P' σ) (E.Anc P' σ) Q' ∧
    (H.wantS → (E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1) →
      E.LSeg (E.Reg P' σ) (E.Anc P' σ) Q' ⟨m - 1, by have := E.hm; omega⟩) ∧
    (H.wantE → (E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1) →
      E.LSeg (E.Reg P' σ) (E.Anc P' σ) Q' ⟨m + 1, by omega⟩) := by
  obtain ⟨T, ⟨hTp, hTm, hTk, hTg, hTS, hTE⟩, hTR⟩ := hB.2.2.2 σ (Nat.zero_le _) hσ hlt
  have hσ' := (E.nextSplit_spec P' hlt).2.1
  have hN : ∀ z ∈ E.Reg P' σ, ∀ p, E.D.Γ.adj z p → p ∉ E.Reg P' σ → (p ∈ T ↔ p ∈ Q') := by
    intro z hz p hzp hpR
    rcases E.reg_closed P' hσ hlt hz hzp with h | h | h | h
    · exact absurd h hpR
    · subst h; exact ⟨fun _ => built_split hB hσ, fun _ => hTp.first_mem⟩
    · subst h; exact ⟨fun _ => built_split hB hσ', fun _ => hTp.last_mem⟩
    · have hps : p ∈ P'.sel := (Finset.mem_filter.1 h).1
      constructor
      · intro hp
        exfalso
        rcases hTm p hp with h' | h' | h'
        · exact hpR h'
        · exact E.Lset_not_Q (E.sel_sub_Lset P' hps) (h' ▸ E.qi_mem hσ.1)
        · exact E.Lset_not_Q (E.sel_sub_Lset P' hps) (h' ▸ E.qi_mem hσ'.1)
      · intro hp; exact absurd hps (built_not_sel hB hp)
  refine ⟨fun k0 hk0 h1 h2 => (hTR _ (E.Q_reg P' hσ hlt ⟨h1, h2⟩)).1 (hTk k0 hk0 h1 h2),
    lgood_congr hTR hN hTg, fun a b => lseg_congr hTR hN (hTS a b),
    fun a b => lseg_congr hTR hN (hTE a b)⟩
lemma reg_comp (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    {u : V} (hu : u ∈ E.Reg P' σ) (huS : u ∉ gS P' Q') {z : V} :
    z ∈ E.D.Γ.comp (gS P' Q') u ↔ z ∈ E.LComp (E.Reg P' σ) Q' u := by
  have huQ : u ∉ Q' := fun h => huS ((reg_gS hu).2 h)
  rw [PGraph.mem_comp]
  constructor
  · rintro ⟨hz, hr⟩
    have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y →
        y ∈ E.Reg P' σ ∧ y ∉ Q' ∧ E.D.Γ.ReachIn {x | x ∈ E.Reg P' σ ∧ x ∉ Q'} u y := by
      intro y hy
      induction hy with
      | refl => exact ⟨hu, huQ, Relation.ReflTransGen.refl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb1, hb2, hb3⟩ := ih
        have hcS : c ∉ gS P' Q' := (Finset.mem_sdiff.1 hbc.2.2).2
        have hcR : c ∈ E.Reg P' σ := by
          rcases E.reg_closed P' hσ hlt hb1 hbc.1 with h | h | h | h
          · exact h
          · exact absurd (h ▸ bd_gS hB (bd_qi hσ)) hcS
          · exact absurd (h ▸ bd_gS hB (bd_qi (E.nextSplit_spec P' hlt).2.1)) hcS
          · exact absurd (mem_gS.2 (Or.inr (Or.inl (Finset.mem_filter.1 h).1))) hcS
        have hcQ : c ∉ Q' := fun h => hcS ((reg_gS hcR).2 h)
        exact ⟨hcR, hcQ, hb3.tail ⟨hbc.1, ⟨hb1, hb2⟩, ⟨hcR, hcQ⟩⟩⟩
    obtain ⟨h1, h2, h3⟩ := key z hr
    exact ⟨h1, h2, h3⟩
  · rintro ⟨hz1, hz2, hz3⟩
    refine ⟨Finset.mem_sdiff.2 ⟨E.mem_reg_verts P' hz1, fun h => hz2 ((reg_gS hz1).1 h)⟩, ?_⟩
    refine E.D.Γ.reachIn_mono ?_ hz3
    rintro x ⟨hx1, hx2⟩
    exact Finset.mem_sdiff.2 ⟨E.mem_reg_verts P' hx1, fun h => hx2 ((reg_gS hx1).1 h)⟩
lemma reg_att (hB : Built H 0 Q') {σ : ℕ} (hσ : E.Split P' σ) (hlt : σ < E.Q.length - 1)
    {u : V} (hu : u ∈ E.Reg P' σ) (huS : u ∉ gS P' Q') :
    E.D.Γ.att (gS P' Q') u = E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' u := by
  ext p
  rw [PGraph.mem_att]
  simp only [LAtt, Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    have hw' := (reg_comp hB hσ hlt hu huS).1 hw
    refine ⟨?_, w, hw', hwp⟩
    rcases E.reg_closed P' hσ hlt hw'.1 hwp with h | h | h | h
    · exact Or.inl ((reg_gS h).1 hpS)
    · exact Or.inl (h ▸ built_split hB hσ)
    · exact Or.inl (h ▸ built_split hB (E.nextSplit_spec P' hlt).2.1)
    · exact Or.inr h
  · rintro ⟨hp, z, hz, hzp⟩
    refine ⟨?_, z, (reg_comp hB hσ hlt hu huS).2 hz, hzp⟩
    rcases hp with hp | hp
    · exact mem_gS.2 (Or.inr (Or.inr hp))
    · exact mem_gS.2 (Or.inr (Or.inl (Finset.mem_filter.1 hp).1))
lemma comp_no_reg (hB : Built H 0 Q') {u : V}
    (hu : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) :
    ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → z ∉ E.Reg P' σ := by
  intro σ hσ hlt hzσ
  have hr := (PGraph.mem_comp _).1 (E.D.Γ.mem_comp_symm hz)
  apply hu σ hσ hlt
  refine E.reg_reach P' hzσ (E.D.Γ.reachIn_mono ?_ hr.2)
  intro x hx hbd
  exact (Finset.mem_sdiff.1 hx).2 (bd_gS hB hbd)
lemma qcomp_no_sel (hB : Built H 0 Q') {u z p : V} (hz : z ∈ E.D.Γ.comp (gS P' Q') u)
    (hzQ : z ∈ E.Q) (hp : p ∈ E.D.Γ.att (gS P' Q') u) : p ∉ P'.sel := by
  intro hps
  obtain ⟨-, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  obtain ⟨i, l, hl, hlsel, -⟩ := E.exists_route P' hps E.D.ω (fun h => E.ω_not_mem_sel P' (h ▸ hps))
  have hsep := E.D.seg_separate (a := ⟨m, by omega⟩) (c := ⟨m + 1, by omega⟩)
    (by simp [Fin.lt_def]) (built_path hB) (built_not_ω hB)
    (j := ⟨m, by omega⟩) (j' := Fin.castLE (by omega) i) ⟨le_rfl, by simp [Fin.lt_def]⟩
    (Or.inr (by simp [Fin.lt_def])) ((E.mem_seg_m).2 hzQ) (E.D.t_mem_seg _)
    (fun h => (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hz).1).2
      (mem_gS.2 (Or.inr (Or.inr h))))
    (fun h => built_not_sel hB h (E.t_mem_sel P' i))
  apply hsep
  have hA : ∀ x, x ∈ E.D.Γ.verts \ gS P' Q' → x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q' := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    refine ⟨hx1, fun h => hx2 (mem_gS.2 (Or.inl h)), fun h => hx2 (mem_gS.2 (Or.inr (Or.inr h)))⟩
  have hsel' : ∀ x ∈ P'.sel, x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q' := fun x hx =>
    ⟨E.Lset_verts (E.sel_sub_Lset P' hx), E.Lset_ne_ω (E.sel_sub_Lset P' hx), fun h => built_not_sel hB h hx⟩
  have h1 : E.D.Γ.ReachIn {x | x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q'} z w := by
    have := E.D.Γ.reachIn_of_mem_comp hz hw
    refine E.D.Γ.reachIn_mono ?_ this
    intro x hx
    exact hA x ((PGraph.mem_comp _).1 hx).1
  have h2 : E.D.Γ.ReachIn {x | x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ Q'} p
      (E.D.t (Fin.castLE (by omega) i)) :=
    hl.reachIn (fun x hx => hsel' x (hlsel x hx))
  have hwA := hA w ((PGraph.mem_comp _).1 hw).1
  exact (h1.tail ⟨hwp, hwA, hsel' p hps⟩).trans h2
end global
section outside
variable {P'} {H : E.Hyp P'} {Q' : List V}
lemma seed_mem_reg {σ : ℕ} {x : V} (hs : E.Seed P' σ x) (hx : x ∈ E.D.Γ.verts)
    (hbd : ¬ E.Bd P' x) : x ∈ E.Reg P' σ :=
  Finset.mem_filter.2 ⟨hx, hbd, x, hs, Relation.ReflTransGen.refl⟩
lemma groupPiece_of_sameGroup {σ : ℕ} {w w' : V} (h : E.GroupPiece P' σ w)
    (hg : E.SameGroup P' w w') : E.GroupPiece P' σ w' := by
  obtain ⟨⟨k1, w1, h1, g1, hk1⟩, ⟨k2, w2, h2, g2, hk2⟩⟩ := h
  exact ⟨⟨k1, w1, h1, E.sameGroup_trans P' (E.sameGroup_symm P' hg) g1, hk1⟩,
    ⟨k2, w2, h2, E.sameGroup_trans P' (E.sameGroup_symm P' hg) g2, hk2⟩⟩
lemma OComp_reach {u x : V} (hx : x ∈ E.OComp P' u) :
    E.D.Γ.ReachIn {z | z ∈ E.OComp P' u} u x := by
  obtain ⟨-, -, hr⟩ := hx
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    refine ih.tail ⟨hbc.1, ?_, ?_⟩
    · exact ⟨hbc.2.1.1, hbc.2.1.2, hab⟩
    · exact ⟨hbc.2.2.1, hbc.2.2.2, hab.tail hbc⟩
lemma OComp_not_bd {u x : V} (hx : x ∈ E.OComp P' u) : ¬ E.Bd P' x := by
  rintro (h | ⟨j, hj, rfl⟩)
  · rw [E.S_eq P', Finset.mem_insert] at h
    rcases h with h | h
    · exact E.Lset_ne_ω hx.1 h
    · exact hx.2.1 h
  · exact E.Lset_not_Q hx.1 (E.qi_mem hj.1)
lemma OComp_sameGroup {u x y : V} (hx : x ∈ E.OComp P' u) (hy : y ∈ E.OComp P' u) :
    E.SameGroup P' x y := by
  have hu : u ∈ E.Lset := by
    by_contra h
    obtain ⟨hxL, -, hr⟩ := id hx
    rcases Relation.ReflTransGen.cases_head hr with h' | ⟨c, hc, -⟩
    · exact h (h' ▸ hxL)
    · exact h hc.2.1.1
  have hus : u ∉ P'.sel := by
    by_contra h
    obtain ⟨-, hxs, hr⟩ := id hx
    rcases Relation.ReflTransGen.cases_head hr with h' | ⟨c, hc, -⟩
    · exact hxs (h' ▸ h)
    · exact hc.2.1.2 h
  exact E.sameGroup_trans P' (E.sameGroup_symm P' (E.sameGroup_of_OComp P' hu hus hx))
    (E.sameGroup_of_OComp P' hu hus hy)
lemma X_comp (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) : E.IsX z := by
  have hr := ((PGraph.mem_comp _).1 hz).2
  have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y → E.IsX y := by
    intro y hy
    induction hy with
    | refl => exact hu
    | @tail b c hab hbc ih =>
      rcases E.IsX_adj ih hbc.1 with h | h
      · exact h
      · exfalso
        obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
        have hcS := (Finset.mem_sdiff.1 hbc.2.2).2
        by_cases hs : E.Split P' j
        · exact hcS (mem_gS.2 (Or.inr (Or.inr (built_split hB hs))))
        · obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
          have hc : E.qi j ∈ E.D.Γ.comp (gS P' Q') u :=
            (PGraph.mem_comp _).2 ⟨hbc.2.2, hab.tail hbc⟩
          exact comp_no_reg hB hnr hc σ hσ hlt hmem
  exact key z hr
lemma X_att (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {p : V}
    (hp : p ∈ E.D.Γ.att (gS P' Q') u) :
    ∃ j w, E.Split P' j ∧ p = E.qi j ∧ w ∈ E.D.Γ.comp (gS P' Q') u ∧ E.D.Γ.adj w (E.qi j) := by
  obtain ⟨hpS, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  have hwX := X_comp hB hu hnr hw
  have hwS : w ∉ gS P' Q' := (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hw).1).2
  have hnreg : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → p ∉ E.Reg P' σ := by
    intro σ hσ hlt hpσ
    have hwσ : w ∈ E.Reg P' σ :=
      E.reg_step P' hpσ (E.D.Γ.adj_symm hwp) (fun hb => hwS (bd_gS hB hb))
    exact comp_no_reg hB hnr hw σ hσ hlt hwσ
  rcases E.IsX_adj hwX hwp with h | h
  · exfalso
    rcases mem_gS.1 hpS with h' | h' | h'
    · exact h.2.1 h'
    · exact h.2.2.2 (E.sel_sub_Lset P' h')
    · rcases built_mem hB h' with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hσm⟩
      · exact h.2.2.1 (E.qi_mem hj.1)
      · exact hnreg σ hσ hlt hσm
  · obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
    by_cases hs : E.Split P' j
    · exact ⟨j, w, hs, rfl, hw, hwp⟩
    · exfalso
      obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
      exact hnreg σ hσ hlt hmem
lemma X_no_three (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {j1 j2 j3 : ℕ} {w1 w3 : V}
    (h12 : j1 < j2) (h23 : j2 < j3) (hj3 : j3 < E.Q.length) (hs2 : E.Split P' j2)
    (hw1 : w1 ∈ E.D.Γ.comp (gS P' Q') u) (hw3 : w3 ∈ E.D.Γ.comp (gS P' Q') u)
    (a1 : E.D.Γ.adj w1 (E.qi j1)) (a3 : E.D.Γ.adj w3 (E.qi j3)) : False := by
  obtain ⟨-, h2⟩ := hs2
  rcases h2 with h2 | h2 | ⟨w, hw, -⟩
  · omega
  · omega
  · have hr : E.D.Γ.ReachIn {x | E.IsX x} w1 w3 := by
      refine E.D.Γ.reachIn_mono ?_ (E.D.Γ.reachIn_of_mem_comp hw1 hw3)
      intro x hx
      exact X_comp hB hu hnr hx
    exact E.noStraddleX ⟨h12, h23⟩ hj3 (X_comp hB hu hnr hw1) (X_comp hB hu hnr hw3)
      (E.D.Γ.adj_symm a1) (E.D.Γ.adj_symm a3) hr hw
lemma X_att_card (hB : Built H 0 Q') {u : V} (hu : E.IsX u)
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) :
    (E.D.Γ.att (gS P' Q') u).card ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ :=
    Finset.two_lt_card.1 (show 2 < (E.D.Γ.att (gS P' Q') u).card by omega)
  obtain ⟨ja, wa, hsa, rfl, hwa, aa⟩ := X_att hB hu hnr ha
  obtain ⟨jb, wb, hsb, rfl, hwb, ab⟩ := X_att hB hu hnr hb
  obtain ⟨jc, wc, hsc, rfl, hwc, ac⟩ := X_att hB hu hnr hc'
  have hna : ja ≠ jb := fun h => hab (h ▸ rfl)
  have hnb : ja ≠ jc := fun h => hac (h ▸ rfl)
  have hnc : jb ≠ jc := fun h => hbc (h ▸ rfl)
  have la := hsa.1
  have lb := hsb.1
  have lc := hsc.1
  rcases lt_trichotomy ja jb with h1 | h1 | h1 <;> rcases lt_trichotomy jb jc with h2 | h2 | h2 <;>
    rcases lt_trichotomy ja jc with h3 | h3 | h3
  all_goals first
    | omega
    | exact X_no_three hB hu hnr h1 h2 lc hsb hwa hwc aa ac
    | exact X_no_three hB hu hnr h2 h1 la hsb hwc hwa ac aa
    | exact X_no_three hB hu hnr h3 (show jc < jb by omega) lb hsc hwa hwb aa ab
    | exact X_no_three hB hu hnr (show jb < jc by omega) (show jc < ja by omega) la hsc hwb hwa ab aa
    | exact X_no_three hB hu hnr (show jb < ja by omega) h3 lc hsa hwb hwc ab ac
    | exact X_no_three hB hu hnr (show jc < ja by omega) (show ja < jb by omega) lb hsa hwc hwb ac ab
lemma L_comp (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {z : V}
    (hz : z ∈ E.D.Γ.comp (gS P' Q') u) : z ∈ E.OComp P' u := by
  have hus : u ∉ P'.sel := fun h => huS (mem_gS.2 (Or.inr (Or.inl h)))
  have hr := ((PGraph.mem_comp _).1 hz).2
  have key : ∀ y, E.D.Γ.ReachIn ↑(E.D.Γ.verts \ gS P' Q') u y → y ∈ E.OComp P' u := by
    intro y hy
    induction hy with
    | refl => exact E.self_mem_OComp P' hu hus
    | @tail b c hab hbc ih =>
      have hcS := (Finset.mem_sdiff.1 hbc.2.2).2
      rcases E.OComp_adj P' ih hbc.1 with h | h | h
      · exact h
      · exact absurd (mem_gS.2 (Or.inr (Or.inl h))) hcS
      · exfalso
        obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 h
        by_cases hs : E.Split P' j
        · exact hcS (mem_gS.2 (Or.inr (Or.inr (built_split hB hs))))
        · obtain ⟨σ, hσ, hlt, hmem⟩ := E.Q_mem_some_reg P' hj hs
          have hc : E.qi j ∈ E.D.Γ.comp (gS P' Q') u :=
            (PGraph.mem_comp _).2 ⟨hbc.2.2, hab.tail hbc⟩
          exact comp_no_reg hB hnr hc σ hσ hlt hmem
  exact key z hr
lemma L_reg_contra {u y : V} (hy : y ∈ E.OComp P' u) {σ : ℕ} (hyσ : y ∈ E.Reg P' σ)
    (hnr : u ∉ E.Reg P' σ) : False := by
  apply hnr
  have h1 := OComp_reach hy
  have h2 : E.D.Γ.ReachIn {z | ¬ E.Bd P' z} y u := by
    refine E.D.Γ.reachIn_mono ?_ (E.D.Γ.reachIn_symm h1)
    intro x hx
    exact OComp_not_bd hx
  exact E.reg_reach P' hyσ h2
lemma L_att (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) {p : V}
    (hp : p ∈ E.D.Γ.att (gS P' Q') u) :
    p ∈ E.anchors P' u ∨ ∃ k w, E.AttEdge k w ∧ w ∈ E.OComp P' u ∧ p = E.qi k := by
  have hus : u ∉ P'.sel := fun h => huS (mem_gS.2 (Or.inr (Or.inl h)))
  obtain ⟨hpS, w, hw, hwp⟩ := (PGraph.mem_att _).1 hp
  have hwO := L_comp hB hu huS hnr hw
  rcases E.OComp_adj P' hwO hwp with h | h | h
  · exfalso
    rcases mem_gS.1 hpS with h' | h' | h'
    · exact E.Lset_ne_ω h.1 h'
    · exact h.2.1 h'
    · rcases built_mem hB h' with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hσm⟩
      · exact E.Lset_not_Q h.1 (E.qi_mem hj.1)
      · exact L_reg_contra h hσm (hnr σ hσ hlt)
  · left
    exact (E.mem_anchors P' hu hus).2 ⟨h, w, hwO, hwp⟩
  · right
    obtain ⟨k, hk, rfl⟩ := (E.mem_Q).1 h
    exact ⟨k, w, ⟨hk, hwO.1, E.D.Γ.adj_symm hwp⟩, hwO, rfl⟩
lemma L_degenerate {u : V} (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ)
    {k : ℕ} {y : V} (hk : E.AttEdge k y) (hy : y ∈ E.OComp P' u) {k' : ℕ} {w' : V}
    (hk' : E.AttEdge k' w') (hg : E.SameGroup P' y w') : k' = k := by
  by_contra hne
  have hys : y ∉ P'.sel := hy.2.1
  obtain ⟨σ, hσ, hlt, hgp⟩ : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ E.GroupPiece P' σ y := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨σ, hσ, hlt, hgp⟩ := E.exists_groupPiece P' hk' hk (E.sameGroup_symm P' hg) h
      exact ⟨σ, hσ, hlt, groupPiece_of_sameGroup hgp (E.sameGroup_symm P' hg)⟩
    · exact E.exists_groupPiece P' hk hk' hg h
  have hyσ : y ∈ E.Reg P' σ :=
    seed_mem_reg (Or.inr ⟨hys, ⟨k, hk⟩, hgp⟩) (E.Lset_verts hy.1) (OComp_not_bd hy)
  exact L_reg_contra hy hyσ (hnr σ hσ hlt)
lemma L_att_card (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Lset) (huS : u ∉ gS P' Q')
    (hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) :
    (E.D.Γ.att (gS P' Q') u).card ≤ (E.anchors P' u).card ∨
    ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u ∧
      (E.D.Γ.att (gS P' Q') u).card ≤ (E.anchors P' u).card + 1 := by
  by_cases hex : ∃ k y, E.AttEdge k y ∧ y ∈ E.OComp P' u
  · obtain ⟨k, y, hk, hy⟩ := hex
    right
    refine ⟨k, y, hk, hy, ?_⟩
    have hsub : E.D.Γ.att (gS P' Q') u ⊆ insert (E.qi k) (E.anchors P' u) := by
      intro p hp
      rcases L_att hB hu huS hnr hp with h | ⟨k', w', hk', hw', rfl⟩
      · exact Finset.mem_insert_of_mem h
      · have := L_degenerate hnr hk hy hk' (OComp_sameGroup hy hw')
        subst this
        exact Finset.mem_insert_self _ _
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · left
    apply Finset.card_le_card
    intro p hp
    rcases L_att hB hu huS hnr hp with h | ⟨k', w', hk', hw', rfl⟩
    · exact h
    · exact absurd ⟨k', w', hk', hw'⟩ hex
end outside
section mainProof
variable {P'}
lemma gS_eq (Q' : List V) hQ' hω hsel : (newLink P' Q' hQ' hω hsel).S = gS P' Q' := by
  ext x
  rw [mem_newLink_S, mem_gS]
lemma Q_not_gS_reg {H : E.Hyp P'} {Q' : List V} (hB : Built H 0 Q') {u : V} (hu : u ∈ E.Q)
    (huS : u ∉ gS P' Q') : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ := by
  obtain ⟨j, hj, rfl⟩ := (E.mem_Q).1 hu
  by_cases hs : E.Split P' j
  · exact absurd (mem_gS.2 (Or.inr (Or.inr (built_split hB hs)))) huS
  · exact E.Q_mem_some_reg P' hj hs
lemma exists_first0 {k : ℕ} {w : V} (h : E.AttEdge k w) : ∃ s1 w1, E.First 0 s1 w1 :=
  E.exists_first ⟨k, w, h, Nat.zero_le _⟩
theorem main (H : E.Hyp P') :
    ∃ L : E.D.Linkage π'.extendLast,
      (∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i) ∧
      (∀ x ∈ L.path ⟨m, by omega⟩, x ∈ E.Q ∨ x ∉ E.Lset ∨
        (x ∉ P'.sel ∧ ∃ w ∈ E.old.Γ.comp P'.S x, ∃ q ∈ E.Q, E.D.Γ.adj w q)) ∧
      L.IsTutte ∧ L.Ctrl ⟨m, by omega⟩ ∧
      (∀ k0 ∈ H.keep, E.qi k0 ∈ L.path ⟨m, by omega⟩) ∧
      (H.wantS → L.Ctrl ⟨m - 1, by have := E.hm; omega⟩) ∧
      (H.wantE → L.Ctrl ⟨m + 1, by omega⟩) := by
  obtain ⟨Q', hB⟩ := E.build H (E.Q.length - 1 - 0) 0 rfl (E.split_zero P')
  set L := newLink P' Q' (built_path hB) (built_not_ω hB) (fun x hx => built_not_sel hB hx)
    with hL
  have hS : L.S = gS P' Q' := gS_eq _ _ _ _
  have hpm : L.path ⟨m, by omega⟩ = Q' := newPath_m P' Q'
  have hregatt : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → ∀ u ∈ E.Reg P' σ,
      u ∉ gS P' Q' → E.D.Γ.att (gS P' Q') u = E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' u :=
    fun σ hσ hlt u hu huS => reg_att hB hσ hlt hu huS
  have hnreg_cases : ∀ u ∈ E.D.Γ.verts \ gS P' Q',
      (∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ) →
      (u ∈ E.Lset ∧ u ∉ P'.sel) ∨ E.IsX u := by
    intro u hu hnr
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.1 hu
    rcases E.vert_cases hu1 with h | h | h | h
    · exact absurd (mem_gS.2 (Or.inl h)) hu2
    · obtain ⟨σ, hσ, hlt, hm⟩ := Q_not_gS_reg hB h hu2
      exact absurd hm (hnr σ hσ hlt)
    · exact Or.inl ⟨h, fun h' => hu2 (mem_gS.2 (Or.inr (Or.inl h')))⟩
    · exact Or.inr h
  refine ⟨L, fun i => newPath_lt P' Q' i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro x hx
    rw [hpm] at hx
    rcases built_mem hB hx with ⟨j, hj, rfl⟩ | ⟨σ, hσ, hlt, hxσ⟩
    · exact Or.inl (E.qi_mem hj.1)
    · by_cases hL' : x ∈ E.Lset
      · obtain ⟨hxs, -, k, y, hky, hy⟩ := E.reg_L P' hσ hlt hxσ hL'
        refine Or.inr (Or.inr ⟨hxs, y, (E.mem_old_comp P' hL' hxs).2 hy, E.qi k,
          E.qi_mem hky.1, E.D.Γ.adj_symm hky.2.2⟩)
      · exact Or.inr (Or.inl hL')
  ·
    show E.D.Γ.IsTutte L.S
    rw [hS]
    intro u hu
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      have huS := (Finset.mem_sdiff.1 hu).2
      rw [hregatt σ hσ hlt u huσ huS]
      exact ((built_piece hB hσ hlt).2.1 u huσ (fun h => huS ((reg_gS huσ).2 h))).1
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · rcases L_att_card hB hL' (Finset.mem_sdiff.1 hu).2 hnr with h | ⟨k, y, hky, hy, h⟩
        · exact h.trans (E.anchors_card_le_three P' H.hT hL')
        · have h2 := E.anchors_card_le_two P' H.hC hky
          rw [← E.anchors_eq_of_mem P' hy] at h
          omega
      · exact (X_att_card hB hX hnr).trans (by norm_num)
  ·
    show E.D.Γ.Controls L.S (E.D.seg ⟨m, by omega⟩)
    rw [hS]
    rintro u hu ⟨w, hw, hwseg⟩
    have hwQ := (E.mem_seg_m).1 hwseg
    have hwS : w ∉ gS P' Q' := (Finset.mem_sdiff.1 ((PGraph.mem_comp _).1 hw).1).2
    obtain ⟨σ, hσ, hlt, hwσ⟩ := Q_not_gS_reg hB hwQ hwS
    rw [← E.D.Γ.att_eq_of_mem hw]
    have hw' : w ∈ E.D.Γ.comp (gS P' Q') w :=
      E.D.Γ.mem_comp_self ((PGraph.mem_comp _).1 hw).1
    rw [hregatt σ hσ hlt w hwσ hwS]
    have hwQ' : w ∉ Q' := fun h => hwS ((reg_gS hwσ).2 h)
    have hg := ((built_piece hB hσ hlt).2.1 w hwσ hwQ').2
      ⟨w, (reg_comp hB hσ hlt hwσ hwS).1 hw', hwQ⟩
    have heq : (E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' w).filter (· ∈ Q') =
        E.LAtt (E.Reg P' σ) (E.Anc P' σ) Q' w := by
      apply Finset.filter_true_of_mem
      intro p hp
      have hp' : p ∈ E.D.Γ.att (gS P' Q') w := by rw [hregatt σ hσ hlt w hwσ hwS]; exact hp
      have hns := qcomp_no_sel hB hw' hwQ hp'
      rcases Finset.mem_union.1 (Finset.mem_filter.1 hp).1 with h | h
      · exact List.mem_toFinset.1 h
      · exact absurd (Finset.mem_filter.1 h).1 hns
    rw [heq] at hg
    exact hg
  ·
    intro k0 hk0
    rw [hpm]
    have hk0l := (H.hkeep k0 hk0).1
    by_cases hs : E.Split P' k0
    · exact built_split hB hs
    · obtain ⟨σ, hσ, hlt, hm⟩ := E.Q_mem_some_reg P' hk0l hs
      obtain ⟨j, hj1, hj2, hj3⟩ := E.reg_Q P' hσ hlt hm (E.qi_mem hk0l)
      have := E.qi_inj (by have := (E.nextSplit_spec P' hlt).2.1.1; omega) hk0l hj3
      subst this
      exact (built_piece hB hσ hlt).1 j hk0 hj1 hj2
  ·
    intro hwS
    show E.D.Γ.Controls L.S (E.D.seg ⟨m - 1, by have := E.hm; omega⟩)
    rw [hS]
    rintro u hu ⟨z, hz, hzseg⟩
    have huS := (Finset.mem_sdiff.1 hu).2
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      rw [hregatt σ hσ hlt u huσ huS]
      have huQ : u ∉ Q' := fun h => huS ((reg_gS huσ).2 h)
      have hzL := (reg_comp hB hσ hlt huσ huS).1 hz
      by_cases hc : E.Anc P' σ = ∅ ∨ ∃ s1 w1, E.First 0 s1 w1 ∧ E.GroupPiece P' σ w1
      · exact (built_piece hB hσ hlt).2.2.1 hwS hc u huσ huQ ⟨z, hzL, hzseg⟩
      · exfalso
        push_neg at hc
        obtain ⟨⟨p, hp⟩, hng⟩ := hc
        obtain ⟨k, w, hkw, -, -⟩ := E.anc_groupPiece P' hσ hlt hp
        obtain ⟨s1, w1, hf⟩ := exists_first0 hkw
        have hge := E.first_le_of_anc P' hf hσ hlt ⟨p, hp⟩
        obtain ⟨z0, hz0, hr0⟩ := E.reg_late P' hf hσ hlt hge (hng s1 w1 hf) hzL.1
        exact E.startSide P' hf ((H.hS hwS).2 s1 w1 hf) hzseg hz0 hr0
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · have hzO := L_comp hB hL' huS hnr hz
        rcases L_att_card hB hL' huS hnr with h | ⟨k, y, hky, hy, h⟩
        ·
          refine h.trans ?_
          have hzs : z ∉ P'.sel := hzO.2.1
          have hzold := E.mem_old_seg_of_seg hzO.1 hzseg
          have hctl := H.hC z (by
            rw [E.old_verts]
            exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
              by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩)
            ⟨z, E.old.Γ.mem_comp_self (by
              rw [E.old_verts]
              exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
                by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩),
              hzold⟩
          have ha : E.anchors P' z = E.old.Γ.att P'.S z := by
            simp only [anchors, if_neg hzs]
          rw [← E.anchors_eq_of_mem P' hzO, ha]
          exact hctl
        · obtain ⟨s1, w1, hf⟩ := exists_first0 hky
          by_cases hg : E.SameGroup P' w1 y
          · have h1 : ¬ 2 ≤ (E.anchors P' w1).card := fun h2 =>
              (H.hS hwS).2 s1 w1 hf ((E.twoAnchor_iff P' hf.1.2.1).2 h2)
            rw [← E.anchors_eq_of_mem P' hy, ← E.sameGroup_anchors P' hg] at h
            omega
          · exfalso
            refine E.startSide P' hf ((H.hS hwS).2 s1 w1 hf) hzseg (z := y)
              (Or.inr ⟨k, hky, hy.2.1, hg⟩) ?_
            have h1 : E.D.Γ.ReachIn {x | x ∈ E.OComp P' u} y z :=
              (E.D.Γ.reachIn_symm (OComp_reach hy)).trans (OComp_reach hzO)
            refine E.D.Γ.reachIn_mono ?_ h1
            intro x hx
            refine ⟨fun j _ h => E.Lset_not_Q hx.1 (h ▸ E.qi_mem ?_), hx.2.1, E.Lset_ne_ω hx.1,
              fun h => hg (E.sameGroup_trans P' h (OComp_sameGroup hx hy))⟩
            by_contra hj
            have : E.qi j = E.D.ω := by
              unfold ExtData.qi; exact List.getD_eq_default _ _ (by omega)
            exact E.Lset_ne_ω hx.1 (h.trans this)
      · exact X_att_card hB hX hnr
  ·
    intro hwE
    show E.D.Γ.Controls L.S (E.D.seg ⟨m + 1, by omega⟩)
    rw [hS]
    rintro u hu ⟨z, hz, hzseg⟩
    have huS := (Finset.mem_sdiff.1 hu).2
    by_cases hr : ∃ σ, E.Split P' σ ∧ σ < E.Q.length - 1 ∧ u ∈ E.Reg P' σ
    · obtain ⟨σ, hσ, hlt, huσ⟩ := hr
      rw [hregatt σ hσ hlt u huσ huS]
      have huQ : u ∉ Q' := fun h => huS ((reg_gS huσ).2 h)
      have hzL := (reg_comp hB hσ hlt huσ huS).1 hz
      by_cases hc : E.Anc P' σ = ∅ ∨ ∃ t1 w1, E.Last t1 w1 ∧ E.GroupPiece P' σ w1
      · exact (built_piece hB hσ hlt).2.2.2 hwE hc u huσ huQ ⟨z, hzL, hzseg⟩
      · exfalso
        push_neg at hc
        obtain ⟨⟨p, hp⟩, hng⟩ := hc
        obtain ⟨k, w, hkw, -, -⟩ := E.anc_groupPiece P' hσ hlt hp
        obtain ⟨t1, w1, hl⟩ := E.exists_last ⟨k, w, hkw⟩
        have hle := E.le_last_of_anc P' hl hσ hlt ⟨p, hp⟩
        obtain ⟨z0, hz0, hr0⟩ := E.reg_early P' hl hσ hlt hle (hng t1 w1 hl) hzL.1
        exact E.endSide P' hl ((H.hE hwE).2 t1 w1 hl) hzseg hz0 hr0
    · push_neg at hr
      have hnr : ∀ σ, E.Split P' σ → σ < E.Q.length - 1 → u ∉ E.Reg P' σ := hr
      rcases hnreg_cases u hu hnr with ⟨hL', hus⟩ | hX
      · have hzO := L_comp hB hL' huS hnr hz
        rcases L_att_card hB hL' huS hnr with h | ⟨k, y, hky, hy, h⟩
        · refine h.trans ?_
          have hzs : z ∉ P'.sel := hzO.2.1
          have hzold := E.mem_old_seg_of_seg' hzO.1 hzseg
          have hctl := H.hC z (by
            rw [E.old_verts]
            exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
              by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩)
            ⟨z, E.old.Γ.mem_comp_self (by
              rw [E.old_verts]
              exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hzO.1,
                by rw [E.S_eq P', Finset.mem_insert]; push_neg; exact ⟨E.Lset_ne_ω hzO.1, hzs⟩⟩),
              hzold⟩
          have ha : E.anchors P' z = E.old.Γ.att P'.S z := by
            simp only [anchors, if_neg hzs]
          rw [← E.anchors_eq_of_mem P' hzO, ha]
          exact hctl
        · obtain ⟨t1, w1, hl⟩ := E.exists_last ⟨k, y, hky⟩
          by_cases hg : E.SameGroup P' w1 y
          · have h1 : ¬ 2 ≤ (E.anchors P' w1).card := fun h2 =>
              (H.hE hwE).2 t1 w1 hl ((E.twoAnchor_iff P' hl.1.2.1).2 h2)
            rw [← E.anchors_eq_of_mem P' hy, ← E.sameGroup_anchors P' hg] at h
            omega
          · exfalso
            refine E.endSide P' hl ((H.hE hwE).2 t1 w1 hl) hzseg (z := y)
              (Or.inr ⟨k, hky, hy.2.1, hg⟩) ?_
            have h1 : E.D.Γ.ReachIn {x | x ∈ E.OComp P' u} y z :=
              (E.D.Γ.reachIn_symm (OComp_reach hy)).trans (OComp_reach hzO)
            refine E.D.Γ.reachIn_mono ?_ h1
            intro x hx
            refine ⟨fun j _ hj h => E.Lset_not_Q hx.1 (h ▸ E.qi_mem hj), hx.2.1, E.Lset_ne_ω hx.1,
              fun h => hg (E.sameGroup_trans P' h (OComp_sameGroup hx hy))⟩
      · exact X_att_card hB hX hnr
end mainProof
end ExtData
end GNW
end

-- === MOD 99: GNW.DiscExtend ===
section
open Classical
namespace GNW
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
variable {π' : Pairing m} (P' : E.old.Linkage π')
theorem keepOK_of_first (hT : P'.IsTutte) (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩) (k0 : ℕ)
    (hk0 : k0 < E.Q.length) (h : ∀ k w, E.First k0 k w → ¬ E.TwoAnchor P' w) : E.KeepOK P' k0 :=
  E.keepOK_of_first' P' k0 h
theorem extend (hT : P'.IsTutte) (hC : P'.Ctrl ⟨m - 1, by have := E.hm; omega⟩)
    (keep : Option ℕ) (hkeep : ∀ k0 ∈ keep, k0 < E.Q.length ∧ E.KeepOK P' k0)
    (wantS wantE : Prop) (hS : wantS → E.StartOK P') (hE : wantE → E.EndOK P')
    (hcS : wantS → ∀ k0 ∈ keep, ∀ k w, E.First 0 k w → ¬ E.StrictIn P' w k0)
    (hcE : wantE → ∀ k0 ∈ keep, ∀ k w, E.Last k w → ¬ E.StrictIn P' w k0)
    (hcSE : wantS → wantE → ∀ k w k' w', E.First 0 k w → E.Last k' w' → ¬ E.SameGroup P' w w') :
    ∃ L : E.D.Linkage π'.extendLast,
      (∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i) ∧
      (∀ x ∈ L.path ⟨m, by omega⟩, x ∈ E.Q ∨ x ∉ E.Lset ∨
        (x ∉ P'.sel ∧ ∃ w ∈ E.old.Γ.comp P'.S x, ∃ q ∈ E.Q, E.D.Γ.adj w q)) ∧
      L.IsTutte ∧ L.Ctrl ⟨m, by omega⟩ ∧
      (∀ k0 ∈ keep, E.qi k0 ∈ L.path ⟨m, by omega⟩) ∧
      (wantS → L.Ctrl ⟨m - 1, by have := E.hm; omega⟩) ∧ (wantE → L.Ctrl ⟨m + 1, by omega⟩) :=
  ExtData.main (E := E) (P' := P') ⟨hT, hC, keep, hkeep, wantS, wantE, hS, hE, hcS, hcE, hcSE⟩
end ExtData
end GNW
end

-- === MOD 100: GNW.DiscOuterRot ===
section
open Classical
namespace GNW
namespace OuterP
variable {V : Type*}
section arc
variable {G : PGraph V} {v x y : V}
private noncomputable def apos_m100 (G : PGraph V) (v a z : V) : ℕ :=
  if h : ∃ n, (G.rot v)^[n] a = z then Nat.find h else 0
private noncomputable def aper (G : PGraph V) (v a : V) : ℕ :=
  Function.minimalPeriod (G.rot v) a
private lemma mem_periodicPts_of_adj {a : V} (ha : G.adj v a) :
    a ∈ Function.periodicPts (G.rot v) := by
  obtain ⟨n, hn, h⟩ := G.rot_period ha
  exact Function.mk_mem_periodicPts hn h
private lemma aper_pos {a : V} (ha : G.adj v a) : 0 < aper G v a :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_adj ha)
private lemma aper_eq {a b : V} (ha : G.adj v a) (hb : G.adj v b) : aper G v b = aper G v a := by
  obtain ⟨n, hn⟩ := G.rot_orbit ha hb
  unfold aper
  rw [← hn]
  exact Function.minimalPeriod_apply_iterate (mem_periodicPts_of_adj ha) n
private lemma apos_spec {a z : V} (ha : G.adj v a) (hz : G.adj v z) :
    (G.rot v)^[apos_m100 G v a z] a = z := by
  have h := G.rot_orbit ha hz
  unfold apos_m100
  rw [dif_pos h]
  exact Nat.find_spec h
private lemma apos_le {a z : V} {n : ℕ} (h : (G.rot v)^[n] a = z) : apos_m100 G v a z ≤ n := by
  have h' : ∃ n, (G.rot v)^[n] a = z := ⟨n, h⟩
  unfold apos_m100
  rw [dif_pos h']
  exact Nat.find_min' h' h
private lemma iter_mod_aper {a : V} (n : ℕ) :
    (G.rot v)^[n % aper G v a] a = (G.rot v)^[n] a := by
  unfold aper
  exact Function.iterate_mod_minimalPeriod_eq
private lemma apos_lt {a z : V} (ha : G.adj v a) (hz : G.adj v z) :
    apos_m100 G v a z < aper G v a := by
  have h2 : (G.rot v)^[apos_m100 G v a z % aper G v a] a = z := by
    rw [iter_mod_aper]; exact apos_spec ha hz
  exact lt_of_le_of_lt (apos_le h2) (Nat.mod_lt _ (aper_pos ha))
private lemma apos_of_iter {a z : V} (ha : G.adj v a) (hz : G.adj v z) {n : ℕ}
    (h : (G.rot v)^[n] a = z) : apos_m100 G v a z = n % aper G v a := by
  have h1 := apos_spec ha hz
  have h2 : (G.rot v)^[n % aper G v a] a = z := by rw [iter_mod_aper]; exact h
  exact Function.iterate_injOn_Iio_minimalPeriod (apos_lt ha hz) (Nat.mod_lt _ (aper_pos ha))
    (h1.trans h2.symm)
private lemma apos_self (a : V) : apos_m100 G v a a = 0 := by
  have h0 : (G.rot v)^[0] a = a := rfl
  have := apos_le (G := G) (v := v) h0
  omega
private lemma apos_inj {a z w : V} (ha : G.adj v a) (hz : G.adj v z) (hw : G.adj v w)
    (h : apos_m100 G v a z = apos_m100 G v a w) : z = w := by
  rw [← apos_spec ha hz, ← apos_spec ha hw, h]
private lemma apos_ne_zero {a z : V} (ha : G.adj v a) (hz : G.adj v z) (h : z ≠ a) :
    apos_m100 G v a z ≠ 0 := by
  intro e
  apply h
  have := apos_spec ha hz
  rw [e] at this
  exact this.symm
private lemma add_mod_cases {s t p : ℕ} (hs : s < p) (ht : t < p) :
    (t + s) % p = t + s ∨ (t + s) % p + p = t + s := by
  by_cases hlt : t + s < p
  · left; exact Nat.mod_eq_of_lt hlt
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
private lemma apos_add {a b z : V} (ha : G.adj v a) (hb : G.adj v b) (hz : G.adj v z) :
    apos_m100 G v a z = apos_m100 G v a b + apos_m100 G v b z ∨
      apos_m100 G v a z + aper G v a = apos_m100 G v a b + apos_m100 G v b z := by
  have h : (G.rot v)^[apos_m100 G v b z + apos_m100 G v a b] a = z := by
    rw [Function.iterate_add_apply, apos_spec ha hb, apos_spec hb hz]
  have e0 := apos_of_iter ha hz h
  have h1 := apos_lt ha hb
  have h2 := apos_lt hb hz
  rw [aper_eq ha hb] at h2
  rcases add_mod_cases h1 h2 with e | e
  · rw [← e0] at e; left; omega
  · rw [← e0] at e; right; omega
private lemma inArc_iff_apos {w : V} (hx : G.adj v x) (hy : G.adj v y) (hw : G.adj v w) :
    G.InArc v x y w ↔ 0 < apos_m100 G v x w ∧ apos_m100 G v x w < apos_m100 G v x y := by
  constructor
  · rintro ⟨j, hj, hjw, hjy⟩
    have hlt : j < apos_m100 G v x y := by
      by_contra hle
      exact hjy _ (not_lt.1 hle) (apos_spec hx hy)
    have hper := apos_lt hx hy
    have e := apos_of_iter hx hw hjw
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  · rintro ⟨h0, h1⟩
    refine ⟨apos_m100 G v x w, h0, apos_spec hx hw, fun j' hj' e => ?_⟩
    have := apos_le e
    omega
lemma inArc_adj {w : V} (hx : G.adj v x) (h : G.InArc v x y w) : G.adj v w := by
  obtain ⟨j, -, rfl, -⟩ := h
  exact G.rot_iterate_adj hx j
lemma inArc_ne_right {w : V} (h : G.InArc v x y w) : w ≠ y := by
  obtain ⟨j, -, hj, hy⟩ := h
  rw [← hj]
  exact hy j le_rfl
lemma inArc_ne_left {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : w ≠ x := by
  have hw := inArc_adj hx h
  rw [inArc_iff_apos hx hy hw] at h
  rintro rfl
  rw [apos_self] at h
  omega
lemma not_inArc_of_rot_eq {w : V} (hr : G.rot v x = y) : ¬ G.InArc v x y w := by
  rintro ⟨j, hj, -, hy⟩
  exact hy 1 (by omega) hr
lemma inArc_dich {w : V} (hx : G.adj v x) (hy : G.adj v y) (hw : G.adj v w) (hxy : x ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) : G.InArc v x y w ∨ G.InArc v y x w := by
  rw [inArc_iff_apos hx hy hw, inArc_iff_apos hy hx hw]
  have a1 := apos_add hx hy hw
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hw
  have l2 := apos_lt hy hx
  rw [aper_eq hx hy] at l1 l2
  have l3 := apos_lt hx hw
  have l4 := apos_lt hx hy
  have n1 := apos_ne_zero hx hw hwx
  have n2 := apos_ne_zero hx hy (Ne.symm hxy)
  have n3 := apos_ne_zero hy hw hwy
  have n4 := apos_ne_zero hy hx hxy
  have n5 : apos_m100 G v x w ≠ apos_m100 G v x y := fun e => hwy (apos_inj hx hw hy e)
  omega
lemma inArc_asymm {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : ¬ G.InArc v y x w := by
  have hw := inArc_adj hx h
  rw [inArc_iff_apos hx hy hw] at h
  rw [inArc_iff_apos hy hx hw]
  have a1 := apos_add hx hy hw
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hw
  have l2 := apos_lt hy hx
  rw [aper_eq hx hy] at l1 l2
  omega
lemma rot_inArc_first (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y) :
    G.rot v x = y ∨ G.InArc v x y (G.rot v x) := by
  have hr := G.rot_adj hx
  have e := apos_of_iter hx hr (n := 1) rfl
  have l := apos_lt hx hy
  have n := apos_ne_zero hx hy (Ne.symm hxy)
  rw [Nat.mod_eq_of_lt (by omega)] at e
  by_cases h1 : apos_m100 G v x y = 1
  · left; exact apos_inj hx hr hy (e.trans h1.symm)
  · right; rw [inArc_iff_apos hx hy hr]; omega
lemma rot_inArc_succ {w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (h : G.InArc v x y w) : G.rot v w = y ∨ G.InArc v x y (G.rot v w) := by
  have hw := inArc_adj hx h
  have hr := G.rot_adj hw
  rw [inArc_iff_apos hx hy hw] at h
  have hit : (G.rot v)^[apos_m100 G v x w + 1] x = G.rot v w := by
    rw [Function.iterate_succ_apply', apos_spec hx hw]
  have e := apos_of_iter hx hr hit
  have l := apos_lt hx hy
  rw [Nat.mod_eq_of_lt (by omega)] at e
  by_cases h1 : apos_m100 G v x w + 1 = apos_m100 G v x y
  · left; exact apos_inj hx hr hy (e.trans h1)
  · right; rw [inArc_iff_apos hx hy hr]; omega
lemma inArc_sub_left {k w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) (hw : G.InArc v x k w) : G.InArc v x y w := by
  have hka := inArc_adj hx hk
  have hwa := inArc_adj hx hw
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hx hka hwa] at hw
  rw [inArc_iff_apos hx hy hwa]
  omega
lemma inArc_sub_right {k w : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) (hw : G.InArc v k y w) : G.InArc v x y w := by
  have hka := inArc_adj hx hk
  have hwa := inArc_adj hka hw
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hka hy hwa] at hw
  rw [inArc_iff_apos hx hy hwa]
  have a1 := apos_add hx hka hwa
  have a2 := apos_add hx hka hy
  have l1 := apos_lt hka hwa
  have l2 := apos_lt hka hy
  have l3 := apos_lt hx hy
  rw [aper_eq hx hka] at l1 l2
  omega
lemma inArc_rotl {k : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) : G.InArc v y k x := by
  have hka := inArc_adj hx hk
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hy hka hx]
  have a1 := apos_add hx hy hka
  have a2 := apos_add hx hy hx
  rw [apos_self] at a2
  have l1 := apos_lt hy hka
  have l2 := apos_lt hy hx
  have l3 := apos_lt hx hy
  rw [aper_eq hx hy] at l1 l2
  omega
lemma inArc_rotr {k : V} (hx : G.adj v x) (hy : G.adj v y) (hxy : x ≠ y)
    (hk : G.InArc v x y k) : G.InArc v k x y := by
  have hka := inArc_adj hx hk
  rw [inArc_iff_apos hx hy hka] at hk
  rw [inArc_iff_apos hka hx hy]
  have a1 := apos_add hx hka hy
  have a2 := apos_add hx hka hx
  rw [apos_self] at a2
  have l1 := apos_lt hka hy
  have l2 := apos_lt hka hx
  have l3 := apos_lt hx hy
  rw [aper_eq hx hka] at l1 l2
  omega
end arc
section subRot
variable (G : PGraph V)
private lemma subRot_eq_of' {K : V → V → Prop} {v u : V} {k : ℕ} (hk0 : 0 < k)
    (hk : K v ((G.rot v)^[k] u)) (hmin : ∀ k', 0 < k' → k' < k → ¬ K v ((G.rot v)^[k'] u)) :
    G.subRot K v u = (G.rot v)^[k] u := by
  have hex : ∃ k, 0 < k ∧ K v ((G.rot v)^[k] u) := ⟨k, hk0, hk⟩
  unfold PGraph.subRot
  rw [dif_pos hex]
  have : Nat.find hex = k := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨hk0, hk⟩
    · rcases Nat.lt_or_ge (Nat.find hex) k with hlt | hge
      · exact absurd (Nat.find_spec hex).2 (hmin _ (Nat.find_spec hex).1 hlt)
      · exact hge
  rw [this]
lemma subRot_eq_rot (K : V → V → Prop) {v x : V} (hr : K v (G.rot v x)) :
    G.subRot K v x = G.rot v x :=
  subRot_eq_of' G (k := 1) one_pos hr (fun _ h1 h2 => absurd h2 (by omega))
lemma subRot_eq_of_arc (K : V → V → Prop) {v x y : V} (hx : G.adj v x) (hy : G.adj v y)
    (hxy : x ≠ y) (hKy : K v y) (harc : ∀ w, G.InArc v x y w → ¬ K v w) :
    G.subRot K v x = y := by
  have hpos : 0 < apos_m100 G v x y := Nat.pos_of_ne_zero (apos_ne_zero hx hy (Ne.symm hxy))
  have hs := apos_spec hx hy
  rw [subRot_eq_of' G hpos (by rw [hs]; exact hKy), hs]
  intro k' h1 h2
  apply harc
  refine ⟨k', h1, rfl, fun j' hj' e => ?_⟩
  have := apos_le e
  omega
end subRot
private def ExcInner (S : Set V) (v : V) (d : V × V) : Prop :=
  ((d.1 = v ∨ d.1 ∈ S) ∧ d.2 ∈ S) ∨ (d.1 ∈ S ∧ d.2 = v)
theorem excursion (G : PGraph V) {u v p : V} (S : Set V) (huv : G.adj u v) (hu : u ∉ S)
    (hv : v ∉ S) (hS : ∀ y ∈ S, ∀ z, G.adj y z → z ∈ S ∨ z = v)
    (hstep : ∀ x, (x = u ∨ (x ∈ S ∧ G.adj v x)) → G.rot v x ∈ S ∨ G.rot v x = p) :
    G.DartOnFace u v v p := by
  have key : ∀ k, G.DartOnFace u v v p ∨ ExcInner S v (G.dartSeq u v (k + 1)) := by
    intro k
    induction k with
    | zero =>
      rcases hstep u (Or.inl rfl) with h | h
      · right; unfold ExcInner; exact Or.inl ⟨Or.inl rfl, h⟩
      · left; exact ⟨1, congrArg (Prod.mk v) h⟩
    | succ k ih =>
      rcases ih with hf | hI
      · exact Or.inl hf
      · have hadj := G.dartSeq_adj huv (k + 1)
        have hnext : G.dartSeq u v (k + 1 + 1) =
            ((G.dartSeq u v (k + 1)).2,
              G.rot (G.dartSeq u v (k + 1)).2 (G.dartSeq u v (k + 1)).1) := rfl
        rcases hd : G.dartSeq u v (k + 1) with ⟨a, b⟩
        rw [hd] at hI hadj hnext
        unfold ExcInner at hI
        rcases hI with ⟨-, hb⟩ | ⟨ha, hb⟩
        · right
          rw [hnext]
          unfold ExcInner
          have hr : G.adj b (G.rot b a) := G.rot_adj (G.adj_symm hadj)
          rcases hS b hb _ hr with h | h
          · exact Or.inl ⟨Or.inr hb, h⟩
          · exact Or.inr ⟨hb, h⟩
        · have hb' : b = v := hb
          rw [hb'] at hnext hadj
          rcases hstep a (Or.inr ⟨ha, G.adj_symm hadj⟩) with h | h
          · right; rw [hnext]; unfold ExcInner; exact Or.inl ⟨Or.inl rfl, h⟩
          · left; exact ⟨k + 1 + 1, hnext.trans (congrArg (Prod.mk v) h)⟩
  obtain ⟨N, hN, hNe⟩ := G.dartSeq_periodic huv
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rcases key k with h | h
  · exact h
  · rw [hNe] at h
    unfold ExcInner at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h hv
    · exact absurd h hu
end OuterP
end GNW
end

-- === MOD 101: GNW.DiscOuterList ===
section
open Classical
namespace GNW
namespace OuterP
variable {V : Type*}
public def Tri (Q : List V) (ω p v n : V) : Prop :=
  ∃ j < Q.length, (ω :: Q).getD j ω = p ∧ Q.getD j ω = v ∧ Q.getD (j + 1) ω = n
public def splice (Q P : List V) (i j : ℕ) : List V := Q.take (i + 1) ++ P ++ Q.drop j
section list
variable {Q P : List V} {ω : V}
private lemma gd {l : List V} {n : ℕ} {d : V} (hn : n < l.length) : l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
private lemma gd_none {l : List V} {n : ℕ} {d : V} (hn : l.length ≤ n) : l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn, Option.getD_none]
lemma tri_index {j : ℕ} (hj : j < Q.length) :
    Tri Q ω ((ω :: Q).getD j ω) (Q.getD j ω) (Q.getD (j + 1) ω) :=
  ⟨j, hj, rfl, rfl, rfl⟩
lemma getD_mem {j : ℕ} (hj : j < Q.length) : Q.getD j ω ∈ Q := by
  rw [gd hj]; exact List.getElem_mem hj
lemma tri_mem {p v n : V} (h : Tri Q ω p v n) : v ∈ Q := by
  obtain ⟨j, hj, -, rfl, -⟩ := h
  exact getD_mem hj
lemma exists_index_of_mem {v : V} (h : v ∈ Q) : ∃ j < Q.length, Q.getD j ω = v := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨j, hj, gd hj⟩
lemma index_inj (hQ : Q.Nodup) {j j' : ℕ} (hj : j < Q.length) (hj' : j' < Q.length)
    (h : Q.getD j ω = Q.getD j' ω) : j = j' := by
  rw [gd hj, gd hj'] at h
  exact hQ.getElem_inj_iff.1 h
lemma splice_length {i j : ℕ} (hij : i < j) (hj : j ≤ Q.length) :
    (splice Q P i j).length = i + 1 + P.length + (Q.length - j) := by
  simp only [splice, List.length_append, List.length_take, List.length_drop]
  omega
private lemma splice_getD_le {i j m : ℕ} {d : V} (hm : m ≤ i) (hmQ : m < Q.length) :
    (splice Q P i j).getD m d = Q.getD m d := by
  rw [splice, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]
private lemma splice_getD_ge {i j m : ℕ} {d : V} (hi : i < Q.length) (hm : j ≤ m) :
    (splice Q P i j).getD (i + 1 + P.length + (m - j)) d = Q.getD m d := by
  have hL : (Q.take (i + 1) ++ P).length = i + 1 + P.length := by
    simp only [List.length_append, List.length_take]; omega
  have e : i + 1 + P.length + (m - j) = (Q.take (i + 1) ++ P).length + (m - j) := by rw [hL]
  rw [e, splice, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_drop,
    Nat.add_sub_of_le hm]
private lemma splice_getD_mid {i j k : ℕ} {d : V} (hi : i < Q.length) (hk : k < P.length) :
    (splice Q P i j).getD (i + 1 + k) d = P.getD k d := by
  have hT : (Q.take (i + 1)).length = i + 1 := by simp only [List.length_take]; omega
  have e : i + 1 + k = (Q.take (i + 1)).length + k := by rw [hT]
  rw [e, splice, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
lemma mem_splice {i j : ℕ} {z : V} (h : z ∈ splice Q P i j) : z ∈ Q ∨ z ∈ P := by
  simp only [splice, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (List.mem_of_mem_take h)
  · exact Or.inr h
  · exact Or.inl (List.mem_of_mem_drop h)
lemma mem_splice_of_le {i j l : ℕ} (hl : l ≤ i) (hlQ : l < Q.length) :
    Q.getD l ω ∈ splice Q P i j := by
  rw [gd hlQ]
  have h : Q[l] ∈ Q.take (i + 1) := by
    rw [List.mem_iff_getElem?]
    exact ⟨l, by rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlQ]⟩
  exact List.mem_append_left _ (List.mem_append_left _ h)
lemma mem_splice_of_ge {i j l : ℕ} (hl : j ≤ l) (hlQ : l < Q.length) :
    Q.getD l ω ∈ splice Q P i j := by
  rw [gd hlQ]
  have h : Q[l] ∈ Q.drop j := by
    rw [List.mem_iff_getElem?]
    exact ⟨l - j, by rw [List.getElem?_drop, Nat.add_sub_of_le hl, List.getElem?_eq_getElem hlQ]⟩
  exact List.mem_append_right _ h
lemma mem_splice_of_mem {i j : ℕ} {z : V} (hz : z ∈ P) : z ∈ splice Q P i j :=
  List.mem_append_left _ (List.mem_append_right _ hz)
lemma not_mem_splice (hQ : Q.Nodup) (hP : ∀ z ∈ P, z ∉ Q) {i j l : ℕ} (hl1 : i < l)
    (hl2 : l < j) (hj : j < Q.length) : Q.getD l ω ∉ splice Q P i j := by
  have hlQ : l < Q.length := by omega
  rw [gd hlQ]
  intro hmem
  simp only [splice, List.mem_append] at hmem
  rcases hmem with (h1 | h1) | h1
  · obtain ⟨m, hm, he⟩ := List.getElem_of_mem h1
    rw [List.getElem_take] at he
    have := hQ.getElem_inj_iff.1 he
    simp only [List.length_take] at hm
    omega
  · exact hP _ h1 (List.getElem_mem _)
  · obtain ⟨m, hm, he⟩ := List.getElem_of_mem h1
    rw [List.getElem_drop] at he
    have := hQ.getElem_inj_iff.1 he
    omega
lemma splice_tri_lt {i j l : ℕ} (hij : i < j) (hj : j < Q.length) (hl : l < i) :
    Tri (splice Q P i j) ω ((ω :: Q).getD l ω) (Q.getD l ω) (Q.getD (l + 1) ω) := by
  refine ⟨l, by rw [splice_length hij hj.le]; omega, ?_, splice_getD_le (by omega) (by omega),
    splice_getD_le (by omega) (by omega)⟩
  cases l with
  | zero => rw [List.getD_cons_zero, List.getD_cons_zero]
  | succ l =>
    rw [List.getD_cons_succ, List.getD_cons_succ, splice_getD_le (by omega) (by omega)]
lemma splice_tri_gt {i j l : ℕ} (hij : i < j) (hj : j < Q.length) (hl : j < l)
    (hlQ : l < Q.length) :
    Tri (splice Q P i j) ω ((ω :: Q).getD l ω) (Q.getD l ω) (Q.getD (l + 1) ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i + 1 + P.length + (l - j), by rw [splice_length hij hj.le]; omega, ?_,
    splice_getD_ge hi hl.le, ?_⟩
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have e : i + 1 + P.length + (l' + 1 - j) = (i + 1 + P.length + (l' - j)) + 1 := by omega
    rw [e, List.getD_cons_succ, List.getD_cons_succ, splice_getD_ge hi (by omega)]
  · have e : i + 1 + P.length + (l - j) + 1 = i + 1 + P.length + (l + 1 - j) := by omega
    rw [e, splice_getD_ge hi (by omega)]
lemma splice_tri_i {i j : ℕ} (hij : i < j) (hj : j < Q.length) :
    Tri (splice Q P i j) ω ((ω :: Q).getD i ω) (Q.getD i ω) ((P ++ [Q.getD j ω]).getD 0 ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i, by rw [splice_length hij hj.le]; omega, ?_, splice_getD_le le_rfl hi, ?_⟩
  · cases i with
    | zero => rw [List.getD_cons_zero, List.getD_cons_zero]
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ, splice_getD_le (by omega) (by omega)]
  · cases P with
    | nil =>
      have h := splice_getD_ge (P := []) (j := j) (m := j) (d := ω) hi le_rfl
      rw [List.length_nil, Nat.sub_self, Nat.add_zero, Nat.add_zero] at h
      rw [h, List.nil_append, List.getD_cons_zero]
    | cons p P =>
      have h := splice_getD_mid (P := p :: P) (j := j) (k := 0) (d := ω) hi
        (by simp only [List.length_cons]; omega)
      rw [Nat.add_zero] at h
      rw [h, List.cons_append, List.getD_cons_zero, List.getD_cons_zero]
lemma splice_tri_j {i j : ℕ} (hij : i < j) (hj : j < Q.length) :
    Tri (splice Q P i j) ω (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) (Q.getD j ω)
      (Q.getD (j + 1) ω) := by
  have hi : i < Q.length := by omega
  refine ⟨i + 1 + P.length + (j - j), by rw [splice_length hij hj.le]; omega, ?_,
    splice_getD_ge hi le_rfl, ?_⟩
  · have e : i + 1 + P.length + (j - j) = (i + P.length) + 1 := by omega
    rw [e, List.getD_cons_succ]
    obtain rfl | ⟨P', p, rfl⟩ : P = [] ∨ ∃ P' p, P = P' ++ [p] := by
      rcases List.eq_nil_or_concat P with h | ⟨P', p, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨P', p, by rw [h, List.concat_eq_append]⟩
    · rw [List.length_nil, Nat.add_zero, splice_getD_le le_rfl hi, List.getLast_singleton]
    · have h := splice_getD_mid (P := P' ++ [p]) (j := j) (k := P'.length) (d := ω) hi
        (by simp only [List.length_append, List.length_singleton]; omega)
      have e2 : i + (P' ++ [p]).length = i + 1 + P'.length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [e2, h]
      show _ = ((Q.getD i ω :: P') ++ [p]).getLast (by simp)
      rw [List.getLast_concat]
      all_goals simp
  · have e : i + 1 + P.length + (j - j) + 1 = i + 1 + P.length + (j + 1 - j) := by omega
    rw [e, splice_getD_ge hi (by omega)]
end list
section graph
variable (G : PGraph V) {Q P : List V} {ω a b : V}
lemma getD_zero_of_pathFT (hQ : G.IsPathFT Q a b) : Q.getD 0 ω = a := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hQ.2.1
  exact List.getD_cons_zero
lemma getD_last_of_pathFT (hQ : G.IsPathFT Q a b) : Q.getD (Q.length - 1) ω = b := by
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hQ.2.2, Option.getD_some]
lemma adj_getD_succ (hQ : G.IsPath Q) {l : ℕ} (hl : l + 1 < Q.length) :
    G.adj (Q.getD l ω) (Q.getD (l + 1) ω) := by
  rw [gd (by omega), gd hl]
  exact List.isChain_iff_getElem.1 hQ.2.1 l hl
lemma tri_props (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) {p v n : V} (h : Tri Q ω p v n) :
    G.adj v p ∧ G.adj v n ∧ p ≠ n ∧ v ≠ ω ∧ (p = ω ∨ p ∈ Q) ∧ (n = ω ∨ n ∈ Q) := by
  obtain ⟨j, hj, rfl, rfl, rfl⟩ := h
  have h2 := hQ.two_le_length hab
  have hv : Q.getD j ω ∈ Q := getD_mem hj
  have hvω : Q.getD j ω ≠ ω := fun e => hQω (e ▸ hv)
  have hp : G.adj (Q.getD j ω) ((ω :: Q).getD j ω) ∧
      ((ω :: Q).getD j ω = ω ∨ (ω :: Q).getD j ω ∈ Q) := by
    cases j with
    | zero =>
      rw [List.getD_cons_zero, getD_zero_of_pathFT G hQ]
      exact ⟨G.adj_symm hωa, Or.inl rfl⟩
    | succ j =>
      rw [List.getD_cons_succ]
      exact ⟨G.adj_symm (adj_getD_succ G hQ.1 hj), Or.inr (getD_mem (by omega))⟩
  have hn : G.adj (Q.getD j ω) (Q.getD (j + 1) ω) ∧
      (Q.getD (j + 1) ω = ω ∨ Q.getD (j + 1) ω ∈ Q) := by
    by_cases hj1 : j + 1 < Q.length
    · exact ⟨adj_getD_succ G hQ.1 hj1, Or.inr (getD_mem hj1)⟩
    · have e : j = Q.length - 1 := by omega
      rw [gd_none (l := Q) (n := j + 1) (by omega)]
      refine ⟨?_, Or.inl rfl⟩
      rw [e, getD_last_of_pathFT G hQ]
      exact G.adj_symm hωb
  refine ⟨hp.1, hn.1, ?_, hvω, hp.2, hn.2⟩
  cases j with
  | zero =>
    rw [List.getD_cons_zero]
    intro e
    exact hQω (by rw [e]; exact getD_mem (by omega))
  | succ j =>
    rw [List.getD_cons_succ]
    intro e
    by_cases hj1 : j + 1 + 1 < Q.length
    · have := index_inj hQ.1.nodup (by omega) hj1 e
      omega
    · rw [gd_none (l := Q) (n := j + 1 + 1) (by omega)] at e
      exact hQω (by rw [← e]; exact getD_mem (by omega))
lemma splice_isPathFT (hQ : G.IsPathFT Q a b) {i j : ℕ} (hij : i < j) (hj : j < Q.length)
    (hP : ∀ z ∈ P, z ∈ G.verts ∧ z ∉ Q) (hPnd : P.Nodup)
    (hch : ((Q.getD i ω) :: (P ++ [Q.getD j ω])).IsChain G.adj) :
    G.IsPathFT (splice Q P i j) a b := by
  have hi : i < Q.length := by omega
  have hQnd := hQ.1.nodup
  have htake : Q.take (i + 1) = Q.take i ++ [Q.getD i ω] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, gd hi]; rfl
  have hdrop : Q.drop j = Q.getD j ω :: Q.drop (j + 1) := by
    rw [gd hj]; exact List.drop_eq_getElem_cons hj
  have hsub : List.Sublist (Q.take (i + 1) ++ Q.drop j) Q := by
    have h1 : List.Sublist (Q.drop j) (Q.drop (i + 1)) := by
      have e : Q.drop j = (Q.drop (i + 1)).drop (j - (i + 1)) := by
        rw [List.drop_drop]; congr 1; omega
      rw [e]; exact List.drop_sublist _ _
    have h2 := h1.append_left (Q.take (i + 1))
    rwa [List.take_append_drop] at h2
  have hTD := hQnd.sublist hsub
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [splice_length hij hj.le, List.length_nil] at this
    omega
  · have e : splice Q P i j =
        Q.take i ++ [Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1)) := by
      rw [splice, htake, hdrop]; simp
    have c1 : (Q.take i ++ [Q.getD i ω]).IsChain G.adj := by
      rw [← htake]; exact hQ.1.isChain.subseg (List.take_prefix _ _).isInfix
    have c3 : ((Q.getD i ω :: P) ++ [Q.getD j ω]).IsChain G.adj := by
      rw [List.cons_append]; exact hch
    have c4 : ([Q.getD j ω] ++ Q.drop (j + 1)).IsChain G.adj := by
      rw [List.singleton_append, ← hdrop]
      exact hQ.1.isChain.subseg (List.drop_suffix _ _).isInfix
    have e2 : [Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1)) =
        (Q.getD i ω :: P) ++ [Q.getD j ω] ++ Q.drop (j + 1) := by simp
    have c2 : ([Q.getD i ω] ++ ((P ++ [Q.getD j ω]) ++ Q.drop (j + 1))).IsChain G.adj := by
      rw [e2]; exact c3.append_overlap c4 (List.cons_ne_nil _ _)
    rw [e]; exact c1.append_overlap c2 (List.cons_ne_nil _ _)
  · obtain ⟨hT, hD, hTDd⟩ := List.nodup_append.1 hTD
    rw [splice, List.nodup_append, List.nodup_append]
    refine ⟨⟨hT, hPnd, ?_⟩, hD, ?_⟩
    · intro x hx y hy e
      subst e
      exact (hP x hy).2 (List.mem_of_mem_take hx)
    · intro x hx y hy e
      subst e
      rcases List.mem_append.1 hx with hx | hx
      · exact hTDd x hx x hy rfl
      · exact (hP x hx).2 (List.mem_of_mem_drop hy)
  · intro z hz
    rcases mem_splice hz with hz | hz
    · exact hQ.mem_verts hz
    · exact (hP z hz).1
  · simp [splice, List.head?_take, hQ.2.1]
  · simp [splice, List.getLast?_drop, hQ.2.2, Nat.not_le.2 hj]
lemma reachIn_firstHit {A B : Set V} {x y : V} (h : G.ReachIn A x y) (hx : x ∉ B) :
    G.ReachIn {z | z ∈ A ∧ z ∉ B} x y ∨
      ∃ z w, G.ReachIn {z | z ∈ A ∧ z ∉ B} x z ∧ z ∉ B ∧ G.adj z w ∧ w ∈ A ∧ w ∈ B := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail c d _ hcd ih =>
    rcases ih with ih | ih
    · have hc : c ∉ B := by
        by_cases hxc : x = c
        · exact hxc ▸ hx
        · exact (show c ∈ A ∧ c ∉ B from (G.reachIn_mem_right ih hxc).1).2
      by_cases hd : d ∈ B
      · exact Or.inr ⟨c, d, ih, hc, hcd.1, hcd.2.2, hd⟩
      · exact Or.inl (Relation.ReflTransGen.tail ih ⟨hcd.1, ⟨hcd.2.1, hc⟩, ⟨hcd.2.2, hd⟩⟩)
    · exact Or.inr ih
lemma reachIn_restrict {A B : Set V} {x y : V} (h : G.ReachIn A x y) (hx : x ∈ B)
    (hB : ∀ z ∈ A, G.ReachIn A x z → z ∈ B) : G.ReachIn B x y := by
  unfold PGraph.ReachIn at h hB ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hxc hcd ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨hcd.1, hB c hcd.2.1 hxc, hB d hcd.2.2 (Relation.ReflTransGen.tail hxc hcd)⟩
lemma iff_of_reachIn {A : Set V} (s : V → Prop)
    (hs : ∀ u w, G.adj u w → u ∈ A → w ∈ A → (s u ↔ s w)) {x y : V} (h : G.ReachIn A x y) :
    s x ↔ s y := by
  unfold PGraph.ReachIn at h
  induction h with
  | refl => exact Iff.rfl
  | @tail c d _ hcd ih => exact ih.trans (hs c d hcd.1 hcd.2.1 hcd.2.2)
end graph
end OuterP
end GNW
end

-- === MOD 102: GNW.DiscOuterSides ===
section
open Classical
namespace GNW
namespace OuterP
variable {V : Type*} (G : PGraph V) (ω a b : V)
public def Free : Prop :=
  ∀ x ∈ G.verts, x ≠ ω → ∃ w, G.adj ω w ∧ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω} w x
public structure IsSide (Q : List V) (s : V → Prop) : Prop where
  adj_iff : ∀ u w, G.adj u w → u ∉ Q → u ≠ ω → w ∉ Q → w ≠ ω → (s u ↔ s w)
  arc : ∀ p v n, Tri Q ω p v n → ∀ w, G.adj v w → w ∉ Q → w ≠ ω →
    (G.InArc v p n w → s w) ∧ (G.InArc v n p w → ¬ s w)
  at_ω : ∀ w, G.adj ω w → w ∉ Q → (G.InArc ω b a w → s w) ∧ (G.InArc ω a b w → ¬ s w)
  face : ∀ x, G.OnFace a ω x → x ∉ Q → x ≠ ω → ¬ s x
section idx
private lemma cycAt_eq_getD (C : List V) (h : C ≠ []) (k : ℕ) (d : V) :
    PGraph.cycAt C h k = C.getD (k % C.length) d := by
  unfold PGraph.cycAt
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil h)), Option.getD_some]
  rfl
private lemma rev_getD (Q : List V) (ω : V) {i : ℕ} (hi : i < Q.length) :
    (ω :: Q.reverse).getD (i + 1) ω = Q.getD (Q.length - 1 - i) ω := by
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_reverse hi]
private lemma cyc_Q (Q : List V) (ω : V) (h : ω :: Q.reverse ≠ []) {k j : ℕ} (hj : j < Q.length)
    (hk : k % (Q.length + 1) = Q.length - j) : PGraph.cycAt (ω :: Q.reverse) h k = Q.getD j ω := by
  rw [cycAt_eq_getD _ h k ω, List.length_cons, List.length_reverse, hk]
  obtain ⟨i, hi⟩ : ∃ i, Q.length - j = i + 1 := ⟨Q.length - j - 1, by omega⟩
  rw [hi, rev_getD Q ω (by omega)]
  congr 1
  omega
private lemma cyc_ω (Q : List V) (ω : V) (h : ω :: Q.reverse ≠ []) {k : ℕ}
    (hk : k % (Q.length + 1) = 0) : PGraph.cycAt (ω :: Q.reverse) h k = ω := by
  rw [cycAt_eq_getD _ h k ω, List.length_cons, List.length_reverse, hk, List.getD_cons_zero]
end idx
theorem exists_isSide {Q : List V} (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hωa : G.adj ω a)
    (hωb : G.adj ω b) (hab : a ≠ b) : ∃ s, IsSide G ω a b Q s := by
  have hL : 2 ≤ Q.length := hQ.two_le_length hab
  have hlen : (ω :: Q.reverse).length = Q.length + 1 := by simp
  have hωr : ω ∉ Q.reverse := by rwa [List.mem_reverse]
  have hP : G.IsPathFT (ω :: Q.reverse) ω a := hQ.reverse.cons hωb hωr
  have hC : G.IsCycle (ω :: Q.reverse) :=
    ⟨hP.1, by rw [hlen]; omega, ω, a, hP.2.1, hP.2.2, G.adj_symm hωa⟩
  obtain ⟨side, h1, h2, -, h4⟩ := G.cycle_sides hC
  have notC : ∀ u, u ∉ Q → u ≠ ω → u ∉ ω :: Q.reverse := by
    intro u hu hu' hmem
    rcases List.mem_cons.1 hmem with h | h
    · exact hu' h
    · exact hu (List.mem_reverse.1 h)
  have hb1 : Q.getD (Q.length - 1) ω = b := getD_last_of_pathFT G hQ
  have ha0 : Q.getD 0 ω = a := getD_zero_of_pathFT G hQ
  refine ⟨side, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro u w huw hu hu' hw hw'
    exact h1 u w huw (notC u hu hu') (notC w hw hw')
  · rintro p v n ⟨j, hj, hp, hv, hn⟩ w hvw hwQ hwω
    have ek : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length - j) = v := by
      rw [cyc_Q Q ω hC.1.1 hj (Nat.mod_eq_of_lt (by omega)), hv]
    have ek1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length - j + 1) = p := by
      rcases j with _ | j
      · rw [cyc_ω Q ω hC.1.1 (by rw [Nat.sub_zero]; exact Nat.mod_self _), ← hp,
          List.getD_cons_zero]
      · rw [cyc_Q Q ω hC.1.1 (j := j) (by omega) ((Nat.mod_eq_of_lt (by omega)).trans (by omega)),
          ← hp, List.getD_cons_succ]
    have ek2 : PGraph.cycAt (ω :: Q.reverse) hC.1.1
        (Q.length - j + (ω :: Q.reverse).length - 1) = n := by
      by_cases hjL : j + 1 = Q.length
      · rw [cyc_ω Q ω hC.1.1 (by
            rw [hlen, show Q.length - j + (Q.length + 1) - 1 = Q.length + 1 by omega]
            exact Nat.mod_self _), ← hn, hjL, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (le_refl _), Option.getD_none]
      · rw [cyc_Q Q ω hC.1.1 (j := j + 1) (by omega) (by
            rw [hlen, show Q.length - j + (Q.length + 1) - 1 = (Q.length - (j + 1)) + (Q.length + 1) by
                omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]), hn]
    have := h2 (Q.length - j) w (by rw [ek]; exact hvw) (notC w hwQ hwω)
    rw [ek, ek1, ek2] at this
    exact this
  · intro w hw hwQ
    have hwC : w ∉ ω :: Q.reverse := notC w hwQ (G.adj_ne hw).symm
    have e0 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 0 = ω := cyc_ω Q ω hC.1.1 (Nat.zero_mod _)
    have e1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (0 + 1) = b := by
      rw [cyc_Q Q ω hC.1.1 (j := Q.length - 1) (by omega)
        ((Nat.mod_eq_of_lt (by omega)).trans (by omega)), hb1]
    have e2 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (0 + (ω :: Q.reverse).length - 1) = a := by
      rw [cyc_Q Q ω hC.1.1 (j := 0) (by omega)
        (by rw [hlen]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)), ha0]
    have := h2 0 w (by rw [e0]; exact hw) hwC
    rw [e0, e1, e2] at this
    exact this
  · intro x hx hxQ hxω
    have eL : PGraph.cycAt (ω :: Q.reverse) hC.1.1 Q.length = a := by
      rw [cyc_Q Q ω hC.1.1 (j := 0) (by omega) ((Nat.mod_eq_of_lt (by omega)).trans (by omega)),
        ha0]
    have eL1 : PGraph.cycAt (ω :: Q.reverse) hC.1.1 (Q.length + 1) = ω :=
      cyc_ω Q ω hC.1.1 (Nat.mod_self _)
    exact h4 Q.length x (by rw [eL, eL1]; exact hx) (notC x hxQ hxω)
public noncomputable def sideOf (Q : List V) : V → Prop :=
  if h : ∃ s, IsSide G ω a b Q s then Classical.choose h else fun _ => True
lemma sideOf_spec {Q : List V} (h : ∃ s, IsSide G ω a b Q s) :
    IsSide G ω a b Q (sideOf G ω a b Q) := by
  unfold sideOf
  rw [dif_pos h]
  exact Classical.choose_spec h
public noncomputable def inSet (Q : List V) (s : V → Prop) : Finset V :=
  G.verts.filter fun x => x ≠ ω ∧ x ∉ Q ∧ ¬ s x
lemma mem_inSet {Q : List V} {s : V → Prop} {x : V} :
    x ∈ inSet G ω Q s ↔ x ∈ G.verts ∧ x ≠ ω ∧ x ∉ Q ∧ ¬ s x := by
  unfold inSet
  rw [Finset.mem_filter]
section derived
variable {G ω a b} {Q : List V} {s : V → Prop}
lemma IsSide.omega_nbr (hs : IsSide G ω a b Q s) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) (hrot : G.rot ω a = b) (ha : a ∈ Q) (hb : b ∈ Q) {w : V} (hw : G.adj ω w)
    (hwQ : w ∉ Q) : s w := by
  have hwa : w ≠ a := fun h => hwQ (by rw [h]; exact ha)
  have hwb : w ≠ b := fun h => hwQ (by rw [h]; exact hb)
  rcases inArc_dich hωb hωa hw (Ne.symm hab) hwb hwa with h | h
  · exact (hs.at_ω w hw hwQ).1 h
  · exact absurd h (not_inArc_of_rot_eq hrot)
lemma IsSide.inArc_of_not (hs : IsSide G ω a b Q s) (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q)
    (hωa : G.adj ω a) (hωb : G.adj ω b) (hab : a ≠ b) {p v n w : V} (ht : Tri Q ω p v n)
    (hw : G.adj v w) (hwQ : w ∉ Q) (hwω : w ≠ ω) (hns : ¬ s w) : G.InArc v n p w := by
  obtain ⟨hvp, hvn, hpn, -, hp, hn⟩ := tri_props G hQ hQω hωa hωb hab ht
  have hwp : w ≠ p := by
    rintro rfl
    rcases hp with h | h
    · exact hwω h
    · exact hwQ h
  have hwn : w ≠ n := by
    rintro rfl
    rcases hn with h | h
    · exact hwω h
    · exact hwQ h
  rcases inArc_dich hvn hvp hw (Ne.symm hpn) hwn hwp with h | h
  · exact h
  · exact absurd ((hs.arc p v n ht w hw hwQ hwω).1 h) hns
lemma IsSide.iff_of_reachIn (hs : IsSide G ω a b Q s) {A : Set V} (hA : ∀ z ∈ A, z ∉ Q ∧ z ≠ ω)
    {x y : V} (h : G.ReachIn A x y) : s x ↔ s y :=
  _root_.GNW.OuterP.iff_of_reachIn G s
    (fun u w huw hu hw => hs.adj_iff u w huw (hA u hu).1 (hA u hu).2 (hA w hw).1 (hA w hw).2) h
end derived
end OuterP
end GNW
end

-- === MOD 103: GNW.DiscOuterShort ===
section
open Classical
namespace GNW
namespace OuterP
variable {V : Type*} {G : PGraph V} {ω a b : V}
private lemma shortcut_seg {Q : List V} {t : V → Prop} {i j : ℕ}
    (hstep : ∀ l, i < l → l + 1 < j → (t (Q.getD l ω) ↔ t (Q.getD (l + 1) ω))) :
    ∀ l, i < l → l < j → (t (Q.getD l ω) ↔ t (Q.getD (i + 1) ω)) := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ m ih =>
    intro h1 h2
    rcases Nat.lt_or_ge i m with hm | hm
    · exact (hstep m hm h2).symm.trans (ih hm (by omega))
    · have hmi : m = i := by omega
      subst hmi
      exact Iff.rfl
theorem shortcut (hfree : Free G ω) (hrot : G.rot ω a = b) (hωa : G.adj ω a) (hωb : G.adj ω b)
    (hab : a ≠ b) {Q P : List V} {i j : ℕ} {s s' : V → Prop}
    (hQ : G.IsPathFT Q a b) (hQω : ω ∉ Q) (hs : IsSide G ω a b Q s)
    (hij : i < j) (hj : j < Q.length)
    (hQ' : G.IsPathFT (splice Q P i j) a b) (hQ'ω : ω ∉ splice Q P i j)
    (hs' : IsSide G ω a b (splice Q P i j) s')
    (hP : ∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z) (hPnd : P.Nodup)
    (hne : P ≠ [] ∨ i + 2 ≤ j)
    (harc : G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
        ((P ++ [Q.getD j ω]).getD 0 ω) ∨
      G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
        (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))) :
    2 * (inSet G ω (splice Q P i j) s').card + (splice Q P i j).length <
      2 * (inSet G ω Q s).card + Q.length := by
  have hnd : Q.Nodup := hQ.1.2.2.1
  have hPQ : ∀ z ∈ P, z ∉ Q := fun z hz => (hP z hz).2.2.1
  have hi : i < Q.length := by omega
  have hqω : ∀ l, l < Q.length → Q.getD l ω ≠ ω := by
    intro l hl h
    have hm := getD_mem (ω := ω) hl
    rw [h] at hm
    exact hQω hm
  have hin : ∀ l, i < l → l < j → Q.getD l ω ∉ splice Q P i j :=
    fun l h1 h2 => not_mem_splice hnd hPQ h1 h2 hj
  have hpvj : (ω :: Q).getD j ω = Q.getD (j - 1) ω := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp
  have ti := tri_props G hQ hQω hωa hωb hab (tri_index (ω := ω) hi)
  have tj := tri_props G hQ hQω hωa hωb hab (tri_index (ω := ω) hj)
  have ti' := tri_props G hQ' hQ'ω hωa hωb hab (splice_tri_i (P := P) (ω := ω) hij hj)
  have tj' := tri_props G hQ' hQ'ω hωa hωb hab (splice_tri_j (P := P) (ω := ω) hij hj)
  have step1 : i + 2 ≤ j → ∀ l, i < l → l < j → s' (Q.getD l ω) := by
    intro hij2
    have hseg := shortcut_seg (Q := Q) (ω := ω) (t := s') (i := i) (j := j) (fun l h1 h2 =>
      hs'.adj_iff _ _ (adj_getD_succ G hQ.1 (by omega)) (hin l h1 (by omega))
        (hqω l (by omega)) (hin (l + 1) (by omega) h2) (hqω (l + 1) (by omega)))
    have hseed : s' (Q.getD (i + 1) ω) := by
      rcases harc with h | h
      · have h' := inArc_rotl ti.2.1 ti.1 (Ne.symm ti.2.2.1) h
        exact (hs'.arc _ _ _ (splice_tri_i hij hj) _ ti.2.1 (hin (i + 1) (by omega) (by omega))
          (hqω (i + 1) (by omega))).1 h'
      · have h' := inArc_rotr tj.2.1 tj.1 (Ne.symm tj.2.2.1) h
        have hpQ' : (ω :: Q).getD j ω ∉ splice Q P i j := by
          rw [hpvj]; exact hin (j - 1) (by omega) (by omega)
        have hpω : (ω :: Q).getD j ω ≠ ω := by
          rw [hpvj]; exact hqω (j - 1) (by omega)
        have := (hs'.arc _ _ _ (splice_tri_j hij hj) _ tj.1 hpQ' hpω).1 h'
        rw [hpvj] at this
        exact (hseg (j - 1) (by omega) (by omega)).1 this
    intro l h1 h2
    exact (hseg l h1 h2).2 hseed
  have hki_mem : P ≠ [] → (P ++ [Q.getD j ω]).getD 0 ω ∈ P := by
    intro hPne
    obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil hPne
    simp
  have hkj_mem : P ≠ [] → ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) ∈ P := by
    intro hPne
    rw [List.getLast_cons hPne]
    exact List.getLast_mem _
  have harc_i : P ≠ [] → G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
      ((P ++ [Q.getD j ω]).getD 0 ω) := by
    intro hPne
    have hk := hP _ (hki_mem hPne)
    exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hi) ti'.2.1 hk.2.2.1 hk.2.1 hk.2.2.2
  have harc_j : P ≠ [] → G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
      (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) := by
    intro hPne
    have hk := hP _ (hkj_mem hPne)
    exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hj) tj'.1 hk.2.2.1 hk.2.1 hk.2.2.2
  have step2i : ∀ w, G.InArc (Q.getD i ω) ((P ++ [Q.getD j ω]).getD 0 ω) ((ω :: Q).getD i ω) w →
      G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω) w := by
    intro w hw
    by_cases hk : G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
        ((P ++ [Q.getD j ω]).getD 0 ω)
    · exact inArc_sub_right ti.2.1 ti.1 (Ne.symm ti.2.2.1) hk hw
    · exfalso
      have hP0 : P = [] := by
        by_contra hPne
        exact hk (harc_i hPne)
      have hij2 : i + 2 ≤ j := by
        rcases hne with h | h
        · exact absurd hP0 h
        · exact h
      have hki : (P ++ [Q.getD j ω]).getD 0 ω = Q.getD j ω := by
        subst hP0; simp
      have hwy : (P ++ [Q.getD j ω]).getD 0 ω ≠ Q.getD (i + 1) ω := by
        rw [hki]
        intro h
        have := index_inj hnd hj (by omega) h
        omega
      rcases inArc_dich ti.1 ti.2.1 ti'.2.1 ti.2.2.1 (Ne.symm ti'.2.2.1) hwy with h1 | h1
      · have h2 := inArc_rotr ti.1 ti.2.1 ti.2.2.1 h1
        have h3 := (hs'.arc _ _ _ (splice_tri_i hij hj) _ ti.2.1 (hin (i + 1) (by omega)
          (by omega)) (hqω (i + 1) (by omega))).2 h2
        exact h3 (step1 hij2 (i + 1) (by omega) (by omega))
      · exact hk h1
  have step2j : ∀ w, G.InArc (Q.getD j ω) (Q.getD (j + 1) ω)
      (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _)) w →
      G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω) w := by
    intro w hw
    by_cases hk : G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
        (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))
    · exact inArc_sub_left tj.2.1 tj.1 (Ne.symm tj.2.2.1) hk hw
    · exfalso
      have hP0 : P = [] := by
        by_contra hPne
        exact hk (harc_j hPne)
      have hij2 : i + 2 ≤ j := by
        rcases hne with h | h
        · exact absurd hP0 h
        · exact h
      have hkj : ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) = Q.getD i ω := by
        subst hP0; simp
      have hwx : ((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _) ≠ (ω :: Q).getD j ω := by
        rw [hkj, hpvj]
        intro h
        have := index_inj hnd hi (by omega) h
        omega
      rcases inArc_dich tj.1 tj.2.1 tj'.1 tj.2.2.1 hwx tj'.2.2.1 with h1 | h1
      · have h2 := inArc_rotl tj.1 tj.2.1 tj.2.2.1 h1
        have hpQ' : (ω :: Q).getD j ω ∉ splice Q P i j := by
          rw [hpvj]; exact hin (j - 1) (by omega) (by omega)
        have hpω : (ω :: Q).getD j ω ≠ ω := by
          rw [hpvj]; exact hqω (j - 1) (by omega)
        have h3 := (hs'.arc _ _ _ (splice_tri_j hij hj) _ tj.1 hpQ' hpω).2 h2
        rw [hpvj] at h3
        exact h3 (step1 hij2 (j - 1) (by omega) (by omega))
      · exact hk h1
  have ha' : a ∈ splice Q P i j := List.mem_of_mem_head? hQ'.2.1
  have hb' : b ∈ splice Q P i j := List.mem_of_getLast? hQ'.2.2
  have step3 : ∀ x ∈ inSet G ω (splice Q P i j) s', x ∈ inSet G ω Q s ∧ x ∉ P := by
    intro x hx
    rw [mem_inSet] at hx
    obtain ⟨hxv, hxω, hxQ', hxs'⟩ := hx
    have hxP : x ∉ P := fun h => hxQ' (mem_splice_of_mem h)
    have hxQ : x ∉ Q := by
      intro h
      obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) h
      rcases Nat.lt_or_ge i l with h1 | h1
      · rcases Nat.lt_or_ge l j with h2 | h2
        · exact hxs' (step1 (by omega) l h1 h2)
        · exact hxQ' (mem_splice_of_ge h2 hl)
      · exact hxQ' (mem_splice_of_le h1 hl)
    refine ⟨(mem_inSet G ω).2 ⟨hxv, hxω, hxQ, ?_⟩, hxP⟩
    intro hsx
    obtain ⟨w, hωw, hwx⟩ := hfree x hxv hxω
    have hxw := G.reachIn_symm hwx
    have hxB : x ∉ {z | z ∈ Q ∨ z ∈ P} := fun h => h.elim hxQ hxP
    have hA'Q : ∀ z ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}},
        z ∉ Q ∧ z ≠ ω := by
      intro z hz
      exact ⟨fun h => hz.2 (Or.inl h), hz.1.2⟩
    have hA'Q' : ∀ z ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}},
        z ∉ splice Q P i j ∧ z ≠ ω := by
      intro z hz
      refine ⟨fun h => hz.2 (mem_splice h), hz.1.2⟩
    have hxA' : x ∈ {z | z ∈ {z | z ∈ G.verts ∧ z ≠ ω} ∧ z ∉ {z | z ∈ Q ∨ z ∈ P}} :=
      ⟨⟨hxv, hxω⟩, hxB⟩
    rcases reachIn_firstHit G hxw hxB with h | ⟨y, z, hxy, hyB, hyz, hzA, hzB⟩
    · have hwA' := G.reachIn_mem_of_mem h hxA'
      have hws' := hs'.omega_nbr hωa hωb hab hrot ha' hb' hωw (hA'Q' w hwA').1
      exact hxs' ((hs'.iff_of_reachIn hA'Q' h).2 hws')
    · have hyA' := G.reachIn_mem_of_mem hxy hxA'
      have hsy : s y := (hs.iff_of_reachIn hA'Q hxy).1 hsx
      have hns'y : ¬ s' y := fun h => hxs' ((hs'.iff_of_reachIn hA'Q' hxy).2 h)
      have hyQ : y ∉ Q := (hA'Q y hyA').1
      have hyω : y ≠ ω := (hA'Q y hyA').2
      have hyQ' : y ∉ splice Q P i j := (hA'Q' y hyA').1
      have hcmp : ∀ l (p' n' : V), l < Q.length → Tri (splice Q P i j) ω p' (Q.getD l ω) n' →
          G.adj (Q.getD l ω) y →
          (∀ w, G.InArc (Q.getD l ω) n' p' w →
            G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w) → ¬ s y :=
        fun l p' n' hl ht hadj hsub =>
          (hs.arc _ _ _ (tri_index hl) y hadj hyQ hyω).2
            (hsub y (hs'.inArc_of_not hQ' hQ'ω hωa hωb hab ht hadj hyQ' hyω hns'y))
      rcases hzB with hzQ | hzP
      · obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
        have hadj : G.adj (Q.getD l ω) y := G.adj_symm hyz
        rcases lt_trichotomy l i with h1 | h1 | h1
        · exact hcmp l _ _ hl (splice_tri_lt hij hj h1) hadj (fun _ h => h) hsy
        · subst h1
          exact hcmp l _ _ hl (splice_tri_i hij hj) hadj step2i hsy
        · rcases lt_trichotomy l j with h2 | h2 | h2
          · have hzQ' := not_mem_splice (ω := ω) hnd hPQ h1 h2 hj
            have hiff := hs'.adj_iff y _ hyz hyQ' hyω hzQ' hzA.2
            exact hns'y (hiff.2 (step1 (by omega) l h1 h2))
          · subst h2
            exact hcmp l _ _ hl (splice_tri_j hij hj) hadj step2j hsy
          · exact hcmp l _ _ hl (splice_tri_gt hij hj h2 hl) hadj (fun _ h => h) hsy
      · have hz := hP z hzP
        exact hz.2.2.2 ((hs.adj_iff y z hyz hyQ hyω hz.2.2.1 hz.2.1).1 hsy)
  have hsub : inSet G ω (splice Q P i j) s' ⊆ inSet G ω Q s \ P.toFinset := by
    intro x hx
    obtain ⟨h1, h2⟩ := step3 x hx
    exact Finset.mem_sdiff.2 ⟨h1, by simpa using h2⟩
  have hPsub : P.toFinset ⊆ inSet G ω Q s := by
    intro z hz
    rw [List.mem_toFinset] at hz
    exact (mem_inSet G ω).2 (hP z hz)
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hPsub, List.toFinset_card_of_nodup hPnd] at hc1
  have hc2 := Finset.card_le_card hPsub
  rw [List.toFinset_card_of_nodup hPnd] at hc2
  rw [splice_length hij hj.le]
  have hpos : 0 < P.length ∨ i + 2 ≤ j := by
    rcases hne with h | h
    · exact Or.inl (List.length_pos_iff.2 h)
    · exact Or.inr h
  omega
end OuterP
end GNW
end

-- === MOD 104: GNW.DiscOuterCore ===
section
open Classical
namespace GNW
namespace OuterP
variable {V : Type*}
public noncomputable def delSub (G : PGraph V) (Pd : Finset V) : G.SubData where
  W := G.verts \ Pd
  K := fun u v => G.adj u v ∧ u ∈ G.verts \ Pd ∧ v ∈ G.verts \ Pd
  K_symm := fun ⟨h, hu, hv⟩ => ⟨G.adj_symm h, hv, hu⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := Finset.sdiff_subset
variable {G : PGraph V} {ω a b : V}
public def Adm (G : PGraph V) (ω a b : V) (W Q : List V) : Prop :=
  G.IsPathFT Q a b ∧ ω ∉ Q ∧ ∀ x ∈ Q, x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
    ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x
public noncomputable def mu (G : PGraph V) (ω a b : V) (Q : List V) : ℕ :=
  2 * (inSet G ω Q (sideOf G ω a b Q)).card + Q.length
lemma memAvoid {A : List V} {z : V} :
    z ∈ {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ A} ↔ (z ∈ G.verts ∧ z ≠ ω ∧ z ∉ A) := Iff.rfl
lemma getD_length_eq (Q : List V) (ω : V) : Q.getD Q.length ω = ω := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_refl _)]
  rfl
lemma getD_cons_pos {Q : List V} {ω : V} {j : ℕ} (hj : 0 < j) :
    (ω :: Q).getD j ω = Q.getD (j - 1) ω := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp
lemma getD_reverse_eq {Q : List V} {ω : V} {k : ℕ} (hk : k < Q.length) :
    Q.reverse.getD k ω = Q.getD (Q.length - 1 - k) ω := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hk]
lemma inSet_far (hrot : G.rot ω a = b) (hωa : G.adj ω a) (hωb : G.adj ω b) (hab : a ≠ b)
    {W : List V} (hWt : ∀ w, G.adj ω w → w ≠ a → w ≠ b → w ∉ W) {Q : List V}
    (hQ : G.IsPathFT Q a b)
    (hQW : ∀ x ∈ Q, x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
      ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x)
    {s : V → Prop} (hs : IsSide G ω a b Q s) {x : V} (hx : x ∈ inSet G ω Q s) :
    x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
      ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x := by
  obtain ⟨-, -, -, hns⟩ := (mem_inSet G ω).1 hx
  right
  intro w hw hwa hwb hr
  have hwQ : w ∉ Q := by
    intro hwQ
    rcases hQW w hwQ with h | h
    · exact hWt w hw hwa hwb h
    · exact h w hw hwa hwb Relation.ReflTransGen.refl
  have hr' : G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} w x := by
    refine reachIn_restrict G hr (memAvoid.2 ⟨G.adj_mem' hw, (G.adj_ne hw).symm, hwQ⟩) ?_
    intro z hz hwz
    obtain ⟨hzv, hzω, hzW⟩ := memAvoid.1 hz
    refine memAvoid.2 ⟨hzv, hzω, fun hzQ => ?_⟩
    rcases hQW z hzQ with h | h
    · exact hzW h
    · exact h w hw hwa hwb hwz
  have hsw : s w := hs.omega_nbr hωa hωb hab hrot hQ.first_mem hQ.last_mem hw hwQ
  exact hns ((hs.iff_of_reachIn (fun z hz => ⟨(memAvoid.1 hz).2.2, (memAvoid.1 hz).2.1⟩) hr').1 hsw)
theorem outerCore (hfree : Free G ω) (hrot : G.rot ω a = b) (hωa : G.adj ω a)
    (hωb : G.adj ω b) (hab : a ≠ b) {W : List V} (hW : G.IsPathFT W a b) (hWω : ω ∉ W)
    (hWt : ∀ w, G.adj ω w → w ≠ a → w ≠ b → w ∉ W) :
    ∃ (Q : List V) (Pd : Finset V),
      G.IsPathFT Q a b ∧ ω ∉ Q ∧
      (∀ x, (x ∈ Q ∨ x ∈ Pd) → x ∈ W ∨ ∀ w, G.adj ω w → w ≠ a → w ≠ b →
          ¬ G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ W} w x) ∧
      (∀ x ∈ Pd, x ∈ G.verts ∧ x ≠ ω ∧ x ∉ Q) ∧
      (∀ w, G.adj ω w → w ∉ Pd) ∧
      (∀ x ∈ Pd, ∃ r ∈ Q, ∀ y, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
          y ∈ Pd ∧ ∀ z, G.adj y z → z ∈ Pd ∨ z = r) ∧
      (∀ x ∈ Q, G.OnFace a ω x) ∧
      (∀ x, G.OnFace a ω x → x ≠ ω → x ∈ Q ∨ x ∈ Pd) ∧
      (∀ k < Q.length, (G.restrict (delSub G Pd)).faceSeq a ω (k + 2) = Q.reverse.getD k ω) ∧
      (G.restrict (delSub G Pd)).dartSeq a ω (Q.length + 1) = (a, ω) := by
  classical
  have hex : ∃ n, ∃ Q, Adm G ω a b W Q ∧ mu G ω a b Q = n :=
    ⟨_, W, ⟨hW, hWω, fun x hx => Or.inl hx⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, hQω, hQW⟩, hQmu⟩ := Nat.find_spec hex
  have hmin : ∀ Q', Adm G ω a b W Q' → ¬ mu G ω a b Q' < mu G ω a b Q := by
    intro Q' h' hlt
    rw [hQmu] at hlt
    exact Nat.find_min hex hlt ⟨Q', h', rfl⟩
  have hs : IsSide G ω a b Q (sideOf G ω a b Q) :=
    sideOf_spec G ω a b (exists_isSide G ω a b hQ hQω hωa hωb hab)
  set s := sideOf G ω a b Q with hs_def
  have haQ : a ∈ Q := hQ.first_mem
  have hbQ : b ∈ Q := hQ.last_mem
  have hL2 : 2 ≤ Q.length := hQ.two_le_length hab
  have hωv : ω ∈ G.verts := G.adj_mem hωa
  have hQnd : Q.Nodup := hQ.isPath.nodup
  have hQ0 : Q.getD 0 ω = a := getD_zero_of_pathFT G hQ
  have hQL : Q.getD (Q.length - 1) ω = b := getD_last_of_pathFT G hQ
  have hQLω : Q.getD Q.length ω = ω := getD_length_eq Q ω
  have hshort : ∀ (P : List V) (i j : ℕ), i < j → j < Q.length →
      G.IsPathFT (splice Q P i j) a b →
      (∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z) → P.Nodup → (P ≠ [] ∨ i + 2 ≤ j) →
      (G.InArc (Q.getD i ω) (Q.getD (i + 1) ω) ((ω :: Q).getD i ω)
          ((P ++ [Q.getD j ω]).getD 0 ω) ∨
        G.InArc (Q.getD j ω) (Q.getD (j + 1) ω) ((ω :: Q).getD j ω)
          (((Q.getD i ω) :: P).getLast (List.cons_ne_nil _ _))) → False := by
    intro P i j hij hj hQ' hP hPnd hne harc
    have hQ'ω : ω ∉ splice Q P i j := by
      intro h
      rcases mem_splice h with h | h
      · exact hQω h
      · exact (hP ω h).2.1 rfl
    have hadm : Adm G ω a b W (splice Q P i j) := by
      refine ⟨hQ', hQ'ω, fun x hx => ?_⟩
      rcases mem_splice hx with h | h
      · exact hQW x h
      · exact inSet_far hrot hωa hωb hab hWt hQ hQW hs ((mem_inSet G ω).2 (hP x h))
    have hs' := sideOf_spec G ω a b (exists_isSide G ω a b hQ' hQ'ω hωa hωb hab)
    refine hmin _ hadm ?_
    unfold mu
    exact shortcut hfree hrot hωa hωb hab hQ hQω hs hij hj hQ' hQ'ω hs' hP hPnd hne harc
  have htri : ∀ l < Q.length, G.adj (Q.getD l ω) ((ω :: Q).getD l ω) ∧
      G.adj (Q.getD l ω) (Q.getD (l + 1) ω) ∧ (ω :: Q).getD l ω ≠ Q.getD (l + 1) ω ∧
      Q.getD l ω ≠ ω ∧ ((ω :: Q).getD l ω = ω ∨ (ω :: Q).getD l ω ∈ Q) ∧
      (Q.getD (l + 1) ω = ω ∨ Q.getD (l + 1) ω ∈ Q) :=
    fun l hl => tri_props G hQ hQω hωa hωb hab (tri_index hl)
  have hM1 : ∀ l < Q.length, ∀ w, G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w →
      w ∉ Q ∧ w ≠ ω := by
    intro l hl w hw
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    have hwadj : G.adj (Q.getD l ω) w := inArc_adj hvn hw
    have hwn : w ≠ Q.getD (l + 1) ω := inArc_ne_left hvn hvp hpn.symm hw
    have hwp : w ≠ (ω :: Q).getD l ω := inArc_ne_right hw
    have hwω : w ≠ ω := by
      intro hw0
      rw [hw0] at hwadj hwn hwp
      have hv : Q.getD l ω = a ∨ Q.getD l ω = b := by
        by_contra hc
        push_neg at hc
        rcases hQW _ (getD_mem hl) with h | h
        · exact hWt _ (G.adj_symm hwadj) hc.1 hc.2 h
        · exact h _ (G.adj_symm hwadj) hc.1 hc.2 Relation.ReflTransGen.refl
      rcases hv with hv | hv
      · have h0 : l = 0 := index_inj hQnd hl (by omega) (hv.trans hQ0.symm)
        subst h0
        exact hwp (by simp)
      · have h0 : l = Q.length - 1 := index_inj hQnd hl (by omega) (hv.trans hQL.symm)
        apply hwn
        rw [h0, Nat.sub_add_cancel (by omega), hQLω]
    refine ⟨fun hwQ => ?_, hwω⟩
    obtain ⟨i, hi, rfl⟩ := exists_index_of_mem (ω := ω) hwQ
    have hil : i ≠ l := by
      rintro rfl
      exact G.adj_irrefl _ hwadj
    rcases Nat.lt_or_gt_of_ne hil with hlt | hgt
    · have hi2 : i + 2 ≤ l := by
        by_contra h
        have h1 : i + 1 = l := by omega
        apply hwp
        rw [getD_cons_pos (by omega), ← h1, Nat.add_sub_cancel]
      refine hshort [] i l hlt hl ?_ (by simp) List.nodup_nil (Or.inr hi2) (Or.inr ?_)
      · exact splice_isPathFT G hQ hlt hl (by simp) List.nodup_nil
          (by simpa using (G.adj_symm hwadj))
      · simpa using hw
    · have hl2 : l + 2 ≤ i := by
        by_contra h
        have h1 : l + 1 = i := by omega
        exact hwn (by rw [h1])
      refine hshort [] l i hgt hi ?_ (by simp) List.nodup_nil (Or.inr hl2) (Or.inl ?_)
      · exact splice_isPathFT G hQ hgt hi (by simp) List.nodup_nil (by simpa using hwadj)
      · simpa using hw
  have hsR : ∀ {x y}, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y → (s x ↔ s y) :=
    fun h => hs.iff_of_reachIn (fun z hz => ⟨(memAvoid.1 hz).2.2, (memAvoid.1 hz).2.1⟩) h
  have hM2 : ∀ y y' l l', y ∈ inSet G ω Q s → y' ∈ inSet G ω Q s → l < Q.length →
      l' < Q.length → G.adj y (Q.getD l ω) → G.adj y' (Q.getD l' ω) →
      G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' → l = l' := by
    have key : ∀ y y' l l', y ∈ inSet G ω Q s → y' ∈ inSet G ω Q s → l < l' →
        l' < Q.length → G.adj y (Q.getD l ω) → G.adj y' (Q.getD l' ω) →
        G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' → False := by
      intro y y' l l' hy hy' hll' hl' hya hya' hr
      obtain ⟨hyv, hyω, hyQ, hys⟩ := (mem_inSet G ω).1 hy
      obtain ⟨P, hP, hPA⟩ := G.exists_isPathFT_of_reachIn hr hyv (memAvoid.2 ⟨hyv, hyω, hyQ⟩)
      have hPz : ∀ z ∈ P, z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q ∧ ¬ s z := by
        intro z hz
        obtain ⟨hzv, hzω, hzQ⟩ := memAvoid.1 (hPA z hz)
        refine ⟨hzv, hzω, hzQ, fun hsz => hys ?_⟩
        obtain ⟨l₁, l₂, hPeq, hpre, -⟩ := hP.exists_split hz
        have hsub : ∀ u ∈ l₁ ++ [z], u ∈ P := by
          intro u hu
          rw [hPeq]
          simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hu ⊢
          tauto
        have hr' : G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y z :=
          hpre.reachIn (fun u hu => hPA u (hsub u hu))
        exact (hsR hr').2 hsz
      have hl : l < Q.length := by omega
      have hQl'P : Q.getD l' ω ∉ P := fun h => (hPz _ h).2.2.1 (getD_mem hl')
      have hQlP : Q.getD l ω ∉ P := fun h => (hPz _ h).2.2.1 (getD_mem hl)
      have hP1 : G.IsPathFT (Q.getD l ω :: P) (Q.getD l ω) y' := hP.cons (G.adj_symm hya) hQlP
      have hll'ne : Q.getD l' ω ≠ Q.getD l ω := fun h => by
        have := index_inj hQnd hl' hl h
        omega
      have hP2 : G.IsPathFT ((Q.getD l ω :: P) ++ [Q.getD l' ω]) (Q.getD l ω) (Q.getD l' ω) :=
        hP1.concat hya' (by
          intro h
          rcases List.mem_cons.1 h with h | h
          · exact hll'ne h
          · exact hQl'P h)
      have hch : ((Q.getD l ω) :: (P ++ [Q.getD l' ω])).IsChain G.adj := by
        have := hP2.isPath.isChain
        rwa [List.cons_append] at this
      have hPne : P ≠ [] := hP.isPath.ne_nil
      have hhead : (P ++ [Q.getD l' ω]).getD 0 ω = y := by
        obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil hPne
        have h := hP.2.1
        simp only [List.head?_cons, Option.some.injEq] at h
        simp [h]
      refine hshort P l l' hll' hl' (splice_isPathFT G hQ hll' hl'
        (fun z hz => ⟨(hPz z hz).1, (hPz z hz).2.2.1⟩) hP.isPath.nodup hch) hPz hP.isPath.nodup
        (Or.inl hPne) (Or.inl ?_)
      rw [hhead]
      exact hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hl) (G.adj_symm hya) hyQ hyω hys
    intro y y' l l' hy hy' hl hl' hya hya' hr
    rcases Nat.lt_trichotomy l l' with h | h | h
    · exact (key y y' l l' hy hy' h hl' hya hya' hr).elim
    · exact h
    · exact (key y' y l' l hy' hy h hl hya' hya (G.reachIn_symm hr)).elim
  have hPdR : ∀ x ∈ inSet G ω Q s, ∀ y, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
      y ∈ inSet G ω Q s := by
    intro x hx y hr
    obtain ⟨-, -, -, hxs⟩ := (mem_inSet G ω).1 hx
    by_cases hxy : x = y
    · rw [← hxy]; exact hx
    obtain ⟨hyA, -⟩ := G.reachIn_mem_right hr hxy
    obtain ⟨hyv, hyω, hyQ⟩ := memAvoid.1 hyA
    exact (mem_inSet G ω).2 ⟨hyv, hyω, hyQ, fun h => hxs ((hsR hr).2 h)⟩
  have hnbr : ∀ y ∈ inSet G ω Q s, ∀ z, G.adj y z → z ∈ inSet G ω Q s ∨ z ∈ Q := by
    intro y hy z hz
    obtain ⟨-, hyω, hyQ, hys⟩ := (mem_inSet G ω).1 hy
    by_cases hzQ : z ∈ Q
    · exact Or.inr hzQ
    by_cases hzω : z = ω
    · rw [hzω] at hz
      exact (hys (hs.omega_nbr hωa hωb hab hrot haQ hbQ (G.adj_symm hz) hyQ)).elim
    left
    exact (mem_inSet G ω).2 ⟨G.adj_mem' hz, hzω, hzQ,
      fun h => hys ((hs.adj_iff y z hz hyQ hyω hzQ hzω).2 h)⟩
  have hroot : ∀ x ∈ inSet G ω Q s, ∃ r ∈ Q, ∀ y,
      G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y →
      y ∈ inSet G ω Q s ∧ ∀ z, G.adj y z → z ∈ inSet G ω Q s ∨ z = r := by
    intro x hx
    by_cases h : ∃ y z, G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} x y ∧ G.adj y z ∧ z ∈ Q
    · obtain ⟨y0, r, hy0, hr, hrQ⟩ := h
      refine ⟨r, hrQ, fun y hy => ⟨hPdR x hx y hy, fun z hz => ?_⟩⟩
      rcases hnbr y (hPdR x hx y hy) z hz with h | hzQ
      · exact Or.inl h
      · right
        obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
        obtain ⟨l', hl', rfl⟩ := exists_index_of_mem (ω := ω) hrQ
        have := hM2 y y0 l l' (hPdR x hx y hy) (hPdR x hx y0 hy0) hl hl' hz hr
          (G.reachIn_trans (G.reachIn_symm hy) hy0)
        rw [this]
    · refine ⟨a, haQ, fun y hy => ⟨hPdR x hx y hy, fun z hz => ?_⟩⟩
      rcases hnbr y (hPdR x hx y hy) z hz with h' | hzQ
      · exact Or.inl h'
      · exact (h ⟨y, z, hy, hz, hzQ⟩).elim
  have hmarc : ∀ l < Q.length, ∀ w,
      G.InArc (Q.getD l ω) (Q.getD (l + 1) ω) ((ω :: Q).getD l ω) w →
      w ∈ inSet G ω Q s ∧ G.adj (Q.getD l ω) w := by
    intro l hl w hw
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    have hwadj := inArc_adj hvn hw
    obtain ⟨hwQ, hwω⟩ := hM1 l hl w hw
    exact ⟨(mem_inSet G ω).2 ⟨G.adj_mem' hwadj, hwω, hwQ,
      (hs.arc _ _ _ (tri_index hl) w hwadj hwQ hwω).2 hw⟩, hwadj⟩
  have hK : ∀ u v, (delSub G (inSet G ω Q s)).K u v ↔
      (G.adj u v ∧ u ∈ G.verts \ inSet G ω Q s ∧ v ∈ G.verts \ inSet G ω Q s) :=
    fun _ _ => Iff.rfl
  have hnotPd : ∀ z, (z = ω ∨ z ∈ Q) → z ∈ G.verts \ inSet G ω Q s := by
    intro z hz
    rcases hz with hz | hz
    · rw [hz]
      exact Finset.mem_sdiff.2 ⟨hωv, fun h => ((mem_inSet G ω).1 h).2.1 rfl⟩
    · exact Finset.mem_sdiff.2 ⟨hQ.mem_verts hz, fun h => ((mem_inSet G ω).1 h).2.2.1 hz⟩
  set G' := G.restrict (delSub G (inSet G ω Q s)) with hG'
  have hrotQ : ∀ l < Q.length, G'.rot (Q.getD l ω) (Q.getD (l + 1) ω) = (ω :: Q).getD l ω := by
    intro l hl
    obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri l hl
    show G.subRot (delSub G (inSet G ω Q s)).K _ _ = _
    refine subRot_eq_of_arc G _ hvn hvp hpn.symm
      ((hK _ _).2 ⟨hvp, hnotPd _ (Or.inr (getD_mem hl)), hnotPd _ hp⟩) ?_
    intro w hw hKw
    exact (Finset.mem_sdiff.1 ((hK _ _).1 hKw).2.2).2 (hmarc l hl w hw).1
  have hrotω : G'.rot ω a = b := by
    show G.subRot (delSub G (inSet G ω Q s)).K ω a = b
    have hKb : (delSub G (inSet G ω Q s)).K ω (G.rot ω a) := by
      rw [hrot]
      exact (hK _ _).2 ⟨hωb, hnotPd ω (Or.inl rfl), hnotPd b (Or.inr hbQ)⟩
    rw [subRot_eq_rot G _ hKb, hrot]
  have hds : ∀ k, k < Q.length → G'.dartSeq a ω (k + 1) =
      ((if k = 0 then ω else Q.getD (Q.length - k) ω), Q.getD (Q.length - 1 - k) ω) := by
    intro k
    induction k with
    | zero =>
      intro _
      show (ω, G'.rot ω a) = _
      rw [hrotω, if_pos rfl, Nat.sub_zero, hQL]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      show ((G'.dartSeq a ω (k + 1)).2,
        G'.rot (G'.dartSeq a ω (k + 1)).2 (G'.dartSeq a ω (k + 1)).1) = _
      rw [ih']
      dsimp only
      have hj : Q.length - 1 - k < Q.length := by omega
      have hnx : (if k = 0 then ω else Q.getD (Q.length - k) ω) =
          Q.getD (Q.length - 1 - k + 1) ω := by
        split_ifs with h0
        · subst h0
          rw [show Q.length - 1 - 0 + 1 = Q.length by omega, hQLω]
        · rw [show Q.length - 1 - k + 1 = Q.length - k by omega]
      rw [hnx, hrotQ _ hj, getD_cons_pos (by omega), if_neg (Nat.succ_ne_zero k)]
      refine Prod.ext ?_ ?_
      · show Q.getD (Q.length - 1 - k) ω = Q.getD (Q.length - (k + 1)) ω
        congr 1
        omega
      · show Q.getD (Q.length - 1 - k - 1) ω = Q.getD (Q.length - 1 - (k + 1)) ω
        congr 1
  have hfac1 : ∀ k < Q.length, G'.faceSeq a ω (k + 2) = Q.reverse.getD k ω := by
    intro k hk
    show (G'.dartSeq a ω (k + 1)).2 = _
    rw [hds k hk, getD_reverse_eq hk]
  have hfac2 : G'.dartSeq a ω (Q.length + 1) = (a, ω) := by
    obtain ⟨L', hL'⟩ : ∃ L', Q.length = L' + 1 := ⟨Q.length - 1, by omega⟩
    have h := hds L' (by omega)
    rw [hL']
    show ((G'.dartSeq a ω (L' + 1)).2,
      G'.rot (G'.dartSeq a ω (L' + 1)).2 (G'.dartSeq a ω (L' + 1)).1) = (a, ω)
    rw [h, if_neg (by omega)]
    dsimp only
    rw [show Q.length - 1 - L' = 0 by omega, show Q.length - L' = 0 + 1 by omega,
      hrotQ 0 (by omega), hQ0]
    simp
  have hface_dart : ∀ d, d < Q.length →
      G.DartOnFace a ω (Q.getD (Q.length - 1 - d + 1) ω) (Q.getD (Q.length - 1 - d) ω) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨1, ?_⟩
      show (ω, G.rot ω a) = _
      rw [hrot, Nat.sub_zero, Nat.sub_add_cancel (by omega), hQLω, hQL]
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hjL : Q.length - 1 - d < Q.length := by omega
      have hexc : G.DartOnFace (Q.getD (Q.length - 1 - d + 1) ω) (Q.getD (Q.length - 1 - d) ω)
          (Q.getD (Q.length - 1 - d) ω) ((ω :: Q).getD (Q.length - 1 - d) ω) := by
        obtain ⟨hvp, hvn, hpn, hvω, hp, hn⟩ := htri _ hjL
        let S : Set V := {y | y ∈ inSet G ω Q s ∧ ∃ y',
          G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' ∧
            G.adj y' (Q.getD (Q.length - 1 - d) ω)}
        have hSmem : ∀ y, y ∈ S ↔ (y ∈ inSet G ω Q s ∧ ∃ y',
            G.ReachIn {z | z ∈ G.verts ∧ z ≠ ω ∧ z ∉ Q} y y' ∧
              G.adj y' (Q.getD (Q.length - 1 - d) ω)) := fun _ => Iff.rfl
        have hnotS : ∀ z, (z = ω ∨ z ∈ Q) → z ∉ S := by
          intro z hz hzS
          have := (mem_inSet G ω).1 ((hSmem z).1 hzS).1
          rcases hz with hz | hz
          · exact this.2.1 hz
          · exact this.2.2.1 hz
        have harcS : ∀ w, G.InArc (Q.getD (Q.length - 1 - d) ω)
            (Q.getD (Q.length - 1 - d + 1) ω) ((ω :: Q).getD (Q.length - 1 - d) ω) w → w ∈ S := by
          intro w hw
          obtain ⟨hwPd, hwadj⟩ := hmarc _ hjL w hw
          exact (hSmem w).2 ⟨hwPd, w, Relation.ReflTransGen.refl, G.adj_symm hwadj⟩
        refine excursion G S (G.adj_symm hvn) (hnotS _ hn) (hnotS _ (Or.inr (getD_mem hjL))) ?_ ?_
        · intro y hy z hz
          obtain ⟨hyPd, y', hyy', hy'v⟩ := (hSmem y).1 hy
          rcases hnbr y hyPd z hz with hzPd | hzQ
          · left
            refine (hSmem z).2 ⟨hzPd, y', ?_, hy'v⟩
            obtain ⟨hzv, hzω, hzQ, -⟩ := (mem_inSet G ω).1 hzPd
            obtain ⟨hyv, hyω, hyQ, -⟩ := (mem_inSet G ω).1 hyPd
            exact G.reachIn_trans (Relation.ReflTransGen.single
              ⟨G.adj_symm hz, memAvoid.2 ⟨hzv, hzω, hzQ⟩, memAvoid.2 ⟨hyv, hyω, hyQ⟩⟩) hyy'
          · right
            obtain ⟨l, hl, rfl⟩ := exists_index_of_mem (ω := ω) hzQ
            have := hM2 y y' l _ hyPd (hPdR y hyPd y' hyy') hl hjL hz hy'v hyy'
            rw [this]
        · intro x hx
          rcases hx with rfl | ⟨hxS, hvx⟩
          · rcases rot_inArc_first hvn hvp hpn.symm with h | h
            · exact Or.inr h
            · exact Or.inl (harcS _ h)
          · obtain ⟨hxPd, -⟩ := (hSmem x).1 hxS
            obtain ⟨-, hxω, hxQ, hxs⟩ := (mem_inSet G ω).1 hxPd
            have hxarc := hs.inArc_of_not hQ hQω hωa hωb hab (tri_index hjL) hvx hxQ hxω hxs
            rcases rot_inArc_succ hvn hvp hpn.symm hxarc with h | h
            · exact Or.inr h
            · exact Or.inl (harcS _ h)
      have h2 := G.dartOnFace_trans ih' hexc
      rw [getD_cons_pos (by omega)] at h2
      rw [show Q.length - 1 - (d + 1) + 1 = Q.length - 1 - d by omega,
        show Q.length - 1 - (d + 1) = Q.length - 1 - d - 1 by omega]
      exact h2
  have hface1 : ∀ x ∈ Q, G.OnFace a ω x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := exists_index_of_mem (ω := ω) hx
    obtain ⟨n, hn⟩ := hface_dart (Q.length - 1 - j) (by omega)
    rw [show Q.length - 1 - (Q.length - 1 - j) = j by omega] at hn
    refine ⟨n + 1, ?_⟩
    show (G.dartSeq a ω n).2 = _
    rw [hn]
  have hface2 : ∀ x, G.OnFace a ω x → x ≠ ω → x ∈ Q ∨ x ∈ inSet G ω Q s := by
    intro x hx hxω
    by_cases hxQ : x ∈ Q
    · exact Or.inl hxQ
    right
    obtain ⟨n, hn⟩ := hx
    have hxv : x ∈ G.verts := by
      have := G.dartSeq_adj (G.adj_symm hωa) n
      rw [← hn]
      exact G.adj_mem this
    exact (mem_inSet G ω).2 ⟨hxv, hxω, hxQ, hs.face x ⟨n, hn⟩ hxQ hxω⟩
  refine ⟨Q, inSet G ω Q s, hQ, hQω, ?_, ?_, ?_, hroot, hface1, hface2, hfac1, hfac2⟩
  · intro x hx
    rcases hx with hx | hx
    · exact hQW x hx
    · exact inSet_far hrot hωa hωb hab hWt hQ hQW hs hx
  · intro x hx
    obtain ⟨h1, h2, h3, -⟩ := (mem_inSet G ω).1 hx
    exact ⟨h1, h2, h3⟩
  · intro w hw hwPd
    obtain ⟨-, -, hwQ, hws⟩ := (mem_inSet G ω).1 hwPd
    exact hws (hs.omega_nbr hωa hωb hab hrot haQ hbQ hw hwQ)
end OuterP
end GNW
end

-- === MOD 105: GNW.DiscOuter ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
public def NoFree {n : ℕ} (D : PDisc V n) : Prop :=
  ∀ x ∈ D.Γ.verts, x ≠ D.ω → ∃ i, D.ReachOff ∅ (D.t i) x
private lemma finRotate_m {m : ℕ} : finRotate (m + 2) ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  rw [Ne, Fin.ext_iff]
  simp
theorem outerPath {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree) {Wp : List V}
    (hW : D.Γ.IsPathFT Wp (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩)) (hWω : D.ω ∉ Wp)
    (hWt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ Wp) :
    ∃ (Pd : Finset V) (E : ExtData V m),
      E.D.Γ = D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) ∧
      E.D.ω = D.ω ∧ E.D.t = D.t ∧
      (∀ x ∈ Pd, x ∈ D.Γ.verts ∧ x ≠ D.ω ∧ x ∉ E.Q) ∧
      (∀ i, D.t i ∉ Pd) ∧
      (∀ x ∈ Pd, ∃ r ∈ E.Q, ∀ y, D.ReachOff {z | z ∈ E.Q} x y →
        y ∈ Pd ∧ ∀ z, D.Γ.adj y z → z ∈ Pd ∨ z = r) ∧
      (∀ x, (x ∈ E.Q ∨ x ∈ Pd) → x ∈ Wp ∨
        ∀ i : Fin (m + 2), (i : ℕ) < m → ¬ D.ReachOff {z | z ∈ Wp} (D.t i) x) ∧
      (∀ x ∈ E.Q, x ∈ D.seg ⟨m, by omega⟩) ∧
      (∀ x ∈ D.seg ⟨m, by omega⟩, x ∈ E.Q ∨ x ∈ Pd) := by
  set a := D.t ⟨m, by omega⟩ with ha_def
  set b := D.t ⟨m + 1, by omega⟩ with hb_def
  have hωa : D.Γ.adj D.ω a := D.t_adj _
  have hωb : D.Γ.adj D.ω b := D.t_adj _
  have hab : a ≠ b := fun h => by
    have := D.t_inj h
    simp [Fin.ext_iff] at this
  have hrot : D.Γ.rot D.ω a = b := by
    rw [ha_def, D.t_rot, finRotate_m]
  have hfree' : OuterP.Free D.Γ D.ω := by
    intro x hx hxω
    obtain ⟨i, hi⟩ := hfree x hx hxω
    refine ⟨D.t i, D.t_adj i, D.Γ.reachIn_mono ?_ hi⟩
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    exact ⟨hz.1, hz.2.1⟩
  have hterm : ∀ w, D.Γ.adj D.ω w → w ≠ a → w ≠ b → ∃ i : Fin (m + 2), (i : ℕ) < m ∧ D.t i = w := by
    intro w hw hwa hwb
    obtain ⟨i, rfl⟩ := D.t_all w hw
    refine ⟨i, ?_, rfl⟩
    by_contra hi
    have hi2 := i.isLt
    rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
    · exact hwa (by rw [ha_def]; congr 1; exact Fin.ext e)
    · exact hwb (by rw [hb_def]; congr 1; exact Fin.ext e)
  have hWt' : ∀ w, D.Γ.adj D.ω w → w ≠ a → w ≠ b → w ∉ Wp := by
    intro w hw hwa hwb
    obtain ⟨i, hi, rfl⟩ := hterm w hw hwa hwb
    exact hWt i hi
  obtain ⟨Q, Pd, hQ, hQω, hside, hPd, hPdt, hroot, hQface, hface, hfac1, hfac2⟩ :=
    OuterP.outerCore hfree' hrot hωa hωb hab hW hWω hWt'
  have hta : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ≠ a := by
    intro i hi h
    have := D.t_inj h
    rw [Fin.ext_iff] at this
    simp at this
    omega
  have htb : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ≠ b := by
    intro i hi h
    have := D.t_inj h
    rw [Fin.ext_iff] at this
    simp at this
    omega
  have hωPd : D.ω ∉ Pd := fun h => (hPd _ h).2.1 rfl
  have htPd : ∀ i, D.t i ∉ Pd := fun i => hPdt _ (D.t_adj i)
  let D' : PDisc V (m + 2) :=
    { Γ := D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset)
      ω := D.ω
      t := D.t
      ω_mem := Finset.mem_sdiff.2 ⟨D.ω_mem, hωPd⟩
      t_adj := fun i => ⟨D.t_adj i, Finset.mem_sdiff.2 ⟨D.ω_mem, hωPd⟩,
        Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' (D.t_adj i), htPd i⟩⟩
      t_all := fun v h => D.t_all v h.1
      t_inj := D.t_inj
      t_rot := fun i => by
        show D.Γ.subRot (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset).K D.ω (D.t i) = _
        rw [OuterP.subRot_eq_rot D.Γ _ (by
          rw [D.t_rot]
          exact ⟨D.t_adj _, Finset.mem_sdiff.2 ⟨D.ω_mem, hωPd⟩,
            Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' (D.t_adj _), htPd _⟩⟩)]
        exact D.t_rot i }
  have hQD' : D'.Γ.IsPathFT Q (D'.t ⟨m, by omega⟩) (D'.t ⟨m + 1, by omega⟩) := by
    have hp : (D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset)).IsPath Q := by
      rw [PGraph.restrict_isPath_iff]
      refine ⟨hQ.1, fun x hx => ?_, fun u v huv => ?_⟩
      · exact Finset.mem_sdiff.2 ⟨hQ.mem_verts hx, fun h => (hPd _ h).2.2 hx⟩
      · have hu : u ∈ Q := huv.subset (by simp)
        have hv : v ∈ Q := huv.subset (by simp)
        exact ⟨hQ.isPath.adj_of_usesEdge (Or.inl huv),
          Finset.mem_sdiff.2 ⟨hQ.mem_verts hu, fun h => (hPd _ h).2.2 hu⟩,
          Finset.mem_sdiff.2 ⟨hQ.mem_verts hv, fun h => (hPd _ h).2.2 hv⟩⟩
    exact ⟨hp, hQ.2.1, hQ.2.2⟩
  have hQt : ∀ i : Fin (m + 2), (i : ℕ) < m → D'.t i ∉ Q := by
    intro i hi hiQ
    rcases hside _ (Or.inl hiQ) with h | h
    · exact hWt i hi h
    · exact h (D.t i) (D.t_adj i) (hta i hi) (htb i hi) (Relation.ReflTransGen.refl)
  let E : ExtData V m :=
    { D := D', Q := Q, hm := hm, hQ := hQD', hQω := hQω, hQt := hQt
      facial := ⟨hfac1, hfac2⟩ }
  refine ⟨Pd, E, rfl, rfl, rfl, hPd, htPd, hroot, ?_, ?_, ?_⟩
  · intro x hx
    rcases hside x hx with h | h
    · exact Or.inl h
    · exact Or.inr fun i hi => h (D.t i) (D.t_adj i) (hta i hi) (htb i hi)
  · intro x hx
    exact ⟨fun h => hQω (h ▸ hx), hQface x hx⟩
  · intro x hx
    exact hface x hx.2 hx.1
end PDisc
end GNW
end

-- === MOD 106: GNW.DiscPeelAux ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*}
public def InducedIn (H G : PGraph V) : Prop :=
  H.verts ⊆ G.verts ∧ ∀ u v, H.adj u v ↔ (G.adj u v ∧ u ∈ H.verts ∧ v ∈ H.verts)
lemma inducedIn_refl (G : PGraph V) : G.InducedIn G := by
  exact ⟨subset_rfl, fun u v => ⟨fun h => ⟨h, G.adj_mem h, G.adj_mem' h⟩, fun h => h.1⟩⟩
lemma InducedIn.trans {H G K : PGraph V} (h1 : H.InducedIn G) (h2 : G.InducedIn K) :
    H.InducedIn K := by
  refine ⟨h1.1.trans h2.1, fun u v => ?_⟩
  rw [h1.2, h2.2]
  constructor
  · rintro ⟨⟨h, -, -⟩, hu, hv⟩; exact ⟨h, hu, hv⟩
  · rintro ⟨h, hu, hv⟩; exact ⟨⟨h, h1.1 hu, h1.1 hv⟩, hu, hv⟩
lemma inducedIn_restrict (G : PGraph V) (D : G.SubData)
    (hK : ∀ u v, G.adj u v → u ∈ D.W → v ∈ D.W → D.K u v) : (G.restrict D).InducedIn G := by
  exact ⟨D.W_sub, fun u v => ⟨fun h => ⟨D.K_adj h, D.K_mem h, D.K_mem (D.K_symm h)⟩,
    fun ⟨h, hu, hv⟩ => hK u v h hu hv⟩⟩
lemma inducedIn_deleteVerts (G : PGraph V) (Z : Finset V) : (G.deleteVerts Z).InducedIn G := by
  unfold deleteVerts
  exact G.inducedIn_restrict _ fun u v h hu hv =>
    ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩
lemma InducedIn.adj {H G : PGraph V} (h : H.InducedIn G) {u v : V} (huv : H.adj u v) :
    G.adj u v := by
  exact ((h.2 u v).1 huv).1
lemma InducedIn.isPathFT {H G : PGraph V} (h : H.InducedIn G) {l : List V} {x y : V}
    (hl : H.IsPathFT l x y) : G.IsPathFT l x y := by
  exact ⟨⟨hl.1.1, hl.1.2.1.imp fun _ _ e => h.adj e, hl.1.2.2.1, fun z hz => h.1 (hl.1.2.2.2 z hz)⟩,
    hl.2.1, hl.2.2⟩
lemma InducedIn.isPathFT_of {H G : PGraph V} (h : H.InducedIn G) {l : List V} {x y : V}
    (hl : G.IsPathFT l x y) (hW : ∀ z ∈ l, z ∈ H.verts) : H.IsPathFT l x y := by
  refine ⟨⟨hl.1.1, ?_, hl.1.2.2.1, hW⟩, hl.2.1, hl.2.2⟩
  exact (List.isChain_isInfix l).imp fun a b hab =>
    (h.2 a b).2 ⟨List.isChain_pair.1 (hl.1.2.1.subseg hab), hW a (hab.subset (by simp)),
      hW b (hab.subset (by simp))⟩
lemma InducedIn.reachIn {H G : PGraph V} (h : H.InducedIn G) {A : Set V} {x y : V}
    (hr : H.ReachIn A x y) : G.ReachIn A x y := by
  unfold ReachIn at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨h.adj hbc.1, hbc.2.1, hbc.2.2⟩
lemma InducedIn.reachIn_of {H G : PGraph V} (h : H.InducedIn G) {A : Set V} {x y : V}
    (hr : G.ReachIn A x y) (hA : A ⊆ ↑H.verts) : H.ReachIn A x y := by
  unfold ReachIn at hr ⊢
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨(h.2 _ _).2 ⟨hbc.1, hA hbc.2.1, hA hbc.2.2⟩, hbc.2.1, hbc.2.2⟩
lemma InducedIn.comp_subset {H G : PGraph V} (h : H.InducedIn G) (S : Finset V) (u : V) :
    H.comp S u ⊆ G.comp S u := by
  intro w hw
  rw [H.mem_comp] at hw
  rw [G.mem_comp]
  have hsub : H.verts \ S ⊆ G.verts \ S := Finset.sdiff_subset_sdiff h.1 (subset_refl _)
  exact ⟨hsub hw.1, G.reachIn_mono (Finset.coe_subset.2 hsub) (h.reachIn hw.2)⟩
lemma InducedIn.att_subset {H G : PGraph V} (h : H.InducedIn G) (S : Finset V) (u : V) :
    H.att S u ⊆ G.att S u := by
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := H.mem_att.1 hp
  exact G.mem_att.2 ⟨hpS, w, h.comp_subset S u hw, h.adj hwp⟩
lemma InducedIn.comp_att_eq {H G : PGraph V} (h : H.InducedIn G) {S : Finset V} {u : V}
    (hu : u ∈ H.verts) (hcomp : ∀ w ∈ G.comp S u, w ∈ H.verts) :
    H.comp S u = G.comp S u ∧ H.att S u = (G.att S u).filter (· ∈ H.verts) := by
  have hc : H.comp S u = G.comp S u := by
    refine Finset.Subset.antisymm (h.comp_subset S u) ?_
    intro w hw
    have hsub : (↑(G.comp S u) : Set V) ⊆ ↑(H.verts \ S) := by
      intro z hz
      exact Finset.mem_sdiff.2 ⟨hcomp z hz, G.not_mem_of_mem_comp hz⟩
    have hr : G.ReachIn ↑(G.comp S u) u w := G.reachIn_comp (G.mem_comp.1 hw).2
    exact H.mem_comp.2 ⟨hsub hw, H.reachIn_mono hsub (h.reachIn_of hr fun z hz => hcomp z hz)⟩
  refine ⟨hc, ?_⟩
  ext p
  rw [Finset.mem_filter, H.mem_att, G.mem_att, hc]
  constructor
  · rintro ⟨hpS, w, hw, hwp⟩
    exact ⟨⟨hpS, w, hw, h.adj hwp⟩, H.adj_mem' hwp⟩
  · rintro ⟨⟨hpS, w, hw, hwp⟩, hpH⟩
    exact ⟨hpS, w, hw, (h.2 w p).2 ⟨hwp, hcomp w hw, hpH⟩⟩
lemma comp_att_insert_of_not_mem (G : PGraph V) {S : Finset V} {z : V} (hz : z ∉ G.verts)
    (u : V) : G.comp (insert z S) u = G.comp S u ∧ G.att (insert z S) u = G.att S u := by
  have hv : G.verts \ insert z S = G.verts \ S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hn⟩; exact ⟨hx, fun h => hn (Or.inr h)⟩
    · rintro ⟨hx, hn⟩
      refine ⟨hx, fun h => h.elim (fun e => hz ?_) hn⟩
      rw [← e]; exact hx
  have hc : G.comp (insert z S) u = G.comp S u := by
    unfold comp; rw [hv]
  refine ⟨hc, ?_⟩
  ext p
  rw [G.mem_att, G.mem_att, hc, Finset.mem_insert]
  constructor
  · rintro ⟨hp | hp, w, hw, hwp⟩
    · subst hp; exact absurd (G.adj_mem' hwp) hz
    · exact ⟨hp, w, hw, hwp⟩
  · rintro ⟨hp, h⟩; exact ⟨Or.inr hp, h⟩
lemma comp_att_congr {G H : PGraph V} (hv : H.verts = G.verts)
    (ha : ∀ u v, H.adj u v ↔ G.adj u v) (S : Finset V) (u : V) :
    H.comp S u = G.comp S u ∧ H.att S u = G.att S u := by
  have hadj : ∀ A : Set V, H.adjIn A = G.adjIn A := by
    intro A; funext a b; unfold adjIn; rw [ha]
  have hr : ∀ A : Set V, H.ReachIn A = G.ReachIn A := by
    intro A; unfold ReachIn; rw [hadj]
  have hc : H.comp S u = G.comp S u := by
    unfold comp; rw [hv, hr]
  refine ⟨hc, ?_⟩
  ext p
  rw [H.mem_att, G.mem_att, hc]
  simp only [ha]
lemma comp_att_subset_of_le {G H : PGraph V} (hv : H.verts = G.verts)
    (ha : ∀ u v, H.adj u v → G.adj u v) (S : Finset V) (u : V) :
    H.comp S u ⊆ G.comp S u ∧ H.att S u ⊆ G.att S u := by
  have hr : ∀ {A : Set V} {x y : V}, H.ReachIn A x y → G.ReachIn A x y := by
    intro A x y h
    unfold ReachIn at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ⟨ha _ _ hbc.1, hbc.2.1, hbc.2.2⟩
  have hc : H.comp S u ⊆ G.comp S u := by
    intro w hw
    rw [H.mem_comp, hv] at hw
    exact G.mem_comp.2 ⟨hw.1, hr hw.2⟩
  refine ⟨hc, ?_⟩
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := H.mem_att.1 hp
  exact G.mem_att.2 ⟨hpS, w, hc hw, ha _ _ hwp⟩
public def HangsOn (G : PGraph V) (X : Set V) (rt : V → V) : Prop :=
  ∀ y ∈ X, rt y ∉ X ∧ ∀ y', G.ReachIn X y y' → ∀ z, G.adj y' z → z ∈ X ∨ z = rt y
lemma HangsOn.exit {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt) {A : Set V}
    {y v : V} (hy : y ∈ X) (hr : G.ReachIn A y v) (hv : v ∉ X) : G.ReachIn A y (rt y) := by
  have key : ∀ w, G.ReachIn A y w → (w ∈ X ∧ G.ReachIn X y w) ∨ G.ReachIn A y (rt y) := by
    intro w hw
    unfold ReachIn at hw
    induction hw with
    | refl => exact Or.inl ⟨hy, G.reachIn_refl X y⟩
    | @tail b c hyb hbc ih =>
      rcases ih with ⟨hbX, hXb⟩ | h
      · rcases (hX y hy).2 b hXb c hbc.1 with hcX | hc
        · exact Or.inl ⟨hcX, Relation.ReflTransGen.tail hXb ⟨hbc.1, hbX, hcX⟩⟩
        · subst hc; exact Or.inr (Relation.ReflTransGen.tail hyb hbc)
      · exact Or.inr h
  rcases key v hr with ⟨hvX, -⟩ | h
  · exact absurd hvX hv
  · exact h
theorem HangsOn.att_eq {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) {u : V} (hu : u ∈ H.verts) : G.att S u = H.att S u := by
  have huG : u ∈ G.verts := hH.1 hu
  have huX : u ∉ X := (hHv u huG).1 hu
  have key : ∀ y, G.ReachIn ↑(G.verts \ S) u y →
      (y ∉ X ∧ H.ReachIn ↑(H.verts \ S) u y) ∨
      (y ∈ X ∧ ∃ r, r ∉ X ∧ H.ReachIn ↑(H.verts \ S) u r ∧
        ∀ y', G.ReachIn X y y' → ∀ z, G.adj y' z → z ∈ X ∨ z = r) := by
    intro y hy
    unfold ReachIn at hy
    induction hy with
    | refl => exact Or.inl ⟨huX, H.reachIn_refl _ u⟩
    | @tail b c _ hbc ih =>
      have hbG : b ∈ G.verts := (Finset.mem_sdiff.1 hbc.2.1).1
      have hbS : b ∉ S := (Finset.mem_sdiff.1 hbc.2.1).2
      have hcG : c ∈ G.verts := (Finset.mem_sdiff.1 hbc.2.2).1
      have hcS : c ∉ S := (Finset.mem_sdiff.1 hbc.2.2).2
      rcases ih with ⟨hbX, hb⟩ | ⟨hbX, r, hrX, hr, hhang⟩
      · by_cases hcX : c ∈ X
        · right
          refine ⟨hcX, b, hbX, hb, ?_⟩
          obtain ⟨-, hc⟩ := hX c hcX
          have hbrt : b = rt c := by
            rcases hc c (G.reachIn_refl X c) b (G.adj_symm hbc.1) with h | h
            · exact absurd h hbX
            · exact h
          rw [hbrt]; exact hc
        · left
          refine ⟨hcX, ?_⟩
          have hbH : b ∈ H.verts := (hHv b hbG).2 hbX
          have hcH : c ∈ H.verts := (hHv c hcG).2 hcX
          exact Relation.ReflTransGen.tail hb ⟨(hH.2 b c).2 ⟨hbc.1, hbH, hcH⟩,
            Finset.mem_sdiff.2 ⟨hbH, hbS⟩, Finset.mem_sdiff.2 ⟨hcH, hcS⟩⟩
      · rcases hhang b (G.reachIn_refl X b) c hbc.1 with hcX | hcr
        · right
          refine ⟨hcX, r, hrX, hr, ?_⟩
          intro y' hy' z hz
          exact hhang y' (Relation.ReflTransGen.head (show G.adjIn X b c from ⟨hbc.1, hbX, hcX⟩) hy')
            z hz
        · left
          subst hcr
          exact ⟨hrX, hr⟩
  have hA : ∀ w ∈ G.comp S u, w ∉ X → w ∈ H.comp S u := by
    intro w hw hwX
    have hwG := G.mem_verts_of_mem_comp hw
    rcases key w (G.mem_comp.1 hw).2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact H.mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨(hHv w hwG).2 hwX, G.not_mem_of_mem_comp hw⟩, h⟩
    · exact absurd h hwX
  have hBr : ∀ w ∈ G.comp S u, w ∈ X → rt w ∈ G.comp S u := by
    intro w hw hwX
    have hr := hX.exit hwX (G.reachIn_symm (G.mem_comp.1 hw).2) huX
    have hne : w ≠ rt w := fun e => (hX w hwX).1 (by rw [← e]; exact hwX)
    exact G.mem_comp.2 ⟨(G.reachIn_mem_right hr hne).1, G.reachIn_trans (G.mem_comp.1 hw).2 hr⟩
  ext p
  constructor
  · intro hp
    obtain ⟨hpS, w, hw, hwp⟩ := G.mem_att.1 hp
    by_cases hwX : w ∈ X
    · exfalso
      rcases (hX w hwX).2 w (G.reachIn_refl X w) p hwp with h | h
      · exact hS p hpS h
      · subst h; exact G.not_mem_of_mem_comp (hBr w hw hwX) hpS
    · have hwH := hA w hw hwX
      have hpH : p ∈ H.verts := (hHv p (G.adj_mem' hwp)).2 (hS p hpS)
      exact H.mem_att.2 ⟨hpS, w, hwH, (hH.2 w p).2 ⟨hwp, H.mem_verts_of_mem_comp hwH, hpH⟩⟩
  · intro hp; exact hH.att_subset S u hp
theorem HangsOn.att_of_mem {G : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    {S : Finset V} (hS : ∀ s ∈ S, s ∉ X) {u : V} (hu : u ∈ X) :
    G.att S u ⊆ {rt u} ∨ rt u ∈ G.comp S u := by
  by_cases hex : ∃ w ∈ G.comp S u, w ∉ X
  · right
    obtain ⟨w, hw, hwX⟩ := hex
    have hr := hX.exit hu (G.mem_comp.1 hw).2 hwX
    have hne : u ≠ rt u := fun e => (hX u hu).1 (by rw [← e]; exact hu)
    exact G.mem_comp.2 ⟨(G.reachIn_mem_right hr hne).1, hr⟩
  · left
    have hex : ∀ w ∈ G.comp S u, w ∈ X := fun w hw => by_contra fun h => hex ⟨w, hw, h⟩
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := G.mem_att.1 hp
    have hsub : (↑(G.comp S u) : Set V) ⊆ X := fun z hz => hex z hz
    have hr : G.ReachIn X u w := G.reachIn_mono hsub (G.reachIn_comp (G.mem_comp.1 hw).2)
    rcases (hX u hu).2 w hr p hwp with h | h
    · exact absurd h (hS p hpS)
    · exact Finset.mem_singleton.2 h
theorem HangsOn.isTutte {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) (hT : H.IsTutte S) : G.IsTutte S := by
  intro u hu
  have huG := (Finset.mem_sdiff.1 hu).1
  have huS := (Finset.mem_sdiff.1 hu).2
  by_cases huX : u ∈ X
  · rcases hX.att_of_mem hS huX with h | h
    · exact le_trans (Finset.card_le_card h) (by simp)
    · have hrX : rt u ∉ X := (hX u huX).1
      have hrG := G.mem_verts_of_mem_comp h
      have hrH : rt u ∈ H.verts := (hHv _ hrG).2 hrX
      rw [← G.att_eq_of_mem h, hX.att_eq hH hHv hS hrH]
      exact hT _ (Finset.mem_sdiff.2 ⟨hrH, G.not_mem_of_mem_comp h⟩)
  · have huH : u ∈ H.verts := (hHv u huG).2 huX
    rw [hX.att_eq hH hHv hS huH]
    exact hT u (Finset.mem_sdiff.2 ⟨huH, huS⟩)
theorem HangsOn.controls {G H : PGraph V} {X : Set V} {rt : V → V} (hX : G.HangsOn X rt)
    (hH : H.InducedIn G) (hHv : ∀ x ∈ G.verts, x ∈ H.verts ↔ x ∉ X) {S : Finset V}
    (hS : ∀ s ∈ S, s ∉ X) {Y Y' : Set V} (hC : H.Controls S Y')
    (hY : ∀ y ∈ Y, y ∉ X → y ∈ Y' ∨ y ∈ S) (hYr : ∀ y ∈ Y, y ∈ X → rt y ∈ Y' ∨ rt y ∈ S) :
    G.Controls S Y := by
  rw [G.controls_iff]
  rw [H.controls_iff] at hC
  intro x hxY hx
  have hxG := (Finset.mem_sdiff.1 hx).1
  have hxS := (Finset.mem_sdiff.1 hx).2
  by_cases hxX : x ∈ X
  · rcases hX.att_of_mem hS hxX with h | h
    · exact le_trans (Finset.card_le_card h) (by simp)
    · have hrX : rt x ∉ X := (hX x hxX).1
      have hrG := G.mem_verts_of_mem_comp h
      have hrS := G.not_mem_of_mem_comp h
      have hrH : rt x ∈ H.verts := (hHv _ hrG).2 hrX
      have hrY : rt x ∈ Y' := (hYr x hxY hxX).resolve_right hrS
      rw [← G.att_eq_of_mem h, hX.att_eq hH hHv hS hrH]
      exact hC _ hrY (Finset.mem_sdiff.2 ⟨hrH, hrS⟩)
  · have hxH : x ∈ H.verts := (hHv x hxG).2 hxX
    have hxY' : x ∈ Y' := (hY x hxY hxX).resolve_right hxS
    rw [hX.att_eq hH hHv hS hxH]
    exact hC x hxY' (Finset.mem_sdiff.2 ⟨hxH, hxS⟩)
lemma merged_trans {G : PGraph V} (D : G.SubData) {u0 v0 a b c d : V}
    (h1 : G.Merged D u0 v0 a b) (h2 : G.Merged D a b c d) : G.Merged D u0 v0 c d := by
  induction h2 with
  | base => exact h1
  | step _ ih => exact Merged.step ih
  | cross _ hK ih => exact Merged.cross ih hK
lemma reachIn_last_adj {G : PGraph V} {A : Set V} {x y : V} (h : G.ReachIn A x y) (hxy : x ≠ y) :
    ∃ w, G.adj w y ∧ w ∈ A ∧ y ∈ A := by
  unfold ReachIn at h
  cases h with
  | refl => exact absurd rfl hxy
  | tail _ hbc => exact ⟨_, hbc.1, hbc.2.1, hbc.2.2⟩
end PGraph
namespace PDisc
variable {V : Type*} {n : ℕ}
section
variable {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)
lemma Linkage.t_mem_path (i : Fin n) : D.t i ∈ L.path i := by
  exact (L.isPath i).first_mem
lemma Linkage.mem_sel {x : V} : x ∈ L.sel ↔ ∃ i, x ∈ L.path i := by
  unfold Linkage.sel; simp
lemma Linkage.t_mem_sel (i : Fin n) : D.t i ∈ L.sel := by
  exact L.mem_sel.2 ⟨i, L.t_mem_path i⟩
lemma Linkage.t_mem_S (i : Fin n) : D.t i ∈ L.S := by
  exact Finset.mem_insert_of_mem (L.t_mem_sel i)
lemma Linkage.ω_mem_S : D.ω ∈ L.S := by
  exact Finset.mem_insert_self _ _
lemma Linkage.ω_not_mem_sel : D.ω ∉ L.sel := by
  intro h
  obtain ⟨i, hi⟩ := L.mem_sel.1 h
  exact L.avoid i hi
lemma Linkage.mem_S {x : V} : x ∈ L.S ↔ x = D.ω ∨ x ∈ L.sel := by
  exact Finset.mem_insert
lemma Linkage.sel_verts {x : V} (hx : x ∈ L.sel) : x ∈ D.Γ.verts := by
  obtain ⟨i, hi⟩ := L.mem_sel.1 hx
  exact (L.isPath i).mem_verts hi
lemma Linkage.S_verts {x : V} (hx : x ∈ L.S) : x ∈ D.Γ.verts := by
  rcases L.mem_S.1 hx with rfl | h
  · exact D.ω_mem
  · exact L.sel_verts h
lemma Linkage.ω_not_mem_att (u : V) : D.ω ∉ D.Γ.att L.S u := by
  intro h
  obtain ⟨-, w, hw, hwω⟩ := D.Γ.mem_att.1 h
  obtain ⟨i, rfl⟩ := D.t_all w (D.Γ.adj_symm hwω)
  exact D.Γ.not_mem_of_mem_comp hw (L.t_mem_S i)
lemma Linkage.path_fixed {i : Fin n} (h : P.π i = i) : L.path i = [D.t i] := by
  have h' := L.isPath i
  rw [h] at h'
  exact h'.eq_singleton
lemma Linkage.not_mem_of_mem {i j : Fin n} (hji : j ≠ i) (hjπ : j ≠ P.π i) {x : V}
    (hx : x ∈ L.path i) : x ∉ L.path j := by
  exact fun hj => L.disj i j hji hjπ hx hj
end
public def Linkage.transfer {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P) (hω : D₁.ω = D₂.ω)
    (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) : D₂.Linkage P where
  path := L.path
  isPath i := by
    have h := hΓ.isPathFT (L.isPath i)
    simpa only [ht] using h
  symm := L.symm
  avoid i := by rw [← hω]; exact L.avoid i
  disj := L.disj
lemma Linkage.transfer_sel {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) :
    (L.transfer hω ht hΓ).sel = L.sel := rfl
lemma Linkage.transfer_S {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₁.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ) :
    (L.transfer hω ht hΓ).S = L.S := by
  unfold Linkage.S
  rw [Linkage.transfer_sel, hω]
public def Linkage.restrictTo {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₂.Linkage P) (hω : D₁.ω = D₂.ω)
    (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ)
    (hW : ∀ i, ∀ x ∈ L.path i, x ∈ D₁.Γ.verts) : D₁.Linkage P where
  path := L.path
  isPath i := by
    have h := hΓ.isPathFT_of (L.isPath i) (hW i)
    simpa only [ht] using h
  symm := L.symm
  avoid i := by rw [hω]; exact L.avoid i
  disj := L.disj
lemma Linkage.restrictTo_S {D₁ D₂ : PDisc V n} {P : Pairing n} (L : D₂.Linkage P)
    (hω : D₁.ω = D₂.ω) (ht : ∀ i, D₁.t i = D₂.t i) (hΓ : D₁.Γ.InducedIn D₂.Γ)
    (hW : ∀ i, ∀ x ∈ L.path i, x ∈ D₁.Γ.verts) : (L.restrictTo hω ht hΓ hW).S = L.S := by
  have hs : (L.restrictTo hω ht hΓ hW).sel = L.sel := rfl
  unfold Linkage.S
  rw [hs, hω]
lemma sub_inducedIn (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).Γ.InducedIn D.Γ := by
  exact D.Γ.inducedIn_restrict (D.subData W hW) fun _ _ h hu hv => ⟨h, hu, hv⟩
@[simp] lemma sub_verts (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).Γ.verts = W := rfl
@[simp] lemma sub_ω (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) :
    (D.sub W hW hω hm hmn ht).ω = D.ω := rfl
@[simp] lemma sub_t (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts) (hω : D.ω ∈ W) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (ht : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < m) (j : Fin m) :
    (D.sub W hW hω hm hmn ht).t j = D.t (Fin.castLE hmn j) := rfl
end PDisc
end GNW
end

-- === MOD 107: GNW.DiscPeel ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*}
lemma peel_reachIn_of_forall {G : PGraph V} {A B : Set V} {u v : V} (h : G.ReachIn A u v)
    (hB : ∀ w, G.ReachIn A u w → w ∈ B) : G.ReachIn B u v := by
  unfold ReachIn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    exact Relation.ReflTransGen.tail ih ⟨hbc.1, hB b hab, hB c (hab.tail hbc)⟩
lemma peel_reach_prefix {G : PGraph V} {l : List V} {x y z : V} (h : G.IsPathFT l x y)
    (hz : z ∈ l) {B : Set V} (hB : ∀ w ∈ l, w ∈ B) : G.ReachIn B x z := by
  obtain ⟨l₁, l₂, hl, h1, -⟩ := h.exists_split hz
  refine h1.reachIn fun w hw => hB w ?_
  rw [hl]
  simp only [List.mem_append, List.mem_cons] at hw ⊢
  tauto
end PGraph
namespace ExtData
variable {V : Type*} {m : ℕ} (E : ExtData V m)
lemma peel_mem_Lset {x : V} : x ∈ E.Lset ↔ x ∈ E.D.Γ.verts ∧ x ≠ E.D.ω ∧ x ∉ E.Q ∧
    ∃ i : Fin (m + 2), (i : ℕ) < m ∧ E.D.ReachOff {z | z ∈ E.Q} (E.D.t i) x := by
  unfold Lset; rw [Finset.mem_filter]
lemma peel_mem_W {x : V} : x ∈ E.W ↔ x = E.D.ω ∨ x ∈ E.Lset := by
  unfold W; exact Finset.mem_insert
lemma peel_Lset_verts {x : V} (hx : x ∈ E.Lset) : x ∈ E.D.Γ.verts := (E.peel_mem_Lset.1 hx).1
lemma peel_Lset_ne {x : V} (hx : x ∈ E.Lset) : x ≠ E.D.ω := (E.peel_mem_Lset.1 hx).2.1
lemma peel_Lset_not_Q {x : V} (hx : x ∈ E.Lset) : x ∉ E.Q := (E.peel_mem_Lset.1 hx).2.2.1
lemma peel_Lset_adj {x y : V} (hx : x ∈ E.Lset) (h : E.D.Γ.adj x y) (hyω : y ≠ E.D.ω)
    (hyQ : y ∉ E.Q) : y ∈ E.Lset := by
  obtain ⟨hxv, hxω, hxQ, i, hi, hr⟩ := E.peel_mem_Lset.1 hx
  exact E.peel_mem_Lset.2 ⟨E.D.Γ.adj_mem' h, hyω, hyQ, i, hi,
    Relation.ReflTransGen.tail hr ⟨h, ⟨hxv, hxω, hxQ⟩, ⟨E.D.Γ.adj_mem' h, hyω, hyQ⟩⟩⟩
lemma peel_t_mem_Lset (i : Fin (m + 2)) (hi : (i : ℕ) < m) : E.D.t i ∈ E.Lset :=
  (E.peel_mem_W.1 ((E.t_mem_W i).2 hi)).resolve_left (E.D.Γ.adj_ne (E.D.t_adj i)).symm
lemma peel_hcon : ∀ x ∈ E.W, x ≠ E.D.ω → ∃ i : Fin (m + 2), (i : ℕ) < m ∧
    E.D.Γ.ReachIn {z | z ∈ E.W ∧ z ≠ E.D.ω} (E.D.t i) x := by
  intro x hx hxω
  have hxL : x ∈ E.Lset := (E.peel_mem_W.1 hx).resolve_left hxω
  obtain ⟨-, -, -, i, hi, hr⟩ := E.peel_mem_Lset.1 hxL
  refine ⟨i, hi, PGraph.peel_reachIn_of_forall hr fun w hw => ?_⟩
  have hti : E.D.t i ∈ {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}} :=
    ⟨E.D.Γ.adj_mem' (E.D.t_adj i), (E.D.Γ.adj_ne (E.D.t_adj i)).symm, E.hQt i hi⟩
  have hwA := E.D.Γ.reachIn_mem_of_mem hw hti
  exact ⟨E.peel_mem_W.2 (Or.inr (E.peel_mem_Lset.2 ⟨hwA.1, hwA.2.1, hwA.2.2, i, hi, hw⟩)),
    hwA.2.1⟩
lemma peel_sel_Lset {π' : Pairing m} (P' : E.old.Linkage π') {x : V} (hx : x ∈ P'.sel) :
    x ∈ E.Lset := by
  have h1 : x ∈ E.W := P'.sel_verts hx
  have h2 : x ≠ E.D.ω := by
    rintro rfl
    exact P'.ω_not_mem_sel hx
  exact (E.peel_mem_W.1 h1).resolve_left h2
lemma peel_old_inducedIn : E.old.Γ.InducedIn E.D.Γ :=
  E.D.sub_inducedIn E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W
lemma peel_old_noFree : E.old.NoFree := by
  intro x hx hxω
  obtain ⟨i, hi, hr⟩ := E.peel_hcon x hx hxω
  refine ⟨⟨i, hi⟩, ?_⟩
  have ht : E.old.t ⟨i, hi⟩ = E.D.t i := congrArg E.D.t (Fin.ext rfl)
  rw [ht]
  have h2 := E.peel_old_inducedIn.reachIn_of hr (fun z hz => hz.1)
  refine E.old.Γ.reachIn_mono ?_ h2
  intro z hz
  exact ⟨hz.1, hz.2, fun h => h⟩
end ExtData
namespace PDisc
variable {V : Type*}
private lemma peel_extendLast_lt {m : ℕ} (P : Pairing m) (i : Fin m) :
    P.extendLast.π (Fin.castLE (by omega) i) = Fin.castLE (by omega) (P.π i) := by
  have hi : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
  show (if h : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m then
      Fin.castLE (by omega) (P.π ⟨_, h⟩)
    else if ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) = m then
      (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
  simp only [hi, ↓reduceDIte]
  rfl
private lemma peel_extendLast_m {m : ℕ} (P : Pairing m) :
    P.extendLast.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
  show (if h : m < m then Fin.castLE (by omega) (P.π ⟨m, h⟩)
    else if m = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
  simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
private lemma peel_extendLast_val {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (hi : (i : ℕ) < m) :
    ((P.extendLast.π i : Fin (m + 2)) : ℕ) < m := by
  have e : i = Fin.castLE (by omega) (⟨i, hi⟩ : Fin m) := Fin.ext rfl
  rw [e, peel_extendLast_lt]
  simp
theorem peel {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree) (π' : Pairing m)
    (L0 : D.Linkage π'.extendLast) :
    ∃ (D' : PDisc V m) (L0' : D'.Linkage π'),
      D'.NoFree ∧ D'.ω = D.ω ∧ (∀ i : Fin m, D'.t i = D.t (Fin.castLE (by omega) i)) ∧
      D'.Γ.verts ⊆ D.Γ.verts ∧ (∀ u v, D'.Γ.adj u v → D.Γ.adj u v) ∧
      ∀ P' : D'.Linkage π', P'.IsTutte → P'.Ctrl ⟨m - 1, by omega⟩ →
        ∃ L : D.Linkage π'.extendLast, L.IsTutte ∧ L.Ctrl ⟨m, by omega⟩ ∧
          (∀ i : Fin m, L.path (Fin.castLE (by omega) i) = P'.path i) ∧
          (∀ j : Fin m, (j : ℕ) + 1 < m → P'.Ctrl j →
            (∀ x ∈ D.seg (Fin.castLE (by omega) j), x ∉ P'.sel →
              ¬ D.ReachOff {z | z ∈ P'.sel} x (D.t ⟨m, by omega⟩)) →
            L.Ctrl (Fin.castLE (by omega) j)) := by
  have hW : D.Γ.IsPathFT (L0.path ⟨m, by omega⟩) (D.t ⟨m, by omega⟩) (D.t ⟨m + 1, by omega⟩) := by
    have h := L0.isPath ⟨m, by omega⟩
    rwa [peel_extendLast_m] at h
  have hmi : ∀ i : Fin (m + 2), (i : ℕ) < m →
      (⟨m, by omega⟩ : Fin (m + 2)) ≠ i ∧ (⟨m, by omega⟩ : Fin (m + 2)) ≠ π'.extendLast.π i := by
    intro i hi
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : m = (i : ℕ) := congrArg Fin.val h
      omega
    · have h1 : m = ((π'.extendLast.π i : Fin (m + 2)) : ℕ) := congrArg Fin.val h
      have h2 := peel_extendLast_val π' i hi
      omega
  have hWt : ∀ i : Fin (m + 2), (i : ℕ) < m → D.t i ∉ L0.path ⟨m, by omega⟩ := fun i hi =>
    L0.not_mem_of_mem (hmi i hi).1 (hmi i hi).2 (L0.t_mem_path i)
  obtain ⟨Pd, E, hEΓ, hEω, hEt, hPd, hPdt, hroot, hside, -, hsegQ⟩ :=
    outerPath hm D hfree hW (L0.avoid _) hWt
  have hEv : ∀ x, x ∈ E.D.Γ.verts ↔ x ∈ D.Γ.verts ∧ x ∉ Pd := by
    intro x; rw [hEΓ]; exact Finset.mem_sdiff
  have hEa : ∀ u v, E.D.Γ.adj u v ↔ D.Γ.adj u v ∧ u ∉ Pd ∧ v ∉ Pd := by
    intro u v; rw [hEΓ]
    show D.Γ.adj u v ∧ u ∈ D.Γ.verts \ Pd ∧ v ∈ D.Γ.verts \ Pd ↔ _
    constructor
    · rintro ⟨h, hu, hv⟩; exact ⟨h, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2⟩
    · rintro ⟨h, hu, hv⟩
      exact ⟨h, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem' h, hv⟩⟩
  have hEind : E.D.Γ.InducedIn D.Γ := by
    refine ⟨fun x hx => ((hEv x).1 hx).1, fun u v => ?_⟩
    rw [hEa, hEv, hEv]
    constructor
    · rintro ⟨h, hu, hv⟩; exact ⟨h, ⟨D.Γ.adj_mem h, hu⟩, ⟨D.Γ.adj_mem' h, hv⟩⟩
    · rintro ⟨h, ⟨-, hu⟩, ⟨-, hv⟩⟩; exact ⟨h, hu, hv⟩
  have hQv : ∀ q ∈ E.Q, q ∈ D.Γ.verts ∧ q ≠ D.ω ∧ q ∉ Pd := by
    intro q hq
    have h := (hEv q).1 (E.hQ.mem_verts hq)
    exact ⟨h.1, fun h' => E.hQω (by rw [hEω, ← h']; exact hq), h.2⟩
  have hLv : ∀ x ∈ E.Lset, x ∈ D.Γ.verts ∧ x ∉ Pd := fun x hx =>
    (hEv x).1 (E.peel_Lset_verts hx)
  have hLadj : ∀ x ∈ E.Lset, ∀ y, D.Γ.adj x y → y ≠ D.ω → y ∉ E.Q → y ∉ Pd → y ∈ E.Lset := by
    intro x hx y hxy hyω hyQ hyP
    exact E.peel_Lset_adj hx ((hEa x y).2 ⟨hxy, (hLv x hx).2, hyP⟩) (by rw [hEω]; exact hyω) hyQ
  have hold : ∀ i : Fin m, ∀ x ∈ L0.path (Fin.castLE (by omega) i), x ∈ E.Lset := by
    intro i
    have hiim : ((Fin.castLE (by omega) i : Fin (m + 2)) : ℕ) < m := i.isLt
    have hA0 : ∀ y ∈ L0.path (Fin.castLE (by omega) i),
        y ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ L0.path ⟨m, by omega⟩}} := by
      intro y hy
      refine ⟨(L0.isPath _).mem_verts hy, fun h => L0.avoid _ (h ▸ hy), ?_⟩
      exact L0.not_mem_of_mem (hmi _ hiim).1 (hmi _ hiim).2 hy
    have hnQP : ∀ y ∈ L0.path (Fin.castLE (by omega) i), y ∉ E.Q ∧ y ∉ Pd := by
      intro y hy
      have hr : D.ReachOff {z | z ∈ L0.path ⟨m, by omega⟩} (D.t (Fin.castLE (by omega) i)) y :=
        PGraph.peel_reach_prefix (L0.isPath _) hy hA0
      have hyW : y ∉ L0.path ⟨m, by omega⟩ := (hA0 y hy).2.2
      refine ⟨fun hq => ?_, fun hp => ?_⟩
      · rcases hside y (Or.inl hq) with h | h
        · exact hyW h
        · exact h _ hiim hr
      · rcases hside y (Or.inr hp) with h | h
        · exact hyW h
        · exact h _ hiim hr
    intro x hx
    have hr : D.Γ.ReachIn {z | z ∈ E.D.Γ.verts ∧ z ≠ E.D.ω ∧ z ∉ {z | z ∈ E.Q}}
        (D.t (Fin.castLE (by omega) i)) x :=
      PGraph.peel_reach_prefix (L0.isPath _) hx fun y hy =>
        ⟨(hEv y).2 ⟨(L0.isPath _).mem_verts hy, (hnQP y hy).2⟩,
          by rw [hEω]; exact fun h => L0.avoid _ (h ▸ hy), (hnQP y hy).1⟩
    have hr' := hEind.reachIn_of hr (fun z hz => hz.1)
    rw [← hEt] at hr'
    exact E.peel_mem_Lset.2 ⟨(hEv x).2 ⟨(L0.isPath _).mem_verts hx, (hnQP x hx).2⟩,
      by rw [hEω]; exact fun h => L0.avoid _ (h ▸ hx), (hnQP x hx).1, _, hiim, hr'⟩
  have hOI : E.old.Γ.InducedIn E.D.Γ := E.peel_old_inducedIn
  have hOD : E.old.Γ.InducedIn D.Γ := hOI.trans hEind
  have hot : ∀ i : Fin m, E.old.t i = D.t (Fin.castLE (by omega) i) := by
    intro i; show E.D.t _ = _; rw [hEt]
  let L0' : E.old.Linkage π' :=
    { path := fun i => L0.path (Fin.castLE (by omega) i)
      isPath := fun i => by
        rw [hot, hot]
        have h := L0.isPath (Fin.castLE (by omega) i)
        rw [peel_extendLast_lt] at h
        exact hOD.isPathFT_of h fun z hz => E.peel_mem_W.2 (Or.inr (hold i z hz))
      symm := fun i => by
        have h := L0.symm (Fin.castLE (by omega) i)
        rw [peel_extendLast_lt] at h
        exact h
      avoid := fun i => by
        show E.D.ω ∉ _
        rw [hEω]; exact L0.avoid _
      disj := fun i j hji hjπ => by
        refine L0.disj (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) ?_ ?_
        · exact fun h => hji (Fin.castLE_injective _ h)
        · rw [peel_extendLast_lt]; exact fun h => hjπ (Fin.castLE_injective _ h) }
  refine ⟨E.old, L0', E.peel_old_noFree, hEω, hot, fun x hx => hOD.1 hx,
    fun u v h => hOD.adj h, ?_⟩
  intro P' hT hC
  obtain ⟨L, hLold, hLnew, hLT, hLC, -, -, -⟩ := E.extend P' hT hC none
    (fun k0 hk0 => by simp at hk0) False False (fun h => h.elim) (fun h => h.elim)
    (fun h => h.elim) (fun h => h.elim) (fun h => h.elim)
  let L' : D.Linkage π'.extendLast := L.transfer hEω (fun i => by rw [hEt]) hEind
  have hL'S : L'.S = L.S := Linkage.transfer_S L hEω _ hEind
  obtain ⟨rt, hrt⟩ : ∃ rt : V → V, ∀ y ∈ Pd, rt y ∈ E.Q ∧ ∀ y', D.ReachOff {z | z ∈ E.Q} y y' →
      y' ∈ Pd ∧ ∀ z, D.Γ.adj y' z → z ∈ Pd ∨ z = rt y := by
    refine ⟨fun y => if h : y ∈ Pd then Classical.choose (hroot y h) else y, fun y hy => ?_⟩
    dsimp only
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (hroot y hy)
  have hhang : D.Γ.HangsOn (↑Pd : Set V) rt := by
    intro y hy
    obtain ⟨hq, hP⟩ := hrt y hy
    refine ⟨fun h => (hPd _ h).2.2 hq, fun y' hr z hz => (hP y' ?_).2 z hz⟩
    refine D.Γ.reachIn_mono ?_ hr
    intro w hw
    exact ⟨(hPd w hw).1, (hPd w hw).2.1, (hPd w hw).2.2⟩
  have hHv : ∀ x ∈ D.Γ.verts, x ∈ E.D.Γ.verts ↔ x ∉ (↑Pd : Set V) := fun x hx =>
    ⟨fun h => ((hEv x).1 h).2, fun h => (hEv x).2 ⟨hx, h⟩⟩
  have hSPd : ∀ s ∈ L.S, s ∉ (↑Pd : Set V) := fun s hs => ((hEv s).1 (L.S_verts hs)).2
  have hQsegE : ∀ q ∈ E.Q, q ∈ E.D.seg ⟨m, by omega⟩ := by
    intro q hq
    refine ⟨fun h => E.hQω (h ▸ hq), ?_⟩
    obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem (List.mem_reverse.2 hq)
    refine ⟨k + 2, ?_⟩
    rw [E.facial.1 k (by simpa using hk), List.getD_eq_getElem _ _ hk]
    exact hkq
  refine ⟨L', ?_, ?_, fun i => hLold i, ?_⟩
  · show D.Γ.IsTutte L'.S
    rw [hL'S]
    exact hhang.isTutte hEind hHv hSPd hLT
  · show D.Γ.Controls L'.S (D.seg ⟨m, by omega⟩)
    rw [hL'S]
    refine hhang.controls hEind hHv hSPd hLC ?_ ?_
    · intro y hy hyP
      rcases hsegQ y hy with h | h
      · exact Or.inl (hQsegE y h)
      · exact absurd h hyP
    · intro y _ hyP
      exact Or.inl (hQsegE _ (hrt y hyP).1)
  intro j hj hCj hsep
  show D.Γ.Controls L'.S (D.seg (Fin.castLE (by omega) j))
  rw [hL'S, PGraph.controls_iff]
  intro x hxseg hxS
  have hselL : ∀ p ∈ P'.sel, p ∈ E.Lset := fun p hp => E.peel_sel_Lset P' hp
  have hselS : ∀ p ∈ P'.sel, p ∈ L.S := by
    intro p hp
    obtain ⟨i, hi⟩ := P'.mem_sel.1 hp
    exact L.mem_S.2 (Or.inr (L.mem_sel.2 ⟨Fin.castLE (by omega) i, by rw [hLold i]; exact hi⟩))
  have hSdesc : ∀ s ∈ L.S, s = D.ω ∨ s ∈ P'.sel ∨ s ∈ L.path ⟨m, by omega⟩ := by
    intro s hs
    rcases L.mem_S.1 hs with h | h
    · exact Or.inl (h.trans hEω)
    obtain ⟨i, hi⟩ := L.mem_sel.1 h
    by_cases him : (i : ℕ) < m
    · right; left
      have e : i = Fin.castLE (by omega) (⟨i, him⟩ : Fin m) := Fin.ext rfl
      rw [e, hLold] at hi
      exact P'.mem_sel.2 ⟨_, hi⟩
    · right; right
      by_cases him' : (i : ℕ) = m
      · have e : i = ⟨m, by omega⟩ := Fin.ext him'
        rw [e] at hi; exact hi
      · have e : i = ⟨m + 1, by omega⟩ := by
          apply Fin.ext; show (i : ℕ) = m + 1; have := i.isLt; omega
        rw [e] at hi
        have h2 := L.symm ⟨m, by omega⟩
        rw [peel_extendLast_m] at h2
        rw [h2] at hi
        exact List.mem_reverse.1 hi
  have hselQ : ∀ p ∈ P'.sel, p ∉ E.Q := fun p hp => E.peel_Lset_not_Q (hselL p hp)
  have htm : D.t ⟨m, by omega⟩ ∈ E.Q := by rw [← hEt]; exact E.hQ.first_mem
  have hQR : ∀ q ∈ E.Q, D.ReachOff {z | z ∈ P'.sel} q (D.t ⟨m, by omega⟩) := by
    intro q hq
    have h1 := hEind.isPathFT E.hQ
    rw [hEt] at h1
    exact D.Γ.reachIn_symm (PGraph.peel_reach_prefix h1 hq fun y hy =>
      ⟨(hQv y hy).1, (hQv y hy).2.1, fun h => hselQ y h hy⟩)
  have hA'tm : D.t ⟨m, by omega⟩ ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} :=
    ⟨(hQv _ htm).1, (hQv _ htm).2.1, fun h => hselQ _ h htm⟩
  have hRmem : ∀ y, D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) →
      y ∈ D.Γ.verts ∧ y ≠ D.ω ∧ y ∉ P'.sel := fun y hy =>
    D.Γ.reachIn_mem_of_mem (D.Γ.reachIn_symm hy) hA'tm
  have hRadj : ∀ y z, D.Γ.adj y z → z ≠ D.ω → z ∉ P'.sel →
      D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) →
      D.ReachOff {z | z ∈ P'.sel} z (D.t ⟨m, by omega⟩) := by
    intro y z hyz hzω hzs hy
    exact D.Γ.reachIn_trans (D.Γ.reachIn_of_adj (D.Γ.adj_symm hyz)
      (show z ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} from
        ⟨D.Γ.adj_mem' hyz, hzω, hzs⟩) (hRmem y hy)) hy
  have hxv : x ∈ D.Γ.verts := (Finset.mem_sdiff.1 hxS).1
  have hxnS : x ∉ L.S := (Finset.mem_sdiff.1 hxS).2
  have hxR : ¬ D.ReachOff {z | z ∈ P'.sel} x (D.t ⟨m, by omega⟩) :=
    hsep x hxseg (fun h => hxnS (hselS x h))
  have hωS : D.ω ∈ L.S := by rw [← hEω]; exact L.ω_mem_S
  have hCA : ∀ w ∈ D.Γ.comp L.S x, D.ReachOff {z | z ∈ P'.sel} x w := by
    intro w hw
    refine D.Γ.reachIn_mono ?_ (D.Γ.mem_comp.1 hw).2
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
    exact ⟨hz1, fun h => hz2 (h ▸ hωS), fun h => hz2 (hselS z h)⟩
  have hCR : ∀ w ∈ D.Γ.comp L.S x, ¬ D.ReachOff {z | z ∈ P'.sel} w (D.t ⟨m, by omega⟩) :=
    fun w hw h => hxR (D.Γ.reachIn_trans (hCA w hw) h)
  by_cases hxPd : x ∈ Pd
  ·
    rcases hhang.att_of_mem hSPd (show x ∈ (↑Pd : Set V) from hxPd) with h | h
    · exact (Finset.card_le_card h).trans (by simp)
    · exact absurd (hQR _ (hrt x hxPd).1) (hCR _ h)
  have hxL : x ∈ E.Lset := by
    obtain ⟨i, hi⟩ := hfree x hxv (fun h => hxnS (h ▸ hωS))
    have key : ∀ y, D.ReachOff ∅ (D.t i) y →
        D.ReachOff {z | z ∈ P'.sel} y (D.t ⟨m, by omega⟩) ∨ y ∈ E.Lset ∨ y ∈ Pd := by
      intro y hy
      unfold PDisc.ReachOff PGraph.ReachIn at hy
      induction hy with
      | refl =>
        by_cases him : (i : ℕ) < m
        · exact Or.inr (Or.inl (by rw [← hEt]; exact E.peel_t_mem_Lset i him))
        · left
          apply hQR
          have hi2 := i.isLt
          rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
          · have e' : i = ⟨m, by omega⟩ := Fin.ext e
            rw [e', ← hEt]; exact E.hQ.first_mem
          · have e' : i = ⟨m + 1, by omega⟩ := Fin.ext e
            rw [e', ← hEt]; exact E.hQ.last_mem
      | @tail b c _ hbc ih =>
        obtain ⟨hbcadj, -, hc⟩ := hbc
        have hcω : c ≠ D.ω := hc.2.1
        rcases ih with hb | hb | hb
        · by_cases hcs : c ∈ P'.sel
          · exact Or.inr (Or.inl (hselL c hcs))
          · exact Or.inl (hRadj b c hbcadj hcω hcs hb)
        · by_cases hcQ : c ∈ E.Q
          · exact Or.inl (hQR c hcQ)
          by_cases hcP : c ∈ Pd
          · exact Or.inr (Or.inr hcP)
          exact Or.inr (Or.inl (hLadj b hb c hbcadj hcω hcQ hcP))
        · by_cases hcP : c ∈ Pd
          · exact Or.inr (Or.inr hcP)
          rcases ((hrt b hb).2 b (D.Γ.reachIn_refl _ _)).2 c hbcadj with h | h
          · exact absurd h hcP
          · left; rw [h]; exact hQR _ (hrt b hb).1
    rcases key x hi with h | h | h
    · exact absurd h hxR
    · exact h
    · exact absurd h hxPd
  have hCL : ∀ w, D.Γ.ReachIn ↑(D.Γ.verts \ L.S) x w → w ∈ E.Lset := by
    intro w hr
    unfold PGraph.ReachIn at hr
    induction hr with
    | refl => exact hxL
    | @tail b c hb hbc ih =>
      have hcC : c ∈ D.Γ.comp L.S x :=
        D.Γ.mem_comp.2 ⟨hbc.2.2, Relation.ReflTransGen.tail hb hbc⟩
      obtain ⟨-, hcS⟩ := Finset.mem_sdiff.1 hbc.2.2
      have hcω : c ≠ D.ω := fun h => hcS (h ▸ hωS)
      have hcQ : c ∉ E.Q := fun h => hCR c hcC (hQR c h)
      have hcP : c ∉ Pd := by
        intro hcP
        rcases ((hrt c hcP).2 c (D.Γ.reachIn_refl _ _)).2 b (D.Γ.adj_symm hbc.1) with h | h
        · exact (hLv b ih).2 h
        · exact E.peel_Lset_not_Q ih (by rw [h]; exact (hrt c hcP).1)
      exact hLadj b ih c hbc.1 hcω hcQ hcP
  have hxW : x ∈ E.W := E.peel_mem_W.2 (Or.inr hxL)
  have hP'S : ∀ z, z ∈ P'.S ↔ z = E.D.ω ∨ z ∈ P'.sel := fun z => P'.mem_S
  have hxP'S : x ∉ P'.S := by
    intro h
    rcases (hP'S x).1 h with h | h
    · exact E.peel_Lset_ne hxL h
    · exact hxnS (hselS x h)
  have hatt : D.Γ.att L.S x ⊆ E.old.Γ.att P'.S x := by
    intro p hp
    obtain ⟨hpS, w, hwC, hwp⟩ := D.Γ.mem_att.1 hp
    have hwL : w ∈ E.Lset := hCL w (D.Γ.mem_comp.1 hwC).2
    have hwA : w ∈ D.Γ.verts ∧ w ≠ D.ω ∧ w ∉ P'.sel := by
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 (D.Γ.comp_subset _ _ hwC)
      exact ⟨hw1, fun h => hw2 (h ▸ hωS), fun h => hw2 (hselS w h)⟩
    have hpsel : p ∈ P'.sel := by
      rcases hSdesc p hpS with h | h | h
      · exfalso
        apply L'.ω_not_mem_att x
        rw [hL'S, ← h]; exact hp
      · exact h
      · by_contra hpn
        apply hCR w hwC
        have hpv : p ∈ E.D.Γ.verts := (L.isPath ⟨m, by omega⟩).mem_verts h
        have hpω : p ≠ D.ω := by rw [← hEω]; exact fun e => L.avoid _ (e ▸ h)
        have hRp : D.ReachOff {z | z ∈ P'.sel} p (D.t ⟨m, by omega⟩) := by
          by_cases hpQ : p ∈ E.Q
          · exact hQR p hpQ
          rcases hLnew p h with hq | hnL | ⟨-, w', hw', q, hq, hw'q⟩
          · exact absurd hq hpQ
          · exact absurd (hLadj w hwL p hwp hpω hpQ ((hEv p).1 hpv).2) hnL
          · have hr := hOD.reachIn (E.old.Γ.mem_comp.1 hw').2
            have hr' : D.ReachOff {z | z ∈ P'.sel} p w' := by
              refine D.Γ.reachIn_mono ?_ hr
              intro z hz
              obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz
              exact ⟨hOD.1 hz1, fun e => hz2 ((hP'S z).2 (Or.inl (e.trans hEω.symm))),
                fun e => hz2 ((hP'S z).2 (Or.inr e))⟩
            have hw'A : w' ∈ D.Γ.verts ∧ w' ≠ D.ω ∧ w' ∉ P'.sel :=
              D.Γ.reachIn_mem_of_mem hr'
                (show p ∈ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ {z | z ∈ P'.sel}} from
                  ⟨((hEv p).1 hpv).1, hpω, hpn⟩)
            exact D.Γ.reachIn_trans hr'
              (hRadj q w' (D.Γ.adj_symm (hEind.adj hw'q)) hw'A.2.1 hw'A.2.2 (hQR q hq))
        exact hRadj p w (D.Γ.adj_symm hwp) hwA.2.1 hwA.2.2 hRp
    have hpL := hselL p hpsel
    refine E.old.Γ.mem_att.2 ⟨(hP'S p).2 (Or.inr hpsel), w, ?_, ?_⟩
    · have hCW : ∀ z ∈ D.Γ.comp L.S x, z ∈ E.old.Γ.verts \ P'.S := by
        intro z hz
        have hzL := hCL z (D.Γ.mem_comp.1 hz).2
        refine Finset.mem_sdiff.2 ⟨E.peel_mem_W.2 (Or.inr hzL), fun h => ?_⟩
        rcases (hP'S z).1 h with h | h
        · exact E.peel_Lset_ne hzL h
        · exact (D.Γ.not_mem_of_mem_comp hz) (hselS z h)
      refine E.old.Γ.mem_comp.2 ⟨hCW w hwC, ?_⟩
      have h1 := D.Γ.reachIn_comp (D.Γ.mem_comp.1 hwC).2
      have h2 := hOD.reachIn_of h1 (fun z hz => (Finset.mem_sdiff.1 (hCW z hz)).1)
      exact E.old.Γ.reachIn_mono (fun z hz => hCW z hz) h2
    · exact (hOI.2 w p).2 ⟨(hEa w p).2 ⟨hwp, (hLv w hwL).2, (hLv p hpL).2⟩,
        E.peel_mem_W.2 (Or.inr hwL), E.peel_mem_W.2 (Or.inr hpL)⟩
  have hxsegE : x ∈ E.D.seg (Fin.castLE (by omega) j) := by
    obtain ⟨hxω, hxf⟩ := hxseg
    have hjm : ((Fin.castLE (by omega) j : Fin (m + 2)) : ℕ) < m := j.isLt
    obtain ⟨w0, hw0⟩ := E.D.sub_deg E.W E.W_sub E.ω_mem_W E.t_mem_W E.peel_hcon hxW
      (E.peel_Lset_ne hxL)
    have hxdeg : ∃ w, E.D.Γ.adj x w := ⟨w0, hw0.1⟩
    have hconn : E.D.Γ.ReachIn ↑E.D.Γ.verts (E.D.t (Fin.castLE (by omega) j)) x := by
      have h1 := E.D.Γ.reachIn_of_restrict _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W
        E.peel_hcon ((E.t_mem_W (Fin.castLE (by omega) j)).2 hjm))
      have h2 := E.D.Γ.reachIn_of_restrict _ (E.D.sub_reach_ω E.W E.W_sub E.ω_mem_W E.t_mem_W
        E.peel_hcon hxW)
      exact E.D.Γ.reachIn_mono (fun z hz => E.W_sub hz)
        (E.D.Γ.reachIn_trans h1 (E.D.Γ.reachIn_symm h2))
    refine ⟨by rw [hEω]; exact hxω, ?_⟩
    show E.D.Γ.OnFace (E.D.t (Fin.castLE (by omega) j)) E.D.ω x
    rw [hEΓ] at hconn hxdeg ⊢
    rw [hEt] at hconn ⊢
    rw [hEω]
    have h0 : D.Γ.adj (D.t (Fin.castLE (by omega) j)) D.ω := D.Γ.adj_symm (D.t_adj _)
    have hωP : D.ω ∉ Pd := fun h => (hPd _ h).2.1 rfl
    obtain ⟨u, hu⟩ := D.Γ.onFace_merged (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset) h0 hxf
    exact D.Γ.merged_onFace _ h0
      ⟨h0, Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h0, hPdt _⟩, Finset.mem_sdiff.2 ⟨D.ω_mem, hωP⟩⟩
      PGraph.Merged.base hu (Finset.mem_sdiff.2 ⟨hxv, hxPd⟩) hxdeg hconn
  have hxold : x ∈ E.old.seg j :=
    E.D.sub_seg_lt E.W E.W_sub E.ω_mem_W (by have := E.hm; omega) (by omega) E.t_mem_W
      E.peel_hcon hxW (Fin.castLE (by omega) j) hj hxsegE
  exact (Finset.card_le_card hatt).trans
    ((E.old.Γ.controls_iff.1 hCj) x hxold (Finset.mem_sdiff.2 ⟨hxW, hxP'S⟩))
end PDisc
end GNW
end

-- === MOD 108: GNW.DiscPairing ===
section
namespace GNW
namespace Pairing
variable {n : ℕ} (P : Pairing n)
public def succ (i : Fin n) : Fin n := finRotate n i
public def pred (i : Fin n) : Fin n := (finRotate n).symm i
lemma π_injective : Function.Injective P.π := fun i j h => by
  rw [← P.invol i, ← P.invol j, h]
lemma val_finRotate (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
lemma val_succ (i : Fin n) : (succ i).val = (i.val + 1) % n := val_finRotate i
lemma mod_succ_cases (x m : ℕ) (h : x < m) :
    ((x + 1) % m = x + 1 ∧ x + 1 < m) ∨ ((x + 1) % m = 0 ∧ x + 1 = m) := by
  by_cases h' : x + 1 < m
  · exact Or.inl ⟨Nat.mod_eq_of_lt h', h'⟩
  · have e : x + 1 = m := by omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩
lemma val_succ_cases (i : Fin n) :
    ((succ i).val = i.val + 1 ∧ i.val + 1 < n) ∨ ((succ i).val = 0 ∧ i.val + 1 = n) := by
  rw [val_succ]; exact mod_succ_cases _ _ i.isLt
lemma succ_pred (i : Fin n) : succ (pred i) = i := Equiv.apply_symm_apply _ _
lemma val_pred_cases (i : Fin n) :
    ((pred i).val + 1 = i.val) ∨ ((pred i).val + 1 = n ∧ i.val = 0) := by
  have := val_succ_cases (pred i)
  rw [succ_pred] at this
  omega
lemma succ_mk {x : ℕ} (h : x + 1 < n) : succ (⟨x, by omega⟩ : Fin n) = ⟨x + 1, h⟩ := by
  apply Fin.ext
  have h' := val_succ_cases (⟨x, by omega⟩ : Fin n)
  dsimp only at h' ⊢
  omega
lemma pred_mk {x : ℕ} (h0 : 0 < x) (h : x < n) : pred (⟨x, h⟩ : Fin n) = ⟨x - 1, by omega⟩ := by
  apply Fin.ext
  have h' := val_pred_cases (⟨x, h⟩ : Fin n)
  dsimp only at h' ⊢
  omega
lemma pred_zero (h : 0 < n) : pred (⟨0, h⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
  apply Fin.ext
  have h' := val_pred_cases (⟨0, h⟩ : Fin n)
  dsimp only at h' ⊢
  omega
lemma val_rot (m : ℕ) (x : Fin n) : ((finRotate n ^ m) x).val = (x.val + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod, Nat.add_assoc]
lemma rot_val_cases (k x : Fin n) :
    (((finRotate n ^ (k : ℕ)) x).val = x.val + k.val ∧ x.val + k.val < n) ∨
    (((finRotate n ^ (k : ℕ)) x).val + n = x.val + k.val ∧ n ≤ x.val + k.val) := by
  rw [val_rot]
  have := x.isLt
  have := k.isLt
  by_cases h : x.val + k.val < n
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    have e : (x.val + k.val) % n = x.val + k.val - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
lemma rot_comm (m : ℕ) (x : Fin n) :
    (finRotate n ^ m) (finRotate n x) = finRotate n ((finRotate n ^ m) x) := by
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
lemma rot_comm_symm (m : ℕ) (x : Fin n) :
    (finRotate n ^ m) ((finRotate n).symm x) = (finRotate n).symm ((finRotate n ^ m) x) := by
  rw [Equiv.eq_symm_apply, ← rot_comm, Equiv.apply_symm_apply]
lemma mem_leaves_iff (i : Fin n) : i ∈ P.leaves ↔ P.π i = i ∨ P.π i = succ i := by
  have e : P.π i = succ i ↔ (P.π i).val = (i.val + 1) % n := by rw [Fin.ext_iff, val_succ]
  rw [e]
  simp [leaves]
public def PairPeel (i : Fin n) : Prop := P.π i = succ i ∧ P.π (pred i) = succ (succ i)
public def SelfPeel (i : Fin n) : Prop := P.π i = i ∧ P.π (pred i) = succ i
public def Peelable (i : Fin n) : Prop := P.PairPeel i ∨ P.SelfPeel i
public def AllShort : Prop := ∀ i, P.π i = i ∨ P.π i = succ i ∨ succ (P.π i) = i
public def rotate (k : Fin n) : Pairing n where
  π i := (finRotate n ^ (k : ℕ)).symm (P.π ((finRotate n ^ (k : ℕ)) i))
  invol i := by simp [P.invol]
lemma rotate_π (k i : Fin n) :
    (P.rotate k).π i = (finRotate n ^ (k : ℕ)).symm (P.π ((finRotate n ^ (k : ℕ)) i)) := rfl
lemma rotate_π_eq_iff (k i j : Fin n) :
    (P.rotate k).π i = j ↔ P.π ((finRotate n ^ (k : ℕ)) i) = (finRotate n ^ (k : ℕ)) j := by
  rw [rotate_π, Equiv.symm_apply_eq]
lemma rotate_noncrossing (k : Fin n) (h : P.NonCrossing) : (P.rotate k).NonCrossing := by
  intro a b hab hb hc
  have eA : P.π ((finRotate n ^ (k : ℕ)) a) = (finRotate n ^ (k : ℕ)) ((P.rotate k).π a) :=
    (P.rotate_π_eq_iff k a _).1 rfl
  have eB : P.π ((finRotate n ^ (k : ℕ)) b) = (finRotate n ^ (k : ℕ)) ((P.rotate k).π b) :=
    (P.rotate_π_eq_iff k b _).1 rfl
  have eC : P.π ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) = (finRotate n ^ (k : ℕ)) a := by
    rw [← eA, P.invol]
  have eD : P.π ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) = (finRotate n ^ (k : ℕ)) b := by
    rw [← eB, P.invol]
  rw [Fin.lt_def] at hab hb hc
  have hA := rot_val_cases k a
  have hB := rot_val_cases k b
  have hC := rot_val_cases k ((P.rotate k).π a)
  have hD := rot_val_cases k ((P.rotate k).π b)
  have key :
      (((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val ∧ ((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val) ∨
      (((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val ∧ ((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val ∧
        ((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val) ∨
      (((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val ∧ ((finRotate n ^ (k : ℕ)) a).val < ((finRotate n ^ (k : ℕ)) b).val) ∨
      (((finRotate n ^ (k : ℕ)) b).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)).val < ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val ∧
        ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)).val < ((finRotate n ^ (k : ℕ)) a).val) := by
    omega
  rcases key with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
  · exact h ((finRotate n ^ (k : ℕ)) a) ((finRotate n ^ (k : ℕ)) b) x1 (by rw [Fin.lt_def, eA]; exact x2)
      (by rw [Fin.lt_def, eA, eB]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) ((finRotate n ^ (k : ℕ)) a) x1 (by rw [Fin.lt_def, eD]; exact x2)
      (by rw [Fin.lt_def, eD, eA]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) ((finRotate n ^ (k : ℕ)) ((P.rotate k).π b)) x1
      (by rw [Fin.lt_def, eC]; exact x2) (by rw [Fin.lt_def, eC, eD]; exact x3)
  · exact h ((finRotate n ^ (k : ℕ)) b) ((finRotate n ^ (k : ℕ)) ((P.rotate k).π a)) x1 (by rw [Fin.lt_def, eB]; exact x2)
      (by rw [Fin.lt_def, eB, eC]; exact x3)
lemma mem_rotate_leaves (k i : Fin n) :
    i ∈ (P.rotate k).leaves ↔ (finRotate n ^ (k : ℕ)) i ∈ P.leaves := by
  simp only [mem_leaves_iff, succ, rotate_π_eq_iff, rot_comm]
lemma rotate_leaves_card (k : Fin n) : (P.rotate k).leaves.card = P.leaves.card := by
  refine Finset.card_nbij' (fun i => (finRotate n ^ (k : ℕ)) i)
    (fun j => (finRotate n ^ (k : ℕ)).symm j) ?_ ?_ ?_ ?_
  · intro i hi
    exact (P.mem_rotate_leaves k i).1 hi
  · intro j hj
    have : (finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm j) ∈ P.leaves := by
      rw [Equiv.apply_symm_apply]; exact hj
    exact (P.mem_rotate_leaves k _).2 this
  · intro i _
    simp
  · intro j _
    simp
lemma rotate_pairPeel (k i : Fin n) :
    (P.rotate k).PairPeel i ↔ P.PairPeel ((finRotate n ^ (k : ℕ)) i) := by
  simp only [PairPeel, succ, pred, rotate_π_eq_iff, rot_comm, rot_comm_symm]
lemma rotate_selfPeel (k i : Fin n) :
    (P.rotate k).SelfPeel i ↔ P.SelfPeel ((finRotate n ^ (k : ℕ)) i) := by
  simp only [SelfPeel, succ, pred, rotate_π_eq_iff, rot_comm, rot_comm_symm]
public def v (x : ℕ) : ℕ := if h : x < n then (P.π ⟨x, h⟩).val else x
lemma v_mk {x : ℕ} (h : x < n) : P.v x = (P.π ⟨x, h⟩).val := by simp [v, h]
lemma v_fin (i : Fin n) : P.v i.val = (P.π i).val := P.v_mk i.isLt
lemma v_of_ge {x : ℕ} (h : n ≤ x) : P.v x = x := by simp [v, show ¬ x < n by omega]
lemma v_lt {x : ℕ} (h : x < n) : P.v x < n := by
  rw [P.v_mk h]; exact (P.π _).isLt
lemma v_v (x : ℕ) : P.v (P.v x) = x := by
  by_cases h : x < n
  · rw [P.v_mk h, P.v_fin, P.invol]
  · have e : P.v x = x := P.v_of_ge (by omega)
    rw [e, e]
lemma π_mk_eq_iff {x y : ℕ} (hx : x < n) (hy : y < n) :
    P.π ⟨x, hx⟩ = ⟨y, hy⟩ ↔ P.v x = y := by
  rw [P.v_mk hx, Fin.ext_iff]
lemma nc_v (hnc : P.NonCrossing) {a b : ℕ} (h1 : a < b) (h2 : b < P.v a) (h3 : P.v a < P.v b)
    (h4 : P.v b < n) : False := by
  have hb : b < n := by
    by_contra hb
    rw [P.v_of_ge (by omega)] at h4
    omega
  have ha : a < n := by omega
  have e1 := P.v_mk ha
  have e2 := P.v_mk hb
  exact hnc ⟨a, ha⟩ ⟨b, hb⟩ (show a < b from h1) (show b < (P.π ⟨a, ha⟩).val by omega)
    (show (P.π ⟨a, ha⟩).val < (P.π ⟨b, hb⟩).val by omega)
public def Closed (l r : ℕ) : Prop := ∀ x, l ≤ x → x < r → l ≤ P.v x ∧ P.v x < r
public def LinLeaf (l r x : ℕ) : Prop := l ≤ x ∧ x < r ∧ (P.v x = x ∨ P.v x = x + 1)
lemma inner_closed (hnc : P.NonCrossing) {l : ℕ} (_hl : l < P.v l) (hn : P.v l < n) :
    P.Closed (l + 1) (P.v l) := by
  intro x hx1 hx2
  have hvx : P.v x < n := P.v_lt (by omega)
  have hvvx := P.v_v x
  have hvvl := P.v_v l
  refine ⟨?_, ?_⟩
  · by_contra h
    rcases Nat.lt_or_ge (P.v x) l with h' | h'
    · exact P.nc_v hnc (a := P.v x) (b := l) h' (by rw [hvvx]; omega) (by rw [hvvx]; omega) hn
    · have e : P.v x = l := by omega
      have := congrArg P.v e
      rw [hvvx] at this
      omega
  · by_contra h
    rcases Nat.lt_or_ge (P.v l) (P.v x) with h' | h'
    · exact P.nc_v hnc (a := l) (b := x) (by omega) hx2 h' hvx
    · have e : P.v x = P.v l := by omega
      have := congrArg P.v e
      rw [hvvx, hvvl] at this
      omega
lemma rest_closed (hnc : P.NonCrossing) {l r : ℕ} (hcl : P.Closed l r) (hlr : l < r)
    (hr : r ≤ n) : P.Closed (P.v l + 1) r := by
  intro x hx1 hx2
  obtain ⟨hl1, hl2⟩ := hcl l le_rfl hlr
  obtain ⟨h1, h2⟩ := hcl x (by omega) hx2
  refine ⟨?_, h2⟩
  by_contra h
  have hvvx := P.v_v x
  have hvvl := P.v_v l
  rcases (show P.v x = l ∨ P.v x = P.v l ∨ (l < P.v x ∧ P.v x < P.v l) by omega) with
    e | e | ⟨e1, e2⟩
  · have := congrArg P.v e
    rw [hvvx] at this
    omega
  · have := congrArg P.v e
    rw [hvvx, hvvl] at this
    omega
  · have := P.inner_closed hnc (l := l) (by omega) (by omega) (P.v x) (by omega) e2
    rw [hvvx] at this
    omega
lemma exists_leaf (hnc : P.NonCrossing) :
    ∀ d l r, r - l = d → P.Closed l r → l < r → r ≤ n → ∃ x, P.LinLeaf l r x := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l r hd hcl hlr hr
    obtain ⟨h1, h2⟩ := hcl l le_rfl hlr
    by_cases hp : P.v l ≤ l + 1
    · exact ⟨l, le_rfl, hlr, by omega⟩
    · obtain ⟨x, hx1, hx2, hx3⟩ := ih (P.v l - (l + 1)) (by omega) (l + 1) (P.v l) rfl
        (P.inner_closed hnc (by omega) (by omega)) (by omega) (by omega)
      exact ⟨x, by omega, by omega, hx3⟩
lemma peel_or_two (hnc : P.NonCrossing) :
    ∀ d l r, r - l = d → P.Closed l r → l < r → r ≤ n →
      (∃ x y, x ≠ y ∧ P.LinLeaf l r x ∧ P.LinLeaf l r y) ∨
      (r = l + 1 ∧ P.v l = l) ∨ (r = l + 2 ∧ P.v l = l + 1) ∨
      (∃ i, l < i ∧ ((P.v i = i ∧ P.v (i - 1) = i + 1 ∧ i + 1 < r) ∨
        (P.v i = i + 1 ∧ P.v (i - 1) = i + 2 ∧ i + 2 < r))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro l r hd hcl hlr hr
    obtain ⟨h1, h2⟩ := hcl l le_rfl hlr
    by_cases hsplit : P.v l + 1 < r
    · left
      obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, l ≤ x ∧ x < P.v l + 1 ∧ (P.v x = x ∨ P.v x = x + 1) := by
        by_cases hp : P.v l ≤ l + 1
        · exact ⟨l, le_rfl, by omega, by omega⟩
        · obtain ⟨x, hx1, hx2, hx3⟩ := P.exists_leaf hnc _ (l + 1) (P.v l) rfl
            (P.inner_closed hnc (by omega) (by omega)) (by omega) (by omega)
          exact ⟨x, by omega, by omega, hx3⟩
      obtain ⟨y, hy1, hy2, hy3⟩ := P.exists_leaf hnc _ (P.v l + 1) r rfl
        (P.rest_closed hnc hcl hlr hr) hsplit hr
      exact ⟨x, y, by omega, ⟨hx1, by omega, hx3⟩, ⟨by omega, hy2, hy3⟩⟩
    · by_cases h0 : P.v l = l
      · right; left; exact ⟨by omega, h0⟩
      by_cases h1' : P.v l = l + 1
      · right; right; left; exact ⟨by omega, h1'⟩
      have hin := P.inner_closed hnc (l := l) (by omega) (by omega)
      rcases ih (P.v l - (l + 1)) (by omega) (l + 1) (P.v l) rfl hin (by omega) (by omega) with
        ⟨x, y, hxy, hx, hy⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi1, hi2⟩
      · left
        exact ⟨x, y, hxy, ⟨by have := hx.1; omega, by have := hx.2.1; omega, hx.2.2⟩,
          ⟨by have := hy.1; omega, by have := hy.2.1; omega, hy.2.2⟩⟩
      · right; right; right
        refine ⟨l + 1, by omega, Or.inl ⟨e2, ?_, by omega⟩⟩
        rw [Nat.add_sub_cancel]; omega
      · right; right; right
        refine ⟨l + 1, by omega, Or.inr ⟨e2, ?_, by omega⟩⟩
        rw [Nat.add_sub_cancel]; omega
      · right; right; right
        refine ⟨i, by omega, ?_⟩
        rcases hi2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · exact Or.inl ⟨a1, a2, by omega⟩
        · exact Or.inr ⟨a1, a2, by omega⟩
lemma peel_self_lin {i : ℕ} (h0 : 0 < i) (h1 : i + 1 < n) (hv : P.v i = i)
    (hv' : P.v (i - 1) = i + 1) : P.Peelable ⟨i, by omega⟩ := by
  right
  refine ⟨(P.π_mk_eq_iff _ _).2 hv, ?_⟩
  rw [pred_mk h0, succ_mk h1, P.π_mk_eq_iff]
  exact hv'
lemma peel_pair_lin {i : ℕ} (h0 : 0 < i) (h2 : i + 2 < n) (hv : P.v i = i + 1)
    (hv' : P.v (i - 1) = i + 2) : P.Peelable ⟨i, by omega⟩ := by
  left
  refine ⟨?_, ?_⟩
  · rw [succ_mk (x := i) (by omega), P.π_mk_eq_iff]; exact hv
  · rw [pred_mk h0, succ_mk (x := i) (by omega), succ_mk (x := i + 1) (by omega), P.π_mk_eq_iff]
    exact hv'
lemma peel_self_zero (h1 : 1 < n) (hv : P.v 0 = 0) (hv' : P.v (n - 1) = 1) :
    P.Peelable ⟨0, by omega⟩ := by
  right
  refine ⟨(P.π_mk_eq_iff _ _).2 hv, ?_⟩
  rw [pred_zero, succ_mk (x := 0) (by omega), P.π_mk_eq_iff]
  exact hv'
lemma peel_pair_zero (h2 : 2 < n) (hv : P.v 0 = 1) (hv' : P.v (n - 1) = 2) :
    P.Peelable ⟨0, by omega⟩ := by
  left
  refine ⟨?_, ?_⟩
  · rw [succ_mk (x := 0) (by omega), P.π_mk_eq_iff]; exact hv
  · rw [pred_zero, succ_mk (x := 0) (by omega), succ_mk (x := 0 + 1) (by omega), P.π_mk_eq_iff]
    exact hv'
lemma mem_leaves_of_v {x : ℕ} (hx : x < n) (h : P.v x = x ∨ P.v x = x + 1) :
    (⟨x, hx⟩ : Fin n) ∈ P.leaves := by
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [P.v_mk hx] at h
  rcases h with h | h
  · left; exact Fin.ext h
  · right
    have : x + 1 < n := by have := (P.π ⟨x, hx⟩).isLt; omega
    rw [Nat.mod_eq_of_lt this]; exact h
lemma core_contra (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) (hp : ∀ i, ¬ P.Peelable i)
    {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a + 3 ≤ n) (hva : P.v a = n - 1) : False := by
  have hvn : P.v (n - 1) = a := by rw [← hva, P.v_v]
  have hin : P.Closed (a + 1) (n - 1) := by
    have := P.inner_closed hnc (l := a) (by omega) (by omega)
    rwa [hva] at this
  have hout : P.Closed 0 a := by
    intro x _ hx
    refine ⟨Nat.zero_le _, ?_⟩
    by_contra h
    have hvvx := P.v_v x
    have hvx : P.v x < n := P.v_lt (by omega)
    rcases (show P.v x = a ∨ P.v x = n - 1 ∨ (a < P.v x ∧ P.v x < n - 1) by omega) with
      e | e | ⟨e1, e2⟩
    · have := congrArg P.v e
      rw [hvvx, hva] at this
      omega
    · have := congrArg P.v e
      rw [hvvx, hvn] at this
      omega
    · have := hin (P.v x) (by omega) e2
      rw [hvvx] at this
      omega
  have hI : ∃ x y, x ≠ y ∧ P.LinLeaf (a + 1) (n - 1) x ∧ P.LinLeaf (a + 1) (n - 1) y := by
    rcases P.peel_or_two hnc _ (a + 1) (n - 1) rfl hin (by omega) (by omega) with
      h | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi, h | h⟩
    · exact h
    · exact absurd (P.peel_self_lin (i := a + 1) (by omega) (by omega) e2
        (by rw [Nat.add_sub_cancel]; omega)) (hp _)
    · exact absurd (P.peel_pair_lin (i := a + 1) (by omega) (by omega) e2
        (by rw [Nat.add_sub_cancel]; omega)) (hp _)
    · exact absurd (P.peel_self_lin (by omega) (by omega) h.1 h.2.1) (hp _)
    · exact absurd (P.peel_pair_lin (by omega) (by omega) h.1 h.2.1) (hp _)
  have hO : ∃ x y, x ≠ y ∧ P.LinLeaf 0 a x ∧ P.LinLeaf 0 a y := by
    rcases P.peel_or_two hnc _ 0 a rfl hout (by omega) (by omega) with
      h | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨i, hi, h | h⟩
    · exact h
    · exact absurd (P.peel_self_zero (by omega) e2 (by omega)) (hp _)
    · exact absurd (P.peel_pair_zero (by omega) e2 (by omega)) (hp _)
    · exact absurd (P.peel_self_lin (by omega) (by omega) h.1 h.2.1) (hp _)
    · exact absurd (P.peel_pair_lin (by omega) (by omega) h.1 h.2.1) (hp _)
  obtain ⟨x1, y1, hxy1, ⟨hx1a, hx1b, hx1c⟩, ⟨hy1a, hy1b, hy1c⟩⟩ := hI
  obtain ⟨x2, y2, hxy2, ⟨hx2a, hx2b, hx2c⟩, ⟨hy2a, hy2b, hy2c⟩⟩ := hO
  have hS : ({⟨x1, by omega⟩, ⟨y1, by omega⟩, ⟨x2, by omega⟩, ⟨y2, by omega⟩} : Finset (Fin n)) ⊆
      P.leaves := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact P.mem_leaves_of_v _ hx1c
    · exact P.mem_leaves_of_v _ hy1c
    · exact P.mem_leaves_of_v _ hx2c
    · exact P.mem_leaves_of_v _ hy2c
  have hcard := Finset.card_le_card hS
  rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_pair (by simp [Fin.ext_iff]; omega)] at hcard
  omega
theorem allShort_of_not_peelable (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3)
    (hp : ∀ i, ¬ P.Peelable i) : P.AllShort := by
  intro i0
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hj := (P.π i0).isLt
  have hi := i0.isLt
  obtain ⟨k, hk⟩ : ∃ k : Fin n, ((P.π i0).val + 1 = n ∧ k.val = 0) ∨
      ((P.π i0).val + 1 < n ∧ k.val = (P.π i0).val + 1) := by
    by_cases h : (P.π i0).val + 1 = n
    · exact ⟨⟨0, by omega⟩, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨⟨(P.π i0).val + 1, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
  have hgl : (finRotate n ^ (k : ℕ)) ⟨n - 1, by omega⟩ = P.π i0 := by
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    omega
  set a' := (finRotate n ^ (k : ℕ)).symm i0 with ha'
  have hga : (finRotate n ^ (k : ℕ)) a' = i0 := by rw [ha', Equiv.apply_symm_apply]
  have hQ : (P.rotate k).π a' = ⟨n - 1, by omega⟩ := by
    rw [rotate_π_eq_iff, hga, hgl]
  have hA := rot_val_cases k a'
  rw [hga] at hA
  have hsi := val_succ_cases i0
  have hsj := val_succ_cases (P.π i0)
  have ha'n := a'.isLt
  have hne1 : a'.val + 1 ≠ n := by
    intro e
    apply h1
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    rw [hgl] at this
    omega
  have hne2 : a'.val + 2 ≠ n := by
    intro e
    apply h2
    apply Fin.ext
    have := rot_val_cases k ⟨n - 1, by omega⟩
    dsimp only at this
    rw [hgl] at this
    omega
  have hne3 : a'.val ≠ 0 := by
    intro e
    apply h3
    apply Fin.ext
    omega
  refine (P.rotate k).core_contra (a := a'.val) (P.rotate_noncrossing k hnc)
    (by rw [rotate_leaves_card]; exact hl) ?_ (by omega) (by omega) ?_
  · intro i hpi
    apply hp ((finRotate n ^ (k : ℕ)) i)
    rcases hpi with hpi | hpi
    · exact Or.inl ((P.rotate_pairPeel k i).1 hpi)
    · exact Or.inr ((P.rotate_selfPeel k i).1 hpi)
  · rw [(P.rotate k).v_fin, hQ]
lemma allShort_leaves (hs : P.AllShort) (i : Fin n) :
    (∃ j ∈ P.leaves, i = j ∨ i = succ j) := by
  rcases hs i with h | h | h
  · exact ⟨i, (P.mem_leaves_iff i).2 (Or.inl h), Or.inl rfl⟩
  · exact ⟨i, (P.mem_leaves_iff i).2 (Or.inr h), Or.inl rfl⟩
  · refine ⟨P.π i, (P.mem_leaves_iff _).2 (Or.inr ?_), Or.inr h.symm⟩
    rw [P.invol]; exact h.symm
end Pairing
public def Pairing.dropPair {m : ℕ} (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) : Pairing m where
  π i := ⟨(P.π ⟨i, by omega⟩ : ℕ), by
    have h' : P.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h, P.invol]
    have hi := i.isLt
    have hlt := (P.π ⟨i, by omega⟩).isLt
    have hne1 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h, Fin.ext_iff] at this
      dsimp only at this
      omega
    have hne2 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m + 1 := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m + 1, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h', Fin.ext_iff] at this
      dsimp only at this
      omega
    omega⟩
  invol i := by
    apply Fin.ext
    show (P.π ⟨(P.π ⟨i, _⟩ : ℕ), _⟩ : ℕ) = i
    rw [Fin.eta, P.invol]
public def Pairing.dropSelf {m : ℕ} (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) : Pairing m where
  π i := ⟨(P.π ⟨i, by omega⟩ : ℕ), by
    have hi := i.isLt
    have hlt := (P.π ⟨i, by omega⟩).isLt
    have hne1 : (P.π ⟨i, by omega⟩ : ℕ) ≠ m := by
      intro e
      have e2 : P.π ⟨i, by omega⟩ = ⟨m, by omega⟩ := Fin.ext e
      have := congrArg P.π e2
      rw [P.invol, h, Fin.ext_iff] at this
      dsimp only at this
      omega
    omega⟩
  invol i := by
    apply Fin.ext
    show (P.π ⟨(P.π ⟨i, _⟩ : ℕ), _⟩ : ℕ) = i
    rw [Fin.eta, P.invol]
namespace Pairing
lemma dropPair_π {m : ℕ} (P : Pairing (m + 2)) (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (i : Fin m) : ((P.dropPair h).π i : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := rfl
lemma dropSelf_π {m : ℕ} (P : Pairing (m + 1)) (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (i : Fin m) : ((P.dropSelf h).π i : ℕ) = (P.π ⟨i, by omega⟩ : ℕ) := rfl
lemma dropPair_noncrossing {m : ℕ} (P : Pairing (m + 2)) (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (hnc : P.NonCrossing) : (P.dropPair h).NonCrossing := by
  intro i j h1 h2 h3
  exact hnc ⟨i, by omega⟩ ⟨j, by omega⟩ h1 h2 h3
lemma dropSelf_noncrossing {m : ℕ} (P : Pairing (m + 1)) (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (hnc : P.NonCrossing) : (P.dropSelf h).NonCrossing := by
  intro i j h1 h2 h3
  exact hnc ⟨i, by omega⟩ ⟨j, by omega⟩ h1 h2 h3
lemma dropPair_leaves {m : ℕ} (hm : 2 ≤ m) (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (h' : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) :
    (P.dropPair h).leaves.card ≤ P.leaves.card ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ (P.dropPair h).leaves := by
  have hv' : (P.π ⟨m - 1, by omega⟩ : ℕ) = 0 := by rw [h']
  have hvm : (P.π ⟨m, by omega⟩ : ℕ) = m + 1 := by rw [h]
  refine ⟨?_, ?_⟩
  · refine Finset.card_le_card_of_injOn
      (fun i : Fin m => if (i : ℕ) = m - 1 then (⟨m, by omega⟩ : Fin (m + 2)) else ⟨i, by omega⟩)
      ?_ ?_
    · intro i hi
      have hi' : i ∈ (P.dropPair h).leaves := hi
      show _ ∈ P.leaves
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hi' ⊢
      rw [dropPair_π] at hi'
      have hc1 := mod_succ_cases (i : ℕ) m i.isLt
      split_ifs with hi1
      · right
        dsimp only
        rw [hvm, Nat.mod_eq_of_lt (by omega)]
      · dsimp only
        have hc2 := mod_succ_cases (i : ℕ) (m + 2) (by omega)
        omega
    · intro i _ j _ hij
      simp only at hij
      apply Fin.ext
      split_ifs at hij with hi1 hj1 hj1 <;> rw [Fin.ext_iff] at hij <;> dsimp only at hij <;> omega
  · simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    right
    rw [dropPair_π]
    dsimp only
    rw [hv', show m - 1 + 1 = m by omega, Nat.mod_self]
lemma dropSelf_leaves {m : ℕ} (hm : 1 ≤ m) (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (h' : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) :
    (P.dropSelf h).leaves.card ≤ P.leaves.card ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ (P.dropSelf h).leaves := by
  have hv' : (P.π ⟨m - 1, by omega⟩ : ℕ) = 0 := by rw [h']
  refine ⟨?_, ?_⟩
  · refine Finset.card_le_card_of_injOn
      (fun i : Fin m => if (i : ℕ) = m - 1 then (⟨m, by omega⟩ : Fin (m + 1)) else ⟨i, by omega⟩)
      ?_ ?_
    · intro i hi
      have hi' : i ∈ (P.dropSelf h).leaves := hi
      show _ ∈ P.leaves
      simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hi' ⊢
      rw [dropSelf_π] at hi'
      have hc1 := mod_succ_cases (i : ℕ) m i.isLt
      split_ifs with hi1
      · left
        rw [h]
      · dsimp only
        have hc2 := mod_succ_cases (i : ℕ) (m + 1) (by omega)
        omega
    · intro i _ j _ hij
      simp only at hij
      apply Fin.ext
      split_ifs at hij with hi1 hj1 hj1 <;> rw [Fin.ext_iff] at hij <;> dsimp only at hij <;> omega
  · simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    right
    rw [dropSelf_π]
    dsimp only
    rw [hv', show m - 1 + 1 = m by omega, Nat.mod_self]
lemma dropPair_mem_leaves {m : ℕ} (P : Pairing (m + 2))
    (h : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (hl : (⟨i, by omega⟩ : Fin (m + 2)) ∈ P.leaves) : i ∈ (P.dropPair h).leaves := by
  simp only [leaves, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hl ⊢
  rw [dropPair_π]
  rw [Nat.mod_eq_of_lt (by omega)] at hl
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hl
public def _milestoneProp_4 : Prop := ∀ {m : ℕ} (P : Pairing (m + 1))
    (h : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩) (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (hl : (⟨i, by omega⟩ : Fin (m + 1)) ∈ P.leaves), i ∈ (P.dropSelf h).leaves
end Pairing
end GNW
end

-- === MOD 109: GNW.DiscRotate ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*} {n : ℕ} (D : PDisc V n)
variable {D}
public noncomputable def Linkage.rotate {P : Pairing n} (L : D.Linkage P) (k : Fin n) :
    (PDisc.rotate D k).Linkage (Pairing.rotate P k) where
  path i := L.path ((finRotate n ^ (k : ℕ)) i)
  isPath i := by
    have h := L.isPath ((finRotate n ^ (k : ℕ)) i)
    show D.Γ.IsPathFT (L.path ((finRotate n ^ (k : ℕ)) i)) (D.t ((finRotate n ^ (k : ℕ)) i))
      (D.t ((finRotate n ^ (k : ℕ)) ((Pairing.rotate P k).π i)))
    rw [Pairing.rotate_π, Equiv.apply_symm_apply]
    exact h
  symm i := by
    show L.path ((finRotate n ^ (k : ℕ)) ((Pairing.rotate P k).π i)) =
      (L.path ((finRotate n ^ (k : ℕ)) i)).reverse
    rw [Pairing.rotate_π, Equiv.apply_symm_apply]
    exact L.symm _
  avoid i := L.avoid _
  disj i j h1 h2 := by
    apply L.disj
    · intro h
      exact h1 ((finRotate n ^ (k : ℕ)).injective h)
    · intro h
      apply h2
      rw [Pairing.rotate_π, Equiv.eq_symm_apply]
      exact h
lemma Linkage.rotate_S {P : Pairing n} (L : D.Linkage P) (k : Fin n) : (L.rotate k).S = L.S := by
  show insert D.ω (Finset.univ.biUnion fun i => (L.path ((finRotate n ^ (k : ℕ)) i)).toFinset) =
    insert D.ω (Finset.univ.biUnion fun i => (L.path i).toFinset)
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨(finRotate n ^ (k : ℕ)).symm i, by rwa [Equiv.apply_symm_apply]⟩
end PDisc
end GNW
end

-- === MOD 110: GNW.DiscLemma1Aux ===
section
open Classical
namespace GNW
lemma Pairing.ext' {n : ℕ} {P Q : Pairing n} (h : ∀ i, P.π i = Q.π i) : P = Q := by
  obtain ⟨π, hπ⟩ := P
  obtain ⟨π', hπ'⟩ := Q
  have : π = π' := funext h
  subst this
  rfl
namespace PDisc
variable {V : Type*}
public def Lemma1At (V : Type*) (n : ℕ) : Prop :=
  ∀ (D : PDisc V n) (P : Pairing n), P.NonCrossing → P.leaves.card ≤ 3 → D.Linkage P →
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves
public def Lemma1AtFree (V : Type*) (n : ℕ) : Prop :=
  ∀ (D : PDisc V n) (P : Pairing n), D.NoFree → P.NonCrossing → P.leaves.card ≤ 3 →
    D.Linkage P → ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves
variable {n : ℕ}
public noncomputable def inner (D : PDisc V n) : PGraph V := D.Γ.deleteVerts {D.ω}
lemma mem_inner_verts (D : PDisc V n) {x : V} : x ∈ D.inner.verts ↔ x ∈ D.Γ.verts ∧ x ≠ D.ω := by
  show x ∈ D.Γ.verts \ {D.ω} ↔ _
  rw [Finset.mem_sdiff, Finset.mem_singleton]
lemma inner_inducedIn (D : PDisc V n) : D.inner.InducedIn D.Γ :=
  PGraph.inducedIn_deleteVerts D.Γ {D.ω}
lemma comp_att_inner (D : PDisc V n) {S : Finset V} (hωS : D.ω ∈ S) (ht : ∀ i, D.t i ∈ S)
    (u : V) : D.Γ.comp S u = D.inner.comp S u ∧ D.Γ.att S u = D.inner.att S u := by
  by_cases hu : u ∈ D.inner.verts
  · have hcomp : ∀ w ∈ D.Γ.comp S u, w ∈ D.inner.verts := by
      intro w hw
      rw [D.mem_inner_verts]
      exact ⟨D.Γ.mem_verts_of_mem_comp hw, fun h => D.Γ.not_mem_of_mem_comp hw (h ▸ hωS)⟩
    obtain ⟨h1, h2⟩ := D.inner_inducedIn.comp_att_eq hu hcomp
    refine ⟨h1.symm, ?_⟩
    rw [h2]
    symm
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨-, w, hw, hwp⟩ := (D.Γ.mem_att).1 hp
    rw [D.mem_inner_verts]
    refine ⟨D.Γ.adj_mem' hwp, ?_⟩
    rintro rfl
    obtain ⟨i, hi⟩ := D.t_all w (D.Γ.adj_symm hwp)
    exact D.Γ.not_mem_of_mem_comp hw (hi ▸ ht i)
  · have h1 : u ∉ D.Γ.verts \ S := by
      intro h
      rw [Finset.mem_sdiff] at h
      apply hu
      rw [D.mem_inner_verts]
      exact ⟨h.1, fun e => h.2 (e ▸ hωS)⟩
    have h2 : u ∉ D.inner.verts \ S := fun h => hu (Finset.mem_sdiff.1 h).1
    rw [D.Γ.comp_eq_empty h1, D.Γ.att_eq_empty h1, D.inner.comp_eq_empty h2,
      D.inner.att_eq_empty h2]
    exact ⟨rfl, rfl⟩
private lemma merged_around_ω (D : PDisc V n) (SD : D.Γ.SubData) (hK : ∀ v, ¬ SD.K D.ω v)
    (i : Fin n) (d : ℕ) :
    D.Γ.Merged SD (D.t i) D.ω (D.tN (Fin.pos i) (i.val + d)) D.ω := by
  induction d with
  | zero => rw [Nat.add_zero, D.tN_val]; exact PGraph.Merged.base
  | succ d ih =>
    have h1 := PGraph.Merged.step ih
    rw [D.rot_tN] at h1
    rw [← Nat.add_assoc]
    exact PGraph.Merged.cross h1 (hK _)
lemma seg_onFace_inner (D : PDisc V n) (i : Fin n) (hi : ∃ w, D.Γ.adj (D.t i) w ∧ w ≠ D.ω)
    {j : Fin n} {x : V} (hx : x ∈ D.seg j) (hxdeg : ∃ w, D.Γ.adj x w ∧ w ≠ D.ω)
    (hconn : D.inner.ReachIn ↑D.inner.verts (D.t i) x) :
    D.inner.adj (D.t i) (D.Γ.rot (D.t i) D.ω) ∧
      D.inner.OnFace (D.t i) (D.Γ.rot (D.t i) D.ω) x := by
  have hn : 0 < n := Fin.pos i
  have hilt := i.isLt
  have hjlt := j.isLt
  let SD : D.Γ.SubData :=
    { W := D.Γ.verts \ {D.ω}
      K := fun u v => D.Γ.adj u v ∧ u ∉ ({D.ω} : Finset V) ∧ v ∉ ({D.ω} : Finset V)
      K_symm := fun ⟨h, hu, hv⟩ => ⟨D.Γ.adj_symm h, hv, hu⟩
      K_adj := fun h => h.1
      K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩
      W_sub := Finset.sdiff_subset }
  have hK : ∀ v, ¬ SD.K D.ω v := fun v h => h.2.1 (Finset.mem_singleton_self _)
  have hti : D.t i ≠ D.ω := (D.Γ.adj_ne (D.t_adj i)).symm
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  have hrω : D.Γ.rot (D.t i) D.ω ≠ D.ω := by
    intro hre
    obtain ⟨w, hw, hwω⟩ := hi
    obtain ⟨k, hk⟩ := D.Γ.rot_orbit h0 hw
    apply hwω
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hre
  have hm1 : D.Γ.Merged SD (D.t i) D.ω (D.t i) (D.Γ.rot (D.t i) D.ω) := by
    have h := merged_around_ω D SD hK i (n - 1)
    have h2 := PGraph.Merged.step h
    rw [D.rot_tN, show i.val + (n - 1) + 1 = i.val + n by omega,
      D.tN_eq_of_mod hn (show (i.val + n) % n = i.val % n by simp), D.tN_val] at h2
    exact PGraph.Merged.step h2
  have hmj : D.Γ.Merged SD (D.t i) D.ω (D.t j) D.ω := by
    have h := merged_around_ω D SD hK i (j.val + n - i.val)
    rwa [show i.val + (j.val + n - i.val) = j.val + n by omega,
      D.tN_eq_of_mod hn (show (j.val + n) % n = j.val % n by simp), D.tN_val] at h
  obtain ⟨hxω, hxf⟩ := hx
  have hj0 : D.Γ.adj (D.t j) D.ω := D.Γ.adj_symm (D.t_adj j)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged SD hj0 hxf
  have hux := PGraph.merged_trans SD hmj hu
  obtain ⟨w, hxw, hwω⟩ := hxdeg
  have hab : SD.K (D.t i) (D.Γ.rot (D.t i) D.ω) :=
    ⟨D.Γ.rot_adj h0, by simpa using hti, by simpa using hrω⟩
  refine ⟨hab, ?_⟩
  exact D.Γ.merged_onFace SD h0 hab hm1 hux
    (Finset.mem_sdiff.2 ⟨D.Γ.adj_mem hxw, by simpa using hxω⟩)
    ⟨w, hxw, by simpa using hxω, by simpa using hwω⟩ hconn
end PDisc
end GNW
end

-- === MOD 111: GNW.DiscLemma1Base ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
private lemma reachIn_shrink_aux {G : PGraph V} {A B : Set V} {a b : V} (h : G.ReachIn A a b)
    (hB : ∀ y, G.ReachIn A a y → y ∈ A → y ∈ B) : G.ReachIn B a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    exact Relation.ReflTransGen.tail ih
      ⟨hadj, hB b hab hb, hB c (Relation.ReflTransGen.tail hab ⟨hadj, hb, hc⟩) hc⟩
private lemma reachIn_sub_aux {n : ℕ} (D : PDisc V n) (W : Finset V) (hW : W ⊆ D.Γ.verts)
    {A B : Set V} {a b : V} (h : D.Γ.ReachIn A a b)
    (hA : ∀ y, D.Γ.ReachIn A a y → y ∈ A → y ∈ W ∧ y ∈ B) :
    (D.Γ.restrict (D.subData W hW)).ReachIn B a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    have h1 := hA b hab hb
    have h2 := hA c (Relation.ReflTransGen.tail hab ⟨hadj, hb, hc⟩) hc
    exact Relation.ReflTransGen.tail ih ⟨⟨hadj, h1.1, h2.1⟩, h1.2, h2.2⟩
theorem lemma1At_of_free {n : ℕ} (h : Lemma1AtFree V n) : Lemma1At V n := by
  intro D P hnc hl L
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    refine ⟨L, ?_, fun i => i.elim0⟩
    intro u _
    have hS : L.S = {D.ω} := by
      show insert D.ω (Finset.univ.biUnion fun i => (L.path i).toFinset) = {D.ω}
      simp
    calc (D.Γ.att L.S u).card ≤ L.S.card := Finset.card_le_card (D.Γ.att_subset _ _)
      _ = 1 := by rw [hS]; rfl
      _ ≤ 3 := by norm_num
  let W : Finset V :=
    insert D.ω (D.Γ.verts.filter fun x => x ≠ D.ω ∧ ∃ i, D.ReachOff ∅ (D.t i) x)
  have hW : W ⊆ D.Γ.verts := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact D.ω_mem
    · exact (Finset.mem_filter.1 hx).1
  have hωW : D.ω ∈ W := Finset.mem_insert_self _ _
  have htω : ∀ i, D.t i ≠ D.ω := fun i => (D.Γ.adj_ne (D.t_adj i)).symm
  have htv : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have hgood : ∀ i y, D.ReachOff ∅ (D.t i) y → y ∈ W := by
    intro i y hy
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_filter]
    by_cases hiy : D.t i = y
    · subst hiy
      exact ⟨htv i, htω i, i, Relation.ReflTransGen.refl⟩
    · obtain ⟨hyA, hyv⟩ := D.Γ.reachIn_mem_right hy hiy
      exact ⟨hyv, hyA.2.1, i, hy⟩
  have hWgood : ∀ x ∈ W, x ≠ D.ω → ∃ i, D.ReachOff ∅ (D.t i) x := by
    intro x hx hxω
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact absurd rfl hxω
    · exact (Finset.mem_filter.1 hx).2.2
  have htW : ∀ i : Fin n, D.t i ∈ W ↔ (i : ℕ) < n := fun i =>
    ⟨fun _ => i.isLt, fun _ => hgood i _ Relation.ReflTransGen.refl⟩
  have hcon : ∀ x ∈ W, x ≠ D.ω → ∃ i : Fin n, (i : ℕ) < n ∧
      D.Γ.ReachIn {z | z ∈ W ∧ z ≠ D.ω} (D.t i) x := by
    intro x hx hxω
    obtain ⟨i, hi⟩ := hWgood x hx hxω
    exact ⟨i, i.isLt, reachIn_shrink_aux hi fun y hy hyA => ⟨hgood i y hy, hyA.2.1⟩⟩
  let D0 : PDisc V n := D.sub W hW hωW hn le_rfl htW
  have hI : D0.Γ.InducedIn D.Γ := D.sub_inducedIn W hW hωW hn le_rfl htW
  have hfree0 : D0.NoFree := by
    intro x hx hxω
    obtain ⟨i, hi⟩ := hWgood x hx hxω
    refine ⟨i, ?_⟩
    show (D.Γ.restrict (D.subData W hW)).ReachIn {z | z ∈ W ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)}
      (D.t i) x
    exact reachIn_sub_aux D W hW hi fun y hy hyA =>
      ⟨hgood i y hy, hgood i y hy, hyA.2.1, hyA.2.2⟩
  have hpathW : ∀ i, ∀ x ∈ L.path i, x ∈ D0.Γ.verts := by
    intro i x hx
    obtain ⟨l₁, l₂, hl₁, h1, -⟩ := (L.isPath i).exists_split hx
    apply hgood i x
    apply h1.reachIn
    intro z hz
    have hz' : z ∈ L.path i := by
      rw [hl₁, List.mem_append, List.mem_cons]
      rw [List.mem_append, List.mem_singleton] at hz
      tauto
    exact ⟨(L.isPath i).mem_verts hz', fun e => L.avoid i (e ▸ hz'), by simp⟩
  let L0 : D0.Linkage P := L.restrictTo rfl (fun i => rfl) hI hpathW
  obtain ⟨L0', hT0, hC0⟩ := h D0 P hfree0 hnc hl L0
  let L1 : D.Linkage P := L0'.transfer rfl (fun i => rfl) hI
  have hS1 : L1.S = L0'.S := Linkage.transfer_S (D₂ := D) L0' rfl (fun i => rfl) hI
  have hSW : ∀ s ∈ L0'.S, s ∈ W := fun s hs => L0'.S_verts hs
  have hωS : D.ω ∈ L0'.S := L0'.ω_mem_S
  have htS : ∀ i, D.t i ∈ L0'.S := fun i => L0'.t_mem_S i
  have hsubA : ↑(D.Γ.verts \ L0'.S) ⊆ {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} := by
    intro z hz
    obtain ⟨hzv, hzS⟩ := Finset.mem_sdiff.1 hz
    exact ⟨hzv, fun e => hzS (e ▸ hωS), by simp⟩
  have hcompW : ∀ u ∈ W, ∀ w ∈ D.Γ.comp L0'.S u, w ∈ W := by
    intro u huW w hw
    obtain ⟨-, hr⟩ := (D.Γ.mem_comp).1 hw
    have hu := D.Γ.mem_of_mem_comp hw
    have huω : u ≠ D.ω := fun e => (Finset.mem_sdiff.1 hu).2 (e ▸ hωS)
    obtain ⟨i, hi⟩ := hWgood u huW huω
    exact hgood i w (D.Γ.reachIn_trans hi (D.Γ.reachIn_mono hsubA hr))
  have hfreeatt : ∀ u ∈ D.Γ.verts \ L0'.S, u ∉ W → D.Γ.att L0'.S u = ∅ := by
    intro u hu huW
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hpS, w, hw, hwp⟩ := (D.Γ.mem_att).1 hp
    obtain ⟨hwv, hr⟩ := (D.Γ.mem_comp).1 hw
    obtain ⟨hwv', hwS⟩ := Finset.mem_sdiff.1 hwv
    have hwω : w ≠ D.ω := fun e => hwS (e ▸ hωS)
    by_cases hpω : p = D.ω
    · subst hpω
      obtain ⟨j, hj⟩ := D.t_all w (D.Γ.adj_symm hwp)
      exact hwS (hj ▸ htS j)
    · obtain ⟨i, hi⟩ := hWgood p (hSW p hpS) hpω
      have hpw : D.ReachOff ∅ (D.t i) w :=
        Relation.ReflTransGen.tail hi
          ⟨D.Γ.adj_symm hwp, ⟨D.Γ.adj_mem' hwp, hpω, by simp⟩, ⟨hwv', hwω, by simp⟩⟩
      exact huW (hgood i u (D.Γ.reachIn_trans hpw
        (D.Γ.reachIn_mono hsubA (D.Γ.reachIn_symm hr))))
  have hceq : ∀ u ∈ W, D0.Γ.comp L0'.S u = D.Γ.comp L0'.S u ∧
      D0.Γ.att L0'.S u = D.Γ.att L0'.S u := by
    intro u huW
    obtain ⟨h1, h2⟩ := hI.comp_att_eq (S := L0'.S) huW (hcompW u huW)
    refine ⟨h1, ?_⟩
    rw [h2]
    apply Finset.filter_true_of_mem
    intro p hp
    exact hSW p (D.Γ.att_subset _ _ hp)
  refine ⟨L1, ?_, ?_⟩
  · show D.Γ.IsTutte L1.S
    rw [hS1]
    intro u hu
    by_cases huW : u ∈ W
    · rw [← (hceq u huW).2]
      exact hT0 u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
    · rw [hfreeatt u hu huW]
      simp
  · intro i hi
    show D.Γ.Controls L1.S (D.seg i)
    rw [hS1]
    rintro u hu ⟨w, hw, hws⟩
    by_cases huW : u ∈ W
    · rw [← (hceq u huW).2]
      apply hC0 i hi u (Finset.mem_sdiff.2 ⟨huW, (Finset.mem_sdiff.1 hu).2⟩)
      refine ⟨w, by rw [(hceq u huW).1]; exact hw, ?_⟩
      have hwW := hcompW u huW w hw
      rcases Nat.lt_or_ge (i.val + 1) n with h1 | h1
      · exact D.sub_seg_lt W hW hωW hn le_rfl htW hcon hwW i h1 hws
      · have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
        have := D.sub_seg_ge W hW hωW hn le_rfl htW hcon hwW i h1 hws
        rw [hi']
        exact this
    · rw [hfreeatt u hu huW]
      simp
lemma noFree_rotate {n : ℕ} (D : PDisc V n) (k : Fin n) (h : D.NoFree) : (D.rotate k).NoFree := by
  intro x hx hxω
  obtain ⟨i, hi⟩ := h x hx hxω
  refine ⟨(finRotate n ^ (k : ℕ)).symm i, ?_⟩
  show D.ReachOff ∅ (D.t ((finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm i))) x
  rw [Equiv.apply_symm_apply]
  exact hi
theorem lemma1_rotate {n : ℕ} (D : PDisc V n) (P : Pairing n) (k : Fin n)
    (h : ∃ L' : (D.rotate k).Linkage (P.rotate k), L'.IsTutte ∧ L'.CtrlLeaves) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  obtain ⟨L', hT, hC⟩ := h
  have hπ : ∀ i, (P.rotate k).π ((finRotate n ^ (k : ℕ)).symm i) =
      (finRotate n ^ (k : ℕ)).symm (P.π i) := by
    intro i
    rw [Pairing.rotate_π, Equiv.apply_symm_apply]
  have ht : ∀ i, (D.rotate k).t ((finRotate n ^ (k : ℕ)).symm i) = D.t i := by
    intro i
    show D.t ((finRotate n ^ (k : ℕ)) ((finRotate n ^ (k : ℕ)).symm i)) = D.t i
    rw [Equiv.apply_symm_apply]
  let L : D.Linkage P :=
    { path := fun i => L'.path ((finRotate n ^ (k : ℕ)).symm i)
      isPath := fun i => by
        have h := L'.isPath ((finRotate n ^ (k : ℕ)).symm i)
        rw [hπ, ht, ht] at h
        exact h
      symm := fun i => by
        show L'.path ((finRotate n ^ (k : ℕ)).symm (P.π i)) =
          (L'.path ((finRotate n ^ (k : ℕ)).symm i)).reverse
        rw [← hπ]
        exact L'.symm _
      avoid := fun i => L'.avoid _
      disj := fun i j h1 h2 => by
        apply L'.disj
        · intro h
          exact h1 ((finRotate n ^ (k : ℕ)).symm.injective h)
        · intro h
          rw [hπ] at h
          exact h2 ((finRotate n ^ (k : ℕ)).symm.injective h) }
  have hS : L.S = L'.S := by
    show insert D.ω (Finset.univ.biUnion fun i =>
        (L'.path ((finRotate n ^ (k : ℕ)).symm i)).toFinset) =
      insert D.ω (Finset.univ.biUnion fun i => (L'.path i).toFinset)
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(finRotate n ^ (k : ℕ)) i, by rwa [Equiv.symm_apply_apply]⟩
  refine ⟨L, ?_, ?_⟩
  · show D.Γ.IsTutte L.S
    rw [hS]
    exact hT
  · intro i hi
    show D.Γ.Controls L.S (D.seg i)
    rw [hS]
    have hc : (D.rotate k).Γ.Controls L'.S ((D.rotate k).seg ((finRotate n ^ (k : ℕ)).symm i)) :=
      hC _ (by
        rw [Pairing.rotate_π_eq_iff, Equiv.apply_symm_apply, Pairing.rot_comm,
          Equiv.apply_symm_apply]
        exact hi)
    rw [rotate_seg, Equiv.apply_symm_apply] at hc
    exact hc
theorem lemma1Free_le_two {n : ℕ} (hn : n ≤ 2) : Lemma1AtFree V n := by
  intro D P hfree hnc hl L
  by_cases hid : ∀ i, P.π i = i
  ·
    have hcard : ∀ u, (D.Γ.att L.S u).card ≤ 2 := by
      intro u
      have hsub : D.Γ.att L.S u ⊆ Finset.univ.image D.t := by
        intro p hp
        have hpS := D.Γ.att_subset _ _ hp
        rcases L.mem_S.1 hpS with rfl | hps
        · exact absurd hp (L.ω_not_mem_att u)
        · obtain ⟨i, hi⟩ := L.mem_sel.1 hps
          rw [L.path_fixed (hid i), List.mem_singleton] at hi
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
      calc (D.Γ.att L.S u).card ≤ (Finset.univ.image D.t).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
        _ ≤ 2 := hn
    refine ⟨L, ?_, ?_⟩
    · intro u _
      exact (hcard u).trans (by norm_num)
    · intro i _ u _ _
      exact hcard u
  simp only [not_forall] at hid
  obtain ⟨i0, hi0⟩ := hid
  have hn2 : n = 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · exfalso
      apply hi0
      apply Fin.ext
      have := (P.π i0).isLt
      have := i0.isLt
      omega
    · omega
  subst hn2
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hπ0 : P.π 0 = 1 := by
    rcases h2 (P.π 0) with h | h
    · exfalso
      have h1 : P.π 1 = 1 := by
        rcases h2 (P.π 1) with h' | h'
        · have := P.invol 1
          rw [h', h] at this
          exact absurd this (by decide)
        · exact h'
      rcases h2 i0 with rfl | rfl
      · exact hi0 h
      · exact hi0 h1
    · exact h
  have hπ1 : P.π 1 = 0 := by
    have := P.invol 0
    rw [hπ0] at this
    exact this
  have ht01 : D.t 0 ≠ D.t 1 := fun h => absurd (D.t_inj h) (by decide)
  have hp0 : D.Γ.IsPathFT (L.path 0) (D.t 0) (D.t 1) := by
    have := L.isPath 0
    rw [hπ0] at this
    exact this
  have hdeg0 : ∃ w, D.Γ.adj (D.t 0) w ∧ w ≠ D.ω := by
    have hr : D.Γ.ReachIn {z | z ≠ D.ω} (D.t 1) (D.t 0) :=
      D.Γ.reachIn_symm (hp0.reachIn fun z hz => (show z ≠ D.ω from
        fun e => L.avoid 0 (e ▸ hz)))
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr ht01.symm
    exact ⟨w, D.Γ.adj_symm hw, hwA⟩
  have hp0i : D.inner.IsPathFT (L.path 0) (D.t 0) (D.t 1) :=
    (D.Γ.deleteVerts_isPathFT_iff {D.ω}).2
      ⟨hp0, fun z hz h => L.avoid 0 (by rw [Finset.mem_singleton] at h; exact h ▸ hz)⟩
  have hreach : D.inner.ReachIn ↑D.inner.verts (D.t 0) (D.t 1) :=
    hp0i.reachIn fun z hz => hp0i.mem_verts hz
  have hr0 := D.seg_onFace_inner 0 hdeg0 (D.t_mem_seg 0) hdeg0 (D.inner.reachIn_refl _ _)
  have hdeg1 : ∃ w, D.Γ.adj (D.t 1) w ∧ w ≠ D.ω := by
    have hr : D.Γ.ReachIn {z | z ≠ D.ω} (D.t 0) (D.t 1) :=
      hp0.reachIn fun z hz => (show z ≠ D.ω from fun e => L.avoid 0 (e ▸ hz))
    obtain ⟨w, hw, hwA, -⟩ := PGraph.reachIn_last_adj hr ht01
    exact ⟨w, D.Γ.adj_symm hw, hwA⟩
  have hseg1 : D.t 1 ∈ D.seg 0 := by
    have h := D.t_succ_mem_seg 0
    have e : finRotate 2 0 = 1 := Fin.ext (by rw [Pairing.val_finRotate]; rfl)
    rwa [e] at h
  have hyf : D.inner.OnFace (D.t 0) (D.Γ.rot (D.t 0) D.ω) (D.t 1) :=
    (D.seg_onFace_inner 0 hdeg0 hseg1 hdeg1 hreach).2
  obtain ⟨l, hl, hlT, hlC⟩ := D.inner.ozeki_I0 hr0.1 hr0.2 hp0i.last_mem_verts hyf ht01 hreach
  obtain ⟨hlΓ, hlω⟩ := (D.Γ.deleteVerts_isPathFT_iff {D.ω}).1 hl
  have hlω' : D.ω ∉ l := fun h => hlω _ h (Finset.mem_singleton_self _)
  have hall : ∀ i j : Fin 2, j = i ∨ j = P.π i := by
    intro i j
    rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;>
      simp only [hπ0, hπ1] <;> decide
  let L' : D.Linkage P :=
    { path := ![l, l.reverse]
      isPath := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · show D.Γ.IsPathFT l (D.t 0) (D.t (P.π 0))
          rw [hπ0]
          exact hlΓ
        · show D.Γ.IsPathFT l.reverse (D.t 1) (D.t (P.π 1))
          rw [hπ1]
          exact hlΓ.reverse
      symm := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · show ![l, l.reverse] (P.π 0) = l.reverse
          rw [hπ0]
          rfl
        · show ![l, l.reverse] (P.π 1) = l.reverse.reverse
          rw [hπ1, List.reverse_reverse]
          rfl
      avoid := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · exact hlω'
        · show D.ω ∉ l.reverse
          rw [List.mem_reverse]
          exact hlω'
      disj := by
        intro i j h1 h2'
        exfalso
        rcases hall i j with h | h
        · exact h1 h
        · exact h2' h }
  have hS : L'.S = insert D.ω l.toFinset := by
    show insert D.ω (Finset.univ.biUnion fun i => (![l, l.reverse] i).toFinset) = _
    congr 1
    ext x
    simp [Fin.exists_fin_two]
  have htS : ∀ i, D.t i ∈ insert D.ω l.toFinset := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hl.first_mem)
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hl.last_mem)
  have hωin : D.ω ∉ D.inner.verts := fun h => (D.mem_inner_verts.1 h).2 rfl
  have hkey : ∀ u, D.Γ.comp (insert D.ω l.toFinset) u = D.inner.comp l.toFinset u ∧
      D.Γ.att (insert D.ω l.toFinset) u = D.inner.att l.toFinset u := by
    intro u
    obtain ⟨h1, h2⟩ := D.comp_att_inner (Finset.mem_insert_self _ _) htS u
    obtain ⟨h3, h4⟩ := D.inner.comp_att_insert_of_not_mem (S := l.toFinset) hωin u
    exact ⟨h1.trans h3, h2.trans h4⟩
  have hA0 : {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} ⊆ (↑D.inner.verts : Set V) := by
    intro z hz
    exact D.mem_inner_verts.2 ⟨hz.1, hz.2.1⟩
  refine ⟨L', ?_, ?_⟩
  · show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    rw [(hkey u).2]
    obtain ⟨huv, huS⟩ := Finset.mem_sdiff.1 hu
    apply hlT u
    refine Finset.mem_sdiff.2 ⟨D.mem_inner_verts.2 ⟨huv, ?_⟩,
      fun h => huS (Finset.mem_insert_of_mem h)⟩
    rintro rfl
    exact huS (Finset.mem_insert_self _ _)
  · intro i _
    show D.Γ.Controls L'.S (D.seg i)
    rw [hS]
    rintro u hu ⟨w, hw, hws⟩
    rw [(hkey u).2]
    have hw' : w ∈ D.inner.comp l.toFinset u := by rw [← (hkey u).1]; exact hw
    have hu' : u ∈ D.inner.verts \ l.toFinset := D.inner.mem_of_mem_comp hw'
    apply hlC u hu' ⟨w, hw', ?_⟩
    have hwv : w ∈ D.Γ.verts \ insert D.ω l.toFinset := D.Γ.comp_subset _ _ hw
    obtain ⟨hwv1, hwS⟩ := Finset.mem_sdiff.1 hwv
    have hwω : w ≠ D.ω := fun e => hwS (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := hfree w hwv1 hwω
    have hj' : D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ (∅ : Set V)} (D.t j) w := hj
    have htj : D.t j ≠ w := fun e => hwS (e ▸ htS j)
    obtain ⟨w', hw'w, hw'A, -⟩ := PGraph.reachIn_last_adj hj' htj
    have hjw : D.inner.ReachIn ↑D.inner.verts (D.t j) w :=
      D.inner.reachIn_mono hA0 (D.inner_inducedIn.reachIn_of hj' hA0)
    have h0j : D.inner.ReachIn ↑D.inner.verts (D.t 0) (D.t j) := by
      rcases h2 j with rfl | rfl
      · exact D.inner.reachIn_refl _ _
      · exact hreach
    exact (D.seg_onFace_inner 0 hdeg0 hws ⟨w', D.Γ.adj_symm hw'w, hw'A.2.1⟩
      (D.inner.reachIn_trans h0j hjw)).2
end PDisc
end GNW
end

-- === MOD 112: GNW.DiscLemma1Step ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
private lemma eL_val_lt {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) < m) :
    (P.extendLast.π i : ℕ) = (P.π ⟨i, h⟩ : ℕ) := by
  have e : P.extendLast.π i = Fin.castLE (by omega) (P.π ⟨i, h⟩) := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_pos h]
  exact congrArg Fin.val e
private lemma eL_val_m {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) = m) :
    (P.extendLast.π i : ℕ) = m + 1 := by
  have e : P.extendLast.π i = ⟨m + 1, by omega⟩ := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_neg (show ¬ (i : ℕ) < m by omega), if_pos h]
  exact congrArg Fin.val e
private lemma eL_val_m1 {m : ℕ} (P : Pairing m) (i : Fin (m + 2)) (h : (i : ℕ) = m + 1) :
    (P.extendLast.π i : ℕ) = m := by
  have e : P.extendLast.π i = ⟨m, by omega⟩ := by
    show (if h : (i : ℕ) < m then Fin.castLE (by omega) (P.π ⟨i, h⟩)
      else if (i : ℕ) = m then (⟨m + 1, by omega⟩ : Fin (m + 2)) else ⟨m, by omega⟩) = _
    rw [dif_neg (show ¬ (i : ℕ) < m by omega), if_neg (show ¬ (i : ℕ) = m by omega)]
  exact congrArg Fin.val e
private lemma stepT_ne_ω {n : ℕ} (D : PDisc V n) (i : Fin n) : D.t i ≠ D.ω := fun h =>
  D.Γ.adj_irrefl D.ω (by have := D.t_adj i; rw [h] at this; exact this)
private lemma stepMem_sel {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {i : Fin n}
    {x : V} (h : x ∈ L.path i) : x ∈ L.sel := by
  simp only [Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨i, h⟩
theorem peel_ctrlLeaves {m : ℕ} (hm : 1 ≤ m) (D : PDisc V (m + 2)) (hfree : D.NoFree)
    (π' : Pairing m) (L0 : D.Linkage π'.extendLast)
    (H : ∀ (D' : PDisc V m), D'.NoFree → D'.Linkage π' →
      ∃ P' : D'.Linkage π', P'.IsTutte ∧ P'.Ctrl ⟨m - 1, by omega⟩ ∧
        ∀ j : Fin m, (j : ℕ) + 1 < m → π'.π j = finRotate m j → P'.Ctrl j) :
    ∃ L : D.Linkage π'.extendLast, L.IsTutte ∧ L.CtrlLeaves := by
  obtain ⟨D', L0', hfree', -, -, -, -, htr⟩ := peel hm D hfree π' L0
  obtain ⟨P', hT, hC, hleaf⟩ := H D' hfree' L0'
  obtain ⟨L, hLT, hLC, hpath, hctrl⟩ := htr P' hT hC
  refine ⟨L, hLT, ?_⟩
  intro i hi
  have hiv : (π'.extendLast.π i : ℕ) = ((i : ℕ) + 1) % (m + 2) := by
    rw [hi, Pairing.val_finRotate]
  rcases Nat.lt_or_ge (i : ℕ) m with him | him
  · rw [eL_val_lt π' i him] at hiv
    have hlt := (π'.π ⟨i, him⟩).isLt
    rw [Nat.mod_eq_of_lt (show (i : ℕ) + 1 < m + 2 by omega)] at hiv
    have hi1 : (i : ℕ) + 1 < m := by omega
    have hjr : π'.π ⟨i, him⟩ = finRotate m ⟨i, him⟩ := by
      apply Fin.ext
      rw [Pairing.val_finRotate, hiv]
      exact (Nat.mod_eq_of_lt hi1).symm
    have hci : (Fin.castLE (by omega) (⟨i, him⟩ : Fin m) : Fin (m + 2)) = i := Fin.ext rfl
    rw [← hci]
    refine hctrl ⟨i, him⟩ hi1 (hleaf _ hi1 hjr) ?_
    intro x hx hxs hr
    rw [hci] at hx
    have hp : L.path i = P'.path ⟨i, him⟩ := by rw [← hpath ⟨i, him⟩, hci]
    have hpi : π'.extendLast.π i = ⟨(i : ℕ) + 1, by omega⟩ := by
      apply Fin.ext
      rw [eL_val_lt π' i him]
      exact hiv
    have hP : D.Γ.IsPathFT (L.path i) (D.t i) (D.t ⟨(i : ℕ) + 1, by omega⟩) := by
      have h := L.isPath i
      rw [hpi] at h
      exact h
    have hmP : D.t ⟨m, by omega⟩ ∉ L.path i := by
      intro h
      have hm' := (L.isPath ⟨m, by omega⟩).first_mem
      have hne1 : i ≠ ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val e
        simp only at this
        omega
      have hne2 : i ≠ π'.extendLast.π ⟨m, by omega⟩ := fun e => by
        have := congrArg Fin.val e
        rw [eL_val_m π' _ rfl] at this
        omega
      exact L.disj ⟨m, by omega⟩ i hne1 hne2 hm' h
    have hxP : x ∉ L.path i := by
      rw [hp]
      exact fun h => hxs (stepMem_sel P' h)
    have hr' : D.ReachOff {z | z ∈ L.path i} x (D.t ⟨m, by omega⟩) := by
      unfold ReachOff at hr ⊢
      refine D.Γ.reachIn_mono ?_ hr
      intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      refine ⟨hz.1, hz.2.1, fun hzP => hz.2.2 ?_⟩
      rw [hp] at hzP
      exact stepMem_sel P' hzP
    have hac : i < (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 2)) := by
      rw [Fin.lt_iff_val_lt_val]
      show (i : ℕ) < (i : ℕ) + 1
      omega
    exact D.seg_separate hac hP (L.avoid i) ⟨le_refl i, hac⟩
      (Or.inl (by rw [Fin.le_iff_val_le_val]; show (i : ℕ) + 1 ≤ m; omega))
      hx (D.t_mem_seg _) hxP hmP hr'
  · rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with e | e
    · have : i = ⟨m, by omega⟩ := Fin.ext e
      rw [this]
      exact hLC
    · exfalso
      rw [eL_val_m1 π' i e, e, show m + 1 + 1 = m + 2 by omega, Nat.mod_self] at hiv
      omega
theorem lemma1_pairPeel_last {m : ℕ} (hm : 1 ≤ m) (ih : Lemma1At V m) (D : PDisc V (m + 2))
    (P : Pairing (m + 2)) (h1 : P.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩)
    (h2 : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) (hfree : D.NoFree) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have e : (P.dropPair h1).extendLast = P := by
    apply Pairing.ext'
    intro i
    apply Fin.ext
    rcases Nat.lt_or_ge (i : ℕ) m with him | him
    · rw [eL_val_lt _ i him]
      exact Pairing.dropPair_π P h1 ⟨i, him⟩
    · rcases (show (i : ℕ) = m ∨ (i : ℕ) = m + 1 by omega) with he | he
      · have hi : i = ⟨m, by omega⟩ := Fin.ext he
        rw [eL_val_m _ i he, hi, h1]
      · have hi : i = ⟨m + 1, by omega⟩ := Fin.ext he
        have h1' : P.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h1, P.invol]
        rw [eL_val_m1 _ i he, hi, h1']
  have H : ∀ (D' : PDisc V m), D'.NoFree → D'.Linkage (P.dropPair h1) →
      ∃ P' : D'.Linkage (P.dropPair h1), P'.IsTutte ∧ P'.Ctrl ⟨m - 1, by omega⟩ ∧
        ∀ j : Fin m, (j : ℕ) + 1 < m → (P.dropPair h1).π j = finRotate m j → P'.Ctrl j := by
    intro D' _ L'
    have hl' : (P.dropPair h1).leaves.card ≤ 3 := by
      rcases Nat.lt_or_ge m 4 with h4 | h4
      · exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega)
      · exact le_trans (Pairing.dropPair_leaves (by omega) P h1 h2).1 hl
    obtain ⟨P', hT, hCL⟩ := ih D' (P.dropPair h1) (Pairing.dropPair_noncrossing P h1 hnc) hl' L'
    refine ⟨P', hT, hCL _ ?_, fun j _ hj => hCL j hj⟩
    apply Fin.ext
    rw [Pairing.dropPair_π, Pairing.val_finRotate]
    show (P.π ⟨m - 1, by omega⟩ : ℕ) = (m - 1 + 1) % m
    rw [h2, Nat.sub_add_cancel hm, Nat.mod_self]
  have key := peel_ctrlLeaves hm D hfree (P.dropPair h1) (by rw [e]; exact L) H
  rw [e] at key
  exact key
section Skip
variable {m : ℕ} (D : PDisc V (m + 1))
public def skipA : Set V := {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ≠ D.t (Fin.last m)}
lemma mem_skipA {z : V} : z ∈ D.skipA ↔ z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ≠ D.t (Fin.last m) :=
  Iff.rfl
public noncomputable def skipR : Finset V :=
  D.Γ.verts.filter fun x => x ≠ D.ω ∧ x ≠ D.t (Fin.last m) ∧
    ∃ i : Fin (m + 1), (i : ℕ) < m ∧ D.Γ.ReachIn D.skipA (D.t i) x
public noncomputable def skipW : Finset V := insert D.ω D.skipR
lemma mem_skipR {x : V} : x ∈ D.skipR ↔ x ∈ D.Γ.verts ∧ x ≠ D.ω ∧ x ≠ D.t (Fin.last m) ∧
    ∃ i : Fin (m + 1), (i : ℕ) < m ∧ D.Γ.ReachIn D.skipA (D.t i) x := by
  unfold skipR
  rw [Finset.mem_filter]
lemma skipR_of_adj {x y : V} (hx : x ∈ D.skipR) (hxy : D.Γ.adj x y) (hyω : y ≠ D.ω)
    (hys : y ≠ D.t (Fin.last m)) : y ∈ D.skipR := by
  obtain ⟨hxv, hxω, hxs, i, hi, hr⟩ := D.mem_skipR.1 hx
  have hyv : y ∈ D.Γ.verts := D.Γ.adj_mem' hxy
  exact D.mem_skipR.2 ⟨hyv, hyω, hys, i, hi, Relation.ReflTransGen.tail hr
    ⟨hxy, D.mem_skipA.2 ⟨hxv, hxω, hxs⟩, D.mem_skipA.2 ⟨hyv, hyω, hys⟩⟩⟩
lemma t_mem_skipR (i : Fin (m + 1)) (hi : (i : ℕ) < m) : D.t i ∈ D.skipR := by
  refine D.mem_skipR.2 ⟨D.Γ.adj_mem' (D.t_adj i), stepT_ne_ω D i, fun h => ?_, i, hi,
    Relation.ReflTransGen.refl⟩
  have := congrArg Fin.val (D.t_inj h)
  rw [Fin.val_last] at this
  omega
lemma skipR_of_adj_ω {x : V} (hxs : x ≠ D.t (Fin.last m)) (hxω : D.Γ.adj x D.ω) :
    x ∈ D.skipR := by
  obtain ⟨i, rfl⟩ := D.t_all x (D.Γ.adj_symm hxω)
  refine D.t_mem_skipR i ?_
  have hi := i.isLt
  by_contra h
  exact hxs (congrArg D.t (Fin.ext (by rw [Fin.val_last]; omega)))
lemma skipW_sub : D.skipW ⊆ D.Γ.verts := by
  intro x hx
  rcases Finset.mem_insert.1 hx with h | h
  · rw [h]; exact D.ω_mem
  · exact (D.mem_skipR.1 h).1
lemma ω_mem_skipW : D.ω ∈ D.skipW := Finset.mem_insert_self _ _
lemma skipW_t (i : Fin (m + 1)) : D.t i ∈ D.skipW ↔ (i : ℕ) < m := by
  constructor
  · intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact absurd h (stepT_ne_ω D i)
    · have hs := (D.mem_skipR.1 h).2.2.1
      have hi := i.isLt
      by_contra hc
      exact hs (congrArg D.t (Fin.ext (by rw [Fin.val_last]; omega)))
  · intro hi
    exact Finset.mem_insert_of_mem (D.t_mem_skipR i hi)
lemma last_not_mem_skipW : D.t (Fin.last m) ∉ D.skipW := fun h => by
  have := (D.skipW_t (Fin.last m)).1 h
  rw [Fin.val_last] at this
  omega
lemma skipR_hcon : ∀ x ∈ D.skipW, x ≠ D.ω → ∃ i : Fin (m + 1), (i : ℕ) < m ∧
    D.Γ.ReachIn {z | z ∈ D.skipW ∧ z ≠ D.ω} (D.t i) x := by
  intro x hx hxω
  have hxR : x ∈ D.skipR := by
    rcases Finset.mem_insert.1 hx with h | h
    · exact absurd h hxω
    · exact h
  obtain ⟨-, -, -, i, hi, hr⟩ := D.mem_skipR.1 hxR
  refine ⟨i, hi, ?_⟩
  clear hx hxω hxR
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    obtain ⟨hbc0, hb, hc⟩ := hbc
    have hb' := D.mem_skipA.1 hb
    have hc' := D.mem_skipA.1 hc
    have hbR : b ∈ D.skipR := D.mem_skipR.2 ⟨hb'.1, hb'.2.1, hb'.2.2, i, hi, hab⟩
    have hcR : c ∈ D.skipR := D.mem_skipR.2 ⟨hc'.1, hc'.2.1, hc'.2.2, i, hi,
      Relation.ReflTransGen.tail hab ⟨hbc0, hb, hc⟩⟩
    exact Relation.ReflTransGen.tail ih
      ⟨hbc0, ⟨Finset.mem_insert_of_mem hbR, hb'.2.1⟩, ⟨Finset.mem_insert_of_mem hcR, hc'.2.1⟩⟩
public noncomputable def skipDisc (hm : 0 < m) : PDisc V m :=
  D.sub D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t
lemma skipDisc_verts (hm : 0 < m) : (D.skipDisc hm).Γ.verts = D.skipW := rfl
lemma skipDisc_ω (hm : 0 < m) : (D.skipDisc hm).ω = D.ω := rfl
lemma skipDisc_t (hm : 0 < m) (j : Fin m) :
    (D.skipDisc hm).t j = D.t (Fin.castLE (Nat.le_succ m) j) := rfl
lemma skipDisc_inducedIn (hm : 0 < m) : (D.skipDisc hm).Γ.InducedIn D.Γ :=
  D.sub_inducedIn D.skipW D.skipW_sub D.ω_mem_skipW hm (Nat.le_succ m) D.skipW_t
lemma mem_skipDisc_of_mem (hm : 0 < m) {x : V} (h : x ∈ D.skipR) :
    x ∈ (D.skipDisc hm).Γ.verts := by
  show x ∈ insert D.ω D.skipR
  exact Finset.mem_insert_of_mem h
lemma skip_comp_in {S : Finset V} (hωS : D.ω ∈ S) (hsS : D.t (Fin.last m) ∈ S) {u : V}
    (hu : u ∈ D.skipR) : ∀ w ∈ D.Γ.comp S u, w ∈ D.skipR := by
  intro w hw
  have hr := (D.Γ.mem_comp.1 hw).2
  clear hw
  induction hr with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    have hc := Finset.mem_sdiff.1 (Finset.mem_coe.1 hbc.2.2)
    exact D.skipR_of_adj ih hbc.1 (fun e => hc.2 (by rw [e]; exact hωS))
      (fun e => hc.2 (by rw [e]; exact hsS))
lemma skip_comp_out {S : Finset V} (hωS : D.ω ∈ S) (hsS : D.t (Fin.last m) ∈ S) {u : V}
    (hu : u ∉ D.skipR) : ∀ w ∈ D.Γ.comp S u, w ∉ D.skipR := by
  intro w hw
  have hr := (D.Γ.mem_comp.1 hw).2
  clear hw
  induction hr with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    intro hcR
    have hb := Finset.mem_sdiff.1 (Finset.mem_coe.1 hbc.2.1)
    exact ih (D.skipR_of_adj hcR (D.Γ.adj_symm hbc.1) (fun e => hb.2 (by rw [e]; exact hωS))
      (fun e => hb.2 (by rw [e]; exact hsS)))
lemma skip_att_out {T : Finset V} (hTW : T ⊆ D.skipW) (hωT : D.ω ∈ T) {u : V}
    (hu : u ∉ D.skipR) : D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆ {D.t (Fin.last m)} := by
  intro p hp
  obtain ⟨hpS, w, hw, hwp⟩ := D.Γ.mem_att.1 hp
  have hwR := D.skip_comp_out (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _) hu w hw
  have hwS := (Finset.mem_sdiff.1 (D.Γ.comp_subset _ u hw)).2
  have hwω : w ≠ D.ω := fun e => hwS (by rw [e]; exact Finset.mem_insert_of_mem hωT)
  have hws : w ≠ D.t (Fin.last m) := fun e => hwS (by rw [e]; exact Finset.mem_insert_self _ _)
  rcases Finset.mem_insert.1 hpS with h | h
  · exact Finset.mem_singleton.2 h
  · exfalso
    rcases Finset.mem_insert.1 (hTW h) with h' | h'
    · rw [h'] at hwp
      exact hwR (D.skipR_of_adj_ω hws hwp)
    · exact hwR (D.skipR_of_adj h' (D.Γ.adj_symm hwp) hwω hws)
lemma skip_comp_att_in (hm : 0 < m) {T : Finset V} (hTW : T ⊆ D.skipW) (hωT : D.ω ∈ T) {u : V}
    (hu : u ∈ D.skipR) :
    (D.skipDisc hm).Γ.comp T u = D.Γ.comp (insert (D.t (Fin.last m)) T) u ∧
    D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆
      insert (D.t (Fin.last m)) ((D.skipDisc hm).Γ.att T u) ∧
    (D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) T) u →
      D.Γ.att (insert (D.t (Fin.last m)) T) u ⊆ (D.skipDisc hm).Γ.att T u) := by
  have hind := D.skipDisc_inducedIn hm
  have huW : u ∈ (D.skipDisc hm).Γ.verts := D.mem_skipDisc_of_mem hm hu
  have hcomp : ∀ w ∈ D.Γ.comp (insert (D.t (Fin.last m)) T) u, w ∈ (D.skipDisc hm).Γ.verts :=
    fun w hw => D.mem_skipDisc_of_mem hm
      (D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _) hu w hw)
  obtain ⟨hc1, ha1⟩ := hind.comp_att_eq huW hcomp
  have hsW : D.t (Fin.last m) ∉ (D.skipDisc hm).Γ.verts := D.last_not_mem_skipW
  obtain ⟨hc2, ha2⟩ := (D.skipDisc hm).Γ.comp_att_insert_of_not_mem hsW u
  have key : ∀ p ∈ D.Γ.att (insert (D.t (Fin.last m)) T) u, p ≠ D.t (Fin.last m) →
      p ∈ (D.skipDisc hm).Γ.att T u := by
    intro p hp hps
    rw [← ha2, ha1]
    refine Finset.mem_filter.2 ⟨hp, ?_⟩
    rcases Finset.mem_insert.1 (D.Γ.mem_att.1 hp).1 with h | h
    · exact absurd h hps
    · exact hTW h
  refine ⟨hc2.symm.trans hc1, ?_, ?_⟩
  · intro p hp
    by_cases hps : p = D.t (Fin.last m)
    · rw [hps]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (key p hp hps)
  · intro hs p hp
    exact key p hp (fun e => hs (by rw [e] at hp; exact hp))
lemma skip_seg (hm : 0 < m) {w : V} (hw : w ∈ D.skipR) (hadj : D.Γ.adj w (D.t (Fin.last m))) :
    w ∈ (D.skipDisc hm).seg ⟨m - 1, by omega⟩ := by
  obtain ⟨-, hwω, -, -⟩ := D.mem_skipR.1 hw
  have hwW : w ∈ D.skipW := Finset.mem_insert_of_mem hw
  have hhm : m - 1 < m + 1 := by omega
  have h0 : D.Γ.adj (D.t ⟨m - 1, hhm⟩) D.ω := D.Γ.adj_symm (D.t_adj _)
  have haW : D.t ⟨m - 1, hhm⟩ ∈ D.skipW := (D.skipW_t _).2 (by show m - 1 < m; omega)
  have hab : (D.subData D.skipW D.skipW_sub).K (D.t ⟨m - 1, hhm⟩) D.ω :=
    ⟨h0, haW, D.ω_mem_skipW⟩
  have hrot : D.Γ.rot D.ω (D.t ⟨m - 1, hhm⟩) = D.t (Fin.last m) := by
    rw [D.t_rot]
    congr 1
    apply Fin.ext
    rw [Pairing.val_finRotate, Fin.val_last]
    show (m - 1 + 1) % (m + 1) = m
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mod_eq_of_lt (show m < m + 1 by omega)]
  have hbase : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t ⟨m - 1, hhm⟩) D.ω := PGraph.Merged.base
  have hM1 : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω D.ω
      (D.t (Fin.last m)) := by
    have := PGraph.Merged.step hbase
    rw [hrot] at this
    exact this
  have hnK : ∀ z, ¬ (D.subData D.skipW D.skipW_sub).K (D.t (Fin.last m)) z :=
    fun z h => D.last_not_mem_skipW h.2.1
  have hMs : ∀ k : ℕ, D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t (Fin.last m)) ((D.Γ.rot (D.t (Fin.last m)))^[k + 1] D.ω) := by
    intro k
    induction k with
    | zero => exact PGraph.Merged.step hM1
    | succ k ih =>
      have h2 := PGraph.Merged.step (PGraph.Merged.cross ih (hnK _))
      rw [Function.iterate_succ_apply']
      exact h2
  have hsω : D.Γ.adj (D.t (Fin.last m)) D.ω := D.Γ.adj_symm (D.t_adj _)
  obtain ⟨n, hn⟩ := D.Γ.rot_orbit hsω (D.Γ.adj_symm hadj)
  have hMw : D.Γ.Merged (D.subData D.skipW D.skipW_sub) (D.t ⟨m - 1, hhm⟩) D.ω
      (D.t (Fin.last m)) w := by
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply] at hn
      exact absurd hn.symm hwω
    | succ k => rw [← hn]; exact hMs k
  have hcon := D.skipR_hcon
  have hxdeg := D.sub_deg D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon hwW hwω
  have hconn := Relation.ReflTransGen.trans
    (D.sub_reach_ω D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon haW)
    (PGraph.reachIn_symm _ (D.sub_reach_ω D.skipW D.skipW_sub D.ω_mem_skipW D.skipW_t hcon hwW))
  have hface := D.Γ.merged_onFace (D.subData D.skipW D.skipW_sub) h0 hab hbase hMw
    hwW hxdeg hconn
  exact ⟨hwω, hface⟩
end Skip
theorem lemma1_selfPeel_last {m : ℕ} (hm : 2 ≤ m) (ih : Lemma1At V m) (D : PDisc V (m + 1))
    (P : Pairing (m + 1)) (h1 : P.π ⟨m, by omega⟩ = ⟨m, by omega⟩)
    (h2 : P.π ⟨m - 1, by omega⟩ = ⟨0, by omega⟩) (hfree : D.NoFree) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have hm0 : 0 < m := by omega
  have h1' : P.π (Fin.last m) = Fin.last m := h1
  have hind := D.skipDisc_inducedIn hm0
  have hLR : ∀ i : Fin (m + 1), (i : ℕ) < m → ∀ z ∈ L.path i, z ∈ D.skipR := by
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
  have hπv : ∀ j : Fin m, ((P.dropSelf h1).π j : ℕ) = (P.π ⟨j, by omega⟩ : ℕ) :=
    fun j => Pairing.dropSelf_π P h1 j
  have L0 : (D.skipDisc hm0).Linkage (P.dropSelf h1) :=
    { path := fun j => L.path ⟨j, by omega⟩
      isPath := fun j => by
        refine hind.isPathFT_of ?_
          (fun z hz => D.mem_skipDisc_of_mem hm0 (hLR ⟨j, by omega⟩ j.isLt z hz))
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
          exact h3))) }
  obtain ⟨P'', hT, hCL⟩ := ih (D.skipDisc hm0) (P.dropSelf h1)
    (Pairing.dropSelf_noncrossing P h1 hnc)
    (le_trans (Pairing.dropSelf_leaves (by omega) P h1 h2).1 hl) L0
  have hPS : ∀ j, ∀ z ∈ P''.path j, z ∈ P''.S := fun j z hz => by
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset]
    exact Or.inr ⟨j, hz⟩
  have hTW : P''.S ⊆ D.skipW := by
    intro x hx
    simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, List.mem_toFinset] at hx
    rcases hx with hx | ⟨j, hj⟩
    · rw [hx]; exact D.ω_mem_skipW
    · exact (P''.isPath j).mem_verts hj
  have hωT : D.ω ∈ P''.S := by
    show D.ω ∈ insert D.ω P''.sel
    exact Finset.mem_insert_self _ _
  have hsT : D.t (Fin.last m) ∉ P''.S := fun h => D.last_not_mem_skipW (hTW h)
  obtain ⟨L', hL'⟩ : ∃ L' : D.Linkage P, ∀ i, L'.path i =
      if h : (i : ℕ) < m then P''.path ⟨i, h⟩ else [D.t (Fin.last m)] := by
    refine ⟨{ path := fun i => if h : (i : ℕ) < m then P''.path ⟨i, h⟩ else [D.t (Fin.last m)]
              isPath := ?_, symm := ?_, avoid := ?_, disj := ?_ }, fun _ => rfl⟩
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        have h := hind.isPathFT (P''.isPath ⟨i, hi⟩)
        have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, hi⟩) = P.π i :=
          Fin.ext (hπv ⟨i, hi⟩)
        rw [show (D.skipDisc hm0).t ((P.dropSelf h1).π ⟨i, hi⟩) = D.t (P.π i)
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
        exact P''.symm _
      · have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        subst this
        rw [h1']
        simp
    · intro i
      by_cases hi : (i : ℕ) < m
      · rw [dif_pos hi]
        exact P''.avoid _
      · rw [dif_neg hi]
        simp only [List.mem_singleton]
        exact (stepT_ne_ω D _).symm
    · intro i j hji hjπ
      have hil := i.isLt
      have hjl := j.isLt
      by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
      · rw [dif_pos hi, dif_pos hj]
        refine P''.disj ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hji (Fin.ext (Fin.mk.inj e)))
          (fun e => hjπ (Fin.ext ?_))
        have h3 := congrArg Fin.val e
        change (j : ℕ) = ((P.dropSelf h1).π ⟨i, hi⟩ : ℕ) at h3
        rw [hπv] at h3
        exact h3
      · rw [dif_pos hi, dif_neg hj]
        intro x hx hx'
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((P''.isPath _).mem_verts hx)
      · rw [dif_neg hi, dif_pos hj]
        intro x hx' hx
        rw [List.mem_singleton] at hx'
        rw [hx'] at hx
        exact D.last_not_mem_skipW ((P''.isPath _).mem_verts hx)
      · exfalso
        exact hji (Fin.ext (by omega))
  have hS : L'.S = insert (D.t (Fin.last m)) P''.S := by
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
  have hlast : (P.dropSelf h1).π ⟨m - 1, by omega⟩ = finRotate m ⟨m - 1, by omega⟩ := by
    apply Fin.ext
    rw [hπv, Pairing.val_finRotate]
    show (P.π ⟨m - 1, by omega⟩ : ℕ) = (m - 1 + 1) % m
    rw [h2, Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mod_self]
  have hC1 := hCL _ hlast
  refine ⟨L', ?_, ?_⟩
  ·
    show D.Γ.IsTutte L'.S
    rw [hS]
    intro u hu
    have hu' := Finset.mem_sdiff.1 hu
    by_cases huR : u ∈ D.skipR
    · obtain ⟨hc, hsub, hsub'⟩ := D.skip_comp_att_in hm0 hTW hωT huR
      have huT : u ∈ (D.skipDisc hm0).Γ.verts \ P''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm0 huR,
          fun h => hu'.2 (Finset.mem_insert_of_mem h)⟩
      by_cases hsa : D.t (Fin.last m) ∈ D.Γ.att (insert (D.t (Fin.last m)) P''.S) u
      · obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hwR := D.skip_comp_in (Finset.mem_insert_of_mem hωT) (Finset.mem_insert_self _ _)
          huR w hw
        have h2' : ((D.skipDisc hm0).Γ.att P''.S u).card ≤ 2 :=
          hC1 u huT ⟨w, by rw [hc]; exact hw, D.skip_seg hm0 hwR hws⟩
        calc (D.Γ.att (insert (D.t (Fin.last m)) P''.S) u).card
            ≤ (insert (D.t (Fin.last m)) ((D.skipDisc hm0).Γ.att P''.S u)).card :=
              Finset.card_le_card hsub
          _ ≤ ((D.skipDisc hm0).Γ.att P''.S u).card + 1 := Finset.card_insert_le _ _
          _ ≤ 3 := by omega
      · exact le_trans (Finset.card_le_card (hsub' hsa)) (hT u huT)
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT huR)) (by simp)
  ·
    intro i hi
    have hPi : (P.π i : ℕ) = ((i : ℕ) + 1) % (m + 1) := by rw [hi, Pairing.val_finRotate]
    have hlt := i.isLt
    have hi1 : (i : ℕ) + 1 < m := by
      by_contra hcon
      rcases (show (i : ℕ) = m - 1 ∨ (i : ℕ) = m by omega) with e | e
      · have h0 : (P.π i : ℕ) = 0 := by
          have : i = ⟨m - 1, by omega⟩ := Fin.ext e
          rw [this, h2]
        rw [h0, e, Nat.sub_add_cancel (show 1 ≤ m by omega),
          Nat.mod_eq_of_lt (show m < m + 1 by omega)] at hPi
        omega
      · have h0 : (P.π i : ℕ) = m := by
          have : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; exact e)
          rw [this, h1', Fin.val_last]
        rw [h0, e, Nat.mod_self] at hPi
        omega
    have hPi' : (P.π i : ℕ) = (i : ℕ) + 1 := by
      rw [hPi, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < m + 1 by omega)]
    have hjleaf : (P.dropSelf h1).π ⟨i, by omega⟩ = finRotate m ⟨i, by omega⟩ := by
      apply Fin.ext
      rw [hπv, Pairing.val_finRotate]
      show (P.π i : ℕ) = ((i : ℕ) + 1) % m
      rw [hPi', Nat.mod_eq_of_lt hi1]
    have hCj := hCL _ hjleaf
    show D.Γ.Controls L'.S (D.seg i)
    rw [hS, PGraph.controls_iff]
    intro x hx hxS
    have hxS' := Finset.mem_sdiff.1 hxS
    by_cases hxR : x ∈ D.skipR
    · obtain ⟨-, -, hsub'⟩ := D.skip_comp_att_in hm0 hTW hωT hxR
      have hxT : x ∈ (D.skipDisc hm0).Γ.verts \ P''.S :=
        Finset.mem_sdiff.2 ⟨D.mem_skipDisc_of_mem hm0 hxR,
          fun h => hxS'.2 (Finset.mem_insert_of_mem h)⟩
      have hxseg : x ∈ (D.skipDisc hm0).seg ⟨i, by omega⟩ :=
        D.sub_seg_lt D.skipW D.skipW_sub D.ω_mem_skipW hm0 (Nat.le_succ m) D.skipW_t
          D.skipR_hcon (Finset.mem_insert_of_mem hxR) i hi1 hx
      have hsa : D.t (Fin.last m) ∉ D.Γ.att (insert (D.t (Fin.last m)) P''.S) x := by
        intro hsa
        obtain ⟨-, w, hw, hws⟩ := D.Γ.mem_att.1 hsa
        have hpath : D.Γ.IsPathFT (P''.path ⟨i, by omega⟩) (D.t i)
            (D.t ⟨(i : ℕ) + 1, by omega⟩) := by
          have h := hind.isPathFT (P''.isPath ⟨i, by omega⟩)
          have e : Fin.castLE (Nat.le_succ m) ((P.dropSelf h1).π ⟨i, by omega⟩) =
              (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) := by
            apply Fin.ext
            show ((P.dropSelf h1).π ⟨i, by omega⟩ : ℕ) = (i : ℕ) + 1
            rw [hπv]
            exact hPi'
          rw [show (D.skipDisc hm0).t ((P.dropSelf h1).π ⟨i, by omega⟩) =
            D.t ⟨(i : ℕ) + 1, by omega⟩ from congrArg D.t e] at h
          exact h
        have hxP : x ∉ P''.path ⟨i, by omega⟩ :=
          fun h => hxS'.2 (Finset.mem_insert_of_mem (hPS _ _ h))
        have hsP : D.t (Fin.last m) ∉ P''.path ⟨i, by omega⟩ := fun h => hsT (hPS _ _ h)
        have hr : D.ReachOff {z | z ∈ P''.path ⟨i, by omega⟩} x (D.t (Fin.last m)) := by
          have hxw := (D.Γ.mem_comp.1 hw).2
          have hw' := Finset.mem_sdiff.1 (D.Γ.mem_comp.1 hw).1
          unfold ReachOff
          refine Relation.ReflTransGen.tail (D.Γ.reachIn_mono ?_ hxw) ⟨hws, ?_, ?_⟩
          · intro z hz
            have hz' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hz)
            simp only [Set.mem_setOf_eq]
            exact ⟨hz'.1, fun e => hz'.2 (by rw [e]; exact Finset.mem_insert_of_mem hωT),
              fun h => hz'.2 (Finset.mem_insert_of_mem (hPS _ _ h))⟩
          · simp only [Set.mem_setOf_eq]
            exact ⟨hw'.1, fun e => hw'.2 (by rw [e]; exact Finset.mem_insert_of_mem hωT),
              fun h => hw'.2 (Finset.mem_insert_of_mem (hPS _ _ h))⟩
          · simp only [Set.mem_setOf_eq]
            exact ⟨D.Γ.adj_mem' hws, stepT_ne_ω D _, hsP⟩
        have hac : i < (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) := by
          rw [Fin.lt_iff_val_lt_val]
          show (i : ℕ) < (i : ℕ) + 1
          omega
        exact D.seg_separate hac hpath (P''.avoid _) ⟨le_refl i, hac⟩
          (Or.inl (by rw [Fin.le_iff_val_le_val]; show (i : ℕ) + 1 ≤ m; omega))
          hx (D.t_mem_seg _) hxP hsP hr
      calc (D.Γ.att (insert (D.t (Fin.last m)) P''.S) x).card
          ≤ ((D.skipDisc hm0).Γ.att P''.S x).card := Finset.card_le_card (hsub' hsa)
        _ ≤ 2 := (PGraph.controls_iff _).1 hCj x hxseg hxT
    · exact le_trans (Finset.card_le_card (D.skip_att_out hTW hωT hxR)) (by simp)
end PDisc
end GNW
end

-- === MOD 113: GNW.DiscLemma1ThreeTwo ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
lemma val_finRotate_l3 {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ n := fun e => h (Fin.ext (by simpa using e))
      have h2 := i.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
lemma l3_mod_two {x m : ℕ} (h : x < 2 * m) : (x % m = x ∧ x < m) ∨ (x % m = x - m ∧ m ≤ x) := by
  by_cases hx : x < m
  · exact Or.inl ⟨Nat.mod_eq_of_lt hx, hx⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
lemma l3_tN_inj {m : ℕ} (D : PDisc V m) (hm : 0 < m) {i j : ℕ} (h : D.tN hm i = D.tN hm j) :
    i % m = j % m := by
  unfold tN at h
  exact congrArg Fin.val (D.t_inj h)
lemma l3_t_ne_ω {m : ℕ} (D : PDisc V m) (i : Fin m) : D.t i ≠ D.ω :=
  (D.Γ.adj_ne (D.t_adj i)).symm
public noncomputable def l3Data {m : ℕ} (D : PDisc V m) (b₁ a₂ : V) : D.Γ.SubData where
  W := D.Γ.verts
  K u v := D.Γ.adj u v ∧ (u = D.ω → v = b₁ ∨ v = a₂) ∧ (v = D.ω → u = b₁ ∨ u = a₂)
  K_symm := fun h => ⟨D.Γ.adj_symm h.1, h.2.2, h.2.1⟩
  K_adj := fun h => h.1
  K_mem := fun h => D.Γ.adj_mem h.1
  W_sub := subset_rfl
lemma l3_adj {m : ℕ} (D : PDisc V m) {b₁ a₂ u v : V}
    (h : (D.Γ.restrict (D.l3Data b₁ a₂)).adj u v) :
    D.Γ.adj u v ∧ (u = D.ω → v = b₁ ∨ v = a₂) ∧ (v = D.ω → u = b₁ ∨ u = a₂) := h
lemma l3_path {m : ℕ} (D : PDisc V m) {b₁ a₂ : V} {l : List V} {x y : V}
    (h : D.Γ.IsPathFT l x y) (hω : D.ω ∉ l) :
    (D.Γ.restrict (D.l3Data b₁ a₂)).IsPathFT l x y := by
  refine ⟨(PGraph.restrict_isPath_iff _ _).2 ⟨h.1, fun z hz => h.mem_verts hz, fun a b hab => ?_⟩,
    h.2.1, h.2.2⟩
  have ha : a ∈ l := hab.subset (by simp)
  have hb : b ∈ l := hab.subset (by simp)
  exact ⟨h.1.adj_of_usesEdge (Or.inl hab), fun e => absurd (e ▸ ha) hω, fun e => absurd (e ▸ hb) hω⟩
lemma l3_reach {m : ℕ} (D : PDisc V m) {b₁ a₂ : V} {A : Set V} {x y : V}
    (h : D.Γ.ReachIn A x y) (hA : ∀ z ∈ A, z ≠ D.ω) :
    (D.Γ.restrict (D.l3Data b₁ a₂)).ReachIn ↑D.Γ.verts x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨hadj, hb, hc⟩ := hbc
    exact Relation.ReflTransGen.tail ih
      ⟨⟨hadj, fun e => absurd e (hA _ hb), fun e => absurd e (hA _ hc)⟩,
        D.Γ.adj_mem hadj, D.Γ.adj_mem' hadj⟩
lemma l3_chain {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    ∀ d, d + 2 ≤ m → D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω
      (D.tN hm (k + d)) D.ω := by
  intro d
  induction d with
  | zero => intro _; exact PGraph.Merged.base
  | succ d ih =>
    intro hd
    have h1 := PGraph.Merged.step (ih (by omega))
    rw [D.rot_tN] at h1
    have hne : ¬ (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)).K D.ω (D.tN hm (k + d + 1)) := by
      intro hK
      have hK' : D.Γ.adj D.ω (D.tN hm (k + d + 1)) ∧
          (D.ω = D.ω → D.tN hm (k + d + 1) = D.tN hm (k - 1) ∨ D.tN hm (k + d + 1) = D.tN hm k) ∧
          (D.tN hm (k + d + 1) = D.ω → D.ω = D.tN hm (k - 1) ∨ D.ω = D.tN hm k) := hK
      rcases hK'.2.1 rfl with e | e
      · have h2 := l3_tN_inj D hm e
        rw [Nat.mod_eq_of_lt (show k - 1 < m by omega)] at h2
        rcases l3_mod_two (x := k + d + 1) (m := m) (by omega) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rw [e1] at h2 <;> omega
      · have h2 := l3_tN_inj D hm e
        rw [Nat.mod_eq_of_lt hkm] at h2
        rcases l3_mod_two (x := k + d + 1) (m := m) (by omega) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
          rw [e1] at h2 <;> omega
    exact PGraph.Merged.cross h1 hne
lemma l3_last {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω D.ω (D.tN hm (k - 1)) := by
  have h1 := PGraph.Merged.step (l3_chain D hm hk1 hkm (m - 2) (by omega))
  rw [D.rot_tN, D.tN_eq_of_mod hm (show (k + (m - 2) + 1) % m = (k - 1) % m by
    rw [show k + (m - 2) + 1 = (k - 1) + m by omega, Nat.add_mod_right])] at h1
  exact h1
lemma l3_seg {m : ℕ} (D : PDisc V m) (hm : 0 < m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    (j : Fin m) (hj : (j : ℕ) ≠ k - 1) :
    D.Γ.Merged (D.l3Data (D.tN hm (k - 1)) (D.tN hm k)) (D.tN hm k) D.ω (D.t j) D.ω := by
  have hj' := j.isLt
  rw [← D.tN_val hm j]
  by_cases hkj : k ≤ (j : ℕ)
  · have h := l3_chain D hm hk1 hkm ((j : ℕ) - k) (by omega)
    rwa [show k + ((j : ℕ) - k) = (j : ℕ) by omega] at h
  · have h := l3_chain D hm hk1 hkm ((j : ℕ) + m - k) (by omega)
    rwa [D.tN_eq_of_mod hm (show (k + ((j : ℕ) + m - k)) % m = (j : ℕ) % m by
      rw [show k + ((j : ℕ) + m - k) = (j : ℕ) + m by omega, Nat.add_mod_right])] at h
public def l3Path (k : ℕ) (p q : List V) (i : ℕ) : List V :=
  if i < k then (if i = 0 then p else p.reverse) else (if i = k then q else q.reverse)
lemma mem_l3Path {k : ℕ} {p q : List V} {i : ℕ} {x : V} (h : x ∈ l3Path k p q i) :
    (i < k ∧ x ∈ p) ∨ (¬ i < k ∧ x ∈ q) := by
  unfold l3Path at h
  by_cases h1 : i < k
  · rw [if_pos h1] at h
    left
    refine ⟨h1, ?_⟩
    split_ifs at h
    · exact h
    · exact List.mem_reverse.1 h
  · rw [if_neg h1] at h
    right
    refine ⟨h1, ?_⟩
    split_ifs at h
    · exact h
    · exact List.mem_reverse.1 h
lemma l3_π_cases {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1) (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1)
    (i : Fin m) :
    ((i : ℕ) = 0 ∧ (π'.π i : ℕ) = k - 1) ∨ ((i : ℕ) = k - 1 ∧ (π'.π i : ℕ) = 0) ∨
      ((i : ℕ) = k ∧ (π'.π i : ℕ) = m - 1) ∨ ((i : ℕ) = m - 1 ∧ (π'.π i : ℕ) = k) := by
  have hm0 : 0 < m := by omega
  have hk1m : k - 1 < m := by omega
  have hm1 : m - 1 < m := by omega
  have e0 : π'.π ⟨0, hm0⟩ = ⟨k - 1, hk1m⟩ := Fin.ext h0
  have ek : π'.π ⟨k, hkm⟩ = ⟨m - 1, hm1⟩ := Fin.ext hk
  have hi := i.isLt
  rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = k - 1 ∨ (i : ℕ) = k ∨ (i : ℕ) = m - 1 by omega) with
    e | e | e | e
  · obtain rfl : i = ⟨0, hm0⟩ := Fin.ext e
    exact Or.inl ⟨rfl, h0⟩
  · obtain rfl : i = ⟨k - 1, hk1m⟩ := Fin.ext e
    have := π'.invol ⟨0, hm0⟩
    rw [e0] at this
    exact Or.inr (Or.inl ⟨rfl, congrArg Fin.val this⟩)
  · obtain rfl : i = ⟨k, hkm⟩ := Fin.ext e
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hk⟩))
  · obtain rfl : i = ⟨m - 1, hm1⟩ := Fin.ext e
    have := π'.invol ⟨k, hkm⟩
    rw [ek] at this
    exact Or.inr (Or.inr (Or.inr ⟨rfl, congrArg Fin.val this⟩))
public noncomputable def l3Link {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (p q : List V)
    (hp : D.Γ.IsPathFT p (D.t ⟨0, by omega⟩) (D.t ⟨k - 1, by omega⟩))
    (hq : D.Γ.IsPathFT q (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩))
    (hpω : D.ω ∉ p) (hqω : D.ω ∉ q) (hpq : List.Disjoint p q) : D.Linkage π' where
  path i := l3Path k p q i
  isPath i := by
    have hc := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hi := i.isLt
    show D.Γ.IsPathFT (l3Path k p q i) (D.t i) (D.t (π'.π i))
    unfold l3Path
    by_cases h1 : (i : ℕ) < k
    · rw [if_pos h1]
      by_cases h2 : (i : ℕ) = 0
      · rw [if_pos h2]
        have e1 : D.t i = D.t ⟨0, by omega⟩ := congrArg D.t (Fin.ext h2)
        have e2 : D.t (π'.π i) = D.t ⟨k - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = k - 1 by omega))
        rw [e1, e2]
        exact hp
      · rw [if_neg h2]
        have e1 : D.t i = D.t ⟨k - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (i : ℕ) = k - 1 by omega))
        have e2 : D.t (π'.π i) = D.t ⟨0, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = 0 by omega))
        rw [e1, e2]
        exact hp.reverse
    · rw [if_neg h1]
      by_cases h2 : (i : ℕ) = k
      · rw [if_pos h2]
        have e1 : D.t i = D.t ⟨k, hkm⟩ := congrArg D.t (Fin.ext h2)
        have e2 : D.t (π'.π i) = D.t ⟨m - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = m - 1 by omega))
        rw [e1, e2]
        exact hq
      · rw [if_neg h2]
        have e1 : D.t i = D.t ⟨m - 1, by omega⟩ :=
          congrArg D.t (Fin.ext (show (i : ℕ) = m - 1 by omega))
        have e2 : D.t (π'.π i) = D.t ⟨k, hkm⟩ :=
          congrArg D.t (Fin.ext (show (π'.π i : ℕ) = k by omega))
        rw [e1, e2]
        exact hq.reverse
  symm i := by
    have hc := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hi := i.isLt
    have hpi := (π'.π i).isLt
    have hp1 : k = 1 → p = p.reverse := by
      intro e
      have e1 : D.t ⟨k - 1, by omega⟩ = D.t ⟨0, by omega⟩ :=
        congrArg D.t (Fin.ext (show k - 1 = 0 by omega))
      rw [e1] at hp
      rw [hp.eq_singleton, List.reverse_singleton]
    have hq1 : m - 1 = k → q = q.reverse := by
      intro e
      have e1 : D.t ⟨m - 1, by omega⟩ = D.t ⟨k, hkm⟩ :=
        congrArg D.t (Fin.ext (show m - 1 = k by omega))
      rw [e1] at hq
      rw [hq.eq_singleton, List.reverse_singleton]
    show l3Path k p q (π'.π i) = (l3Path k p q i).reverse
    unfold l3Path
    split_ifs <;> first
      | rfl
      | omega
      | exact hp1 (by omega)
      | exact hq1 (by omega)
      | simp only [List.reverse_reverse]
  avoid i := by
    show D.ω ∉ l3Path k p q i
    intro h
    rcases mem_l3Path h with ⟨-, h⟩ | ⟨-, h⟩
    · exact hpω h
    · exact hqω h
  disj i j hji hjπ := by
    have hci := l3_π_cases hk1 hk2 hkm hmk π' h0 hk i
    have hcj := l3_π_cases hk1 hk2 hkm hmk π' h0 hk j
    have hv1 : (j : ℕ) ≠ i := fun e => hji (Fin.ext e)
    have hv2 : (j : ℕ) ≠ π'.π i := fun e => hjπ (Fin.ext e)
    intro x hx1 hx2
    rcases mem_l3Path hx1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
      rcases mem_l3Path hx2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · omega
    · exact hpq b1 b2
    · exact hpq b2 b1
    · omega
lemma l3Link_S {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (p q : List V)
    (hp : D.Γ.IsPathFT p (D.t ⟨0, by omega⟩) (D.t ⟨k - 1, by omega⟩))
    (hq : D.Γ.IsPathFT q (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩))
    (hpω : D.ω ∉ p) (hqω : D.ω ∉ q) (hpq : List.Disjoint p q) (x : V) :
    x ∈ (l3Link hk1 hk2 hkm hmk D π' h0 hk p q hp hq hpω hqω hpq).S ↔
      x = D.ω ∨ x ∈ p ∨ x ∈ q := by
  simp only [Linkage.S, Linkage.sel, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
    true_and, List.mem_toFinset]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · rcases mem_l3Path hi with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · refine Or.inr ⟨⟨0, by omega⟩, ?_⟩
      show x ∈ l3Path k p q 0
      unfold l3Path
      rw [if_pos (show (0 : ℕ) < k by omega), if_pos rfl]
      exact h
    · refine Or.inr ⟨⟨k, hkm⟩, ?_⟩
      show x ∈ l3Path k p q k
      unfold l3Path
      rw [if_neg (show ¬ k < k by omega), if_pos rfl]
      exact h
set_option maxHeartbeats 800000 in
theorem l3_blocks {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hkm : k < m) (hmk : m ≤ k + 2)
    (D : PDisc V m) (π' : Pairing m) (h0 : (π'.π ⟨0, by omega⟩ : ℕ) = k - 1)
    (hk : (π'.π ⟨k, hkm⟩ : ℕ) = m - 1) (hfree : D.NoFree) (L : D.Linkage π') :
    ∃ P' : D.Linkage π', P'.IsTutte ∧ ∀ j : Fin m, (j : ℕ) ≠ k - 1 → P'.Ctrl j := by
  have hm : 0 < m := by omega
  have eb1 : D.tN hm (k - 1) = D.t ⟨k - 1, by omega⟩ := D.tN_of_lt hm (by omega)
  have ea2 : D.tN hm k = D.t ⟨k, hkm⟩ := D.tN_of_lt hm hkm
  have hseg := l3_seg D hm hk1 hkm
  have hlast := l3_last D hm hk1 hkm
  rw [eb1, ea2] at hseg hlast
  set b1 := D.t ⟨k - 1, by omega⟩ with hb1
  set a2 := D.t ⟨k, hkm⟩ with ha2
  set a1 := D.t ⟨0, hm⟩ with ha1
  set b2 := D.t ⟨m - 1, by omega⟩ with hb2
  set K := D.l3Data b1 a2 with hK
  set G' := D.Γ.restrict K with hG'
  have hωv : D.ω ∈ D.Γ.verts := D.ω_mem
  have htv : ∀ i, D.t i ∈ D.Γ.verts := fun i => D.Γ.adj_mem' (D.t_adj i)
  have hadj0 : D.Γ.adj a2 D.ω := D.Γ.adj_symm (D.t_adj _)
  have hKa2 : G'.adj a2 D.ω := ⟨hadj0, fun e => Or.inr e.symm, fun _ => Or.inr rfl⟩
  have hKb1 : G'.adj D.ω b1 := ⟨D.t_adj _, fun _ => Or.inl rfl, fun e => Or.inl e.symm⟩
  have e0 : π'.π ⟨0, hm⟩ = ⟨k - 1, by omega⟩ := Fin.ext h0
  have ek : π'.π ⟨k, hkm⟩ = ⟨m - 1, by omega⟩ := Fin.ext hk
  have hp0 : D.Γ.IsPathFT (L.path ⟨0, hm⟩) a1 b1 := by
    have := L.isPath ⟨0, hm⟩
    rw [e0] at this
    exact this
  have hpk : D.Γ.IsPathFT (L.path ⟨k, hkm⟩) a2 b2 := by
    have := L.isPath ⟨k, hkm⟩
    rw [ek] at this
    exact this
  have hdisj : List.Disjoint (L.path ⟨0, hm⟩) (L.path ⟨k, hkm⟩) := by
    apply L.disj
    · intro e
      exact absurd (congrArg Fin.val e) (show k ≠ 0 by omega)
    · intro e
      rw [e0] at e
      exact absurd (congrArg Fin.val e) (show k ≠ k - 1 by omega)
  have hp0' : G'.IsPathFT (L.path ⟨0, hm⟩) a1 b1 := l3_path D hp0 (L.avoid _)
  have hpk' : G'.IsPathFT (L.path ⟨k, hkm⟩) a2 b2 := l3_path D hpk (L.avoid _)
  have hR : ∀ x ∈ D.Γ.verts, G'.ReachIn ↑D.Γ.verts a2 x := by
    have r1 : G'.ReachIn ↑D.Γ.verts a2 D.ω := G'.reachIn_of_adj hKa2 (htv _) hωv
    have r2 : G'.ReachIn ↑D.Γ.verts a2 b1 :=
      G'.reachIn_trans r1 (G'.reachIn_of_adj hKb1 hωv (htv _))
    have r3 : G'.ReachIn ↑D.Γ.verts a2 a1 :=
      G'.reachIn_trans r2 (hp0'.reverse.reachIn
        (fun z hz => hp0.mem_verts (List.mem_reverse.1 hz)))
    have r4 : G'.ReachIn ↑D.Γ.verts a2 b2 := hpk'.reachIn (fun z hz => hpk.mem_verts hz)
    have rt : ∀ i : Fin m, G'.ReachIn ↑D.Γ.verts a2 (D.t i) := by
      intro i
      have hi := i.isLt
      rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = k - 1 ∨ (i : ℕ) = k ∨ (i : ℕ) = m - 1 by omega) with
        e | e | e | e
      · rw [show i = ⟨0, hm⟩ from Fin.ext e]; exact r3
      · rw [show i = ⟨k - 1, by omega⟩ from Fin.ext e]; exact r2
      · rw [show i = ⟨k, hkm⟩ from Fin.ext e]; exact G'.reachIn_refl _ _
      · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext e]; exact r4
    intro x hx
    by_cases hxω : x = D.ω
    · rw [hxω]; exact r1
    obtain ⟨i, hi⟩ := hfree x hx hxω
    exact G'.reachIn_trans (rt i) (l3_reach D hi (fun z hz => hz.2.1))
  have hdeg : ∀ x ∈ D.Γ.verts, ∃ w, K.K x w := by
    intro x hx
    by_cases hxa : x = a2
    · rw [hxa]; exact ⟨D.ω, hKa2⟩
    · obtain ⟨w, hw, -, -⟩ := PGraph.reachIn_last_adj (hR x hx) (Ne.symm hxa)
      exact ⟨w, K.K_symm hw⟩
  have hon : ∀ j : Fin m, (j : ℕ) ≠ k - 1 → ∀ x, D.Γ.OnFace (D.t j) D.ω x →
      G'.OnFace a2 D.ω x := by
    intro j hj x hx
    obtain ⟨u, hu⟩ := D.Γ.onFace_merged K (D.Γ.adj_symm (D.t_adj j)) hx
    have hu' := PGraph.merged_trans K (hseg j hj) hu
    have hxv : x ∈ D.Γ.verts := D.Γ.adj_mem' (D.Γ.merged_adj K hadj0 hu')
    exact D.Γ.merged_onFace K hadj0 hKa2 PGraph.Merged.base hu' hxv (hdeg x hxv) (hR x hxv)
  have hfr : finRotate m ⟨m - 1, by omega⟩ = ⟨0, hm⟩ := by
    apply Fin.ext
    rw [val_finRotate_l3]
    show (m - 1 + 1) % m = 0
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  have hx : G'.OnFace a2 D.ω a1 := by
    have h := D.t_succ_mem_seg ⟨m - 1, by omega⟩
    rw [hfr] at h
    exact hon ⟨m - 1, by omega⟩ (by show m - 1 ≠ k - 1; omega) _ h.2
  have hab : G'.DartOnFace a2 D.ω D.ω b1 :=
    D.Γ.merged_sameFace K hadj0 hKa2 hKb1 PGraph.Merged.base hlast
      (G'.reachIn_of_adj hKa2 (htv _) hωv)
  have hy : b2 ∈ G'.verts := htv _
  have hyf : G'.OnFace a2 D.ω b2 :=
    hon ⟨m - 1, by omega⟩ (by show m - 1 ≠ k - 1; omega) _ (D.t_mem_seg ⟨m - 1, by omega⟩).2
  have hxy : a1 ≠ b2 := fun e =>
    absurd (congrArg Fin.val (D.t_inj e)) (show (0 : ℕ) ≠ m - 1 by omega)
  have hpath : ∃ l, G'.IsPathFT l a1 b2 ∧ UsesEdge l D.ω b1 := by
    refine ⟨L.path ⟨0, hm⟩ ++ D.ω :: L.path ⟨k, hkm⟩, ?_, ?_⟩
    · have h1 := hp0'.concat (G'.adj_symm hKb1) (L.avoid _)
      have h2 := hpk'.cons (G'.adj_symm hKa2) (L.avoid _)
      have h3 := G'.isPathFT_append h1 h2 (by
        intro z hz1 hz2
        rcases List.mem_append.1 hz1 with hz1 | hz1
        · rcases List.mem_cons.1 hz2 with hz2 | hz2
          · exact hz2
          · exact (hdisj hz1 hz2).elim
        · exact List.mem_singleton.1 hz1)
      have e : (L.path ⟨0, hm⟩ ++ [D.ω]) ++ (D.ω :: L.path ⟨k, hkm⟩).tail =
          L.path ⟨0, hm⟩ ++ D.ω :: L.path ⟨k, hkm⟩ := by simp
      rw [e] at h3
      exact h3
    · exact (usesEdge_append_of_getLast_head hp0.getLast? rfl).symm
  obtain ⟨l, hl, hlu, hT, hC⟩ := G'.ozeki_I hKa2 hx hy hyf hxy hab hpath
  obtain ⟨l₁, l₂, rfl, -, -⟩ := hl.exists_split hlu.mem_left
  obtain ⟨p', y1, rfl⟩ : ∃ p' y1, l₁ = p' ++ [y1] := by
    cases h : l₁.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      subst h
      exfalso
      have := hl.2.1
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
      exact l3_t_ne_ω D _ this.symm
    | some y1 =>
      obtain ⟨p', hp'⟩ := List.getLast?_eq_some_iff.1 h
      exact ⟨p', y1, hp'⟩
  obtain ⟨y2, q', rfl⟩ : ∃ y2 q', l₂ = y2 :: q' := by
    cases l₂ with
    | nil =>
      exfalso
      have := hl.2.2
      simp at this
      exact l3_t_ne_ω D _ this.symm
    | cons y2 q' => exact ⟨y2, q', rfl⟩
  have hy1 : y1 = b1 ∨ y1 = a2 := by
    have hu : UsesEdge (p' ++ [y1] ++ D.ω :: y2 :: q') y1 D.ω := Or.inl ⟨p', y2 :: q', by simp⟩
    exact (l3_adj D (hl.1.adj_of_usesEdge hu)).2.2 rfl
  have hy2 : y2 = b1 ∨ y2 = a2 := by
    have hu : UsesEdge (p' ++ [y1] ++ D.ω :: y2 :: q') D.ω y2 :=
      Or.inl ⟨p' ++ [y1], q', by simp⟩
    exact (l3_adj D (hl.1.adj_of_usesEdge hu)).2.1 rfl
  have hl' : G'.IsPathFT (p' ++ y1 :: (D.ω :: y2 :: q')) a1 b2 := by simpa using hl
  have hP : G'.IsPathFT (p' ++ [y1]) a1 y1 := hl'.split.1
  have hl'' : G'.IsPathFT ((p' ++ [y1] ++ [D.ω]) ++ y2 :: q') a1 b2 := by simpa using hl
  have hQ : G'.IsPathFT (y2 :: q') y2 b2 := hl''.split.2
  have hdj : List.Disjoint (p' ++ [y1]) (D.ω :: y2 :: q') := List.disjoint_of_nodup_append hl.1.nodup
  have hωp : D.ω ∉ p' ++ [y1] := fun h => hdj h (by simp)
  have hωq : D.ω ∉ y2 :: q' := (List.nodup_cons.1 (List.Nodup.of_append_right hl.1.nodup)).1
  have hpq : List.Disjoint (p' ++ [y1]) (y2 :: q') := by
    intro x h1 h2
    exact hdj h1 (List.mem_cons_of_mem _ h2)
  have hy12 : y1 ≠ y2 := fun e => hpq (show y1 ∈ p' ++ [y1] by simp) (by rw [e]; simp)
  rcases hy1 with hy1 | hy1 <;> rcases hy2 with hy2 | hy2
  · exact absurd (hy1.trans hy2.symm) hy12
  ·
    subst y1
    subst y2
    have hp : D.Γ.IsPathFT (p' ++ [b1]) (D.t ⟨0, hm⟩) (D.t ⟨k - 1, by omega⟩) := hP.of_restrict
    have hq : D.Γ.IsPathFT (a2 :: q') (D.t ⟨k, hkm⟩) (D.t ⟨m - 1, by omega⟩) := hQ.of_restrict
    obtain ⟨P', hP'S⟩ : ∃ P' : D.Linkage π',
        ∀ x, x ∈ P'.S ↔ x = D.ω ∨ x ∈ p' ++ [b1] ∨ x ∈ a2 :: q' :=
      ⟨_, l3Link_S hk1 hk2 hkm hmk D π' h0 hk _ _ hp hq hωp hωq hpq⟩
    have hS : P'.S = (p' ++ [b1] ++ D.ω :: a2 :: q').toFinset := by
      ext x
      rw [hP'S, List.mem_toFinset]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hSv : P'.S ⊆ K.W := fun x hx => P'.S_verts hx
    have hbd : ∀ {a b : V}, D.Γ.adj a b → a ∈ K.W → a ∉ P'.S → K.K a b := by
      intro a b hab _ haS
      refine ⟨hab, fun e => absurd (show a ∈ P'.S by rw [e]; exact P'.ω_mem_S) haS, fun e => ?_⟩
      exfalso
      obtain ⟨i, hi⟩ := D.t_all a (by rw [← e]; exact D.Γ.adj_symm hab)
      exact haS (hi ▸ P'.t_mem_S i)
    have hatt : ∀ u ∈ D.Γ.verts \ P'.S, D.Γ.att P'.S u = G'.att P'.S u := by
      intro u hu
      have h := (D.Γ.comp_att_restrict K P'.S hSv hbd (Finset.Subset.refl _) hu).2
      rwa [Finset.inter_eq_left.2 hSv] at h
    refine ⟨P', ?_, ?_⟩
    · show D.Γ.IsTutte P'.S
      intro u hu
      rw [hatt u hu]
      rw [hS] at hu ⊢
      exact hT u hu
    · intro j hj
      show D.Γ.Controls P'.S (D.seg j)
      rw [PGraph.controls_iff]
      intro x hx hxS
      rw [hatt x hxS]
      rw [hS] at hxS ⊢
      exact (PGraph.controls_iff _).1 hC x (hon j hj x hx.2) hxS
  ·
    exfalso
    subst y1
    subst y2
    have ha1p : a1 ∈ p' ++ [a2] := hP.first_mem
    have hb2q : b2 ∈ b1 :: q' := hQ.last_mem
    by_cases hk1' : k = 1
    · have e : b1 = a1 := congrArg D.t (Fin.ext (show k - 1 = 0 by omega))
      exact hpq ha1p (by rw [← e]; simp)
    by_cases hmk' : m - 1 = k
    · have e : b2 = a2 := congrArg D.t (Fin.ext (show m - 1 = k by omega))
      exact hpq (show b2 ∈ p' ++ [a2] by rw [e]; simp) hb2q
    exact D.crossing (a := ⟨0, hm⟩) (b := ⟨k - 1, by omega⟩) (c := ⟨k, hkm⟩)
      (e := ⟨m - 1, by omega⟩) (Fin.lt_def.2 (show (0 : ℕ) < k - 1 by omega))
      (Fin.lt_def.2 (show k - 1 < k by omega)) (Fin.lt_def.2 (show k < m - 1 by omega))
      hP.of_restrict hQ.of_restrict hωp hωq hpq
  · exact absurd (hy1.trans hy2.symm) hy12
end PDisc
end GNW
end

-- === MOD 114: GNW.DiscLemma1Three ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
private lemma exists_rot_l3 {n : ℕ} (x i : Fin n) : ∃ k : Fin n, (finRotate n ^ (k : ℕ)) x = i := by
  have hn : 0 < n := Fin.pos x
  refine ⟨⟨(i.val + (n - x.val)) % n, Nat.mod_lt _ hn⟩, ?_⟩
  apply Fin.ext
  rw [Pairing.val_rot]
  simp only
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm x.val i.val, Nat.add_assoc,
    Nat.add_sub_cancel' x.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
lemma succ_last_l3 {m : ℕ} : Pairing.succ (⟨m + 1, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp
lemma dropPair_extendLast_l3 {m : ℕ} (Q : Pairing (m + 2))
    (h : Q.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) : Q = (Q.dropPair h).extendLast := by
  have h' : Q.π ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by rw [← h, Q.invol]
  apply Pairing.ext'
  intro i
  have hi := i.isLt
  apply Fin.ext
  simp only [Pairing.extendLast]
  split_ifs with h1 h2
  · rfl
  · rw [show i = ⟨m, by omega⟩ from Fin.ext h2, h]
  · rw [show i = ⟨m + 1, by omega⟩ from Fin.ext (show (i : ℕ) = m + 1 by omega), h']
lemma three_comb_l3 {m : ℕ} (hm : 1 ≤ m) (Q : Pairing (m + 2))
    (hQm : Q.π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩) (hs : Q.AllShort) (hl : Q.leaves.card ≤ 3)
    (hnp : ∀ i, ¬ Q.Peelable i) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ k < m ∧ m ≤ k + 2 ∧ Q.v 0 = k - 1 ∧ Q.v k = m - 1 := by
  have hsv : ∀ x, x < m + 2 → Q.v x = x ∨ (Q.v x = x + 1 ∧ x + 1 < m + 2) ∨
      (Q.v x = 0 ∧ x + 1 = m + 2) ∨ Q.v x + 1 = x ∨ (Q.v x + 1 = m + 2 ∧ x = 0) := by
    intro x hx
    rw [Q.v_mk hx]
    rcases hs ⟨x, hx⟩ with h | h | h
    · have : (Q.π ⟨x, hx⟩ : ℕ) = x := by rw [h]
      omega
    · have := Pairing.val_succ_cases (⟨x, hx⟩ : Fin (m + 2))
      rw [← h] at this
      try dsimp only at this
      omega
    · have := Pairing.val_succ_cases (Q.π ⟨x, hx⟩)
      rw [h] at this
      try dsimp only at this
      omega
  have hvm : Q.v m = m + 1 := (Q.π_mk_eq_iff _ _).1 hQm
  have hvm1 : Q.v (m + 1) = m := by rw [← hvm, Q.v_v]
  have hpp : Q.v (m - 1) ≠ 0 := by
    intro h
    apply hnp ⟨m, by omega⟩
    left
    have e1 : Pairing.succ (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
      Pairing.succ_mk (by omega)
    have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
      Pairing.pred_mk (by omega) (by omega)
    refine ⟨by rw [e1]; exact hQm, ?_⟩
    rw [e2, e1, succ_last_l3]
    exact (Q.π_mk_eq_iff _ _).2 h
  have four : ∀ a b c, a < b → b < c → c < m → (Q.v a = a ∨ Q.v a = a + 1) →
      (Q.v b = b ∨ Q.v b = b + 1) → (Q.v c = c ∨ Q.v c = c + 1) → False := by
    intro a b c hab hbc hcm ha hb hc
    have hS : ({⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨m, by omega⟩} :
        Finset (Fin (m + 2))) ⊆ Q.leaves := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Q.mem_leaves_of_v _ ha
      · exact Q.mem_leaves_of_v _ hb
      · exact Q.mem_leaves_of_v _ hc
      · exact Q.mem_leaves_of_v _ (Or.inr hvm)
    have hcard := Finset.card_le_card hS
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Fin.ext_iff]; omega)] at hcard
    omega
  have hv0v := Q.v_v 0
  have hv0 : Q.v 0 = 0 ∨ Q.v 0 = 1 := by
    rcases hsv 0 (by omega) with e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr e.1
    · omega
    · omega
    · exfalso
      rw [show Q.v 0 = m + 1 by omega, hvm1] at hv0v
      omega
  rcases hv0 with hA | hB
  ·
    have hm2 : 2 ≤ m := by
      by_contra hc
      apply hpp
      rw [show m - 1 = 0 by omega]
      exact hA
    have hv1v := Q.v_v 1
    rcases hsv 1 (by omega) with e | e | e | e | e
    ·
      by_cases hm3 : m = 2
      · exact ⟨1, le_rfl, by omega, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv2v := Q.v_v 2
        refine four 0 1 2 (by omega) (by omega) (by omega) (Or.inl hA) (Or.inl e) ?_
        rcases hsv 2 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 2 = 1 by omega, e] at hv2v
          omega
        · omega
    ·
      have e2 : Q.v 1 = 2 := e.1
      have hv2 : Q.v 2 = 1 := by
        have := Q.v_v 1
        rw [e2] at this
        exact this
      have hm3 : m ≠ 2 := fun h => by subst h; omega
      by_cases hm4 : m = 3
      · exact ⟨1, le_rfl, by omega, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv3v := Q.v_v 3
        refine four 0 1 3 (by omega) (by omega) (by omega) (Or.inl hA) (Or.inr (by omega)) ?_
        rcases hsv 3 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 3 = 2 by omega, hv2] at hv3v
          omega
        · omega
    · omega
    · rw [show Q.v 1 = 0 by omega, hA] at hv1v
      omega
    · omega
  ·
    have hv1 : Q.v 1 = 0 := by
      rw [hB] at hv0v
      exact hv0v
    have hm1 : m ≠ 1 := fun h => by subst h; omega
    have hm2 : m ≠ 2 := fun h => hpp (by subst h; exact hv1)
    have hv2v := Q.v_v 2
    rcases hsv 2 (by omega) with e | e | e | e | e
    ·
      by_cases hm3 : m = 3
      · exact ⟨2, by omega, le_rfl, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv3v := Q.v_v 3
        refine four 0 2 3 (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl e) ?_
        rcases hsv 3 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 3 = 2 by omega, e] at hv3v
          omega
        · omega
    ·
      have e3 : Q.v 2 = 3 := e.1
      have hv3 : Q.v 3 = 2 := by
        have := Q.v_v 2
        rw [e3] at this
        exact this
      have hm3 : m ≠ 3 := fun h => by subst h; omega
      by_cases hm4 : m = 4
      · exact ⟨2, by omega, le_rfl, by omega, by omega, by omega, by omega⟩
      · exfalso
        have hv4v := Q.v_v 4
        refine four 0 2 4 (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) ?_
        rcases hsv 4 (by omega) with f | f | f | f | f
        · exact Or.inl f
        · exact Or.inr f.1
        · omega
        · rw [show Q.v 4 = 3 by omega, hv3] at hv4v
          omega
        · omega
    · omega
    · rw [show Q.v 2 = 1 by omega, hv1] at hv2v
      omega
    · omega
lemma three_self_l3 {n : ℕ} (hn : 3 ≤ n) (D : PDisc V n) (P : Pairing n) (hl : P.leaves.card ≤ 3)
    (hs : P.AllShort) (hpair : ¬ ∃ i, P.π i = Pairing.succ i) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  have hfix : ∀ i, P.π i = i := by
    intro i
    rcases hs i with h | h | h
    · exact h
    · exact absurd ⟨i, h⟩ hpair
    · exfalso
      apply hpair
      refine ⟨P.π i, ?_⟩
      rw [P.invol]
      exact h.symm
  have hcard : n ≤ 3 := by
    have e : P.leaves = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      exact (P.mem_leaves_iff i).2 (Or.inl (hfix i))
    rw [e, Finset.card_univ, Fintype.card_fin] at hl
    exact hl
  refine ⟨L, ?_, ?_⟩
  · show ∀ u ∈ D.Γ.verts \ L.S, (D.Γ.att L.S u).card ≤ 3
    intro u _
    have hsub : D.Γ.att L.S u ⊆ L.sel := by
      intro p hp
      have hpS := D.Γ.att_subset L.S u hp
      rcases (L.mem_S).1 hpS with h | h
      · exact absurd (show D.ω ∈ D.Γ.att L.S u by rw [← h]; exact hp) (L.ω_not_mem_att u)
      · exact h
    have hsel : L.sel.card ≤ n := by
      unfold Linkage.sel
      calc _ ≤ ∑ i, ((L.path i).toFinset).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin n, 1 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [L.path_fixed (hfix i)]
          simp
        _ = n := by simp
    exact (Finset.card_le_card hsub).trans (hsel.trans hcard)
  · intro i hi
    exfalso
    rw [hfix] at hi
    have h1 := congrArg Fin.val hi
    rw [val_finRotate_l3] at h1
    rcases Pairing.mod_succ_cases i.val n i.isLt with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
theorem lemma1_three {n : ℕ} (hn : 3 ≤ n) (D : PDisc V n) (P : Pairing n) (hfree : D.NoFree)
    (hnc : P.NonCrossing) (hl : P.leaves.card ≤ 3) (hs : P.AllShort) (hnp : ∀ i, ¬ P.Peelable i)
    (L : D.Linkage P) : ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves := by
  by_cases hpair : ∃ i, P.π i = Pairing.succ i
  swap
  · exact three_self_l3 hn D P hl hs hpair L
  obtain ⟨i0, hi0⟩ := hpair
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k0, hk0⟩ := exists_rot_l3 (⟨m, by omega⟩ : Fin (m + 2)) i0
  apply lemma1_rotate D P k0
  have hQm : (P.rotate k0).π ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
    rw [Pairing.rotate_π_eq_iff, hk0]
    have e1 : (⟨m + 1, by omega⟩ : Fin (m + 2)) = finRotate (m + 2) ⟨m, by omega⟩ :=
      (Pairing.succ_mk (by omega)).symm
    rw [e1, Pairing.rot_comm, hk0]
    exact hi0
  have hQnc := P.rotate_noncrossing k0 hnc
  have hQl : (P.rotate k0).leaves.card ≤ 3 := by rw [Pairing.rotate_leaves_card]; exact hl
  have hQnp : ∀ i, ¬ (P.rotate k0).Peelable i := by
    intro i h
    rcases h with h | h
    · exact hnp _ (Or.inl ((P.rotate_pairPeel k0 i).1 h))
    · exact hnp _ (Or.inr ((P.rotate_selfPeel k0 i).1 h))
  have hQs := (P.rotate k0).allShort_of_not_peelable hQnc hQl hQnp
  obtain ⟨k, hk1, hk2, hkm, hmk, hv0, hvk⟩ :=
    three_comb_l3 (by omega) (P.rotate k0) hQm hQs hQl hQnp
  obtain ⟨π', hQe, h0', hk'⟩ : ∃ π' : Pairing m, P.rotate k0 = π'.extendLast ∧
      (π'.π ⟨0, by omega⟩ : ℕ) = k - 1 ∧ (π'.π ⟨k, hkm⟩ : ℕ) = m - 1 :=
    ⟨(P.rotate k0).dropPair hQm, dropPair_extendLast_l3 _ hQm,
      ((P.rotate k0).v_mk (by omega)).symm.trans hv0,
      ((P.rotate k0).v_mk (by omega)).symm.trans hvk⟩
  have L1 : (D.rotate k0).Linkage π'.extendLast := hQe ▸ L.rotate k0
  have hm0 : 0 < m := by omega
  have hk1m : k - 1 < m := by omega
  rw [hQe]
  refine peel_ctrlLeaves (by omega) (D.rotate k0) (noFree_rotate D k0 hfree) π' L1 ?_
  intro D' hD' L'
  obtain ⟨P', hT, hC⟩ := l3_blocks hk1 hk2 hkm hmk D' π' h0' hk' hD' L'
  refine ⟨P', hT, hC ⟨m - 1, by omega⟩ (show m - 1 ≠ k - 1 by omega), fun j hj hπ => hC j ?_⟩
  intro e
  have e0 : π'.π ⟨0, hm0⟩ = ⟨k - 1, hk1m⟩ := Fin.ext h0'
  have e1 : π'.π j = ⟨0, hm0⟩ := by
    rw [show j = ⟨k - 1, hk1m⟩ from Fin.ext e]
    have := π'.invol ⟨0, hm0⟩
    rw [e0] at this
    exact this
  rw [hπ] at e1
  have e2 := congrArg Fin.val e1
  rw [val_finRotate_l3, Nat.mod_eq_of_lt hj] at e2
  exact absurd e2 (show (j : ℕ) + 1 ≠ 0 by omega)
end PDisc
end GNW
end

-- === MOD 115: GNW.DiscLemma1 ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
private lemma succ_last {m : ℕ} : Pairing.succ (⟨m + 1, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp
private lemma succ_last' {m : ℕ} : Pairing.succ (⟨m, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [Pairing.val_succ]
  simp
private lemma exists_rot {n : ℕ} (x i : Fin n) : ∃ k : Fin n, (finRotate n ^ (k : ℕ)) x = i := by
  have hn : 0 < n := Fin.pos x
  refine ⟨⟨(i.val + (n - x.val)) % n, Nat.mod_lt _ hn⟩, ?_⟩
  apply Fin.ext
  rw [Pairing.val_rot]
  simp only
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm x.val i.val, Nat.add_assoc,
    Nat.add_sub_cancel' x.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
theorem lemma1_all : ∀ n, Lemma1At V n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  apply lemma1At_of_free
  intro D P hfree hnc hl L
  rcases Nat.lt_or_ge 2 n with hn | hn
  swap
  · exact lemma1Free_le_two hn D P hfree hnc hl L
  by_cases hp : ∃ i, P.Peelable i
  · obtain ⟨i, hi | hi⟩ := hp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨k, hk⟩ := exists_rot (⟨m, by omega⟩ : Fin (m + 2)) i
      apply lemma1_rotate D P k
      have hpp : (P.rotate k).PairPeel ⟨m, by omega⟩ := by
        rw [Pairing.rotate_pairPeel, hk]; exact hi
      obtain ⟨hp1, hp2⟩ := hpp
      have e1 : Pairing.succ (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
        Pairing.succ_mk (by omega)
      have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 2)) = ⟨m - 1, by omega⟩ :=
        Pairing.pred_mk (by omega) (by omega)
      rw [e1] at hp1
      rw [e2, e1, succ_last] at hp2
      exact lemma1_pairPeel_last (by omega) (ih m (by omega)) (D.rotate k) (P.rotate k) hp1 hp2
        (noFree_rotate D k hfree) (P.rotate_noncrossing k hnc)
        (by rw [Pairing.rotate_leaves_card]; exact hl) (L.rotate k)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k, hk⟩ := exists_rot (⟨m, by omega⟩ : Fin (m + 1)) i
      apply lemma1_rotate D P k
      have hpp : (P.rotate k).SelfPeel ⟨m, by omega⟩ := by
        rw [Pairing.rotate_selfPeel, hk]; exact hi
      obtain ⟨hp1, hp2⟩ := hpp
      have e2 : Pairing.pred (⟨m, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Pairing.pred_mk (by omega) (by omega)
      rw [e2, succ_last'] at hp2
      exact lemma1_selfPeel_last (by omega) (ih m (by omega)) (D.rotate k) (P.rotate k) hp1 hp2
        (noFree_rotate D k hfree) (P.rotate_noncrossing k hnc)
        (by rw [Pairing.rotate_leaves_card]; exact hl) (L.rotate k)
  · have hnp : ∀ i, ¬ P.Peelable i := fun i h => hp ⟨i, h⟩
    exact lemma1_three (by omega) D P hfree hnc hl (P.allShort_of_not_peelable hnc hl hnp) hnp L
theorem lemma1 {n : ℕ} (D : PDisc V n) (P : Pairing n) (hnc : P.NonCrossing)
    (hl : P.leaves.card ≤ 3) (L : D.Linkage P) :
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves :=
  lemma1_all n D P hnc hl L
end PDisc
end GNW
end

-- === MOD 116: GNW.DiscL2Core ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*}
public structure OuterSpec {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) : Prop where
  hΓ : E.D.Γ = D.Γ.restrict (D.subData (D.Γ.verts \ Pd) Finset.sdiff_subset)
  hω : E.D.ω = D.ω
  ht : E.D.t = D.t
  hPd : ∀ x ∈ Pd, x ∈ D.Γ.verts ∧ x ≠ D.ω ∧ x ∉ E.Q
  hPdt : ∀ i, D.t i ∉ Pd
  hroot : ∀ x ∈ Pd, ∃ r ∈ E.Q, ∀ y, D.ReachOff {z | z ∈ E.Q} x y →
    y ∈ Pd ∧ ∀ z, D.Γ.adj y z → z ∈ Pd ∨ z = r
  hQ : ∀ x ∈ E.Q, x ∈ D.seg ⟨m, by omega⟩
  hseg : ∀ x ∈ D.seg ⟨m, by omega⟩, x ∈ E.Q ∨ x ∈ Pd
public def OuterSide {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (Wp : List V) :
    Prop :=
  ∀ x, (x ∈ E.Q ∨ x ∈ Pd) → x ∈ Wp ∨
    ∀ i : Fin (m + 2), (i : ℕ) < m → ¬ D.ReachOff {z | z ∈ Wp} (D.t i) x
public def PosOf {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (x : V) (k : ℕ) :
    Prop :=
  k < E.Q.length ∧ (E.qi k = x ∨ (x ∈ Pd ∧ ∀ y, D.ReachOff {z | z ∈ E.Q} x y →
    y ∈ Pd ∧ ∀ z, D.Γ.adj y z → z ∈ Pd ∨ z = E.qi k))
public def Marker {m : ℕ} (D : PDisc V (m + 2)) (Pd : Finset V) (E : ExtData V m) (z x : V) : Prop :=
  ∃ k0 iz, iz < E.Q.length ∧ E.qi iz = z ∧ k0 ≤ iz ∧ PosOf D Pd E x k0
public def aSrc (j l : ℕ) : ℕ := j + l - 1
public def aTgt (j l : ℕ) : ℕ := if l ≤ j then j - l else 2 * j + 3
lemma aSrc_lt {j l : ℕ} (h2 : l ≤ j + 1) : aSrc j l < 2 * j + 2 + 2 := by unfold aSrc; omega
lemma aTgt_lt (j l : ℕ) : aTgt j l < 2 * j + 2 + 2 := by unfold aTgt; split_ifs <;> omega
public structure AFam (j : ℕ) (K : PDisc V (2 * j + 2 + 2)) (A : ℕ → List V) (z : V) : Prop where
  full : ∀ l (h1 : 1 ≤ l) (h2 : l ≤ j + 1),
    K.Γ.IsPathFT (A l) (K.t ⟨aSrc j l, aSrc_lt h2⟩) (K.t ⟨aTgt j l, aTgt_lt j l⟩)
  tight : K.Γ.IsPathFT (A (j + 2)) (K.t ⟨2 * j + 1, by omega⟩) z
  zseg : z ∈ K.seg ⟨2 * j + 2, by omega⟩
  tight' : ∀ x ∈ A (j + 2), x ∈ K.seg ⟨2 * j + 2, by omega⟩ → x = z
  avoid : ∀ l, 1 ≤ l → l ≤ j + 2 → K.ω ∉ A l
  disj : ∀ l l', 1 ≤ l → l ≤ j + 2 → 1 ≤ l' → l' ≤ j + 2 → l ≠ l' → List.Disjoint (A l) (A l')
public def tIdx (j : ℕ) : Fin (2 * j + 2 + 2) := if j = 0 then ⟨3, by omega⟩ else ⟨j - 1, by omega⟩
end PDisc
public def parP (j : ℕ) : Pairing (2 * j + 2 + 2) := (Pairing.direct (j + 1)).extendLast
namespace PDisc
variable {V : Type*}
public def Linkage.relabel {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i)) : D₂.Linkage P₂ where
  path i := L.path (e i)
  isPath i := by
    rw [hΓ, ht, ht, hP]
    exact L.isPath (e i)
  symm i := by
    show L.path (e (P₂.π i)) = (L.path (e i)).reverse
    rw [hP]; exact L.symm (e i)
  avoid i := by rw [hω]; exact L.avoid (e i)
  disj i j h1 h2 := L.disj (e i) (e j) (fun h => h1 (e.injective h))
    (fun h => h2 (e.injective (h.trans (hP i).symm)))
section relabel
variable {n : ℕ} {D₁ D₂ : PDisc V n} {P₁ P₂ : Pairing n} (L : D₁.Linkage P₁)
    (hΓ : D₂.Γ = D₁.Γ) (hω : D₂.ω = D₁.ω) (e : Fin n ≃ Fin n) (ht : ∀ i, D₂.t i = D₁.t (e i))
    (hP : ∀ i, e (P₂.π i) = P₁.π (e i))
lemma Linkage.relabel_path (i : Fin n) : (L.relabel hΓ hω e ht hP).path i = L.path (e i) := rfl
lemma Linkage.relabel_sel : (L.relabel hΓ hω e ht hP).sel = L.sel := by
  ext x
  simp only [Linkage.sel, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    Linkage.relabel_path]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨e.symm i, by simpa using hi⟩
lemma Linkage.relabel_S : (L.relabel hΓ hω e ht hP).S = L.S := by
  unfold Linkage.S
  rw [L.relabel_sel hΓ hω e ht hP, hω]
include hΓ hω ht in
lemma seg_relabel (i : Fin n) : D₂.seg i = D₁.seg (e i) := by
  unfold seg; rw [hΓ, hω, ht]
lemma Linkage.relabel_isTutte : (L.relabel hΓ hω e ht hP).IsTutte ↔ L.IsTutte := by
  unfold Linkage.IsTutte
  rw [L.relabel_S hΓ hω e ht hP, hΓ]
lemma Linkage.relabel_ctrl (i : Fin n) : (L.relabel hΓ hω e ht hP).Ctrl i ↔ L.Ctrl (e i) := by
  unfold Linkage.Ctrl
  rw [L.relabel_S hΓ hω e ht hP, seg_relabel hΓ hω e ht, hΓ]
end relabel
end PDisc
end GNW
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := GNW.Pairing._milestoneProp_4

def H2 : Prop := GNW.Pairing._milestoneProp_4 → GNW.GrunbaumNashWilliams.{0}

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 (@h1)

end OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1
