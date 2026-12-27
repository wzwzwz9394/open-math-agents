import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1` (`LemmaM5_3`)
-/

namespace Erdos556M5Book

open SimpleGraph Finset
open scoped Classical

/-! ### Part 1: Walk, Path, Bipartite Parity, Cycle, and 2-Vertex Menger Helpers -/

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    ((i + 1 : Fin n).val) = if i.val + 1 < n then i.val + 1 else 0 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self]

private lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x y : Fin n)
    (h : (y - x : Fin n).val = 1) : y = x + 1 := by
  have h1 : y - x = 1 := by
    apply Fin.ext
    rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  apply Fin.ext
  have hv : ((y - x) + x).val = (1 + x).val := congrArg Fin.val (congrArg (· + x) h1)
  have hsub : (y - x) + x = y := sub_add_cancel y x
  rw [hsub, add_comm] at hv
  exact hv

private lemma bool_eq_of_ne_ne {a b c d : Bool} (hab : a ≠ b) (hcd : c = d) (hac : a ≠ c) : b = d := by
  revert a b c d; decide

private lemma bool_eq_of_ne_left {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  revert a b c; decide

private lemma walk_copy_isPath {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (P : G.Walk u v) (hP : P.IsPath) (hu : u = u') (hv : v = v') :
    (P.copy hu hv).IsPath := by
  subst hu; subst hv; simpa using hP

private lemma cycleGraph_of_seq {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (f : Fin L → V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin L, G.Adj (f t) (f (t + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro u v huv
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · have hu : u = v + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ L) v u h
    rw [hu]; exact (hstep v).symm
  · have hv : v = u + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ L) u v h
    rw [hv]; exact hstep u

private lemma append_isPath_of_disj {V : Type*} {G : SimpleGraph V} {u b v : V}
    (P : G.Walk u b) (Q : G.Walk b v) (hP : P.IsPath) (hQ : Q.IsPath)
    (hdisj : ∀ w ∈ P.support, w ∈ Q.support → w = b) :
    (P.append Q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨hP.support_nodup, hQ.support_nodup.sublist (List.tail_sublist _), ?_⟩
  intro w1 hwP w2 hwQt heq
  subst heq
  have hwQ : w1 ∈ Q.support := List.mem_of_mem_tail hwQt
  have hwb : w1 = b := hdisj w1 hwP hwQ
  subst hwb
  cases Q with
  | nil => simp at hwQt
  | cons _ rest =>
    have hnd := hQ.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.support_cons] at hwQt
    exact hnd.1 hwQt

private lemma walk_parity {V : Type*} {G : SimpleGraph V} {col : V → Bool}
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v) {u v : V} (W : G.Walk u v) :
    col u = col v ↔ W.length % 2 = 0 := by
  induction W with
  | nil => simp
  | @cons a b c hab rest ih =>
    have hne : col a ≠ col b := hbip a b hab
    have hflip : col a = !col b := by
      cases ha : col a <;> cases hb : col b <;> simp_all
    rw [SimpleGraph.Walk.length_cons]
    cases hc : col c <;> cases hb : col b <;> simp_all <;> omega

private lemma walk_len_ge_one_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (W : G.Walk u v) (hne : u ≠ v) : 1 ≤ W.length := by
  cases W with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

private lemma walk_len_ge_two_of_ne_same_col {V : Type*} {G : SimpleGraph V} {col : V → Bool}
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v) {u v : V} (W : G.Walk u v)
    (hne : u ≠ v) (hcol : col u = col v) : 2 ≤ W.length := by
  have h1 : 1 ≤ W.length := walk_len_ge_one_of_ne W hne
  have hev : W.length % 2 = 0 := (walk_parity hbip W).mp hcol
  omega

private lemma walk_len_ge_three_of_diff_col_not_adj {V : Type*} {G : SimpleGraph V} {col : V → Bool}
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v) {u v : V} (W : G.Walk u v)
    (hcol : col u ≠ col v) (hnadj : ¬ G.Adj u v) : 3 ≤ W.length := by
  have hodd : W.length % 2 = 1 := by
    have h := (walk_parity hbip W).not.mp hcol
    omega
  cases W with
  | nil => simp at hodd
  | @cons a b c hab rest =>
    cases rest with
    | nil => exact (hnadj hab).elim
    | cons _ _ => simp at hodd ⊢; omega

private lemma path_truncate_first_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (P : G.Walk u v) (hP : P.IsPath) (S : Finset V) (hv : v ∈ S) :
    ∃ (w : V) (_ : w ∈ S) (Q : G.Walk u w),
      Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ P.support) ∧ (∀ z ∈ Q.support, z ∈ S → z = w) := by
  induction P with
  | @nil a =>
    refine ⟨a, hv, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun _ h => h, ?_⟩
    intro z hz _
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact hz
  | @cons a b c hab rest ih =>
    by_cases haS : a ∈ S
    · refine ⟨a, haS, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rw [hz]; exact SimpleGraph.Walk.start_mem_support _
      · intro z hz _
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz
    · have hnd := hP.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hrest : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
      obtain ⟨w, hwS, Q, hQp, hQsub, hQhit⟩ := ih hrest hv
      have ha_not_Q : a ∉ Q.support := fun h => hnd.1 (hQsub a h)
      refine ⟨w, hwS, SimpleGraph.Walk.cons hab Q,
        SimpleGraph.Walk.IsPath.cons hQp ha_not_Q, ?_, ?_⟩
      · intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hzr
        · exact Or.inl rfl
        · exact Or.inr (hQsub z hzr)
      · intro z hz hzS
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzr
        · exact (haS hzS).elim
        · exact hQhit z hzr hzS

private lemma path_truncate_last_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (P : G.Walk u v) (hP : P.IsPath) (S : Finset V) (hu : u ∈ S) :
    ∃ (w : V) (_ : w ∈ S) (Q : G.Walk w v),
      Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ P.support) ∧ (∀ z ∈ Q.support, z ∈ S → z = w) := by
  obtain ⟨w, hwS, Qr, hQrp, hQrsub, hQrhit⟩ :=
    path_truncate_first_hit P.reverse (SimpleGraph.Walk.IsPath.reverse hP) S hu
  refine ⟨w, hwS, Qr.reverse, SimpleGraph.Walk.IsPath.reverse hQrp, ?_, ?_⟩
  · intro z hz
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    have h1 := hQrsub z hz
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
  · intro z hz hzS
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact hQrhit z hz hzS

private lemma path_split_at {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (hP : P.IsPath) {w : V} (hw : w ∈ P.support) :
    ∃ (P1 : G.Walk u w) (P2 : G.Walk w v),
      P1.IsPath ∧ P2.IsPath ∧ P1.length + P2.length = P.length ∧
      (∀ z ∈ P1.support, z ∈ P.support) ∧ (∀ z ∈ P2.support, z ∈ P.support) ∧
      (∀ z ∈ P1.support, z ∈ P2.support → z = w) := by
  induction P with
  | @nil a =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.nil,
      SimpleGraph.Walk.IsPath.nil, SimpleGraph.Walk.IsPath.nil, by simp,
      fun _ h => h, fun _ h => h, ?_⟩
    intro z hz _
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact hz
  | @cons a b c hab rest ih =>
    have hnd := hP.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwr
    · refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.cons hab rest,
        SimpleGraph.Walk.IsPath.nil, hP, by simp, ?_, fun _ h => h, ?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rw [hz]; exact SimpleGraph.Walk.start_mem_support _
      · intro z hz _
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz
    · obtain ⟨P1, P2, hP1, hP2, hlen, hsub1, hsub2, hdj⟩ := ih hrest hwr
      have ha_not_P1 : a ∉ P1.support := fun h => hnd.1 (hsub1 a h)
      have ha_not_P2 : a ∉ P2.support := fun h => hnd.1 (hsub2 a h)
      refine ⟨SimpleGraph.Walk.cons hab P1, P2,
        SimpleGraph.Walk.IsPath.cons hP1 ha_not_P1, hP2, by simp [← hlen]; omega, ?_, ?_, ?_⟩
      · intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz1
        · exact Or.inl rfl
        · exact Or.inr (hsub1 z hz1)
      · intro z hz
        exact List.mem_cons_of_mem _ (hsub2 z hz)
      · intro z hz1 hz2
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz1
        rcases hz1 with rfl | hz1'
        · exact (ha_not_P2 hz2).elim
        · exact hdj z hz1' hz2

private lemma walk_getVert_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (W : G.Walk u v) (i : ℕ) (hi : i ≤ W.length) :
    W.getVert i ∈ W.support := by
  induction W generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst this; simp
  | cons hab rest ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.support_cons, List.mem_cons]
      right; exact ih k (by simpa using hi)

private lemma walk_getVert_inj {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) (hP : P.IsPath) {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length)
    (heq : P.getVert i = P.getVert j) : i = j := by
  induction P generalizing i j with
  | nil =>
    have : i = 0 := by simpa using hi
    have : j = 0 := by simpa using hj
    omega
  | @cons a b c hab rest ih =>
    have hnd := hP.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ k =>
        simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ] at heq
        exact (hnd.1 (heq ▸ walk_getVert_mem_support rest k (by simpa using hj))).elim
    | succ k =>
      cases j with
      | zero =>
        simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ] at heq
        exact (hnd.1 (heq.symm ▸ walk_getVert_mem_support rest k (by simpa using hi))).elim
      | succ l =>
        simp only [SimpleGraph.Walk.getVert_cons_succ] at heq
        exact congrArg Nat.succ (ih hrest (by simpa using hi) (by simpa using hj) heq)

private lemma walk_adj_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (W : G.Walk u v) (i : ℕ) (hi : i < W.length) :
    G.Adj (W.getVert i) (W.getVert (i + 1)) := by
  induction W generalizing i with
  | nil => simp at hi
  | cons hab rest ih =>
    cases i with
    | zero => simpa using hab
    | succ k =>
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      exact ih k (by simpa using hi)

private lemma walk_getVert_length {V : Type*} {G : SimpleGraph V} {u v : V}
    (W : G.Walk u v) : W.getVert W.length = v := by
  induction W with
  | nil => rfl
  | cons _ rest ih => simpa using ih

private lemma cycleGraph_of_two_int_disj_paths {V : Type*} {G : SimpleGraph V} {col : V → Bool}
    (hbip : ∀ x y, G.Adj x y → col x ≠ col y) {u v : V} (huv : u ≠ v)
    (P Q : G.Walk u v) (hP : P.IsPath) (hQ : Q.IsPath)
    (hdisj : ∀ w ∈ P.support, w ∈ Q.support → w = u ∨ w = v)
    (hlen : 4 ≤ P.length + Q.length) :
    ∃ k : ℕ, 2 * k = P.length + Q.length ∧ 2 ≤ k ∧ cycleGraph (2 * k) ⊑ G := by
  have hpar : P.length % 2 = Q.length % 2 := by
    have hp := walk_parity hbip P
    have hq := walk_parity hbip Q
    by_cases hc : col u = col v
    · rw [hp.mp hc, hq.mp hc]
    · have hp1 := hp.not.mp hc
      have hq1 := hq.not.mp hc
      omega
  let L := P.length + Q.length
  let k := L / 2
  have hk2 : 2 * k = L := by omega
  have hk_ge : 2 ≤ k := by omega
  have hP1 : 1 ≤ P.length := walk_len_ge_one_of_ne P huv
  have hQ1 : 1 ≤ Q.length := walk_len_ge_one_of_ne Q huv
  haveI : NeZero (2 * k) := ⟨by omega⟩
  let f : Fin (2 * k) → V := fun t =>
    if t.val < P.length then P.getVert t.val else Q.getVert (L - t.val)
  have hfinj : Function.Injective f := by
    intro s t hst
    apply Fin.ext
    by_cases hs : s.val < P.length <;> by_cases ht : t.val < P.length
    · simp only [f, hs, ht, ↓reduceIte] at hst
      exact walk_getVert_inj P hP (by omega) (by omega) hst
    · simp only [f, hs, ht, ↓reduceIte] at hst
      have hms : P.getVert s.val ∈ P.support := walk_getVert_mem_support P s.val (by omega)
      have hmt : Q.getVert (L - t.val) ∈ Q.support := walk_getVert_mem_support Q (L - t.val) (by omega)
      rcases hdisj _ hms (hst ▸ hmt) with hu_eq | hv_eq
      · have hs0 : s.val = 0 := walk_getVert_inj P hP (by omega) (by omega) (hu_eq.trans (by simp))
        have ht0 : L - t.val = 0 := walk_getVert_inj Q hQ (by omega) (by omega)
          ((hst.symm.trans hu_eq).trans (by simp))
        omega
      · have hsP : s.val = P.length := walk_getVert_inj P hP (by omega) (le_refl _)
          (hv_eq.trans (walk_getVert_length P).symm)
        omega
    · simp only [f, hs, ht, ↓reduceIte] at hst
      have hmt : P.getVert t.val ∈ P.support := walk_getVert_mem_support P t.val (by omega)
      have hms : Q.getVert (L - s.val) ∈ Q.support := walk_getVert_mem_support Q (L - s.val) (by omega)
      rcases hdisj _ hmt (hst.symm ▸ hms) with hu_eq | hv_eq
      · have ht0 : t.val = 0 := walk_getVert_inj P hP (by omega) (by omega) (hu_eq.trans (by simp))
        have hs0 : L - s.val = 0 := walk_getVert_inj Q hQ (by omega) (by omega)
          ((hst.trans hu_eq).trans (by simp))
        omega
      · have htP : t.val = P.length := walk_getVert_inj P hP (by omega) (le_refl _)
          (hv_eq.trans (walk_getVert_length P).symm)
        omega
    · simp only [f, hs, ht, ↓reduceIte] at hst
      have heq := walk_getVert_inj Q hQ (by omega) (by omega) hst
      omega
  have hfstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1)) := by
    intro t
    have hnext : (t + 1 : Fin (2 * k)).val = if t.val + 1 < 2 * k then t.val + 1 else 0 :=
      fin_val_add_one (by omega) t
    by_cases ht1 : t.val + 1 < P.length
    · have ht0 : t.val < P.length := by omega
      have hlt2k : t.val + 1 < 2 * k := by omega
      have hnext' : (t + 1 : Fin (2 * k)).val = t.val + 1 := by rw [hnext, if_pos hlt2k]
      simp only [f, ht0, hnext', ht1, ↓reduceIte]
      exact walk_adj_getVert P t.val ht0
    · by_cases ht0 : t.val < P.length
      · have ht_eq : t.val + 1 = P.length := by omega
        have hlt2k : t.val + 1 < 2 * k := by omega
        have hnext' : (t + 1 : Fin (2 * k)).val = P.length := by rw [hnext, if_pos hlt2k, ht_eq]
        simp only [f, ht0, hnext', lt_irrefl, ↓reduceIte]
        have hQL : L - P.length = Q.length := by omega
        have heqv : Q.getVert (L - P.length) = P.getVert (t.val + 1) := by
          rw [hQL, walk_getVert_length Q, ht_eq, walk_getVert_length P]
        rw [heqv]
        exact walk_adj_getVert P t.val ht0
      · by_cases hlast : t.val + 1 < 2 * k
        · have hnext' : (t + 1 : Fin (2 * k)).val = t.val + 1 := by rw [hnext, if_pos hlast]
          have hnot : ¬ (t.val + 1 < P.length) := by omega
          simp only [f, ht0, hnext', hnot, ↓reduceIte]
          have heq : L - t.val = (L - (t.val + 1)) + 1 := by omega
          rw [heq]
          exact (walk_adj_getVert Q (L - (t.val + 1)) (by omega)).symm
        · have ht_eq : t.val + 1 = 2 * k := by omega
          have hnext' : (t + 1 : Fin (2 * k)).val = 0 := by rw [hnext, if_neg hlast]
          simp only [f, ht0, hnext', show 0 < P.length by omega, ↓reduceIte]
          have h1 : L - t.val = 1 := by omega
          have h0 : P.getVert 0 = Q.getVert 0 := by simp
          rw [h1, h0]
          exact (walk_adj_getVert Q 0 (by omega)).symm
  exact ⟨k, hk2, hk_ge, cycleGraph_of_seq (by omega) f hfinj hfstep⟩

private lemma cycle_walk_fwd {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (f : Fin L → V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin L, G.Adj (f t) (f (t + 1)))
    (i : Fin L) :
    ∀ d : ℕ, d < L →
      ∃ P : G.Walk (f i) (f ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩),
        P.IsPath ∧ P.length = d ∧
        (∀ w ∈ P.support, ∃ r : ℕ, r ≤ d ∧ w = f ⟨(i.val + r) % L, Nat.mod_lt _ (by omega)⟩) := by
  intro d
  induction d with
  | zero =>
    intro _
    have h0 : (⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
    rw [h0]
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, ?_⟩
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact ⟨0, le_refl 0, by rw [hw, h0]⟩
  | succ d ih =>
    intro hd
    obtain ⟨P, hPp, hPlen, hPsup⟩ := ih (by omega)
    let j : Fin L := ⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩
    let j1 : Fin L := ⟨(i.val + (d + 1)) % L, Nat.mod_lt _ (by omega)⟩
    have hj1_eq : j + 1 = j1 := by
      apply Fin.ext
      rw [fin_val_add_one (by omega) j]
      simp only [j, j1]
      by_cases hlt : (i.val + d) % L + 1 < L
      · rw [if_pos hlt]
        have : (i.val + (d + 1)) % L = ((i.val + d) % L + 1) % L := by
          rw [show i.val + (d + 1) = (i.val + d) + 1 by omega, Nat.add_mod,
            Nat.mod_eq_of_lt (by omega : 1 < L)]
        rw [this, Nat.mod_eq_of_lt hlt]
      · rw [if_neg hlt]
        have heq : (i.val + d) % L + 1 = L := by
          have := Nat.mod_lt (i.val + d) (by omega : 0 < L); omega
        have : (i.val + (d + 1)) % L = ((i.val + d) % L + 1) % L := by
          rw [show i.val + (d + 1) = (i.val + d) + 1 by omega, Nat.add_mod,
            Nat.mod_eq_of_lt (by omega : 1 < L)]
        rw [this, heq, Nat.mod_self]
    have hadj : G.Adj (f j) (f j1) := hj1_eq ▸ hstep j
    have hnot : f j1 ∉ P.support := by
      intro hmem
      obtain ⟨r, hr, hfeq⟩ := hPsup (f j1) hmem
      have hidx : j1 = ⟨(i.val + r) % L, Nat.mod_lt _ (by omega)⟩ := hinj hfeq
      have hval : (i.val + (d + 1)) % L = (i.val + r) % L := congrArg Fin.val hidx
      have hdiff : d + 1 - r < L := by omega
      have hdvd : L ∣ (i.val + (d + 1)) - (i.val + r) := by
        have h1 := Nat.mod_add_div (i.val + (d + 1)) L
        have h2 := Nat.mod_add_div (i.val + r) L
        rw [hval] at h1
        refine ⟨(i.val + (d + 1)) / L - (i.val + r) / L, ?_⟩
        have hle : (i.val + r) / L ≤ (i.val + (d + 1)) / L := Nat.div_le_div_right (by omega)
        rw [Nat.mul_sub_left_distrib]
        omega
      have hpos : 0 < (i.val + (d + 1)) - (i.val + r) := by omega
      have hleL := Nat.le_of_dvd hpos hdvd
      omega
    let Q : G.Walk (f i) (f j1) := P.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    have hQp : Q.IsPath := append_isPath_of_disj P (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      hPp (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        exact hadj.ne)) fun w hw1 hw2 => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw2
        rcases hw2 with rfl | rfl
        · rfl
        · exact (hnot hw1).elim
    refine ⟨Q, hQp, by simp [Q, hPlen], ?_⟩
    intro w hw
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append P _ ▸ hw) with h1 | h2
    · obtain ⟨r, hr, rfl⟩ := hPsup w h1
      exact ⟨r, by omega, rfl⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at h2
      exact ⟨d + 1, le_refl _, h2⟩

private lemma cycle_two_arcs {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (f : Fin L → V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin L, G.Adj (f t) (f (t + 1)))
    (i j : Fin L) (hij : i ≠ j) :
    let d := (j.val + L - i.val) % L
    1 ≤ d ∧ d < L ∧
    ∃ (P1 P2 : G.Walk (f i) (f j)),
      P1.IsPath ∧ P2.IsPath ∧ P1.length = d ∧ P2.length = L - d ∧
      (∀ w ∈ P1.support, ∃ t : Fin L, w = f t) ∧
      (∀ w ∈ P2.support, ∃ t : Fin L, w = f t) ∧
      (∀ w ∈ P1.support, w ∈ P2.support → w = f i ∨ w = f j) := by
  intro d
  have hd_lt : d < L := Nat.mod_lt _ (by omega)
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hval : i.val = j.val := by
      by_cases hlt : j.val + L - i.val < L
      · have : (j.val + L - i.val) % L = j.val + L - i.val := Nat.mod_eq_of_lt hlt
        omega
      · have hlt2 : j.val + L - i.val < 2 * L := by omega
        have h1 := Nat.mod_add_div (j.val + L - i.val) L
        rw [show (j.val + L - i.val) % L = 0 from hd0] at h1
        have hdiv : (j.val + L - i.val) / L = 1 := by
          have hle1 : 1 ≤ (j.val + L - i.val) / L := Nat.div_pos (by omega) (by omega)
          have hlt2' : (j.val + L - i.val) / L < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        rw [hdiv] at h1
        omega
    exact hij (Fin.ext hval)
  have hfwd_end : (⟨(i.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
    apply Fin.ext
    show (i.val + (j.val + L - i.val) % L) % L = j.val
    have h1 : (i.val + (j.val + L - i.val) % L) % L = (i.val + (j.val + L - i.val)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show i.val + (j.val + L - i.val) = j.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hbwd_end : (⟨(j.val + (L - d)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
    apply Fin.ext
    show (j.val + (L - d)) % L = i.val
    have h2 : (i.val + d) % L = j.val := congrArg Fin.val hfwd_end
    have h3 : (j.val + (L - d)) % L = (i.val + d + (L - d)) % L := by
      rw [← h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h3, show i.val + d + (L - d) = i.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  obtain ⟨P1, hP1p, hP1l, hP1s⟩ := cycle_walk_fwd hL f hinj hstep i d hd_lt
  obtain ⟨P2r, hP2rp, hP2rl, hP2rs⟩ := cycle_walk_fwd hL f hinj hstep j (L - d) (by omega)
  let P1' : G.Walk (f i) (f j) := P1.copy rfl (congrArg f hfwd_end)
  let P2' : G.Walk (f i) (f j) := (P2r.copy rfl (congrArg f hbwd_end)).reverse
  have hP1'p : P1'.IsPath := walk_copy_isPath P1 hP1p rfl (congrArg f hfwd_end)
  have hP2'p : P2'.IsPath := SimpleGraph.Walk.IsPath.reverse (walk_copy_isPath P2r hP2rp rfl (congrArg f hbwd_end))
  have hP1'l : P1'.length = d := by simp [P1', hP1l]
  have hP2'l : P2'.length = L - d := by simp [P2', hP2rl]
  refine ⟨hd_pos, hd_lt, P1', P2', hP1'p, hP2'p, hP1'l, hP2'l, ?_, ?_, ?_⟩
  · intro w hw
    have hw' : w ∈ P1.support := by simpa [P1'] using hw
    obtain ⟨r, _, rfl⟩ := hP1s w hw'
    exact ⟨_, rfl⟩
  · intro w hw
    have hw' : w ∈ P2r.support := by simpa [P2', SimpleGraph.Walk.support_reverse] using hw
    obtain ⟨r, _, rfl⟩ := hP2rs w hw'
    exact ⟨_, rfl⟩
  · intro w hw1 hw2
    have hw1' : w ∈ P1.support := by simpa [P1'] using hw1
    have hw2' : w ∈ P2r.support := by simpa [P2', SimpleGraph.Walk.support_reverse] using hw2
    obtain ⟨r1, hr1, heq1⟩ := hP1s w hw1'
    obtain ⟨r2, hr2, heq2⟩ := hP2rs w hw2'
    have hidx : (⟨(i.val + r1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨(j.val + r2) % L, Nat.mod_lt _ (by omega)⟩ := hinj (heq1.symm.trans heq2)
    have hval : (i.val + r1) % L = (j.val + r2) % L := congrArg Fin.val hidx
    have hj_mod : j.val = (i.val + d) % L := (congrArg Fin.val hfwd_end).symm
    have hval2 : (i.val + r1) % L = (i.val + (d + r2)) % L := by
      rw [hval, hj_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hdvd : L ∣ (i.val + (d + r2)) - (i.val + r1) := by
      have h1 := Nat.mod_add_div (i.val + (d + r2)) L
      have h2 := Nat.mod_add_div (i.val + r1) L
      rw [← hval2] at h1
      refine ⟨(i.val + (d + r2)) / L - (i.val + r1) / L, ?_⟩
      have hle : (i.val + r1) / L ≤ (i.val + (d + r2)) / L := Nat.div_le_div_right (by omega)
      rw [Nat.mul_sub_left_distrib]
      omega
    have hdiff : (i.val + (d + r2)) - (i.val + r1) = d + r2 - r1 := by omega
    rw [hdiff] at hdvd
    have hbound : d + r2 - r1 ≤ L := by omega
    by_cases hzero : d + r2 - r1 = 0
    · have hr1d : r1 = d := by omega
      right; rw [heq1, hr1d, hfwd_end]
    · have hgeL : L ≤ d + r2 - r1 := Nat.le_of_dvd (by omega) hdvd
      have hr10 : r1 = 0 := by omega
      left; rw [heq1, hr10]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]

private lemma exists_cycle_of_min_deg_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Bool) (hbip : ∀ u v, G.Adj u v → col u ≠ col v)
    (E : Finset V) (hEne : E.Nonempty) (hdeg : ∀ x ∈ E, 2 ≤ (E.filter (G.Adj x)).card) :
    ∃ (L : ℕ) (_ : NeZero L) (f : Fin L → V),
      4 ≤ L ∧ L % 2 = 0 ∧ Function.Injective f ∧
      (∀ t : Fin L, f t ∈ E) ∧ (∀ t : Fin L, G.Adj (f t) (f (t + 1))) := by
  let H := G.induce (E : Set V)
  let paths : Finset ℕ := (Finset.range (E.card + 1)).filter fun m =>
    ∃ (u v : {x : V // x ∈ E}) (P : H.Walk u v), P.IsPath ∧ P.length = m
  have hpaths_ne : paths.Nonempty := by
    obtain ⟨x0, hx0⟩ := hEne
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨x0, hx0⟩, ⟨x0, hx0⟩, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image paths id hpaths_ne
  obtain ⟨_, u, v, P, hPp, hPlen⟩ := Finset.mem_filter.mp hm_mem
  have hPmax : ∀ (a b : {x : V // x ∈ E}) (Q : H.Walk a b), Q.IsPath → Q.length ≤ m := by
    intro a b Q hQp
    have hQlt : Q.length < E.card + 1 := by
      have hnd := hQp.support_nodup
      have hcard : Q.support.toFinset.card ≤ Fintype.card {x : V // x ∈ E} := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_support, Fintype.card_coe] at hcard
      omega
    exact hm_max Q.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hQlt, a, b, Q, hQp, rfl⟩)
  -- Every neighbor of `v` in `E` must lie on `P.support`, else we can extend `P`!
  have hNv_sub : ∀ w : {x : V // x ∈ E}, H.Adj v w → w ∈ P.support := by
    intro w hvw
    by_contra hnot
    let P' : H.Walk u w := P.append (SimpleGraph.Walk.cons hvw SimpleGraph.Walk.nil)
    have hP'p : P'.IsPath := append_isPath_of_disj P (SimpleGraph.Walk.cons hvw SimpleGraph.Walk.nil)
      hPp (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hvw.ne])) fun z hz1 hz2 => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz2
        rcases hz2 with rfl | rfl
        · rfl
        · exact (hnot hz1).elim
    have hle := hPmax u w P' hP'p
    simp only [P', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, hPlen] at hle
    omega
  -- Since `v` has >= 2 neighbors in `E`, `P` has length >= 1 and `v` has a neighbor `w ∈ P.support`
  -- at distance >= 2 from `v` along `P` (not the immediate predecessor of `v` on `P`).
  have hdeg_v : 2 ≤ (E.filter (G.Adj v.1)).card := hdeg v.1 v.2
  have hm_pos : 1 ≤ m := by
    have hne : (E.filter (G.Adj v.1)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨hyE, hvy⟩ := Finset.mem_filter.mp hy
    have hmem := hNv_sub ⟨y, hyE⟩ hvy
    cases P with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact (hvy.ne (congrArg Subtype.val hmem).symm).elim
    | cons _ _ => simp at hPlen; omega
  -- Take `P.reverse : H.Walk v u`; since `P.length >= 1`, `P.reverse = cons hvp rest`.
  let Pr : H.Walk v u := P.reverse
  have hPrp : Pr.IsPath := SimpleGraph.Walk.IsPath.reverse hPp
  have hPrlen : Pr.length = m := by simp [Pr, hPlen]
  cases hPr_eq : Pr with
  | nil =>
    rw [hPr_eq] at hPrlen; simp at hPrlen; omega
  | @cons _ prev _ hvp rest =>
    have hnd := hPrp.support_nodup
    rw [hPr_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest_p : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
    have hne_prev : ∃ y ∈ E.filter (G.Adj v.1), y ≠ prev.1 := by
      by_contra hno
      push_neg at hno
      have hsub : E.filter (G.Adj v.1) ⊆ {prev.1} := fun y hy => Finset.mem_singleton.mpr (hno y hy)
      have hle := Finset.card_le_card hsub
      simp at hle
      omega
    obtain ⟨y, hy_mem, hy_ne_prev⟩ := hne_prev
    obtain ⟨hyE, hvy⟩ := Finset.mem_filter.mp hy_mem
    let w : {x : V // x ∈ E} := ⟨y, hyE⟩
    have hw_mem_Pr : w ∈ Pr.support := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact hNv_sub w hvy
    rw [hPr_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hw_mem_Pr
    have hw_ne_v : w ≠ v := fun h => hvy.ne (congrArg Subtype.val h).symm
    have hw_mem_rest : w ∈ rest.support := hw_mem_Pr.resolve_left hw_ne_v
    obtain ⟨Q0, _, hQ0p, _, _, hQ0sub, _, _⟩ := path_split_at rest hrest_p hw_mem_rest
    have hv_not_Q0 : v ∉ Q0.support := fun h => hnd.1 (hQ0sub v h)
    let Q : H.Walk v w := SimpleGraph.Walk.cons hvp Q0
    have hQp : Q.IsPath := SimpleGraph.Walk.IsPath.cons hQ0p hv_not_Q0
    have hw_ne_prev : w ≠ prev := fun h => hy_ne_prev (congrArg Subtype.val h)
    have hQ0_ge1 : 1 ≤ Q0.length := walk_len_ge_one_of_ne Q0 hw_ne_prev.symm
    have hQ_ge2 : 2 ≤ Q.length := by simp [Q]; omega
    have hQ_odd : Q.length % 2 = 1 := by
      have hbipH : ∀ a b : {x : V // x ∈ E}, H.Adj a b → col a.1 ≠ col b.1 := fun a b h => hbip a.1 b.1 h
      have hne_col : col v.1 ≠ col w.1 := hbip v.1 w.1 hvy
      have hpar := (walk_parity hbipH Q).not.mp hne_col
      omega
    let L := Q.length + 1
    have hL4 : 4 ≤ L := by omega
    have hLev : L % 2 = 0 := by omega
    haveI : NeZero L := ⟨by omega⟩
    let f : Fin L → V := fun t => (Q.getVert t.val).1
    have hfinj : Function.Injective f := by
      intro s t hst
      apply Fin.ext
      exact walk_getVert_inj Q hQp (by omega) (by omega) (Subtype.ext hst)
    have hfstep : ∀ t : Fin L, G.Adj (f t) (f (t + 1)) := by
      intro t
      have hnext := fin_val_add_one (by omega : 2 ≤ L) t
      by_cases hlt : t.val + 1 < L
      · have htQ : t.val < Q.length := by omega
        have hnext' : (t + 1 : Fin L).val = t.val + 1 := by rw [hnext, if_pos hlt]
        simp only [f, hnext']
        exact walk_adj_getVert Q t.val htQ
      · have htQ : t.val = Q.length := by omega
        have hnext' : (t + 1 : Fin L).val = 0 := by rw [hnext, if_neg hlt]
        simp only [f, hnext', htQ, walk_getVert_length Q, SimpleGraph.Walk.getVert_zero]
        exact hvy.symm
    exact ⟨L, inferInstance, f, hL4, hLev, hfinj, fun t => (Q.getVert t.val).2, hfstep⟩

/-- Goring's (2000) proof of 2-vertex Menger's theorem by strong induction on `|E(H)|`. -/
private lemma menger2 {V : Type*} [Fintype V] (H : SimpleGraph V) (a1 a2 b1 b2 : V)
    (ha : a1 ≠ a2) (hb : b1 ≠ b2)
    (hno1 : ∀ z : V, ∃ (p q : {w : V // w ≠ z}),
      (p.1 = a1 ∨ p.1 = a2) ∧ (q.1 = b1 ∨ q.1 = b2) ∧ (H.induce {w | w ≠ z}).Reachable p q) :
    (∃ P1 : H.Walk a1 b1, ∃ P2 : H.Walk a2 b2, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) ∨
    (∃ P1 : H.Walk a1 b2, ∃ P2 : H.Walk a2 b1, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph V), H.edgeFinset.card ≤ m →
      ∀ (a1 a2 b1 b2 : V), a1 ≠ a2 → b1 ≠ b2 →
      (∀ z : V, ∃ (p q : {w : V // w ≠ z}),
        (p.1 = a1 ∨ p.1 = a2) ∧ (q.1 = b1 ∨ q.1 = b2) ∧ (H.induce {w | w ≠ z}).Reachable p q) →
      (∃ P1 : H.Walk a1 b1, ∃ P2 : H.Walk a2 b2, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) ∨
      (∃ P1 : H.Walk a1 b2, ∃ P2 : H.Walk a2 b1, P1.IsPath ∧ P2.IsPath ∧ ∀ v ∈ P1.support, v ∉ P2.support) by
    exact hmain H.edgeFinset.card H (le_refl _) a1 a2 b1 b2 ha hb hno1
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H hm a1 a2 b1 b2 ha hb hno1
    have lift_avoid : ∀ (z u v : V) (huz : u ≠ z) (hvz : v ≠ z),
        (H.induce {w | w ≠ z}).Reachable ⟨u, huz⟩ ⟨v, hvz⟩ →
        ∃ P : H.Walk u v, P.IsPath ∧ z ∉ P.support := by
      intro z u v huz hvz ⟨W⟩
      let hom : H.induce {w | w ≠ z} →g H := ⟨Subtype.val, fun h => h⟩
      let P := (W.toPath.1).map hom
      have hPp : P.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact W.toPath.2.support_nodup.map Subtype.val_injective
      have hzP : z ∉ P.support := by
        intro hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨w, _, hwz⟩ := hz; exact w.2 hwz
      exact ⟨P, hPp, hzP⟩
    by_cases h11 : a1 = b1
    · subst h11
      obtain ⟨p, q, hp, hq, hr⟩ := hno1 a1
      have hp2 : p.1 = a2 := hp.resolve_left p.2
      have hq2 : q.1 = b2 := hq.resolve_left q.2
      have hr' : (H.induce {w | w ≠ a1}).Reachable ⟨a2, ha.symm⟩ ⟨b2, hb.symm⟩ := by
        have h1 : p = ⟨a2, ha.symm⟩ := Subtype.ext hp2
        have h2 : q = ⟨b2, hb.symm⟩ := Subtype.ext hq2
        rwa [← h1, ← h2]
      obtain ⟨P2, hP2p, hP2a⟩ := lift_avoid a1 a2 b2 ha.symm hb.symm hr'
      left; refine ⟨SimpleGraph.Walk.nil, P2, SimpleGraph.Walk.IsPath.nil, hP2p, fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rwa [hv]
    by_cases h12 : a1 = b2
    · subst h12
      obtain ⟨p, q, hp, hq, hr⟩ := hno1 a1
      have hp2 : p.1 = a2 := hp.resolve_left p.2
      have hq1 : q.1 = b1 := hq.resolve_right q.2
      have hr' : (H.induce {w | w ≠ a1}).Reachable ⟨a2, ha.symm⟩ ⟨b1, hb⟩ := by
        have h1 : p = ⟨a2, ha.symm⟩ := Subtype.ext hp2
        have h2 : q = ⟨b1, hb⟩ := Subtype.ext hq1
        rwa [← h1, ← h2]
      obtain ⟨P2, hP2p, hP2a⟩ := lift_avoid a1 a2 b1 ha.symm hb hr'
      right; refine ⟨SimpleGraph.Walk.nil, P2, SimpleGraph.Walk.IsPath.nil, hP2p, fun v hv => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rwa [hv]
    by_cases h21 : a2 = b1
    · subst h21
      obtain ⟨p, q, hp, hq, hr⟩ := hno1 a2
      have hp1 : p.1 = a1 := hp.resolve_right p.2
      have hq2 : q.1 = b2 := hq.resolve_left q.2
      have hr' : (H.induce {w | w ≠ a2}).Reachable ⟨a1, ha⟩ ⟨b2, hb.symm⟩ := by
        have h1 : p = ⟨a1, ha⟩ := Subtype.ext hp1
        have h2 : q = ⟨b2, hb.symm⟩ := Subtype.ext hq2
        rwa [← h1, ← h2]
      obtain ⟨P1, hP1p, hP1a⟩ := lift_avoid a2 a1 b2 ha hb.symm hr'
      right; refine ⟨P1, SimpleGraph.Walk.nil, hP1p, SimpleGraph.Walk.IsPath.nil, fun v hv h2 => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      exact hP1a (h2 ▸ hv)
    by_cases h22 : a2 = b2
    · subst h22
      obtain ⟨p, q, hp, hq, hr⟩ := hno1 a2
      have hp1 : p.1 = a1 := hp.resolve_right p.2
      have hq1 : q.1 = b1 := hq.resolve_right q.2
      have hr' : (H.induce {w | w ≠ a2}).Reachable ⟨a1, ha⟩ ⟨b1, hb⟩ := by
        have h1 : p = ⟨a1, ha⟩ := Subtype.ext hp1
        have h2 : q = ⟨b1, hb⟩ := Subtype.ext hq1
        rwa [← h1, ← h2]
      obtain ⟨P1, hP1p, hP1a⟩ := lift_avoid a2 a1 b1 ha hb hr'
      left; refine ⟨P1, SimpleGraph.Walk.nil, hP1p, SimpleGraph.Walk.IsPath.nil, fun v hv h2 => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      exact hP1a (h2 ▸ hv)
    have hedge_ex : H.edgeFinset.Nonempty := by
      obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := hno1 a2
      have hp1 : p.1 = a1 := hp.resolve_right p.2
      have hne : p ≠ q := fun h => by
        have heq : p.1 = q.1 := congrArg Subtype.val h
        rcases hq with h1 | h2
        · exact h11 (hp1.symm.trans (heq.trans h1))
        · exact h12 (hp1.symm.trans (heq.trans h2))
      cases W with
      | nil => exact (hne rfl).elim
      | @cons _ p2 _ hadj _ => exact ⟨s(p.1, p2.1), SimpleGraph.mem_edgeFinset.mpr hadj⟩
    obtain ⟨e, heH⟩ := hedge_ex
    induction e using Sym2.ind with
    | _ u0 v0 =>
      have huv0 : H.Adj u0 v0 := SimpleGraph.mem_edgeFinset.mp heH
      let He : SimpleGraph V := H \ SimpleGraph.fromEdgeSet {s(u0, v0)}
      have hHe_lt : He.edgeFinset.card < H.edgeFinset.card := by
        refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
        · rw [SimpleGraph.mem_edgeFinset] at hs ⊢
          exact SimpleGraph.edgeSet_mono sdiff_le hs
        · have hmem := hsub heH
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
          exact hmem.2 (by simp [SimpleGraph.fromEdgeSet_adj, huv0.ne])
      by_cases hHe_ok : ∀ z : V, ∃ (p q : {w : V // w ≠ z}),
          (p.1 = a1 ∨ p.1 = a2) ∧ (q.1 = b1 ∨ q.1 = b2) ∧ (He.induce {w | w ≠ z}).Reachable p q
      · let hom : He →g H := ⟨id, fun h => h.1⟩
        rcases ih He.edgeFinset.card (by omega) He (le_of_eq (congrArg Finset.card (by ext e; simp))) a1 a2 b1 b2 ha hb hHe_ok with
          ⟨P1, P2, hP1, hP2, hdj⟩ | ⟨P1, P2, hP1, hP2, hdj⟩
        · left; refine ⟨P1.map hom, P2.map hom, ?_, ?_, fun v hv1 hv2 => ?_⟩
          · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP1.support_nodup.map Function.injective_id
          · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP2.support_nodup.map Function.injective_id
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hv1 hv2
            obtain ⟨w1, hw1, rfl⟩ := hv1; obtain ⟨w2, hw2, heq⟩ := hv2
            exact hdj w1 hw1 ((show w2 = w1 from heq) ▸ hw2)
        · right; refine ⟨P1.map hom, P2.map hom, ?_, ?_, fun v hv1 hv2 => ?_⟩
          · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP1.support_nodup.map Function.injective_id
          · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hP2.support_nodup.map Function.injective_id
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hv1 hv2
            obtain ⟨w1, hw1, rfl⟩ := hv1; obtain ⟨w2, hw2, heq⟩ := hv2
            exact hdj w1 hw1 ((show w2 = w1 from heq) ▸ hw2)
      · push_neg at hHe_ok
        obtain ⟨z, hz_sep⟩ := hHe_ok
        let A_side : Finset V := Finset.univ.filter fun w => ∃ hwz : w ≠ z,
          ∃ p : {x : V // x ≠ z}, (p.1 = a1 ∨ p.1 = a2) ∧ (He.induce {x | x ≠ z}).Reachable p ⟨w, hwz⟩
        have hzA : z ∉ A_side := fun h => by
          obtain ⟨_, hwz, _⟩ := Finset.mem_filter.mp h; exact hwz rfl
        have ha1_in : a1 ≠ z → a1 ∈ A_side := fun h =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ⟨a1, h⟩, Or.inl rfl, SimpleGraph.Reachable.refl _⟩
        have ha2_in : a2 ≠ z → a2 ∈ A_side := fun h =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ⟨a2, h⟩, Or.inr rfl, SimpleGraph.Reachable.refl _⟩
        have hb1_out : b1 ∉ A_side := fun h => by
          obtain ⟨_, hwz, p, hp, hr⟩ := Finset.mem_filter.mp h
          exact hz_sep p ⟨b1, hwz⟩ hp (Or.inl rfl) hr
        have hb2_out : b2 ∉ A_side := fun h => by
          obtain ⟨_, hwz, p, hp, hr⟩ := Finset.mem_filter.mp h
          exact hz_sep p ⟨b2, hwz⟩ hp (Or.inr rfl) hr
        have hHe_closed : ∀ p q : V, p ∈ A_side → q ≠ z → He.Adj p q → q ∈ A_side := by
          intro p q hp hqz hpq
          obtain ⟨_, hpz, r, hr, hpr⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz, r, hr,
            hpr.trans (SimpleGraph.Adj.reachable (show (He.induce {x | x ≠ z}).Adj ⟨p, hpz⟩ ⟨q, hqz⟩ from hpq))⟩
        have he_cross : (u0 ∈ A_side ∧ v0 ∉ A_side ∧ v0 ≠ z) ∨ (v0 ∈ A_side ∧ u0 ∉ A_side ∧ u0 ≠ z) := by
          by_contra hnc
          obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := hno1 z
          have hwalk : ∀ {p1 p2 : {x : V // x ≠ z}} (P : (H.induce {x | x ≠ z}).Walk p1 p2),
              p1.1 ∈ A_side → p2.1 ∈ A_side := by
            intro p1 p2 P
            induction P with
            | nil => exact id
            | @cons x1 x2 _ h12 _ ih =>
              intro hx1; apply ih
              by_cases hHe12 : He.Adj x1.1 x2.1
              · exact hHe_closed x1.1 x2.1 hx1 x2.2 hHe12
              · have hEq : (x1.1 = u0 ∧ x2.1 = v0) ∨ (x1.1 = v0 ∧ x2.1 = u0) := by
                  have : (SimpleGraph.fromEdgeSet {s(u0, v0)}).Adj x1.1 x2.1 := by
                    by_contra hnot; exact hHe12 ⟨h12, hnot⟩
                  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this
                  exact this.1
                by_contra hx2
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnc (Or.inl ⟨hx1, hx2, x2.2⟩)
                · exact hnc (Or.inr ⟨hx1, hx2, x2.2⟩)
          have hpA : p.1 ∈ A_side := by rcases hp with h | h <;> rw [h] <;> [exact ha1_in (h ▸ p.2); exact ha2_in (h ▸ p.2)]
          have hqA := hwalk W hpA
          rcases hq with h | h
          · exact hb1_out (h ▸ hqA)
          · exact hb2_out (h ▸ hqA)
        obtain ⟨u, v, huA, hvA, hvz, huv⟩ : ∃ u v : V, u ∈ A_side ∧ v ∉ A_side ∧ v ≠ z ∧ H.Adj u v := by
          rcases he_cross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact ⟨u0, v0, h1, h2, h3, huv0⟩
          · exact ⟨v0, u0, h1, h2, h3, huv0.symm⟩
        have huz : u ≠ z := fun h => hzA (h ▸ huA)
        have hcross_only : ∀ p q : V, p ∈ A_side → q ∉ A_side → q ≠ z → H.Adj p q → p = u ∧ q = v := by
          intro p q hp hq hqz hpq
          by_cases hHe_pq : He.Adj p q
          · exact (hq (hHe_closed p q hp hqz hHe_pq)).elim
          · have hEq : (p = u0 ∧ q = v0) ∨ (p = v0 ∧ q = u0) := by
              have : (SimpleGraph.fromEdgeSet {s(u0, v0)}).Adj p q := by
                by_contra hnot; exact hHe_pq ⟨hpq, hnot⟩
              simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this
              exact this.1
            rcases he_cross with ⟨hu0A, hv0A, _⟩ | ⟨hv0A, hu0A, _⟩
            · have huv_eq : u = u0 ∧ v = v0 := by
                by_cases hHe_uv : He.Adj u v
                · exact (hvA (hHe_closed u v huA hvz hHe_uv)).elim
                · have h2 : (u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0) := by
                    have : (SimpleGraph.fromEdgeSet {s(u0, v0)}).Adj u v := by
                      by_contra hnot; exact hHe_uv ⟨huv, hnot⟩
                    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this; exact this.1
                  rcases h2 with h | ⟨rfl, _⟩
                  · exact h
                  · exact (hv0A huA).elim
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨huv_eq.1.symm, huv_eq.2.symm⟩
              · exact (hv0A hp).elim
            · have huv_eq : u = v0 ∧ v = u0 := by
                by_cases hHe_uv : He.Adj u v
                · exact (hvA (hHe_closed u v huA hvz hHe_uv)).elim
                · have h2 : (u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0) := by
                    have : (SimpleGraph.fromEdgeSet {s(u0, v0)}).Adj u v := by
                      by_contra hnot; exact hHe_uv ⟨huv, hnot⟩
                    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at this; exact this.1
                  rcases h2 with ⟨rfl, _⟩ | h
                  · exact (hu0A huA).elim
                  · exact h
              rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hu0A hp).elim
              · exact ⟨huv_eq.1.symm, huv_eq.2.symm⟩
        let HL : SimpleGraph V :=
          { Adj := fun p q => H.Adj p q ∧ (p ∈ A_side ∨ p = z) ∧ (q ∈ A_side ∨ q = z)
            symm := ⟨fun _ _ ⟨h, hp, hq⟩ => ⟨h.symm, hq, hp⟩⟩
            loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
        let HR : SimpleGraph V :=
          { Adj := fun p q => H.Adj p q ∧ p ∉ A_side ∧ q ∉ A_side
            symm := ⟨fun _ _ ⟨h, hp, hq⟩ => ⟨h.symm, hq, hp⟩⟩
            loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
        have hHL_lt : HL.edgeFinset.card < H.edgeFinset.card := by
          refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
          · rw [SimpleGraph.mem_edgeFinset] at hs ⊢
            exact SimpleGraph.edgeSet_mono (show HL ≤ H from fun _ _ h => h.1) hs
          · have hmem := hsub (SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ H.edgeSet from huv))
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
            rcases hmem.2.2 with h | h
            · exact hvA h
            · exact hvz h
        have hHR_lt : HR.edgeFinset.card < H.edgeFinset.card := by
          refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
          · rw [SimpleGraph.mem_edgeFinset] at hs ⊢
            exact SimpleGraph.edgeSet_mono (show HR ≤ H from fun _ _ h => h.1) hs
          · have hmem := hsub (SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ H.edgeSet from huv))
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
            exact hmem.2.1 huA
        have hHL_ok : ∀ w : V, ∃ (p q : {x : V // x ≠ w}),
            (p.1 = a1 ∨ p.1 = a2) ∧ (q.1 = u ∨ q.1 = z) ∧ (HL.induce {x | x ≠ w}).Reachable p q := by
          intro w
          obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := hno1 w
          have hpAz : p.1 ∈ A_side ∨ p.1 = z := by
            by_cases hpz : p.1 = z
            · exact Or.inr hpz
            · left; rcases hp with h | h <;> rw [h] <;> [exact ha1_in (h ▸ hpz); exact ha2_in (h ▸ hpz)]
          have hqOut : q.1 ∉ A_side := by rcases hq with h | h <;> rw [h] <;> [exact hb1_out; exact hb2_out]
          have hpref : ∀ {x1 x2 : {x : V // x ≠ w}} (P : (H.induce {x | x ≠ w}).Walk x1 x2),
              (x1.1 ∈ A_side ∨ x1.1 = z) → x2.1 ∉ A_side →
              ∃ t : {x : V // x ≠ w}, (t.1 = u ∨ t.1 = z) ∧ (HL.induce {x | x ≠ w}).Reachable x1 t := by
            intro x1 x2 P
            induction P with
            | @nil y =>
              intro hy1 hy2
              rcases hy1 with h | h
              · exact (hy2 h).elim
              · exact ⟨y, Or.inr h, SimpleGraph.Reachable.refl _⟩
            | @cons y1 y2 _ h12 _ ih =>
              intro hy1 hq'
              rcases hy1 with hy1A | hy1z
              · by_cases hy2A : y2.1 ∈ A_side ∨ y2.1 = z
                · obtain ⟨t, ht, hrt⟩ := ih hy2A hq'
                  exact ⟨t, ht, (SimpleGraph.Adj.reachable (show (HL.induce {x | x ≠ w}).Adj y1 y2 from ⟨h12, Or.inl hy1A, hy2A⟩)).trans hrt⟩
                · push_neg at hy2A
                  have hEq := hcross_only y1.1 y2.1 hy1A hy2A.1 hy2A.2 h12
                  exact ⟨y1, Or.inl hEq.1, SimpleGraph.Reachable.refl _⟩
              · exact ⟨y1, Or.inr hy1z, SimpleGraph.Reachable.refl _⟩
          obtain ⟨t, ht, hrt⟩ := hpref W hpAz hqOut
          exact ⟨p, t, hp, ht, hrt⟩
        have hHR_ok : ∀ w : V, ∃ (p q : {x : V // x ≠ w}),
            (p.1 = v ∨ p.1 = z) ∧ (q.1 = b1 ∨ q.1 = b2) ∧ (HR.induce {x | x ≠ w}).Reachable p q := by
          intro w
          obtain ⟨p, q, hp, hq, ⟨W⟩⟩ := hno1 w
          have hpAz : p.1 ∈ A_side ∨ p.1 = z := by
            by_cases hpz : p.1 = z
            · exact Or.inr hpz
            · left; rcases hp with h | h <;> rw [h] <;> [exact ha1_in (h ▸ hpz); exact ha2_in (h ▸ hpz)]
          have hqOut : q.1 ∉ A_side := by rcases hq with h | h <;> rw [h] <;> [exact hb1_out; exact hb2_out]
          have hrev_hit : ∀ {x1 x2 : {x : V // x ≠ w}} (P : (H.induce {x | x ≠ w}).Walk x1 x2),
              x1.1 ∉ A_side → (x2.1 ∈ A_side ∨ x2.1 = z) →
              ∃ t : {x : V // x ≠ w}, (t.1 = v ∨ t.1 = z) ∧ (HR.induce {x | x ≠ w}).Reachable x1 t := by
            intro x1 x2 P
            induction P with
            | @nil y =>
              intro hy1 hy2
              rcases hy2 with h | h
              · exact (hy1 h).elim
              · exact ⟨y, Or.inr h, SimpleGraph.Reachable.refl _⟩
            | @cons y1 y2 _ h12 _ ih =>
              intro hy1 hy3
              by_cases hy1z : y1.1 = z
              · exact ⟨y1, Or.inr hy1z, SimpleGraph.Reachable.refl _⟩
              · by_cases hy2A : y2.1 ∈ A_side
                · have hEq := hcross_only y2.1 y1.1 hy2A hy1 hy1z h12.symm
                  exact ⟨y1, Or.inl hEq.2, SimpleGraph.Reachable.refl _⟩
                · obtain ⟨t, ht, hrt⟩ := ih hy2A hy3
                  exact ⟨t, ht, (SimpleGraph.Adj.reachable (show (HR.induce {x | x ≠ w}).Adj y1 y2 from ⟨h12, hy1, hy2A⟩)).trans hrt⟩
          obtain ⟨t, ht, hrt⟩ := hrev_hit W.reverse hqOut hpAz
          exact ⟨t, q, ht, hq, hrt.symm⟩
        have hL := ih HL.edgeFinset.card (by omega) HL (le_of_eq (congrArg Finset.card (by ext e; simp))) a1 a2 u z ha huz hHL_ok
        have hR := ih HR.edgeFinset.card (by omega) HR (le_of_eq (congrArg Finset.card (by ext e; simp))) v z b1 b2 hvz hb hHR_ok
        have hHL_sup : ∀ {p q : V} (P : HL.Walk p q), (p ∈ A_side ∨ p = z) → ∀ w ∈ P.support, w ∈ A_side ∨ w = z := by
          intro p q P hp
          induction P with
          | nil => intro w hw; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; rwa [hw]
          | @cons x1 x2 _ h12 _ ih =>
            intro w hw; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hwr
            · exact h12.2.1
            · exact ih h12.2.2 w hwr
        have hHR_sup : ∀ {p q : V} (P : HR.Walk p q), p ∉ A_side → ∀ w ∈ P.support, w ∉ A_side := by
          intro p q P hp
          induction P with
          | nil => intro w hw; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw; rwa [hw]
          | @cons x1 x2 _ h12 _ ih =>
            intro w hw; rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
            rcases hw with rfl | hwr
            · exact h12.2.1
            · exact ih h12.2.2 w hwr
        let homL : HL →g H := ⟨id, fun h => h.1⟩
        let homR : HR →g H := ⟨id, fun h => h.1⟩
        have glue : ∀ {x1 x2 y1 y2 : V}
            (PLu : HL.Walk x1 u) (PLz : HL.Walk x2 z) (PRv : HR.Walk v y1) (PRz : HR.Walk z y2),
            PLu.IsPath → PLz.IsPath → PRv.IsPath → PRz.IsPath →
            (∀ w ∈ PLu.support, w ∉ PLz.support) → (∀ w ∈ PRv.support, w ∉ PRz.support) →
            (x1 ∈ A_side ∨ x1 = z) → (x2 ∈ A_side ∨ x2 = z) →
            ∃ Q1 : H.Walk x1 y1, ∃ Q2 : H.Walk x2 y2, Q1.IsPath ∧ Q2.IsPath ∧ ∀ w ∈ Q1.support, w ∉ Q2.support := by
          intro x1 x2 y1 y2 PLu PLz PRv PRz hLu hLz hRv hRz hdjL hdjR hx1 hx2
          have hz_not_Lu : z ∉ PLu.support := fun hz => hdjL z hz (SimpleGraph.Walk.end_mem_support PLz)
          have hz_not_Rv : z ∉ PRv.support := fun hz => hdjR z hz (SimpleGraph.Walk.start_mem_support PRz)
          have hLu_A : ∀ w ∈ PLu.support, w ∈ A_side := fun w hw =>
            (hHL_sup PLu hx1 w hw).resolve_right (fun h => hz_not_Lu (h ▸ hw))
          have hRv_out : ∀ w ∈ PRv.support, w ∉ A_side := hHR_sup PRv hvA
          have hRz_out : ∀ w ∈ PRz.support, w ∉ A_side := hHR_sup PRz hzA
          let Pu : H.Walk x1 u := PLu.map homL
          let PzL : H.Walk x2 z := PLz.map homL
          let Pv : H.Walk v y1 := PRv.map homR
          let PzR : H.Walk z y2 := PRz.map homR
          have hPu_p : Pu.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hLu.support_nodup.map Function.injective_id
          have hPzL_p : PzL.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hLz.support_nodup.map Function.injective_id
          have hPv_p : Pv.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hRv.support_nodup.map Function.injective_id
          have hPzR_p : PzR.IsPath := by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hRz.support_nodup.map Function.injective_id
          have hPu_sup : Pu.support = PLu.support := by simp [Pu, homL]
          have hPzL_sup : PzL.support = PLz.support := by simp [PzL, homL]
          have hPv_sup : Pv.support = PRv.support := by simp [Pv, homR]
          have hPzR_sup : PzR.support = PRz.support := by simp [PzR, homR]
          let Euv : H.Walk u y1 := SimpleGraph.Walk.cons huv Pv
          have hu_not_Pv : u ∉ Pv.support := fun h => hRv_out u (hPv_sup ▸ h) huA
          have hEuv_p : Euv.IsPath := SimpleGraph.Walk.IsPath.cons hPv_p hu_not_Pv
          have hQ1_p : (Pu.append Euv).IsPath := append_isPath_of_disj Pu Euv hPu_p hEuv_p fun w hw1 hw2 => by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw2
            rcases hw2 with rfl | hwv
            · rfl
            · exact (hRv_out w (hPv_sup ▸ hwv) (hLu_A w (hPu_sup ▸ hw1))).elim
          have hQ2_p : (PzL.append PzR).IsPath := append_isPath_of_disj PzL PzR hPzL_p hPzR_p fun w hw1 hw2 => by
            rcases hHL_sup PLz hx2 w (hPzL_sup ▸ hw1) with hA | hz
            · exact (hRz_out w (hPzR_sup ▸ hw2) hA).elim
            · exact hz
          refine ⟨Pu.append Euv, PzL.append PzR, hQ1_p, hQ2_p, fun w hw1 hw2 => ?_⟩
          rcases List.mem_append.mp (SimpleGraph.Walk.support_append Pu Euv ▸ hw1) with h1 | h1
          · rcases List.mem_append.mp (SimpleGraph.Walk.support_append PzL PzR ▸ hw2) with h2 | h2
            · exact hdjL w (hPu_sup ▸ h1) (hPzL_sup ▸ h2)
            · exact hRz_out w (hPzR_sup ▸ List.mem_of_mem_tail h2) (hLu_A w (hPu_sup ▸ h1))
          · have hwv : w ∈ Pv.support := by
              have htail : Euv.support.tail = Pv.support := by simp [Euv]
              rwa [htail] at h1
            rcases List.mem_append.mp (SimpleGraph.Walk.support_append PzL PzR ▸ hw2) with h2 | h2
            · rcases hHL_sup PLz hx2 w (hPzL_sup ▸ h2) with hA | hz
              · exact hRv_out w (hPv_sup ▸ hwv) hA
              · exact hz_not_Rv (hz ▸ (hPv_sup ▸ hwv))
            · exact hdjR w (hPv_sup ▸ hwv) (hPzR_sup ▸ List.mem_of_mem_tail h2)
        have ha1Az : a1 ∈ A_side ∨ a1 = z := by
          by_cases h : a1 = z
          · exact Or.inr h
          · exact Or.inl (ha1_in h)
        have ha2Az : a2 ∈ A_side ∨ a2 = z := by
          by_cases h : a2 = z
          · exact Or.inr h
          · exact Or.inl (ha2_in h)
        rcases hL with ⟨PL1, PL2, h1, h2, hdL⟩ | ⟨PL1, PL2, h1, h2, hdL⟩ <;>
          rcases hR with ⟨PR1, PR2, h3, h4, hdR⟩ | ⟨PR1, PR2, h3, h4, hdR⟩
        · left; exact glue PL1 PL2 PR1 PR2 h1 h2 h3 h4 hdL hdR ha1Az ha2Az
        · right; exact glue PL1 PL2 PR1 PR2 h1 h2 h3 h4 hdL hdR ha1Az ha2Az
        · right
          obtain ⟨Q1, Q2, hQ1, hQ2, hdj⟩ := glue PL2 PL1 PR1 PR2 h2 h1 h3 h4 (fun w hw1 hw2 => hdL w hw2 hw1) hdR ha2Az ha1Az
          exact ⟨Q2, Q1, hQ2, hQ1, fun w hw1 hw2 => hdj w hw2 hw1⟩
        · left
          obtain ⟨Q1, Q2, hQ1, hQ2, hdj⟩ := glue PL2 PL1 PR1 PR2 h2 h1 h3 h4 (fun w hw1 hw2 => hdL w hw2 hw1) hdR ha2Az ha1Az
          exact ⟨Q2, Q1, hQ2, hQ1, fun w hw1 hw2 => hdj w hw2 hw1⟩

/-- Set-to-set 2-vertex Menger: two vertex-disjoint simple paths between `A` and `B`,
each meeting `A` only at its start and `B` only at its end. -/
private lemma menger2_sets {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (A B : Finset V) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hno1 : ∀ z : V, ∃ (p q : {w : V // w ≠ z}),
      p.1 ∈ A ∧ q.1 ∈ B ∧ (H.induce {w | w ≠ z}).Reachable p q) :
    ∃ (a1 a2 b1 b2 : V) (P1 : H.Walk a1 b1) (P2 : H.Walk a2 b2),
      a1 ∈ A ∧ a2 ∈ A ∧ a1 ≠ a2 ∧ b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧
      P1.IsPath ∧ P2.IsPath ∧
      (∀ w ∈ P1.support, w ∉ P2.support) ∧
      (∀ w ∈ P1.support, w ∈ A → w = a1) ∧ (∀ w ∈ P1.support, w ∈ B → w = b1) ∧
      (∀ w ∈ P2.support, w ∈ A → w = a2) ∧ (∀ w ∈ P2.support, w ∈ B → w = b2) := by
  let s1 : V ⊕ Fin 4 := Sum.inr 0
  let s2 : V ⊕ Fin 4 := Sum.inr 1
  let t1 : V ⊕ Fin 4 := Sum.inr 2
  let t2 : V ⊕ Fin 4 := Sum.inr 3
  let H' : SimpleGraph (V ⊕ Fin 4) :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl u, Sum.inl v => H.Adj u v
        | Sum.inr i, Sum.inl v => ((i = 0 ∨ i = 1) ∧ v ∈ A) ∨ ((i = 2 ∨ i = 3) ∧ v ∈ B)
        | Sum.inl u, Sum.inr j => ((j = 0 ∨ j = 1) ∧ u ∈ A) ∨ ((j = 2 ∨ j = 3) ∧ u ∈ B)
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨fun x y h => by
        cases x <;> cases y
        · exact h.symm
        · exact h
        · exact h
        · exact h.elim⟩
      loopless := ⟨fun x h => by
        cases x
        · exact H.loopless.irrefl _ h
        · exact h.elim⟩ }
  have hno1' : ∀ z : V ⊕ Fin 4, ∃ (p q : {w : V ⊕ Fin 4 // w ≠ z}),
      (p.1 = s1 ∨ p.1 = s2) ∧ (q.1 = t1 ∨ q.1 = t2) ∧ (H'.induce {w | w ≠ z}).Reachable p q := by
    intro z
    cases z with
    | inl z0 =>
      obtain ⟨p, q, hpA, hqB, ⟨W⟩⟩ := hno1 z0
      let hom : H.induce {w | w ≠ z0} →g H'.induce {w | w ≠ Sum.inl z0} :=
        ⟨fun x => ⟨Sum.inl x.1, fun h => x.2 (Sum.inl.inj h)⟩, fun h => h⟩
      let s1' : {w : V ⊕ Fin 4 // w ≠ Sum.inl z0} := ⟨s1, by simp [s1]⟩
      let t1' : {w : V ⊕ Fin 4 // w ≠ Sum.inl z0} := ⟨t1, by simp [t1]⟩
      have hs1p : (H'.induce {w | w ≠ Sum.inl z0}).Adj s1' (hom p) := Or.inl ⟨Or.inl rfl, hpA⟩
      have hqt1 : (H'.induce {w | w ≠ Sum.inl z0}).Adj (hom q) t1' := Or.inr ⟨Or.inl rfl, hqB⟩
      exact ⟨s1', t1', Or.inl rfl, Or.inl rfl,
        (SimpleGraph.Adj.reachable hs1p).trans ((W.map hom).reachable.trans (SimpleGraph.Adj.reachable hqt1))⟩
    | inr k =>
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨p, q, hpA, hqB, ⟨W⟩⟩ := hno1 a0
      let hom : H.induce {w | w ≠ a0} →g H'.induce {w | w ≠ Sum.inr k} :=
        ⟨fun x => ⟨Sum.inl x.1, by simp⟩, fun h => h⟩
      have hs : ∃ s : {w : V ⊕ Fin 4 // w ≠ Sum.inr k}, (s.1 = s1 ∨ s.1 = s2) ∧
          (H'.induce {w | w ≠ Sum.inr k}).Adj s (hom p) := by
        by_cases hk0 : k = 0
        · exact ⟨⟨s2, by simp [s2, hk0]⟩, Or.inr rfl, Or.inl ⟨Or.inr rfl, hpA⟩⟩
        · exact ⟨⟨s1, by simp [s1, Ne.symm hk0]⟩, Or.inl rfl, Or.inl ⟨Or.inl rfl, hpA⟩⟩
      have ht : ∃ t : {w : V ⊕ Fin 4 // w ≠ Sum.inr k}, (t.1 = t1 ∨ t.1 = t2) ∧
          (H'.induce {w | w ≠ Sum.inr k}).Adj (hom q) t := by
        by_cases hk2 : k = 2
        · exact ⟨⟨t2, by simp [t2, hk2]⟩, Or.inr rfl, Or.inr ⟨Or.inr rfl, hqB⟩⟩
        · exact ⟨⟨t1, by simp [t1, Ne.symm hk2]⟩, Or.inl rfl, Or.inr ⟨Or.inl rfl, hqB⟩⟩
      obtain ⟨s, hs12, hsadj⟩ := hs
      obtain ⟨t, ht12, htadj⟩ := ht
      exact ⟨s, t, hs12, ht12,
        (SimpleGraph.Adj.reachable hsadj).trans ((W.map hom).reachable.trans (SimpleGraph.Adj.reachable htadj))⟩
  have extract : ∀ {i j : Fin 4} (P : H'.Walk (Sum.inr i) (Sum.inr j)),
      P.IsPath → (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      (∀ k : Fin 4, k ≠ i → k ≠ j → Sum.inr k ∉ P.support) →
      ∃ (a b : V) (Q : H.Walk a b), a ∈ A ∧ b ∈ B ∧ Q.IsPath ∧
        (∀ w ∈ Q.support, Sum.inl w ∈ P.support) := by
    intro i j P hPp hi hj hno_inr
    cases P with
    | nil => rcases hi with rfl | rfl <;> rcases hj with h | h <;> simp at h
    | @cons _ x1 _ h1 rest =>
      cases x1 with
      | inr _ => exact h1.elim
      | inl a =>
        have haA : a ∈ A := by
          rcases h1 with ⟨_, hA'⟩ | ⟨h23, _⟩
          · exact hA'
          · rcases hi with rfl | rfl <;> rcases h23 with h | h <;> simp at h
        have hnd := hPp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        have hrest_p : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
        have hrest_no_i : Sum.inr i ∉ rest.support := hnd.1
        -- Peel the last step from `rest.reverse`!
        let rr := rest.reverse
        have hrrp : rr.IsPath := SimpleGraph.Walk.IsPath.reverse hrest_p
        cases hrr_eq : rr with
        | @cons _ x2 _ h2 midr =>
          cases x2 with
          | inr _ => exact h2.elim
          | inl b =>
            have hbB : b ∈ B := by
              rcases h2 with ⟨h01, _⟩ | ⟨_, hB'⟩
              · rcases hj with rfl | rfl <;> rcases h01 with h | h <;> simp at h
              · exact hB'
            have hnd2 := hrrp.support_nodup
            rw [hrr_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
            have hmidr_p : midr.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd2.2
            have hmid_all_inl : ∀ w ∈ midr.support, ∃ v : V, w = Sum.inl v := by
              intro w hw
              cases w with
              | inl v => exact ⟨v, rfl⟩
              | inr k =>
                exfalso
                have hw_rr : Sum.inr k ∈ rr.support := by
                  rw [hrr_eq, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw
                have hw_rest : Sum.inr k ∈ rest.support := by
                  simpa [rr, SimpleGraph.Walk.support_reverse] using hw_rr
                have hki : k ≠ i := fun h => hrest_no_i (h ▸ hw_rest)
                have hkj : k ≠ j := fun h => hnd2.1 (h ▸ hw)
                exact hno_inr k hki hkj (List.mem_cons_of_mem _ hw_rest)
            -- Lift `midr` (whose vertices are all `Sum.inl`) to a walk in `H`!
            have hlift : ∀ {x y : V ⊕ Fin 4} (W : H'.Walk x y) (u1 u2 : V),
                x = Sum.inl u1 → y = Sum.inl u2 →
                W.IsPath → (∀ w ∈ W.support, ∃ v : V, w = Sum.inl v) →
                ∃ Q : H.Walk u1 u2, Q.IsPath ∧ ∀ v ∈ Q.support, Sum.inl v ∈ W.support := by
              intro x y W
              induction W with
              | @nil x0 =>
                intro u1 u2 hx hy _ _
                have heq : u1 = u2 := Sum.inl.inj (hx.symm.trans hy)
                subst heq
                refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_⟩
                intro v hv
                simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
                rw [hv, ← hx]; exact SimpleGraph.Walk.start_mem_support _
              | @cons x0 y0 z0 hxy Wrest ih =>
                intro u1 u2 hx hy hWp hWall
                subst hx
                cases y0 with
                | inr k =>
                  obtain ⟨_, h⟩ := hWall (Sum.inr k) (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
                  cases h
                | inl u' =>
                  have hndW := hWp.support_nodup
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hndW
                  have hWrest_p : Wrest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hndW.2
                  obtain ⟨Q, hQp, hQsub⟩ := ih u' u2 rfl hy hWrest_p fun w hw => hWall w (List.mem_cons_of_mem _ hw)
                  have hu1_not : u1 ∉ Q.support := fun h => hndW.1 (hQsub u1 h)
                  refine ⟨SimpleGraph.Walk.cons hxy Q, SimpleGraph.Walk.IsPath.cons hQp hu1_not, ?_⟩
                  intro v hv
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
                  rcases hv with rfl | hvr
                  · exact Or.inl rfl
                  · exact Or.inr (hQsub v hvr)
            obtain ⟨Qr, hQrp, hQrsub⟩ := hlift midr b a rfl rfl hmidr_p hmid_all_inl
            refine ⟨a, b, Qr.reverse, haA, hbB, SimpleGraph.Walk.IsPath.reverse hQrp, ?_⟩
            intro w hw
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
            have h1' : Sum.inl w ∈ rr.support := by
              rw [hrr_eq, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (hQrsub w hw)
            have h2' : Sum.inl w ∈ rest.support := by
              simpa [rr, SimpleGraph.Walk.support_reverse] using h1'
            exact List.mem_cons_of_mem _ h2'
  have finish : ∀ {i1 i2 j1 j2 : Fin 4}
      (P1 : H'.Walk (Sum.inr i1) (Sum.inr j1)) (P2 : H'.Walk (Sum.inr i2) (Sum.inr j2)),
      (i1 = 0 ∨ i1 = 1) → (i2 = 0 ∨ i2 = 1) → i1 ≠ i2 →
      (j1 = 2 ∨ j1 = 3) → (j2 = 2 ∨ j2 = 3) → j1 ≠ j2 →
      P1.IsPath → P2.IsPath → (∀ w ∈ P1.support, w ∉ P2.support) →
      ∃ (a1 a2 b1 b2 : V) (Q1 : H.Walk a1 b1) (Q2 : H.Walk a2 b2),
        a1 ∈ A ∧ a2 ∈ A ∧ a1 ≠ a2 ∧ b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧
        Q1.IsPath ∧ Q2.IsPath ∧ (∀ w ∈ Q1.support, w ∉ Q2.support) ∧
        (∀ w ∈ Q1.support, w ∈ A → w = a1) ∧ (∀ w ∈ Q1.support, w ∈ B → w = b1) ∧
        (∀ w ∈ Q2.support, w ∈ A → w = a2) ∧ (∀ w ∈ Q2.support, w ∈ B → w = b2) := by
    intro i1 i2 j1 j2 P1 P2 hi1 hi2 hi12 hj1 hj2 hj12 hP1 hP2 hdj
    have hfin4 : ∀ (a b c d k : Fin 4), (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a ≠ b →
        (c = 2 ∨ c = 3) → (d = 2 ∨ d = 3) → c ≠ d → k ≠ a → k ≠ c → k = b ∨ k = d := by decide
    have hno1' : ∀ k : Fin 4, k ≠ i1 → k ≠ j1 → Sum.inr k ∉ P1.support := by
      intro k hki hkj hmem
      rcases hfin4 i1 i2 j1 j2 k hi1 hi2 hi12 hj1 hj2 hj12 hki hkj with rfl | rfl
      · exact hdj _ hmem (SimpleGraph.Walk.start_mem_support P2)
      · exact hdj _ hmem (SimpleGraph.Walk.end_mem_support P2)
    have hno2' : ∀ k : Fin 4, k ≠ i2 → k ≠ j2 → Sum.inr k ∉ P2.support := by
      intro k hki hkj hmem
      rcases hfin4 i2 i1 j2 j1 k hi2 hi1 hi12.symm hj2 hj1 hj12.symm hki hkj with rfl | rfl
      · exact hdj _ (SimpleGraph.Walk.start_mem_support P1) hmem
      · exact hdj _ (SimpleGraph.Walk.end_mem_support P1) hmem
    obtain ⟨a10, b10, Q10, ha10, hb10, hQ10p, hQ10s⟩ := extract P1 hP1 hi1 hj1 hno1'
    obtain ⟨a20, b20, Q20, ha20, hb20, hQ20p, hQ20s⟩ := extract P2 hP2 hi2 hj2 hno2'
    -- Truncate Q10 and Q20 to last hit of A, then first hit of B!
    obtain ⟨a1, ha1A, Q1a, hQ1ap, hQ1as, hQ1aA⟩ := path_truncate_last_hit Q10 hQ10p A ha10
    obtain ⟨b1, hb1B, Q1, hQ1p, hQ1s, hQ1B⟩ := path_truncate_first_hit Q1a hQ1ap B hb10
    obtain ⟨a2, ha2A, Q2a, hQ2ap, hQ2as, hQ2aA⟩ := path_truncate_last_hit Q20 hQ20p A ha20
    obtain ⟨b2, hb2B, Q2, hQ2p, hQ2s, hQ2B⟩ := path_truncate_first_hit Q2a hQ2ap B hb20
    have hQdj : ∀ w ∈ Q1.support, w ∉ Q2.support := fun w hw1 hw2 =>
      hdj (Sum.inl w) (hQ10s w (hQ1as w (hQ1s w hw1))) (hQ20s w (hQ2as w (hQ2s w hw2)))
    have ha12 : a1 ≠ a2 := fun h => hQdj a1 (SimpleGraph.Walk.start_mem_support Q1) (h ▸ SimpleGraph.Walk.start_mem_support Q2)
    have hb12 : b1 ≠ b2 := fun h => hQdj b1 (SimpleGraph.Walk.end_mem_support Q1) (h ▸ SimpleGraph.Walk.end_mem_support Q2)
    exact ⟨a1, a2, b1, b2, Q1, Q2, ha1A, ha2A, ha12, hb1B, hb2B, hb12, hQ1p, hQ2p, hQdj,
      fun w hw hwA => hQ1aA w (hQ1s w hw) hwA, hQ1B,
      fun w hw hwA => hQ2aA w (hQ2s w hw) hwA, hQ2B⟩
  rcases menger2 H' s1 s2 t1 t2 (by simp [s1, s2]) (by simp [t1, t2]) hno1' with
    ⟨P1, P2, hP1, hP2, hdj⟩ | ⟨P1, P2, hP1, hP2, hdj⟩
  · exact finish P1 P2 (Or.inl rfl) (Or.inr rfl) (by decide) (Or.inl rfl) (Or.inr rfl) (by decide) hP1 hP2 hdj
  · exact finish P1 P2 (Or.inl rfl) (Or.inr rfl) (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) hP1 hP2 hdj

/-- 2-Fan from a single vertex `x ∉ B` (`|B| >= 2`) when no single vertex `z ≠ x` separates `x` from `B`. -/
private lemma menger2_fan {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (x : V) (B : Finset V) (hxB : x ∉ B) (hB : 2 ≤ B.card)
    (hno1 : ∀ z : V, ∀ hzx : z ≠ x, ∃ (q : {w : V // w ≠ z}),
      q.1 ∈ B ∧ (H.induce {w | w ≠ z}).Reachable ⟨x, hzx.symm⟩ q) :
    ∃ (b1 b2 : V) (P1 : H.Walk x b1) (P2 : H.Walk x b2),
      b1 ∈ B ∧ b2 ∈ B ∧ b1 ≠ b2 ∧ P1.IsPath ∧ P2.IsPath ∧
      (∀ w ∈ P1.support, w ∈ P2.support → w = x) ∧
      (∀ w ∈ P1.support, w ∈ B → w = b1) ∧
      (∀ w ∈ P2.support, w ∈ B → w = b2) := by
  let Hx := H.induce {w : V | w ≠ x}
  let Nx : Finset {w : V // w ≠ x} := Finset.univ.filter fun u => H.Adj x u.1
  let Bx : Finset {w : V // w ≠ x} := Finset.univ.filter fun u => u.1 ∈ B
  have hBx_card : 2 ≤ Bx.card := by
    have heq : Bx.card = B.card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u1 _ u2 _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b, fun h => hxB (h ▸ hb)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    omega
  -- Helper: from a path in `H - z` (`z ≠ x`) from `x` to `b ∈ B`, extract a path in `Hx - z` from `Nx` to `Bx`.
  have hno1_x : ∀ z : {w : V // w ≠ x}, ∃ (p q : {u : {w : V // w ≠ x} // u ≠ z}),
      p.1 ∈ Nx ∧ q.1 ∈ Bx ∧ (Hx.induce {u | u ≠ z}).Reachable p q := by
    intro z
    obtain ⟨q, hqB, ⟨W⟩⟩ := hno1 z.1 z.2
    let P := W.toPath.1
    have hPp : P.IsPath := W.toPath.2
    cases hP_eq : P with
    | nil => exact (hxB hqB).elim
    | @cons _ y _ hxy rest =>
      have hnd := hPp.support_nodup
      rw [hP_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hy_nex : y.1 ≠ x := fun h => hxy.ne (Subtype.ext h.symm)
      have hq_nex : q.1 ≠ x := fun h => hxB (h ▸ hqB)
      have hrest_nox : ∀ w ∈ rest.support, w.1 ≠ x := fun w hw hwx =>
        hnd.1 ((Subtype.ext hwx : w = ⟨x, z.2.symm⟩) ▸ hw)
      have hlift : ∀ {u1 u2 : {w : V // w ≠ z.1}} (Q : (H.induce {w | w ≠ z.1}).Walk u1 u2)
          (h1 : u1.1 ≠ x) (h2 : u2.1 ≠ x),
          (∀ w ∈ Q.support, w.1 ≠ x) →
          (Hx.induce {u | u ≠ z}).Reachable
            ⟨⟨u1.1, h1⟩, fun h => u1.2 (congrArg Subtype.val h)⟩
            ⟨⟨u2.1, h2⟩, fun h => u2.2 (congrArg Subtype.val h)⟩ := by
        intro u1 u2 Q
        induction Q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons a1 a2 _ h12 Qr ih =>
          intro h1 h2 hall
          have ha2 : a2.1 ≠ x := hall a2 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
          have hr := ih ha2 h2 fun w hw => hall w (List.mem_cons_of_mem _ hw)
          have hadj : (Hx.induce {u | u ≠ z}).Adj
              ⟨⟨a1.1, h1⟩, fun h => a1.2 (congrArg Subtype.val h)⟩
              ⟨⟨a2.1, ha2⟩, fun h => a2.2 (congrArg Subtype.val h)⟩ := h12
          exact (SimpleGraph.Adj.reachable hadj).trans hr
      refine ⟨⟨⟨y.1, hy_nex⟩, fun h => y.2 (congrArg Subtype.val h)⟩,
        ⟨⟨q.1, hq_nex⟩, fun h => q.2 (congrArg Subtype.val h)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩,
        hlift rest hy_nex hq_nex hrest_nox⟩
  have hNx_card : 2 ≤ Nx.card := by
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hb0x : b0 ≠ x := fun h => hxB (h ▸ hb0)
    obtain ⟨p0, _, hp0N, _, _⟩ := hno1_x ⟨b0, hb0x⟩
    obtain ⟨p1, _, hp1N, _, _⟩ := hno1_x p0.1
    have hne : p0.1 ≠ p1.1 := p1.2.symm
    have hsub : ({p0.1, p1.1} : Finset {w : V // w ≠ x}) ⊆ Nx := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    exact hle
  obtain ⟨a1, a2, b1, b2, Q1, Q2, ha1N, ha2N, _, hb1B, hb2B, hb12,
    hQ1p, hQ2p, hQdj, _, hQ1B, _, hQ2B⟩ := menger2_sets Hx Nx Bx hNx_card hBx_card hno1_x
  let hom : Hx →g H := ⟨Subtype.val, fun h => h⟩
  let Q1' : H.Walk a1.1 b1.1 := Q1.map hom
  let Q2' : H.Walk a2.1 b2.1 := Q2.map hom
  have hQ1'p : Q1'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hQ1p.support_nodup.map Subtype.val_injective
  have hQ2'p : Q2'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hQ2p.support_nodup.map Subtype.val_injective
  have hx_not_Q1' : x ∉ Q1'.support := by
    intro h; rw [SimpleGraph.Walk.support_map, List.mem_map] at h
    obtain ⟨w, _, hw⟩ := h; exact w.2 hw
  have hx_not_Q2' : x ∉ Q2'.support := by
    intro h; rw [SimpleGraph.Walk.support_map, List.mem_map] at h
    obtain ⟨w, _, hw⟩ := h; exact w.2 hw
  let P1 : H.Walk x b1.1 := SimpleGraph.Walk.cons (Finset.mem_filter.mp ha1N).2 Q1'
  let P2 : H.Walk x b2.1 := SimpleGraph.Walk.cons (Finset.mem_filter.mp ha2N).2 Q2'
  refine ⟨b1.1, b2.1, P1, P2, (Finset.mem_filter.mp hb1B).2, (Finset.mem_filter.mp hb2B).2,
    fun h => hb12 (Subtype.ext h),
    SimpleGraph.Walk.IsPath.cons hQ1'p hx_not_Q1',
    SimpleGraph.Walk.IsPath.cons hQ2'p hx_not_Q2', ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw1 hw2
    rcases hw1 with rfl | h1
    · rfl
    · rcases hw2 with rfl | h2
      · exact (hx_not_Q1' h1).elim
      · rw [SimpleGraph.Walk.support_map, List.mem_map] at h1 h2
        obtain ⟨u1, hu1, rfl⟩ := h1
        obtain ⟨u2, hu2, heq⟩ := h2
        exact (hQdj u1 hu1 (Subtype.ext heq ▸ hu2)).elim
  · intro w hw hwB
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | h1
    · exact (hxB hwB).elim
    · rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
      obtain ⟨u, hu, rfl⟩ := h1
      exact congrArg Subtype.val (hQ1B u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩))
  · intro w hw hwB
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | h1
    · exact (hxB hwB).elim
    · rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
      obtain ⟨u, hu, rfl⟩ := h1
      exact congrArg Subtype.val (hQ2B u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwB⟩))

/-- Component-to-separator 2-vertex Menger inside `D ∪ S` for a 2-connected graph `G`. -/
private lemma comp_menger2_to_sep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (D S Q : Finset V) (hdisj : Disjoint D S) (hQD : Q ⊆ D) (hQ : 2 ≤ Q.card) (hS : 2 ≤ S.card)
    (hsep : ∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ D ∨ v ∈ S) :
    ∃ (q1 q2 s1 s2 : V) (P1 : G.Walk s1 q1) (P2 : G.Walk s2 q2),
      q1 ∈ Q ∧ q2 ∈ Q ∧ q1 ≠ q2 ∧ s1 ∈ S ∧ s2 ∈ S ∧ s1 ≠ s2 ∧
      P1.IsPath ∧ P2.IsPath ∧
      (∀ w ∈ P1.support, w ∉ P2.support) ∧
      (∀ w ∈ P1.support, w ∈ D ∨ w = s1) ∧
      (∀ w ∈ P2.support, w ∈ D ∨ w = s2) ∧
      (∀ w ∈ P1.support, w ∈ Q → w = q1) ∧
      (∀ w ∈ P2.support, w ∈ Q → w = q2) := by
  let DS : Finset V := D ∪ S
  let H := G.induce (DS : Set V)
  let Q' : Finset {w : V // w ∈ DS} := Finset.univ.filter fun u => u.1 ∈ Q
  let S' : Finset {w : V // w ∈ DS} := Finset.univ.filter fun u => u.1 ∈ S
  have hQ'c : 2 ≤ Q'.card := by
    have heq : Q'.card = Q.card := by
      refine Finset.card_bij (fun u _ => u.1) (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, Finset.mem_union_left _ (hQD hq)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
    omega
  have hS'c : 2 ≤ S'.card := by
    have heq : S'.card = S.card := by
      refine Finset.card_bij (fun u _ => u.1) (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun s hs => ⟨⟨s, Finset.mem_union_right _ hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    omega
  have hno1 : ∀ z : {w : V // w ∈ DS}, ∃ (p q : {u : {w : V // w ∈ DS} // u ≠ z}),
      p.1 ∈ Q' ∧ q.1 ∈ S' ∧ (H.induce {u | u ≠ z}).Reachable p q := by
    intro z
    have hq_ex : ∃ q ∈ Q, q ≠ z.1 := by
      by_contra h; push_neg at h
      have hle := Finset.card_le_card (show Q ⊆ {z.1} from fun x hx => Finset.mem_singleton.mpr (h x hx))
      simp at hle; omega
    have hs_ex : ∃ s ∈ S, s ≠ z.1 := by
      by_contra h; push_neg at h
      have hle := Finset.card_le_card (show S ⊆ {z.1} from fun x hx => Finset.mem_singleton.mpr (h x hx))
      simp at hle; omega
    obtain ⟨q0, hq0Q, hq0z⟩ := hq_ex
    obtain ⟨s0, hs0S, hs0z⟩ := hs_ex
    obtain ⟨W⟩ := (h2c.2 z.1).preconnected ⟨q0, hq0z⟩ ⟨s0, hs0z⟩
    let homz : G.induce {w | w ≠ z.1} →g G := ⟨Subtype.val, fun h => h⟩
    let P0 := (W.toPath.1).map homz
    have hP0p : P0.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact W.toPath.2.support_nodup.map Subtype.val_injective
    have hz_not_P0 : z.1 ∉ P0.support := by
      intro h; rw [SimpleGraph.Walk.support_map, List.mem_map] at h
      obtain ⟨w, _, hw⟩ := h; exact w.2 hw
    obtain ⟨s1, hs1S, P, hPp, hPsub, hPhit⟩ := path_truncate_first_hit P0 hP0p S hs0S
    have hP_in_DS : ∀ {u1 u2 : V} (R : G.Walk u1 u2),
        u1 ∈ D → (∀ w ∈ R.support, w ∈ S → w = u2) →
        ∀ (hnoz : ∀ w ∈ R.support, w ≠ z.1),
        u2 ∈ S →
        ∃ (hu1 : u1 ∈ DS) (hu2 : u2 ∈ DS),
          (H.induce {u | u ≠ z}).Reachable
            ⟨⟨u1, hu1⟩, fun h => hnoz u1 (SimpleGraph.Walk.start_mem_support R) (congrArg Subtype.val h)⟩
            ⟨⟨u2, hu2⟩, fun h => hnoz u2 (SimpleGraph.Walk.end_mem_support R) (congrArg Subtype.val h)⟩ := by
      intro u1 u2 R
      induction R with
      | @nil a =>
        intro haD _ _ haS
        exact (Finset.disjoint_left.mp hdisj haD haS).elim
      | @cons a b c hab rest ih =>
        intro haD hhit hnoz hcS
        have haDS : a ∈ DS := Finset.mem_union_left _ haD
        by_cases hbS : b ∈ S
        · have hbc : b = c := hhit b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)) hbS
          subst hbc
          have hbDS : b ∈ DS := Finset.mem_union_right _ hbS
          refine ⟨haDS, hbDS, SimpleGraph.Adj.reachable (show (H.induce {u | u ≠ z}).Adj _ _ from hab)⟩
        · have hbD : b ∈ D := (hsep a haD b hab).resolve_right hbS
          obtain ⟨hbDS, hcDS, hrbc⟩ := ih hbD (fun w hw => hhit w (List.mem_cons_of_mem _ hw))
            (fun w hw => hnoz w (List.mem_cons_of_mem _ hw)) hcS
          have hadj : (H.induce {u | u ≠ z}).Adj
              ⟨⟨a, haDS⟩, fun h => hnoz a (SimpleGraph.Walk.start_mem_support _) (congrArg Subtype.val h)⟩
              ⟨⟨b, hbDS⟩, fun h => hnoz b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)) (congrArg Subtype.val h)⟩ := hab
          exact ⟨haDS, hcDS, (SimpleGraph.Adj.reachable hadj).trans hrbc⟩
    have hPnoz : ∀ w ∈ P.support, w ≠ z.1 := fun w hw hEq => hz_not_P0 (hEq ▸ hPsub w hw)
    obtain ⟨hq0DS, hs1DS, hreach⟩ := hP_in_DS P (hQD hq0Q) hPhit hPnoz hs1S
    exact ⟨⟨⟨q0, hq0DS⟩, fun h => hPnoz q0 (SimpleGraph.Walk.start_mem_support P) (congrArg Subtype.val h)⟩,
      ⟨⟨s1, hs1DS⟩, fun h => hPnoz s1 (SimpleGraph.Walk.end_mem_support P) (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0Q⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1S⟩, hreach⟩
  obtain ⟨q1, q2, s1, s2, R1, R2, hq1Q, hq2Q, hq12, hs1S, hs2S, hs12,
    hR1p, hR2p, hRdj, hR1Q, hR1S, hR2Q, hR2S⟩ := menger2_sets H Q' S' hQ'c hS'c hno1
  let hom : H →g G := ⟨Subtype.val, fun h => h⟩
  let P1 : G.Walk s1.1 q1.1 := (R1.map hom).reverse
  let P2 : G.Walk s2.1 q2.1 := (R2.map hom).reverse
  have hP1p : P1.IsPath := SimpleGraph.Walk.IsPath.reverse (by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hR1p.support_nodup.map Subtype.val_injective)
  have hP2p : P2.IsPath := SimpleGraph.Walk.IsPath.reverse (by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hR2p.support_nodup.map Subtype.val_injective)
  refine ⟨q1.1, q2.1, s1.1, s2.1, P1, P2,
    (Finset.mem_filter.mp hq1Q).2, (Finset.mem_filter.mp hq2Q).2, fun h => hq12 (Subtype.ext h),
    (Finset.mem_filter.mp hs1S).2, (Finset.mem_filter.mp hs2S).2, fun h => hs12 (Subtype.ext h),
    hP1p, hP2p, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    simp only [P1, P2, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_map, List.mem_map] at hw1 hw2
    obtain ⟨u1, hu1, rfl⟩ := hw1; obtain ⟨u2, hu2, heq⟩ := hw2
    exact hRdj u1 hu1 (Subtype.ext heq ▸ hu2)
  · intro w hw
    simp only [P1, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rcases Finset.mem_union.mp u.2 with huD | huS
    · exact Or.inl huD
    · exact Or.inr (congrArg Subtype.val (hR1S u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩)))
  · intro w hw
    simp only [P2, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rcases Finset.mem_union.mp u.2 with huD | huS
    · exact Or.inl huD
    · exact Or.inr (congrArg Subtype.val (hR2S u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩)))
  · intro w hw hwQ
    simp only [P1, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact congrArg Subtype.val (hR1Q u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwQ⟩))
  · intro w hw hwQ
    simp only [P2, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact congrArg Subtype.val (hR2Q u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwQ⟩))

/-- Component-to-separator 2-fan from `x ∈ D` to `S` (`|S| >= 2`) inside `D ∪ S`. -/
private lemma comp_fan2_to_sep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (D S : Finset V) (hdisj : Disjoint D S) (hS : 2 ≤ S.card)
    (hsep : ∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ D ∨ v ∈ S)
    (x : V) (hxD : x ∈ D) :
    ∃ (s1 s2 : V) (P1 : G.Walk x s1) (P2 : G.Walk x s2),
      s1 ∈ S ∧ s2 ∈ S ∧ s1 ≠ s2 ∧ P1.IsPath ∧ P2.IsPath ∧
      (∀ w ∈ P1.support, w ∈ P2.support → w = x) ∧
      (∀ w ∈ P1.support, w ∈ D ∨ w = s1) ∧
      (∀ w ∈ P2.support, w ∈ D ∨ w = s2) := by
  let DS : Finset V := D ∪ S
  let H := G.induce (DS : Set V)
  let x' : {w : V // w ∈ DS} := ⟨x, Finset.mem_union_left _ hxD⟩
  let S' : Finset {w : V // w ∈ DS} := Finset.univ.filter fun u => u.1 ∈ S
  have hx'S : x' ∉ S' := fun h => Finset.disjoint_left.mp hdisj hxD (Finset.mem_filter.mp h).2
  have hS'c : 2 ≤ S'.card := by
    have heq : S'.card = S.card := by
      refine Finset.card_bij (fun u _ => u.1) (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun s hs => ⟨⟨s, Finset.mem_union_right _ hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    omega
  have hno1 : ∀ z : {w : V // w ∈ DS}, ∀ hzx : z ≠ x', ∃ (q : {u : {w : V // w ∈ DS} // u ≠ z}),
      q.1 ∈ S' ∧ (H.induce {u | u ≠ z}).Reachable ⟨x', hzx.symm⟩ q := by
    intro z hzx
    have hxz : x ≠ z.1 := fun h => hzx (Subtype.ext h.symm)
    have hs_ex : ∃ s ∈ S, s ≠ z.1 := by
      by_contra h; push_neg at h
      have hle := Finset.card_le_card (show S ⊆ {z.1} from fun y hy => Finset.mem_singleton.mpr (h y hy))
      simp at hle; omega
    obtain ⟨s0, hs0S, hs0z⟩ := hs_ex
    obtain ⟨W⟩ := (h2c.2 z.1).preconnected ⟨x, hxz⟩ ⟨s0, hs0z⟩
    let homz : G.induce {w | w ≠ z.1} →g G := ⟨Subtype.val, fun h => h⟩
    let P0 := (W.toPath.1).map homz
    have hP0p : P0.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact W.toPath.2.support_nodup.map Subtype.val_injective
    have hz_not_P0 : z.1 ∉ P0.support := by
      intro h; rw [SimpleGraph.Walk.support_map, List.mem_map] at h
      obtain ⟨w, _, hw⟩ := h; exact w.2 hw
    obtain ⟨s1, hs1S, P, _, hPsub, hPhit⟩ := path_truncate_first_hit P0 hP0p S hs0S
    have hP_in_DS : ∀ {u1 u2 : V} (R : G.Walk u1 u2),
        u1 ∈ D → (∀ w ∈ R.support, w ∈ S → w = u2) →
        ∀ (hnoz : ∀ w ∈ R.support, w ≠ z.1),
        u2 ∈ S →
        ∃ (hu1 : u1 ∈ DS) (hu2 : u2 ∈ DS),
          (H.induce {u | u ≠ z}).Reachable
            ⟨⟨u1, hu1⟩, fun h => hnoz u1 (SimpleGraph.Walk.start_mem_support R) (congrArg Subtype.val h)⟩
            ⟨⟨u2, hu2⟩, fun h => hnoz u2 (SimpleGraph.Walk.end_mem_support R) (congrArg Subtype.val h)⟩ := by
      intro u1 u2 R
      induction R with
      | @nil a => intro haD _ _ haS; exact (Finset.disjoint_left.mp hdisj haD haS).elim
      | @cons a b c hab rest ih =>
        intro haD hhit hnoz hcS
        have haDS : a ∈ DS := Finset.mem_union_left _ haD
        by_cases hbS : b ∈ S
        · have hbc : b = c := hhit b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)) hbS
          subst hbc
          exact ⟨haDS, Finset.mem_union_right _ hbS,
            SimpleGraph.Adj.reachable (show (H.induce {u | u ≠ z}).Adj _ _ from hab)⟩
        · have hbD : b ∈ D := (hsep a haD b hab).resolve_right hbS
          obtain ⟨hbDS, hcDS, hrbc⟩ := ih hbD (fun w hw => hhit w (List.mem_cons_of_mem _ hw))
            (fun w hw => hnoz w (List.mem_cons_of_mem _ hw)) hcS
          have hadj : (H.induce {u | u ≠ z}).Adj
              ⟨⟨a, haDS⟩, fun h => hnoz a (SimpleGraph.Walk.start_mem_support _) (congrArg Subtype.val h)⟩
              ⟨⟨b, hbDS⟩, fun h => hnoz b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)) (congrArg Subtype.val h)⟩ := hab
          exact ⟨haDS, hcDS, (SimpleGraph.Adj.reachable hadj).trans hrbc⟩
    have hPnoz : ∀ w ∈ P.support, w ≠ z.1 := fun w hw hEq => hz_not_P0 (hEq ▸ hPsub w hw)
    obtain ⟨_, hs1DS, hreach⟩ := hP_in_DS P hxD hPhit hPnoz hs1S
    exact ⟨⟨⟨s1, hs1DS⟩, fun h => hPnoz s1 (SimpleGraph.Walk.end_mem_support P) (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1S⟩, hreach⟩
  obtain ⟨s1, s2, R1, R2, hs1S, hs2S, hs12, hR1p, hR2p, hRdj, hR1S, hR2S⟩ :=
    menger2_fan H x' S' hx'S hS'c hno1
  let hom : H →g G := ⟨Subtype.val, fun h => h⟩
  let P1 : G.Walk x s1.1 := R1.map hom
  let P2 : G.Walk x s2.1 := R2.map hom
  refine ⟨s1.1, s2.1, P1, P2,
    (Finset.mem_filter.mp hs1S).2, (Finset.mem_filter.mp hs2S).2, fun h => hs12 (Subtype.ext h),
    by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hR1p.support_nodup.map Subtype.val_injective,
    by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hR2p.support_nodup.map Subtype.val_injective,
    ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw1 hw2
    obtain ⟨u1, hu1, rfl⟩ := hw1; obtain ⟨u2, hu2, heq⟩ := hw2
    exact congrArg Subtype.val (hRdj u1 hu1 (Subtype.ext heq ▸ hu2))
  · intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rcases Finset.mem_union.mp u.2 with huD | huS
    · exact Or.inl huD
    · exact Or.inr (congrArg Subtype.val (hR1S u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩)))
  · intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rcases Finset.mem_union.mp u.2 with huD | huS
    · exact Or.inl huD
    · exact Or.inr (congrArg Subtype.val (hR2S u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩)))

/-- Helper: a simple path starting outside `E` (or hitting `S` only at its start) and ending outside `E`
cannot visit `E` if `S` separates `E` from the rest of `G`. -/
private lemma walk_exit_sep {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {E S : Finset V} (hsep : ∀ u ∈ E, ∀ v : V, G.Adj u v → v ∈ E ∨ v ∈ S)
    {u v : V} (W : G.Walk u v) (huE : u ∈ E) (hvE : v ∉ E) :
    ∃ w ∈ W.support, w ∈ S := by
  induction W with
  | nil => exact (hvE huE).elim
  | @cons a b c hab rest ih =>
    by_cases hbE : b ∈ E
    · obtain ⟨w, hw, hwS⟩ := ih hbE hvE
      exact ⟨w, List.mem_cons_of_mem _ hw, hwS⟩
    · exact ⟨b, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), (hsep a huE b hab).resolve_left hbE⟩

/-- Outside-component 2-vertex Menger: given `E` separated by `S` (`|S| >= 2`) and target `T`
(`|T| >= 2`) both disjoint from `E`, there are 2 vertex-disjoint paths in `G - E` from `S` to `T`
meeting `S` only at their starts and `T` only at their ends. -/
private lemma outside_comp_menger2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (E S T : Finset V) (hdisjS : Disjoint E S) (hdisjT : Disjoint E T)
    (hS : 2 ≤ S.card) (hT : 2 ≤ T.card)
    (hsep : ∀ u ∈ E, ∀ v : V, G.Adj u v → v ∈ E ∨ v ∈ S) :
    ∃ (s1 s2 t1 t2 : V) (P1 : G.Walk s1 t1) (P2 : G.Walk s2 t2),
      s1 ∈ S ∧ s2 ∈ S ∧ s1 ≠ s2 ∧ t1 ∈ T ∧ t2 ∈ T ∧ t1 ≠ t2 ∧
      P1.IsPath ∧ P2.IsPath ∧
      (∀ w ∈ P1.support, w ∉ P2.support) ∧
      (∀ w ∈ P1.support, w ∉ E) ∧ (∀ w ∈ P2.support, w ∉ E) ∧
      (∀ w ∈ P1.support, w ∈ S → w = s1) ∧ (∀ w ∈ P1.support, w ∈ T → w = t1) ∧
      (∀ w ∈ P2.support, w ∈ S → w = s2) ∧ (∀ w ∈ P2.support, w ∈ T → w = t2) := by
  let Out : Finset V := Finset.univ \ E
  let H := G.induce (Out : Set V)
  let S' : Finset {w : V // w ∈ Out} := Finset.univ.filter fun u => u.1 ∈ S
  let T' : Finset {w : V // w ∈ Out} := Finset.univ.filter fun u => u.1 ∈ T
  have hS'c : 2 ≤ S'.card := by
    have heq : S'.card = S.card := by
      refine Finset.card_bij (fun u _ => u.1) (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun s hs => ⟨⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisjS hs⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    omega
  have hT'c : 2 ≤ T'.card := by
    have heq : T'.card = T.card := by
      refine Finset.card_bij (fun u _ => u.1) (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisjT ht⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
    omega
  have hno1 : ∀ z : {w : V // w ∈ Out}, ∃ (p q : {u : {w : V // w ∈ Out} // u ≠ z}),
      p.1 ∈ S' ∧ q.1 ∈ T' ∧ (H.induce {u | u ≠ z}).Reachable p q := by
    intro z
    have hs_ex : ∃ s ∈ S, s ≠ z.1 := by
      by_contra h; push_neg at h
      have hle := Finset.card_le_card (show S ⊆ {z.1} from fun y hy => Finset.mem_singleton.mpr (h y hy))
      simp at hle; omega
    have ht_ex : ∃ t ∈ T, t ≠ z.1 := by
      by_contra h; push_neg at h
      have hle := Finset.card_le_card (show T ⊆ {z.1} from fun y hy => Finset.mem_singleton.mpr (h y hy))
      simp at hle; omega
    obtain ⟨s0, hs0S, hs0z⟩ := hs_ex
    obtain ⟨t0, ht0T, ht0z⟩ := ht_ex
    obtain ⟨W⟩ := (h2c.2 z.1).preconnected ⟨s0, hs0z⟩ ⟨t0, ht0z⟩
    let homz : G.induce {w | w ≠ z.1} →g G := ⟨Subtype.val, fun h => h⟩
    let P0 := (W.toPath.1).map homz
    have hP0p : P0.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact W.toPath.2.support_nodup.map Subtype.val_injective
    have hz_not_P0 : z.1 ∉ P0.support := by
      intro h; rw [SimpleGraph.Walk.support_map, List.mem_map] at h
      obtain ⟨w, _, hw⟩ := h; exact w.2 hw
    -- Truncate `P0` to its LAST hit of `S`: then it cannot visit `E`!
    obtain ⟨s1, hs1S, P, hPp, hPsub, hPhit⟩ := path_truncate_last_hit P0 hP0p S hs0S
    have hP_noE : ∀ w ∈ P.support, w ∉ E := by
      intro w hw hwE
      obtain ⟨P1, P2, _, _, _, _, hP2sub, hP12⟩ := path_split_at P hPp hw
      obtain ⟨u, huP2, huS⟩ := walk_exit_sep hsep P2 hwE (Finset.disjoint_right.mp hdisjT ht0T)
      have hus1 : u = s1 := hPhit u (hP2sub u huP2) huS
      have hs1w : s1 = w := hP12 s1 (SimpleGraph.Walk.start_mem_support P1) (hus1 ▸ huP2)
      exact Finset.disjoint_left.mp hdisjS hwE (hs1w ▸ hs1S)
    have hlift : ∀ {u1 u2 : V} (R : G.Walk u1 u2),
        (∀ w ∈ R.support, w ∉ E) → ∀ (hnoz : ∀ w ∈ R.support, w ≠ z.1),
        ∃ (hu1 : u1 ∈ Out) (hu2 : u2 ∈ Out),
          (H.induce {u | u ≠ z}).Reachable
            ⟨⟨u1, hu1⟩, fun h => hnoz u1 (SimpleGraph.Walk.start_mem_support R) (congrArg Subtype.val h)⟩
            ⟨⟨u2, hu2⟩, fun h => hnoz u2 (SimpleGraph.Walk.end_mem_support R) (congrArg Subtype.val h)⟩ := by
      intro u1 u2 R
      induction R with
      | @nil a =>
        intro hnoE _
        have haOut : a ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnoE a (SimpleGraph.Walk.start_mem_support _)⟩
        exact ⟨haOut, haOut, SimpleGraph.Reachable.refl _⟩
      | @cons a b c hab rest ih =>
        intro hnoE hnoz
        have haOut : a ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnoE a (SimpleGraph.Walk.start_mem_support _)⟩
        obtain ⟨hbOut, hcOut, hrbc⟩ := ih (fun w hw => hnoE w (List.mem_cons_of_mem _ hw))
          (fun w hw => hnoz w (List.mem_cons_of_mem _ hw))
        have hadj : (H.induce {u | u ≠ z}).Adj
            ⟨⟨a, haOut⟩, fun h => hnoz a (SimpleGraph.Walk.start_mem_support _) (congrArg Subtype.val h)⟩
            ⟨⟨b, hbOut⟩, fun h => hnoz b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)) (congrArg Subtype.val h)⟩ := hab
        exact ⟨haOut, hcOut, (SimpleGraph.Adj.reachable hadj).trans hrbc⟩
    have hPnoz : ∀ w ∈ P.support, w ≠ z.1 := fun w hw hEq => hz_not_P0 (hEq ▸ hPsub w hw)
    obtain ⟨hs1Out, ht0Out, hreach⟩ := hlift P hP_noE hPnoz
    exact ⟨⟨⟨s1, hs1Out⟩, fun h => hPnoz s1 (SimpleGraph.Walk.start_mem_support P) (congrArg Subtype.val h)⟩,
      ⟨⟨t0, ht0Out⟩, fun h => hPnoz t0 (SimpleGraph.Walk.end_mem_support P) (congrArg Subtype.val h)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1S⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0T⟩, hreach⟩
  obtain ⟨s1, s2, t1, t2, R1, R2, hs1S, hs2S, hs12, ht1T, ht2T, ht12,
    hR1p, hR2p, hRdj, hR1S, hR1T, hR2S, hR2T⟩ := menger2_sets H S' T' hS'c hT'c hno1
  let hom : H →g G := ⟨Subtype.val, fun h => h⟩
  let P1 : G.Walk s1.1 t1.1 := R1.map hom
  let P2 : G.Walk s2.1 t2.1 := R2.map hom
  refine ⟨s1.1, s2.1, t1.1, t2.1, P1, P2,
    (Finset.mem_filter.mp hs1S).2, (Finset.mem_filter.mp hs2S).2, fun h => hs12 (Subtype.ext h),
    (Finset.mem_filter.mp ht1T).2, (Finset.mem_filter.mp ht2T).2, fun h => ht12 (Subtype.ext h),
    by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hR1p.support_nodup.map Subtype.val_injective,
    by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]; exact hR2p.support_nodup.map Subtype.val_injective,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw1 hw2
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw1 hw2
    obtain ⟨u1, hu1, rfl⟩ := hw1; obtain ⟨u2, hu2, heq⟩ := hw2
    exact hRdj u1 hu1 (Subtype.ext heq ▸ hu2)
  · intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, _, rfl⟩ := hw
    exact (Finset.mem_sdiff.mp u.2).2
  · intro w hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, _, rfl⟩ := hw
    exact (Finset.mem_sdiff.mp u.2).2
  · intro w hw hwS
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact congrArg Subtype.val (hR1S u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩))
  · intro w hw hwT
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact congrArg Subtype.val (hR1T u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwT⟩))
  · intro w hw hwS
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact congrArg Subtype.val (hR2S u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩))
  · intro w hw hwT
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact congrArg Subtype.val (hR2T u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwT⟩))

/-- A simple path starting in `D` and meeting `S` only at its endpoint stays in `D ∪ {v}`. -/
private lemma path_stays_in_comp {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D S : Finset V} (hsep : ∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ D ∨ v ∈ S)
    {u v : V} (P : G.Walk u v) (hP : P.IsPath) (huD : u ∈ D)
    (hhit : ∀ w ∈ P.support, w ∈ S → w = v) :
    ∀ w ∈ P.support, w ∈ D ∨ w = v := by
  induction P with
  | @nil a =>
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact Or.inl (hw ▸ huD)
  | @cons a b c hab rest ih =>
    have hnd := hP.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest_p : rest.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd.2
    intro w hw
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwr
    · exact Or.inl huD
    · by_cases hbS : b ∈ S
      · have hbc : b = c := hhit b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)) hbS
        subst hbc
        cases rest with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwr
          exact Or.inr hwr
        | @cons _ d _ _ rest2 =>
          have hnd2 := hrest_p.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
          exact (hnd2.1 (SimpleGraph.Walk.end_mem_support rest2)).elim
      · exact ih hrest_p ((hsep a huD b hab).resolve_right hbS)
          (fun z hz => hhit z (List.mem_cons_of_mem _ hz)) w hwr

/-! ### Part 2: Sublemma 3.1 (Opposite-Side 2-Cut Gives Path of Length >= 5) -/

/-- Helper: given a cycle `f : Fin L → V` (`L >= 4` even) in `E` and two disjoint paths
`P1 : u → p`, `P2 : v → q` (`p, q ∈ V(Q)`, `p ≠ q`, meeting `V(Q)` only at `p, q`) in `E ∪ {u, v}`,
gluing `P1`, the longer `(p, q)`-arc of `Q`, and `P2.reverse` yields a `(u, v)`-path
of length `>= 5` whenever `col u ≠ col v` (or `>= 4` whenever `col u = col v`). -/
private lemma glue_paths_to_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {col : V → Bool}
    (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    {L : ℕ} [NeZero L] (hL4 : 4 ≤ L) (hLev : L % 2 = 0)
    (f : Fin L → V) (hinj : Function.Injective f) (hstep : ∀ t : Fin L, G.Adj (f t) (f (t + 1)))
    {E : Finset V} (hfE : ∀ t : Fin L, f t ∈ E)
    {u v : V} (huE : u ∉ E) (hvE : v ∉ E) (huv : u ≠ v)
    {i j : Fin L} (hij : i ≠ j)
    (P1 : G.Walk u (f i)) (P2 : G.Walk v (f j)) (hP1p : P1.IsPath) (hP2p : P2.IsPath)
    (hPdj : ∀ w ∈ P1.support, w ∉ P2.support)
    (hP1E : ∀ w ∈ P1.support, w ∈ E ∨ w = u)
    (hP2E : ∀ w ∈ P2.support, w ∈ E ∨ w = v)
    (hP1Q : ∀ w ∈ P1.support, (∃ t : Fin L, w = f t) → w = f i)
    (hP2Q : ∀ w ∈ P2.support, (∃ t : Fin L, w = f t) → w = f j) :
    ∃ P : G.Walk u v, P.IsPath ∧
      (∀ w ∈ P.support, w ∈ E ∨ w = u ∨ w = v) ∧
      (col u ≠ col v → 5 ≤ P.length) ∧
      (col u = col v → 4 ≤ P.length) := by
  obtain ⟨hd1, hdlt, Q1, Q2, hQ1p, hQ2p, hQ1l, hQ2l, hQ1V, hQ2V, _⟩ :=
    cycle_two_arcs (by omega) f hinj hstep i j hij
  let d := (j.val + L - i.val) % L
  -- Choose the longer arc `Q_long` between `Q1` (length `d`) and `Q2` (length `L - d`).
  have hex_long : ∃ Q : G.Walk (f i) (f j), Q.IsPath ∧ Q.length = max d (L - d) ∧
      (∀ w ∈ Q.support, ∃ t : Fin L, w = f t) := by
    by_cases hle : L - d ≤ d
    · exact ⟨Q1, hQ1p, by rw [hQ1l, max_eq_left hle], hQ1V⟩
    · exact ⟨Q2, hQ2p, by rw [hQ2l, max_eq_right (by omega)], hQ2V⟩
  obtain ⟨Q, hQp, hQl, hQV⟩ := hex_long
  have hP1Q_p : (P1.append Q).IsPath := append_isPath_of_disj P1 Q hP1p hQp fun w hw1 hwQ =>
    hP1Q w hw1 (hQV w hwQ)
  have hP2r_p : P2.reverse.IsPath := SimpleGraph.Walk.IsPath.reverse hP2p
  let P : G.Walk u v := (P1.append Q).append P2.reverse
  have hPp : P.IsPath := append_isPath_of_disj (P1.append Q) P2.reverse hP1Q_p hP2r_p fun w hw1 hw2 => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1 Q ▸ hw1) with h1 | hQ
    · exact (hPdj w h1 hw2).elim
    · exact hP2Q w hw2 (hQV w (List.mem_of_mem_tail hQ))
  have hPsup : ∀ w ∈ P.support, w ∈ E ∨ w = u ∨ w = v := by
    intro w hw
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append (P1.append Q) P2.reverse ▸ hw) with h1 | h2
    · rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1 Q ▸ h1) with hP1 | hQ
      · rcases hP1E w hP1 with hE | hu
        · exact Or.inl hE
        · exact Or.inr (Or.inl hu)
      · obtain ⟨t, rfl⟩ := hQV w (List.mem_of_mem_tail hQ)
        exact Or.inl (hfE t)
    · have hw2 : w ∈ P2.support := by
        simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail h2
      rcases hP2E w hw2 with hE | hv
      · exact Or.inl hE
      · exact Or.inr (Or.inr hv)
  have hPlen : P.length = P1.length + Q.length + P2.length := by
    simp [P, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  have hP1_ge1 : 1 ≤ P1.length := walk_len_ge_one_of_ne P1 (fun h => huE (h ▸ hfE i))
  have hP2_ge1 : 1 ≤ P2.length := walk_len_ge_one_of_ne P2 (fun h => hvE (h ▸ hfE j))
  have hQ_ge2 : 2 ≤ Q.length := by rw [hQl]; omega
  refine ⟨P, hPp, hPsup, ?_, ?_⟩
  · intro huv_col
    by_cases hcol_ij : col (f i) = col (f j)
    · -- Either `col u = col (f i)` (so `P1.length >= 2`) or `col v = col (f j)` (so `P2.length >= 2`).
      by_cases hu_fi : col u = col (f i)
      · have h1 := walk_len_ge_two_of_ne_same_col hbip P1 (fun h => huE (h ▸ hfE i)) hu_fi
        omega
      · have hv_fj : col v = col (f j) := bool_eq_of_ne_ne huv_col hcol_ij hu_fi
        have h2 := walk_len_ge_two_of_ne_same_col hbip P2 (fun h => hvE (h ▸ hfE j)) hv_fj
        omega
    · -- `col (f i) ≠ col (f j)`, so `Q.length` is odd and `>= 2`, hence `>= 3`!
      have hQ_odd : Q.length % 2 = 1 := by
        have h := (walk_parity hbip Q).not.mp hcol_ij
        omega
      omega
  · intro huv_col
    omega

private lemma sublemma_3_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Bool) (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (hdeg : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (u v : V) (hcol_uv : col u ≠ col v)
    (E : Finset V) (hEne : E.Nonempty) (huE : u ∉ E) (hvE : v ∉ E)
    (hsep : ∀ x ∈ E, ∀ w : V, G.Adj x w → w ∈ E ∨ w = u ∨ w = v) :
    ∃ P : G.Walk u v, P.IsPath ∧ 5 ≤ P.length ∧ ∀ w ∈ P.support, w ∈ E ∨ w = u ∨ w = v := by
  have huv : u ≠ v := fun h => hcol_uv (congrArg col h)
  -- Every `x ∈ E` has at most 1 neighbor in `{u, v}` (since `col u ≠ col v`), hence `>= 2` neighbors in `E`.
  have hdegE : ∀ x ∈ E, 2 ≤ (E.filter (G.Adj x)).card := by
    intro x hxE
    have hNx : (Finset.univ.filter (G.Adj x)).card ≥ 3 := hdeg x
    let S_uv : Finset V := ({u, v} : Finset V).filter (G.Adj x)
    have hS_le : S_uv.card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ S_uv.card := by omega
      have hsub : S_uv ⊆ {u, v} := Finset.filter_subset _ _
      have heq : S_uv = {u, v} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; exact h2)
      have hxu : G.Adj x u := (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self u {v})).2
      have hxv : G.Adj x v := (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      have h1 := hbip x u hxu
      have h2' := hbip x v hxv
      cases hx : col x <;> cases hu : col u <;> cases hv : col v <;> simp_all
    have hcov : Finset.univ.filter (G.Adj x) ⊆ E.filter (G.Adj x) ∪ S_uv := by
      intro w hw
      have hxw : G.Adj x w := (Finset.mem_filter.mp hw).2
      rcases hsep x hxE w hxw with hwE | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwE, hxw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hxw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hxw⟩)
    have hle := Finset.card_le_card hcov
    have hun := Finset.card_union_le (E.filter (G.Adj x)) S_uv
    omega
  obtain ⟨L, _, f, hL4, hLev, hfinj, hfE, hfstep⟩ := exists_cycle_of_min_deg_ge_two G col hbip E hEne hdegE
  let VQ : Finset V := Finset.univ.image f
  have hVQE : VQ ⊆ E := by
    intro w hw; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw; exact hfE t
  have hVQ_card : 2 ≤ VQ.card := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]; omega
  let S : Finset V := {u, v}
  have hdisj : Disjoint E S := by
    rw [Finset.disjoint_right]; intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hS_card : 2 ≤ S.card := by rw [Finset.card_pair huv]
  have hsepS : ∀ x ∈ E, ∀ w : V, G.Adj x w → w ∈ E ∨ w ∈ S := fun x hx w hxw => by
    rcases hsep x hx w hxw with h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Finset.mem_insert_self _ _)
    · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨q1, q2, s1, s2, P1, P2, hq1Q, hq2Q, hq12, hs1S, hs2S, hs12,
    hP1p, hP2p, hPdj, hP1E, hP2E, hP1Q, hP2Q⟩ :=
    comp_menger2_to_sep G h2c E S VQ hdisj hVQE hVQ_card hS_card hsepS
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq1Q
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq2Q
  have hij : i ≠ j := fun h => hq12 (congrArg f h)
  have hP1Q' : ∀ w ∈ P1.support, (∃ t : Fin L, w = f t) → w = f i := fun w hw ⟨t, ht⟩ =>
    hP1Q w hw (ht ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  have hP2Q' : ∀ w ∈ P2.support, (∃ t : Fin L, w = f t) → w = f j := fun w hw ⟨t, ht⟩ =>
    hP2Q w hw (ht ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs1S hs2S
  rcases hs1S with rfl | rfl
  · have hs2v : s2 = v := hs2S.resolve_left hs12.symm
    subst hs2v
    obtain ⟨P, hPp, hPsup, hPl5, _⟩ :=
      glue_paths_to_cycle hbip hL4 hLev f hfinj hfstep hfE huE hvE huv hij P1 P2 hP1p hP2p hPdj hP1E hP2E hP1Q' hP2Q'
    exact ⟨P, hPp, hPl5 hcol_uv, hPsup⟩
  · have hs2u : s2 = u := hs2S.resolve_right hs12.symm
    subst hs2u
    obtain ⟨P, hPp, hPsup, hPl5, _⟩ :=
      glue_paths_to_cycle hbip hL4 hLev f hfinj hfstep hfE huE hvE huv hij.symm P2 P1 hP2p hP1p
        (fun w h1 h2 => hPdj w h2 h1) hP2E hP1E hP2Q' hP1Q'
    exact ⟨P, hPp, hPl5 hcol_uv, hPsup⟩

/-! ### Part 3: Sublemma 3.2 (Same-Side 2-Cut Star Characterization) -/

private lemma sublemma_3_2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Bool) (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (hdeg : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (u v : V) (huv : u ≠ v) (hcol_uv : col u = col v)
    (D : Finset V) (hDne : D.Nonempty) (huD : u ∉ D) (hvD : v ∉ D)
    (hDconn : (G.induce (D : Set V)).Connected)
    (hsepD : ∀ x ∈ D, ∀ w : V, G.Adj x w → w ∈ D ∨ w = u ∨ w = v)
    (hno6 : ¬ ∃ P : G.Walk u v, P.IsPath ∧ 6 ≤ P.length ∧ ∀ w ∈ P.support, w ∈ D ∨ w = u ∨ w = v) :
    ∃ x ∈ D, col x = col u ∧
      (∀ z ∈ D, col z = col u → z = x) ∧
      3 ≤ (D.filter fun y => col y ≠ col u).card ∧
      (∀ y ∈ D, col y ≠ col u →
        G.Adj u y ∧ G.Adj v y ∧ G.Adj x y ∧ ∀ w : V, G.Adj y w → w = u ∨ w = v ∨ w = x) := by
  let c0 := col u
  let X : Finset V := D.filter fun w => col w = c0
  let Y : Finset V := D.filter fun w => col w ≠ c0
  have hXne : X.Nonempty := by
    by_contra hXe
    rw [Finset.not_nonempty_iff_eq_empty] at hXe
    obtain ⟨y, hyD⟩ := hDne
    have hsub : Finset.univ.filter (G.Adj y) ⊆ {u, v} := by
      intro w hw
      have hyw : G.Adj y w := (Finset.mem_filter.mp hw).2
      rcases hsepD y hyD w hyw with hwD | rfl | rfl
      · exfalso
        have hy_c0 : col y ≠ c0 := fun h => by
          have : y ∈ X := Finset.mem_filter.mpr ⟨hyD, h⟩
          rw [hXe] at this; exact Finset.notMem_empty _ this
        have hw_c0 : col w = c0 := by
          have h1 := hbip y w hyw
          cases ha : col y <;> cases hb : col w <;> cases hc : c0 <;> simp_all
        have : w ∈ X := Finset.mem_filter.mpr ⟨hwD, hw_c0⟩
        rw [hXe] at this; exact Finset.notMem_empty _ this
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair huv] at hle
    have := hdeg y
    omega
  -- Prove `X.card ≤ 1` by contradiction!
  have hXle1 : X.card ≤ 1 := by
    by_contra hXgt
    have hX2 : 2 ≤ X.card := by omega
    obtain ⟨a, haX, b, hbX, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have haD : a ∈ D := (Finset.mem_filter.mp haX).1
    have hbD : b ∈ D := (Finset.mem_filter.mp hbX).1
    obtain ⟨Wab⟩ := hDconn.preconnected ⟨a, haD⟩ ⟨b, hbD⟩
    let Pab := Wab.toPath.1
    have hPab_p : Pab.IsPath := Wab.toPath.2
    -- Extract `x1 - y0 - x2` with `x1, x2 ∈ X`, `x1 ≠ x2`, `y0 ∈ Y` from the first 2 steps of `Pab`!
    have hcherry : ∃ (x1 x2 y0 : V), x1 ∈ X ∧ x2 ∈ X ∧ x1 ≠ x2 ∧ y0 ∈ Y ∧ G.Adj x1 y0 ∧ G.Adj y0 x2 := by
      cases hPab_eq : Pab with
      | nil => exact (hab rfl).elim
      | @cons _ p1 _ h01 rest =>
        cases hrest_eq : rest with
        | nil =>
          have h1 := hbip a b h01
          have ha_c := (Finset.mem_filter.mp haX).2
          have hb_c := (Finset.mem_filter.mp hbX).2
          exact (h1 (ha_c.trans hb_c.symm)).elim
        | @cons _ p2 _ h12 rest2 =>
          have hnd := hPab_p.support_nodup
          rw [hPab_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          have hap2 : a ≠ p2.1 := fun h => by
            have hmem : (⟨a, haD⟩ : {x : V // x ∈ D}) ∈ rest.support := by
              rw [hrest_eq, SimpleGraph.Walk.support_cons, List.mem_cons]
              right
              have : (⟨a, haD⟩ : {x : V // x ∈ D}) = p2 := Subtype.ext h
              rw [this]; exact SimpleGraph.Walk.start_mem_support rest2
            exact hnd.1 hmem
          have hp1Y : p1.1 ∈ Y := Finset.mem_filter.mpr ⟨p1.2, by
            have := hbip a p1.1 h01
            rw [(Finset.mem_filter.mp haX).2] at this
            exact this.symm⟩
          have hp2X : p2.1 ∈ X := Finset.mem_filter.mpr ⟨p2.2, by
            have h1 := hbip a p1.1 h01
            have h2 := hbip p1.1 p2.1 h12
            have ha_c := (Finset.mem_filter.mp haX).2
            exact (bool_eq_of_ne_left h1 h2).symm.trans ha_c⟩
          exact ⟨a, p2.1, p1.1, haX, hp2X, hap2, hp1Y, h01, h12⟩
    obtain ⟨x1, x2, y0, hx1X, hx2X, hx12, hy0Y, hx1y0, hy0x2⟩ := hcherry
    have hx1D : x1 ∈ D := (Finset.mem_filter.mp hx1X).1
    have hx2D : x2 ∈ D := (Finset.mem_filter.mp hx2X).1
    have hy0D : y0 ∈ D := (Finset.mem_filter.mp hy0Y).1
    have hx1_c : col x1 = c0 := (Finset.mem_filter.mp hx1X).2
    have hx2_c : col x2 = c0 := (Finset.mem_filter.mp hx2X).2
    have hy0_c : col y0 ≠ c0 := (Finset.mem_filter.mp hy0Y).2
    have hx1y0_ne : x1 ≠ y0 := hx1y0.ne
    have hx2y0_ne : x2 ≠ y0 := hy0x2.ne.symm
    have huy0_ne : u ≠ y0 := fun h => huD (h ▸ hy0D)
    have hvy0_ne : v ≠ y0 := fun h => hvD (h ▸ hy0D)
    let D' : Finset V := insert u (insert v D)
    let H0 := G.induce ((D'.erase y0 : Finset V) : Set V)
    let x1' : {w : V // w ∈ D'.erase y0} := ⟨x1, Finset.mem_erase.mpr ⟨hx1y0_ne, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx1D)⟩⟩
    let x2' : {w : V // w ∈ D'.erase y0} := ⟨x2, Finset.mem_erase.mpr ⟨hx2y0_ne, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx2D)⟩⟩
    let u' : {w : V // w ∈ D'.erase y0} := ⟨u, Finset.mem_erase.mpr ⟨huy0_ne, Finset.mem_insert_self _ _⟩⟩
    let v' : {w : V // w ∈ D'.erase y0} := ⟨v, Finset.mem_erase.mpr ⟨hvy0_ne, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
    -- Check whether `H0` has a 1-vertex separator between `{x1', x2'}` and `{u', v'}`!
    by_cases hno1 : ∀ z : {w : V // w ∈ D'.erase y0},
        ∃ (p q : {w : {z : V // z ∈ D'.erase y0} // w ≠ z}),
          (p.1 = x1' ∨ p.1 = x2') ∧ (q.1 = u' ∨ q.1 = v') ∧ (H0.induce {w | w ≠ z}).Reachable p q
    · -- Case A: No 1-vertex separator in `D' - y0` -> `menger2` gives 2 disjoint paths -> length >= 6!
      have glueA : ∀ {a1 a2 : {w : V // w ∈ D'.erase y0}}
          (P1 : H0.Walk a1 u') (P2 : H0.Walk a2 v'),
          P1.IsPath → P2.IsPath → (∀ w ∈ P1.support, w ∉ P2.support) →
          col a1.1 = c0 → col a2.1 = c0 → a1.1 ∈ D → a2.1 ∈ D → G.Adj a1.1 y0 → G.Adj y0 a2.1 →
          False := by
        intro a1 a2 P1 P2 hP1p hP2p hdj ha1c ha2c ha1D ha2D ha1y hy2a
        let hom : H0 →g G := ⟨Subtype.val, fun h => h⟩
        let Q1 : G.Walk u a1.1 := (P1.map hom).reverse
        let Q2 : G.Walk a2.1 v := P2.map hom
        have hQ1p : Q1.IsPath := SimpleGraph.Walk.IsPath.reverse (by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact hP1p.support_nodup.map Subtype.val_injective)
        have hQ2p : Q2.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact hP2p.support_nodup.map Subtype.val_injective
        have hy0_not_Q1 : y0 ∉ Q1.support := by
          intro h; simp only [Q1, SimpleGraph.Walk.support_reverse, List.mem_reverse,
            SimpleGraph.Walk.support_map, List.mem_map] at h
          obtain ⟨w, _, hw⟩ := h; exact (Finset.mem_erase.mp w.2).1 hw
        have hy0_not_Q2 : y0 ∉ Q2.support := by
          intro h; simp only [Q2, SimpleGraph.Walk.support_map, List.mem_map] at h
          obtain ⟨w, _, hw⟩ := h; exact (Finset.mem_erase.mp w.2).1 hw
        have hQdj : ∀ w ∈ Q1.support, w ∉ Q2.support := by
          intro w hw1 hw2
          simp only [Q1, Q2, SimpleGraph.Walk.support_reverse, List.mem_reverse,
            SimpleGraph.Walk.support_map, List.mem_map] at hw1 hw2
          obtain ⟨w1, hw1', rfl⟩ := hw1; obtain ⟨w2, hw2', heq⟩ := hw2
          exact hdj w1 hw1' (Subtype.ext heq ▸ hw2')
        let R2 : G.Walk a1.1 v := SimpleGraph.Walk.cons ha1y (SimpleGraph.Walk.cons hy2a Q2)
        have ha1_not_Q2 : a1.1 ∉ Q2.support := hQdj a1.1 (SimpleGraph.Walk.end_mem_support Q1)
        have hR2p : R2.IsPath := SimpleGraph.Walk.IsPath.cons
          (SimpleGraph.Walk.IsPath.cons hQ2p hy0_not_Q2) (by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons]
            rintro (h | h)
            · exact ha1y.ne h
            · exact ha1_not_Q2 h)
        let Ptot : G.Walk u v := Q1.append R2
        have hPtot_p : Ptot.IsPath := append_isPath_of_disj Q1 R2 hQ1p hR2p fun w hw1 hw2 => by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw2
          rcases hw2 with rfl | hw2'
          · rfl
          · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw2'
            rcases hw2' with rfl | hw2''
            · exact (hy0_not_Q1 hw1).elim
            · exact (hQdj w hw1 hw2'').elim
        have hQ1_ge2 : 2 ≤ Q1.length := walk_len_ge_two_of_ne_same_col hbip Q1 (fun h => huD (h ▸ ha1D)) ha1c.symm
        have hQ2_ge2 : 2 ≤ Q2.length := walk_len_ge_two_of_ne_same_col hbip Q2 (fun h => hvD (h ▸ ha2D)) (ha2c.trans hcol_uv)
        have hPtot_len : 6 ≤ Ptot.length := by
          simp only [Ptot, R2, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
          omega
        have hPtot_sup : ∀ w ∈ Ptot.support, w ∈ D ∨ w = u ∨ w = v := by
          intro w hw
          rcases List.mem_append.mp (SimpleGraph.Walk.support_append Q1 R2 ▸ hw) with h1 | h2
          · simp only [Q1, SimpleGraph.Walk.support_reverse, List.mem_reverse,
              SimpleGraph.Walk.support_map, List.mem_map] at h1
            obtain ⟨z, _, rfl⟩ := h1
            have hz := (Finset.mem_erase.mp z.2).2
            simp only [D', Finset.mem_insert] at hz
            rcases hz with hzu | hzv | hzD
            · exact Or.inr (Or.inl hzu)
            · exact Or.inr (Or.inr hzv)
            · exact Or.inl hzD
          · simp only [R2, SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons] at h2
            rcases h2 with rfl | h2'
            · exact Or.inl hy0D
            · simp only [Q2, SimpleGraph.Walk.support_map, List.mem_map] at h2'
              obtain ⟨z, _, rfl⟩ := h2'
              have hz := (Finset.mem_erase.mp z.2).2
              simp only [D', Finset.mem_insert] at hz
              rcases hz with hzu | hzv | hzD
              · exact Or.inr (Or.inl hzu)
              · exact Or.inr (Or.inr hzv)
              · exact Or.inl hzD
        exact hno6 ⟨Ptot, hPtot_p, hPtot_len, hPtot_sup⟩
      rcases menger2 H0 x1' x2' u' v' (fun h => hx12 (congrArg Subtype.val h))
          (fun h => huv (congrArg Subtype.val h)) hno1 with
        ⟨P1, P2, hP1, hP2, hdj⟩ | ⟨P1, P2, hP1, hP2, hdj⟩
      · exact glueA P1 P2 hP1 hP2 hdj hx1_c hx2_c hx1D hx2D hx1y0 hy0x2
      · exact glueA P2 P1 hP2 hP1 (fun w h1 h2 => hdj w h2 h1) hx2_c hx1_c hx2D hx1D hy0x2.symm hx1y0.symm
    · -- Case B: There IS a 1-vertex separator `w ∈ D' \ {y0}` between `{x1, x2}` and `{u, v}` in `D' - y0`!
      push_neg at hno1
      obtain ⟨w', hw'_sep⟩ := hno1
      let w := w'.1
      have hwy0 : w ≠ y0 := (Finset.mem_erase.mp w'.2).1
      -- Pick `x0 ∈ {x1, x2}` with `x0 ≠ w`.
      obtain ⟨x0, hx0_eq, hx0w⟩ : ∃ x0 : {z : V // z ∈ D'.erase y0}, (x0 = x1' ∨ x0 = x2') ∧ x0 ≠ w' := by
        by_cases h : x1' = w'
        · exact ⟨x2', Or.inr rfl, fun h2 => hx12 (congrArg Subtype.val (h.trans h2.symm))⟩
        · exact ⟨x1', Or.inl rfl, h⟩
      have hx0D : x0.1 ∈ D := by rcases hx0_eq with rfl | rfl <;> assumption
      have hx0c : col x0.1 = c0 := by rcases hx0_eq with rfl | rfl <;> assumption
      -- Define `E` as the connected component of `x0` in `H0 - w'`, restricted to `V`.
      let E : Finset V := D.filter fun z =>
        ∃ (hz' : z ∈ D'.erase y0) (hzw : (⟨z, hz'⟩ : {a : V // a ∈ D'.erase y0}) ≠ w'),
          (H0.induce {a | a ≠ w'}).Reachable ⟨x0, hx0w⟩ ⟨⟨z, hz'⟩, hzw⟩
      have hx0E : x0.1 ∈ E := Finset.mem_filter.mpr ⟨hx0D, x0.2, hx0w, SimpleGraph.Reachable.refl _⟩
      have hEne : E.Nonempty := ⟨x0.1, hx0E⟩
      have hED : E ⊆ D := Finset.filter_subset _ _
      have hwE : w ∉ E := fun h => by
        obtain ⟨_, _, hzw, _⟩ := Finset.mem_filter.mp h; exact hzw (Subtype.ext rfl)
      have hy0E : y0 ∉ E := fun h => by
        obtain ⟨_, hz', _, _⟩ := Finset.mem_filter.mp h; exact (Finset.mem_erase.mp hz').1 rfl
      have huE : u ∉ E := fun h => huD (hED h)
      have hvE : v ∉ E := fun h => hvD (hED h)
      -- Key boundary property: every neighbor of `z ∈ E` lies in `E ∪ {w, y0}`!
      have hsepE : ∀ z ∈ E, ∀ t : V, G.Adj z t → t ∈ E ∨ t = w ∨ t = y0 := by
        intro z hzE t hzt
        by_cases htw : t = w
        · exact Or.inr (Or.inl htw)
        by_cases hty : t = y0
        · exact Or.inr (Or.inr hty)
        obtain ⟨hzD, hz', hzw, hrz⟩ := Finset.mem_filter.mp hzE
        rcases hsepD z hzD t hzt with htD | rfl | rfl
        · left
          have ht' : t ∈ D'.erase y0 := Finset.mem_erase.mpr ⟨hty, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htD)⟩
          have htw' : (⟨t, ht'⟩ : {a : V // a ∈ D'.erase y0}) ≠ w' := fun h => htw (congrArg Subtype.val h)
          exact Finset.mem_filter.mpr ⟨htD, ht', htw',
            hrz.trans (SimpleGraph.Adj.reachable (show (H0.induce {a | a ≠ w'}).Adj ⟨⟨z, hz'⟩, hzw⟩ ⟨⟨t, ht'⟩, htw'⟩ from hzt))⟩
        · exfalso
          have huw' : u' ≠ w' := fun h => htw (congrArg Subtype.val h)
          exact hw'_sep ⟨x0, hx0w⟩ ⟨u', huw'⟩ hx0_eq (Or.inl rfl)
            (hrz.trans (SimpleGraph.Adj.reachable (show (H0.induce {a | a ≠ w'}).Adj ⟨⟨z, hz'⟩, hzw⟩ ⟨u', huw'⟩ from hzt)))
        · exfalso
          have hvw' : v' ≠ w' := fun h => htw (congrArg Subtype.val h)
          exact hw'_sep ⟨x0, hx0w⟩ ⟨v', hvw'⟩ hx0_eq (Or.inr rfl)
            (hrz.trans (SimpleGraph.Adj.reachable (show (H0.induce {a | a ≠ w'}).Adj ⟨⟨z, hz'⟩, hzw⟩ ⟨v', hvw'⟩ from hzt)))
      have hsepE_S : ∀ z ∈ E, ∀ t : V, G.Adj z t → t ∈ E ∨ t ∈ ({w, y0} : Finset V) := fun z hz t hzt => by
        rcases hsepE z hz t hzt with h | rfl | rfl
        · exact Or.inl h
        · exact Or.inr (Finset.mem_insert_self _ _)
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      -- Helper for Subcase B1 (`w = u` or `w = v`, symmetric!):
      have handle_w_end : ∀ (a b : V), (a = u ∧ b = v) ∨ (a = v ∧ b = u) → w = a → False := by
        intro a b hab hwa
        have hab_ne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
        have ha_c : col a = c0 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hcol_uv.symm]
        have hay0_col : col a ≠ col y0 := by rw [ha_c]; exact hy0_c.symm
        have haE : a ∉ E := hwa ▸ hwE
        have hsepE_a : ∀ z ∈ E, ∀ t : V, G.Adj z t → t ∈ E ∨ t = a ∨ t = y0 := fun z hz t hzt => hwa ▸ hsepE z hz t hzt
        obtain ⟨Q, hQp, hQ5, hQsup⟩ := sublemma_3_1 G col hbip h2c hdeg a y0 hay0_col E hEne haE hy0E hsepE_a
        -- In `G - a`, take a simple path from `y0` to `b`, truncated at its first hit of `{u, v}` (which must be `b`).
        have hy0_nea : y0 ≠ a := hwa ▸ hwy0.symm
        obtain ⟨W⟩ := (h2c.2 a).preconnected ⟨y0, hy0_nea⟩ ⟨b, hab_ne.symm⟩
        let homa : G.induce {z | z ≠ a} →g G := ⟨Subtype.val, fun h => h⟩
        let R0 := (W.toPath.1).map homa
        have hR0p : R0.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact W.toPath.2.support_nodup.map Subtype.val_injective
        have ha_not_R0 : a ∉ R0.support := by
          intro h; rw [SimpleGraph.Walk.support_map, List.mem_map] at h
          obtain ⟨z, _, hz⟩ := h; exact z.2 hz
        have hbUV : b ∈ ({u, v} : Finset V) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        obtain ⟨b1, hb1UV, R_raw, hR_raw_p, hR_raw_sub, hR_raw_hit⟩ := path_truncate_first_hit R0 hR0p {u, v} hbUV
        have hb1_eq : b1 = b := by
          have hb1_nea : b1 ≠ a := fun h => ha_not_R0 (h ▸ hR_raw_sub b1 (SimpleGraph.Walk.end_mem_support R_raw))
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hb1UV <;> tauto
        let R : G.Walk y0 b := R_raw.copy rfl hb1_eq
        have hRp : R.IsPath := walk_copy_isPath R_raw hR_raw_p rfl hb1_eq
        have hRsub : ∀ z ∈ R.support, z ∈ R0.support := fun z hz => hR_raw_sub z (by simpa [R] using hz)
        have hRhit : ∀ z ∈ R.support, z ∈ ({u, v} : Finset V) → z = b := fun z hz hzUV =>
          (hR_raw_hit z (by simpa [R] using hz) hzUV).trans hb1_eq
        have ha_not_R : a ∉ R.support := fun h => ha_not_R0 (hRsub a h)
        have hb_notE : b ∉ E := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hR_noE : ∀ z ∈ R.support, z ∉ E := by
          intro z hz hzE
          obtain ⟨R1, R2, _, _, _, _, hR2sub, hR12⟩ := path_split_at R hRp hz
          obtain ⟨s, hsR2, hsS⟩ := walk_exit_sep hsepE_S R2 hzE hb_notE
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
          rcases hsS with hsw | hsy
          · exact ha_not_R (by rw [← hwa, ← hsw]; exact hR2sub s hsR2)
          · have : y0 = z := hR12 y0 (SimpleGraph.Walk.start_mem_support R1) (hsy ▸ hsR2)
            exact hy0E (this ▸ hzE)
        have hsepD_UV : ∀ p ∈ D, ∀ q : V, G.Adj p q → q ∈ D ∨ q ∈ ({u, v} : Finset V) := fun p hp q hpq => by
          rcases hsepD p hp q hpq with h | rfl | rfl
          · exact Or.inl h
          · exact Or.inr (Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hR_inD : ∀ z ∈ R.support, z ∈ D ∨ z = b := path_stays_in_comp hsepD_UV R hRp hy0D hRhit
        let Ptot : G.Walk a b := Q.append R
        have hPtot_p : Ptot.IsPath := append_isPath_of_disj Q R hQp hRp fun z hzQ hzR => by
          rcases hQsup z hzQ with hzE | hza | hzy
          · exact (hR_noE z hzR hzE).elim
          · exact (ha_not_R (hza ▸ hzR)).elim
          · exact hzy
        have hR_ge1 : 1 ≤ R.length := walk_len_ge_one_of_ne R (fun h => by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hvD (h ▸ hy0D); exact huD (h ▸ hy0D)])
        have hPtot_len : 6 ≤ Ptot.length := by simp [Ptot]; omega
        have hPtot_sup : ∀ z ∈ Ptot.support, z ∈ D ∨ z = u ∨ z = v := by
          intro z hz
          rcases List.mem_append.mp (SimpleGraph.Walk.support_append Q R ▸ hz) with h1 | h2
          · rcases hQsup z h1 with hzE | hza | hzy
            · exact Or.inl (hED hzE)
            · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl hza)
              · exact Or.inr (Or.inr hza)
            · exact Or.inl (hzy ▸ hy0D)
          · rcases hR_inD z (List.mem_of_mem_tail h2) with hzD | hzb
            · exact Or.inl hzD
            · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr hzb)
              · exact Or.inr (Or.inl hzb)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno6 ⟨Ptot, hPtot_p, hPtot_len, hPtot_sup⟩
        · exact hno6 ⟨Ptot.reverse, SimpleGraph.Walk.IsPath.reverse hPtot_p,
            by simpa using hPtot_len, fun z hz => hPtot_sup z (by simpa [SimpleGraph.Walk.support_reverse] using hz)⟩
      -- Now split on `w ∈ {u, v}` vs `w ∈ D`!
      have hw_mem : w = u ∨ w = v ∨ w ∈ D := by
        have h := (Finset.mem_erase.mp w'.2).2
        simp only [D', Finset.mem_insert] at h
        exact h
      rcases hw_mem with hwu | hwv | hwD
      · exact handle_w_end u v (Or.inl ⟨rfl, rfl⟩) hwu
      · exact handle_w_end v u (Or.inr ⟨rfl, rfl⟩) hwv
      · -- `w ∈ D`! Both Subcase B2 (`col w = c0`) and Subcase B3 (`col w ≠ c0`) use `outside_comp_menger2`!
        let S : Finset V := {w, y0}
        let T : Finset V := {u, v}
        have hdisjS : Disjoint E S := by
          rw [Finset.disjoint_right]; intro z hz
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hdisjT : Disjoint E T := by
          rw [Finset.disjoint_right]; intro z hz
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        obtain ⟨s1, s2, t1, t2, P1, P2, hs1S, hs2S, hs12, ht1T, ht2T, ht12,
          hP1p, hP2p, hPdj, hP1noE, hP2noE, _, hP1T, _, hP2T⟩ :=
          outside_comp_menger2 G h2c E S T hdisjS hdisjT (by rw [Finset.card_pair hwy0])
            (by rw [Finset.card_pair huv]) hsepE_S
        have hsepD_T : ∀ p ∈ D, ∀ q : V, G.Adj p q → q ∈ D ∨ q ∈ T := fun p hp q hpq => by
          rcases hsepD p hp q hpq with h | rfl | rfl
          · exact Or.inl h
          · exact Or.inr (Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs1D : s1 ∈ D := by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs1S; rcases hs1S with rfl | rfl <;> assumption
        have hs2D : s2 ∈ D := by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs2S; rcases hs2S with rfl | rfl <;> assumption
        have hP1inD : ∀ z ∈ P1.support, z ∈ D ∨ z = u ∨ z = v := fun z hz => by
          rcases path_stays_in_comp hsepD_T P1 hP1p hs1D hP1T z hz with h | rfl
          · exact Or.inl h
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht1T
            rcases ht1T with h1 | h2
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
        have hP2inD : ∀ z ∈ P2.support, z ∈ D ∨ z = u ∨ z = v := fun z hz => by
          rcases path_stays_in_comp hsepD_T P2 hP2p hs2D hP2T z hz with h | rfl
          · exact Or.inl h
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht2T
            rcases ht2T with h1 | h2
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
        -- Produce a `(w, y0)`-path `Q` internally in `E` with length >= 5 (if `col w = c0`) or >= 4 (if `col w ≠ c0`).
        have hQ_ex : ∃ Q : G.Walk s1 s2, Q.IsPath ∧
            (∀ z ∈ Q.support, z ∈ E ∨ z = s1 ∨ z = s2) ∧
            6 ≤ P1.length + Q.length + P2.length := by
          have hP1_ge1 : 1 ≤ P1.length := walk_len_ge_one_of_ne P1 fun h => by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht1T
            rcases ht1T with rfl | rfl <;> [exact huD (h ▸ hs1D); exact hvD (h ▸ hs1D)]
          have hP2_ge1 : 1 ≤ P2.length := walk_len_ge_one_of_ne P2 fun h => by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht2T
            rcases ht2T with rfl | rfl <;> [exact huD (h ▸ hs2D); exact hvD (h ▸ hs2D)]
          by_cases hwc : col w = c0
          · -- Subcase B2: `col w = c0 ≠ col y0`, so Sublemma 3.1 gives length `>= 5`!
            have hwy_col : col w ≠ col y0 := by rw [hwc]; exact hy0_c.symm
            obtain ⟨Q0, hQ0p, hQ05, hQ0sup⟩ := sublemma_3_1 G col hbip h2c hdeg w y0 hwy_col E hEne hwE hy0E hsepE
            -- Also whichever of `P1, P2` starts at `w` connects same-color vertices (`col w = c0 = col t_i`), so has length >= 2!
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs1S hs2S
            rcases hs1S with rfl | rfl
            · have hs2y : s2 = y0 := hs2S.resolve_left hs12.symm
              subst hs2y
              refine ⟨Q0, hQ0p, hQ0sup, by omega⟩
            · have hs2w : s2 = w := hs2S.resolve_right hs12.symm
              subst hs2w
              refine ⟨Q0.reverse, SimpleGraph.Walk.IsPath.reverse hQ0p, fun z hz => ?_, by simp; omega⟩
              rcases hQ0sup z (by simpa [SimpleGraph.Walk.support_reverse] using hz) with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)
          · -- Subcase B3: `col w ≠ c0`, so `col w = col y0`. Since `x0 ∈ E` has `col x0 = c0` and `deg >= 3`,
            -- `x0` has a neighbor `y' ∈ E` (with `col y' = col w = col y0`). Apply `comp_fan2_to_sep` from `y'` to `{w, y0}`!
            have hy'_ex : ∃ y' ∈ E, G.Adj x0.1 y' := by
              by_contra hno; push Not at hno
              have hsub : Finset.univ.filter (G.Adj x0.1) ⊆ S := by
                intro z hz
                have hadj := (Finset.mem_filter.mp hz).2
                rcases hsepE_S x0.1 hx0E z hadj with hzE | hzS
                · exact (hno z hzE hadj).elim
                · exact hzS
              have hle := Finset.card_le_card hsub
              rw [Finset.card_pair hwy0] at hle
              have := hdeg x0.1; omega
            obtain ⟨y', hy'E, hx0y'⟩ := hy'_ex
            have hy'c : col y' ≠ c0 := by
              have := hbip x0.1 y' hx0y'; rw [hx0c] at this; exact this.symm
            obtain ⟨r1, r2, F1, F2, hr1S, hr2S, hr12, hF1p, hF2p, hFdj, hF1E, hF2E⟩ :=
              comp_fan2_to_sep G h2c E S hdisjS (by rw [Finset.card_pair hwy0]) hsepE_S y' hy'E
            have hr1_c : col r1 ≠ c0 := by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr1S
              rcases hr1S with rfl | rfl <;> assumption
            have hr2_c : col r2 ≠ c0 := by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr2S
              rcases hr2S with rfl | rfl <;> assumption
            have hcol_y'r1 : col y' = col r1 := bool_eq_of_ne_left hy'c hr1_c.symm
            have hcol_y'r2 : col y' = col r2 := bool_eq_of_ne_left hy'c hr2_c.symm
            have hF1_ge2 : 2 ≤ F1.length := walk_len_ge_two_of_ne_same_col hbip F1
              (fun h => Finset.disjoint_left.mp hdisjS hy'E (h ▸ hr1S)) hcol_y'r1
            have hF2_ge2 : 2 ≤ F2.length := walk_len_ge_two_of_ne_same_col hbip F2
              (fun h => Finset.disjoint_left.mp hdisjS hy'E (h ▸ hr2S)) hcol_y'r2
            let Q0 : G.Walk r1 r2 := F1.reverse.append F2
            have hQ0p : Q0.IsPath := append_isPath_of_disj F1.reverse F2 (SimpleGraph.Walk.IsPath.reverse hF1p) hF2p fun z hz1 hz2 =>
              hFdj z (by simpa [SimpleGraph.Walk.support_reverse] using hz1) hz2
            have hQ0l : 4 ≤ Q0.length := by simp [Q0]; omega
            have hQ0sup : ∀ z ∈ Q0.support, z ∈ E ∨ z = r1 ∨ z = r2 := by
              intro z hz
              rcases List.mem_append.mp (SimpleGraph.Walk.support_append F1.reverse F2 ▸ hz) with h1 | h2
              · rcases hF1E z (by simpa [SimpleGraph.Walk.support_reverse] using h1) with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · rcases hF2E z (List.mem_of_mem_tail h2) with h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
            have hmatch : (r1 = s1 ∧ r2 = s2) ∨ (r1 = s2 ∧ r2 = s1) := by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr1S hr2S hs1S hs2S
              rcases hr1S with rfl | rfl
              · have hr2y : r2 = y0 := hr2S.resolve_left hr12.symm
                subst hr2y
                rcases hs1S with rfl | rfl
                · exact Or.inl ⟨rfl, (hs2S.resolve_left hs12.symm).symm⟩
                · exact Or.inr ⟨(hs2S.resolve_right hs12.symm).symm, rfl⟩
              · have hr2w : r2 = w := hr2S.resolve_right hr12.symm
                subst hr2w
                rcases hs1S with rfl | rfl
                · exact Or.inr ⟨(hs2S.resolve_left hs12.symm).symm, rfl⟩
                · exact Or.inl ⟨rfl, (hs2S.resolve_right hs12.symm).symm⟩
            rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Q0, hQ0p, hQ0sup, by omega⟩
            · refine ⟨Q0.reverse, SimpleGraph.Walk.IsPath.reverse hQ0p, fun z hz => ?_, by simp; omega⟩
              rcases hQ0sup z (by simpa [SimpleGraph.Walk.support_reverse] using hz) with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)
        obtain ⟨Q, hQp, hQsup, hlen6⟩ := hQ_ex
        -- Glue `P1.reverse : t1 → s1`, `Q : s1 → s2`, `P2 : s2 → t2` into a `(t1, t2)`-path of length >= 6!
        have hP1r_Q : (P1.reverse.append Q).IsPath := append_isPath_of_disj P1.reverse Q
          (SimpleGraph.Walk.IsPath.reverse hP1p) hQp fun z hz1 hzQ => by
            have hz1' : z ∈ P1.support := by simpa [SimpleGraph.Walk.support_reverse] using hz1
            rcases hQsup z hzQ with hzE | rfl | rfl
            · exact (hP1noE z hz1' hzE).elim
            · rfl
            · exact (hPdj z hz1' (SimpleGraph.Walk.start_mem_support P2)).elim
        let Ptot : G.Walk t1 t2 := (P1.reverse.append Q).append P2
        have hPtot_p : Ptot.IsPath := append_isPath_of_disj (P1.reverse.append Q) P2 hP1r_Q hP2p fun z hz1 hz2 => by
          rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1.reverse Q ▸ hz1) with h1 | hQ
          · exact (hPdj z (by simpa [SimpleGraph.Walk.support_reverse] using h1) hz2).elim
          · rcases hQsup z (List.mem_of_mem_tail hQ) with hzE | hzs1 | hzs2
            · exact (hP2noE z hz2 hzE).elim
            · exact (hPdj s1 (SimpleGraph.Walk.start_mem_support P1) (hzs1 ▸ hz2)).elim
            · exact hzs2
        have hPtot_len : 6 ≤ Ptot.length := by
          simp only [Ptot, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          exact hlen6
        have hPtot_sup : ∀ z ∈ Ptot.support, z ∈ D ∨ z = u ∨ z = v := by
          intro z hz
          rcases List.mem_append.mp (SimpleGraph.Walk.support_append (P1.reverse.append Q) P2 ▸ hz) with h1 | h2
          · rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1.reverse Q ▸ h1) with hP1 | hQ
            · exact hP1inD z (by simpa [SimpleGraph.Walk.support_reverse] using hP1)
            · rcases hQsup z (List.mem_of_mem_tail hQ) with hzE | rfl | rfl
              · exact Or.inl (hED hzE)
              · exact Or.inl hs1D
              · exact Or.inl hs2D
          · exact hP2inD z (List.mem_of_mem_tail h2)
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht1T ht2T
        rcases ht1T with rfl | rfl
        · have ht2v : t2 = v := ht2T.resolve_left ht12.symm
          subst ht2v
          exact hno6 ⟨Ptot, hPtot_p, hPtot_len, hPtot_sup⟩
        · have ht2u : t2 = u := ht2T.resolve_right ht12.symm
          subst ht2u
          exact hno6 ⟨Ptot.reverse, SimpleGraph.Walk.IsPath.reverse hPtot_p,
            by simpa using hPtot_len, fun z hz => hPtot_sup z (by simpa [SimpleGraph.Walk.support_reverse] using hz)⟩
  -- Now `X.card = 1`! Extract the unique `x ∈ X` and finish!
  obtain ⟨x, hxX⟩ := hXne
  have hxD : x ∈ D := (Finset.mem_filter.mp hxX).1
  have hxc : col x = c0 := (Finset.mem_filter.mp hxX).2
  have hX_uniq : ∀ z ∈ D, col z = c0 → z = x := by
    intro z hzD hzc
    have hzX : z ∈ X := Finset.mem_filter.mpr ⟨hzD, hzc⟩
    by_contra hne
    have hsub : ({z, x} : Finset V) ⊆ X := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    omega
  -- Every neighbor of `x` in `G` has color `≠ c0` and lies in `D ∪ {u, v}`, hence lies in `Y`!
  have hY_ge3 : 3 ≤ Y.card := by
    have hsub : Finset.univ.filter (G.Adj x) ⊆ Y := by
      intro y hy
      have hxy := (Finset.mem_filter.mp hy).2
      have hyc : col y ≠ c0 := by have := hbip x y hxy; rw [hxc] at this; exact this.symm
      rcases hsepD x hxD y hxy with hyD | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hyD, hyc⟩
      · exact (hyc rfl).elim
      · exact (hyc hcol_uv.symm).elim
    have hle := Finset.card_le_card hsub
    have := hdeg x
    omega
  -- Every `y ∈ Y` has all neighbors in `{u, v, x}` and degree >= 3 -> adjacent to ALL THREE of `u, v, x`!
  refine ⟨x, hxD, hxc, hX_uniq, hY_ge3, fun y hyD hyc => ?_⟩
  have hNy_sub : Finset.univ.filter (G.Adj y) ⊆ {u, v, x} := by
    intro w hw
    have hyw := (Finset.mem_filter.mp hw).2
    have hwc : col w = c0 := bool_eq_of_ne_left (hbip y w hyw).symm hyc
    rcases hsepD y hyD w hyw with hwD | rfl | rfl
    · have : w = x := hX_uniq w hwD hwc
      subst this; simp
    · simp
    · simp
  have hux : u ≠ x := fun h => huD (h ▸ hxD)
  have hvx : v ≠ x := fun h => hvD (h ▸ hxD)
  have hcard3 : ({u, v, x} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hux]), Finset.card_pair hvx]
  have hNy_eq : Finset.univ.filter (G.Adj y) = {u, v, x} :=
    Finset.eq_of_subset_of_card_le hNy_sub (by rw [hcard3]; exact hdeg y)
  have hadj_u : G.Adj u y := ((Finset.mem_filter.mp (hNy_eq ▸ (by simp : u ∈ ({u, v, x} : Finset V)))).2).symm
  have hadj_v : G.Adj v y := ((Finset.mem_filter.mp (hNy_eq ▸ (by simp : v ∈ ({u, v, x} : Finset V)))).2).symm
  have hadj_x : G.Adj x y := ((Finset.mem_filter.mp (hNy_eq ▸ (by simp : x ∈ ({u, v, x} : Finset V)))).2).symm
  refine ⟨hadj_u, hadj_v, hadj_x, fun w hyw => ?_⟩
  have hw_mem : w ∈ ({u, v, x} : Finset V) := hNy_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw⟩
  simpa using hw_mem

/-! ### Part 4: Step 1 (Direct Existence of `C_8` without JacksonVZ) -/

/-- Gluing a path `P : f i -> f j` internally outside a cycle `f : Fin L -> V` with the longer arc
of `f` produces an even cycle of length `P.length + max d (L - d)`. -/
private lemma cycle_of_path_outside_cycle {V : Type*} {G : SimpleGraph V} {col : V → Bool}
    (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    (f : Fin L → V) (hinj : Function.Injective f) (hstep : ∀ t : Fin L, G.Adj (f t) (f (t + 1)))
    {i j : Fin L} (hij : i ≠ j)
    (P : G.Walk (f i) (f j)) (hPp : P.IsPath)
    (hPout : ∀ w ∈ P.support, (∃ t : Fin L, w = f t) → w = f i ∨ w = f j)
    (hlen4 : 4 ≤ P.length + max ((j.val + L - i.val) % L) (L - (j.val + L - i.val) % L)) :
    ∃ k : ℕ, 2 * k = P.length + max ((j.val + L - i.val) % L) (L - (j.val + L - i.val) % L) ∧
      2 ≤ k ∧ cycleGraph (2 * k) ⊑ G := by
  obtain ⟨_, _, Q1, Q2, hQ1p, hQ2p, hQ1l, hQ2l, hQ1V, hQ2V, _⟩ := cycle_two_arcs hL3 f hinj hstep i j hij
  let d := (j.val + L - i.val) % L
  have hex : ∃ Q : G.Walk (f i) (f j), Q.IsPath ∧ Q.length = max d (L - d) ∧
      (∀ w ∈ Q.support, ∃ t : Fin L, w = f t) := by
    by_cases hle : L - d ≤ d
    · exact ⟨Q1, hQ1p, by rw [hQ1l, max_eq_left hle], hQ1V⟩
    · exact ⟨Q2, hQ2p, by rw [hQ2l, max_eq_right (by omega)], hQ2V⟩
  obtain ⟨Q, hQp, hQl, hQV⟩ := hex
  have hdj : ∀ w ∈ P.support, w ∈ Q.support → w = f i ∨ w = f j := fun w hwP hwQ => hPout w hwP (hQV w hwQ)
  obtain ⟨k, hk2, hkge, hcyc⟩ := cycleGraph_of_two_int_disj_paths hbip (fun h => hij (hinj h)) P Q hPp hQp hdj (by omega)
  exact ⟨k, by omega, hkge, hcyc⟩

/-- Parity along a bipartite cycle `f : Fin L -> V` (`L` even): `col (f t) = col (f 0)` iff `t.val % 2 = 0`. -/
private lemma cycle_color_parity {V : Type*} {G : SimpleGraph V} {col : V → Bool}
    (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (f : Fin L → V) (hstep : ∀ t : Fin L, G.Adj (f t) (f (t + 1))) :
    ∀ k : ℕ, (hk : k < L) → (col (f ⟨k, hk⟩) = col (f 0) ↔ k % 2 = 0) := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have hk' : k < L := by omega
    have hprev := ih hk'
    have hsucc : (⟨k, hk'⟩ : Fin L) + 1 = ⟨k + 1, hk⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ L)]; simp [hk]
    have hadj : G.Adj (f ⟨k, hk'⟩) (f ⟨k + 1, hk⟩) := hsucc ▸ hstep ⟨k, hk'⟩
    have hne : col (f ⟨k, hk'⟩) ≠ col (f ⟨k + 1, hk⟩) := hbip _ _ hadj
    cases h0 : col (f 0) <;> cases h1 : col (f ⟨k, hk'⟩) <;> cases h2 : col (f ⟨k + 1, hk⟩) <;>
      simp_all <;> omega

private lemma cycle_color_eq_iff {V : Type*} {G : SimpleGraph V} {col : V → Bool}
    (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (f : Fin L → V) (hstep : ∀ t : Fin L, G.Adj (f t) (f (t + 1)))
    (i j : Fin L) : col (f i) = col (f j) ↔ i.val % 2 = j.val % 2 := by
  have hi := cycle_color_parity hbip hL3 f hstep i.val i.isLt
  have hj := cycle_color_parity hbip hL3 f hstep j.val j.isLt
  cases h0 : col (f 0) <;> cases h1 : col (f i) <;> cases h2 : col (f j) <;> simp_all <;> omega

/-- Extract an injective cyclic sequence `f : Fin L -> V` from `cycleGraph L ⊑ G` (`3 <= L`). -/
private lemma seq_of_cycleGraph {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L]
    (hL3 : 3 ≤ L) (hC : cycleGraph L ⊑ G) :
    ∃ f : Fin L → V, Function.Injective f ∧ ∀ t : Fin L, G.Adj (f t) (f (t + 1)) := by
  obtain ⟨copy⟩ := hC
  refine ⟨copy, copy.injective, fun t => ?_⟩
  apply copy.toHom.map_rel
  rw [SimpleGraph.cycleGraph_adj']
  right
  have hsub : (t + 1 : Fin L) - t = 1 := by abel
  rw [hsub, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]

/-- Component of `x` in `G - VC` (for `x ∉ VC`): connected, disjoint from `VC`, and separated by its attachment set `S`. -/
private lemma comp_outside_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (f : Fin L → V) (hinj : Function.Injective f)
    {x : V} (hxOut : x ∉ Finset.univ.image f) :
    let VC : Finset V := Finset.univ.image f
    let Out : Finset V := Finset.univ \ VC
    let D : Finset V := Out.filter fun u =>
      ∃ hu : u ∈ Out, (G.induce (Out : Set V)).Reachable ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxOut⟩⟩ ⟨u, hu⟩
    let I : Finset (Fin L) := Finset.univ.filter fun t => ∃ u ∈ D, G.Adj u (f t)
    x ∈ D ∧ Disjoint D VC ∧ (G.induce (D : Set V)).Connected ∧
    (∀ u ∈ D, ∀ w : V, G.Adj u w → w ∈ D ∨ w ∈ I.image f) ∧
    (∀ u ∈ D, ∀ w : V, G.Adj u w → w ∈ D ∨ w ∈ VC) ∧
    2 ≤ I.card := by
  intro VC Out D I
  have hxO : x ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxOut⟩
  have hxD : x ∈ D := Finset.mem_filter.mpr ⟨hxO, hxO, SimpleGraph.Reachable.refl _⟩
  have hDsub : D ⊆ Out := Finset.filter_subset _ _
  have hdisj : Disjoint D VC := by
    rw [Finset.disjoint_left]; intro u huD
    exact (Finset.mem_sdiff.mp (hDsub huD)).2
  have hDconn : (G.induce (D : Set V)).Connected := by
    haveI : Nonempty {u : V // u ∈ D} := ⟨⟨x, hxD⟩⟩
    have hto : ∀ u : {w : V // w ∈ D}, (G.induce (D : Set V)).Reachable ⟨x, hxD⟩ u := by
      intro u
      obtain ⟨_, huO, ⟨W⟩⟩ := Finset.mem_filter.mp u.2
      have hlift : ∀ {a b : {w : V // w ∈ Out}} (P : (G.induce (Out : Set V)).Walk a b),
          (G.induce (Out : Set V)).Reachable ⟨x, hxO⟩ a →
          ∃ (haD : a.1 ∈ D) (hbD : b.1 ∈ D), (G.induce (D : Set V)).Reachable ⟨a.1, haD⟩ ⟨b.1, hbD⟩ := by
        intro a b P
        induction P with
        | @nil q =>
          intro hq
          have hqD : q.1 ∈ D := Finset.mem_filter.mpr ⟨q.2, q.2, hq⟩
          exact ⟨hqD, hqD, SimpleGraph.Reachable.refl _⟩
        | @cons a1 a2 _ h12 _ ih =>
          intro ha1
          have ha1D : a1.1 ∈ D := Finset.mem_filter.mpr ⟨a1.2, a1.2, ha1⟩
          obtain ⟨ha2D, ha3D, hr⟩ := ih (ha1.trans (SimpleGraph.Adj.reachable h12))
          have hadj : (G.induce (D : Set V)).Adj ⟨a1.1, ha1D⟩ ⟨a2.1, ha2D⟩ := h12
          exact ⟨ha1D, ha3D, (SimpleGraph.Adj.reachable hadj).trans hr⟩
      obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _)
      exact hr
    exact SimpleGraph.Connected.mk fun a b => (hto a).symm.trans (hto b)
  have hsepS : ∀ u ∈ D, ∀ w : V, G.Adj u w → w ∈ D ∨ w ∈ I.image f := by
    intro u huD w huw
    by_cases hwVC : w ∈ VC
    · right
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwVC
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huD, huw⟩, rfl⟩
    · left
      have hwO : w ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwVC⟩
      obtain ⟨_, huO, hru⟩ := Finset.mem_filter.mp huD
      exact Finset.mem_filter.mpr ⟨hwO, hwO, hru.trans (SimpleGraph.Adj.reachable (show (G.induce (Out : Set V)).Adj ⟨u, huO⟩ ⟨w, hwO⟩ from huw))⟩
  have hsepVC : ∀ u ∈ D, ∀ w : V, G.Adj u w → w ∈ D ∨ w ∈ VC := fun u huD w huw => by
    rcases hsepS u huD w huw with h | h
    · exact Or.inl h
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  have hI2 : 2 ≤ I.card := by
    by_contra hlt
    have hI1 : I.card ≤ 1 := by omega
    have hz_ex : ∃ z0 : V, z0 ∈ VC ∧ (∀ t ∈ I, f t = z0) ∧ ∃ c0 ∈ VC, c0 ≠ z0 := by
      by_cases hIe : I.Nonempty
      · obtain ⟨t0, ht0⟩ := hIe
        have ht0_all : ∀ t ∈ I, t = t0 := by
          intro t ht; by_contra hne
          have hle := Finset.card_le_card (show ({t, t0} : Finset (Fin L)) ⊆ I by
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl <;> assumption)
          rw [Finset.card_pair hne] at hle; omega
        have ht1 : t0 + 1 ≠ t0 := fun h => by
          have hv := congrArg Fin.val h
          rw [fin_val_add_one (by omega : 2 ≤ L)] at hv
          split_ifs at hv <;> omega
        exact ⟨f t0, Finset.mem_image.mpr ⟨t0, Finset.mem_univ _, rfl⟩,
          fun t ht => congrArg f (ht0_all t ht), f (t0 + 1),
          Finset.mem_image.mpr ⟨t0 + 1, Finset.mem_univ _, rfl⟩, fun h => ht1 (hinj h)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hIe
        have h01 : (0 : Fin L) ≠ 1 := fun h => by
          have hv := congrArg Fin.val h
          rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)] at hv
          omega
        exact ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
          fun t ht => ((hIe ▸ ht) |> Finset.notMem_empty t).elim, f 1,
          Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, fun h => h01 (hinj h).symm⟩
    obtain ⟨z0, hz0VC, hz0_cov, c0, hc0VC, hc0z0⟩ := hz_ex
    have hxz0 : x ≠ z0 := fun h => hxOut (h ▸ hz0VC)
    obtain ⟨W⟩ := (h2c.2 z0).preconnected ⟨x, hxz0⟩ ⟨c0, hc0z0⟩
    let homz : G.induce {w | w ≠ z0} →g G := ⟨Subtype.val, fun h => h⟩
    let P := W.map homz
    have hz0_notP : z0 ∉ P.support := fun h => by
      rw [SimpleGraph.Walk.support_map, List.mem_map] at h; obtain ⟨w, _, hw⟩ := h; exact w.2 hw
    have hc0_notD : c0 ∉ D := Finset.disjoint_right.mp hdisj hc0VC
    obtain ⟨s, hsP, hsS⟩ := walk_exit_sep hsepS P hxD hc0_notD
    obtain ⟨t, htI, rfl⟩ := Finset.mem_image.mp hsS
    exact hz0_notP (hz0_cov t htI ▸ hsP)
  exact ⟨hxD, hdisj, hDconn, hsepS, hsepVC, hI2⟩

/-- Lemma 1A: If a 2-connected bipartite graph with `delta >= 3` and `>= 3` vertices per side
contains a `C_4`, then it contains a `C_{2k}` with `k >= 3`. -/
private lemma exists_Cge6_of_C4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Bool) (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (hdeg : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hside : ∀ c : Bool, 3 ≤ (Finset.univ.filter fun v => col v = c).card)
    (f : Fin 4 → V) (hinj : Function.Injective f) (hstep : ∀ t : Fin 4, G.Adj (f t) (f (t + 1))) :
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 * k) ⊑ G := by
  let VC : Finset V := Finset.univ.image f
  have hVC_col : ∀ c : Bool, (VC.filter fun v => col v = c).card ≤ 2 := by
    intro c
    by_cases hc : c = col (f 0)
    · have hsub : VC.filter (fun v => col v = c) ⊆ {f 0, f 2} := by
        intro v hv
        obtain ⟨hvVC, hvc⟩ := Finset.mem_filter.mp hv
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvVC
        have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).mp (hvc.trans hc)
        fin_cases t <;> simp_all
      have hle := Finset.card_le_card hsub
      exact hle.trans (Finset.card_le_two)
    · have hsub : VC.filter (fun v => col v = c) ⊆ {f 1, f 3} := by
        intro v hv
        obtain ⟨hvVC, hvc⟩ := Finset.mem_filter.mp hv
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvVC
        have hne : col (f t) ≠ col (f 0) := by rw [hvc]; exact hc
        have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).not.mp hne
        fin_cases t <;> simp_all
      have hle := Finset.card_le_card hsub
      exact hle.trans (Finset.card_le_two)
  -- Pick `w ∉ VC` (with `col w = true`).
  have hw_ex : ∃ w : V, w ∉ VC ∧ col w = true := by
    by_contra hno; push Not at hno
    have hsub : Finset.univ.filter (fun v => col v = true) ⊆ VC.filter (fun v => col v = true) := by
      intro v hv
      have hvt := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨by by_contra hn; exact hno v hn hvt, hvt⟩
    have hle := Finset.card_le_card hsub
    have h1 := hside true
    have h2 := hVC_col true
    omega
  obtain ⟨w, hwVC, hwc⟩ := hw_ex
  -- Since `deg(w) >= 3` and `VC` has `<= 2` vertices of color `false`, `w` has a neighbor `z ∉ VC`!
  have hz_ex : ∃ z : V, z ∉ VC ∧ G.Adj w z := by
    by_contra hno; push Not at hno
    have hsub : Finset.univ.filter (G.Adj w) ⊆ VC.filter (fun v => col v = false) := by
      intro z hz
      have hwz := (Finset.mem_filter.mp hz).2
      have hzc : col z = false := by
        have := hbip w z hwz; rw [hwc] at this
        cases hz' : col z <;> simp_all
      exact Finset.mem_filter.mpr ⟨by by_contra hn; exact hno z hn hwz, hzc⟩
    have hle := Finset.card_le_card hsub
    have h1 := hdeg w
    have h2 := hVC_col false
    omega
  obtain ⟨z, hzVC, hwz⟩ := hz_ex
  have hVC_card : 2 ≤ VC.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
  -- Apply `menger2_sets` in `G` between `{w, z}` and `VC`!
  have hno1 : ∀ x : V, ∃ (p q : {u : V // u ≠ x}),
      p.1 ∈ ({w, z} : Finset V) ∧ q.1 ∈ VC ∧ (G.induce {u | u ≠ x}).Reachable p q := by
    intro x
    have hp : ∃ p : {u : V // u ≠ x}, p.1 ∈ ({w, z} : Finset V) := by
      by_cases hwx : w = x
      · exact ⟨⟨z, fun h => hwz.ne (hwx.trans h.symm)⟩, by simp⟩
      · exact ⟨⟨w, hwx⟩, by simp⟩
    have hq : ∃ q : {u : V // u ≠ x}, q.1 ∈ VC := by
      by_cases h0 : f 0 = x
      · exact ⟨⟨f 1, fun h => by have := hinj (h0.trans h.symm); simp at this⟩,
          Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
      · exact ⟨⟨f 0, h0⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨p, hp'⟩ := hp; obtain ⟨q, hq'⟩ := hq
    exact ⟨p, q, hp', hq', (h2c.2 x).preconnected p q⟩
  obtain ⟨a1, a2, b1, b2, P1, P2, ha1, ha2, ha12, hb1, hb2, hb12,
    hP1p, hP2p, hPdj, _, hP1VC, _, hP2VC⟩ :=
    menger2_sets G {w, z} VC (by rw [Finset.card_pair hwz.ne]) hVC_card hno1
  have hadj_a : G.Adj a1 a2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
    rcases ha1 with rfl | rfl
    · have : a2 = z := ha2.resolve_left ha12.symm; subst this; exact hwz
    · have : a2 = w := ha2.resolve_right ha12.symm; subst this; exact hwz.symm
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb2
  have hij : i ≠ j := fun h => hb12 (congrArg f h)
  -- Glue `P1.reverse : f i -> a1`, edge `a1 - a2`, `P2 : a2 -> f j`!
  let R2 : G.Walk a1 (f j) := SimpleGraph.Walk.cons hadj_a P2
  have ha1_not_P2 : a1 ∉ P2.support := hPdj a1 (SimpleGraph.Walk.start_mem_support P1)
  have hR2p : R2.IsPath := SimpleGraph.Walk.IsPath.cons hP2p ha1_not_P2
  let P : G.Walk (f i) (f j) := P1.reverse.append R2
  have hPp : P.IsPath := append_isPath_of_disj P1.reverse R2 (SimpleGraph.Walk.IsPath.reverse hP1p) hR2p fun u hu1 hu2 => by
    have hu1' : u ∈ P1.support := by simpa [SimpleGraph.Walk.support_reverse] using hu1
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu2
    rcases hu2 with rfl | hu2'
    · rfl
    · exact (hPdj u hu1' hu2').elim
  have hP1_ge1 : 1 ≤ P1.length := walk_len_ge_one_of_ne P1 fun h => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with rfl | rfl
    · exact hwVC (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact hzVC (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hP2_ge1 : 1 ≤ P2.length := walk_len_ge_one_of_ne P2 fun h => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
    rcases ha2 with rfl | rfl
    · exact hwVC (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    · exact hzVC (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hP_ge3 : 3 ≤ P.length := by simp [P, R2]; omega
  have hPout : ∀ u ∈ P.support, (∃ t : Fin 4, u = f t) → u = f i ∨ u = f j := by
    intro u hu ⟨t, ht⟩
    subst ht
    have htVC : f t ∈ VC := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    rcases List.mem_append.mp (SimpleGraph.Walk.support_append P1.reverse R2 ▸ hu) with h1 | h2
    · left; exact hP1VC (f t) (by simpa [SimpleGraph.Walk.support_reverse] using h1) htVC
    · right
      have htail : R2.support.tail = P2.support := by simp [R2]
      rw [htail] at h2
      exact hP2VC (f t) h2 htVC
  let d := (j.val + 4 - i.val) % 4
  have hsum6 : 6 ≤ P.length + max d (4 - d) := by
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    rcases hd_cases with hd1 | hd2 | hd3
    · have : max d (4 - d) = 3 := by omega
      omega
    · have hpar_ij : i.val % 2 = j.val % 2 := by omega
      have hcol_ij : col (f i) = col (f j) := (cycle_color_eq_iff hbip (by decide) f hstep i j).mpr hpar_ij
      have hP_ev : P.length % 2 = 0 := (walk_parity hbip P).mp hcol_ij
      have : max d (4 - d) = 2 := by omega
      omega
    · have : max d (4 - d) = 3 := by omega
      omega
  obtain ⟨k, hk2, _, hcyc⟩ := cycle_of_path_outside_cycle hbip (by decide) f hinj hstep hij P hPp hPout (by omega)
  exact ⟨k, by omega, hcyc⟩

/-- Lemma 1B: If a 2-connected bipartite graph with `delta >= 3` and `>= 4` vertices per side
contains a `C_6`, then it contains a `C_{2k}` with `k >= 4`. -/
private lemma exists_Cge8_of_C6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Bool) (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (hdeg : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hside : ∀ c : Bool, 4 ≤ (Finset.univ.filter fun v => col v = c).card)
    (f : Fin 6 → V) (hinj : Function.Injective f) (hstep : ∀ t : Fin 6, G.Adj (f t) (f (t + 1))) :
    ∃ k : ℕ, 4 ≤ k ∧ cycleGraph (2 * k) ⊑ G := by
  let VC : Finset V := Finset.univ.image f
  by_cases hedge : ∃ x y : V, x ∉ VC ∧ y ∉ VC ∧ G.Adj x y
  · -- Case 2: There is an edge `x - y` outside `C_6`! Take its component `D`.
    obtain ⟨x, y, hxVC, hyVC, hxy⟩ := hedge
    by_contra hno8
    have hcomp := comp_outside_cycle G h2c (by decide) f hinj hxVC
    let Out : Finset V := Finset.univ \ VC
    let D : Finset V := Out.filter fun u =>
      ∃ hu : u ∈ Out, (G.induce (Out : Set V)).Reachable ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxVC⟩⟩ ⟨u, hu⟩
    let I : Finset (Fin 6) := Finset.univ.filter fun t => ∃ u ∈ D, G.Adj u (f t)
    let S : Finset V := I.image f
    obtain ⟨hxD, hdisjDVC, hDconn, hsepS, _, hI2⟩ := hcomp
    have hI2' : 2 ≤ I.card := hI2
    have hyD : y ∈ D := by
      rcases hsepS x hxD y hxy with h | h
      · exact h
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
        exact (hyVC (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)).elim
    have hdisjDS : Disjoint D S := Finset.disjoint_of_subset_right
      (fun u hu => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      hdisjDVC
    -- `I` is an independent set on `C_6`!
    have hI_indep : ∀ t ∈ I, t + 1 ∉ I := by
      intro t ht ht1
      obtain ⟨d1, hd1D, hd1t⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨d2, hd2D, hd2t⟩ := (Finset.mem_filter.mp ht1).2
      have hcol_t : col (f t) ≠ col (f (t + 1)) := hbip _ _ (hstep t)
      have hd12 : d1 ≠ d2 := fun h => by
        have h1 := hbip d1 (f t) hd1t
        have h2 := hbip d1 (f (t + 1)) (h ▸ hd2t)
        exact hcol_t (bool_eq_of_ne_left h1.symm h2)
      obtain ⟨W⟩ := hDconn.preconnected ⟨d1, hd1D⟩ ⟨d2, hd2D⟩
      let homD : G.induce (D : Set V) →g G := ⟨Subtype.val, fun h => h⟩
      let P0 : G.Walk d1 d2 := (W.toPath.1).map homD
      have hP0p : P0.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        exact W.toPath.2.support_nodup.map Subtype.val_injective
      have hP0D : ∀ w ∈ P0.support, w ∈ D := fun w hw => by
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
        obtain ⟨u, _, rfl⟩ := hw; exact u.2
      have hft_not : f t ∉ P0.support := fun h => Finset.disjoint_left.mp hdisjDVC (hP0D _ h) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      have hft1_not : f (t + 1) ∉ P0.support := fun h => Finset.disjoint_left.mp hdisjDVC (hP0D _ h) (Finset.mem_image.mpr ⟨t + 1, Finset.mem_univ _, rfl⟩)
      let P1 : G.Walk d1 (f (t + 1)) := P0.append (SimpleGraph.Walk.cons hd2t SimpleGraph.Walk.nil)
      have hP1p : P1.IsPath := append_isPath_of_disj P0 (SimpleGraph.Walk.cons hd2t SimpleGraph.Walk.nil)
        hP0p (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
          simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
          exact hd2t.ne)) fun w hw1 hw2 => by
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hw2
            rcases hw2 with rfl | rfl
            · rfl
            · exact (hft1_not hw1).elim
      have hft_not1 : f t ∉ P1.support := by
        intro h
        rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 _ ▸ h) with h1 | h2
        · exact hft_not h1
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
            List.mem_cons, List.not_mem_nil, or_false] at h2
          exact (hstep t).ne h2
      let P : G.Walk (f t) (f (t + 1)) := SimpleGraph.Walk.cons hd1t.symm P1
      have hPp : P.IsPath := SimpleGraph.Walk.IsPath.cons hP1p hft_not1
      have hP0_ge1 : 1 ≤ P0.length := walk_len_ge_one_of_ne P0 hd12
      have hP_ge3 : 3 ≤ P.length := by simp [P, P1]; omega
      have hPout : ∀ w ∈ P.support, (∃ r : Fin 6, w = f r) → w = f t ∨ w = f (t + 1) := by
        intro w hw ⟨r, hr⟩
        subst hr
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 _ ▸ h2) with h3 | h4
          · exact (Finset.disjoint_left.mp hdisjDVC (hP0D _ h3) (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)).elim
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
              List.mem_cons, List.not_mem_nil, or_false] at h4
            exact Or.inr h4
      have hd1 : ((t + 1).val + 6 - t.val) % 6 = 1 := by
        rw [fin_val_add_one (by decide : 2 ≤ 6)]; split_ifs <;> omega
      have hne_t : t ≠ t + 1 := fun h => by
        have hv := congrArg Fin.val h; rw [fin_val_add_one (by decide : 2 ≤ 6)] at hv; split_ifs at hv <;> omega
      obtain ⟨k, hk2, _, hcyc⟩ := cycle_of_path_outside_cycle hbip (by decide) f hinj hstep hne_t P hPp hPout (by rw [hd1]; omega)
      exact hno8 ⟨k, by rw [hd1] at hk2; omega, hcyc⟩
    -- Now split on whether `I` has two indices of opposite parity (then `I = {t, t + 3}`!) or is monochromatic!
    by_cases hbi : ∃ t1 ∈ I, ∃ t2 ∈ I, t1.val % 2 ≠ t2.val % 2
    · obtain ⟨t1, ht1I, t2, ht2I, hpar12⟩ := hbi
      have ht2_eq : t2 = t1 + 3 := by
        have haux : ∀ a b : Fin 6, a.val % 2 ≠ b.val % 2 → a + 1 ≠ b → b + 1 ≠ a → b = a + 3 := by decide
        exact haux t1 t2 hpar12 (fun h => hI_indep t1 ht1I (h ▸ ht2I)) (fun h => hI_indep t2 ht2I (h ▸ ht1I))
      subst ht2_eq
      have hI_eq : I = {t1, t1 + 3} := by
        ext r
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hrI
          have haux : ∀ a r : Fin 6, a + 1 ≠ r → r + 1 ≠ a → (a + 3) + 1 ≠ r → r + 1 ≠ a + 3 → r = a ∨ r = a + 3 := by decide
          exact haux t1 r
            (fun h => hI_indep t1 ht1I (h ▸ hrI))
            (fun h => hI_indep r hrI (h ▸ ht1I))
            (fun h => hI_indep (t1 + 3) ht2I (h ▸ hrI))
            (fun h => hI_indep r hrI (h ▸ ht2I))
        · rintro (rfl | rfl) <;> assumption
      have hcol_opp : col (f t1) ≠ col (f (t1 + 3)) := (cycle_color_eq_iff hbip (by decide) f hstep t1 (t1 + 3)).not.mpr hpar12
      have ht1D : f t1 ∉ D := fun h => Finset.disjoint_left.mp hdisjDVC h (Finset.mem_image.mpr ⟨t1, Finset.mem_univ _, rfl⟩)
      have ht2D : f (t1 + 3) ∉ D := fun h => Finset.disjoint_left.mp hdisjDVC h (Finset.mem_image.mpr ⟨t1 + 3, Finset.mem_univ _, rfl⟩)
      have hsep2 : ∀ u ∈ D, ∀ w : V, G.Adj u w → w ∈ D ∨ w = f t1 ∨ w = f (t1 + 3) := fun u hu w huw => by
        rcases hsepS u hu w huw with h | h
        · exact Or.inl h
        · have h' : w ∈ I.image f := h
          rw [hI_eq, Finset.image_insert, Finset.image_singleton] at h'
          simp only [Finset.mem_insert, Finset.mem_singleton] at h'
          exact Or.inr h'
      obtain ⟨P, hPp, hP5, hPsup⟩ := sublemma_3_1 G col hbip h2c hdeg (f t1) (f (t1 + 3)) hcol_opp D ⟨x, hxD⟩ ht1D ht2D hsep2
      have hPout : ∀ w ∈ P.support, (∃ r : Fin 6, w = f r) → w = f t1 ∨ w = f (t1 + 3) := fun w hw ⟨r, hr⟩ => by
        subst hr
        rcases hPsup (f r) hw with hD | h1 | h2
        · exact (Finset.disjoint_left.mp hdisjDVC hD (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have hd3 : ((t1 + 3).val + 6 - t1.val) % 6 = 3 := (by decide : ∀ t : Fin 6, ((t + 3).val + 6 - t.val) % 6 = 3) t1
      have hne13 : t1 ≠ t1 + 3 := (by decide : ∀ t : Fin 6, t ≠ t + 3) t1
      obtain ⟨k, hk2, _, hcyc⟩ := cycle_of_path_outside_cycle hbip (by decide) f hinj hstep hne13 P hPp hPout (by rw [hd3]; omega)
      exact hno8 ⟨k, by rw [hd3] at hk2; omega, hcyc⟩
    · -- `I` is monochromatic! Pick `x0 ∈ {x, y}` of the same color as `S`, apply `comp_fan2_to_sep`!
      push Not at hbi
      obtain ⟨t0, ht0I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      have hx0_ex : ∃ x0 ∈ D, col x0 = col (f t0) := by
        by_cases hxc : col x = col (f t0)
        · exact ⟨x, hxD, hxc⟩
        · exact ⟨y, hyD, bool_eq_of_ne_left (hbip x y hxy).symm hxc⟩
      obtain ⟨x0, hx0D, hx0c⟩ := hx0_ex
      have hScard : 2 ≤ S.card := by rw [Finset.card_image_of_injective _ hinj]; exact hI2'
      obtain ⟨s1, s2, F1, F2, hs1S, hs2S, hs12, hF1p, hF2p, hFdj, hF1D, hF2D⟩ :=
        comp_fan2_to_sep G h2c D S hdisjDS hScard hsepS x0 hx0D
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hs1S
      obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hs2S
      have hij : i ≠ j := fun h => hs12 (congrArg f h)
      have hcol_i : col (f i) = col (f t0) := (cycle_color_eq_iff hbip (by decide) f hstep i t0).mpr (hbi i hiI t0 ht0I)
      have hcol_j : col (f j) = col (f t0) := (cycle_color_eq_iff hbip (by decide) f hstep j t0).mpr (hbi j hjI t0 ht0I)
      have hF1_ge2 : 2 ≤ F1.length := walk_len_ge_two_of_ne_same_col hbip F1
        (fun h => Finset.disjoint_left.mp hdisjDS hx0D (h ▸ hs1S)) (hx0c.trans hcol_i.symm)
      have hF2_ge2 : 2 ≤ F2.length := walk_len_ge_two_of_ne_same_col hbip F2
        (fun h => Finset.disjoint_left.mp hdisjDS hx0D (h ▸ hs2S)) (hx0c.trans hcol_j.symm)
      let P : G.Walk (f i) (f j) := F1.reverse.append F2
      have hPp : P.IsPath := append_isPath_of_disj F1.reverse F2 (SimpleGraph.Walk.IsPath.reverse hF1p) hF2p fun w hw1 hw2 =>
        hFdj w (by simpa [SimpleGraph.Walk.support_reverse] using hw1) hw2
      have hP_ge4 : 4 ≤ P.length := by simp [P]; omega
      have hPout : ∀ w ∈ P.support, (∃ r : Fin 6, w = f r) → w = f i ∨ w = f j := fun w hw ⟨r, hr⟩ => by
        subst hr
        rcases List.mem_append.mp (SimpleGraph.Walk.support_append F1.reverse F2 ▸ hw) with h1 | h2
        · rcases hF1D (f r) (by simpa [SimpleGraph.Walk.support_reverse] using h1) with hD | hEq
          · exact (Finset.disjoint_left.mp hdisjDVC hD (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)).elim
          · exact Or.inl hEq
        · rcases hF2D (f r) (List.mem_of_mem_tail h2) with hD | hEq
          · exact (Finset.disjoint_left.mp hdisjDVC hD (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)).elim
          · exact Or.inr hEq
      have hmax4 : max ((j.val + 6 - i.val) % 6) (6 - (j.val + 6 - i.val) % 6) = 4 := by
        have hpar : i.val % 2 = j.val % 2 := hbi i hiI j hjI
        have haux : ∀ a b : Fin 6, a ≠ b → a.val % 2 = b.val % 2 → max ((b.val + 6 - a.val) % 6) (6 - (b.val + 6 - a.val) % 6) = 4 := by decide
        exact haux i j hij hpar
      obtain ⟨k, hk2, _, hcyc⟩ := cycle_of_path_outside_cycle hbip (by decide) f hinj hstep hij P hPp hPout (by rw [hmax4]; omega)
      exact hno8 ⟨k, by rw [hmax4] at hk2; omega, hcyc⟩
  · -- Case 1: No edge outside `C_6`! Pick `w, z ∉ VC` on opposite sides -> explicit `C_8`!
    push Not at hedge
    have hVC_col : ∀ c : Bool, (VC.filter fun v => col v = c).card ≤ 3 := by
      intro c
      by_cases hc : c = col (f 0)
      · have hsub : VC.filter (fun v => col v = c) ⊆ {f 0, f 2, f 4} := by
          intro v hv
          obtain ⟨hvVC, hvc⟩ := Finset.mem_filter.mp hv
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvVC
          have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).mp (hvc.trans hc)
          fin_cases t <;> simp_all
        exact (Finset.card_le_card hsub).trans (by
          calc ({f 0, f 2, f 4} : Finset V).card ≤ ({f 2, f 4} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1)
      · have hsub : VC.filter (fun v => col v = c) ⊆ {f 1, f 3, f 5} := by
          intro v hv
          obtain ⟨hvVC, hvc⟩ := Finset.mem_filter.mp hv
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvVC
          have hne : col (f t) ≠ col (f 0) := by rw [hvc]; exact hc
          have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).not.mp hne
          fin_cases t <;> simp_all
        exact (Finset.card_le_card hsub).trans (by
          calc ({f 1, f 3, f 5} : Finset V).card ≤ ({f 3, f 5} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1)
    have hex_out : ∀ c : Bool, ∃ u : V, u ∉ VC ∧ col u = c := by
      intro c; by_contra hno; push Not at hno
      have hsub : Finset.univ.filter (fun v => col v = c) ⊆ VC.filter (fun v => col v = c) := fun v hv =>
        Finset.mem_filter.mpr ⟨by by_contra hn; exact hno v hn (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hv).2⟩
      have := Finset.card_le_card hsub; have := hside c; have := hVC_col c; omega
    obtain ⟨w, hwVC, hwc⟩ := hex_out (col (f 0))
    obtain ⟨z, hzVC, hzc⟩ := hex_out (col (f 1))
    have h01 : col (f 0) ≠ col (f 1) := hbip _ _ (hstep 0)
    have hwz_ne : w ≠ z := fun h => h01 (hwc.symm.trans ((congrArg col h).trans hzc))
    -- All neighbors of `w` lie in `{f 1, f 3, f 5}` (size 3) and `deg(w) >= 3`, so `w` is adj to all 3!
    have hw_sub : Finset.univ.filter (G.Adj w) ⊆ {f 1, f 3, f 5} := by
      intro u hu
      have hwu := (Finset.mem_filter.mp hu).2
      have huVC : u ∈ VC := by by_contra hn; exact hedge w u hwVC hn hwu
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huVC
      have hne : col (f t) ≠ col (f 0) := by rw [← hwc]; exact (hbip w (f t) hwu).symm
      have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).not.mp hne
      fin_cases t <;> simp_all
    have hw_eq : Finset.univ.filter (G.Adj w) = {f 1, f 3, f 5} := by
      have hcard3 : ({f 1, f 3, f 5} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; have := hinj h; simp at this
        · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> (have := hinj h; simp at this)
      exact Finset.eq_of_subset_of_card_le hw_sub (by rw [hcard3]; exact hdeg w)
    have hw1 : G.Adj w (f 1) := (Finset.mem_filter.mp (hw_eq ▸ (by simp : f 1 ∈ ({f 1, f 3, f 5} : Finset V)))).2
    have hw5 : G.Adj w (f 5) := (Finset.mem_filter.mp (hw_eq ▸ (by simp : f 5 ∈ ({f 1, f 3, f 5} : Finset V)))).2
    -- All neighbors of `z` lie in `{f 0, f 2, f 4}` (size 3) and `deg(z) >= 3`, so `z` is adj to all 3!
    have hz_sub : Finset.univ.filter (G.Adj z) ⊆ {f 0, f 2, f 4} := by
      intro u hu
      have hzu := (Finset.mem_filter.mp hu).2
      have huVC : u ∈ VC := by by_contra hn; exact hedge z u hzVC hn hzu
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huVC
      have hcol : col (f t) = col (f 0) := bool_eq_of_ne_left (by rw [← hzc]; exact (hbip z (f t) hzu).symm) h01.symm
      have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).mp hcol
      fin_cases t <;> simp_all
    have hz_eq : Finset.univ.filter (G.Adj z) = {f 0, f 2, f 4} := by
      have hcard3 : ({f 0, f 2, f 4} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; have := hinj h; simp at this
        · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> (have := hinj h; simp at this)
      exact Finset.eq_of_subset_of_card_le hz_sub (by rw [hcard3]; exact hdeg z)
    have hz0 : G.Adj z (f 0) := (Finset.mem_filter.mp (hz_eq ▸ (by simp : f 0 ∈ ({f 0, f 2, f 4} : Finset V)))).2
    have hz2 : G.Adj z (f 2) := (Finset.mem_filter.mp (hz_eq ▸ (by simp : f 2 ∈ ({f 0, f 2, f 4} : Finset V)))).2
    -- Explicit `C_8`: `w - f 1 - f 0 - z - f 2 - f 3 - f 4 - f 5 - w`!
    let g : Fin 8 → V := ![w, f 1, f 0, z, f 2, f 3, f 4, f 5]
    have hginj : Function.Injective g := by
      intro i j hij
      have hne_w : ∀ t : Fin 6, w ≠ f t := fun t h => hwVC (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      have hne_z : ∀ t : Fin 6, z ≠ f t := fun t h => hzVC (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      fin_cases i <;> fin_cases j <;> simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
      all_goals first
        | rfl
        | exact (hwz_ne hij).elim
        | exact (hwz_ne hij.symm).elim
        | exact (hne_w _ hij).elim
        | exact (hne_w _ hij.symm).elim
        | exact (hne_z _ hij).elim
        | exact (hne_z _ hij.symm).elim
        | (have h := hinj hij; simp at h)
    have hgstep : ∀ t : Fin 8, G.Adj (g t) (g (t + 1)) := by
      intro t
      fin_cases t
      · exact hw1
      · exact (hstep 0).symm
      · exact hz0.symm
      · exact hz2
      · exact hstep 2
      · exact hstep 3
      · exact hstep 4
      · exact hw5.symm
    exact ⟨4, le_refl 4, cycleGraph_of_seq (by decide) g hginj hgstep⟩

/-- Step 1: Any 2-connected `C_{>=10}`-free bipartite graph with `delta >= 3` and `>= 4` vertices
per side contains an 8-cycle `f : Fin 8 -> V`. -/
private lemma exists_C8 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Bool) (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (hno10 : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (hdeg : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hside : ∀ c : Bool, 4 ≤ (Finset.univ.filter fun v => col v = c).card) :
    ∃ f : Fin 8 → V, Function.Injective f ∧ ∀ t : Fin 8, G.Adj (f t) (f (t + 1)) := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    have := hside true
    have hpos : 0 < (Finset.univ.filter fun v => col v = true).card := by omega
    obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
    exact ⟨v, Finset.mem_univ v⟩
  obtain ⟨L, _, f0, hL4, hLev, hf0inj, _, hf0step⟩ :=
    exists_cycle_of_min_deg_ge_two G col hbip Finset.univ hne (fun x _ => by have := hdeg x; omega)
  have hL_lt10 : L < 10 := by
    by_contra hge
    have hk : 5 ≤ L / 2 := by omega
    have h2k : 2 * (L / 2) = L := by omega
    have hcycL : cycleGraph L ⊑ G := cycleGraph_of_seq (by omega) f0 hf0inj hf0step
    rw [← h2k] at hcycL
    exact hno10 (L / 2) hk hcycL
  have hC6_or_C8 : (cycleGraph 6 ⊑ G) ∨ (cycleGraph 8 ⊑ G) := by
    have hLcases : L = 4 ∨ L = 6 ∨ L = 8 := by omega
    rcases hLcases with rfl | rfl | rfl
    · obtain ⟨k, hk3, hcyc⟩ := exists_Cge6_of_C4 G col hbip h2c hdeg (fun c => by have := hside c; omega) f0 hf0inj hf0step
      have hk_le4 : k ≤ 4 := by by_contra h; exact hno10 k (by omega) hcyc
      have hk34 : k = 3 ∨ k = 4 := by omega
      rcases hk34 with rfl | rfl
      · exact Or.inl hcyc
      · exact Or.inr hcyc
    · exact Or.inl (cycleGraph_of_seq (by decide) f0 hf0inj hf0step)
    · exact Or.inr (cycleGraph_of_seq (by decide) f0 hf0inj hf0step)
  have hC8 : cycleGraph 8 ⊑ G := by
    rcases hC6_or_C8 with hC6 | hC8
    · obtain ⟨f6, hf6inj, hf6step⟩ := seq_of_cycleGraph (by decide) hC6
      obtain ⟨k, hk4, hcyc⟩ := exists_Cge8_of_C6 G col hbip h2c hdeg hside f6 hf6inj hf6step
      have hk_eq4 : k = 4 := by by_contra h; exact hno10 k (by omega) hcyc
      subst hk_eq4; exact hcyc
    · exact hC8
  exact seq_of_cycleGraph (by decide) hC8

/-! ### Part 5: Step 2 & Step 4 (`C_8` Component Attachment Classification) -/

private lemma indep_fin8_cases (I : Finset (Fin 8)) (hI2 : 2 ≤ I.card)
    (hind : ∀ t ∈ I, t + 1 ∉ I) :
    (∃ i : Fin 8, I = {i, i + 4}) ∨
    (∃ i : Fin 8, I = {i, i + 2}) ∨
    (∃ i : Fin 8, I = {i, i + 3}) ∨
    (∃ i : Fin 8, I = {i, i + 3, i + 5}) ∨
    (3 ≤ I.card ∧ ∀ i ∈ I, ∀ j ∈ I, i.val % 2 = j.val % 2) := by
  by_cases hmono : ∀ i ∈ I, ∀ j ∈ I, i.val % 2 = j.val % 2
  · by_cases h3 : 3 ≤ I.card
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, hmono⟩)))
    · have h2 : I.card = 2 := by omega
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      have hpar : i.val % 2 = j.val % 2 := hmono i (by simp) j (by simp)
      have haux : ∀ a b : Fin 8, a ≠ b → a.val % 2 = b.val % 2 → b = a + 4 ∨ b = a + 2 ∨ a = b + 2 := by decide
      rcases haux i j hij hpar with rfl | rfl | rfl
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inl ⟨j, by ext x; simp [or_comm]⟩)
  · push Not at hmono
    obtain ⟨a0, ha0I, b0, hb0I, hpar0⟩ := hmono
    let E := I.filter fun t => t.val % 2 = 0
    let O := I.filter fun t => t.val % 2 = 1
    have hEO_union : I = E ∪ O := by
      ext t; simp only [E, O, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht
        by_cases h0 : t.val % 2 = 0
        · exact Or.inl ⟨ht, h0⟩
        · exact Or.inr ⟨ht, by omega⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hEne : E.Nonempty := by
      by_cases h : a0.val % 2 = 0
      · exact ⟨a0, Finset.mem_filter.mpr ⟨ha0I, h⟩⟩
      · exact ⟨b0, Finset.mem_filter.mpr ⟨hb0I, by omega⟩⟩
    have hOne : O.Nonempty := by
      by_cases h : a0.val % 2 = 1
      · exact ⟨a0, Finset.mem_filter.mpr ⟨ha0I, h⟩⟩
      · exact ⟨b0, Finset.mem_filter.mpr ⟨hb0I, by omega⟩⟩
    have hnonadj : ∀ x ∈ I, ∀ y ∈ I, x.val % 2 ≠ y.val % 2 → y = x + 3 ∨ y = x + 5 := by
      intro x hx y hy hxy
      have haux : ∀ a b : Fin 8, a.val % 2 ≠ b.val % 2 → a + 1 ≠ b → b + 1 ≠ a → b = a + 3 ∨ b = a + 5 := by decide
      exact haux x y hxy (fun h => hind x hx (h ▸ hy)) (fun h => hind y hy (h ▸ hx))
    have hnot_both2 : ¬ (2 ≤ E.card ∧ 2 ≤ O.card) := by
      rintro ⟨hE2, hO2⟩
      obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
      obtain ⟨o1, ho1, o2, ho2, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < O.card)
      have he1I := (Finset.mem_filter.mp he1).1
      have he2I := (Finset.mem_filter.mp he2).1
      have ho1I := (Finset.mem_filter.mp ho1).1
      have ho2I := (Finset.mem_filter.mp ho2).1
      have hp11 : e1.val % 2 ≠ o1.val % 2 := by have := (Finset.mem_filter.mp he1).2; have := (Finset.mem_filter.mp ho1).2; omega
      have hp12 : e1.val % 2 ≠ o2.val % 2 := by have := (Finset.mem_filter.mp he1).2; have := (Finset.mem_filter.mp ho2).2; omega
      have hp21 : e2.val % 2 ≠ o1.val % 2 := by have := (Finset.mem_filter.mp he2).2; have := (Finset.mem_filter.mp ho1).2; omega
      have hp22 : e2.val % 2 ≠ o2.val % 2 := by have := (Finset.mem_filter.mp he2).2; have := (Finset.mem_filter.mp ho2).2; omega
      have h11 := hnonadj e1 he1I o1 ho1I hp11
      have h12 := hnonadj e1 he1I o2 ho2I hp12
      have h21 := hnonadj e2 he2I o1 ho1I hp21
      have h22 := hnonadj e2 he2I o2 ho2I hp22
      have haux : ∀ a1 a2 c1 c2 : Fin 8, a1 ≠ a2 → c1 ≠ c2 →
          (c1 = a1 + 3 ∨ c1 = a1 + 5) → (c2 = a1 + 3 ∨ c2 = a1 + 5) →
          (c1 = a2 + 3 ∨ c1 = a2 + 5) → (c2 = a2 + 3 ∨ c2 = a2 + 5) → False := by decide
      exact haux e1 e2 o1 o2 he12 ho12 h11 h12 h21 h22
    have hhandle_one : ∀ (S1 S2 : Finset (Fin 8)), I = S1 ∪ S2 → S1.card = 1 → S2.Nonempty →
        (∀ x ∈ S1, ∀ y ∈ S2, x.val % 2 ≠ y.val % 2) →
        (∃ i : Fin 8, I = {i, i + 3}) ∨ (∃ i : Fin 8, I = {i, i + 3, i + 5}) := by
      intro S1 S2 hU hS1 hS2ne hdiff
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
      have hxI : x ∈ I := hU ▸ Finset.mem_union_left _ (Finset.mem_singleton_self x)
      have hS2sub : S2 ⊆ {x + 3, x + 5} := by
        intro y hy
        have hyI : y ∈ I := hU ▸ Finset.mem_union_right _ hy
        rcases hnonadj x hxI y hyI (hdiff x (Finset.mem_singleton_self x) y hy) with rfl | rfl <;> simp
      by_cases h3 : x + 3 ∈ S2 <;> by_cases h5 : x + 5 ∈ S2
      · right; refine ⟨x, ?_⟩
        ext t; rw [hU]; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | ht)
          · exact Or.inl rfl
          · have := hS2sub ht; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact Or.inr this
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr h3
          · exact Or.inr h5
      · left; refine ⟨x, ?_⟩
        ext t; rw [hU]; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | ht)
          · exact Or.inl rfl
          · have := hS2sub ht; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Or.inr rfl
            · exact (h5 ht).elim
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr h3
      · left; refine ⟨x + 5, ?_⟩
        have hx53 : (x + 5 : Fin 8) + 3 = x := (by decide : ∀ t : Fin 8, (t + 5 : Fin 8) + 3 = t) x
        ext t; rw [hU]; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (rfl | ht)
          · exact Or.inr hx53.symm
          · have := hS2sub ht; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact (h3 ht).elim
            · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact Or.inr h5
          · exact Or.inl hx53
      · obtain ⟨y, hy⟩ := hS2ne
        have := hS2sub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact (h3 hy).elim
        · exact (h5 hy).elim
    by_cases hE1 : E.card = 1
    · rcases hhandle_one E O hEO_union hE1 hOne (fun x hx y hy => by
        have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hE2 : 2 ≤ E.card := by have := Finset.card_pos.mpr hEne; omega
      have hO1 : O.card = 1 := by
        have hpos := Finset.card_pos.mpr hOne
        by_contra h; exact hnot_both2 ⟨hE2, by omega⟩
      rcases hhandle_one O E (by rw [Finset.union_comm]; exact hEO_union) hO1 hEne (fun x hx y hy => by
        have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Step 2 & Step 4: Given a `C_8` in a 2-connected `C_{>=10}`-free bipartite graph with `delta >= 3`
and `>= 5` vertices per side, there exists a same-side 2-cut `{u, v}` and a component `D` of
`G - {u, v}` having no `(u, v)`-path of length `>= 6`. -/
private lemma exists_opposite_2cut_comp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (col : V → Bool) (hbip : ∀ x y, G.Adj x y → col x ≠ col y)
    (h2c : G.Connected ∧ ∀ z : V, (G.induce {w | w ≠ z}).Connected)
    (hno10 : ∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (hdeg : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    (hside : ∀ c : Bool, 5 ≤ (Finset.univ.filter fun v => col v = c).card)
    (f : Fin 8 → V) (hinj : Function.Injective f) (hstep : ∀ t : Fin 8, G.Adj (f t) (f (t + 1))) :
    ∃ (u v : V) (D : Finset V),
      u ≠ v ∧ col u = col v ∧ D.Nonempty ∧ u ∉ D ∧ v ∉ D ∧
      (G.induce (D : Set V)).Connected ∧
      (∀ x ∈ D, ∀ w : V, G.Adj x w → w ∈ D ∨ w = u ∨ w = v) ∧
      (¬ ∃ P : G.Walk u v, P.IsPath ∧ 6 ≤ P.length ∧ ∀ w ∈ P.support, w ∈ D ∨ w = u ∨ w = v) := by
  let VC : Finset V := Finset.univ.image f
  -- Step 2: There MUST be an edge outside `C_8`!
  have hedge : ∃ x y : V, x ∉ VC ∧ y ∉ VC ∧ G.Adj x y := by
    by_contra hno; push Not at hno
    have hVC_col : ∀ c : Bool, (VC.filter fun v => col v = c).card ≤ 4 := by
      intro c
      by_cases hc : c = col (f 0)
      · have hsub : VC.filter (fun v => col v = c) ⊆ {f 0, f 2, f 4, f 6} := by
          intro v hv
          obtain ⟨hvVC, hvc⟩ := Finset.mem_filter.mp hv
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvVC
          have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).mp (hvc.trans hc)
          fin_cases t <;> simp_all
        exact (Finset.card_le_card hsub).trans (by
          calc ({f 0, f 2, f 4, f 6} : Finset V).card ≤ ({f 2, f 4, f 6} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({f 4, f 6} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1)
      · have hsub : VC.filter (fun v => col v = c) ⊆ {f 1, f 3, f 5, f 7} := by
          intro v hv
          obtain ⟨hvVC, hvc⟩ := Finset.mem_filter.mp hv
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvVC
          have hne : col (f t) ≠ col (f 0) := by rw [hvc]; exact hc
          have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).not.mp hne
          fin_cases t <;> simp_all
        exact (Finset.card_le_card hsub).trans (by
          calc ({f 1, f 3, f 5, f 7} : Finset V).card ≤ ({f 3, f 5, f 7} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({f 5, f 7} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1)
    have hex_out : ∀ c : Bool, ∃ u : V, u ∉ VC ∧ col u = c := by
      intro c; by_contra hno'; push Not at hno'
      have hsub : Finset.univ.filter (fun v => col v = c) ⊆ VC.filter (fun v => col v = c) := fun v hv =>
        Finset.mem_filter.mpr ⟨by by_contra hn; exact hno' v hn (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hv).2⟩
      have := Finset.card_le_card hsub; have := hside c; have := hVC_col c; omega
    obtain ⟨w, hwVC, hwc⟩ := hex_out (col (f 0))
    obtain ⟨z, hzVC, hzc⟩ := hex_out (col (f 1))
    have h01 : col (f 0) ≠ col (f 1) := hbip _ _ (hstep 0)
    have hwz_ne : w ≠ z := fun h => h01 (hwc.symm.trans ((congrArg col h).trans hzc))
    -- `w` has `>= 3` neighbors in `{f 1, f 3, f 5, f 7}` -> rotate by even shift `s` so `w ~ g 1, g 3, g 5`!
    let Nw : Finset (Fin 8) := ({1, 3, 5, 7} : Finset (Fin 8)).filter fun t => G.Adj w (f t)
    have hNw_ge3 : 3 ≤ Nw.card := by
      have hsub : Finset.univ.filter (G.Adj w) ⊆ Nw.image f := by
        intro u hu
        have hwu := (Finset.mem_filter.mp hu).2
        have huVC : u ∈ VC := by by_contra hn; exact hno w u hwVC hn hwu
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huVC
        have hne : col (f t) ≠ col (f 0) := by rw [← hwc]; exact (hbip w (f t) hwu).symm
        have hpar := (cycle_color_parity hbip (by decide) f hstep t.val t.isLt).not.mp hne
        have ht_odd : t ∈ ({1, 3, 5, 7} : Finset (Fin 8)) := by fin_cases t <;> simp_all
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_odd, hwu⟩, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at hle
      have := hdeg w; omega
    have hshift_clean : ∃ g : Fin 8 → V, Function.Injective g ∧ (∀ t : Fin 8, G.Adj (g t) (g (t + 1))) ∧
        (Finset.univ.image g = VC) ∧ col (g 0) = col (f 0) ∧
        G.Adj w (g 1) ∧ G.Adj w (g 3) ∧ G.Adj w (g 5) := by
      have hex_miss : ∃ s : Fin 8, s.val % 2 = 0 ∧ G.Adj w (f (1 + s)) ∧ G.Adj w (f (3 + s)) ∧ G.Adj w (f (5 + s)) := by
        have h3_of_miss : ∀ (a b c d : Fin 8), Nw ⊆ {a, b, c, d} → d ∉ Nw → a ∈ Nw ∧ b ∈ Nw ∧ c ∈ Nw := by
          intro a b c d hsub hd
          have hsub3 : Nw ⊆ {a, b, c} := fun t ht => by
            have h4 := hsub ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
            rcases h4 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact (hd ht).elim
          have hcard3 : ({a, b, c} : Finset (Fin 8)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          have heq : Nw = {a, b, c} := Finset.eq_of_subset_of_card_le hsub3 (by omega)
          rw [heq]; exact ⟨by simp, by simp, by simp⟩
        by_cases h7 : (7 : Fin 8) ∉ Nw
        · obtain ⟨h1, h3, h5⟩ := h3_of_miss 1 3 5 7 (Finset.filter_subset _ _) h7
          exact ⟨0, by decide, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h3).2, (Finset.mem_filter.mp h5).2⟩
        · push Not at h7
          by_cases h1 : (1 : Fin 8) ∉ Nw
          · obtain ⟨h3, h5, h7'⟩ := h3_of_miss 3 5 7 1 (fun t ht => by
              have h4 := (Finset.mem_filter.mp ht).1
              simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
              rcases h4 with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))) h1
            exact ⟨2, by decide, (Finset.mem_filter.mp h3).2, (Finset.mem_filter.mp h5).2, (Finset.mem_filter.mp h7').2⟩
          · push Not at h1
            by_cases h3 : (3 : Fin 8) ∉ Nw
            · obtain ⟨h5, h7', h1'⟩ := h3_of_miss 5 7 1 3 (fun t ht => by
                have h4 := (Finset.mem_filter.mp ht).1
                simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
                rcases h4 with rfl | rfl | rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)) h3
              exact ⟨4, by decide, (Finset.mem_filter.mp h5).2, (Finset.mem_filter.mp h7').2, (Finset.mem_filter.mp h1').2⟩
            · push Not at h3
              exact ⟨6, by decide, (Finset.mem_filter.mp h7).2, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h3).2⟩
      obtain ⟨s, hsp, hw1, hw3, hw5⟩ := hex_miss
      refine ⟨fun t => f (t + s), fun a b h => add_right_cancel (hinj h), fun t => ?_, ?_, ?_, hw1, hw3, hw5⟩
      · dsimp only
        have : (t + 1 : Fin 8) + s = (t + s) + 1 := by abel
        rw [this]; exact hstep (t + s)
      · ext u; simp only [VC, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨t, ht⟩ => ⟨t + s, ht⟩, fun ⟨t, ht⟩ => ⟨t - s, by simpa using ht⟩⟩
      · have := (cycle_color_parity hbip (by decide) f hstep s.val s.isLt).mpr hsp
        simpa using this
    obtain ⟨g, hginj, hgstep, hgVC, hg0c, hw1, hw3, hw5⟩ := hshift_clean
    -- Now `z` has `>= 3` neighbors in `{g 0, g 2, g 4, g 6}`, hence `>= 2` in `{g 2, g 4, g 6}`!
    let Nz : Finset (Fin 8) := ({0, 2, 4, 6} : Finset (Fin 8)).filter fun t => G.Adj z (g t)
    have hNz_ge3 : 3 ≤ Nz.card := by
      have hsub : Finset.univ.filter (G.Adj z) ⊆ Nz.image g := by
        intro u hu
        have hzu := (Finset.mem_filter.mp hu).2
        have huVC : u ∈ Finset.univ.image g := hgVC ▸ (by by_contra hn; exact hno z u hzVC hn hzu)
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huVC
        have hcol : col (g t) = col (g 0) := by
          have h1 := hbip z (g t) hzu
          rw [hzc] at h1
          exact (bool_eq_of_ne_left h1.symm h01.symm).trans hg0c.symm
        have hpar := (cycle_color_parity hbip (by decide) g hgstep t.val t.isLt).mp hcol
        have ht_ev : t ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := by fin_cases t <;> simp_all
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht_ev, hzu⟩, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hginj] at hle
      have := hdeg z; omega
    have hpair : (G.Adj z (g 2) ∧ G.Adj z (g 4)) ∨ (G.Adj z (g 4) ∧ G.Adj z (g 6)) ∨ (G.Adj z (g 2) ∧ G.Adj z (g 6)) := by
      have h3_of_miss : ∀ (a b c d : Fin 8), Nz ⊆ {a, b, c, d} → d ∉ Nz → a ∈ Nz ∧ b ∈ Nz ∧ c ∈ Nz := by
        intro a b c d hsub hd
        have hsub3 : Nz ⊆ {a, b, c} := fun t ht => by
          have h4 := hsub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hd ht).elim
        have hcard3 : ({a, b, c} : Finset (Fin 8)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        have heq : Nz = {a, b, c} := Finset.eq_of_subset_of_card_le hsub3 (by omega)
        rw [heq]; exact ⟨by simp, by simp, by simp⟩
      by_cases h2 : (2 : Fin 8) ∉ Nz
      · obtain ⟨_, h4, h6⟩ := h3_of_miss 0 4 6 2 (fun t ht => by
          have h4 := (Finset.mem_filter.mp ht).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
          rcases h4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))) h2
        exact Or.inr (Or.inl ⟨(Finset.mem_filter.mp h4).2, (Finset.mem_filter.mp h6).2⟩)
      · push Not at h2
        by_cases h4 : (4 : Fin 8) ∉ Nz
        · obtain ⟨_, _, h6⟩ := h3_of_miss 0 2 6 4 (fun t ht => by
            have h4' := (Finset.mem_filter.mp ht).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at h4' ⊢
            rcases h4' with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl rfl))) h4
          exact Or.inr (Or.inr ⟨(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h6).2⟩)
        · push Not at h4
          exact Or.inl ⟨(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h4).2⟩
    have hne_wg : ∀ t : Fin 8, w ≠ g t := fun t h => hwVC (hgVC ▸ (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    have hne_zg : ∀ t : Fin 8, z ≠ g t := fun t h => hzVC (hgVC ▸ (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    let decode : Option (Option (Fin 8)) → V
      | none => w
      | some none => z
      | some (some t) => g t
    have hdecode_inj : Function.Injective decode := by
      intro a b hab
      rcases a with _ | (_ | t1) <;> rcases b with _ | (_ | t2)
      · rfl
      · exact (hwz_ne hab).elim
      · exact (hne_wg t2 hab).elim
      · exact (hwz_ne hab.symm).elim
      · rfl
      · exact (hne_zg t2 hab).elim
      · exact (hne_wg t1 hab.symm).elim
      · exact (hne_zg t1 hab.symm).elim
      · exact congrArg (some ∘ some) (hginj hab)
    -- Build explicit `C_10` in each of the 3 cases!
    rcases hpair with ⟨hz2, hz4⟩ | ⟨hz4, hz6⟩ | ⟨hz2, hz6⟩
    · let code : Fin 10 → Option (Option (Fin 8)) :=
        ![some none, some (some 2), some (some 3), none, some (some 1), some (some 0),
          some (some 7), some (some 6), some (some 5), some (some 4)]
      have hcode_inj : Function.Injective code := by decide
      let h : Fin 10 → V := fun t => decode (code t)
      have hhstep : ∀ t : Fin 10, G.Adj (h t) (h (t + 1)) := by
        intro t; fin_cases t
        · exact hz2
        · exact hgstep 2
        · exact hw3.symm
        · exact hw1
        · exact (hgstep 0).symm
        · exact (hgstep 7).symm
        · exact (hgstep 6).symm
        · exact (hgstep 5).symm
        · exact (hgstep 4).symm
        · exact hz4.symm
      exact hno10 5 (le_refl 5) (cycleGraph_of_seq (by decide) h (hdecode_inj.comp hcode_inj) hhstep)
    · let code : Fin 10 → Option (Option (Fin 8)) :=
        ![some none, some (some 4), some (some 5), none, some (some 3), some (some 2),
          some (some 1), some (some 0), some (some 7), some (some 6)]
      have hcode_inj : Function.Injective code := by decide
      let h : Fin 10 → V := fun t => decode (code t)
      have hhstep : ∀ t : Fin 10, G.Adj (h t) (h (t + 1)) := by
        intro t; fin_cases t
        · exact hz4
        · exact hgstep 4
        · exact hw5.symm
        · exact hw3
        · exact (hgstep 2).symm
        · exact (hgstep 1).symm
        · exact (hgstep 0).symm
        · exact (hgstep 7).symm
        · exact (hgstep 6).symm
        · exact hz6.symm
      exact hno10 5 (le_refl 5) (cycleGraph_of_seq (by decide) h (hdecode_inj.comp hcode_inj) hhstep)
    · let code : Fin 10 → Option (Option (Fin 8)) :=
        ![some none, some (some 2), some (some 3), some (some 4), some (some 5), none,
          some (some 1), some (some 0), some (some 7), some (some 6)]
      have hcode_inj : Function.Injective code := by decide
      let h : Fin 10 → V := fun t => decode (code t)
      have hhstep : ∀ t : Fin 10, G.Adj (h t) (h (t + 1)) := by
        intro t; fin_cases t
        · exact hz2
        · exact hgstep 2
        · exact hgstep 3
        · exact hgstep 4
        · exact hw5.symm
        · exact hw1
        · exact (hgstep 0).symm
        · exact (hgstep 7).symm
        · exact (hgstep 6).symm
        · exact hz6.symm
      exact hno10 5 (le_refl 5) (cycleGraph_of_seq (by decide) h (hdecode_inj.comp hcode_inj) hhstep)
  -- Step 4: Take component `D` of edge `x - y` outside `C_8`, classify its attachment set `I`!
  obtain ⟨x, y, hxVC, hyVC, hxy⟩ := hedge
  have hcomp := comp_outside_cycle G h2c (by decide) f hinj hxVC
  let Out : Finset V := Finset.univ \ VC
  let D : Finset V := Out.filter fun u =>
    ∃ hu : u ∈ Out, (G.induce (Out : Set V)).Reachable ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxVC⟩⟩ ⟨u, hu⟩
  let I : Finset (Fin 8) := Finset.univ.filter fun t => ∃ u ∈ D, G.Adj u (f t)
  let S : Finset V := I.image f
  obtain ⟨hxD, hdisjDVC, hDconn, hsepS, _, hI2⟩ := hcomp
  have hyD : y ∈ D := by
    rcases hsepS x hxD y hxy with h | h
    · exact h
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      exact (hyVC (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)).elim
  have hdisjDS : Disjoint D S := Finset.disjoint_of_subset_right
    (fun u hu => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    hdisjDVC
  have hScard : 2 ≤ S.card := by rw [Finset.card_image_of_injective _ hinj]; exact hI2
  -- Helper: any path `P : f i -> f j` internally in `D` satisfies `P.length + max d (8 - d) < 10`!
  have hno_long : ∀ (i j : Fin 8), i ≠ j → ∀ (P : G.Walk (f i) (f j)), P.IsPath →
      (∀ w ∈ P.support, w ∈ D ∨ w = f i ∨ w = f j) →
      10 ≤ P.length + max ((j.val + 8 - i.val) % 8) (8 - (j.val + 8 - i.val) % 8) → False := by
    intro i j hij P hPp hPsup hge10
    have hPout : ∀ w ∈ P.support, (∃ r : Fin 8, w = f r) → w = f i ∨ w = f j := fun w hw ⟨r, hr⟩ => by
      subst hr
      rcases hPsup (f r) hw with hD | h1 | h2
      · exact (Finset.disjoint_left.mp hdisjDVC hD (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)).elim
      · exact Or.inl h1
      · exact Or.inr h2
    obtain ⟨k, hk2, _, hcyc⟩ := cycle_of_path_outside_cycle hbip (by decide) f hinj hstep hij P hPp hPout (by omega)
    exact hno10 k (by omega) hcyc
  -- `I` is an independent set on `C_8`!
  have hI_indep : ∀ t ∈ I, t + 1 ∉ I := by
    intro t ht ht1
    obtain ⟨d1, hd1D, hd1t⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨d2, hd2D, hd2t⟩ := (Finset.mem_filter.mp ht1).2
    have hcol_t : col (f t) ≠ col (f (t + 1)) := hbip _ _ (hstep t)
    have hd12 : d1 ≠ d2 := fun h => hcol_t (bool_eq_of_ne_left (hbip d1 (f t) hd1t).symm (hbip d1 (f (t + 1)) (h ▸ hd2t)))
    obtain ⟨W⟩ := hDconn.preconnected ⟨d1, hd1D⟩ ⟨d2, hd2D⟩
    let homD : G.induce (D : Set V) →g G := ⟨Subtype.val, fun h => h⟩
    let P0 : G.Walk d1 d2 := (W.toPath.1).map homD
    have hP0p : P0.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact W.toPath.2.support_nodup.map Subtype.val_injective
    have hP0D : ∀ w ∈ P0.support, w ∈ D := fun w hw => by
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
      obtain ⟨u, _, rfl⟩ := hw; exact u.2
    have hft_not : f t ∉ P0.support := fun h => Finset.disjoint_left.mp hdisjDVC (hP0D _ h) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    have hft1_not : f (t + 1) ∉ P0.support := fun h => Finset.disjoint_left.mp hdisjDVC (hP0D _ h) (Finset.mem_image.mpr ⟨t + 1, Finset.mem_univ _, rfl⟩)
    let P1 : G.Walk d1 (f (t + 1)) := P0.append (SimpleGraph.Walk.cons hd2t SimpleGraph.Walk.nil)
    have hP1p : P1.IsPath := append_isPath_of_disj P0 (SimpleGraph.Walk.cons hd2t SimpleGraph.Walk.nil)
      hP0p (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]; exact hd2t.ne)) fun w hw1 hw2 => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw2
          rcases hw2 with rfl | rfl
          · rfl
          · exact (hft1_not hw1).elim
    have hft_not1 : f t ∉ P1.support := fun h => by
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 _ ▸ h) with h1 | h2
      · exact hft_not h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at h2
        exact (hstep t).ne h2
    let P : G.Walk (f t) (f (t + 1)) := SimpleGraph.Walk.cons hd1t.symm P1
    have hP0_ge1 : 1 ≤ P0.length := walk_len_ge_one_of_ne P0 hd12
    have hPsup : ∀ w ∈ P.support, w ∈ D ∨ w = f t ∨ w = f (t + 1) := fun w hw => by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases List.mem_append.mp (SimpleGraph.Walk.support_append P0 _ ▸ h1) with h2 | h3
        · exact Or.inl (hP0D w h2)
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at h3
          exact Or.inr (Or.inr h3)
    have hmax7 : max (((t + 1).val + 8 - t.val) % 8) (8 - ((t + 1).val + 8 - t.val) % 8) = 7 :=
      (by decide : ∀ r : Fin 8, max (((r + 1).val + 8 - r.val) % 8) (8 - ((r + 1).val + 8 - r.val) % 8) = 7) t
    have hne : t ≠ t + 1 := (by decide : ∀ r : Fin 8, r ≠ r + 1) t
    exact hno_long t (t + 1) hne P (SimpleGraph.Walk.IsPath.cons hP1p hft_not1) hPsup (by rw [hmax7]; simp [P, P1]; omega)
  -- Helper: pick `x0 ∈ D` of any prescribed color `c` (exists since `x, y ∈ D` with `G.Adj x y`).
  have hex_col_D : ∀ c : Bool, ∃ x0 ∈ D, col x0 = c := fun c => by
    by_cases h : col x = c
    · exact ⟨x, hxD, h⟩
    · exact ⟨y, hyD, bool_eq_of_ne_left (hbip x y hxy).symm h⟩
  -- Classify `I` via `indep_fin8_cases`!
  rcases indep_fin8_cases I hI2 hI_indep with
    ⟨i, hIeq⟩ | ⟨i, hIeq⟩ | ⟨i, hIeq⟩ | ⟨i, hIeq⟩ | ⟨hI3, hImono⟩
  · -- Surviving Case 5: `I = {i, i + 4}`!
    have hne : i ≠ i + 4 := (by decide : ∀ r : Fin 8, r ≠ r + 4) i
    have hcol_eq : col (f i) = col (f (i + 4)) :=
      (cycle_color_eq_iff hbip (by decide) f hstep i (i + 4)).mpr ((by decide : ∀ r : Fin 8, r.val % 2 = (r + 4).val % 2) i)
    have huD : f i ∉ D := fun h => Finset.disjoint_left.mp hdisjDVC h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hvD : f (i + 4) ∉ D := fun h => Finset.disjoint_left.mp hdisjDVC h (Finset.mem_image.mpr ⟨i + 4, Finset.mem_univ _, rfl⟩)
    have hsep2 : ∀ u ∈ D, ∀ w : V, G.Adj u w → w ∈ D ∨ w = f i ∨ w = f (i + 4) := fun u hu w huw => by
      rcases hsepS u hu w huw with h | h
      · exact Or.inl h
      · have h' : w ∈ I.image f := h
        rw [hIeq, Finset.image_insert, Finset.image_singleton] at h'
        simp only [Finset.mem_insert, Finset.mem_singleton] at h'
        exact Or.inr h'
    refine ⟨f i, f (i + 4), D, fun h => hne (hinj h), hcol_eq, ⟨x, hxD⟩, huD, hvD, hDconn, hsep2, ?_⟩
    rintro ⟨P, hPp, hP6, hPsup⟩
    have hmax4 : max (((i + 4).val + 8 - i.val) % 8) (8 - ((i + 4).val + 8 - i.val) % 8) = 4 :=
      (by decide : ∀ r : Fin 8, max (((r + 4).val + 8 - r.val) % 8) (8 - ((r + 4).val + 8 - r.val) % 8) = 4) i
    exact hno_long i (i + 4) hne P hPp hPsup (by rw [hmax4]; omega)
  · -- Case 1: `I = {i, i + 2}` (distance 2, same color) -> `comp_fan2_to_sep` gives length >= 4, + 6 = 10!
    exfalso
    obtain ⟨x0, hx0D, hx0c⟩ := hex_col_D (col (f i))
    obtain ⟨s1, s2, F1, F2, hs1S, hs2S, hs12, hF1p, hF2p, hFdj, hF1D, hF2D⟩ :=
      comp_fan2_to_sep G h2c D S hdisjDS hScard hsepS x0 hx0D
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hs1S
    obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hs2S
    have hab : a ≠ b := fun h => hs12 (congrArg f h)
    have hcol_ab : col (f a) = col (f i) ∧ col (f b) = col (f i) := by
      rw [hIeq] at haI hbI
      simp only [Finset.mem_insert, Finset.mem_singleton] at haI hbI
      have h2 : col (f (i + 2)) = col (f i) :=
        (cycle_color_eq_iff hbip (by decide) f hstep (i + 2) i).mpr ((by decide : ∀ r : Fin 8, (r + 2).val % 2 = r.val % 2) i)
      constructor <;> [rcases haI with rfl | rfl; rcases hbI with rfl | rfl] <;> first | rfl | exact h2
    have hF1_ge2 : 2 ≤ F1.length := walk_len_ge_two_of_ne_same_col hbip F1
      (fun h => Finset.disjoint_left.mp hdisjDS hx0D (h ▸ hs1S)) (hx0c.trans hcol_ab.1.symm)
    have hF2_ge2 : 2 ≤ F2.length := walk_len_ge_two_of_ne_same_col hbip F2
      (fun h => Finset.disjoint_left.mp hdisjDS hx0D (h ▸ hs2S)) (hx0c.trans hcol_ab.2.symm)
    let P : G.Walk (f a) (f b) := F1.reverse.append F2
    have hPp : P.IsPath := append_isPath_of_disj F1.reverse F2 (SimpleGraph.Walk.IsPath.reverse hF1p) hF2p fun w h1 h2 =>
      hFdj w (by simpa [SimpleGraph.Walk.support_reverse] using h1) h2
    have hPsup : ∀ w ∈ P.support, w ∈ D ∨ w = f a ∨ w = f b := fun w hw => by
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append F1.reverse F2 ▸ hw) with h1 | h2
      · rcases hF1D w (by simpa [SimpleGraph.Walk.support_reverse] using h1) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hF2D w (List.mem_of_mem_tail h2) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    have hmax6 : max ((b.val + 8 - a.val) % 8) (8 - (b.val + 8 - a.val) % 8) = 6 := by
      rw [hIeq] at haI hbI
      simp only [Finset.mem_insert, Finset.mem_singleton] at haI hbI
      rcases haI with ha0 | ha2 <;> rcases hbI with hb0 | hb2
      · exact (hab (ha0.trans hb0.symm)).elim
      · rw [ha0, hb2]; exact (by decide : ∀ r : Fin 8, max (((r + 2).val + 8 - r.val) % 8) (8 - ((r + 2).val + 8 - r.val) % 8) = 6) i
      · rw [ha2, hb0]; exact (by decide : ∀ r : Fin 8, max ((r.val + 8 - (r + 2).val) % 8) (8 - (r.val + 8 - (r + 2).val) % 8) = 6) i
      · exact (hab (ha2.trans hb2.symm)).elim
    exact hno_long a b hab P hPp hPsup (by rw [hmax6]; simp [P]; omega)
  · -- Case 2: `I = {i, i + 3}` (distance 3, opposite colors) -> `sublemma_3_1` gives length >= 5, + 5 = 10!
    exfalso
    have hne : i ≠ i + 3 := (by decide : ∀ r : Fin 8, r ≠ r + 3) i
    have hcol_opp : col (f i) ≠ col (f (i + 3)) :=
      (cycle_color_eq_iff hbip (by decide) f hstep i (i + 3)).not.mpr ((by decide : ∀ r : Fin 8, r.val % 2 ≠ (r + 3).val % 2) i)
    have huD : f i ∉ D := fun h => Finset.disjoint_left.mp hdisjDVC h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hvD : f (i + 3) ∉ D := fun h => Finset.disjoint_left.mp hdisjDVC h (Finset.mem_image.mpr ⟨i + 3, Finset.mem_univ _, rfl⟩)
    have hsep2 : ∀ u ∈ D, ∀ w : V, G.Adj u w → w ∈ D ∨ w = f i ∨ w = f (i + 3) := fun u hu w huw => by
      rcases hsepS u hu w huw with h | h
      · exact Or.inl h
      · have h' : w ∈ I.image f := h
        rw [hIeq, Finset.image_insert, Finset.image_singleton] at h'
        simp only [Finset.mem_insert, Finset.mem_singleton] at h'
        exact Or.inr h'
    obtain ⟨P, hPp, hP5, hPsup⟩ := sublemma_3_1 G col hbip h2c hdeg (f i) (f (i + 3)) hcol_opp D ⟨x, hxD⟩ huD hvD hsep2
    have hmax5 : max (((i + 3).val + 8 - i.val) % 8) (8 - ((i + 3).val + 8 - i.val) % 8) = 5 :=
      (by decide : ∀ r : Fin 8, max (((r + 3).val + 8 - r.val) % 8) (8 - ((r + 3).val + 8 - r.val) % 8) = 5) i
    exact hno_long i (i + 3) hne P hPp hPsup (by rw [hmax5]; omega)
  · -- Case 3: `I = {i, i + 3, i + 5}` (size 3)!
    exfalso
    let u := f i
    let v1 := f (i + 3)
    let v2 := f (i + 5)
    have hS_eq : S = {u, v1, v2} := by
      simp only [S, u, v1, v2, hIeq, Finset.image_insert, Finset.image_singleton]
    have hcol_uv1 : col u ≠ col v1 :=
      (cycle_color_eq_iff hbip (by decide) f hstep i (i + 3)).not.mpr ((by decide : ∀ r : Fin 8, r.val % 2 ≠ (r + 3).val % 2) i)
    have hcol_uv2 : col u ≠ col v2 :=
      (cycle_color_eq_iff hbip (by decide) f hstep i (i + 5)).not.mpr ((by decide : ∀ r : Fin 8, r.val % 2 ≠ (r + 5).val % 2) i)
    have hcol_v12 : col v1 = col v2 :=
      (cycle_color_eq_iff hbip (by decide) f hstep (i + 3) (i + 5)).mpr ((by decide : ∀ r : Fin 8, (r + 3).val % 2 = (r + 5).val % 2) i)
    have huv1 : u ≠ v1 := fun h => hcol_uv1 (congrArg col h)
    have huv2 : u ≠ v2 := fun h => hcol_uv2 (congrArg col h)
    have hne_i3 : i ≠ i + 3 := (by decide : ∀ r : Fin 8, r ≠ r + 3) i
    have hne_i5 : i ≠ i + 5 := (by decide : ∀ r : Fin 8, r ≠ r + 5) i
    have hne_35 : i + 3 ≠ i + 5 := (by decide : ∀ r : Fin 8, r + 3 ≠ r + 5) i
    have hv12 : v1 ≠ v2 := fun h => hne_35 (hinj h)
    have hmax_uv1 : max (((i + 3).val + 8 - i.val) % 8) (8 - ((i + 3).val + 8 - i.val) % 8) = 5 :=
      (by decide : ∀ r : Fin 8, max (((r + 3).val + 8 - r.val) % 8) (8 - ((r + 3).val + 8 - r.val) % 8) = 5) i
    have hmax_uv2 : max (((i + 5).val + 8 - i.val) % 8) (8 - ((i + 5).val + 8 - i.val) % 8) = 5 :=
      (by decide : ∀ r : Fin 8, max (((r + 5).val + 8 - r.val) % 8) (8 - ((r + 5).val + 8 - r.val) % 8) = 5) i
    have hmax_v12 : max (((i + 5).val + 8 - (i + 3).val) % 8) (8 - ((i + 5).val + 8 - (i + 3).val) % 8) = 6 :=
      (by decide : ∀ r : Fin 8, max (((r + 5).val + 8 - (r + 3).val) % 8) (8 - ((r + 5).val + 8 - (r + 3).val) % 8) = 6) i
    -- Any `y ∈ D` with `col y ≠ col u` has `>= 2` neighbors in `D` (can only attach to `u` in `S`).
    have hdegD_y : ∀ y ∈ D, col y ≠ col u → 2 ≤ (D.filter (G.Adj y)).card := by
      intro y hyD hyc
      have hsub : Finset.univ.filter (G.Adj y) ⊆ insert u (D.filter (G.Adj y)) := by
        intro w hw
        have hyw := (Finset.mem_filter.mp hw).2
        rcases hsepS y hyD w hyw with hwD | hwS
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwD, hyw⟩)
        · have hwS' : w ∈ S := hwS
          rw [hS_eq] at hwS'; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS'
          rcases hwS' with rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact (hbip y v1 hyw (bool_eq_of_ne_left hyc hcol_uv1)).elim
          · exact (hbip y v2 hyw (bool_eq_of_ne_left hyc hcol_uv2)).elim
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have := hdeg y; omega
    by_cases hboth : ∃ x1 ∈ D, G.Adj x1 v1 ∧ G.Adj x1 v2
    · -- Sub-subcase 3b: `x1 ∈ D` is adjacent to BOTH `v1` and `v2`!
      obtain ⟨x1, hx1D, hx1v1, hx1v2⟩ := hboth
      have hx1c : col x1 = col u := bool_eq_of_ne_left (hbip x1 v1 hx1v1) hcol_uv1.symm
      -- Pick `y ∈ N_D(x1)` (exists since `deg(x1) >= 3` and `x1` only sees `{v1, v2}` in `S`)!
      have hy1_ex : ∃ y ∈ D, G.Adj x1 y := by
        by_contra hno'; push Not at hno'
        have hsub : Finset.univ.filter (G.Adj x1) ⊆ {v1, v2} := by
          intro w hw; have hx1w := (Finset.mem_filter.mp hw).2
          rcases hsepS x1 hx1D w hx1w with hwD | hwS
          · exact (hno' w hwD hx1w).elim
          · have hwS' : w ∈ S := hwS
            rw [hS_eq] at hwS'; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS'
            rcases hwS' with rfl | rfl | rfl
            · exact (hbip x1 u hx1w hx1c).elim
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hv12] at hle; have := hdeg x1; omega
      obtain ⟨y1, hy1D, hx1y1⟩ := hy1_ex
      have hy1c : col y1 ≠ col u := by rw [← hx1c]; exact (hbip x1 y1 hx1y1).symm
      -- Since `deg_D(y1) >= 2`, pick `x2 ∈ N_D(y1) \ {x1}`!
      have hx2_ex : ∃ x2 ∈ D, x2 ≠ x1 ∧ G.Adj y1 x2 := by
        by_contra hno'; push Not at hno'
        have hsub : D.filter (G.Adj y1) ⊆ {x1} := fun w hw => by
          obtain ⟨hwD, hy1w⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_singleton.mpr (by by_contra hne; exact hno' w hwD hne hy1w)
        have hle := Finset.card_le_card hsub; simp at hle
        have := hdegD_y y1 hy1D hy1c; omega
      obtain ⟨x2, hx2D, hx21, hy1x2⟩ := hx2_ex
      have hx2c : col x2 = col u := bool_eq_of_ne_left (hbip y1 x2 hy1x2).symm hy1c
      -- `x2` cannot be adjacent to `v1` or `v2` (else 4-path `v2 - x1 - y1 - x2 - v1` gives `C_10`)!
      have hx2_nv1 : ¬ G.Adj x2 v1 := fun h => by
        let P : G.Walk v1 v2 := SimpleGraph.Walk.cons h.symm (SimpleGraph.Walk.cons hy1x2.symm
          (SimpleGraph.Walk.cons hx1y1.symm (SimpleGraph.Walk.cons hx1v2 SimpleGraph.Walk.nil)))
        have hPp : P.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          simp only [P, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
          have hne_v1 : ∀ d ∈ D, v1 ≠ d := fun d hd h => Finset.disjoint_left.mp hdisjDS hd (h ▸ (by rw [hS_eq]; simp))
          have hne_v2 : ∀ d ∈ D, d ≠ v2 := fun d hd h => Finset.disjoint_left.mp hdisjDS hd (h ▸ (by rw [hS_eq]; simp))
          refine ⟨by rintro (h | h | h | h); exact hne_v1 _ hx2D h; exact hne_v1 _ hy1D h; exact hne_v1 _ hx1D h; exact hv12 h,
            by rintro (h | h | h); exact hy1x2.ne.symm h; exact hx21 h; exact hne_v2 _ hx2D h,
            by rintro (h | h); exact hx1y1.ne.symm h; exact hne_v2 _ hy1D h,
            ⟨hne_v2 _ hx1D, not_false⟩⟩
        have hPsup : ∀ w ∈ P.support, w ∈ D ∨ w = v1 ∨ w = v2 := fun w hw => by
          simp only [P, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl hx2D | exact Or.inl hy1D | exact Or.inl hx1D | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
        exact hno_long (i + 3) (i + 5) hne_35 P hPp hPsup (by rw [hmax_v12]; simp [P])
      have hx2_nv2 : ¬ G.Adj x2 v2 := fun h => by
        let P : G.Walk v1 v2 := SimpleGraph.Walk.cons hx1v1.symm (SimpleGraph.Walk.cons hx1y1
          (SimpleGraph.Walk.cons hy1x2 (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)))
        have hPp : P.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          simp only [P, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
          have hne_v1 : ∀ d ∈ D, v1 ≠ d := fun d hd h => Finset.disjoint_left.mp hdisjDS hd (h ▸ (by rw [hS_eq]; simp))
          have hne_v2 : ∀ d ∈ D, d ≠ v2 := fun d hd h => Finset.disjoint_left.mp hdisjDS hd (h ▸ (by rw [hS_eq]; simp))
          refine ⟨by rintro (h | h | h | h); exact hne_v1 _ hx1D h; exact hne_v1 _ hy1D h; exact hne_v1 _ hx2D h; exact hv12 h,
            by rintro (h | h | h); exact hx1y1.ne h; exact hx21.symm h; exact hne_v2 _ hx1D h,
            by rintro (h | h); exact hy1x2.ne h; exact hne_v2 _ hy1D h,
            ⟨hne_v2 _ hx2D, not_false⟩⟩
        have hPsup : ∀ w ∈ P.support, w ∈ D ∨ w = v1 ∨ w = v2 := fun w hw => by
          simp only [P, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl hx2D | exact Or.inl hy1D | exact Or.inl hx1D | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
        exact hno_long (i + 3) (i + 5) hne_35 P hPp hPsup (by rw [hmax_v12]; simp [P])
      -- Test whether `x2` can reach `S` in `G - {x1, y1}`!
      let Hxy := G.induce {w : V | w ≠ x1 ∧ w ≠ y1}
      have hx2_ok : x2 ≠ x1 ∧ x2 ≠ y1 := ⟨hx21, hy1x2.ne.symm⟩
      by_cases hreachS : ∃ s : {w : V // w ≠ x1 ∧ w ≠ y1}, s.1 ∈ S ∧ Hxy.Reachable ⟨x2, hx2_ok⟩ s
      · obtain ⟨s0, hs0S, ⟨W⟩⟩ := hreachS
        let homxy : Hxy →g G := ⟨Subtype.val, fun h => h⟩
        let P0 : G.Walk x2 s0.1 := (W.toPath.1).map homxy
        have hP0p : P0.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact W.toPath.2.support_nodup.map Subtype.val_injective
        have hx1_not : x1 ∉ P0.support := fun h => by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at h; obtain ⟨w, _, hw⟩ := h; exact w.2.1 hw
        have hy1_not : y1 ∉ P0.support := fun h => by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at h; obtain ⟨w, _, hw⟩ := h; exact w.2.2 hw
        obtain ⟨s, hsS, P, hPp, hPsub, hPhit⟩ := path_truncate_first_hit P0 hP0p S hs0S
        have hx1_notP : x1 ∉ P.support := fun h => hx1_not (hPsub x1 h)
        have hy1_notP : y1 ∉ P.support := fun h => hy1_not (hPsub y1 h)
        have hPinD : ∀ w ∈ P.support, w ∈ D ∨ w = s := path_stays_in_comp hsepS P hPp hx2D hPhit
        -- Helper: prepend `v_other - x1 - y1 - x2` to `P : x2 -> s`!
        have prepend3 : ∀ (vo : V) (hvoS : vo ∈ S) (hvos : vo ≠ s) (hvo_x1 : G.Adj vo x1),
            ∃ Q : G.Walk vo s, Q.IsPath ∧ Q.length = P.length + 3 ∧ ∀ w ∈ Q.support, w ∈ D ∨ w = vo ∨ w = s := by
          intro vo hvoS hvos hvo_x1
          have hvo_notP : vo ∉ P.support := fun h => hvos (hPhit vo h hvoS)
          have hvo_neq_y1 : vo ≠ y1 := fun h => Finset.disjoint_left.mp hdisjDS hy1D (h ▸ hvoS)
          have hvo_neq_x1 : vo ≠ x1 := hvo_x1.ne
          let Q1 : G.Walk y1 s := SimpleGraph.Walk.cons hy1x2 P
          let Q2 : G.Walk x1 s := SimpleGraph.Walk.cons hx1y1 Q1
          let Q : G.Walk vo s := SimpleGraph.Walk.cons hvo_x1 Q2
          have hQ1p : Q1.IsPath := SimpleGraph.Walk.IsPath.cons hPp hy1_notP
          have hQ2p : Q2.IsPath := SimpleGraph.Walk.IsPath.cons hQ1p (by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons]; rintro (h | h); exact hx1y1.ne h; exact hx1_notP h)
          have hQp : Q.IsPath := SimpleGraph.Walk.IsPath.cons hQ2p (by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_cons, List.mem_cons]
            rintro (h | h | h); exact hvo_neq_x1 h; exact hvo_neq_y1 h; exact hvo_notP h)
          refine ⟨Q, hQp, by simp [Q, Q2, Q1], fun w hw => ?_⟩
          simp only [Q, Q2, Q1, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | rfl | rfl | hwP
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hx1D
          · exact Or.inl hy1D
          · rcases hPinD w hwP with hD | rfl
            · exact Or.inl hD
            · exact Or.inr (Or.inr rfl)
        rw [hS_eq] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
        rcases hsS with rfl | rfl | rfl
        · -- `s = u`: `col x2 = col u`, so `P.length >= 2`, total `>= 5` (`v1 -> u`)!
          have hP2 : 2 ≤ P.length := walk_len_ge_two_of_ne_same_col hbip P
            (fun h => Finset.disjoint_left.mp hdisjDS hx2D (h ▸ (by rw [hS_eq]; simp))) hx2c
          obtain ⟨Q, hQp, hQl, hQsup⟩ := prepend3 v1 (by rw [hS_eq]; simp) huv1.symm hx1v1.symm
          exact hno_long i (i + 3) hne_i3 Q.reverse (SimpleGraph.Walk.IsPath.reverse hQp)
            (fun w hw => by rcases hQsup w (by simpa [SimpleGraph.Walk.support_reverse] using hw) with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
            (by rw [hmax_uv1]; simp [hQl]; omega)
        · -- `s = v1`: `¬ G.Adj x2 v1` and `col x2 ≠ col v1`, so `P.length >= 3`, total `>= 6` (`v2 -> v1`)!
          have hP3 : 3 ≤ P.length := walk_len_ge_three_of_diff_col_not_adj hbip P (by rw [hx2c]; exact hcol_uv1) hx2_nv1
          obtain ⟨Q, hQp, hQl, hQsup⟩ := prepend3 v2 (by rw [hS_eq]; simp) hv12.symm hx1v2.symm
          exact hno_long (i + 3) (i + 5) hne_35 Q.reverse (SimpleGraph.Walk.IsPath.reverse hQp)
            (fun w hw => by rcases hQsup w (by simpa [SimpleGraph.Walk.support_reverse] using hw) with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
            (by rw [hmax_v12]; simp [hQl]; omega)
        · -- `s = v2`: `¬ G.Adj x2 v2`, so `P.length >= 3`, total `>= 6` (`v1 -> v2`)!
          have hP3 : 3 ≤ P.length := walk_len_ge_three_of_diff_col_not_adj hbip P (by rw [hx2c]; exact hcol_uv2) hx2_nv2
          obtain ⟨Q, hQp, hQl, hQsup⟩ := prepend3 v1 (by rw [hS_eq]; simp) hv12 hx1v1.symm
          exact hno_long (i + 3) (i + 5) hne_35 Q hQp hQsup (by rw [hmax_v12]; omega)
      · -- `x2` CANNOT reach `S` in `G - {x1, y1}`! Define component `E` separated by `{x1, y1}`!
        push Not at hreachS
        let E : Finset V := D.filter fun z =>
          ∃ hok : z ≠ x1 ∧ z ≠ y1, Hxy.Reachable ⟨x2, hx2_ok⟩ ⟨z, hok⟩
        have hx2E : x2 ∈ E := Finset.mem_filter.mpr ⟨hx2D, hx2_ok, SimpleGraph.Reachable.refl _⟩
        have hED : E ⊆ D := Finset.filter_subset _ _
        have hx1E : x1 ∉ E := fun h => (Finset.mem_filter.mp h).2.1.1 rfl
        have hy1E : y1 ∉ E := fun h => (Finset.mem_filter.mp h).2.1.2 rfl
        have hsepE : ∀ z ∈ E, ∀ w : V, G.Adj z w → w ∈ E ∨ w = x1 ∨ w = y1 := by
          intro z hzE w hzw
          by_cases hwx1 : w = x1; · exact Or.inr (Or.inl hwx1)
          by_cases hwy1 : w = y1; · exact Or.inr (Or.inr hwy1)
          obtain ⟨hzD, hzok, hrz⟩ := Finset.mem_filter.mp hzE
          have hwok : w ≠ x1 ∧ w ≠ y1 := ⟨hwx1, hwy1⟩
          have hrw : Hxy.Reachable ⟨x2, hx2_ok⟩ ⟨w, hwok⟩ :=
            hrz.trans (SimpleGraph.Adj.reachable (show Hxy.Adj ⟨z, hzok⟩ ⟨w, hwok⟩ from hzw))
          rcases hsepS z hzD w hzw with hwD | hwS
          · exact Or.inl (Finset.mem_filter.mpr ⟨hwD, hwok, hrw⟩)
          · exact (hreachS ⟨w, hwok⟩ hwS hrw).elim
        obtain ⟨Q, hQp, hQ5, hQsup⟩ := sublemma_3_1 G col hbip h2c hdeg x1 y1 (hbip x1 y1 hx1y1) E ⟨x2, hx2E⟩ hx1E hy1E hsepE
        -- In `G - x1`, take a path from `y1` to `u ∈ S`, truncate at first hit `s ∈ S`!
        have hu_nex1 : u ≠ x1 := fun h => Finset.disjoint_left.mp hdisjDS hx1D (h ▸ (by rw [hS_eq]; simp))
        obtain ⟨W⟩ := (h2c.2 x1).preconnected ⟨y1, hx1y1.ne.symm⟩ ⟨u, hu_nex1⟩
        let homx1 : G.induce {z | z ≠ x1} →g G := ⟨Subtype.val, fun h => h⟩
        let R0 : G.Walk y1 u := (W.toPath.1).map homx1
        have hR0p : R0.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
          exact W.toPath.2.support_nodup.map Subtype.val_injective
        have hx1_notR0 : x1 ∉ R0.support := fun h => by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at h; obtain ⟨w, _, hw⟩ := h; exact w.2 hw
        obtain ⟨s, hsS, R, hRp, hRsub, hRhit⟩ := path_truncate_first_hit R0 hR0p S (by rw [hS_eq]; simp)
        have hx1_notR : x1 ∉ R.support := fun h => hx1_notR0 (hRsub x1 h)
        have hRinD : ∀ w ∈ R.support, w ∈ D ∨ w = s := path_stays_in_comp hsepS R hRp hy1D hRhit
        have hsepE_S : ∀ z ∈ E, ∀ w : V, G.Adj z w → w ∈ E ∨ w ∈ ({x1, y1} : Finset V) := fun z hz w hzw => by
          rcases hsepE z hz w hzw with h | rfl | rfl
          · exact Or.inl h
          · exact Or.inr (Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs_notE : s ∉ E := fun h => Finset.disjoint_left.mp hdisjDS (hED h) hsS
        have hR_noE : ∀ w ∈ R.support, w ∉ E := by
          intro w hw hwE
          obtain ⟨R1, R2, _, _, _, _, hR2sub, hR12⟩ := path_split_at R hRp hw
          obtain ⟨t, htR2, htS⟩ := walk_exit_sep hsepE_S R2 hwE hs_notE
          simp only [Finset.mem_insert, Finset.mem_singleton] at htS
          rcases htS with htx | hty
          · exact hx1_notR (htx ▸ hR2sub t htR2)
          · have : y1 = w := hR12 y1 (SimpleGraph.Walk.start_mem_support R1) (hty ▸ htR2)
            exact hy1E (this ▸ hwE)
        have hQRp : (Q.append R).IsPath := append_isPath_of_disj Q R hQp hRp fun w hwQ hwR => by
          rcases hQsup w hwQ with hwE | hwx | hwy
          · exact (hR_noE w hwR hwE).elim
          · exact (hx1_notR (hwx ▸ hwR)).elim
          · exact hwy
        have hR1 : 1 ≤ R.length := walk_len_ge_one_of_ne R (fun h => Finset.disjoint_left.mp hdisjDS hy1D (h ▸ hsS))
        -- Prepend `vo - x1` (where `vo ∈ {v1, v2} \ {s}`) to `Q.append R`!
        have prepend1 : ∀ (vo : V) (hvoS : vo ∈ S) (hvos : vo ≠ s) (hvo_x1 : G.Adj vo x1),
            ∃ Ptot : G.Walk vo s, Ptot.IsPath ∧ 7 ≤ Ptot.length ∧ ∀ w ∈ Ptot.support, w ∈ D ∨ w = vo ∨ w = s := by
          intro vo hvoS hvos hvo_x1
          have hvo_notQR : vo ∉ (Q.append R).support := fun h => by
            rcases List.mem_append.mp (SimpleGraph.Walk.support_append Q R ▸ h) with h1 | h2
            · rcases hQsup vo h1 with hwE | hwx | hwy
              · exact Finset.disjoint_left.mp hdisjDS (hED hwE) hvoS
              · exact Finset.disjoint_left.mp hdisjDS hx1D (hwx ▸ hvoS)
              · exact Finset.disjoint_left.mp hdisjDS hy1D (hwy ▸ hvoS)
            · exact hvos (hRhit vo (List.mem_of_mem_tail h2) hvoS)
          let Ptot : G.Walk vo s := SimpleGraph.Walk.cons hvo_x1 (Q.append R)
          refine ⟨Ptot, SimpleGraph.Walk.IsPath.cons hQRp hvo_notQR, by simp [Ptot]; omega, fun w hw => ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact Or.inr (Or.inl rfl)
          · rcases List.mem_append.mp (SimpleGraph.Walk.support_append Q R ▸ hw') with h1 | h2
            · rcases hQsup w h1 with hwE | rfl | rfl
              · exact Or.inl (hED hwE)
              · exact Or.inl hx1D
              · exact Or.inl hy1D
            · rcases hRinD w (List.mem_of_mem_tail h2) with hD | rfl
              · exact Or.inl hD
              · exact Or.inr (Or.inr rfl)
        rw [hS_eq] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
        rcases hsS with rfl | rfl | rfl
        · obtain ⟨Ptot, hPp, hPl7, hPsup⟩ := prepend1 v1 (by rw [hS_eq]; simp) huv1.symm hx1v1.symm
          exact hno_long i (i + 3) hne_i3 Ptot.reverse (SimpleGraph.Walk.IsPath.reverse hPp)
            (fun w hw => by rcases hPsup w (by simpa [SimpleGraph.Walk.support_reverse] using hw) with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
            (by rw [hmax_uv1]; simp; omega)
        · obtain ⟨Ptot, hPp, hPl7, hPsup⟩ := prepend1 v2 (by rw [hS_eq]; simp) hv12.symm hx1v2.symm
          exact hno_long (i + 3) (i + 5) hne_35 Ptot.reverse (SimpleGraph.Walk.IsPath.reverse hPp)
            (fun w hw => by rcases hPsup w (by simpa [SimpleGraph.Walk.support_reverse] using hw) with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
            (by rw [hmax_v12]; simp; omega)
        · obtain ⟨Ptot, hPp, hPl7, hPsup⟩ := prepend1 v1 (by rw [hS_eq]; simp) hv12 hx1v1.symm
          exact hno_long (i + 3) (i + 5) hne_35 Ptot hPp hPsup (by rw [hmax_v12]; omega)
    · -- Sub-subcase 3a: NO `x1 ∈ D` is adjacent to both `v1` and `v2` -> `delta(D) >= 2` -> cycle `Q` in `D`!
      push Not at hboth
      have hdegD : ∀ w ∈ D, 2 ≤ (D.filter (G.Adj w)).card := by
        intro w hwD
        by_cases hwc : col w = col u
        · have hS_le1 : (S.filter (G.Adj w)).card ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ (S.filter (G.Adj w)).card := by omega
            have hsub : S.filter (G.Adj w) ⊆ {v1, v2} := by
              intro z hz; obtain ⟨hzS, hwz⟩ := Finset.mem_filter.mp hz
              rw [hS_eq] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
              rcases hzS with rfl | rfl | rfl
              · exact (hbip w u hwz hwc).elim
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have heq : S.filter (G.Adj w) = {v1, v2} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hv12]; exact h2)
            exact hboth w hwD
              (Finset.mem_filter.mp (heq ▸ (by simp : v1 ∈ ({v1, v2} : Finset V)))).2
              (Finset.mem_filter.mp (heq ▸ (by simp : v2 ∈ ({v1, v2} : Finset V)))).2
          have hcov : Finset.univ.filter (G.Adj w) ⊆ D.filter (G.Adj w) ∪ S.filter (G.Adj w) := fun z hz => by
            have hwz := (Finset.mem_filter.mp hz).2
            rcases hsepS w hwD z hwz with hzD | hzS
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzD, hwz⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS, hwz⟩)
          have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          have := hdeg w; omega
        · exact hdegD_y w hwD hwc
      obtain ⟨L, _, qf, hL4, hLev, hqinj, hqD, hqstep⟩ :=
        exists_cycle_of_min_deg_ge_two G col hbip D ⟨x, hxD⟩ hdegD
      let VQ : Finset V := Finset.univ.image qf
      have hVQD : VQ ⊆ D := fun w hw => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw; exact hqD t
      have hVQ2 : 2 ≤ VQ.card := by
        rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨q1, q2, s1, s2, P1, P2, hq1Q, hq2Q, hq12, hs1S, hs2S, hs12,
        hP1p, hP2p, hPdj, hP1D, hP2D, hP1Q, hP2Q⟩ :=
        comp_menger2_to_sep G h2c D S VQ hdisjDS hVQD hVQ2 hScard hsepS
      obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hq1Q
      obtain ⟨r2, _, rfl⟩ := Finset.mem_image.mp hq2Q
      have hr12 : r1 ≠ r2 := fun h => hq12 (congrArg qf h)
      have hs1_notD : s1 ∉ D := fun h => Finset.disjoint_left.mp hdisjDS h hs1S
      have hs2_notD : s2 ∉ D := fun h => Finset.disjoint_left.mp hdisjDS h hs2S
      obtain ⟨P, hPp, hPsup, hP5, hP4⟩ :=
        glue_paths_to_cycle hbip hL4 hLev qf hqinj hqstep hqD hs1_notD hs2_notD hs12 hr12 P1 P2 hP1p hP2p hPdj hP1D hP2D
          (fun w hw ⟨t, ht⟩ => hP1Q w hw (ht ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
          (fun w hw ⟨t, ht⟩ => hP2Q w hw (ht ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
      rw [hS_eq] at hs1S hs2S; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1S hs2S
      rcases hs1S with rfl | rfl | rfl <;> rcases hs2S with rfl | rfl | rfl
      · exact (hs12 rfl).elim
      · exact hno_long i (i + 3) hne_i3 P hPp hPsup (by rw [hmax_uv1]; have := hP5 hcol_uv1; omega)
      · exact hno_long i (i + 5) hne_i5 P hPp hPsup (by rw [hmax_uv2]; have := hP5 hcol_uv2; omega)
      · exact hno_long i (i + 3) hne_i3 P.reverse (SimpleGraph.Walk.IsPath.reverse hPp)
          (fun w hw => by rcases hPsup w (by simpa [SimpleGraph.Walk.support_reverse] using hw) with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
          (by rw [hmax_uv1]; have := hP5 hcol_uv1.symm; simp; omega)
      · exact (hs12 rfl).elim
      · exact hno_long (i + 3) (i + 5) hne_35 P hPp hPsup (by rw [hmax_v12]; have := hP4 hcol_v12; omega)
      · exact hno_long i (i + 5) hne_i5 P.reverse (SimpleGraph.Walk.IsPath.reverse hPp)
          (fun w hw => by rcases hPsup w (by simpa [SimpleGraph.Walk.support_reverse] using hw) with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
          (by rw [hmax_uv2]; have := hP5 hcol_uv2.symm; simp; omega)
      · exact hno_long (i + 3) (i + 5) hne_35 P.reverse (SimpleGraph.Walk.IsPath.reverse hPp)
          (fun w hw => by rcases hPsup w (by simpa [SimpleGraph.Walk.support_reverse] using hw) with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
          (by rw [hmax_v12]; have := hP4 hcol_v12.symm; simp; omega)
      · exact (hs12 rfl).elim
  · -- Case 4: `I` monochromatic with `3 <= I.card`!
    exfalso
    obtain ⟨t0, ht0I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    obtain ⟨x0, hx0D, hx0c⟩ := hex_col_D (col (f t0))
    obtain ⟨s1, s2, F1, F2, hs1S, hs2S, hs12, hF1p, hF2p, hFdj, hF1D, hF2D⟩ :=
      comp_fan2_to_sep G h2c D S hdisjDS hScard hsepS x0 hx0D
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hs1S
    obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hs2S
    have hab : a ≠ b := fun h => hs12 (congrArg f h)
    have hcol_a : col (f a) = col (f t0) := (cycle_color_eq_iff hbip (by decide) f hstep a t0).mpr (hImono a haI t0 ht0I)
    have hcol_b : col (f b) = col (f t0) := (cycle_color_eq_iff hbip (by decide) f hstep b t0).mpr (hImono b hbI t0 ht0I)
    have hF1_ge2 : 2 ≤ F1.length := walk_len_ge_two_of_ne_same_col hbip F1
      (fun h => Finset.disjoint_left.mp hdisjDS hx0D (h ▸ hs1S)) (hx0c.trans hcol_a.symm)
    have hF2_ge2 : 2 ≤ F2.length := walk_len_ge_two_of_ne_same_col hbip F2
      (fun h => Finset.disjoint_left.mp hdisjDS hx0D (h ▸ hs2S)) (hx0c.trans hcol_b.symm)
    let P : G.Walk (f a) (f b) := F1.reverse.append F2
    have hPp : P.IsPath := append_isPath_of_disj F1.reverse F2 (SimpleGraph.Walk.IsPath.reverse hF1p) hF2p fun w h1 h2 =>
      hFdj w (by simpa [SimpleGraph.Walk.support_reverse] using h1) h2
    have hP_ge4 : 4 ≤ P.length := by simp [P]; omega
    have hPsup : ∀ w ∈ P.support, w ∈ D ∨ w = f a ∨ w = f b := fun w hw => by
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append F1.reverse F2 ▸ hw) with h1 | h2
      · rcases hF1D w (by simpa [SimpleGraph.Walk.support_reverse] using h1) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hF2D w (List.mem_of_mem_tail h2) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    -- `a` and `b` MUST be opposite (`b = a + 4`), else `max d (8 - d) = 6`, giving `4 + 6 = 10`!
    have hb_opp : b = a + 4 := by
      have hpar : a.val % 2 = b.val % 2 := hImono a haI b hbI
      by_contra hne4
      have hmax6 : max ((b.val + 8 - a.val) % 8) (8 - (b.val + 8 - a.val) % 8) = 6 := by
        have haux : ∀ p q : Fin 8, p ≠ q → p.val % 2 = q.val % 2 → q ≠ p + 4 →
            max ((q.val + 8 - p.val) % 8) (8 - (q.val + 8 - p.val) % 8) = 6 := by decide
        exact haux a b hab hpar hne4
      exact hno_long a b hab P hPp hPsup (by rw [hmax6]; omega)
    -- Pick a 3rd index `c ∈ I \ {a, b}`: `c` is at distance 2 from BOTH `a` and `b`!
    have hc_ex : ∃ c ∈ I, c ≠ a ∧ c ≠ b := by
      by_contra hno'; push Not at hno'
      have hsub : I ⊆ {a, b} := fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hta : t = a; · exact Or.inl hta
        · exact Or.inr (hno' t ht hta)
      have hle := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
    obtain ⟨c, hcI, hca, hcb⟩ := hc_ex
    obtain ⟨d0, hd0D, hd0c⟩ := (Finset.mem_filter.mp hcI).2
    -- Connect `d0` to `x0` in `G.induce D`, prepend `f c - d0`, and truncate at first hit `w` of `P.support`!
    obtain ⟨Wdx⟩ := hDconn.preconnected ⟨d0, hd0D⟩ ⟨x0, hx0D⟩
    let homD : G.induce (D : Set V) →g G := ⟨Subtype.val, fun h => h⟩
    let R0 : G.Walk d0 x0 := (Wdx.toPath.1).map homD
    have hR0p : R0.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact Wdx.toPath.2.support_nodup.map Subtype.val_injective
    have hR0D : ∀ z ∈ R0.support, z ∈ D := fun z hz => by
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz; exact u.2
    have hx0_in_P : x0 ∈ P.support := by
      rw [SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (by simpa [SimpleGraph.Walk.support_reverse] using SimpleGraph.Walk.start_mem_support F1)
    obtain ⟨w, hwP, R1, hR1p, hR1sub, hR1hit⟩ := path_truncate_first_hit R0 hR0p P.support.toFinset (List.mem_toFinset.mpr hx0_in_P)
    have hw_mem_P : w ∈ P.support := List.mem_toFinset.mp hwP
    have hR1D : ∀ z ∈ R1.support, z ∈ D := fun z hz => hR0D z (hR1sub z hz)
    have hfc_not_R1 : f c ∉ R1.support := fun h =>
      Finset.disjoint_left.mp hdisjDVC (hR1D _ h) (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
    let R : G.Walk (f c) w := SimpleGraph.Walk.cons hd0c.symm R1
    have hRp : R.IsPath := SimpleGraph.Walk.IsPath.cons hR1p hfc_not_R1
    have hR_ge1 : 1 ≤ R.length := by simp [R]
    have hwD : w ∈ D := hR1D w (SimpleGraph.Walk.end_mem_support R1)
    have hR_meet_P : ∀ z ∈ R.support, z ∈ P.support → z = w := fun z hzR hzP => by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hzR
      rcases hzR with rfl | hz1
      · rcases hPsup (f c) hzP with hD | h1 | h2
        · exact (Finset.disjoint_left.mp hdisjDVC hD (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)).elim
        · exact (hca (hinj h1)).elim
        · exact (hcb (hinj h2)).elim
      · exact hR1hit z hz1 (List.mem_toFinset.mpr hzP)
    obtain ⟨PL, PR, hPLp, hPRp, hPLRlen, hPLsub, hPRsub, hPLPRdj⟩ := path_split_at P hPp hw_mem_P
    have hmax_ca : max ((a.val + 8 - c.val) % 8) (8 - (a.val + 8 - c.val) % 8) = 6 := by
      have haux : ∀ p q r : Fin 8, q = p + 4 → r ≠ p → r ≠ q → r.val % 2 = p.val % 2 →
          max ((p.val + 8 - r.val) % 8) (8 - (p.val + 8 - r.val) % 8) = 6 := by decide
      exact haux a b c hb_opp hca hcb (hImono c hcI a haI)
    have hmax_cb : max ((b.val + 8 - c.val) % 8) (8 - (b.val + 8 - c.val) % 8) = 6 := by
      have haux : ∀ p q r : Fin 8, q = p + 4 → r ≠ p → r ≠ q → r.val % 2 = p.val % 2 →
          max ((q.val + 8 - r.val) % 8) (8 - (q.val + 8 - r.val) % 8) = 6 := by decide
      exact haux a b c hb_opp hca hcb (hImono c hcI a haI)
    have hcol_c : col (f c) = col (f a) := (cycle_color_eq_iff hbip (by decide) f hstep c a).mpr (hImono c hcI a haI)
    have hR_PL_p : (R.append PL.reverse).IsPath := append_isPath_of_disj R PL.reverse hRp
      (SimpleGraph.Walk.IsPath.reverse hPLp) fun z hzR hzPL =>
        hR_meet_P z hzR (hPLsub z (by simpa [SimpleGraph.Walk.support_reverse] using hzPL))
    have hR_PR_p : (R.append PR).IsPath := append_isPath_of_disj R PR hRp hPRp fun z hzR hzPR =>
      hR_meet_P z hzR (hPRsub z hzPR)
    have hR_PL_sup : ∀ z ∈ (R.append PL.reverse).support, z ∈ D ∨ z = f c ∨ z = f a := fun z hz => by
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append R PL.reverse ▸ hz) with h1 | h2
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h1'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (hR1D z h1')
      · have hzPL : z ∈ PL.support := by simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail h2
        rcases hPsup z (hPLsub z hzPL) with hD | hza | hzb
        · exact Or.inl hD
        · exact Or.inr (Or.inr hza)
        · have hzw : z = w := hPLPRdj z hzPL (hzb ▸ SimpleGraph.Walk.end_mem_support PR)
          exact Or.inl (hzw ▸ hwD)
    have hR_PR_sup : ∀ z ∈ (R.append PR).support, z ∈ D ∨ z = f c ∨ z = f b := fun z hz => by
      rcases List.mem_append.mp (SimpleGraph.Walk.support_append R PR ▸ hz) with h1 | h2
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h1'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (hR1D z h1')
      · have hzPR : z ∈ PR.support := List.mem_of_mem_tail h2
        rcases hPsup z (hPRsub z hzPR) with hD | hza | hzb
        · exact Or.inl hD
        · have hzw : z = w := hPLPRdj z (hza ▸ SimpleGraph.Walk.start_mem_support PL) hzPR
          exact Or.inl (hzw ▸ hwD)
        · exact Or.inr (Or.inr hzb)
    -- Length check: either `R.length + PL.length >= 4` or `R.length + PR.length >= 4`!
    by_cases hwc : col w = col (f c)
    · have hR2 : 2 ≤ R.length := walk_len_ge_two_of_ne_same_col hbip R (fun h => Finset.disjoint_left.mp hdisjDVC hwD (h ▸ Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)) hwc.symm
      have hPL2 : 2 ≤ PL.length := walk_len_ge_two_of_ne_same_col hbip PL (fun h => Finset.disjoint_left.mp hdisjDVC hwD (h ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)) (hcol_c.symm.trans hwc.symm)
      exact hno_long c a hca (R.append PL.reverse) hR_PL_p hR_PL_sup (by rw [hmax_ca]; simp; omega)
    · have hPL_odd : PL.length % 2 = 1 := by
        have h := (walk_parity hbip PL).not.mp (by rw [← hcol_c]; exact fun h => hwc h.symm)
        omega
      have hPR_odd : PR.length % 2 = 1 := by
        have h := (walk_parity hbip PR).not.mp (by rw [hcol_b, ← hcol_a, ← hcol_c]; exact hwc)
        omega
      by_cases hPL3 : 3 ≤ PL.length
      · exact hno_long c a hca (R.append PL.reverse) hR_PL_p hR_PL_sup (by rw [hmax_ca]; simp; omega)
      · have hPR3 : 3 ≤ PR.length := by omega
        exact hno_long c b hcb (R.append PR) hR_PR_p hR_PR_sup (by rw [hmax_cb]; simp; omega)

/-! ### Part 6: Step 5 (Global Book-of-Stars Classification & Explicit `{2,4,6,8}`-Paths) -/

private theorem lemmaM5_3_main :
    ∀ (a b : ℕ), 5 ≤ a → a ≤ b →
      ∀ G : SimpleGraph (Fin a ⊕ Fin b),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
        (∀ k : ℕ, 5 ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
        (∀ v : Fin a ⊕ Fin b, 3 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
        (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card = 3 * b ∧
        3 * (a - 2) ≤ b ∧
        ∃ (a1 a3 : Fin a) (center : Fin (a - 2) → Fin a) (star : Fin b → Fin (a - 2)),
          a1 ≠ a3 ∧
          Function.Injective center ∧
          (∀ i : Fin (a - 2), center i ≠ a1 ∧ center i ≠ a3) ∧
          (∀ y : Fin b,
            G.Adj (Sum.inl a1) (Sum.inr y) ∧
            G.Adj (Sum.inl a3) (Sum.inr y) ∧
            G.Adj (Sum.inl (center (star y))) (Sum.inr y)) ∧
          (∀ y1 y2 : Fin b, y1 ≠ y2 → star y1 = star y2 →
            ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
              ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j) := by
  intro a b ha hab G hbip0 h2c hno10 hdeg
  let V := Fin a ⊕ Fin b
  let col : V → Bool := Sum.isLeft
  have hbip : ∀ u v : V, G.Adj u v → col u ≠ col v := fun u v huv => by
    rcases hbip0 u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases u <;> cases v <;> simp_all [col]
  have hcard_L : (Finset.univ.filter fun v : V => col v = true).card = a := by
    refine (Finset.card_bij (fun (x : Fin a) _ => (Sum.inl x : V))
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h => Sum.inl.inj h)
      (fun v hv => by
        cases v with
        | inl x => exact ⟨x, Finset.mem_univ _, rfl⟩
        | inr y => simp [col] at hv)).symm.trans (by simp)
  have hcard_R : (Finset.univ.filter fun v : V => col v = false).card = b := by
    refine (Finset.card_bij (fun (y : Fin b) _ => (Sum.inr y : V))
      (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h => Sum.inr.inj h)
      (fun v hv => by
        cases v with
        | inl x => simp [col] at hv
        | inr y => exact ⟨y, Finset.mem_univ _, rfl⟩)).symm.trans (by simp)
  have hside5 : ∀ c : Bool, 5 ≤ (Finset.univ.filter fun v : V => col v = c).card := by
    intro c; cases c
    · rw [hcard_R]; omega
    · rw [hcard_L]; omega
  obtain ⟨f8, hf8inj, hf8step⟩ := exists_C8 G col hbip h2c hno10 hdeg (fun c => Nat.le_of_succ_le (hside5 c))
  obtain ⟨u, v, D1, huv, hcol_uv, hD1ne, huD1, hvD1, hD1conn, hsepD1, hD1no6⟩ :=
    exists_opposite_2cut_comp G col hbip h2c hno10 hdeg hside5 f8 hf8inj hf8step
  -- Apply Sublemma 3.2 to `D1` to get a reference `(u, v)`-path `P_ref` of length 4 internally in `D1`!
  obtain ⟨x1, hx1D1, hx1c, _, hY1ge3, hY1adj⟩ :=
    sublemma_3_2 G col hbip h2c hdeg u v huv hcol_uv D1 hD1ne huD1 hvD1 hD1conn hsepD1 hD1no6
  obtain ⟨ya, hyaY1, yb, hybY1, hyab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) hY1ge3)
  obtain ⟨hyaD1, hyac⟩ := Finset.mem_filter.mp hyaY1
  obtain ⟨hybD1, hybc⟩ := Finset.mem_filter.mp hybY1
  obtain ⟨huya, _, hx1ya, _⟩ := hY1adj ya hyaD1 hyac
  obtain ⟨_, hvyb, hx1yb, _⟩ := hY1adj yb hybD1 hybc
  let P_ref : G.Walk u v :=
    SimpleGraph.Walk.cons huya (SimpleGraph.Walk.cons hx1ya.symm (SimpleGraph.Walk.cons hx1yb (SimpleGraph.Walk.cons hvyb.symm SimpleGraph.Walk.nil)))
  have hPref_p : P_ref.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [P_ref, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨by rintro (h | h | h | h); exact huD1 (h ▸ hyaD1); exact huD1 (h ▸ hx1D1); exact huD1 (h ▸ hybD1); exact huv h,
      by rintro (h | h | h); exact hx1ya.ne.symm h; exact hyab h; exact hvD1 (by rw [← h]; exact hyaD1),
      by rintro (h | h); exact hx1yb.ne h; exact hvD1 (by rw [← h]; exact hx1D1),
      ⟨fun h => hvD1 (by rw [← h]; exact hybD1), not_false⟩⟩
  have hPref_sup : ∀ w ∈ P_ref.support, w ∈ D1 ∨ w = u ∨ w = v := fun w hw => by
    simp only [P_ref, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl hyaD1 | exact Or.inl hx1D1 | exact Or.inl hybD1 | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  -- For EVERY `z ∈ V \ {u, v}`, its component `comp z` in `G - {u, v}` satisfies Sublemma 3.2!
  let OutUV : Finset V := (Finset.univ.erase u).erase v
  let comp : ∀ z : V, z ≠ u → z ≠ v → Finset V := fun z hzu hzv =>
    OutUV.filter fun w => ∃ hw : w ∈ OutUV,
      (G.induce (OutUV : Set V)).Reachable ⟨z, Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ _⟩⟩⟩ ⟨w, hw⟩
  have hcomp_star : ∀ (z : V) (hzu : z ≠ u) (hzv : z ≠ v),
      let D := comp z hzu hzv
      z ∈ D ∧ u ∉ D ∧ v ∉ D ∧
      (∃ x ∈ D, col x = col u ∧ (∀ w ∈ D, col w = col u → w = x) ∧
        3 ≤ (D.filter fun y => col y ≠ col u).card ∧
        (∀ y ∈ D, col y ≠ col u →
          G.Adj u y ∧ G.Adj v y ∧ G.Adj x y ∧ ∀ w : V, G.Adj y w → w = u ∨ w = v ∨ w = x)) := by
    intro z hzu hzv D
    have hzO : z ∈ OutUV := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ _⟩⟩
    have hzD : z ∈ D := Finset.mem_filter.mpr ⟨hzO, hzO, SimpleGraph.Reachable.refl _⟩
    have huD : u ∉ D := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2).1 rfl
    have hvD : v ∉ D := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hDconn : (G.induce (D : Set V)).Connected := by
      haveI : Nonempty {w : V // w ∈ D} := ⟨⟨z, hzD⟩⟩
      have hto : ∀ w : {w' : V // w' ∈ D}, (G.induce (D : Set V)).Reachable ⟨z, hzD⟩ w := by
        intro w
        obtain ⟨_, hwO, ⟨W⟩⟩ := Finset.mem_filter.mp w.2
        have hlift : ∀ {a1 a2 : {w' : V // w' ∈ OutUV}} (P : (G.induce (OutUV : Set V)).Walk a1 a2),
            (G.induce (OutUV : Set V)).Reachable ⟨z, hzO⟩ a1 →
            ∃ (h1 : a1.1 ∈ D) (h2 : a2.1 ∈ D), (G.induce (D : Set V)).Reachable ⟨a1.1, h1⟩ ⟨a2.1, h2⟩ := by
          intro a1 a2 P
          induction P with
          | @nil q => intro hq; exact ⟨Finset.mem_filter.mpr ⟨q.2, q.2, hq⟩, Finset.mem_filter.mpr ⟨q.2, q.2, hq⟩, SimpleGraph.Reachable.refl _⟩
          | @cons p1 p2 _ h12 _ ih =>
            intro hp1
            have hp1D : p1.1 ∈ D := Finset.mem_filter.mpr ⟨p1.2, p1.2, hp1⟩
            obtain ⟨hp2D, hp3D, hr⟩ := ih (hp1.trans (SimpleGraph.Adj.reachable h12))
            have hadj : (G.induce (D : Set V)).Adj ⟨p1.1, hp1D⟩ ⟨p2.1, hp2D⟩ := h12
            exact ⟨hp1D, hp3D, (SimpleGraph.Adj.reachable hadj).trans hr⟩
        obtain ⟨_, _, hr⟩ := hlift W (SimpleGraph.Reachable.refl _)
        exact hr
      exact SimpleGraph.Connected.mk fun a1 a2 => (hto a1).symm.trans (hto a2)
    have hsepD : ∀ w ∈ D, ∀ t : V, G.Adj w t → t ∈ D ∨ t = u ∨ t = v := by
      intro w hwD t hwt
      by_cases htu : t = u; · exact Or.inr (Or.inl htu)
      by_cases htv : t = v; · exact Or.inr (Or.inr htv)
      left
      obtain ⟨_, hwO, hrw⟩ := Finset.mem_filter.mp hwD
      have htO : t ∈ OutUV := Finset.mem_erase.mpr ⟨htv, Finset.mem_erase.mpr ⟨htu, Finset.mem_univ _⟩⟩
      exact Finset.mem_filter.mpr ⟨htO, htO, hrw.trans (SimpleGraph.Adj.reachable (show (G.induce (OutUV : Set V)).Adj ⟨w, hwO⟩ ⟨t, htO⟩ from hwt))⟩
    -- Either `D = D1` (if `z ∈ D1`) or `Disjoint D D1` (if `z ∉ D1`), and in BOTH cases `D` has no 6-path!
    have hno6D : ¬ ∃ P : G.Walk u v, P.IsPath ∧ 6 ≤ P.length ∧ ∀ w ∈ P.support, w ∈ D ∨ w = u ∨ w = v := by
      by_cases hzD1 : z ∈ D1
      · have hDD1 : D ⊆ D1 := fun w hw => by
          obtain ⟨_, _, ⟨W⟩⟩ := Finset.mem_filter.mp hw
          have hstay : ∀ {p1 p2 : {a : V // a ∈ OutUV}} (P' : (G.induce (OutUV : Set V)).Walk p1 p2),
              p1.1 ∈ D1 → p2.1 ∈ D1 := by
            intro p1 p2 P'
            induction P' with
            | nil => exact id
            | @cons a1 a2 _ h12 _ ih =>
              intro ha1; apply ih
              rcases hsepD1 a1.1 ha1 a2.1 h12 with h | h | h
              · exact h
              · exact ((Finset.mem_erase.mp (Finset.mem_erase.mp a2.2).2).1 h).elim
              · exact ((Finset.mem_erase.mp a2.2).1 h).elim
          exact hstay W hzD1
        rintro ⟨P, hPp, hP6, hPsup⟩
        exact hD1no6 ⟨P, hPp, hP6, fun w hw => by rcases hPsup w hw with h | h | h; exact Or.inl (hDD1 h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
      · have hdisj : Disjoint D D1 := by
          rw [Finset.disjoint_left]; intro w hwD hwD1
          obtain ⟨_, _, ⟨W⟩⟩ := Finset.mem_filter.mp hwD
          have hstay : ∀ {p1 p2 : {a : V // a ∈ OutUV}} (P' : (G.induce (OutUV : Set V)).Walk p1 p2),
              p2.1 ∈ D1 → p1.1 ∈ D1 := by
            intro p1 p2 P'
            induction P' with
            | nil => exact id
            | @cons a1 a2 _ h12 _ ih =>
              intro ha3; have ha2 := ih ha3
              rcases hsepD1 a2.1 ha2 a1.1 h12.symm with h | h | h
              · exact h
              · exact ((Finset.mem_erase.mp (Finset.mem_erase.mp a1.2).2).1 h).elim
              · exact ((Finset.mem_erase.mp a1.2).1 h).elim
          exact hzD1 (hstay W hwD1)
        rintro ⟨P, hPp, hP6, hPsup⟩
        have hdj : ∀ w ∈ P.support, w ∈ P_ref.support → w = u ∨ w = v := fun w hwP hwR => by
          rcases hPsup w hwP with hD | h1 | h2
          · rcases hPref_sup w hwR with hD1 | h1' | h2'
            · exact (Finset.disjoint_left.mp hdisj hD hD1).elim
            · exact Or.inl h1'
            · exact Or.inr h2'
          · exact Or.inl h1
          · exact Or.inr h2
        have hPref_len : P_ref.length = 4 := rfl
        obtain ⟨k, hk2, _, hcyc⟩ := cycleGraph_of_two_int_disj_paths hbip huv P P_ref hPp hPref_p hdj (by omega)
        exact hno10 k (by omega) hcyc
    exact ⟨hzD, huD, hvD, sublemma_3_2 G col hbip h2c hdeg u v huv hcol_uv D ⟨z, hzD⟩ huD hvD hDconn hsepD hno6D⟩
  -- Deduce `col u = true` (i.e. `u, v ∈ Left`) by counting!
  let X_rem : Finset V := (Finset.univ.filter fun w : V => col w = col u).erase u |>.erase v
  let Y_all : Finset V := Finset.univ.filter fun w : V => col w ≠ col u
  have hcount : 3 * X_rem.card ≤ Y_all.card := by
    -- For each `x ∈ X_rem`, its neighbors in `Y_all` form a pairwise disjoint family of size `>= 3`!
    let fiber : V → Finset V := fun x => Y_all.filter (G.Adj x)
    have hfib_ge3 : ∀ x ∈ X_rem, 3 ≤ (fiber x).card := by
      intro x hx
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxc : col x = col u := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2
      obtain ⟨hxD, _, _, x', hx'D, hx'c, hx'u, hY3, hYadj⟩ := hcomp_star x hxu hxv
      have hxeq : x = x' := hx'u x hxD hxc
      subst hxeq
      have hsub : (comp x hxu hxv).filter (fun y => col y ≠ col u) ⊆ fiber x := fun y hy => by
        obtain ⟨hyD, hyc⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩, (hYadj y hyD hyc).2.2.1⟩
      exact hY3.trans (Finset.card_le_card hsub)
    have hfib_disj : Set.PairwiseDisjoint (X_rem : Set V) fiber := by
      intro x1 hx1 x2 hx2 h12
      simp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy1 hy2
      have hyc : col y ≠ col u := (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).2
      have hyu : y ≠ u := fun h => hyc (congrArg col h)
      have hyv : y ≠ v := fun h => hyc ((congrArg col h).trans hcol_uv.symm)
      obtain ⟨hyD, _, _, x0, _, _, _, _, hYadj⟩ := hcomp_star y hyu hyv
      have h1 := (hYadj y hyD hyc).2.2.2 x1 (Finset.mem_filter.mp hy1).2.symm
      have h2 := (hYadj y hyD hyc).2.2.2 x2 (Finset.mem_filter.mp hy2).2.symm
      have hx1u : x1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx1).2).1
      have hx1v : x1 ≠ v := (Finset.mem_erase.mp hx1).1
      have hx2u : x2 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx2).2).1
      have hx2v : x2 ≠ v := (Finset.mem_erase.mp hx2).1
      have h1' : x1 = x0 := by rcases h1 with h | h | h; exact (hx1u h).elim; exact (hx1v h).elim; exact h
      have h2' : x2 = x0 := by rcases h2 with h | h | h; exact (hx2u h).elim; exact (hx2v h).elim; exact h
      exact h12 (h1'.trans h2'.symm)
    have hbiU : X_rem.biUnion fiber ⊆ Y_all := by
      intro y hy; obtain ⟨_, _, hyf⟩ := Finset.mem_biUnion.mp hy; exact (Finset.mem_filter.mp hyf).1
    calc 3 * X_rem.card = ∑ _ ∈ X_rem, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ X_rem, (fiber x).card := Finset.sum_le_sum hfib_ge3
      _ = (X_rem.biUnion fiber).card := (Finset.card_biUnion hfib_disj).symm
      _ ≤ Y_all.card := Finset.card_le_card hbiU
  have hcol_u_true : col u = true := by
    by_contra hfalse
    have hcu : col u = false := by cases h : col u <;> simp_all
    have hX_card : X_rem.card = b - 2 := by
      have huX : u ∈ Finset.univ.filter (fun w : V => col w = col u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hvX : v ∈ (Finset.univ.filter (fun w : V => col w = col u)).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_uv.symm⟩⟩
      change (((Finset.univ.filter fun w : V => col w = col u).erase u).erase v).card = b - 2
      rw [Finset.card_erase_of_mem hvX, Finset.card_erase_of_mem huX, hcu, hcard_R]
      omega
    have hY_card : Y_all.card = a := by
      have heq : Y_all = Finset.univ.filter (fun w : V => col w = true) := by
        ext w; simp only [Y_all, Finset.mem_filter, Finset.mem_univ, true_and, hcu]
        cases col w <;> simp
      rw [heq, hcard_L]
    omega
  -- Unpack `u = Sum.inl a1`, `v = Sum.inl a3`!
  cases hu_eq : u with
  | inr _ => simp [col, hu_eq] at hcol_u_true
  | inl a1 =>
    cases hv_eq : v with
    | inr _ =>
      have : col v = true := hcol_uv.symm.trans hcol_u_true
      simp [col, hv_eq] at this
    | inl a3 =>
      have ha13 : a1 ≠ a3 := fun h => huv (by rw [hu_eq, hv_eq, h])
      have h3a2_le_b : 3 * (a - 2) ≤ b := by
        have hX_card : X_rem.card = a - 2 := by
          have huX : u ∈ Finset.univ.filter (fun w : V => col w = col u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hvX : v ∈ (Finset.univ.filter (fun w : V => col w = col u)).erase u :=
            Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_uv.symm⟩⟩
          change (((Finset.univ.filter fun w : V => col w = col u).erase u).erase v).card = a - 2
          rw [Finset.card_erase_of_mem hvX, Finset.card_erase_of_mem huX, hcol_u_true, hcard_L]
          omega
        have hY_card : Y_all.card = b := by
          have heq : Y_all = Finset.univ.filter (fun w : V => col w = false) := by
            ext w; simp only [Y_all, Finset.mem_filter, Finset.mem_univ, true_and, hcol_u_true]
            cases col w <;> simp
          rw [heq, hcard_R]
        omega
      -- Every `y : Fin b` has exact neighbors `{a1, a3, x_y}` with `x_y ∉ {a1, a3}`!
      have hy_struct : ∀ y : Fin b, ∃ x : Fin a, x ≠ a1 ∧ x ≠ a3 ∧
          G.Adj (Sum.inl a1) (Sum.inr y) ∧ G.Adj (Sum.inl a3) (Sum.inr y) ∧ G.Adj (Sum.inl x) (Sum.inr y) ∧
          (∀ x' : Fin a, G.Adj (Sum.inl x') (Sum.inr y) → x' = a1 ∨ x' = a3 ∨ x' = x) := by
        intro y
        have hyu : (Sum.inr y : V) ≠ u := by rw [hu_eq]; simp
        have hyv : (Sum.inr y : V) ≠ v := by rw [hv_eq]; simp
        obtain ⟨hyD, huD, hvD, xv, hxvD, hxvc, _, _, hYadj⟩ := hcomp_star (Sum.inr y) hyu hyv
        have hyc : col (Sum.inr y) ≠ col u := by rw [hcol_u_true]; simp [col]
        cases hxv_eq : xv with
        | inr _ =>
          have : col xv = true := hxvc.trans hcol_u_true
          simp [col, hxv_eq] at this
        | inl x =>
          obtain ⟨hadj1, hadj3, hadjx, hall⟩ := hYadj (Sum.inr y) hyD hyc
          rw [hu_eq] at hadj1; rw [hv_eq] at hadj3; rw [hxv_eq] at hadjx
          refine ⟨x, fun h => huD (by rw [hu_eq, ← h, ← hxv_eq]; exact hxvD),
            fun h => hvD (by rw [hv_eq, ← h, ← hxv_eq]; exact hxvD),
            hadj1, hadj3, hadjx, fun x' hx' => ?_⟩
          have := hall (Sum.inl x') hx'.symm
          rw [hu_eq, hv_eq, hxv_eq] at this
          rcases this with h | h | h
          · exact Or.inl (Sum.inl.inj h)
          · exact Or.inr (Or.inl (Sum.inl.inj h))
          · exact Or.inr (Or.inr (Sum.inl.inj h))
      -- Count edges: every `y : Fin b` has exactly 3 neighbors in `Fin a`, so `e(G) = 3 * b`!
      have hedges : (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card = 3 * b := by
        have hsum3 : ∀ y : Fin b, (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card = 3 := by
          intro y
          obtain ⟨x, hx1, hx3, h1, h3, hx, hall⟩ := hy_struct y
          have heq : (Finset.univ.filter fun x' : Fin a => G.Adj (Sum.inl x') (Sum.inr y)) = {a1, a3, x} := by
            ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨hall x', fun h => by rcases h with rfl | rfl | rfl <;> assumption⟩
          rw [heq, Finset.card_insert_of_notMem (by simp [ha13, hx1.symm]), Finset.card_pair hx3.symm]
        have hbij : (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
            (Finset.univ.biUnion fun y : Fin b => (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).image fun x => (x, y)).card := by
          congr 1; ext ⟨x, y⟩; simp
        rw [hbij, Finset.card_biUnion]
        · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hsum3]
          simp [Nat.mul_comm]
        · intro y1 _ y2 _ h12; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
          exact h12 (Prod.mk.inj hEq).2.symm
      -- Build `center : Fin (a - 2) -> Fin a` and `star : Fin b -> Fin (a - 2)`!
      let RemA : Finset (Fin a) := (Finset.univ.erase a1).erase a3
      have hRemA_card : RemA.card = a - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha13.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let eRem : {x : Fin a // x ∈ RemA} ≃ Fin (a - 2) :=
        (Fintype.equivFin {x : Fin a // x ∈ RemA}).trans (finCongr (by rw [Fintype.card_coe, hRemA_card]))
      let center : Fin (a - 2) → Fin a := fun i => (eRem.symm i).1
      have hcenter_inj : Function.Injective center := fun i j h => eRem.symm.injective (Subtype.ext h)
      have hcenter_ne : ∀ i : Fin (a - 2), center i ≠ a1 ∧ center i ≠ a3 := fun i => by
        have hmem := (eRem.symm i).2
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1, (Finset.mem_erase.mp hmem).1⟩
      let star : Fin b → Fin (a - 2) := fun y =>
        let x := Classical.choose (hy_struct y)
        let hx := Classical.choose_spec (hy_struct y)
        eRem ⟨x, Finset.mem_erase.mpr ⟨hx.2.1, Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ _⟩⟩⟩
      have hstar_adj : ∀ y : Fin b,
          G.Adj (Sum.inl a1) (Sum.inr y) ∧ G.Adj (Sum.inl a3) (Sum.inr y) ∧
          G.Adj (Sum.inl (center (star y))) (Sum.inr y) := fun y => by
        have hx := Classical.choose_spec (hy_struct y)
        have hcs : center (star y) = Classical.choose (hy_struct y) := by
          dsimp only [center, star]
          rw [Equiv.symm_apply_apply]
        rw [hcs]
        exact ⟨hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
      -- Every star `i : Fin (a - 2)` has `>= 3` leaves in `Fin b`!
      have hstar_ge3 : ∀ i : Fin (a - 2), 3 ≤ (Finset.univ.filter fun y : Fin b => star y = i).card := by
        intro i
        have hci := hcenter_ne i
        have hcu' : (Sum.inl (center i) : V) ≠ u := by rw [hu_eq]; exact fun h => hci.1 (Sum.inl.inj h)
        have hcv' : (Sum.inl (center i) : V) ≠ v := by rw [hv_eq]; exact fun h => hci.2 (Sum.inl.inj h)
        obtain ⟨hxD, _, _, x', hx'D, hx'c, hx'u, hY3, hYadj⟩ := hcomp_star (Sum.inl (center i)) hcu' hcv'
        have hxeq : (Sum.inl (center i) : V) = x' := hx'u _ hxD (by rw [hcol_u_true]; rfl)
        subst hxeq
        have hsub : (comp (Sum.inl (center i)) hcu' hcv').filter (fun w => col w ≠ col u) ⊆
            (Finset.univ.filter fun y : Fin b => star y = i).image Sum.inr := by
          intro w hw
          obtain ⟨hwD, hwc⟩ := Finset.mem_filter.mp hw
          cases w with
          | inl _ => exfalso; rw [hcol_u_true] at hwc; exact hwc rfl
          | inr y =>
            have hadj_ci : G.Adj (Sum.inl (center i)) (Sum.inr y) := (hYadj (Sum.inr y) hwD hwc).2.2.1
            have hst_eq : star y = i := by
              have hx := Classical.choose_spec (hy_struct y)
              have hci_mem := hx.2.2.2.2.2 (center i) hadj_ci
              have hci_eq : center i = Classical.choose (hy_struct y) := by
                rcases hci_mem with h | h | h
                · exact (hci.1 h).elim
                · exact (hci.2 h).elim
                · exact h
              apply hcenter_inj
              have hcs : center (star y) = Classical.choose (hy_struct y) := by simp only [center, star, Equiv.symm_apply_apply]
              exact hcs.trans hci_eq.symm
            exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst_eq⟩, rfl⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Sum.inr_injective] at hle
        omega
      refine ⟨hedges, h3a2_le_b, a1, a3, center, star, ha13, hcenter_inj, hcenter_ne, hstar_adj, ?_⟩
      -- Explicit `{2, 4, 6, 8}`-paths between any distinct `y1, y2` in the same star `i`!
      intro y1 y2 hy12 hst12 j hj1 hj4
      let i := star y1
      have hst2 : star y2 = i := hst12.symm
      -- Pick `y3 ∈ star_i \ {y1, y2}`!
      have hy3_ex : ∃ y3 : Fin b, star y3 = i ∧ y3 ≠ y1 ∧ y3 ≠ y2 := by
        by_contra hno'; push Not at hno'
        have hsub : Finset.univ.filter (fun y : Fin b => star y = i) ⊆ {y1, y2} := fun y hy => by
          have hsi := (Finset.mem_filter.mp hy).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : y = y1; · exact Or.inl h1
          · exact Or.inr (hno' y hsi h1)
        have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
        have := hstar_ge3 i; omega
      obtain ⟨y3, hst3, hy31, hy32⟩ := hy3_ex
      -- Pick `k ≠ i` in `Fin (a - 2)` (exists since `a - 2 >= 3`), and distinct `y4, y5` in `star_k`!
      have hk_ex : ∃ k : Fin (a - 2), k ≠ i := by
        by_cases hi0 : i.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = i.val := congrArg Fin.val h; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = i.val := congrArg Fin.val h; omega⟩
      obtain ⟨k, hki⟩ := hk_ex
      obtain ⟨y4, hy4m, y5, hy5m, hy45⟩ := Finset.one_lt_card.mp (by have := hstar_ge3 k; omega : 1 < (Finset.univ.filter fun y : Fin b => star y = k).card)
      have hst4 : star y4 = k := (Finset.mem_filter.mp hy4m).2
      have hst5 : star y5 = k := (Finset.mem_filter.mp hy5m).2
      have hci_a1 : center i ≠ a1 := (hcenter_ne i).1
      have hci_a3 : center i ≠ a3 := (hcenter_ne i).2
      have hck_a1 : center k ≠ a1 := (hcenter_ne k).1
      have hck_a3 : center k ≠ a3 := (hcenter_ne k).2
      have hcik : center i ≠ center k := fun h => hki (hcenter_inj h).symm
      have hy4_ne1 : y4 ≠ y1 := fun h => hki (by rw [← hst4, h])
      have hy4_ne2 : y4 ≠ y2 := fun h => hki (by rw [← hst4, h, hst2])
      have hy4_ne3 : y4 ≠ y3 := fun h => hki (by rw [← hst4, h, hst3])
      have hy5_ne1 : y5 ≠ y1 := fun h => hki (by rw [← hst5, h])
      have hy5_ne2 : y5 ≠ y2 := fun h => hki (by rw [← hst5, h, hst2])
      have hy5_ne3 : y5 ≠ y3 := fun h => hki (by rw [← hst5, h, hst3])
      have ha1_y1 : G.Adj (Sum.inl a1) (Sum.inr y1) := (hstar_adj y1).1
      have ha1_y2 : G.Adj (Sum.inl a1) (Sum.inr y2) := (hstar_adj y2).1
      have ha1_y3 : G.Adj (Sum.inl a1) (Sum.inr y3) := (hstar_adj y3).1
      have ha1_y4 : G.Adj (Sum.inl a1) (Sum.inr y4) := (hstar_adj y4).1
      have ha3_y2 : G.Adj (Sum.inl a3) (Sum.inr y2) := (hstar_adj y2).2.1
      have ha3_y5 : G.Adj (Sum.inl a3) (Sum.inr y5) := (hstar_adj y5).2.1
      have hci_y1 : G.Adj (Sum.inl (center i)) (Sum.inr y1) := (hstar_adj y1).2.2
      have hci_y2 : G.Adj (Sum.inl (center i)) (Sum.inr y2) := hst2 ▸ (hstar_adj y2).2.2
      have hci_y3 : G.Adj (Sum.inl (center i)) (Sum.inr y3) := hst3 ▸ (hstar_adj y3).2.2
      have hck_y4 : G.Adj (Sum.inl (center k)) (Sum.inr y4) := hst4 ▸ (hstar_adj y4).2.2
      have hck_y5 : G.Adj (Sum.inl (center k)) (Sum.inr y5) := hst5 ▸ (hstar_adj y5).2.2
      have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl
      · -- Length 2: `y1 - center i - y2`
        let P : G.Walk (Sum.inr y1) (Sum.inr y2) :=
          SimpleGraph.Walk.cons hci_y1.symm (SimpleGraph.Walk.cons hci_y2 SimpleGraph.Walk.nil)
        refine ⟨P, ?_, rfl⟩
        rw [SimpleGraph.Walk.isPath_def]
        simp [P, hy12]
      · -- Length 4: `y1 - center i - y3 - a1 - y2`
        let P : G.Walk (Sum.inr y1) (Sum.inr y2) :=
          SimpleGraph.Walk.cons hci_y1.symm (SimpleGraph.Walk.cons hci_y3
            (SimpleGraph.Walk.cons ha1_y3.symm (SimpleGraph.Walk.cons ha1_y2 SimpleGraph.Walk.nil)))
        refine ⟨P, ?_, rfl⟩
        rw [SimpleGraph.Walk.isPath_def]
        simp [P, hy12, hy31.symm, hy32, hci_a1]
      · -- Length 6: `y1 - a1 - y4 - center k - y5 - a3 - y2`
        let P : G.Walk (Sum.inr y1) (Sum.inr y2) :=
          SimpleGraph.Walk.cons ha1_y1.symm (SimpleGraph.Walk.cons ha1_y4
            (SimpleGraph.Walk.cons hck_y4.symm (SimpleGraph.Walk.cons hck_y5
              (SimpleGraph.Walk.cons ha3_y5.symm (SimpleGraph.Walk.cons ha3_y2 SimpleGraph.Walk.nil)))))
        refine ⟨P, ?_, rfl⟩
        rw [SimpleGraph.Walk.isPath_def]
        simp [P, hy12, hy4_ne1.symm, hy5_ne1.symm, hy45, hy4_ne2, hy5_ne2, ha13, hck_a1.symm, hck_a3]
      · -- Length 8: `y1 - center i - y3 - a1 - y4 - center k - y5 - a3 - y2`
        let P : G.Walk (Sum.inr y1) (Sum.inr y2) :=
          SimpleGraph.Walk.cons hci_y1.symm (SimpleGraph.Walk.cons hci_y3
            (SimpleGraph.Walk.cons ha1_y3.symm (SimpleGraph.Walk.cons ha1_y4
              (SimpleGraph.Walk.cons hck_y4.symm (SimpleGraph.Walk.cons hck_y5
                (SimpleGraph.Walk.cons ha3_y5.symm (SimpleGraph.Walk.cons ha3_y2 SimpleGraph.Walk.nil)))))))
        refine ⟨P, ?_, rfl⟩
        rw [SimpleGraph.Walk.isPath_def]
        simp [P, hy12, hy31.symm, hy32, hy4_ne1.symm, hy5_ne1.symm, hy4_ne3.symm, hy5_ne3.symm,
          hy45, hy4_ne2, hy5_ne2, hci_a1, hci_a3, hcik, ha13, hck_a1.symm, hck_a3]

end Erdos556M5Book

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 :=
  Erdos556M5Book.lemmaM5_3_main
