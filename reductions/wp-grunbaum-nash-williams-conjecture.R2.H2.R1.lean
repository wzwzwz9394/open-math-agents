import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

-- === MOD 26: GNW.PlanarOzekiParallel ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} {P : PGraph V}
namespace OzStep1
variable (X : P.OzStep1)
lemma T_mem_R {z : V} (hz : z ∈ X.T) : z ∈ X.R :=
  Finset.mem_union_right _ (List.mem_toFinset.2 hz)
lemma T_not_mem_S {z : V} (hz : z ∈ X.T) : z ∉ X.S := X.not_mem_S_of_mem_K (X.hTK z hz)
lemma c_mem_S {t : ℕ} (ht : t ≤ X.j) : P.faceSeq X.u0 X.v0 t ∈ X.S :=
  P.mem_outerSeg.2 ⟨t, ht, rfl⟩
lemma c_mem_R {t : ℕ} (ht : t ≤ X.j) : P.faceSeq X.u0 X.v0 t ∈ X.R :=
  Finset.mem_union_left _ (X.c_mem_S ht)
lemma reach_u2 {A : Set V} (hA : ∀ x ∈ X.T, x ∈ A) {z : V} (hz : z ∈ X.T) :
    P.ReachIn A z (P.faceSeq X.u0 X.v0 (X.j + 1)) := by
  obtain ⟨T', hT'⟩ := List.head?_eq_some_iff.1 X.hT.2.1
  have hch : (P.faceSeq X.u0 X.v0 (X.j + 1) :: T').IsChain P.adj := by
    rw [← hT']; exact X.hT.1.2.1
  have hzT : z ∈ P.faceSeq X.u0 X.v0 (X.j + 1) :: T' := by rw [← hT']; exact hz
  exact P.reachIn_symm (P.reachIn_of_mem_isChain T' _ hch
    (fun x hx => hA x (by rw [hT']; exact hx)) z hzT)
lemma reach_u2_of_att {A : Set V} (hA : ∀ x ∈ X.T, x ∈ A) {r : V}
    (hT : ∃ z ∈ X.T, z ∈ P.att X.R r) (hcomp : ∀ d ∈ P.comp X.R r, d ∈ A) :
    ∃ d ∈ P.comp X.R r, P.ReachIn A d (P.faceSeq X.u0 X.v0 (X.j + 1)) := by
  obtain ⟨z, hzT, hz⟩ := hT
  obtain ⟨-, d, hd, hdz⟩ := P.mem_att.1 hz
  exact ⟨d, hd, Relation.ReflTransGen.head ⟨hdz, hcomp d hd, hA z hzT⟩ (X.reach_u2 hA hzT)⟩
theorem parallel_T {u w : V} (hw : w ∉ P.comp X.R u) {a b : ℕ} (hab : a < b) (hbj : b ≤ X.j)
    (hua : P.faceSeq X.u0 X.v0 a ∈ P.att X.R u) (hub : P.faceSeq X.u0 X.v0 b ∈ P.att X.R u)
    (hwa : P.faceSeq X.u0 X.v0 a ∈ P.att X.R w) (hwb : P.faceSeq X.u0 X.v0 b ∈ P.att X.R w)
    (huT : ∃ z ∈ X.T, z ∈ P.att X.R u) (hwT : ∃ z ∈ X.T, z ∈ P.att X.R w) : False := by
  have hd := P.comp_disjoint_of_not_mem hw
  have hjn := X.hjn
  have harc : ∀ t, a ≤ t → t ≤ b → P.faceSeq X.u0 X.v0 t ∈ X.R := fun t _ ht =>
    X.c_mem_R (by omega)
  have hTA : ∀ {r' : V}, ∀ x ∈ X.T, x ∈ {z | z ∉ P.comp X.R r' ∧
      ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq X.u0 X.v0 t} := by
    intro r' x hx
    refine ⟨P.not_mem_comp_of_mem (X.T_mem_R hx), fun t _ ht e => X.T_not_mem_S hx ?_⟩
    rw [e]; exact X.c_mem_S (by omega)
  have hcA : ∀ {r r' : V}, Disjoint (P.comp X.R r) (P.comp X.R r') → ∀ d ∈ P.comp X.R r,
      d ∈ {z | z ∉ P.comp X.R r' ∧ ∀ t, a ≤ t → t ≤ b → z ≠ P.faceSeq X.u0 X.v0 t} := by
    intro r r' hdr d hd'
    refine ⟨fun h => Finset.disjoint_left.1 hdr hd' h, fun t h1 h2 e => ?_⟩
    exact P.not_mem_of_mem_comp hd' (by rw [e]; exact harc t h1 h2)
  obtain ⟨du, hdu, hq1⟩ := X.reach_u2_of_att hTA huT (hcA hd)
  obtain ⟨dw, hdw, hq2⟩ := X.reach_u2_of_att hTA hwT (hcA hd.symm)
  exact P.faceCycle_parallel_bridges X.hC X.R hw hab (by omega) harc hua hub hwa hwb hdu hdw
    hq1 hq2
theorem inside_no_T {u w : V} (hw : w ∉ P.comp X.R u) {a m b : ℕ} (ham : a < m) (hmb : m < b)
    (hbj : b ≤ X.j) (hua : P.faceSeq X.u0 X.v0 a ∈ P.comp X.R u ∪ P.att X.R u)
    (hub : P.faceSeq X.u0 X.v0 b ∈ P.comp X.R u ∪ P.att X.R u)
    (hwm : P.faceSeq X.u0 X.v0 m ∈ P.comp X.R w ∪ P.att X.R w)
    (hwT : ∃ z ∈ X.T, z ∈ P.att X.R w) : False := by
  have hd := P.comp_disjoint_of_not_mem hw
  have hjn := X.hjn
  have hinj := X.hC.2.2.2
  set B : Set V := {z | z ∉ P.comp X.R u ∧ z ≠ P.faceSeq X.u0 X.v0 a ∧
    z ≠ P.faceSeq X.u0 X.v0 b} with hBdef
  have hRB : ∀ z ∈ X.R, z ∉ P.comp X.R u := fun z hz => P.not_mem_comp_of_mem hz
  have hTB : ∀ x ∈ X.T, x ∈ B := by
    intro x hx
    refine ⟨hRB x (X.T_mem_R hx), fun e => X.T_not_mem_S hx ?_, fun e => X.T_not_mem_S hx ?_⟩
    · rw [e]; exact X.c_mem_S (by omega)
    · rw [e]; exact X.c_mem_S (by omega)
  have hwB : ∀ d ∈ P.comp X.R w, d ∈ B := by
    intro d hd'
    refine ⟨fun h => Finset.disjoint_left.1 hd h hd', fun e => ?_, fun e => ?_⟩
    · exact P.not_mem_of_mem_comp hd' (by rw [e]; exact X.c_mem_R (by omega))
    · exact P.not_mem_of_mem_comp hd' (by rw [e]; exact X.c_mem_R (by omega))
  have hmB : P.faceSeq X.u0 X.v0 m ∈ B := by
    refine ⟨hRB _ (X.c_mem_R (by omega)), fun e => ?_, fun e => ?_⟩
    · have := hinj m a (by omega) (by omega) e; omega
    · have := hinj m b (by omega) (by omega) e; omega
  obtain ⟨d, hd', hdu2⟩ := X.reach_u2_of_att hTB hwT hwB
  obtain ⟨x', hx', hxm⟩ := P.exists_adj_of_mem_comp_union_att hwm
  have h1 : P.ReachIn B (P.faceSeq X.u0 X.v0 m) x' := by
    rcases hxm with rfl | h
    · exact P.reachIn_refl B _
    · exact P.reachIn_of_adj (P.adj_symm h) hmB (hwB x' hx')
  have h2 : P.ReachIn B x' d := P.reachIn_mono (fun z hz => hwB z hz) (P.reachIn_of_mem_comp hx' hd')
  obtain ⟨q, hq, hqB⟩ := P.exists_isPathFT_of_reachIn
    (P.reachIn_trans (P.reachIn_trans h1 h2) hdu2) (P.mem_verts_of_mem_comp_union_att hwm) hmB
  exact P.faceCycle_bridge_enclosed X.hC X.R ham hmb (by omega) (o := X.j + 1)
    (Or.inr ⟨by omega, hjn⟩) hua hub hq (fun z hz => (hqB z hz).1) (fun h => (hqB _ h).2.1 rfl)
    (fun h => (hqB _ h).2.2 rfl)
end OzStep1
end PGraph
end GNW
end

-- === MOD 27: GNW.PlanarOzekiFin ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} {P : PGraph V}
namespace OzStep1
variable (X : P.OzStep1)
section Rot
variable {ty : ℕ} (hty : X.j + 1 < ty ∧ ty < X.n) (hyc : P.faceSeq X.u0 X.v0 ty = X.y)
include hty in
lemma rot_c (t : ℕ) :
    P.faceSeq (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) t =
      P.faceSeq X.u0 X.v0 (ty + t) := tyf_faceSeq_shift ty t
include hty in
lemma rot_seg :
    (P.segList (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) (X.n - ty)
      (X.n - ty + X.j)).toFinset = P.outerSeg X.u0 X.v0 X.j := by
  ext z
  rw [List.mem_toFinset, P.mem_segList, P.mem_outerSeg]
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    refine ⟨t - (X.n - ty), by omega, ?_⟩
    rw [X.rot_c hty t, show ty + t = (t - (X.n - ty)) + X.n by omega, X.hC.seq_add_n]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + (X.n - ty), by omega, by omega, ?_⟩
    rw [X.rot_c hty, show ty + (s + (X.n - ty)) = s + X.n by omega, X.hC.seq_add_n]
include hty hyc in
lemma rot_hT : P.IsPathFT X.T.reverse
    (P.faceSeq (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) 0)
    (P.faceSeq (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) (X.n - ty + X.j + 1)) := by
  have h := X.hT.reverse
  rw [X.rot_c hty 0, X.rot_c hty (X.n - ty + X.j + 1),
    show ty + (X.n - ty + X.j + 1) = (X.j + 1) + X.n by omega, X.hC.seq_add_n, Nat.add_zero, hyc]
  exact h
include hty in
lemma rot_onFace (t : ℕ) :
    P.OnFace X.u0 X.v0 (P.faceSeq (P.faceSeq X.u0 X.v0 ty) (P.faceSeq X.u0 X.v0 (ty + 1)) t) :=
  ⟨ty + t, (X.rot_c hty t).symm⟩
public noncomputable def toTY : P.TYSet where
  u0 := P.faceSeq X.u0 X.v0 ty
  v0 := P.faceSeq X.u0 X.v0 (ty + 1)
  n := X.n
  i := X.n - ty
  j := X.n - ty + X.j
  T := X.T.reverse
  hC := X.hC.shift ty
  hi := by omega
  hij := by omega
  hjn := by omega
  hT := X.rot_hT hty hyc
  hTS := by
    intro z hz
    rw [X.rot_seg hty]
    exact P.not_mem_of_mem_comp (X.hTK z (List.mem_reverse.1 hz))
  hT1 := by
    rw [X.rot_seg hty, List.toFinset_reverse]
    exact X.hT1
  hT2 := by
    rw [X.rot_seg hty, List.toFinset_reverse]
    rintro w hw ⟨z, hz, hcase⟩
    apply X.hT2 w hw
    rcases hcase with ⟨s, hs, hzs⟩ | ⟨t, -, -, rfl⟩
    · refine Or.inl ⟨s, hs, P.mem_att.2 ⟨Finset.mem_union_left _ hs, z, hz, hzs⟩⟩
    · exact Or.inr ⟨_, hz, X.rot_onFace hty t⟩
  Ex := {z | ∃ t, ty < t ∧ t < X.n ∧ P.faceSeq X.u0 X.v0 t = z}
end Rot
end OzStep1
namespace TYSet
variable (X : P.TYSet)
lemma ozf_run_left {w : V} {t' : ℕ} (ht0 : 0 < t') (hti : t' < X.i)
    (hc : X.c t' ∈ P.comp X.R w) :
    ∃ t1, 1 ≤ t1 ∧ t1 ≤ t' ∧ (∀ t, t1 ≤ t → t ≤ t' → X.c t ∈ P.comp X.R w) ∧
      X.c (t1 - 1) ∈ X.TAtt w := by
  have hex : ∃ a, ∀ t, a ≤ t → t ≤ t' → X.c t ∈ P.comp X.R w :=
    ⟨t', fun t h1 h2 => by rw [show t = t' by omega]; exact hc⟩
  have h1 := Nat.find_spec hex
  have ht1 : Nat.find hex ≤ t' :=
    Nat.find_min' hex (fun t h1 h2 => by rw [show t = t' by omega]; exact hc)
  have hc0 : X.c 0 ∉ P.comp X.R w := X.T_not_comp X.hT.first_mem
  have ht1pos : 1 ≤ Nat.find hex := by
    by_contra h
    exact hc0 (h1 0 (by omega) (by omega))
  have hprev : X.c (Nat.find hex - 1) ∉ P.comp X.R w := by
    intro hin
    refine Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) (fun t ha hb => ?_)
    rcases Nat.eq_or_lt_of_le ha with h | h
    · rw [← h]; exact hin
    · exact h1 t (by omega) hb
  have hadj : P.adj (X.c (Nat.find hex)) (X.c (Nat.find hex - 1)) := by
    have := X.c_adj (Nat.find hex - 1)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact P.adj_symm this
  have hatt : X.c (Nat.find hex - 1) ∈ P.att X.R w := by
    rcases P.mem_comp_or_att_of_adj (h1 _ le_rfl ht1) hadj with h | h
    · exact absurd h hprev
    · exact h
  have hnS : X.c (Nat.find hex - 1) ∉ X.S := by
    intro hS
    obtain ⟨s, hs1, hs2, hs⟩ := X.mem_S.1 hS
    have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) hs
    omega
  exact ⟨Nat.find hex, ht1pos, ht1, h1, X.mem_TAtt.2 ⟨hatt, hnS⟩⟩
lemma ozf_run_right {w : V} {t' : ℕ} (hti : t' < X.i) (hc : X.c t' ∈ P.comp X.R w) :
    ∃ t2, t' ≤ t2 ∧ t2 < X.i ∧ (∀ t, t' ≤ t → t ≤ t2 → X.c t ∈ P.comp X.R w) ∧
      X.c (t2 + 1) ∈ P.att X.R w := by
  have hiS : X.c X.i ∉ P.comp X.R w := X.S_not_comp (X.c_mem_S le_rfl X.hij)
  have hex : ∃ d, X.c (t' + d + 1) ∉ P.comp X.R w :=
    ⟨X.i - t' - 1, by rw [show t' + (X.i - t' - 1) + 1 = X.i by omega]; exact hiS⟩
  have hd := Nat.find_spec hex
  have hall : ∀ e, e ≤ Nat.find hex → X.c (t' + e) ∈ P.comp X.R w := by
    intro e he
    induction e with
    | zero => simpa using hc
    | succ e ih =>
      have := Nat.find_min hex (show e < Nat.find hex by omega)
      rw [not_not] at this
      rw [show t' + (e + 1) = t' + e + 1 by omega]; exact this
  have hlt : t' + Nat.find hex < X.i := by
    by_contra h
    exact hiS (by
      have := hall (X.i - t') (by omega)
      rwa [show t' + (X.i - t') = X.i by omega] at this)
  have hadj : P.adj (X.c (t' + Nat.find hex)) (X.c (t' + Nat.find hex + 1)) := X.c_adj _
  have hatt : X.c (t' + Nat.find hex + 1) ∈ P.att X.R w := by
    rcases P.mem_comp_or_att_of_adj (hall _ le_rfl) hadj with h | h
    · exact absurd h hd
    · exact h
  refine ⟨t' + Nat.find hex, by omega, hlt, fun t h1 h2 => ?_, hatt⟩
  have := hall (t - t') (by omega)
  rwa [show t' + (t - t') = t by omega] at this
theorem ozf_special_grp
    (hEx : ∀ z, z ∈ X.Ex ↔ ∃ t, 0 < t ∧ t < X.i ∧ X.c t = z)
    (hC3 : ∀ w ∈ P.verts \ X.R, (X.SAtt w).Nonempty → ∀ t, 0 < t → t < X.i →
      X.c t ∈ P.comp X.R w → (X.TAtt w).card ≤ 1)
    {m : ℕ} (hm : X.IsCut m) (him : X.i < m) (hg : (X.grp m).Nonempty)
    (hIIa : TYIIaProp (X.J (X.nxt m) m))
    (hfar : ∃ z ∈ X.Wg (X.nxt m) m, z ∈ X.Ex ∧ z ∉ X.U (X.nxt m) m) :
    ∃ l, X.GrpPathSpec (X.nxt m) m l := by
  have hga := X.mem_grp.1 (X.nxt_mem_grp hg)
  have hmj := hm.2.1
  have hjn := X.j_lt_n
  obtain ⟨zf, hzW, hzEx, hzU⟩ := hfar
  obtain ⟨t0, ht0, ht0i, rfl⟩ := (hEx zf).1 hzEx
  have hGof : ∀ t, t < X.i → X.c t ∈ X.Wg (X.nxt m) m → X.c t ∉ X.U (X.nxt m) m →
      X.c t ∈ X.GComp (X.nxt m) m := by
    intro t hti hW hU
    rcases X.mem_Wg.1 hW with h | h | h
    · exfalso
      obtain ⟨s, h1, h2, hs⟩ := X.mem_arc.1 h
      have := X.c_inj (by omega) (by omega) hs
      omega
    · exact h
    · exact absurd h hU
  have hG := hGof t0 ht0i hzW hzU
  obtain ⟨hwR, hSsub, hSne, -, -⟩ := X.mem_GComp.1 hG
  have hcw : X.c t0 ∈ P.comp X.R (X.c t0) := P.mem_comp_self hwR
  have hcard := hC3 _ hwR hSne t0 ht0 ht0i hcw
  obtain ⟨t1, ht1, ht1t, hrun1, hz⟩ := X.ozf_run_left ht0 ht0i hcw
  obtain ⟨t2, ht2t, ht2i, hrun2, hatt2⟩ := X.ozf_run_right ht0i hcw
  have hTw : ∀ p ∈ X.TAtt (X.c t0), p = X.c (t1 - 1) := fun p hp =>
    Finset.card_le_one.1 hcard p hp _ hz
  have ht2 : t2 + 1 = X.i := by
    by_contra hne
    have hnS : X.c (t2 + 1) ∉ X.S := by
      intro hS
      obtain ⟨s, hs1, hs2, hs⟩ := X.mem_S.1 hS
      have := X.c_inj (by omega) (by omega) hs
      omega
    have h1 := hTw _ (X.mem_TAtt.2 ⟨hatt2, hnS⟩)
    have := X.c_inj (by omega) (by omega) h1
    omega
  have hai : X.nxt m = X.i := by
    have hiS : X.i ∈ X.SAtt (X.c t0) :=
      X.mem_SAtt.2 ⟨le_rfl, X.hij, by rw [← ht2]; exact hatt2⟩
    have := hSsub hiS
    rw [Finset.mem_Icc] at this
    omega
  have hzU' : X.c (t1 - 1) ∈ X.U (X.nxt m) m := X.mem_U.2 ⟨_, hG, hz⟩
  have hUeq : X.U (X.nxt m) m = {X.c (t1 - 1)} := by
    ext p
    rw [Finset.mem_singleton]
    constructor
    · intro hp
      obtain ⟨w', hw', hp'⟩ := X.mem_U.1 hp
      rcases X.TAtt_eq_or_comp_eq hg hG hw' hz hp' with h | h
      · exact h.symm
      · have e : X.TAtt w' = X.TAtt (X.c t0) := X.TAtt_eq_of_mem_comp
          (show w' ∈ P.comp X.R (X.c t0) by rw [h]; exact P.mem_comp_self (X.mem_GComp.1 hw').1)
        exact hTw p (e ▸ hp')
    · rintro rfl; exact hzU'
  have hfarRun : ∀ t, 0 < t → t < X.i → X.c t ∈ X.Wg (X.nxt m) m →
      X.c t ∉ X.U (X.nxt m) m → t1 ≤ t := by
    intro t h0 hti hW hU
    have hG' := hGof t hti hW hU
    obtain ⟨hwR', -, -, -, -⟩ := X.mem_GComp.1 hG'
    obtain ⟨s1, hs1, hs1t, -, hzs⟩ := X.ozf_run_left h0 hti (P.mem_comp_self hwR')
    have hin : X.c (s1 - 1) ∈ X.U (X.nxt m) m := X.mem_U.2 ⟨_, hG', hzs⟩
    rw [hUeq, Finset.mem_singleton] at hin
    have := X.c_inj (by omega) (by omega) hin
    omega
  have hmemW : ∀ s, t1 - 1 ≤ s → s ≤ m → X.c s ∈ X.Wg (X.nxt m) m := by
    intro s h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [← h]; exact X.mem_Wg.2 (Or.inr (Or.inr hzU'))
    · rcases Nat.lt_or_ge s X.i with h3 | h3
      · have hc : X.c s ∈ P.comp X.R (X.c t0) := by
          rcases Nat.lt_or_ge s t0 with h4 | h4
          · exact hrun1 s (by omega) h4.le
          · exact hrun2 s h4 (by omega)
        exact X.mem_Wg_of_mem_comp hG hc
      · exact X.c_mem_Wg (by omega) h2
  have hK : ∀ s, t1 - 1 ≤ s → s < m → (X.Jd (X.nxt m) m).K (X.c s) (X.c (s + 1)) :=
    fun s h1 h2 => X.Jd_K_iff.2 ⟨X.c_adj s, hmemW s h1 h2.le, hmemW (s + 1) (by omega) h2⟩
  have hface : ∀ r, t1 - 1 + r ≤ m →
      (X.J (X.nxt m) m).faceSeq (X.c (t1 - 1)) (X.c (t1 - 1 + 1)) r = X.c (t1 - 1 + r) :=
    P.tyf_restrict_faceSeq_seg (X.Jd (X.nxt m) m) X.u0 X.v0 hK
  have h0 : (X.J (X.nxt m) m).adj (X.c (t1 - 1)) (X.c (t1 - 1 + 1)) := hK _ le_rfl (by omega)
  have hseg : (X.J (X.nxt m) m).SegInj (X.c (t1 - 1)) (X.c (t1 - 1 + 1)) 0 (m - (t1 - 1)) := by
    intro s t _ hs _ ht h
    rw [hface s (by omega), hface t (by omega)] at h
    have := X.c_inj (by omega) (by omega) h
    omega
  obtain ⟨l, hl, hzl, hlt, hlc⟩ := hIIa h0 (show 0 < X.i - (t1 - 1) by omega)
    (show X.i - (t1 - 1) < m - (t1 - 1) by omega) hseg
  rw [hface _ (by omega), hface _ (by omega), show t1 - 1 + (X.i - (t1 - 1)) = X.i by omega,
    show t1 - 1 + (m - (t1 - 1)) = m by omega] at hl
  have hf0 : (X.J (X.nxt m) m).faceSeq (X.c (t1 - 1)) (X.c (t1 - 1 + 1)) 0 = X.c (t1 - 1) := rfl
  rw [hf0] at hzl hlt hlc
  have hSet : l.toFinset ∪ X.U (X.nxt m) m = insert (X.c (t1 - 1)) l.toFinset := by
    rw [hUeq]; ext p; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hca : X.c (X.nxt m) = X.c X.i := by rw [hai]
  refine ⟨l, by rw [hca]; exact hl, ?_, by rw [hSet]; exact hlt, ?_⟩
  · intro p hp; rw [hUeq, Finset.mem_singleton] at hp; rw [hp]; exact hzl
  · rw [hSet]
    unfold Ctl
    rw [controls_union]
    constructor
    · refine hlc.mono ?_
      rintro p ⟨t, h1, h2, rfl⟩
      refine ⟨t - (t1 - 1), Nat.zero_le _, by omega, ?_⟩
      rw [hface _ (by omega), show t1 - 1 + (t - (t1 - 1)) = t by omega]
    · rw [controls_inter_iff]
      refine hlc.mono ?_
      rintro p ⟨hpE, hpJ⟩
      obtain ⟨t, h0', hti, rfl⟩ := (hEx p).1 hpE
      have hpJ' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hpJ)
      have hpU : X.c t ∉ X.U (X.nxt m) m := fun h =>
        hpJ'.2 (by rw [hUeq] at h; rw [Finset.mem_singleton.1 h]; exact Finset.mem_insert_self _ _)
      have ht1' := hfarRun t h0' hti hpJ'.1 hpU
      refine ⟨t - (t1 - 1), Nat.zero_le _, by omega, ?_⟩
      rw [hface _ (by omega), show t1 - 1 + (t - (t1 - 1)) = t by omega]
theorem ozf_grpOK
    (hEx : ∀ z, z ∈ X.Ex ↔ ∃ t, 0 < t ∧ t < X.i ∧ X.c t = z)
    (hC3 : ∀ w ∈ P.verts \ X.R, (X.SAtt w).Nonempty → ∀ t, 0 < t → t < X.i →
      X.c t ∈ P.comp X.R w → (X.TAtt w).card ≤ 1)
    (hJ : ∀ m, X.IsCut m → X.i < m → (X.grp m).Nonempty →
      TYIIbProp (X.J (X.nxt m) m) ∧ TYI0Prop (X.J (X.nxt m) m) ∧ TYIIaProp (X.J (X.nxt m) m)) :
    X.GrpOK := by
  intro m hm him hg
  by_cases hfar : ∃ z ∈ X.Wg (X.nxt m) m, z ∈ X.Ex ∧ z ∉ X.U (X.nxt m) m
  · exact X.ozf_special_grp hEx hC3 hm him hg (hJ m hm him hg).2.2 hfar
  · push_neg at hfar
    exact X.grp_path_exists hm him hg ⟨(hJ m hm him hg).1, (hJ m hm him hg).2.1⟩
      (fun z hz hzE => hfar z hz hzE)
end TYSet
namespace TYSet
variable (X : P.TYSet)
lemma ozf_far_caseA (hJ : X.GrpOK) {m : ℕ} (hm : X.OnTile m) {u : V} (huW : u ∈ X.Wg (X.nxt m) m)
    (huL : u ∉ X.L.toFinset) :
    (∃ w ∈ P.comp X.L.toFinset u, w ∈ X.Ex) → (P.att X.L.toFinset u).card ≤ 2 := by
  have hm' := hm
  obtain ⟨hcut, him, hg, hsub⟩ := hm
  have hs := X.pathOf_spec hcut him hg hJ
  set a := X.nxt m with ha
  set Xb : Finset V := insert (X.c a) (insert (X.c m) (X.U a m)) with hXb
  have hXW : Xb ⊆ X.Wg a m := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc le_rfl (X.nxt_lt (by omega)).le))
    · exact X.mem_Wg.2 (Or.inl (X.c_mem_arc (X.nxt_lt (by omega)).le le_rfl))
    · exact X.mem_Wg.2 (Or.inr (Or.inr hz))
  have hbd : ∀ {x y : V}, P.adj x y → x ∈ (X.Jd a m).W → x ∉ Xb → (X.Jd a m).K x y :=
    fun hxy hx hxX => ⟨hxy, hx, X.Wg_closed hcut him hg hx hxX hxy⟩
  have hXL : Xb ⊆ X.L.toFinset := by
    intro z hz
    rw [hXb, Finset.mem_insert, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.first_mem))
    · exact X.mem_L_toFinset.2 (Or.inr (hsub _ hs.1.last_mem))
    · exact X.mem_L_toFinset.2 (Or.inl (X.U_sub_T hz))
  obtain ⟨hc, hatt⟩ := P.comp_att_restrict (X.Jd a m) Xb hXW hbd hXL
    (u := u) (Finset.mem_sdiff.2 ⟨huW, huL⟩)
  have e : X.L.toFinset ∩ (X.Jd a m).W = (X.pathOf m).toFinset ∪ X.U a m := X.fin_inter hJ hm'
  rw [e] at hc hatt
  have huS' : u ∈ (X.J a m).verts \ ((X.pathOf m).toFinset ∪ X.U a m) := by
    refine Finset.mem_sdiff.2 ⟨huW, fun h => huL ?_⟩
    have : u ∈ X.L.toFinset ∩ X.Wg a m := by rw [X.fin_inter hJ hm']; exact h
    exact (Finset.mem_inter.1 this).1
  rintro ⟨w, hw, hwE⟩
  rw [hatt]
  apply hs.2.2.2 u huS'
  have hwJ : w ∈ (X.J a m).comp ((X.pathOf m).toFinset ∪ X.U a m) u := by
    rw [hc] at hw; exact hw
  exact ⟨w, hwJ, Or.inr hwE⟩
lemma ozf_far_caseB (hJ : X.GrpOK) {u : V} (huv : u ∈ P.verts) (huL : u ∉ X.L.toFinset)
    (hno : ∀ m, X.OnTile m → u ∉ X.Wg (X.nxt m) m)
    (hT2Ex : ∀ w ∈ P.verts \ X.R, (∃ z ∈ P.comp X.R w, z ∈ X.Ex) → (X.TAtt w).card ≤ 2)
    (hC3Ex : ∀ w ∈ P.verts \ X.R, (X.SAtt w).Nonempty → (∃ z ∈ P.comp X.R w, z ∈ X.Ex) →
      (X.TAtt w).card ≤ 1) :
    (∃ w ∈ P.comp X.L.toFinset u, w ∈ X.Ex) → (P.att X.L.toFinset u).card ≤ 2 := by
  have tspec := X.tile_spec hJ X.cut_j
  have cov := tspec.2.2
  have huT : u ∉ X.T := fun h => huL (X.mem_L_toFinset.2 (Or.inl h))
  have hutile : u ∉ X.tile X.j := fun h => huL (X.mem_L_toFinset.2 (Or.inr h))
  have huS : u ∉ X.S := by
    intro hS
    obtain ⟨y, hy1, hy2, rfl⟩ := X.mem_S.1 hS
    rcases cov y hy1 hy2 with ⟨-, hin, -⟩ | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact hutile hin
    · exact hno m' ⟨hm', him', hg', hsub⟩ (X.mem_Wg.2 (Or.inl (X.c_mem_arc h1.le h2.le)))
  have huR : u ∈ P.verts \ X.R :=
    Finset.mem_sdiff.2 ⟨huv, fun h => (X.mem_R.1 h).elim huS huT⟩
  have hSA : ∀ y ∈ X.SAtt u, X.IsCut y ∧ X.c y ∈ X.tile X.j ∧
      (X.i < y → (X.grp y).Nonempty → ∀ z ∈ X.pathOf y, z ∈ X.tile X.j) := by
    intro y hy
    obtain ⟨hy1, hy2, -⟩ := X.mem_SAtt.1 hy
    rcases cov y hy1 hy2 with h | ⟨m', hm', him', -, hg', h1, h2, hsub⟩
    · exact h
    · exfalso
      have hcut' := (X.nxt_cut hm' him').1
      have hsubI := X.SAtt_sub_of_between hcut' hm' huR hy h1 h2
      apply hno m' ⟨hm', him', hg', hsub⟩
      refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hsubI, ⟨y, hy⟩, ?_, ?_⟩)))
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
      · intro h; rw [h, Finset.mem_singleton] at hy; omega
  have hlt : ∀ p ∈ X.SAtt u, ∀ q ∈ X.SAtt u, p < q → False := by
    intro p hp q hq hpq
    obtain ⟨hcq, -, hgrpq⟩ := hSA q hq
    have hpi := (X.mem_SAtt.1 hp).1
    have hpg : p ∈ X.grp q := X.mem_grp.2 ⟨hpi, hpq, u, huR, hp, hq⟩
    have hg : (X.grp q).Nonempty := ⟨p, hpg⟩
    have hiq : X.i < q := by omega
    have hsub := hgrpq hiq hg
    have hnp : X.nxt q ≤ p := X.nxt_le_of_mem_grp hpg
    have hnq := X.nxt_lt (show 0 < q by omega)
    have hcutn := (X.nxt_cut hcq hiq).1
    have hS : X.SAtt u ⊆ Finset.Icc (X.nxt q) q := by
      intro y hy
      rw [Finset.mem_Icc]
      constructor
      · by_contra h
        exact hcutn.2.2 u huR y hy q hq ⟨by omega, hnq⟩
      · by_contra h
        exact hcq.2.2 u huR p hp y hy ⟨hpq, by omega⟩
    apply hno q ⟨hcq, hiq, hg, hsub⟩
    refine X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, hS, ⟨q, hq⟩, ?_, ?_⟩)))
    · intro h; rw [h, Finset.mem_singleton] at hq; omega
    · intro h; rw [h, Finset.mem_singleton] at hp; omega
  have hcard1 : (X.SAtt u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rcases lt_trichotomy p q with h | h | h
    · exact (hlt p hp q hq h).elim
    · exact h
    · exact (hlt q hq p hp h).elim
  have hattL : P.att X.R u ⊆ X.L.toFinset := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact X.mem_L_toFinset.2 (Or.inr (hSA y hy).2.1)
    · exact X.mem_L_toFinset.2 (Or.inl (X.TAtt_mem_T hpT))
  have hdisj : ∀ z ∈ X.L.toFinset, z ∉ P.comp X.R u := by
    intro z hz hzc
    have hzR : z ∉ X.R := P.not_mem_of_mem_comp hzc
    rcases X.mem_L_toFinset.1 hz with hzT | hzt
    · exact hzR (X.mem_R.2 (Or.inr hzT))
    · rcases tspec.2.1 z hzt with ⟨y, hy, -, rfl⟩ | ⟨m', hm', him', -, hg', hz'⟩
      · exact hzR (X.mem_R.2 (Or.inl (X.c_mem_S hy.1 hy.2.1)))
      · rcases X.fin_pathOf_mem hJ hm' him' hg' hz' with h | h
        · exact hzR (X.mem_R.2 (Or.inl (X.fin_arc_sub hm' him' h)))
        · apply hno m' (X.onTile_of_cut hJ hm' him' hg')
          have hSAz := X.SAtt_eq_of_mem_comp hzc
          obtain ⟨-, h1, h2, h3, h4⟩ := X.mem_GComp.1 h
          rw [hSAz] at h1 h2 h3 h4
          exact X.mem_Wg.2 (Or.inr (Or.inl (X.mem_GComp.2 ⟨huR, h1, h2, h3, h4⟩)))
  obtain ⟨hcompeq, hatteq⟩ := P.tyf_comp_att_eq_of_att_subset huR hattL hdisj
  have hsplit : P.att X.R u ⊆ (X.SAtt u).image X.c ∪ X.TAtt u := by
    intro p hp
    rcases X.att_cases hp with ⟨y, hy, rfl⟩ | hpT
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
    · exact Finset.mem_union_right _ hpT
  have hcard : (P.att X.R u).card ≤ (X.SAtt u).card + (X.TAtt u).card :=
    (Finset.card_le_card hsplit).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
  rw [hatteq, hcompeq]
  rintro ⟨w, hw, hwE⟩
  rcases (X.SAtt u).eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty] at hcard
    have := hT2Ex u huR ⟨w, hw, hwE⟩
    omega
  · have := hC3Ex u huR hne ⟨w, hw, hwE⟩
    omega
theorem ozf_fin_far (hJ : X.GrpOK)
    (hT2Ex : ∀ w ∈ P.verts \ X.R, (∃ z ∈ P.comp X.R w, z ∈ X.Ex) → (X.TAtt w).card ≤ 2)
    (hC3Ex : ∀ w ∈ P.verts \ X.R, (X.SAtt w).Nonempty → (∃ z ∈ P.comp X.R w, z ∈ X.Ex) →
      (X.TAtt w).card ≤ 1) :
    P.Controls X.L.toFinset X.Ex := by
  intro u hu hw
  obtain ⟨huv, huL⟩ := Finset.mem_sdiff.1 hu
  by_cases h : ∃ m, X.OnTile m ∧ u ∈ X.Wg (X.nxt m) m
  · obtain ⟨m, hm, huW⟩ := h
    exact X.ozf_far_caseA hJ hm huW huL hw
  · push_neg at h
    exact X.ozf_far_caseB hJ huv huL h hT2Ex hC3Ex hw
end TYSet
lemma tyI0_of_G {Q : PGraph V} (h : OzekiGProp Q) : TYI0Prop Q := by
  intro u0 v0 x y h0 hx hy hyf hxy hr
  have hxv : x ∈ Q.verts := by
    obtain ⟨n, rfl⟩ := hx; exact Q.adj_mem (Q.adj_faceSeq h0 n)
  obtain ⟨l, hl, -⟩ := Q.exists_isPathFT_of_reachIn hr hxv hxv
  obtain ⟨l', hl', -, ht, hc⟩ := h OzReq.none h0 hx hy hyf hxy trivial ⟨l, hl, trivial⟩
  exact ⟨l', hl', ht, hc⟩
namespace OzStep1
variable (X : P.OzStep1) {ty : ℕ} (hty : X.j + 1 < ty ∧ ty < X.n)
  (hyc : P.faceSeq X.u0 X.v0 ty = X.y)
lemma toTY_c (t : ℕ) : (X.toTY hty hyc).c t = X.c (ty + t) := X.rot_c hty t
lemma toTY_i : (X.toTY hty hyc).i = X.n - ty := rfl
lemma toTY_j : (X.toTY hty hyc).j = X.n - ty + X.j := rfl
lemma toTY_n : (X.toTY hty hyc).n = X.n := rfl
lemma toTY_T : (X.toTY hty hyc).T = X.T.reverse := rfl
lemma toTY_S : (X.toTY hty hyc).S = X.S := X.rot_seg hty
lemma toTY_R : (X.toTY hty hyc).R = X.R := by
  show (X.toTY hty hyc).S ∪ X.T.reverse.toFinset = X.S ∪ X.T.toFinset
  rw [X.toTY_S, List.toFinset_reverse]
lemma toTY_Ex (z : V) : z ∈ (X.toTY hty hyc).Ex ↔
    ∃ t, 0 < t ∧ t < (X.toTY hty hyc).i ∧ (X.toTY hty hyc).c t = z := by
  show (∃ t, ty < t ∧ t < X.n ∧ P.faceSeq X.u0 X.v0 t = z) ↔ _
  rw [toTY_i]
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨t - ty, by omega, by omega, by rw [X.toTY_c]; congr 1; omega⟩
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨ty + t, by omega, by omega, (X.toTY_c hty hyc t).symm⟩
lemma toTY_C3 : ∀ w ∈ P.verts \ (X.toTY hty hyc).R, ((X.toTY hty hyc).SAtt w).Nonempty →
    ∀ t, 0 < t → t < (X.toTY hty hyc).i → (X.toTY hty hyc).c t ∈ P.comp (X.toTY hty hyc).R w →
      ((X.toTY hty hyc).TAtt w).card ≤ 1 := by
  intro w hw hS t ht0 hti hct
  have hR := X.toTY_R hty hyc
  have hSeq := X.toTY_S hty hyc
  obtain ⟨p, hp⟩ := hS
  obtain ⟨hp1, hp2, hpatt⟩ := (X.toTY hty hyc).mem_SAtt.1 hp
  have hpS := (X.toTY hty hyc).c_mem_S hp1 hp2
  unfold TYSet.TAtt
  rw [hR, hSeq]
  rw [hR] at hw hct hpatt
  rw [hSeq] at hpS
  rw [X.toTY_c] at hct
  rw [toTY_i] at hti
  exact X.claim3 hw ⟨_, hpS, hpatt⟩ (t' := ty + t) (by omega) (by omega) hct
include hyc in
lemma toTY_J_card {m : ℕ} (hm : (X.toTY hty hyc).IsCut m) (him : (X.toTY hty hyc).i < m)
    (hg : ((X.toTY hty hyc).grp m).Nonempty) :
    ((X.toTY hty hyc).J ((X.toTY hty hyc).nxt m) m).verts.card < P.verts.card := by
  set Y := X.toTY hty hyc with hY
  have hga := Y.mem_grp.1 (Y.nxt_mem_grp hg)
  apply Finset.card_lt_card
  show Y.Wg (Y.nxt m) m ⊂ P.verts
  rw [Finset.ssubset_iff_of_subset (Y.Wg_sub_verts _ _)]
  by_contra hall
  push_neg at hall
  have hTU : ∀ z ∈ X.T, z ∈ Y.U (Y.nxt m) m := fun z hz =>
    Y.mem_U_of_T_Wg hga.1 hm.2.1 (show z ∈ X.T.reverse from List.mem_reverse.2 hz)
      (hall z (X.hT.mem_verts hz))
  have hUc := Y.U_card hm him hg
  rcases X.hlen with h3 | ⟨-, hcut⟩
  · have hsub : X.T.toFinset ⊆ Y.U (Y.nxt m) m := fun z hz => hTU z (List.mem_toFinset.1 hz)
    have := Finset.card_le_card hsub
    rw [X.hT.isPath.card_toFinset] at this
    omega
  ·
    have hu2 := hTU _ X.hT.first_mem
    have hy := hTU _ X.hT.last_mem
    obtain ⟨w₁, hw₁, hu₁⟩ := Y.mem_U.1 hu2
    obtain ⟨w₂, hw₂, hy₂⟩ := Y.mem_U.1 hy
    have hyw : X.y ∈ Y.TAtt w₁ := by
      rcases Y.TAtt_eq_or_comp_eq hg hw₁ hw₂ hu₁ hy₂ with h | h
      · exact absurd h.symm X.hyu
      · have e : Y.TAtt w₂ = Y.TAtt w₁ := Y.TAtt_eq_of_mem_comp
          (show w₂ ∈ P.comp Y.R w₁ by rw [h]; exact P.mem_comp_self (Y.mem_GComp.1 hw₂).1)
        exact e ▸ hy₂
    have hR := X.toTY_R hty hyc
    have hua : P.faceSeq X.u0 X.v0 (X.j + 1) ∈ P.att X.R w₁ := by
      have := (Y.mem_TAtt.1 hu₁).1; rwa [hR] at this
    have hya : X.y ∈ P.att X.R w₁ := by
      have := (Y.mem_TAtt.1 hyw).1; rwa [hR] at this
    obtain ⟨-, x', hx', hx'u⟩ := P.mem_att.1 hua
    obtain ⟨-, y', hy', hy'y⟩ := P.mem_att.1 hya
    obtain ⟨p', hp', hp'A⟩ := P.exists_isPathFT_of_reachIn (P.reachIn_of_mem_comp hx' hy')
      (P.mem_verts_of_mem_comp hx') hx'
    have hyR : X.y ∈ X.R := Finset.mem_union_right _ (List.mem_toFinset.2 X.hT.last_mem)
    have huR : P.faceSeq X.u0 X.v0 (X.j + 1) ∈ X.R :=
      Finset.mem_union_right _ (List.mem_toFinset.2 X.hT.first_mem)
    have hyp : X.y ∉ p' := fun h => P.not_mem_of_mem_comp (hp'A _ h) hyR
    have hp2 := hp'.concat hy'y hyp
    have hup : P.faceSeq X.u0 X.v0 (X.j + 1) ∉ p' ++ [X.y] := by
      intro h
      rcases List.mem_append.1 h with h | h
      · exact P.not_mem_of_mem_comp (hp'A _ h) huR
      · exact X.hyu (List.mem_singleton.1 h).symm
    have hl := hp2.cons (P.adj_symm hx'u) hup
    have hx'K : x' ∈ X.K := by
      have hu2K : P.faceSeq X.u0 X.v0 (X.j + 1) ∈ X.K := X.hTK _ X.hT.first_mem
      exact P.mem_comp_of_adj hu2K (P.adj_symm hx'u)
        (fun h => P.not_mem_of_mem_comp hx' (Finset.mem_union_left _ h))
    have hx'T : x' ∉ X.T := fun h =>
      P.not_mem_of_mem_comp hx' (Finset.mem_union_right _ (List.mem_toFinset.2 h))
    have hlK : ∀ z ∈ P.faceSeq X.u0 X.v0 (X.j + 1) :: (p' ++ [X.y]),
        z ∈ P.comp (P.outerSeg X.u0 X.v0 X.j) (P.faceSeq X.u0 X.v0 (X.j + 1)) := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact X.hTK _ X.hT.first_mem
      · rcases List.mem_append.1 hz with hz | hz
        · have hzc : z ∈ P.comp X.R x' := by
            rw [P.comp_eq_of_mem hx']; exact hp'A z hz
          exact (X.comp_sub_K hx'K hx'T hzc).1
        · rw [List.mem_singleton.1 hz]; exact X.hTK _ X.hT.last_mem
    have huse := hcut _ hl hlK
    have hhead := oz2_second hl.1.nodup huse
    obtain ⟨q, hq⟩ := List.head?_eq_some_iff.1 hp'.2.1
    rw [hq] at hhead
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
    exact P.not_mem_of_mem_comp hx' (hhead ▸ hyR)
lemma toTY_hJ
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ TYIIaProp Q ∧ TYIIbProp Q) :
    ∀ m, (X.toTY hty hyc).IsCut m → (X.toTY hty hyc).i < m →
      ((X.toTY hty hyc).grp m).Nonempty →
      TYIIbProp ((X.toTY hty hyc).J ((X.toTY hty hyc).nxt m) m) ∧
      TYI0Prop ((X.toTY hty hyc).J ((X.toTY hty hyc).nxt m) m) ∧
      TYIIaProp ((X.toTY hty hyc).J ((X.toTY hty hyc).nxt m) m) := by
  intro m hm him hg
  have hc := X.toTY_J_card hty hyc hm him hg
  exact ⟨(hIH _ hc).2.2, tyI0_of_G (ozekiG_of_IH hIH _ hc), (hIH _ hc).2.1⟩
lemma toTY_grpOK
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ TYIIaProp Q ∧ TYIIbProp Q) : (X.toTY hty hyc).GrpOK :=
  (X.toTY hty hyc).ozf_grpOK (X.toTY_Ex hty hyc) (X.toTY_C3 hty hyc) (X.toTY_hJ hty hyc hIH)
lemma toTY_T2Ex : ∀ w ∈ P.verts \ (X.toTY hty hyc).R,
    (∃ z ∈ P.comp (X.toTY hty hyc).R w, z ∈ (X.toTY hty hyc).Ex) →
      ((X.toTY hty hyc).TAtt w).card ≤ 2 := by
  intro w hw ⟨z, hz, hzE⟩
  have hR := X.toTY_R hty hyc
  unfold TYSet.TAtt
  rw [hR, X.toTY_S]
  rw [hR] at hw hz
  obtain ⟨t, -, -, rfl⟩ := (X.toTY_Ex hty hyc z).1 hzE
  rw [X.toTY_c] at hz
  exact X.hT2 w hw (Or.inr ⟨_, hz, ⟨ty + t, rfl⟩⟩)
lemma toTY_C3Ex : ∀ w ∈ P.verts \ (X.toTY hty hyc).R, ((X.toTY hty hyc).SAtt w).Nonempty →
    (∃ z ∈ P.comp (X.toTY hty hyc).R w, z ∈ (X.toTY hty hyc).Ex) →
      ((X.toTY hty hyc).TAtt w).card ≤ 1 := by
  intro w hw hS ⟨z, hz, hzE⟩
  obtain ⟨t, h0, hti, rfl⟩ := (X.toTY_Ex hty hyc z).1 hzE
  exact X.toTY_C3 hty hyc w hw hS t h0 hti hz
include hty hyc in
theorem ozeki_fin_ty
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ TYIIaProp Q ∧ TYIIbProp Q) :
    ∃ L, P.IsPathFT L (X.c 0) X.y ∧ UsesEdge L (X.c X.j) (X.c (X.j + 1)) ∧
      P.IsTutte L.toFinset ∧ P.Controls L.toFinset {z | P.OnFace X.u0 X.v0 z} := by
  set Y := X.toTY hty hyc with hY
  have hJ := X.toTY_grpOK hty hyc hIH
  obtain ⟨ht, hc⟩ := Y.fin_tutte_controls hJ
  have hfar := Y.ozf_fin_far hJ (X.toTY_T2Ex hty hyc) (X.toTY_C3Ex hty hyc)
  have hn := X.hC.seq_add_n
  have hc0 : Y.c 0 = X.y := by rw [X.toTY_c]; exact hyc
  have hci : Y.c Y.i = X.c 0 := by
    rw [X.toTY_c, X.toTY_i, show ty + (X.n - ty) = 0 + X.n by omega]; exact hn 0
  have hcj : Y.c Y.j = X.c X.j := by
    rw [X.toTY_c, X.toTY_j, show ty + (X.n - ty + X.j) = X.j + X.n by omega]; exact hn _
  have hcj1 : Y.c (Y.j + 1) = X.c (X.j + 1) := by
    rw [X.toTY_c, X.toTY_j, show ty + (X.n - ty + X.j + 1) = X.j + 1 + X.n by omega]; exact hn _
  have hL := (Y.L_path hJ).reverse
  rw [hc0, hci] at hL
  have hLe := (Y.L_usesEdge hJ).reverse
  rw [hcj, hcj1] at hLe
  refine ⟨Y.L.reverse, hL, hLe, by rw [List.toFinset_reverse]; exact ht, ?_⟩
  rw [List.toFinset_reverse]
  have hboth := (P.controls_union (S := Y.L.toFinset)).2 ⟨hc, hfar⟩
  refine hboth.mono ?_
  intro z hz
  obtain ⟨s, hs, rfl⟩ := (X.hC.onFace_iff z).1 hz
  rcases Nat.lt_or_ge ty s with h | h
  · right
    exact (X.toTY_Ex hty hyc _).2 ⟨s - ty, by omega, by rw [X.toTY_i]; omega,
      by rw [X.toTY_c]; congr 1; omega⟩
  · left
    refine ⟨X.n - ty + s, by rw [X.toTY_i]; omega, by rw [X.toTY_n]; omega, ?_⟩
    show Y.c (X.n - ty + s) = _
    rw [X.toTY_c, show ty + (X.n - ty + s) = s + X.n by omega]
    exact hn s
end OzStep1
theorem OzStep1.ozeki_fin (X : P.OzStep1)
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ TYIIaProp Q ∧ TYIIbProp Q) :
    ∃ L, P.IsPathFT L (X.c 0) X.y ∧ UsesEdge L (X.c X.j) (X.c (X.j + 1)) ∧
      P.IsTutte L.toFinset ∧ P.Controls L.toFinset {z | P.OnFace X.u0 X.v0 z} :=
  X.ozeki_fin_ty X.hty X.hyc hIH
end PGraph
end GNW
end

-- === MOD 28: GNW.PlanarMirror ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
lemma mirror_dartSeq_succ (u v : V) (k : ℕ) :
    P.mirror.dartSeq u v (k + 1) =
      ((P.mirror.dartSeq u v k).2, P.rotInv (P.mirror.dartSeq u v k).2 (P.mirror.dartSeq u v k).1) :=
  rfl
lemma dartSeq_succ' (u v : V) (k : ℕ) :
    P.dartSeq u v (k + 1) = ((P.dartSeq u v k).2, P.rot (P.dartSeq u v k).2 (P.dartSeq u v k).1) :=
  rfl
lemma mirror_dartSeq_rev {a b : V} (hba : P.adj b a) (n : ℕ) :
    ∀ k, k ≤ n → P.mirror.dartSeq (P.dartSeq b a n).2 (P.dartSeq b a n).1 k =
      ((P.dartSeq b a (n - k)).2, (P.dartSeq b a (n - k)).1) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [P.mirror_dartSeq_succ, ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    rw [hm, P.dartSeq_succ' b a m, show n - (k + 1) = m by omega]
    have hadj := P.dartSeq_adj hba m
    simp only
    rw [P.rotInv_rot (P.adj_symm hadj)]
theorem mirror_dartOnFace {u v a b : V} (huv : P.adj u v) (hab : P.adj a b) :
    P.mirror.DartOnFace u v a b ↔ P.DartOnFace b a v u := by
  constructor
  · rintro ⟨n, hn⟩
    have key : ∀ k, P.DartOnFace (P.mirror.dartSeq u v k).2 (P.mirror.dartSeq u v k).1 v u := by
      intro k
      induction k with
      | zero => exact P.dartOnFace_refl v u
      | succ k ih =>
        rw [P.mirror_dartSeq_succ]
        have hpq : P.adj (P.mirror.dartSeq u v k).1 (P.mirror.dartSeq u v k).2 :=
          P.mirror.dartSeq_adj huv k
        have hw := P.rotInv_spec (P.adj_symm hpq)
        refine P.dartOnFace_trans ?_ ih
        refine ⟨1, ?_⟩
        simp only [dartSeq]
        rw [hw.2]
    have := key n
    rw [hn] at this
    exact this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have := P.mirror_dartSeq_rev (P.adj_symm hab) n n le_rfl
    rw [hn, Nat.sub_self] at this
    exact this
theorem mirror_onFace {u v x : V} (huv : P.adj u v) :
    P.mirror.OnFace u v x ↔ P.OnFace v u x := by
  constructor
  · rintro ⟨n, rfl⟩
    have hxy : P.adj (P.mirror.dartSeq u v n).1 (P.mirror.dartSeq u v n).2 :=
      P.mirror.dartSeq_adj huv n
    have h1 : P.mirror.DartOnFace u v (P.mirror.dartSeq u v n).1 (P.mirror.dartSeq u v n).2 := ⟨n, rfl⟩
    have h2 := (P.mirror_dartOnFace huv hxy).1 h1
    obtain ⟨m, hm⟩ := P.dartOnFace_symm (P.adj_symm hxy) h2
    refine ⟨m + 1, ?_⟩
    show (P.dartSeq v u (m + 1)).1 = _
    rw [P.dartSeq_succ', hm]
    rfl
  · rintro ⟨m, rfl⟩
    rcases m with _ | m
    · exact ⟨1, rfl⟩
    · have hd : P.adj (P.dartSeq v u m).1 (P.dartSeq v u m).2 := P.dartSeq_adj (P.adj_symm huv) m
      have h1 : P.DartOnFace v u (P.dartSeq v u m).1 (P.dartSeq v u m).2 := ⟨m, rfl⟩
      have h2 := P.dartOnFace_symm (P.adj_symm huv) h1
      have h3 := (P.mirror_dartOnFace huv (P.adj_symm hd)).2 h2
      obtain ⟨k, hk⟩ := h3
      refine ⟨k, ?_⟩
      show (P.mirror.dartSeq u v k).1 = (P.dartSeq v u (m + 1)).1
      rw [hk, P.dartSeq_succ']
end PGraph
end GNW
end

-- === MOD 29: GNW.PlanarOzekiStep1G ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
section Aux
variable {P}
lemma oz1_nil_of_head {s r : List V} {a : V} (hnd : (s ++ a :: r).Nodup)
    (hh : (s ++ a :: r).head? = some a) : s = [] := by
  cases s with
  | nil => rfl
  | cons s0 s' =>
    exfalso
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.cons_append, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_append_right _ (List.mem_cons_self ..))
lemma oz1_not_infix_head {l : List V} {p u : V} (hnd : l.Nodup) (hh : l.head? = some u)
    (hpu : p ≠ u) : ¬ [p, u] <:+: l := by
  rintro ⟨s, t, hst⟩
  have e : l = s ++ p :: (u :: t) := by rw [← hst]; simp
  rw [e] at hnd hh
  cases s with
  | nil => simp at hh; exact hpu hh
  | cons s0 s' =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.cons_append, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
end Aux
lemma oz1_dartSeq_period {u v : V} {p : ℕ} (hp : P.dartSeq u v p = (u, v)) (k t : ℕ) :
    P.dartSeq u v (p * k + t) = P.dartSeq u v t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show p * (k + 1) + t = p + (p * k + t) by ring, P.dartSeq_shift, hp]
    exact ih
lemma oz1_faceSeq_mod {u v : V} {n : ℕ} (hp : P.dartSeq u v n = (u, v)) (t : ℕ) :
    P.faceSeq u v (t % n) = P.faceSeq u v t := by
  have h := P.oz1_dartSeq_period hp (t / n) (t % n)
  rw [Nat.div_add_mod] at h
  show (P.dartSeq u v (t % n)).1 = (P.dartSeq u v t).1
  rw [h]
lemma oz1_faceSeq_shift (u0 v0 : V) (a t : ℕ) :
    P.faceSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) t = P.faceSeq u0 v0 (a + t) := by
  show (P.dartSeq (P.dartSeq u0 v0 a).1 (P.dartSeq u0 v0 a).2 t).1 = (P.dartSeq u0 v0 (a + t)).1
  rw [P.dartSeq_shift]
lemma oz1_isFaceCycle_shift {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (a : ℕ) :
    P.IsFaceCycle (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) n := by
  have hn : 0 < n := by have := hC.2.1; omega
  refine ⟨P.dartSeq_adj hC.1 a, hC.2.1, ?_, ?_⟩
  · have e : P.dartSeq (P.faceSeq u0 v0 a) (P.faceSeq u0 v0 (a + 1)) n = P.dartSeq u0 v0 (a + n) :=
      (P.dartSeq_shift u0 v0 a n).symm
    rw [e, show a + n = n * 1 + a by ring, P.oz1_dartSeq_period hC.2.2.1]
    rfl
  · intro s t hs ht h
    rw [P.oz1_faceSeq_shift, P.oz1_faceSeq_shift, ← P.oz1_faceSeq_mod hC.2.2.1 (a + s),
      ← P.oz1_faceSeq_mod hC.2.2.1 (a + t)] at h
    have h1 := hC.2.2.2 _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h
    have h2 : s % n = t % n := Nat.ModEq.add_left_cancel' a h1
    rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
lemma oz1_dart_index {u0 v0 a b : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (hd : P.DartOnFace u0 v0 a b) :
    ∃ k, k < n ∧ P.faceSeq u0 v0 k = a ∧ P.faceSeq u0 v0 (k + 1) = b := by
  obtain ⟨m, hm⟩ := hd
  have hn : 0 < n := by have := hC.2.1; omega
  refine ⟨m % n, Nat.mod_lt _ hn, ?_⟩
  have h := P.oz1_dartSeq_period hC.2.2.1 (m / n) (m % n)
  rw [Nat.div_add_mod m n, hm] at h
  constructor
  · show (P.dartSeq u0 v0 (m % n)).1 = a
    rw [← h]
  · show (P.dartSeq u0 v0 (m % n)).2 = b
    rw [← h]
lemma oz1_onFace_index {u0 v0 x : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (hx : P.OnFace u0 v0 x) : ∃ i, i < n ∧ P.faceSeq u0 v0 i = x := by
  obtain ⟨t, rfl⟩ := hx
  have hn : 0 < n := by have := hC.2.1; omega
  exact ⟨t % n, Nat.mod_lt _ hn, P.oz1_faceSeq_mod hC.2.2.1 t⟩
theorem ozStep1_core (hG : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q)
    {u0 v0 : V} {n j : ℕ} (hC : P.IsFaceCycle u0 v0 n) (hj : j < n) {y : V}
    (hyF : P.OnFace u0 v0 y)
    (hyu : y ≠ P.faceSeq u0 v0 (j + 1)) {l : List V} (hl : P.IsPathFT l (P.faceSeq u0 v0 0) y)
    (hl' : [P.faceSeq u0 v0 j, P.faceSeq u0 v0 (j + 1)] <:+: l) :
    ∃ X : P.OzStep1, X.u0 = u0 ∧ X.v0 = v0 ∧ X.j = j ∧ X.y = y := by
  have hn3 : 3 ≤ n := hC.2.1
  have hcadj : ∀ t, P.adj (P.faceSeq u0 v0 t) (P.faceSeq u0 v0 (t + 1)) :=
    fun t => P.dartSeq_adj hC.1 t
  have hcn : P.faceSeq u0 v0 n = P.faceSeq u0 v0 0 := by
    show (P.dartSeq u0 v0 n).1 = u0; rw [hC.2.2.1]
  have hcv : ∀ t, P.faceSeq u0 v0 t ∈ P.verts := fun t => P.adj_mem (hcadj t)
  have hjn : j + 1 < n := by
    by_contra hcon
    have hj1 : j + 1 = n := by omega
    have h1 : P.adj (P.faceSeq u0 v0 j) (P.faceSeq u0 v0 0) := by
      have := hcadj j; rwa [hj1, hcn] at this
    rw [hj1, hcn] at hl'
    exact oz1_not_infix_head hl.1.nodup hl.2.1 (P.adj_ne h1) hl'
  obtain ⟨s, tl, hst⟩ := hl'
  have e1 : l = (s ++ [P.faceSeq u0 v0 j]) ++ P.faceSeq u0 v0 (j + 1) :: tl := by
    rw [← hst]; simp
  have e2 : l = s ++ P.faceSeq u0 v0 j :: (P.faceSeq u0 v0 (j + 1) :: tl) := by
    rw [← hst]; simp
  have hl1 : P.IsPathFT (s ++ P.faceSeq u0 v0 j :: (P.faceSeq u0 v0 (j + 1) :: tl))
      (P.faceSeq u0 v0 0) y := by rw [← e2]; exact hl
  have hl2 : P.IsPathFT ((s ++ [P.faceSeq u0 v0 j]) ++ P.faceSeq u0 v0 (j + 1) :: tl)
      (P.faceSeq u0 v0 0) y := by rw [← e1]; exact hl
  have hp := hl1.split.1
  have hT0 := hl2.split.2
  have hdisj : List.Disjoint (s ++ [P.faceSeq u0 v0 j]) (P.faceSeq u0 v0 (j + 1) :: tl) := by
    have hnd := hl.1.nodup; rw [e1] at hnd; exact List.disjoint_of_nodup_append hnd
  have hT0S : ∀ z ∈ P.faceSeq u0 v0 (j + 1) :: tl, z ∉ P.outerSeg u0 v0 j := by
    intro z hz hzS
    obtain ⟨t', ht', rfl⟩ := P.mem_outerSeg.1 hzS
    have hzp : P.faceSeq u0 v0 t' ∉ s ++ [P.faceSeq u0 v0 j] := fun h => hdisj h hz
    have ht0 : t' ≠ 0 := by rintro rfl; exact hzp hp.first_mem
    have htj : t' ≠ j := by rintro rfl; exact hzp hp.last_mem
    obtain ⟨l₁, l₂, heq, hq, -⟩ := hT0.exists_split hz
    obtain ⟨z', hz'1, hz'2⟩ := P.faceCycle_noCross hC (show 0 < t' by omega)
      (show t' < j by omega) (show j < j + 1 by omega) hjn hp hq.reverse
    apply hdisj hz'1
    rw [List.mem_reverse] at hz'2
    rw [heq]
    rcases List.mem_append.1 hz'2 with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hyK : y ∈ P.comp (P.outerSeg u0 v0 j) (P.faceSeq u0 v0 (j + 1)) := by
    rw [mem_comp]
    refine ⟨Finset.mem_sdiff.2 ⟨hT0.last_mem_verts, hT0S y hT0.last_mem⟩, hT0.reachIn ?_⟩
    intro z hz
    exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hT0.mem_verts hz, hT0S z hz⟩)
  obtain ⟨X, h1, h2, -, h4, h5⟩ := P.ozeki_step1 hG hC hjn hyK hyu hyF
  exact ⟨X, h1, h2, h4, h5⟩
theorem ozStep1_oriented (hG : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q)
    {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) {x y a b : V} (hx : P.OnFace u0 v0 x)
    (hyF : P.OnFace u0 v0 y)
    (hab : P.DartOnFace u0 v0 a b) (hyb : y ≠ b) {l : List V} (hl : P.IsPathFT l x y)
    (hl' : [a, b] <:+: l) :
    ∃ X : P.OzStep1, X.c 0 = x ∧ X.c X.j = a ∧ X.c (X.j + 1) = b ∧ X.y = y ∧
      ∀ z, P.OnFace X.u0 X.v0 z ↔ P.OnFace u0 v0 z := by
  have hn : 0 < n := by have := hC.2.1; omega
  obtain ⟨i, hi, rfl⟩ := P.oz1_onFace_index hC hx
  obtain ⟨k, hk, rfl, rfl⟩ := P.oz1_dart_index hC hab
  have hC' := P.oz1_isFaceCycle_shift hC i
  have hcc : ∀ s t, (i + s) % n = t % n →
      P.faceSeq (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) s = P.faceSeq u0 v0 t := by
    intro s t h
    rw [P.oz1_faceSeq_shift, ← P.oz1_faceSeq_mod hC.2.2.1 (i + s), h, P.oz1_faceSeq_mod hC.2.2.1]
  obtain ⟨k', hk'n, e1, e2⟩ : ∃ k', k' < n ∧ (i + k') % n = k % n ∧
      (i + (k' + 1)) % n = (k + 1) % n := by
    refine ⟨(k + n - i) % n, Nat.mod_lt _ hn, ?_, ?_⟩
    · have h1 : i + (k + n - i) % n ≡ i + (k + n - i) [MOD n] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
      rw [show i + (k + n - i) = k + n by omega] at h1
      exact h1.trans (Nat.add_mod_right k n)
    · have h1 : i + ((k + n - i) % n + 1) ≡ i + ((k + n - i) + 1) [MOD n] :=
        Nat.ModEq.add_left _ (Nat.ModEq.add_right _ (Nat.mod_modEq _ _))
      rw [show i + ((k + n - i) + 1) = (k + 1) + n by omega] at h1
      exact h1.trans (Nat.add_mod_right (k + 1) n)
  rw [← hcc _ _ e1, ← hcc _ _ e2] at hl'
  rw [← hcc _ _ e2] at hyb
  have hl0 : P.IsPathFT l (P.faceSeq (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) 0) y := hl
  have hyF' : P.OnFace (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 (i + 1)) y := by
    obtain ⟨t, rfl⟩ := hyF
    exact ⟨t + n - i, hcc _ _ (by rw [show i + (t + n - i) = t + n by omega, Nat.add_mod_right])⟩
  obtain ⟨X, hXu, hXv, hXj, hXy⟩ := P.ozStep1_core hG hC' hk'n hyF' hyb hl0 hl'
  refine ⟨X, hXu, ?_, ?_, hXy, ?_⟩
  · show P.faceSeq X.u0 X.v0 X.j = _
    rw [hXu, hXv, hXj, hcc _ _ e1]
  · show P.faceSeq X.u0 X.v0 (X.j + 1) = _
    rw [hXu, hXv, hXj, hcc _ _ e2]
  · intro z
    rw [hXu, hXv]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨i + m, (P.oz1_faceSeq_shift u0 v0 i m).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t + n - i, hcc _ _ (by rw [show i + (t + n - i) = t + n by omega, Nat.add_mod_right])⟩
theorem ozStep1_reduce
    (hfin : ∀ Q : PGraph V, Q.verts = P.verts → Q.TwoConnected → ∀ X : Q.OzStep1,
      ∃ L, Q.IsPathFT L (X.c 0) X.y ∧ UsesEdge L (X.c X.j) (X.c (X.j + 1)) ∧
        Q.IsTutte L.toFinset ∧ Q.Controls L.toFinset {z | Q.OnFace X.u0 X.v0 z})
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiIProp Q)
    (h2 : P.TwoConnected) {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} := by
  obtain ⟨n, hC⟩ := P.twoConnected_faceCycle h2 h0
  have hG := ozekiG_of_I_lt P.verts.card hIH
  obtain ⟨m, hm⟩ := hab
  have habadj : P.adj a b := by have := P.dartSeq_adj h0 m; rw [hm] at this; exact this
  have haF : P.OnFace u0 v0 a := ⟨m, by show (P.dartSeq u0 v0 m).1 = a; rw [hm]⟩
  have hbF : P.OnFace u0 v0 b := ⟨m + 1, by show (P.dartSeq u0 v0 m).2 = b; rw [hm]⟩
  have hab : P.DartOnFace u0 v0 a b := ⟨m, hm⟩
  by_cases htriv : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · have hxyadj : P.adj x y := by
      rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact habadj
      · exact P.adj_symm habadj
    have hp : P.IsPathFT [x, y] x y := by
      refine ⟨⟨by simp, List.isChain_pair.2 hxyadj, by simp [hxy], ?_⟩, rfl, rfl⟩
      intro z hz
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact P.adj_mem hxyadj
      · exact P.adj_mem' hxyadj
    have hsmall : ∀ u, (P.att [x, y].toFinset u).card ≤ 2 := fun u =>
      (Finset.card_le_card (P.att_subset _ _)).trans ((List.toFinset_card_le _).trans (by simp))
    refine ⟨[x, y], hp, ?_, fun u _ => (hsmall u).trans (by norm_num), fun u _ _ => hsmall u⟩
    rcases htriv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (List.infix_refl _)
    · exact Or.inr (List.infix_refl _)
  have key : ∀ x' y', P.OnFace u0 v0 x' → P.OnFace u0 v0 y' → y' ≠ a → y' ≠ b →
      ∀ l, P.IsPathFT l x' y' →
      UsesEdge l a b → ∃ L, P.IsPathFT L x' y' ∧ UsesEdge L a b ∧ P.IsTutte L.toFinset ∧
        P.Controls L.toFinset {z | P.OnFace u0 v0 z} := by
    intro x' y' hx' hy' hya hyb l hl hle
    rcases hle with hle | hle
    · obtain ⟨X, hX0, hXj, hXj1, hXy, hXf⟩ := P.ozStep1_oriented hG hC hx' hy' hab hyb hl hle
      obtain ⟨L, hL, hLe, hLt, hLc⟩ := hfin P rfl h2 X
      rw [hX0, hXy] at hL
      rw [hXj, hXj1] at hLe
      exact ⟨L, hL, hLe, hLt, hLc.mono fun z hz => (hXf z).2 hz⟩
    · have h2m : P.mirror.TwoConnected :=
        ⟨h2.1, h2.2.1, fun z hz => (P.mirror.deleteVerts_connected_iff {z}).2
          ((P.deleteVerts_connected_iff {z}).1 (h2.2.2 z hz))⟩
      have h0m : P.mirror.adj v0 u0 := P.adj_symm h0
      obtain ⟨n', hCm⟩ := P.mirror.twoConnected_faceCycle h2m h0m
      have hxm : P.mirror.OnFace v0 u0 x' := (P.mirror_onFace h0m).2 hx'
      have hym : P.mirror.OnFace v0 u0 y' := (P.mirror_onFace h0m).2 hy'
      have habm : P.mirror.DartOnFace v0 u0 b a :=
        (P.mirror_dartOnFace h0m (P.adj_symm habadj)).2 (P.dartOnFace_symm h0 hab)
      obtain ⟨X, hX0, hXj, hXj1, hXy, hXf⟩ := P.mirror.ozStep1_oriented hG hCm hxm hym habm hya hl hle
      obtain ⟨L, hL, hLe, hLt, hLc⟩ := hfin P.mirror rfl h2m X
      rw [hX0, hXy] at hL
      rw [hXj, hXj1] at hLe
      exact ⟨L, hL, hLe.symm, hLt, hLc.mono fun z hz => (hXf z).2 ((P.mirror_onFace h0m).2 hz)⟩
  obtain ⟨l, hl, hle⟩ := hpath
  by_cases hyab : y = a ∨ y = b
  ·
    have hyF : P.OnFace u0 v0 y := by rcases hyab with rfl | rfl; exacts [haF, hbF]
    have hxa : x ≠ a := by
      rintro rfl
      rcases hyab with h | h
      · exact hxy h.symm
      · exact htriv (Or.inl ⟨rfl, h⟩)
    have hxb : x ≠ b := by
      rintro rfl
      rcases hyab with h | h
      · exact htriv (Or.inr ⟨rfl, h⟩)
      · exact hxy h.symm
    obtain ⟨L, hL, hLe, hLt, hLc⟩ :=
      key y x hyF hx hxa hxb l.reverse hl.reverse (usesEdge_reverse.2 hle)
    refine ⟨L.reverse, hL.reverse, hLe.reverse, ?_, ?_⟩
    · rw [List.toFinset_reverse]; exact hLt
    · rw [List.toFinset_reverse]; exact hLc
  · push_neg at hyab
    exact key x y hx hyf hyab.1 hyab.2 l hl hle
end PGraph
end GNW
end

-- === MOD 30: GNW.PlanarOzMDefs ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
public def OzekiIIaProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 : V⦄ ⦃i k j : ℕ⦄, Q.adj u0 v0 → i < k → k < j → Q.SegInj u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 k) (Q.faceSeq u0 v0 j) ∧ Q.faceSeq u0 v0 i ∉ l ∧
      Q.IsTutte (insert (Q.faceSeq u0 v0 i) l.toFinset) ∧
      Q.Controls (insert (Q.faceSeq u0 v0 i) l.toFinset) (Q.faceSeg u0 v0 i j)
public def OzekiIIbProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 z₁ z₂ : V⦄ ⦃i j : ℕ⦄, Q.adj u0 v0 → i < j → Q.SegInj u0 v0 i j →
    Q.OnFace u0 v0 z₁ → Q.OnFace u0 v0 z₂ → z₁ ∉ Q.faceSeg u0 v0 i j → z₂ ∉ Q.faceSeg u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 i) (Q.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      Q.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      Q.Controls (l.toFinset ∪ {z₁, z₂}) (Q.faceSeg u0 v0 i j)
public def IHyp : Prop :=
  ∀ Q : PGraph V, Q.verts.card < P.verts.card → OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q
public structure OzB where
  u0 : V
  v0 : V
  n : ℕ
  hC : P.IsFaceCycle u0 v0 n
  m : ℕ
  ty : ℕ
  hty : m + 2 ≤ ty
  htyn : ty < n
  TH : List V
  hTH : P.IsPathFT TH (P.faceSeq u0 v0 (m + 1)) (P.faceSeq u0 v0 ty)
  hTHA : ∀ z ∈ TH, z ∉ P.outerSeg u0 v0 m
  h2 : P.TwoConnected
  hyx : ¬ (n = m + 3 ∧ ty = m + 2)
namespace OzB
variable {P} (B : P.OzB)
public noncomputable def c (t : ℕ) : V := P.faceSeq B.u0 B.v0 t
public noncomputable def y : V := B.c B.ty
public noncomputable def A : Finset V := P.outerSeg B.u0 B.v0 B.m
public noncomputable def Tset : Finset V := B.TH.toFinset
public noncomputable def S0 : Finset V := B.A ∪ B.Tset
public def OnC (z : V) : Prop := P.OnFace B.u0 B.v0 z
public noncomputable def Cseg (p q : ℕ) : Finset V := (Finset.Icc p q).image B.c
public def IvOf (u : V) (p q : ℕ) : Prop :=
  p < q ∧ q ≤ B.m ∧ B.c p ∈ P.att B.S0 u ∧ B.c q ∈ P.att B.S0 u ∧
    ∀ t ≤ B.m, B.c t ∈ P.att B.S0 u → p ≤ t ∧ t ≤ q
public noncomputable def W (p q : ℕ) : Finset V :=
  B.Cseg p q ∪ P.verts.filter (fun v => ∃ u ∈ P.verts \ B.S0, ∃ p' q', B.IvOf u p' q' ∧
    p ≤ p' ∧ q' ≤ q ∧ (v ∈ P.comp B.S0 u ∨ v ∈ P.att B.S0 u))
public def MaxIv (p q : ℕ) : Prop :=
  (∃ u ∈ P.verts \ B.S0, B.IvOf u p q) ∧
    ∀ u ∈ P.verts \ B.S0, ∀ p' q', B.IvOf u p' q' → p' ≤ p → q ≤ q' → p' = p ∧ q' = q
public noncomputable def SI (p q : ℕ) : Finset V := B.W p q ∩ B.Tset
public noncomputable def Bstar (p q : ℕ) (hW : B.W p q ⊆ P.verts) : PGraph V :=
  P.restrict (P.indData (B.W p q) hW)
end OzB
public structure OzS where
  B : P.OzB
  tw : ℕ
  htw1 : B.m + 1 ≤ tw
  htw2 : tw < B.n
  htw3 : B.c tw ∈ B.TH
  hmax : ∀ t, tw < t → t < B.n → ∀ l : List V, P.IsPathFT l (B.c (B.m + 1)) B.y →
    (∀ z ∈ l, z ∉ B.A) → B.c t ∉ l
  hT3 : ∀ u ∈ P.verts \ B.S0, (P.att B.S0 u ∩ B.Tset).card ≤ 3
  hT2 : ∀ u ∈ P.verts \ B.S0,
    (∃ v ∈ P.comp B.S0 u, B.OnC v ∨ ∃ a ∈ B.A, P.adj v a) → (P.att B.S0 u ∩ B.Tset).card ≤ 2
end PGraph
end GNW
end

-- === MOD 31: GNW.PlanarOzekiMainF ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
theorem ozeki_I_twoConnected_F
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q)
    (h2 : P.TwoConnected) {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozStep1_reduce (fun Q hQ _ X => X.ozeki_fin (fun Q' hQ' => hIH Q' (hQ ▸ hQ')))
    (fun Q h => (hIH Q h).1) h2 h0 hx hy hyf hxy hab hpath
end PGraph
end GNW
end

-- === MOD 32: GNW.PlanarOzekiMain ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
theorem ozeki_I_twoConnected
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q)
    (h2 : P.TwoConnected) {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozeki_I_twoConnected_F hIH h2 h0 hx hy hyf hxy hab hpath
end PGraph
end GNW
end

-- === MOD 33: GNW.PlanarOzeki ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
theorem ozekiG_step (Q : PGraph V)
    (hIH : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card →
      OzekiGProp Q' ∧ OzekiIIaProp Q' ∧ OzekiIIbProp Q') : OzekiGProp Q := by
  have hIH' : ∀ Q' : PGraph V, Q'.verts.card < Q.verts.card →
      OzekiIProp Q' ∧ OzekiIIaProp Q' ∧ OzekiIIbProp Q' :=
    fun Q' h => ⟨ozekiI_of_G (hIH Q' h).1, (hIH Q' h).2⟩
  refine ozekiG_step' Q (fun h2 => ?_) (fun Q' h => (hIH Q' h).1)
  intro u0 v0 x y a b h0 hx hy hyf hxy hab hp
  exact Q.ozeki_I_twoConnected hIH' h2 h0 hx hy hyf hxy hab hp
theorem ozeki_all (Q : PGraph V) : OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q := by
  suffices key : ∀ n, ∀ Q : PGraph V, Q.verts.card = n →
      OzekiGProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q from key _ Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hG : ∀ Q : PGraph V, Q.verts.card = n → OzekiGProp Q := fun Q hQ =>
      ozekiG_step Q (fun Q' hQ' => ih _ (by omega) Q' rfl)
    intro Q hQ
    have hI : ∀ Q' : PGraph V, Q'.verts.card ≤ Q.verts.card → OzekiIProp Q' := by
      intro Q' hle
      rcases lt_or_eq_of_le hle with h | h
      · exact ozekiI_of_G (ih _ (by omega) Q' rfl).1
      · exact ozekiI_of_G (hG Q' (by omega))
    refine ⟨hG Q hQ, ?_, ?_⟩
    · intro u0 v0 i k j h0 hik hkj hseg
      exact Q.ozeki_IIa_of_I hI h0 hik hkj hseg
    · intro u0 v0 z₁ z₂ i j h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q
      exact Q.ozeki_IIb_of_I hI h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q
theorem ozeki_I {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  (P.ozeki_all).1.apply (OzReq.edge a b) h0 hx hy hyf hxy hab hpath
theorem ozeki_I0 {u0 v0 x y : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hreach : P.ReachIn ↑P.verts x y) :
    ∃ l, P.IsPathFT l x y ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} := by
  have hxv : x ∈ P.verts := by
    obtain ⟨n, rfl⟩ := hx; exact P.adj_mem (P.adj_faceSeq h0 n)
  obtain ⟨l0, hl0, -⟩ := P.exists_isPathFT_of_reachIn hreach hxv hxv
  obtain ⟨l, hl, -, ht, hc⟩ :=
    (P.ozeki_all).1.apply OzReq.none h0 hx hy hyf hxy trivial ⟨l0, hl0, trivial⟩
  exact ⟨l, hl, ht, hc⟩
theorem ozeki_I_vertex {u0 v0 x y w : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hw : P.OnFace u0 v0 w)
    (hpath : ∃ l, P.IsPathFT l x y ∧ w ∈ l) :
    ∃ l, P.IsPathFT l x y ∧ w ∈ l ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  (P.ozeki_all).1.apply (OzReq.vert w) h0 hx hy hyf hxy hw hpath
theorem ozeki_IIa {u0 v0 : V} (h0 : P.adj u0 v0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hseg : P.SegInj u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 k) (P.faceSeq u0 v0 j) ∧ P.faceSeq u0 v0 i ∉ l ∧
      P.IsTutte (insert (P.faceSeq u0 v0 i) l.toFinset) ∧
      P.Controls (insert (P.faceSeq u0 v0 i) l.toFinset) (P.faceSeg u0 v0 i j) :=
  (P.ozeki_all).2.1 h0 hik hkj hseg
theorem ozeki_IIb {u0 v0 z₁ z₂ : V} (h0 : P.adj u0 v0) {i j : ℕ} (hij : i < j)
    (hseg : P.SegInj u0 v0 i j) (hz₁ : P.OnFace u0 v0 z₁) (hz₂ : P.OnFace u0 v0 z₂)
    (hz₁Q : z₁ ∉ P.faceSeg u0 v0 i j) (hz₂Q : z₂ ∉ P.faceSeg u0 v0 i j) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 i) (P.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      P.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      P.Controls (l.toFinset ∪ {z₁, z₂}) (P.faceSeg u0 v0 i j) :=
  (P.ozeki_all).2.2 h0 hij hseg hz₁ hz₂ hz₁Q hz₂Q
end PGraph
end GNW
end

-- === MOD 34: GNW.PlanarTutte ===
section
open Classical
namespace GNW
namespace PGraph
variable {V : Type*} (P : PGraph V)
public def adjInGraph (A : Set V) : SimpleGraph V where
  Adj := P.adjIn A
  symm := ⟨fun _ _ h => ⟨P.adj_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => P.adj_irrefl a h.1⟩
lemma adjInGraph_support_mem {A : Set V} {a b : V} (p : (P.adjInGraph A).Walk a b) (ha : a ∈ A) :
    ∀ z ∈ p.support, z ∈ A := by
  induction p with
  | nil =>
    intro z hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | cons h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih h.2.2 z hz
theorem pathFT_of_reachIn {A : Set V} (hA : ∀ z ∈ A, z ∈ P.verts) {u v : V} (hu : u ∈ A)
    (h : P.ReachIn A u v) : ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∈ A := by
  have hr : (P.adjInGraph A).Reachable u v := by
    rw [SimpleGraph.reachable_iff_reflTransGen]; exact h
  obtain ⟨p⟩ := hr
  have hmem := P.adjInGraph_support_mem p.bypass hu
  refine ⟨p.bypass.support, ⟨⟨p.bypass.support_ne_nil, ?_, ?_, fun z hz => hA z (hmem z hz)⟩, ?_, ?_⟩,
    hmem⟩
  · exact p.bypass.isChain_adj_support.imp (fun _ _ h => h.1)
  · exact (SimpleGraph.Walk.isPath_def _).1 p.bypass_isPath
  · rw [List.head?_eq_some_head p.bypass.support_ne_nil, SimpleGraph.Walk.head_support]
  · rw [List.getLast?_eq_some_getLast p.bypass.support_ne_nil, SimpleGraph.Walk.getLast_support]
theorem pathFT_avoid {Z : Finset V} (hc : (P.deleteVerts Z).Connected) {u v : V}
    (hu : u ∈ P.verts) (hv : v ∈ P.verts) (huZ : u ∉ Z) (hvZ : v ∉ Z) :
    ∃ l, P.IsPathFT l u v ∧ ∀ z ∈ l, z ∉ Z := by
  have hu' : u ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hu, huZ⟩
  have hv' : v ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hv, hvZ⟩
  obtain ⟨l, ⟨⟨hne, hch, hnd, hvs⟩, hh, hl⟩, -⟩ :=
    (P.deleteVerts Z).pathFT_of_reachIn (A := ↑(P.deleteVerts Z).verts) (fun z hz => hz) hu'
      (hc u hu' v hv')
  have hvs' : ∀ z ∈ l, z ∈ P.verts \ Z := hvs
  refine ⟨l, ⟨⟨hne, hch.imp (fun _ _ h => h.1), hnd, fun z hz => (Finset.mem_sdiff.1 (hvs' z hz)).1⟩,
    hh, hl⟩, fun z hz => (Finset.mem_sdiff.1 (hvs' z hz)).2⟩
lemma isPathFT_pair {x y : V} (h : P.adj x y) : P.IsPathFT [x, y] x y := by
  refine ⟨⟨List.cons_ne_nil _ _, List.isChain_pair.2 h, ?_, ?_⟩, rfl, rfl⟩
  · simp [P.adj_ne h]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact P.adj_mem h
    · exact P.adj_mem' h
lemma dartSeq_adj_of_adj {u v : V} (h : P.adj u v) (n : ℕ) :
    P.adj (P.dartSeq u v n).1 (P.dartSeq u v n).2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.rot_adj (P.adj_symm ih)
theorem exists_adj_not_mem_of_kconn {k : ℕ} (hk : P.KConnected k) {Z : Finset V} (hZ : Z.card < k)
    {x : V} (hx : x ∈ P.verts) (hxZ : x ∉ Z) : ∃ w, P.adj x w ∧ w ∉ Z := by
  have hcard : (insert x Z).card < P.verts.card := by
    have := Finset.card_insert_le x Z
    have := hk.1
    omega
  obtain ⟨w0, hw0, hw0'⟩ : ∃ w0 ∈ P.verts, w0 ∉ insert x Z := by
    by_contra hcon
    have hsub : P.verts ⊆ insert x Z := fun w hw => by
      by_contra h; exact hcon ⟨w, hw, h⟩
    have := Finset.card_le_card hsub
    omega
  rw [Finset.mem_insert, not_or] at hw0'
  have hx' : x ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hx, hxZ⟩
  have hw' : w0 ∈ (P.deleteVerts Z).verts := Finset.mem_sdiff.2 ⟨hw0, hw0'.2⟩
  rcases Relation.ReflTransGen.cases_head (hk.2 Z hZ x hx' w0 hw') with h | ⟨c, hc, -⟩
  · exact absurd h.symm hw0'.1
  · exact ⟨c, hc.1.1, hc.1.2.2⟩
theorem twoConnected_of_kconn {k : ℕ} (hk : P.KConnected k) (hk2 : 2 ≤ k) : P.TwoConnected := by
  refine ⟨by have := hk.1; omega, ?_, fun z _ => hk.2 {z} (by rw [Finset.card_singleton]; omega)⟩
  intro u hu v hv
  have hu' : u ∈ (P.deleteVerts ∅).verts := Finset.mem_sdiff.2 ⟨hu, Finset.notMem_empty u⟩
  have hv' : v ∈ (P.deleteVerts ∅).verts := Finset.mem_sdiff.2 ⟨hv, Finset.notMem_empty v⟩
  refine Relation.ReflTransGen.mono ?_ _ _ (hk.2 ∅ (by rw [Finset.card_empty]; omega) u hu' v hv')
  intro a b hab
  have ha : a ∈ P.verts \ ∅ := hab.2.1
  have hb : b ∈ P.verts \ ∅ := hab.2.2
  exact ⟨hab.1.1, (Finset.mem_sdiff.1 ha).1, (Finset.mem_sdiff.1 hb).1⟩
lemma rot_iterate_of_rot_rot {x y : V} (h : P.rot x (P.rot x y) = y) (n : ℕ) :
    (P.rot x)^[n] y = y ∨ (P.rot x)^[n] y = P.rot x y := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h' | h'
    · right; rw [h']
    · left; rw [h', h]
theorem rot_ne_of_kconn {k : ℕ} (hk : P.KConnected k) (hk3 : 3 ≤ k) {x y : V} (hx : x ∈ P.verts)
    (hxy : P.adj x y) : P.rot x y ≠ y ∧ P.rot x (P.rot x y) ≠ y := by
  have hxy' : x ≠ y := P.adj_ne hxy
  have hxr : x ≠ P.rot x y := P.adj_ne (P.rot_adj hxy)
  constructor
  · intro h
    obtain ⟨w, hw, hwZ⟩ := P.exists_adj_not_mem_of_kconn hk (Z := {y}) (by rw [Finset.card_singleton]; omega) hx
      (by simpa using hxy')
    have hit : ∀ m, (P.rot x)^[m] y = y := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, h]
    obtain ⟨n, hn⟩ := P.rot_orbit hxy hw
    rw [hit] at hn
    exact hwZ (by simp [hn])
  · intro h
    have hZ : ({y, P.rot x y} : Finset V).card < k := by
      have := Finset.card_insert_le y {P.rot x y}
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨w, hw, hwZ⟩ := P.exists_adj_not_mem_of_kconn hk hZ hx (by simp [hxy', hxr])
    obtain ⟨n, hn⟩ := P.rot_orbit hxy hw
    rcases P.rot_iterate_of_rot_rot h n with h' | h'
    · exact hwZ (by simp [← hn, h'])
    · exact hwZ (by simp [← hn, h'])
lemma faceCycle_backPath {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (hn : 4 ≤ n) :
    ∃ l, P.IsPathFT l (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 1) ∧
      UsesEdge l (P.faceSeq u0 v0 2) (P.faceSeq u0 v0 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨h0, -, hper, hinj⟩ := hC
  set c := P.faceSeq u0 v0 with hcdef
  have hcadj : ∀ t, P.adj (c t) (c (t + 1)) := P.adj_faceSeq h0
  have hcn : c (k + 4) = c 0 := by
    show (P.dartSeq u0 v0 (k + 4)).1 = (P.dartSeq u0 v0 0).1
    rw [hper]; rfl
  have hchain : ∀ m s, (List.range' s m).IsChain (fun a b => P.adj (c a) (c b)) := by
    intro m
    induction m with
    | zero => intro s; exact List.IsChain.nil
    | succ m ih =>
      intro s
      cases m with
      | zero => exact List.isChain_singleton _
      | succ m => exact List.isChain_cons_cons.2 ⟨hcadj s, ih (s + 1)⟩
  set F := (List.range' 1 (k + 4)).map c with hF
  have hFpath : P.IsPathFT F (c 1) (c 0) := by
    refine ⟨⟨by simp [hF], ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hF, List.isChain_map]; exact hchain _ _
    · rw [hF, List.nodup_map_iff_inj_on List.nodup_range']
      intro x hx y hy e
      rw [List.mem_range'_1] at hx hy
      rcases Nat.lt_or_ge x (k + 4) with h1 | h1 <;> rcases Nat.lt_or_ge y (k + 4) with h2 | h2
      · exact hinj x y h1 h2 e
      · have hy' : y = k + 4 := by omega
        rw [hy', hcn] at e
        have := hinj x 0 h1 (by omega) e; omega
      · have hx' : x = k + 4 := by omega
        rw [hx', hcn] at e
        have := hinj 0 y (by omega) h2 e; omega
      · omega
    · intro z hz
      rw [hF, List.mem_map] at hz
      obtain ⟨t, -, rfl⟩ := hz
      exact P.adj_mem (hcadj t)
    · rw [hF]; rfl
    · rw [hF, List.getLast?_map, List.getLast?_range', if_neg (by omega)]
      show some (c (1 + (k + 4) - 1)) = some (c 0)
      rw [show 1 + (k + 4) - 1 = k + 4 by omega, hcn]
  refine ⟨F.reverse, hFpath.reverse, usesEdge_reverse.2 (Or.inl ⟨[c 1], ?_, ?_⟩)⟩
  · exact List.map c (List.range' 4 (k + 1))
  · rw [hF]; rfl
lemma tuttePath_of_faceCycle4 {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n) (hn : 4 ≤ n) :
    ∃ T, P.IsPathFT T (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 1) ∧ P.IsTutte T.toFinset ∧
      ∀ t, t < 4 → P.faceSeq u0 v0 t ∈ T := by
  obtain ⟨l, hl, hle⟩ := P.faceCycle_backPath hC hn
  have h01 : P.faceSeq u0 v0 0 ≠ P.faceSeq u0 v0 1 := fun e => by
    have := hC.2.2.2 0 1 (by omega) (by omega) e; omega
  obtain ⟨T, hT, hTe, hTt, -⟩ := P.ozeki_I hC.1 ⟨0, rfl⟩ (P.adj_mem' (P.adj_faceSeq hC.1 0))
    ⟨1, rfl⟩ h01 ⟨2, rfl⟩ ⟨l, hl, hle⟩
  refine ⟨T, hT, hTt, fun t ht => ?_⟩
  interval_cases t
  · exact hT.first_mem
  · exact hT.last_mem
  · exact hTe.mem_left
  · exact hTe.mem_right
lemma hamPath_finish (h4 : P.KConnected 4) {T : List V} {x y : V} (hT : P.IsPathFT T x y)
    (hyx : P.adj y x) (hTt : P.IsTutte T.toFinset) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hd : d ∈ T) :
    ∃ T : List V, ∃ x y, P.IsPathFT T x y ∧ P.adj y x ∧ T.toFinset = P.verts ∧
      P.verts.card ≤ T.length := by
  have hsub : ({a, b, c, d} : Finset V) ⊆ T.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
    all_goals simp [hab, hac, had, hbc, hbd]
  have hTall := P.tutte_four_connected_all h4 (S := T.toFinset)
    (fun z hz => hT.mem_verts (List.mem_toFinset.1 hz))
    (by rw [← hcard4]; exact Finset.card_le_card hsub) hTt
  refine ⟨T, x, y, hT, hyx, hTall, ?_⟩
  rw [← hTall]; exact List.toFinset_card_le T
lemma subRot_first {K : V → V → Prop} {v u : V} (h : K v (P.rot v u)) :
    P.subRot K v u = P.rot v u := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨1, Nat.one_pos, by simpa using h⟩
  unfold subRot
  rw [dif_pos hex]
  have : Nat.find hex = 1 :=
    le_antisymm (Nat.find_min' hex ⟨Nat.one_pos, by simpa using h⟩) (Nat.find_spec hex).1
  rw [this]; rfl
lemma subRot_second {K : V → V → Prop} {v u : V} (h1 : ¬ K v (P.rot v u))
    (h2 : K v (P.rot v (P.rot v u))) : P.subRot K v u = P.rot v (P.rot v u) := by
  have hex : ∃ k, 0 < k ∧ K v ((P.rot v)^[k] u) := ⟨2, by norm_num, by simpa using h2⟩
  unfold subRot
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ 2 := Nat.find_min' hex ⟨by norm_num, by simpa using h2⟩
  have : Nat.find hex = 2 := by
    by_contra hne
    have h1' : Nat.find hex = 1 := by omega
    rw [h1'] at hs
    exact h1 (by simpa using hs.2)
  rw [this]; rfl
lemma deleteEdge_adjIn_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) :
    (P.deleteEdge a b).adjIn ↑(P.verts \ S) = P.adjIn ↑(P.verts \ S) := by
  ext x y
  unfold adjIn
  constructor
  · rintro ⟨h, hx, hy⟩; exact ⟨h.1, hx, hy⟩
  · rintro ⟨h, hx, hy⟩
    refine ⟨⟨h, ?_⟩, hx, hy⟩
    have hxS : x ∉ S := (Finset.mem_sdiff.1 hx).2
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hxS ha
    · exact hxS hb
lemma deleteEdge_comp_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) (u : V) :
    (P.deleteEdge a b).comp S u = P.comp S u := by
  ext w
  rw [mem_comp, mem_comp]
  have hv : (P.deleteEdge a b).verts = P.verts := rfl
  rw [hv]
  unfold ReachIn
  rw [P.deleteEdge_adjIn_eq ha hb]
lemma deleteEdge_att_eq {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S) (u : V) :
    (P.deleteEdge a b).att S u = P.att S u := by
  ext p
  rw [mem_att, mem_att, P.deleteEdge_comp_eq ha hb]
  constructor
  · rintro ⟨hp, w, hw, h⟩; exact ⟨hp, w, hw, h.1⟩
  · rintro ⟨hp, w, hw, h⟩
    refine ⟨hp, w, hw, h, ?_⟩
    have hwS := P.not_mem_of_mem_comp hw
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact hwS ha
    · exact hwS hb
lemma isTutte_of_deleteEdge {a b : V} {S : Finset V} (ha : a ∈ S) (hb : b ∈ S)
    (h : (P.deleteEdge a b).IsTutte S) : P.IsTutte S := by
  intro u hu
  have := h u hu
  rwa [P.deleteEdge_att_eq ha hb] at this
theorem exists_hamPath_of_kconn4 (h4 : P.KConnected 4) :
    ∃ T : List V, ∃ x y, P.IsPathFT T x y ∧ P.adj y x ∧ T.toFinset = P.verts ∧
      P.verts.card ≤ T.length := by
  have h2 := P.twoConnected_of_kconn h4 (by norm_num)
  by_cases hbig : ∃ u v n, P.IsFaceCycle u v n ∧ 4 ≤ n
  ·
    obtain ⟨u, v, n, hC, hn⟩ := hbig
    obtain ⟨T, hT, hTt, hTm⟩ := P.tuttePath_of_faceCycle4 hC hn
    have hne : ∀ i j, i < 4 → j < 4 → i ≠ j → P.faceSeq u v i ≠ P.faceSeq u v j :=
      fun i j hi hj hij e => hij (hC.2.2.2 i j (by omega) (by omega) e)
    exact P.hamPath_finish h4 hT (P.adj_symm (P.adj_faceSeq hC.1 0)) hTt
      (hne 0 1 (by omega) (by omega) (by omega)) (hne 0 2 (by omega) (by omega) (by omega))
      (hne 0 3 (by omega) (by omega) (by omega)) (hne 1 2 (by omega) (by omega) (by omega))
      (hne 1 3 (by omega) (by omega) (by omega)) (hne 2 3 (by omega) (by omega) (by omega))
      (hTm 0 (by omega)) (hTm 1 (by omega)) (hTm 2 (by omega)) (hTm 3 (by omega))
  ·
    push_neg at hbig
    obtain ⟨u, hu⟩ : ∃ x, x ∈ P.verts := Finset.card_pos.1 (by have := h4.1; omega)
    obtain ⟨v, huv, -⟩ :=
      P.exists_adj_not_mem_of_kconn h4 (Z := ∅) (by simp) hu (Finset.notMem_empty u)
    obtain ⟨n1, hC1⟩ := P.twoConnected_faceCycle h2 huv
    obtain ⟨n2, hC2⟩ := P.twoConnected_faceCycle h2 (P.adj_symm huv)
    have hn1 : n1 = 3 := by have := hbig _ _ _ hC1; have := hC1.2.1; omega
    have hn2 : n2 = 3 := by have := hbig _ _ _ hC2; have := hC2.2.1; omega
    have hper1 := hC1.2.2.1
    have hper2 := hC2.2.2.1
    rw [hn1] at hper1
    rw [hn2] at hper2
    generalize hw : P.rot v u = w at hper1
    generalize hz : P.rot u v = z at hper2
    have hd1 : P.dartSeq u v 3 = (P.rot w v, P.rot (P.rot w v) w) := by
      show (P.rot (P.rot v u) v, P.rot (P.rot (P.rot v u) v) (P.rot v u)) = _
      rw [hw]
    have hd2 : P.dartSeq v u 3 = (P.rot z u, P.rot (P.rot z u) z) := by
      show (P.rot (P.rot u v) u, P.rot (P.rot (P.rot u v) u) (P.rot u v)) = _
      rw [hz]
    rw [hd1, Prod.mk.injEq] at hper1
    rw [hd2, Prod.mk.injEq] at hper2
    obtain ⟨hwv, hwv2⟩ := hper1
    obtain ⟨hzu, hzu2⟩ := hper2
    rw [hwv] at hwv2
    rw [hzu] at hzu2
    have hvw : P.adj v w := by rw [← hw]; exact P.rot_adj (P.adj_symm huv)
    have hwu : P.adj w u := by rw [← hwv]; exact P.rot_adj (P.adj_symm hvw)
    have huz : P.adj u z := by rw [← hz]; exact P.rot_adj huv
    have hzv : P.adj z v := by rw [← hzu]; exact P.rot_adj (P.adj_symm huz)
    have huv' : u ≠ v := P.adj_ne huv
    have hwu' : w ≠ u := P.adj_ne hwu
    have hvw' : v ≠ w := P.adj_ne hvw
    have huz' : u ≠ z := P.adj_ne huz
    have hzv' : z ≠ v := P.adj_ne hzv
    have hwz : w ≠ z := by
      intro e
      have hdeg := (P.rot_ne_of_kconn h4 (by norm_num) hu huv).2
      rw [hz, ← e, hwv2] at hdeg
      exact hdeg rfl
    set K' : V → V → Prop := fun p q => P.adj p q ∧ ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u))
      with hK'
    have hrot : ∀ p q, (P.deleteEdge u v).rot p q = P.subRot K' p q := fun _ _ => rfl
    have nKuv : ¬ K' u v := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
    have nKvu : ¬ K' v u := fun h => h.2 (Or.inr ⟨rfl, rfl⟩)
    have Kwu : K' w u := ⟨hwu, by
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hwu' h
      · exact hvw' h.symm⟩
    have Kuz : K' u z := ⟨huz, by
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hzv' h
      · exact huv' h⟩
    have Kzv : K' z v := ⟨hzv, by
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact huz' h.symm
      · exact hzv' h⟩
    have Kvw : K' v w := ⟨hvw, by
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact huv' h.symm
      · exact hwu' h⟩
    have r1 : (P.deleteEdge u v).rot u w = z := by
      rw [hrot, P.subRot_second (by rw [hwv2]; exact nKuv) (by rw [hwv2, hz]; exact Kuz), hwv2, hz]
    have r2 : (P.deleteEdge u v).rot z u = v := by
      rw [hrot, P.subRot_first (by rw [hzu]; exact Kzv), hzu]
    have r3 : (P.deleteEdge u v).rot v z = w := by
      rw [hrot, P.subRot_second (by rw [hzu2]; exact nKvu) (by rw [hzu2, hw]; exact Kvw), hzu2, hw]
    have r4 : (P.deleteEdge u v).rot w v = u := by
      rw [hrot, P.subRot_first (by rw [hwv]; exact Kwu), hwv]
    have e1 : (P.deleteEdge u v).dartSeq w u 1 = (u, z) := by
      rw [dartSeq_succ]; dsimp only [dartSeq]; rw [r1]
    have e2 : (P.deleteEdge u v).dartSeq w u 2 = (z, v) := by
      rw [dartSeq_succ, e1]; dsimp only; rw [r2]
    have e3 : (P.deleteEdge u v).dartSeq w u 3 = (v, w) := by
      rw [dartSeq_succ, e2]; dsimp only; rw [r3]
    have e4 : (P.deleteEdge u v).dartSeq w u 4 = (w, u) := by
      rw [dartSeq_succ, e3]; dsimp only; rw [r4]
    have f0 : (P.deleteEdge u v).faceSeq w u 0 = w := rfl
    have f1 : (P.deleteEdge u v).faceSeq w u 1 = u := by
      show ((P.deleteEdge u v).dartSeq w u 1).1 = u; rw [e1]
    have f2 : (P.deleteEdge u v).faceSeq w u 2 = z := by
      show ((P.deleteEdge u v).dartSeq w u 2).1 = z; rw [e2]
    have f3 : (P.deleteEdge u v).faceSeq w u 3 = v := by
      show ((P.deleteEdge u v).dartSeq w u 3).1 = v; rw [e3]
    have hCQ : (P.deleteEdge u v).IsFaceCycle w u 4 := by
      refine ⟨Kwu, by norm_num, e4, ?_⟩
      intro i j hi hj e
      interval_cases i <;> interval_cases j <;> simp only [f0, f1, f2, f3] at e <;>
        first
        | rfl
        | exact (hwu' e).elim | exact (hwu' e.symm).elim
        | exact (hwz e).elim | exact (hwz e.symm).elim
        | exact (hvw' e).elim | exact (hvw' e.symm).elim
        | exact (huz' e).elim | exact (huz' e.symm).elim
        | exact (huv' e).elim | exact (huv' e.symm).elim
        | exact (hzv' e).elim | exact (hzv' e.symm).elim
    obtain ⟨T, hT, hTt, hTm⟩ := (P.deleteEdge u v).tuttePath_of_faceCycle4 hCQ le_rfl
    rw [f0, f1] at hT
    have hwT := hTm 0 (by omega)
    have huT := hTm 1 (by omega)
    have hzT := hTm 2 (by omega)
    have hvT := hTm 3 (by omega)
    rw [f0] at hwT
    rw [f1] at huT
    rw [f2] at hzT
    rw [f3] at hvT
    have hTP := ((P.deleteEdge_isPathFT_iff u v).1 hT).1
    have hTtP := P.isTutte_of_deleteEdge (List.mem_toFinset.2 huT) (List.mem_toFinset.2 hvT) hTt
    exact P.hamPath_finish h4 hTP (P.adj_symm hwu) hTtP hwu' hwz hvw'.symm huz' huv' hzv'
      hwT huT hzT hvT
theorem kconn_of_isKVertexConnected [Fintype V] {G : SimpleGraph V} (hv : P.verts = Finset.univ)
    (ha : ∀ u v, P.adj u v ↔ G.Adj u v) {k : ℕ} (hk : G.IsKVertexConnected k) :
    P.KConnected k := by
  obtain ⟨hcard, hconn⟩ := hk
  refine ⟨?_, ?_⟩
  · rw [hv, Finset.card_univ]
    rw [ENat.card_eq_coe_fintype_card] at hcard
    exact_mod_cast hcard
  · intro Z hZ u hu v hv'
    have hS : (↑Z : Set V).encard < k := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hZ
    have hc := hconn (↑Z) hS
    have hu2 : u ∈ P.verts \ Z := hu
    have hv2 : v ∈ P.verts \ Z := hv'
    have huZ : u ∈ (↑Z : Set V)ᶜ := (Finset.mem_sdiff.1 hu2).2
    have hvZ : v ∈ (↑Z : Set V)ᶜ := (Finset.mem_sdiff.1 hv2).2
    have hr := hc.preconnected ⟨u, huZ⟩ ⟨v, hvZ⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    refine Relation.ReflTransGen.lift Subtype.val ?_ _ _ hr
    intro a b hab
    have hmem : ∀ c : ((↑Z : Set V)ᶜ : Set V), (c : V) ∈ P.verts \ Z := fun c =>
      Finset.mem_sdiff.2 ⟨by rw [hv]; exact Finset.mem_univ _, c.2⟩
    exact ⟨⟨(ha _ _).2 hab, a.2, b.2⟩, hmem a, hmem b⟩
end PGraph
theorem walk_edge_not_mem_of_isPath {W : Type*} {G : SimpleGraph W} {a b : W} (p : G.Walk a b)
    (hp : p.IsPath) (hl : 2 ≤ p.length) : s(b, a) ∉ p.edges := by
  cases p with
  | nil => simp at hl
  | @cons _ c _ h p' =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    rintro (he | he)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact h.ne rfl
      · have h0 := SimpleGraph.Walk.nil_iff_length_eq.1 (SimpleGraph.Walk.isPath_iff_nil.1 hp.1)
        rw [SimpleGraph.Walk.length_cons, h0] at hl
        omega
    · exact hp.2 (p'.snd_mem_support_of_mem_edges he)
private lemma isHamiltonianCycle_iff_isCycle_and_forall_mem_support_m34 {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} (p : G.Walk u u) :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ ∀ v, v ∈ p.support := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine and_congr_right fun hc => ⟨fun h v => List.mem_of_mem_tail (List.count_pos_iff.mp (by rw [h v]; omega)), fun h v => ?_⟩
  have hnd : p.support.tail.Nodup := hc.support_nodup
  have hmem : v ∈ p.support.tail := by
    have hv := h v
    cases p with
    | nil => exact (hc.ne_nil rfl).elim
    | cons hadj q =>
      rw [SimpleGraph.Walk.support_cons] at hv
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      rcases List.mem_cons.mp hv with rfl | hq
      · exact SimpleGraph.Walk.end_mem_support q
      · exact hq
  exact List.count_eq_one_of_mem hnd hmem
theorem tutte_hamiltonian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h4 : G.IsKVertexConnected 4) (hp : G.IsPlanar) : G.IsHamiltonian := by
  obtain ⟨P, hv, ha⟩ := pgraph_of_planar G hp
  have hk := P.kconn_of_isKVertexConnected hv ha h4
  obtain ⟨T, x, y, ⟨⟨hne, hch, hnd, -⟩, hhd, hlt⟩, hyx, hall, hlen'⟩ := P.exists_hamPath_of_kconn4 hk
  intro _
  have hchG : T.IsChain G.Adj := hch.imp (fun a b h => (ha a b).1 h)
  have hhead : T.head hne = x := by
    rw [List.head?_eq_some_head hne] at hhd; exact Option.some.inj hhd
  have hlast : T.getLast hne = y := by
    rw [List.getLast?_eq_some_getLast hne] at hlt; exact Option.some.inj hlt
  let W := SimpleGraph.Walk.ofSupport T hne hchG
  have hGyx : G.Adj (T.getLast hne) (T.head hne) := by
    rw [hhead, hlast]; exact (ha y x).1 hyx
  have hmem : ∀ v, v ∈ T := fun v => by
    have h1 : v ∈ P.verts := by rw [hv]; simp
    rw [← hall] at h1
    simpa using h1
  have hlen : 4 < T.length := by
    have := hk.1
    omega
  refine ⟨T.getLast hne, SimpleGraph.Walk.cons hGyx W, ?_⟩
  rw [isHamiltonianCycle_iff_isCycle_and_forall_mem_support_m34]
  have hWp : W.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]; exact hnd
  refine ⟨?_, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hWp, walk_edge_not_mem_of_isPath W hWp ?_⟩
    rw [SimpleGraph.Walk.length_ofSupport]; omega
  · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_ofSupport]
    exact List.mem_cons_of_mem _ (hmem v)
end GNW
end

-- === MOD 35: GNW.TorusHomologyBasic ===
section
open Equiv Function
namespace GNW
public def det (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1
lemma det_add_right (x y z : ℤ × ℤ) : det x (y + z) = det x y + det x z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring
lemma det_add_left (x y z : ℤ × ℤ) : det (x + y) z = det x z + det y z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring
lemma det_neg_right (x y : ℤ × ℤ) : det x (-y) = - det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
lemma det_neg_left (x y : ℤ × ℤ) : det (-x) y = - det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
lemma det_sub_right (x y z : ℤ × ℤ) : det x (y - z) = det x y - det x z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
lemma det_zero_right (x : ℤ × ℤ) : det x 0 = 0 := by simp [det]
lemma det_zero_left (x : ℤ × ℤ) : det 0 x = 0 := by simp [det]
lemma det_sum_right {ι : Type*} (s : Finset ι) (x : ℤ × ℤ) (f : ι → ℤ × ℤ) :
    det x (∑ i ∈ s, f i) = ∑ i ∈ s, det x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_right, ih]
lemma det_self (x : ℤ × ℤ) : det x x = 0 := by simp only [det]; ring
section Potential
variable {D : Type*} [Fintype D] [DecidableEq D] {A : Type*} [AddCommGroup A]
omit [Fintype D] [DecidableEq D] in
lemma potential_pow {π : Perm D} {h G : D → A} (hG : ∀ d, G (π d) = G d + h d) (k : ℕ)
    (d : D) : G ((π ^ k) d) = G d + ∑ j ∈ Finset.range k, h ((π ^ j) d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, hG, ih, Finset.sum_range_succ, add_assoc]
omit [Fintype D] [DecidableEq D] in
lemma potential_pow' {π : Perm D} {h G : D → A} (hG : ∀ d, G (π d) = G d + h (π d)) (k : ℕ)
    (d : D) : G ((π ^ k) d) = G d + ∑ j ∈ Finset.range k, h ((π ^ (j + 1)) d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, hG, ih, Finset.sum_range_succ, add_assoc, ← Perm.mul_apply,
      ← pow_succ']
theorem exists_potential (π : Perm D) (h : D → A)
    (hsum : ∀ d, ∑ x ∈ Finset.univ.filter (fun x => π.SameCycle d x), h x = 0) :
    ∃ G : D → A, ∀ d, G (π d) = G d + h d := by
  classical
  let b : D → D := fun d => (Quotient.mk (Perm.SameCycle.setoid π) d).out
  have hb : ∀ d, π.SameCycle (b d) d := fun d =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid π) d))
  have hbπ : ∀ d, b (π d) = b d := by
    intro d
    show (Quotient.mk (Perm.SameCycle.setoid π) (π d)).out =
      (Quotient.mk (Perm.SameCycle.setoid π) d).out
    congr 1
    exact Quotient.sound (Perm.SameCycle.refl π d).apply_right.symm
  have hex : ∀ d, ∃ k : ℕ, (π ^ k) (b d) = d := fun d => (hb d).exists_nat_pow_eq
  let k : D → ℕ := fun d => Nat.find (hex d)
  have hk : ∀ d, (π ^ k d) (b d) = d := fun d => Nat.find_spec (hex d)
  have hkmin : ∀ d m, m < k d → (π ^ m) (b d) ≠ d := fun d m hm => Nat.find_min (hex d) hm
  refine ⟨fun d => ∑ j ∈ Finset.range (k d), h ((π ^ j) (b d)), fun d => ?_⟩
  simp only
  rw [hbπ]
  set β := b d with hβ
  set K := k d with hK
  by_cases hd : π d = β
  ·
    have hk0 : k (π d) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.find_min' (hex (π d))
      show (π ^ 0) (b (π d)) = π d
      rw [pow_zero, Perm.one_apply, hbπ, hd]
    rw [hk0, Finset.sum_range_zero]
    have hper : (π ^ (K + 1)) β = β := by
      rw [pow_succ', Perm.mul_apply, hk d, hd]
    have hinj : Set.InjOn (fun j => (π ^ j) β) (Finset.range (K + 1) : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      have key : ∀ i j, i < j → j < K + 1 → (π ^ i) β = (π ^ j) β → False := by
        intro i j hij' hj' heq
        obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hij'
        have h1 : (π ^ (p + 1)) β = β := by
          have : (π ^ i) ((π ^ (p + 1)) β) = (π ^ i) β := by
            have e : i + (p + 1) = i + p + 1 := by omega
            rw [← Perm.mul_apply, ← pow_add, e, ← heq]
          exact (π ^ i).injective this
        have h2 : (π ^ (K - (p + 1))) β = d := by
          have : (π ^ K) β = (π ^ (K - (p + 1))) ((π ^ (p + 1)) β) := by
            rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
          rw [h1] at this; rw [← this]; exact hk d
        exact hkmin d _ (by omega) h2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact key i j hlt hj hij
      · exact key j i hlt hi hij.symm
    have himage : (Finset.range (K + 1)).image (fun j => (π ^ j) β) =
        Finset.univ.filter (fun x => π.SameCycle d x) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨j, -, rfl⟩
        exact (hb d).symm.trans ⟨j, by simp [hβ]⟩
      · intro hx
        obtain ⟨m, hm⟩ := ((hb d).trans hx).exists_nat_pow_eq
        refine ⟨m % (K + 1), Nat.mod_lt _ (Nat.succ_pos _), ?_⟩
        rw [← hm]
        conv_rhs => rw [← Nat.div_add_mod m (K + 1)]
        rw [pow_add, Perm.mul_apply, pow_mul]
        have : ∀ q : ℕ, ((π ^ (K + 1)) ^ q) ((π ^ (m % (K + 1))) β) = (π ^ (m % (K + 1))) β := by
          intro q
          induction q with
          | zero => simp
          | succ q ihq =>
            rw [pow_succ, Perm.mul_apply]
            have : (π ^ (K + 1)) ((π ^ (m % (K + 1))) β) = (π ^ (m % (K + 1))) β := by
              rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper]
            rw [this, ihq]
        rw [this]
    have hsum' := hsum d
    rw [← himage, Finset.sum_image hinj] at hsum'
    rw [← hsum', Finset.sum_range_succ, hk d]
  ·
    have hk1 : k (π d) = K + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨by rw [hbπ, pow_succ', Perm.mul_apply, hk d], fun m hm => ?_⟩
      rw [hbπ]
      rcases m with _ | m
      · simpa [← hβ] using Ne.symm hd
      · intro hm'
        rw [pow_succ', Perm.mul_apply] at hm'
        exact hkmin d m (by omega) (π.injective hm')
    rw [hk1, Finset.sum_range_succ, hk d]
end Potential
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
public structure TorusCoords where
  ω : D → ℤ × ℤ
  ω_α : ∀ d, ω (M.α d) = -ω d
  ω_face : ∀ F : M.Face, ∑ d ∈ Finset.univ.filter (fun d => M.face d = F), ω d = 0
public def flow (C : Finset D) (d : D) : ℤ :=
  (if d ∈ C then 1 else 0) - (if M.α d ∈ C then 1 else 0)
public def Balanced (C : Finset D) : Prop :=
  ∀ v : M.Vertex, (C.filter fun d => M.vert d = v).card = (C.filter fun d => M.head d = v).card
public def flowN (n : D → ℤ) (d : D) : ℤ := n d - n (M.α d)
public def BalancedN (n : D → ℤ) : Prop :=
  ∀ v : M.Vertex, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d = 0
public def IsCocycle (η : D → ℤ) : Prop :=
  (∀ d, η (M.α d) = -η d) ∧ ∀ F : M.Face, ∑ d ∈ Finset.univ.filter (fun d => M.face d = F), η d = 0
public def ind (C : Finset D) (d : D) : ℤ := if d ∈ C then 1 else 0
lemma flow_eq_flowN (C : Finset D) : M.flow C = M.flowN (ind C) := rfl
lemma flowN_α (n : D → ℤ) (d : D) : M.flowN n (M.α d) = - M.flowN n d := by
  simp [flowN]
lemma balanced_iff_balancedN (C : Finset D) : M.Balanced C ↔ M.BalancedN (ind C) := by
  have key : ∀ v : M.Vertex, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN (ind C) d =
      ((C.filter fun d => M.vert d = v).card : ℤ) - (C.filter fun d => M.head d = v).card := by
    intro v
    have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind C d =
        ((C.filter fun d => M.vert d = v).card : ℤ) := by
      rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum,
        ← Finset.sum_subset (Finset.subset_univ C)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        by_cases h : M.vert d = v <;> simp [h, hd, ind]
      · intro d _ hd
        by_cases h : M.vert d = v <;> simp [h, hd, ind]
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind C (M.α d) =
        ((C.filter fun d => M.head d = v).card : ℤ) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp M.α]
      simp only [M.α_α']
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ C)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        by_cases h : M.head d = v
        · have : M.vert (M.α d) = v := h
          simp [this, h, hd, ind]
        · have : M.vert (M.α d) ≠ v := h
          simp [this, h, hd, ind]
      · intro d _ hd
        by_cases h : M.vert (M.α d) = v <;> simp [h, hd, ind]
    simp only [flowN, Finset.sum_sub_distrib, e1, e2]
  constructor
  · intro h v; rw [key, h v, sub_self]
  · intro h v
    have := key v
    rw [h v] at this
    omega
lemma balancedN_orbit {n : D → ℤ} (hn : M.BalancedN n) (d : D) :
    ∑ x ∈ Finset.univ.filter (fun x => M.σ.SameCycle d x), M.flowN n x = 0 := by
  have := hn (M.vert d)
  convert this using 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.vert_eq_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩
lemma exists_sigmaPotential {n : D → ℤ} (hn : M.BalancedN n) :
    ∃ Q : D → ℤ, ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c) := by
  obtain ⟨G, hG⟩ := exists_potential M.σ (M.flowN n) (M.balancedN_orbit hn)
  refine ⟨fun c => G c + M.flowN n c, fun c => ?_⟩
  simp only [hG]
namespace TorusCoords
variable {M} (τ : M.TorusCoords)
public def cls (C : Finset D) : ℤ × ℤ := ∑ d ∈ C, τ.ω d
public def pairN (n : D → ℤ) : ℤ × ℤ := ∑ d, n d • τ.ω d
lemma cls_eq_pairN (C : Finset D) : τ.cls C = τ.pairN (ind C) := by
  unfold cls pairN
  rw [← Finset.sum_subset (Finset.subset_univ C)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    simp [ind, hd]
  · intro d _ hd
    simp [ind, hd]
lemma ω_orbit (d : D) :
    ∑ x ∈ Finset.univ.filter (fun x => M.φ.SameCycle d x), τ.ω x = 0 := by
  have := τ.ω_face (M.face d)
  convert this using 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.face_eq_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩
lemma exists_facePotential : ∃ G : D → ℤ × ℤ, ∀ d, G (M.φ d) = G d + τ.ω d :=
  exists_potential M.φ τ.ω τ.ω_orbit
end TorusCoords
namespace VFCurve
variable {M} {n : ℕ} (S : M.VFCurve n)
lemma exists_sectorLen (i : Fin (n + 1)) : ∃ m, 0 < m ∧ (M.σ ^ m) (S.inC i) = S.outC i := by
  obtain ⟨k, hk⟩ := (S.same_vertex i).exists_nat_pow_eq
  refine ⟨k, Nat.pos_of_ne_zero ?_, hk⟩
  rintro rfl
  exact S.ne i (by simpa using hk)
public def sectorLen (i : Fin (n + 1)) : ℕ := Nat.find (S.exists_sectorLen i)
lemma sectorLen_pos (i : Fin (n + 1)) : 0 < S.sectorLen i := (Nat.find_spec (S.exists_sectorLen i)).1
lemma pow_sectorLen (i : Fin (n + 1)) : (M.σ ^ S.sectorLen i) (S.inC i) = S.outC i :=
  (Nat.find_spec (S.exists_sectorLen i)).2
lemma sectorLen_min (i : Fin (n + 1)) {m : ℕ} (hm : m < S.sectorLen i) (hm0 : 0 < m) :
    (M.σ ^ m) (S.inC i) ≠ S.outC i := fun h => Nat.find_min (S.exists_sectorLen i) hm ⟨hm0, h⟩
public def sector (i : Fin (n + 1)) : Finset D :=
  (Finset.range (S.sectorLen i)).image fun j => (M.σ ^ (j + 1)) (S.inC i)
lemma sector_injOn (i : Fin (n + 1)) :
    Set.InjOn (fun j => (M.σ ^ (j + 1)) (S.inC i)) (Finset.range (S.sectorLen i) : Set ℕ) := by
  set c := S.inC i
  set m := S.sectorLen i
  have key : ∀ a b, a < b → b < m → (M.σ ^ (a + 1)) c = (M.σ ^ (b + 1)) c → False := by
    intro a b hab hb heq
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h1 : (M.σ ^ (p + 1)) c = c := by
      have : (M.σ ^ (a + 1)) ((M.σ ^ (p + 1)) c) = (M.σ ^ (a + 1)) c := by
        rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
      exact (M.σ ^ (a + 1)).injective this
    have h2 : (M.σ ^ (m - (p + 1))) c = S.outC i := by
      have : (M.σ ^ m) c = (M.σ ^ (m - (p + 1))) ((M.σ ^ (p + 1)) c) := by
        rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [h1] at this; rw [← this]; exact S.pow_sectorLen i
    exact S.sectorLen_min i (m := m - (p + 1)) (by omega) (by omega) h2
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b hlt hb hab
  · exact key b a hlt ha hab.symm
lemma sum_sector {A : Type*} [AddCommMonoid A] (g : D → A) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, g d = ∑ j ∈ Finset.range (S.sectorLen i), g ((M.σ ^ (j + 1)) (S.inC i)) :=
  Finset.sum_image (S.sector_injOn i)
public def crossingN (f : D → ℤ) : ℤ := ∑ i, ∑ d ∈ S.sector i, f d
public def crossing (C : Finset D) : ℤ := ∑ i, ∑ d ∈ S.sector i, M.flow C d
lemma crossing_eq_crossingN (C : Finset D) : S.crossing C = S.crossingN (M.flow C) := rfl
lemma exists_segLen (i : Fin (n + 1)) :
    ∃ k, (M.φ ^ k) (M.σ (S.outC i)) = M.σ (S.inC (i + 1)) := by
  have h := S.same_face i
  unfold cornerFace at h
  rw [M.face_eq_iff] at h
  exact h.exists_nat_pow_eq
public def segLen (i : Fin (n + 1)) : ℕ := Nat.find (S.exists_segLen i)
lemma pow_segLen (i : Fin (n + 1)) :
    (M.φ ^ S.segLen i) (M.σ (S.outC i)) = M.σ (S.inC (i + 1)) :=
  Nat.find_spec (S.exists_segLen i)
end VFCurve
namespace TorusCoords
variable {M} (τ : M.TorusCoords) {n : ℕ}
public def segDisp (S : M.VFCurve n) (i : Fin (n + 1)) : ℤ × ℤ :=
  ∑ j ∈ Finset.range (S.segLen i), τ.ω ((M.φ ^ j) (M.σ (S.outC i)))
public def curveCls (S : M.VFCurve n) : ℤ × ℤ := ∑ i, τ.segDisp S i
public def cover : CMap (D × ℤ × ℤ) where
  σ := Equiv.prodCongr M.σ (Equiv.refl _)
  α :=
    { toFun := fun p => (M.α p.1, p.2 + τ.ω p.1)
      invFun := fun p => (M.α p.1, p.2 + τ.ω p.1)
      left_inv := fun p => by
        rcases p with ⟨d, z⟩
        simp [τ.ω_α]
      right_inv := fun p => by
        rcases p with ⟨d, z⟩
        simp [τ.ω_α] }
  α_α := fun p => by
    rcases p with ⟨d, z⟩
    simp [τ.ω_α]
  α_ne := fun p h => by
    rcases p with ⟨d, z⟩
    exact M.α_ne d (congrArg Prod.fst h)
@[simp] lemma cover_σ_apply (p : D × ℤ × ℤ) : τ.cover.σ p = (M.σ p.1, p.2) := rfl
@[simp] lemma cover_α_apply (p : D × ℤ × ℤ) : τ.cover.α p = (M.α p.1, p.2 + τ.ω p.1) := rfl
@[simp] lemma cover_φ_apply (p : D × ℤ × ℤ) : τ.cover.φ p = (M.φ p.1, p.2 + τ.ω p.1) := rfl
public def shift (w : ℤ × ℤ) : Perm (D × ℤ × ℤ) where
  toFun p := (p.1, p.2 + w)
  invFun p := (p.1, p.2 - w)
  left_inv p := by simp
  right_inv p := by simp
@[simp] lemma shift_apply (w : ℤ × ℤ) (p : D × ℤ × ℤ) : shift (D := D) w p = (p.1, p.2 + w) := rfl
lemma cover_φ_conj_shift (w : ℤ × ℤ) :
    shift (D := D) w * τ.cover.φ * (shift w)⁻¹ = τ.cover.φ := by
  refine Equiv.ext fun p => ?_
  rcases p with ⟨d, z⟩
  show (shift w) (τ.cover.φ ((shift w).symm (d, z))) = τ.cover.φ (d, z)
  simp only [shift, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, cover_φ_apply]
  congr 1
  abel
lemma sameCycle_shift (w : ℤ × ℤ) {p q : D × ℤ × ℤ} (h : τ.cover.φ.SameCycle p q) :
    τ.cover.φ.SameCycle (shift w p) (shift w q) := by
  rw [← τ.cover_φ_conj_shift w, Perm.sameCycle_conj]
  simp only [Perm.inv_def, Equiv.symm_apply_apply]
  exact h
public def shiftFace (w : ℤ × ℤ) : τ.cover.Face → τ.cover.Face :=
  Quotient.map (shift w) (fun _ _ h => τ.sameCycle_shift w h)
@[simp] lemma shiftFace_face (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.shiftFace w (τ.cover.face p) = τ.cover.face (shift w p) := rfl
public structure Basis where
  nx : D → ℤ
  ny : D → ℤ
  nx_bal : M.BalancedN nx
  ny_bal : M.BalancedN ny
  pair_x : τ.pairN nx = (1, 0)
  pair_y : τ.pairN ny = (0, 1)
  decomp : ∀ η : D → ℤ, M.IsCocycle η → ∃ a : M.Vertex → ℤ, ∀ d,
    η d = (∑ e, nx e * η e) * (τ.ω d).1 + (∑ e, ny e * η e) * (τ.ω d).2 +
      (a (M.head d) - a (M.vert d))
end TorusCoords
end CMap
end GNW
end

-- === MOD 36: GNW.TorusHomologyRadial ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
section Corner
variable (M)
public def cornerDiff (g : D → ℤ) (d : D) : ℤ := g d - g (M.σ.symm (M.α d))
public def FourCorner (g : D → ℤ) : Prop :=
  ∀ d, g d - g (M.σ.symm (M.α d)) + g (M.α d) - g (M.σ.symm d) = 0
public def cornerPair (n g : D → ℤ) : ℤ := ∑ d, n d * M.cornerDiff g d
lemma vert_σ_symm (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  rw [← M.vert_σ (M.σ.symm d), Equiv.apply_symm_apply]
lemma isCocycle_cornerDiff {g : D → ℤ} (hg : M.FourCorner g) : M.IsCocycle (M.cornerDiff g) := by
  refine ⟨fun d => ?_, fun F => ?_⟩
  · have := hg d
    simp only [cornerDiff, M.α_α']
    linarith
  · have e : ∀ d, M.cornerDiff g d = g (M.σ.symm d) - g (M.σ.symm (M.φ d)) := by
      intro d
      have := hg d
      simp only [cornerDiff, M.φ_apply, Equiv.symm_apply_apply]
      linarith
    simp only [e, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp M.φ (fun x => if M.face x = F then g (M.σ.symm x) else 0)]
    simp only [M.face_φ]
lemma exists_face_of_cornerDiff {g : D → ℤ} (hg : ∀ d, M.cornerDiff g d = 0) :
    ∃ b : M.Face → ℤ, ∀ d, g d = b (M.cornerFace d) := by
  have hφ : ∀ x, g (M.σ.symm (M.φ x)) = g (M.σ.symm x) := by
    intro x
    have := hg (M.α x)
    simp only [cornerDiff, M.α_α'] at this
    simp only [M.φ_apply, Equiv.symm_apply_apply]
    linarith
  have hpow : ∀ (k : ℕ) x, g (M.σ.symm ((M.φ ^ k) x)) = g (M.σ.symm x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', Perm.mul_apply, hφ, ih]
  refine ⟨fun F => g (M.σ.symm (Quotient.out (s := M.faceSetoid) F)), fun d => ?_⟩
  have hF : M.face (Quotient.out (s := M.faceSetoid) (M.cornerFace d)) = M.face (M.σ d) :=
    Quotient.out_eq _
  obtain ⟨k, hk⟩ := ((M.face_eq_iff _ _).1 hF).exists_nat_pow_eq
  show g d = g (M.σ.symm (Quotient.out (s := M.faceSetoid) (M.cornerFace d)))
  rw [← hpow k, hk, Equiv.symm_apply_apply]
lemma sigmaPot_sub {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) (y : D) :
    Q y - Q (M.σ.symm y) = n y - n (M.α y) := by
  have := hQ (M.σ.symm y)
  simp only [Equiv.apply_symm_apply, flowN] at this
  linarith
lemma fourCorner_of_sigmaPot {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) :
    M.FourCorner Q := by
  intro d
  have h1 := M.sigmaPot_sub hQ d
  have h2 := M.sigmaPot_sub hQ (M.α d)
  simp only [M.α_α'] at h2
  linarith
lemma cornerPair_self {n Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) :
    M.cornerPair n Q = 0 := by
  have hQ' := M.sigmaPot_sub hQ
  have e1 : ∑ d, n d * Q (M.σ.symm (M.α d)) = ∑ y, n (M.α y) * Q (M.σ.symm y) := by
    rw [← Equiv.sum_comp M.α]
    simp only [M.α_α']
  have e2 : ∑ y, Q (M.σ.symm y) ^ 2 = ∑ y, Q y ^ 2 :=
    Equiv.sum_comp M.σ.symm (fun y => Q y ^ 2)
  have e3 : ∑ y, n (M.α y) ^ 2 = ∑ y, n y ^ 2 :=
    Equiv.sum_comp M.α (fun y => n y ^ 2)
  have key : ∑ y, (2 * (n y * Q y) - 2 * (n (M.α y) * Q (M.σ.symm y))) =
      ∑ y, ((Q y ^ 2 - Q (M.σ.symm y) ^ 2) + (n y ^ 2 - n (M.α y) ^ 2)) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    linear_combination (n y + n (M.α y) - Q y - Q (M.σ.symm y)) * hQ' y
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, e2, e3, ← Finset.mul_sum, ← Finset.mul_sum] at key
  have hP : M.cornerPair n Q = ∑ y, n y * Q y - ∑ y, n (M.α y) * Q (M.σ.symm y) := by
    rw [← e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [cornerDiff]
    ring
  rw [hP]
  linarith
lemma cornerPair_swap {n₁ n₂ Q₁ Q₂ : D → ℤ}
    (h₁ : ∀ c, Q₁ (M.σ c) = Q₁ c + M.flowN n₁ (M.σ c))
    (h₂ : ∀ c, Q₂ (M.σ c) = Q₂ c + M.flowN n₂ (M.σ c)) :
    M.cornerPair n₁ Q₂ + M.cornerPair n₂ Q₁ = 0 := by
  have h12 : ∀ c, (Q₁ + Q₂) (M.σ c) = (Q₁ + Q₂) c + M.flowN (n₁ + n₂) (M.σ c) := by
    intro c
    simp only [Pi.add_apply, h₁, h₂, flowN]
    ring
  have h := M.cornerPair_self h12
  have e : M.cornerPair (n₁ + n₂) (Q₁ + Q₂) = M.cornerPair n₁ Q₁ + M.cornerPair n₁ Q₂ +
      M.cornerPair n₂ Q₁ + M.cornerPair n₂ Q₂ := by
    simp only [cornerPair, cornerDiff, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [M.cornerPair_self h₁, M.cornerPair_self h₂, h] at e
  linarith
lemma sum_mul_coboundary {m : D → ℤ} (hm : M.BalancedN m) (a : M.Vertex → ℤ) :
    ∑ d, m d * (a (M.head d) - a (M.vert d)) = 0 := by
  have e1 : ∑ d, m d * a (M.head d) = ∑ d, m (M.α d) * a (M.vert d) := by
    rw [← Equiv.sum_comp M.α]
    simp only [head, M.α_α']
  have e2 : ∑ d, M.flowN m d * a (M.vert d) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ M.vert]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun d => M.flowN m d * a v)
      (fun d hd => by rw [(Finset.mem_filter.1 hd).2]), ← Finset.sum_mul, hm v, zero_mul]
  have e3 : ∑ d, M.flowN m d * a (M.vert d) =
      ∑ d, m d * a (M.vert d) - ∑ d, m (M.α d) * a (M.vert d) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [flowN]
    ring
  rw [Finset.sum_congr rfl (fun d _ => mul_sub (m d) _ _), Finset.sum_sub_distrib, e1]
  linarith
end Corner
namespace TorusCoords
variable {τ : M.TorusCoords}
lemma pairN_fst (m : D → ℤ) : (τ.pairN m).1 = ∑ d, m d * (τ.ω d).1 := by
  simp [TorusCoords.pairN, Prod.fst_sum]
lemma pairN_snd (m : D → ℤ) : (τ.pairN m).2 = ∑ d, m d * (τ.ω d).2 := by
  simp [TorusCoords.pairN, Prod.snd_sum]
lemma Basis.cornerPair_eq (B : τ.Basis) {n Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flowN n (M.σ c)) {m : D → ℤ} (hm : M.BalancedN m) :
    M.cornerPair m Q =
      M.cornerPair B.nx Q * (τ.pairN m).1 + M.cornerPair B.ny Q * (τ.pairN m).2 := by
  obtain ⟨a, ha⟩ := B.decomp (M.cornerDiff Q) (M.isCocycle_cornerDiff (M.fourCorner_of_sigmaPot hQ))
  have ha' : ∀ d, M.cornerDiff Q d = M.cornerPair B.nx Q * (τ.ω d).1 +
      M.cornerPair B.ny Q * (τ.ω d).2 + (a (M.head d) - a (M.vert d)) := ha
  have h3 := M.sum_mul_coboundary hm a
  rw [pairN_fst, pairN_snd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← sub_eq_zero, ← h3, cornerPair, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ha' d]
  ring
theorem Basis.exists_radial (B : τ.Basis) : ∃ s : ℤ, ∀ G : D → ℤ × ℤ,
    (∀ d, G (M.φ d) = G d + τ.ω d) → ∀ m : D → ℤ, M.BalancedN m → ∀ Q : D → ℤ,
    (∀ c, Q (M.σ c) = Q c + M.flowN m (M.σ c)) →
    ∃ (a : M.Vertex → ℤ) (b : M.Face → ℤ), ∀ d,
      Q d + s * det (τ.pairN m) (G (M.σ d)) + a (M.vert d) = b (M.cornerFace d) := by
  obtain ⟨Qx, hQx⟩ := M.exists_sigmaPotential B.nx_bal
  obtain ⟨Qy, hQy⟩ := M.exists_sigmaPotential B.ny_bal
  refine ⟨M.cornerPair B.ny Qx, fun G hG m hm Q hQ => ?_⟩
  have hxx := M.cornerPair_self hQx
  have hyy := M.cornerPair_self hQy
  have hxy := M.cornerPair_swap hQx hQy
  have hmx := B.cornerPair_eq hQx hm
  have hmy := B.cornerPair_eq hQy hm
  have hQx' := M.cornerPair_swap hQ hQx
  have hQy' := M.cornerPair_swap hQ hQy
  have c1 : M.cornerPair B.nx Q = -(M.cornerPair B.ny Qx * (τ.pairN m).2) := by
    linear_combination hQx' - hmx - (τ.pairN m).1 * hxx
  have c2 : M.cornerPair B.ny Q = M.cornerPair B.ny Qx * (τ.pairN m).1 := by
    linear_combination hQy' - hmy - (τ.pairN m).2 * hyy - (τ.pairN m).1 * hxy
  obtain ⟨a, ha⟩ := B.decomp (M.cornerDiff Q) (M.isCocycle_cornerDiff (M.fourCorner_of_sigmaPot hQ))
  have ha' : ∀ d, M.cornerDiff Q d = M.cornerPair B.nx Q * (τ.ω d).1 +
      M.cornerPair B.ny Q * (τ.ω d).2 + (a (M.head d) - a (M.vert d)) := ha
  have hg' : ∀ d, M.cornerDiff (fun d => Q d + M.cornerPair B.nx Q * (G (M.σ d)).1 +
      M.cornerPair B.ny Q * (G (M.σ d)).2 + a (M.vert d)) d = 0 := by
    intro d
    have hGd : G (M.σ d) = G (M.α d) - τ.ω d := by
      have := hG (M.α d)
      rw [M.φ_apply, M.α_α', τ.ω_α] at this
      rw [this]
      abel
    have hv : M.vert (M.σ.symm (M.α d)) = M.head d := M.vert_σ_symm _
    have h := ha' d
    simp only [cornerDiff] at h ⊢
    rw [Equiv.apply_symm_apply, hGd, hv, Prod.fst_sub, Prod.snd_sub]
    linear_combination h
  obtain ⟨b, hb⟩ := M.exists_face_of_cornerDiff hg'
  refine ⟨a, b, fun d => ?_⟩
  rw [← hb d, det, c1, c2]
  ring
end TorusCoords
end CMap
end GNW
end

-- === MOD 37: GNW.TorusHomologyWalk ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
public def homDual : CMap D where
  σ := M.φ
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne
@[simp] lemma homDual_σ : M.homDual.σ = M.φ := rfl
@[simp] lemma homDual_α : M.homDual.α = M.α := rfl
lemma homDual_vert (d : D) : M.homDual.vert d = M.face d := rfl
lemma homDual_head (d : D) : M.homDual.head d = M.face (M.α d) := rfl
public def IsVWalk : M.Vertex → List D → M.Vertex → Prop
  | u, [], w => u = w
  | u, d :: L, w => M.vert d = u ∧ IsVWalk (M.head d) L w
variable {M}
@[simp] lemma isVWalk_nil {u w : M.Vertex} : M.IsVWalk u [] w ↔ u = w := Iff.rfl
@[simp] lemma isVWalk_cons {u w : M.Vertex} {d : D} {L : List D} :
    M.IsVWalk u (d :: L) w ↔ M.vert d = u ∧ M.IsVWalk (M.head d) L w := Iff.rfl
lemma IsVWalk.append : ∀ {u v w : M.Vertex} {L L' : List D},
    M.IsVWalk u L v → M.IsVWalk v L' w → M.IsVWalk u (L ++ L') w
  | u, v, w, [], L', h, h' => by
    simp only [isVWalk_nil] at h
    subst h
    simpa using h'
  | u, v, w, d :: L, L', h, h' => by
    simp only [isVWalk_cons] at h
    simp only [List.cons_append, isVWalk_cons]
    exact ⟨h.1, IsVWalk.append h.2 h'⟩
lemma IsVWalk.reverse : ∀ {u w : M.Vertex} {L : List D},
    M.IsVWalk u L w → M.IsVWalk w (L.reverse.map M.α) u
  | u, w, [], h => by
    simp only [isVWalk_nil] at h
    subst h
    simp
  | u, w, d :: L, h => by
    simp only [isVWalk_cons] at h
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    refine IsVWalk.append (IsVWalk.reverse h.2) ?_
    simp only [isVWalk_cons, isVWalk_nil]
    refine ⟨rfl, ?_⟩
    rw [← h.1]
    simp [head]
public def repList (L : List D) : ℕ → List D
  | 0 => []
  | k + 1 => L ++ repList L k
lemma IsVWalk.repList {u : M.Vertex} {L : List D} (h : M.IsVWalk u L u) :
    ∀ k, M.IsVWalk u (CMap.repList L k) u
  | 0 => by simp [CMap.repList]
  | k + 1 => by
    simp only [CMap.repList]
    exact h.append (IsVWalk.repList h k)
lemma mem_repList {L : List D} {d : D} : ∀ {k}, d ∈ CMap.repList L k → d ∈ L
  | 0, h => by simp [CMap.repList] at h
  | k + 1, h => by
    simp only [CMap.repList, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact mem_repList h
lemma sum_repList {A : Type*} [AddCommMonoid A] (L : List D) (f : D → A) :
    ∀ k, ((CMap.repList L k).map f).sum = k • (L.map f).sum
  | 0 => by simp [CMap.repList]
  | k + 1 => by
    simp only [CMap.repList, List.map_append, List.sum_append, sum_repList L f k]
    rw [succ_nsmul']
lemma repList_ne_nil {L : List D} (hL : L ≠ []) {k : ℕ} (hk : k ≠ 0) : CMap.repList L k ≠ [] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp [CMap.repList, hL]
lemma sum_reverse_map_α (L : List D) (g : D → ℤ) (hg : ∀ d, g (M.α d) = -g d) :
    ((L.reverse.map M.α).map g).sum = -(L.map g).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
    ring
variable (M) in
public def powList (L : List D) (k : ℤ) : List D :=
  if 0 ≤ k then CMap.repList L k.toNat else CMap.repList (L.reverse.map M.α) (-k).toNat
lemma IsVWalk.powList {u : M.Vertex} {L : List D} (h : M.IsVWalk u L u) (k : ℤ) :
    M.IsVWalk u (M.powList L k) u := by
  unfold CMap.powList
  split_ifs
  · exact h.repList _
  · exact h.reverse.repList _
lemma sum_powList (L : List D) (g : D → ℤ) (hg : ∀ d, g (M.α d) = -g d) (k : ℤ) :
    ((M.powList L k).map g).sum = k * (L.map g).sum := by
  unfold CMap.powList
  split_ifs with hk
  · rw [sum_repList, nsmul_eq_mul, Int.toNat_of_nonneg hk]
  · rw [sum_repList, nsmul_eq_mul, sum_reverse_map_α L g hg, Int.toNat_of_nonneg (by omega)]
    ring
lemma mem_powList {L : List D} {k : ℤ} {d : D} (h : d ∈ M.powList L k) :
    d ∈ L ∨ ∃ e ∈ L, d = M.α e := by
  unfold CMap.powList at h
  split_ifs at h
  · exact Or.inl (mem_repList h)
  · have := mem_repList h
    simp only [List.mem_map, List.mem_reverse] at this
    obtain ⟨e, he, rfl⟩ := this
    exact Or.inr ⟨e, he, rfl⟩
lemma powList_ne_nil {L : List D} (hL : L ≠ []) {k : ℤ} (hk : k ≠ 0) : M.powList L k ≠ [] := by
  unfold CMap.powList
  split_ifs with h
  · exact repList_ne_nil hL (by omega)
  · exact repList_ne_nil (by simpa using hL) (by omega)
lemma IsVWalk.getElem_succ : ∀ {u w : M.Vertex} {L : List D}, M.IsVWalk u L w →
    ∀ (i : ℕ) (h : i + 1 < L.length), M.vert L[i + 1] = M.head L[i]
  | u, w, [], _, i, h => by simp at h
  | u, w, d :: L, hw, i, h => by
    simp only [isVWalk_cons] at hw
    cases i with
    | zero =>
      cases L with
      | nil => simp at h
      | cons e L =>
        simp only [isVWalk_cons] at hw
        simpa using hw.2.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact IsVWalk.getElem_succ hw.2 i (by simp at h; omega)
lemma IsVWalk.vert_getElem_zero {u w : M.Vertex} {L : List D} (hw : M.IsVWalk u L w)
    (h : 0 < L.length) : M.vert L[0] = u := by
  cases L with
  | nil => simp at h
  | cons d L =>
    simp only [isVWalk_cons] at hw
    simpa using hw.1
lemma IsVWalk.head_getLast : ∀ {u w : M.Vertex} {L : List D} (hw : M.IsVWalk u L w)
    (h : L ≠ []), M.head (L.getLast h) = w
  | u, w, [], _, h => absurd rfl h
  | u, w, [d], hw, _ => by
    simp only [isVWalk_cons, isVWalk_nil] at hw
    simpa using hw.2
  | u, w, d :: e :: L, hw, _ => by
    simp only [isVWalk_cons] at hw
    rw [List.getLast_cons (List.cons_ne_nil e L)]
    exact IsVWalk.head_getLast (show M.IsVWalk (M.head d) (e :: L) w from hw.2) _
namespace VFCurve
public def ofDarts {n : ℕ} (w : Fin (n + 1) → D) (hσ : ∀ i, M.σ (w i) ≠ w i)
    (hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1))) : M.VFCurve n where
  inC i := M.σ.symm (w i)
  outC := w
  same_vertex i := ⟨1, by simp⟩
  ne i h := by
    apply hσ i
    have := congrArg M.σ h
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  same_face i := by
    rw [M.cornerFace_eq]
    show _ = M.face (M.σ (M.σ.symm (w (i + 1))))
    rw [Equiv.apply_symm_apply]
    exact hstep i
lemma crossingN_ofDarts {n : ℕ} (w : Fin (n + 1) → D) (hσ : ∀ i, M.σ (w i) ≠ w i)
    (hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1))) (f : D → ℤ) :
    (ofDarts w hσ hstep).crossingN f = ∑ i, f (w i) := by
  unfold crossingN
  refine Finset.sum_congr rfl fun i _ => ?_
  set S := ofDarts w hσ hstep with hS
  have hlen : S.sectorLen i = 1 := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨one_pos, by simp [hS, ofDarts]⟩
    · exact S.sectorLen_pos i
  rw [S.sum_sector f i, hlen, Finset.sum_range_one, zero_add, pow_one]
  simp [hS, ofDarts]
end VFCurve
theorem exists_curve_of_dualWalk {F : M.homDual.Vertex} {L : List D} (hL : L ≠ [])
    (hw : M.homDual.IsVWalk F L F) (hσ : ∀ d ∈ L, M.σ d ≠ d) :
    ∃ n, ∃ S : M.VFCurve n, ∀ f : D → ℤ, S.crossingN f = (L.map f).sum := by
  obtain ⟨n, hn⟩ : ∃ n, L.length = n + 1 :=
    ⟨L.length - 1, by have := List.length_pos_of_ne_nil hL; omega⟩
  have key : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a = b → L[a] = L[b] := by
    intro a b ha hb h; subst h; rfl
  let w : Fin (n + 1) → D := fun i => L[i.val]'(by rw [hn]; exact i.isLt)
  have hwσ : ∀ i, M.σ (w i) ≠ w i := fun i => hσ _ (List.getElem_mem _)
  have hstep : ∀ i, M.face (M.α (w i)) = M.face (w (i + 1)) := by
    intro i
    show M.homDual.head (w i) = M.homDual.vert (w (i + 1))
    have hv : (i + 1 : Fin (n + 1)).val = if i = Fin.last n then 0 else i.val + 1 :=
      Fin.val_add_one i
    by_cases hi : i = Fin.last n
    · have h0 : (i + 1 : Fin (n + 1)).val = 0 := by rw [hv]; simp [hi]
      have e1 : w (i + 1) = L[0]'(by omega) := key _ _ _ _ h0
      have e2 : w i = L.getLast hL := by
        rw [List.getLast_eq_getElem]
        exact key _ _ _ _ (by rw [hi, Fin.val_last]; omega)
      rw [e1, e2, hw.head_getLast hL, hw.vert_getElem_zero (by omega)]
    · have h1 : (i + 1 : Fin (n + 1)).val = i.val + 1 := by rw [hv]; simp [hi]
      have hlt : i.val + 1 < L.length := by
        rw [hn]
        have : i.val ≠ n := fun h => hi (Fin.ext (by simpa using h))
        have := i.isLt
        omega
      have e1 : w (i + 1) = L[i.val + 1] := key _ _ _ _ h1
      rw [e1, hw.getElem_succ i.val hlt]
  refine ⟨n, VFCurve.ofDarts w hwσ hstep, fun f => ?_⟩
  rw [VFCurve.crossingN_ofDarts, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Fintype.sum_equiv (finCongr hn.symm) _ _ (fun i => rfl)
end CMap
end GNW
end

-- === MOD 38: GNW.TorusHomologyTreeBFS ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (N : CMap D)
lemma edge_eq_edge_iff_or (d d' : D) : N.edge d' = N.edge d ↔ d' = d ∨ d' = N.α d := by
  rw [edge_eq_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have key : ∀ k : ℕ, (N.α ^ k) d' = d' ∨ (N.α ^ k) d' = N.α d' := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · right; rfl
        · left; exact N.α_α d'
    rcases key k with h | h
    · left; rw [← hk, h]
    · right; rw [← hk, h, N.α_α]
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
public def chainBd (n : D → ℤ) (v : N.Vertex) : ℤ :=
  ∑ d ∈ Finset.univ.filter (fun d => N.vert d = v), N.flowN n d
lemma balancedN_iff_chainBd (n : D → ℤ) : N.BalancedN n ↔ ∀ v, N.chainBd n v = 0 := Iff.rfl
lemma chainBd_add (n m : D → ℤ) (v : N.Vertex) :
    N.chainBd (n + m) v = N.chainBd n v + N.chainBd m v := by
  simp only [chainBd, flowN, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring
lemma chainBd_sub (n m : D → ℤ) (v : N.Vertex) :
    N.chainBd (n - m) v = N.chainBd n v - N.chainBd m v := by
  simp only [chainBd, flowN, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring
lemma chainBd_zero (v : N.Vertex) : N.chainBd 0 v = 0 := by
  simp [chainBd, flowN]
lemma chainBd_single (d₀ : D) (v : N.Vertex) :
    N.chainBd (Pi.single d₀ 1) v =
      (if N.vert d₀ = v then 1 else 0) - (if N.head d₀ = v then 1 else 0) := by
  have e1 : ∀ d, (Pi.single d₀ (1 : ℤ) : D → ℤ) d = if d = d₀ then 1 else 0 :=
    fun d => Pi.single_apply d₀ 1 d
  have e2 : ∀ d, (Pi.single d₀ (1 : ℤ) : D → ℤ) (N.α d) = if d = N.α d₀ then 1 else 0 := by
    intro d
    rw [Pi.single_apply]
    have : N.α d = d₀ ↔ d = N.α d₀ :=
      ⟨fun h => by rw [← h, N.α_α'], fun h => by rw [h, N.α_α']⟩
    simp only [this]
  simp only [chainBd, flowN, Finset.sum_sub_distrib]
  simp only [e2]
  simp only [e1, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  rfl
lemma sum_face_coboundary (a : N.Vertex → ℤ) (F : N.Face) :
    ∑ d ∈ Finset.univ.filter (fun d => N.face d = F), (a (N.head d) - a (N.vert d)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp N.φ (fun x => if N.face x = F then a (N.vert x) else 0)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [N.face_φ]
  simp only [N.φ_apply, N.vert_σ]
  rfl
lemma balancedN_face (b : N.Face → ℤ) : N.BalancedN (fun d => b (N.face d)) := by
  intro v
  simp only [flowN]
  rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp N.σ (fun x => if N.vert x = v then b (N.face x) else 0)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [N.vert_σ, N.face_α_eq_face_σ]
lemma sum_mul_flowN_comm (a b : D → ℤ) :
    ∑ d, a d * N.flowN b d = ∑ d, b d * N.flowN a d := by
  have e : ∑ d, a d * b (N.α d) = ∑ d, b d * a (N.α d) := by
    rw [← Equiv.sum_comp N.α]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [N.α_α']; ring
  simp only [flowN, mul_sub, Finset.sum_sub_distrib, e]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring
public def AStep (A : D → Prop) (v w : N.Vertex) : Prop := ∃ d, A d ∧ N.vert d = v ∧ N.head d = w
public structure BFSTree (A : D → Prop) (r : N.Vertex) where
  dist : N.Vertex → ℕ
  par : N.Vertex → D
  par_A : ∀ v, v ≠ r → A (par v)
  head_par : ∀ v, v ≠ r → N.head (par v) = v
  dist_lt : ∀ v, v ≠ r → dist (N.vert (par v)) < dist v
public def BFSReach (A : D → Prop) (r : N.Vertex) : ℕ → N.Vertex → Prop
  | 0, v => v = r
  | k + 1, v => BFSReach A r k v ∨ ∃ d, A d ∧ BFSReach A r k (N.vert d) ∧ N.head d = v
theorem exists_bfsTree (A : D → Prop) (r : N.Vertex)
    (hreach : ∀ v, Relation.ReflTransGen (N.AStep A) r v) : Nonempty (N.BFSTree A r) := by
  classical
  have hex : ∀ v, ∃ k, N.BFSReach A r k v := by
    intro v
    induction hreach v with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨d, hA, hv, hh⟩ := hbc
      refine ⟨k + 1, Or.inr ⟨d, hA, ?_, hh⟩⟩
      rw [hv]; exact hk
  have hpar : ∀ v, v ≠ r → ∃ d, A d ∧ N.head d = v ∧
      Nat.find (hex (N.vert d)) < Nat.find (hex v) := by
    intro v hv
    have hs := Nat.find_spec (hex v)
    have hpos : Nat.find (hex v) ≠ 0 := by
      intro h0
      rw [h0] at hs
      exact hv hs
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hj] at hs
    simp only [BFSReach] at hs
    rcases hs with hs | ⟨d, hA, hd, hh⟩
    · exact absurd hs (Nat.find_min (hex v) (by omega))
    · refine ⟨d, hA, hh, ?_⟩
      have : Nat.find (hex (N.vert d)) ≤ j := Nat.find_min' _ hd
      omega
  obtain ⟨d0, -⟩ := N.vert_surjective r
  let par : N.Vertex → D := fun v => if h : v = r then d0 else Classical.choose (hpar v h)
  have hspec : ∀ v (h : v ≠ r), par v = Classical.choose (hpar v h) := fun v h => by
    simp only [par, dif_neg h]
  refine ⟨⟨fun v => Nat.find (hex v), par, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩⟩
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).1
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).2.1
  · rw [hspec v hv]; exact (Classical.choose_spec (hpar v hv)).2.2
namespace BFSTree
variable {N} {A : D → Prop} {r : N.Vertex} (T : N.BFSTree A r)
theorem ind (P : N.Vertex → Prop) (h0 : P r) (hs : ∀ v, v ≠ r → P (N.vert (T.par v)) → P v)
    (v : N.Vertex) : P v := by
  suffices h : ∀ k v, T.dist v ≤ k → P v from h _ v le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    by_cases h : v = r
    · rw [h]; exact h0
    · have := T.dist_lt v h; omega
  | succ k ih =>
    intro v hv
    by_cases h : v = r
    · rw [h]; exact h0
    · exact hs v h (ih _ (by have := T.dist_lt v h; omega))
public def IsTreeDart (d : D) : Prop := ∃ u, u ≠ r ∧ (d = T.par u ∨ d = N.α (T.par u))
lemma isTreeDart_α {d : D} : T.IsTreeDart (N.α d) ↔ T.IsTreeDart d := by
  constructor
  · rintro ⟨u, hu, h | h⟩
    · exact ⟨u, hu, Or.inr (by rw [← h, N.α_α'])⟩
    · exact ⟨u, hu, Or.inl (N.α.injective h)⟩
  · rintro ⟨u, hu, h | h⟩
    · exact ⟨u, hu, Or.inr (by rw [h])⟩
    · exact ⟨u, hu, Or.inl (by rw [h, N.α_α'])⟩
lemma isTreeDart_par {u : N.Vertex} (hu : u ≠ r) : T.IsTreeDart (T.par u) := ⟨u, hu, Or.inl rfl⟩
lemma isTreeDart_α_par {u : N.Vertex} (hu : u ≠ r) : T.IsTreeDart (N.α (T.par u)) :=
  ⟨u, hu, Or.inr rfl⟩
lemma head_α_par (u : N.Vertex) : N.head (N.α (T.par u)) = N.vert (T.par u) := by
  simp [head]
lemma vert_α_par {u : N.Vertex} (hu : u ≠ r) : N.vert (N.α (T.par u)) = u := T.head_par u hu
public noncomputable def pot (η : D → ℤ) (v : N.Vertex) : ℤ :=
  if h : v = r then 0 else η (T.par v) + pot η (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h
lemma pot_root (η : D → ℤ) : T.pot η r = 0 := by
  rw [pot]; simp
lemma pot_of_ne (η : D → ℤ) {v : N.Vertex} (hv : v ≠ r) :
    T.pot η v = η (T.par v) + T.pot η (N.vert (T.par v)) := by
  rw [pot, dif_neg hv]
lemma pot_spec (η : D → ℤ) {v : N.Vertex} (hv : v ≠ r) :
    η (T.par v) = T.pot η v - T.pot η (N.vert (T.par v)) := by
  rw [T.pot_of_ne η hv]; ring
lemma eq_coboundary_of_isTreeDart (η : D → ℤ) (hα : ∀ d, η (N.α d) = -η d) {d : D}
    (hd : T.IsTreeDart d) : η d = T.pot η (N.head d) - T.pot η (N.vert d) := by
  obtain ⟨u, hu, rfl | rfl⟩ := hd
  · rw [T.pot_spec η hu, T.head_par u hu]
  · rw [hα, T.pot_spec η hu, T.head_α_par u, T.vert_α_par hu]
    ring
public noncomputable def up (v : N.Vertex) : D → ℤ :=
  if h : v = r then 0 else Pi.single (N.α (T.par v)) 1 + up (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h
lemma up_root : T.up r = 0 := by
  rw [up]; simp
lemma up_of_ne {v : N.Vertex} (hv : v ≠ r) :
    T.up v = Pi.single (N.α (T.par v)) 1 + T.up (N.vert (T.par v)) := by
  rw [up, dif_neg hv]
lemma up_supp {v : N.Vertex} {d : D} (h : T.up v d ≠ 0) : ∃ u, u ≠ r ∧ d = N.α (T.par u) := by
  revert h
  refine T.ind (fun v => T.up v d ≠ 0 → ∃ u, u ≠ r ∧ d = N.α (T.par u)) ?_ ?_ v
  · intro h
    rw [T.up_root] at h
    exact absurd rfl h
  · intro v hv ih h
    rw [T.up_of_ne hv, Pi.add_apply, Pi.single_apply] at h
    by_cases hd : d = N.α (T.par v)
    · exact ⟨v, hv, hd⟩
    · rw [if_neg hd, zero_add] at h
      exact ih h
lemma chainBd_up (v w : N.Vertex) :
    N.chainBd (T.up v) w = (if v = w then 1 else 0) - (if r = w then 1 else 0) := by
  refine T.ind (fun v => N.chainBd (T.up v) w = (if v = w then 1 else 0) - (if r = w then 1 else 0))
    ?_ ?_ v
  · rw [T.up_root, N.chainBd_zero, sub_self]
  · intro v hv ih
    rw [T.up_of_ne hv, N.chainBd_add, N.chainBd_single, ih, T.vert_α_par hv, T.head_α_par v]
    ring
public noncomputable def loop (x : D) : D → ℤ := Pi.single x 1 + T.up (N.head x) - T.up (N.vert x)
lemma loop_balanced (x : D) : N.BalancedN (T.loop x) := by
  intro w
  show N.chainBd (T.loop x) w = 0
  unfold loop
  rw [N.chainBd_sub, N.chainBd_add, N.chainBd_single, T.chainBd_up, T.chainBd_up]
  ring
lemma up_eq_zero_of_not_isTreeDart {d : D} (hd : ¬ T.IsTreeDart d) (v : N.Vertex) :
    T.up v d = 0 := by
  by_contra h
  obtain ⟨u, hu, rfl⟩ := T.up_supp h
  exact hd (T.isTreeDart_α_par hu)
lemma loop_supp (x : D) {d : D} (h : T.loop x d ≠ 0) : d = x ∨ T.IsTreeDart d := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hdx, hd⟩ := hcon
  apply h
  simp only [loop, Pi.sub_apply, Pi.add_apply, Pi.single_apply, if_neg hdx,
    T.up_eq_zero_of_not_isTreeDart hd]
  ring
lemma loop_self (x : D) (hx : ¬ T.IsTreeDart x) : T.loop x x = 1 := by
  simp only [loop, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same,
    T.up_eq_zero_of_not_isTreeDart hx]
  ring
lemma loop_eq_zero (x : D) {d : D} (hd : ¬ T.IsTreeDart d) (hdx : d ≠ x) : T.loop x d = 0 := by
  by_contra h
  rcases T.loop_supp x h with h' | h'
  · exact hdx h'
  · exact hd h'
theorem eq_zero_of_balanced (f : D → ℤ) (hα : ∀ d, f (N.α d) = -f d)
    (hsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => N.vert d = v), f d = 0)
    (hsupp : ∀ d, f d ≠ 0 → T.IsTreeDart d) : f = 0 := by
  classical
  have hpar : ∀ v, v ≠ r → f (T.par v) = 0 := by
    by_contra hcon
    push_neg at hcon
    let S := Finset.univ.filter (fun v => v ≠ r ∧ f (T.par v) ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨v, hv, hf⟩ := hcon
      exact ⟨v, by simp [S, hv, hf]⟩
    obtain ⟨v, hvS, hmax⟩ := S.exists_max_image T.dist hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
    obtain ⟨hvr, hfv⟩ := hvS
    have hsv := hsum v
    rw [Finset.sum_eq_single (N.α (T.par v))] at hsv
    · rw [hα] at hsv
      exact hfv (neg_eq_zero.1 hsv)
    · intro d hd hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      by_contra hfd
      obtain ⟨u, hu, hdu | hdu⟩ := hsupp d hfd
      · subst hdu
        have hlt : T.dist v < T.dist u := by rw [← hd]; exact T.dist_lt u hu
        have huS : u ∈ S := by simp [S, hu, hfd]
        have := hmax u huS
        omega
      · apply hne
        have huv : u = v := by rw [← T.vert_α_par hu, ← hdu]; exact hd
        rw [hdu, huv]
    · intro h
      exfalso
      apply h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact T.vert_α_par hvr
  funext d
  by_contra hfd
  obtain ⟨u, hu, hdu | hdu⟩ := hsupp d hfd
  · exact hfd (by rw [hdu]; exact hpar u hu)
  · apply hfd
    rw [hdu, hα, hpar u hu, neg_zero]
    rfl
public def edges : Finset N.Edge :=
  (Finset.univ.filter (fun v => v ≠ r)).image (fun v => N.edge (T.par v))
lemma mem_edges_edge (d : D) : N.edge d ∈ T.edges ↔ T.IsTreeDart d := by
  unfold edges IsTreeDart
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, (N.edge_eq_edge_iff_or _ _).1 he.symm⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, ((N.edge_eq_edge_iff_or _ _).2 h).symm⟩
theorem card_edges : T.edges.card = Fintype.card N.Vertex - 1 := by
  classical
  unfold edges
  rw [Finset.card_image_of_injOn]
  · rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  · intro v hv w hw hvw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hw
    rcases (N.edge_eq_edge_iff_or _ _).1 hvw with h | h
    · rw [← T.head_par v hv, ← T.head_par w hw, h]
    · exfalso
      have h1 : N.vert (T.par v) = w := by rw [h]; exact T.head_par w hw
      have h2 : N.vert (T.par w) = v := by
        have := T.head_par v hv
        rw [h, T.head_α_par] at this
        exact this
      have a1 := T.dist_lt v hv
      have a2 := T.dist_lt w hw
      rw [h1] at a1
      rw [h2] at a2
      omega
lemma sigma_ne_of_not_isTreeDart {d : D} (hd : ¬ T.IsTreeDart d) : N.σ d ≠ d := by
  classical
  intro hσ
  have honly : ∀ e, N.vert e = N.vert d → e = d := by
    intro e he
    rw [vert_eq_iff] at he
    exact (he.symm.eq_of_left hσ).symm
  by_cases hv : N.vert d = r
  · have hne : N.head d ≠ r := by
      intro h
      have := honly (N.α d) (by rw [hv]; exact h)
      exact N.α_ne d this
    let S := Finset.univ.filter (fun u => u ≠ r)
    obtain ⟨u, huS, hmin⟩ := S.exists_min_image T.dist ⟨N.head d, by simp [S, hne]⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS
    have hw : N.vert (T.par u) = r := by
      by_contra hw
      have := hmin (N.vert (T.par u)) (by simp [S, hw])
      have := T.dist_lt u huS
      omega
    apply hd
    exact ⟨u, huS, Or.inl (honly _ (by rw [hw, hv])).symm⟩
  · apply hd
    exact ⟨N.vert d, hv, Or.inr (honly _ (T.head_par _ hv)).symm⟩
public noncomputable def upList (v : N.Vertex) : List D :=
  if h : v = r then [] else N.α (T.par v) :: upList (N.vert (T.par v))
termination_by T.dist v
decreasing_by exact T.dist_lt v h
lemma upList_root : T.upList r = [] := by
  rw [upList]; simp
lemma upList_of_ne {v : N.Vertex} (hv : v ≠ r) :
    T.upList v = N.α (T.par v) :: T.upList (N.vert (T.par v)) := by
  rw [upList, dif_neg hv]
lemma isVWalk_upList (v : N.Vertex) : N.IsVWalk v (T.upList v) r := by
  refine T.ind (fun v => N.IsVWalk v (T.upList v) r) ?_ ?_ v
  · rw [T.upList_root]; rfl
  · intro v hv ih
    rw [T.upList_of_ne hv, isVWalk_cons, T.head_α_par]
    exact ⟨T.vert_α_par hv, ih⟩
lemma mem_upList {v : N.Vertex} {d : D} (h : d ∈ T.upList v) : T.IsTreeDart d := by
  revert h
  refine T.ind (fun v => d ∈ T.upList v → T.IsTreeDart d) ?_ ?_ v
  · intro h
    rw [T.upList_root] at h
    simp at h
  · intro v hv ih h
    rw [T.upList_of_ne hv, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; exact T.isTreeDart_α_par hv
    · exact ih h
lemma sum_up_mul (g : D → ℤ) (v : N.Vertex) :
    ∑ d, T.up v d * g d = ((T.upList v).map g).sum := by
  refine T.ind (fun v => ∑ d, T.up v d * g d = ((T.upList v).map g).sum) ?_ ?_ v
  · rw [T.up_root, T.upList_root]; simp
  · intro v hv ih
    rw [T.up_of_ne hv, T.upList_of_ne hv, List.map_cons, List.sum_cons, ← ih]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
public noncomputable def loopList (x : D) : List D :=
  (T.upList (N.vert x)).reverse.map N.α ++ x :: T.upList (N.head x)
lemma isVWalk_loopList (x : D) : N.IsVWalk r (T.loopList x) r := by
  unfold loopList
  refine (T.isVWalk_upList _).reverse.append ?_
  rw [isVWalk_cons]
  exact ⟨rfl, T.isVWalk_upList _⟩
lemma mem_loopList {x d : D} (h : d ∈ T.loopList x) : d = x ∨ T.IsTreeDart d := by
  unfold loopList at h
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_cons] at h
  rcases h with ⟨e, he, rfl⟩ | h | h
  · exact Or.inr ((T.isTreeDart_α).2 (T.mem_upList he))
  · exact Or.inl h
  · exact Or.inr (T.mem_upList h)
lemma loopList_ne_nil (x : D) : T.loopList x ≠ [] := by
  simp [loopList]
lemma sum_loopList (x : D) (g : D → ℤ) (hg : ∀ d, g (N.α d) = -g d) :
    ((T.loopList x).map g).sum = ∑ d, T.loop x d * g d := by
  have hrev : ∀ L : List D, ((L.reverse.map N.α).map g).sum = -(L.map g).sum := by
    intro L
    rw [List.map_map, List.map_reverse, List.sum_reverse]
    induction L with
    | nil => simp
    | cons d L ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
      ring
  unfold loopList loop
  rw [List.map_append, List.sum_append, hrev, ← T.sum_up_mul, List.map_cons, List.sum_cons,
    ← T.sum_up_mul]
  simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring
end BFSTree
end CMap
end GNW
end

-- === MOD 39: GNW.TorusHomologyTree ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
namespace TorusCoords
variable {M} (τ : M.TorusCoords)
public def WalkSurj : Prop :=
  ∀ t : ℤ × ℤ, t ≠ 0 → ∃ (n : ℕ) (S : M.VFCurve n), ∀ m : D → ℤ,
    S.crossingN (M.flowN m) = t.1 * (τ.pairN m).1 + t.2 * (τ.pairN m).2
public def ZeroClassBd : Prop :=
  ∀ n : D → ℤ, M.BalancedN n → τ.pairN n = 0 →
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d))
end TorusCoords
public structure TreeCotree where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
  x : D
  y : D
  x_T : ¬ T.IsTreeDart x
  x_T' : ¬ T'.IsTreeDart x
  y_T : ¬ T.IsTreeDart y
  y_T' : ¬ T'.IsTreeDart y
  edge_ne : M.edge x ≠ M.edge y
  cover : ∀ d, T.IsTreeDart d ∨ T'.IsTreeDart d ∨ d = x ∨ d = M.α x ∨ d = y ∨ d = M.α y
theorem exists_treeCotree (h : M.IsTorus) [Nonempty D] : Nonempty M.TreeCotree := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hreach : ∀ v, Relation.ReflTransGen (M.AStep fun _ => True) (M.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := M.vert_surjective v
    induction h.1 d0 e with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rw [M.vert_σ]; exact ih
      · exact ih.tail ⟨_, trivial, rfl, rfl⟩
  obtain ⟨T⟩ := M.exists_bfsTree (fun _ => True) (M.vert d0) hreach
  have hreach' : ∀ v, Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d)
      (M.homDual.vert d0) v := by
    let R : M.homDual.Vertex → Prop := fun v =>
      Relation.ReflTransGen (M.homDual.AStep fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) v
    let b : M.Face → ℤ := fun F => if R F then 1 else 0
    have hbal : M.BalancedN (fun d => b (M.face d)) := M.balancedN_face b
    have hsupp : ∀ d, M.flowN (fun d => b (M.face d)) d ≠ 0 → T.IsTreeDart d := by
      intro d hd
      by_contra hT
      apply hd
      have step1 : R (M.face d) → R (M.face (M.α d)) := fun hR => hR.tail ⟨d, hT, rfl, rfl⟩
      have hT' : ¬ T.IsTreeDart (M.α d) := fun h' => hT ((T.isTreeDart_α).1 h')
      have step2 : R (M.face (M.α d)) → R (M.face d) := fun hR =>
        hR.tail ⟨M.α d, hT', rfl, by show M.face (M.α (M.α d)) = M.face d; rw [M.α_α']⟩
      simp only [flowN, b]
      by_cases h1 : R (M.face d)
      · rw [if_pos h1, if_pos (step1 h1), sub_self]
      · rw [if_neg h1, if_neg (fun h2 => h1 (step2 h2)), sub_self]
    have hf := T.eq_zero_of_balanced _ (M.flowN_α _) hbal hsupp
    have hc : ∀ d, b (M.face (M.α d)) = b (M.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (M.face e) = b (M.face d0) := by
      intro e
      induction h.1 d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← M.face_α_eq_face_σ, hc]; exact ih
        · rw [hc]; exact ih
    intro v
    obtain ⟨e, rfl⟩ := M.homDual.vert_surjective v
    have h0 : b (M.face d0) = 1 := if_pos Relation.ReflTransGen.refl
    have := hall e
    rw [h0] at this
    simp only [b] at this
    split_ifs at this with hR
    · exact hR
    · exact absurd this (by norm_num)
  obtain ⟨T'⟩ := M.homDual.exists_bfsTree (fun d => ¬ T.IsTreeDart d) (M.homDual.vert d0) hreach'
  have hdual : ∀ d, T'.IsTreeDart d → ¬ T.IsTreeDart d := by
    rintro d ⟨u, hu, rfl | rfl⟩
    · exact T'.par_A u hu
    · exact fun h' => T'.par_A u hu ((T.isTreeDart_α).1 h')
  have hV : Fintype.card M.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.vert d0⟩
  have hF : Fintype.card M.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.homDual.vert d0⟩
  have heu : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge +
      Fintype.card M.homDual.Vertex = 0 := by
    have := h.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card M.Face = Fintype.card M.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset M.Edge := T.edges
  let E2 : Finset M.Edge := T'.edges
  have hmem1 : ∀ d, M.edge d ∈ E1 ↔ T.IsTreeDart d := T.mem_edges_edge
  have hmem2 : ∀ d, M.edge d ∈ E2 ↔ T'.IsTreeDart d := T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact hdual d ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card M.Vertex - 1 := T.card_edges
  have hc2 : E2.card = Fintype.card M.homDual.Vertex - 1 := T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 2 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  obtain ⟨e1, e2, hne, hLeq⟩ := Finset.card_eq_two.1 hL
  obtain ⟨x, rfl⟩ := M.edge_surjective e1
  obtain ⟨y, rfl⟩ := M.edge_surjective e2
  have hx : M.edge x ∈ (E1 ∪ E2)ᶜ := by rw [hLeq]; simp
  have hy : M.edge y ∈ (E1 ∪ E2)ᶜ := by rw [hLeq]; simp
  simp only [Finset.mem_compl, Finset.mem_union, not_or] at hx hy
  refine ⟨⟨M.vert d0, T, M.homDual.vert d0, T', x, y, fun h' => hx.1 ((hmem1 x).2 h'),
    fun h' => hx.2 ((hmem2 x).2 h'), fun h' => hy.1 ((hmem1 y).2 h'),
    fun h' => hy.2 ((hmem2 y).2 h'), hne, fun d => ?_⟩⟩
  by_cases h1 : T.IsTreeDart d
  · exact Or.inl h1
  by_cases h2 : T'.IsTreeDart d
  · exact Or.inr (Or.inl h2)
  have hd : M.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [hLeq, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd | hd
  · rcases (M.edge_eq_edge_iff_or x d).1 hd with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases (M.edge_eq_edge_iff_or y d).1 hd with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
namespace TreeCotree
variable {M} (K : M.TreeCotree)
lemma dual_not_tree {d : D} (h : K.T'.IsTreeDart d) : ¬ K.T.IsTreeDart d := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  · exact K.T'.par_A u hu
  · exact fun h' => K.T'.par_A u hu ((K.T.isTreeDart_α).1 h')
lemma not_tree_α {d : D} (h : ¬ K.T.IsTreeDart d) : ¬ K.T.IsTreeDart (M.α d) :=
  fun h' => h ((K.T.isTreeDart_α).1 h')
lemma not_dual_α {d : D} (h : ¬ K.T'.IsTreeDart d) : ¬ K.T'.IsTreeDart (M.α d) :=
  fun h' => h ((K.T'.isTreeDart_α).1 h')
public noncomputable def ωz (z : D) (d : D) : ℤ := M.flowN (K.T'.loop z) d
lemma ωz_α (z d : D) : K.ωz z (M.α d) = -K.ωz z d := M.flowN_α _ d
lemma ωz_face (z : D) (F : M.Face) :
    ∑ d ∈ Finset.univ.filter (fun d => M.face d = F), K.ωz z d = 0 :=
  K.T'.loop_balanced z F
lemma ωz_tree (z : D) {d : D} (hd : K.T.IsTreeDart d) (hz : ¬ K.T.IsTreeDart z) :
    K.ωz z d = 0 := by
  have h1 : K.T'.loop z d = 0 :=
    K.T'.loop_eq_zero z (fun h => K.dual_not_tree h hd) (fun h => hz (h ▸ hd))
  have hd' : K.T.IsTreeDart (M.α d) := (K.T.isTreeDart_α).2 hd
  have h2 : K.T'.loop z (M.α d) = 0 :=
    K.T'.loop_eq_zero z (fun h => K.dual_not_tree h hd') (fun h => hz (h ▸ hd'))
  show K.T'.loop z d - K.T'.loop z (M.α d) = 0
  rw [h1, h2, sub_zero]
lemma ωz_self {z : D} (hz : ¬ K.T'.IsTreeDart z) : K.ωz z z = 1 := by
  have h2 : K.T'.loop z (M.α z) = 0 := K.T'.loop_eq_zero z (K.not_dual_α hz) (M.α_ne z)
  show K.T'.loop z z - K.T'.loop z (M.α z) = 1
  rw [K.T'.loop_self z hz, h2, sub_zero]
lemma ωz_other {z w : D} (hw : ¬ K.T'.IsTreeDart w) (hne : M.edge w ≠ M.edge z) :
    K.ωz z w = 0 := by
  have h1 : K.T'.loop z w = 0 := K.T'.loop_eq_zero z hw (fun h => hne (by rw [h]))
  have h2 : K.T'.loop z (M.α w) = 0 :=
    K.T'.loop_eq_zero z (K.not_dual_α hw) (fun h => hne (by rw [← h, M.edge_α]))
  show K.T'.loop z w - K.T'.loop z (M.α w) = 0
  rw [h1, h2, sub_zero]
public noncomputable def coords : M.TorusCoords where
  ω d := (K.ωz K.x d, K.ωz K.y d)
  ω_α d := by
    rw [K.ωz_α, K.ωz_α]
    rfl
  ω_face F := by
    ext
    · rw [Prod.fst_sum]; exact K.ωz_face K.x F
    · rw [Prod.snd_sum]; exact K.ωz_face K.y F
@[simp] lemma coords_ω (d : D) : K.coords.ω d = (K.ωz K.x d, K.ωz K.y d) := rfl
lemma coords_ω_tree {d : D} (hd : K.T.IsTreeDart d) : K.coords.ω d = 0 := by
  rw [coords_ω, K.ωz_tree K.x hd K.x_T, K.ωz_tree K.y hd K.y_T]
  rfl
lemma coords_ω_x : K.coords.ω K.x = (1, 0) := by
  rw [coords_ω, K.ωz_self K.x_T', K.ωz_other K.x_T' K.edge_ne]
lemma coords_ω_y : K.coords.ω K.y = (0, 1) := by
  rw [coords_ω, K.ωz_self K.y_T', K.ωz_other K.y_T' (Ne.symm K.edge_ne)]
lemma pairN_loop {z : D} (hz : ¬ K.T.IsTreeDart z) :
    K.coords.pairN (K.T.loop z) = K.coords.ω z := by
  unfold TorusCoords.pairN
  rw [Finset.sum_eq_single z]
  · rw [K.T.loop_self z hz, one_smul]
  · intro d _ hdz
    by_cases h0 : K.T.loop z d = 0
    · rw [h0, zero_smul]
    · rcases K.T.loop_supp z h0 with h | h
      · exact absurd h hdz
      · rw [K.coords_ω_tree h, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h
lemma sum_loop_mul {η : D → ℤ} (hηα : ∀ d, η (M.α d) = -η d) {z : D}
    (hz : ¬ K.T.IsTreeDart z) :
    ∑ e, K.T.loop z e * η e =
      η z - (K.T.pot η (M.head z) - K.T.pot η (M.vert z)) := by
  set a := K.T.pot η
  have h1 : ∑ e, K.T.loop z e * η e =
      ∑ e, K.T.loop z e * (η e - (a (M.head e) - a (M.vert e))) +
        ∑ e, K.T.loop z e * (a (M.head e) - a (M.vert e)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h1, M.sum_mul_coboundary (K.T.loop_balanced z) a, add_zero, Finset.sum_eq_single z]
  · rw [K.T.loop_self z hz, one_mul]
  · intro e _ hez
    by_cases h0 : K.T.loop z e = 0
    · rw [h0, zero_mul]
    · rcases K.T.loop_supp z h0 with h | h
      · exact absurd h hez
      · rw [K.T.eq_coboundary_of_isTreeDart η hηα h, sub_self, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ z) h
public noncomputable def basis : K.coords.Basis where
  nx := K.T.loop K.x
  ny := K.T.loop K.y
  nx_bal := K.T.loop_balanced K.x
  ny_bal := K.T.loop_balanced K.y
  pair_x := by rw [K.pairN_loop K.x_T, K.coords_ω_x]
  pair_y := by rw [K.pairN_loop K.y_T, K.coords_ω_y]
  decomp η hη := by
    obtain ⟨hηα, hηF⟩ := hη
    set a := K.T.pot η with ha
    rw [K.sum_loop_mul hηα K.x_T, K.sum_loop_mul hηα K.y_T, ← ha]
    refine ⟨a, fun d => ?_⟩
    set c1 := η K.x - (a (M.head K.x) - a (M.vert K.x))
    set c2 := η K.y - (a (M.head K.y) - a (M.vert K.y))
    let ζ : D → ℤ := fun d =>
      η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d - c2 * K.ωz K.y d
    have hζα : ∀ d, ζ (M.homDual.α d) = -ζ d := by
      intro d
      show η (M.α d) - (a (M.head (M.α d)) - a (M.vert (M.α d))) - c1 * K.ωz K.x (M.α d) -
        c2 * K.ωz K.y (M.α d) = -(η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d -
          c2 * K.ωz K.y d)
      have hh : M.head (M.α d) = M.vert d := by simp [head]
      rw [hηα, hh, K.ωz_α, K.ωz_α]
      show -η d - (a (M.vert d) - a (M.head d)) - c1 * -K.ωz K.x d - c2 * -K.ωz K.y d = _
      ring
    have hζsum : ∀ v : M.homDual.Vertex,
        ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), ζ d = 0 := by
      intro v
      have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), η d = 0 := hηF v
      have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v),
          (a (M.head d) - a (M.vert d)) = 0 := M.sum_face_coboundary a v
      have e3 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), K.ωz K.x d = 0 :=
        K.ωz_face K.x v
      have e4 : ∑ d ∈ Finset.univ.filter (fun d => M.homDual.vert d = v), K.ωz K.y d = 0 :=
        K.ωz_face K.y v
      simp only [ζ]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2,
        ← Finset.mul_sum, ← Finset.mul_sum, e3, e4]
      ring
    have hζx : ζ K.x = 0 := by
      show η K.x - (a (M.head K.x) - a (M.vert K.x)) - c1 * K.ωz K.x K.x - c2 * K.ωz K.y K.x = 0
      rw [K.ωz_self K.x_T', K.ωz_other K.x_T' K.edge_ne]
      ring
    have hζy : ζ K.y = 0 := by
      show η K.y - (a (M.head K.y) - a (M.vert K.y)) - c1 * K.ωz K.x K.y - c2 * K.ωz K.y K.y = 0
      rw [K.ωz_self K.y_T', K.ωz_other K.y_T' (Ne.symm K.edge_ne)]
      ring
    have hζsupp : ∀ d, ζ d ≠ 0 → K.T'.IsTreeDart d := by
      intro d hd
      rcases K.cover d with h | h | rfl | rfl | rfl | rfl
      · exfalso
        apply hd
        show η d - (a (M.head d) - a (M.vert d)) - c1 * K.ωz K.x d - c2 * K.ωz K.y d = 0
        rw [K.T.eq_coboundary_of_isTreeDart η hηα h, K.ωz_tree K.x h K.x_T,
          K.ωz_tree K.y h K.y_T]
        ring
      · exact h
      · exact absurd hζx hd
      · exact absurd ((hζα K.x).trans (by rw [hζx, neg_zero])) hd
      · exact absurd hζy hd
      · exact absurd ((hζα K.y).trans (by rw [hζy, neg_zero])) hd
    have hζ := K.T'.eq_zero_of_balanced ζ hζα hζsum hζsupp
    have := congrFun hζ d
    simp only [ζ, Pi.zero_apply] at this
    simp only [coords_ω]
    linarith
lemma mem_loopList_not_tree {z d : D} (hz : ¬ K.T.IsTreeDart z) (h : d ∈ K.T'.loopList z) :
    ¬ K.T.IsTreeDart d := by
  rcases K.T'.mem_loopList h with rfl | h'
  · exact hz
  · exact K.dual_not_tree h'
lemma sum_loopList_flowN (z : D) (m : D → ℤ) :
    ((K.T'.loopList z).map (M.flowN m)).sum = ∑ d, m d * K.ωz z d := by
  rw [K.T'.sum_loopList z (M.flowN m) (fun d => M.flowN_α m d)]
  exact M.sum_mul_flowN_comm _ _
theorem walkSurj : K.coords.WalkSurj := by
  intro t ht
  let L := M.homDual.powList (K.T'.loopList K.x) t.1 ++ M.homDual.powList (K.T'.loopList K.y) t.2
  have hw : M.homDual.IsVWalk K.r' L K.r' :=
    ((K.T'.isVWalk_loopList K.x).powList t.1).append ((K.T'.isVWalk_loopList K.y).powList t.2)
  have hL : L ≠ [] := by
    by_cases h1 : t.1 = 0
    · have h2 : t.2 ≠ 0 := fun h2 => ht (Prod.ext h1 h2)
      simp only [L, ne_eq, List.append_eq_nil_iff, not_and_or]
      exact Or.inr (M.homDual.powList_ne_nil (K.T'.loopList_ne_nil _) h2)
    · simp only [L, ne_eq, List.append_eq_nil_iff, not_and_or]
      exact Or.inl (M.homDual.powList_ne_nil (K.T'.loopList_ne_nil _) h1)
  have hσ : ∀ d ∈ L, M.σ d ≠ d := by
    intro d hd
    apply K.T.sigma_ne_of_not_isTreeDart
    simp only [L, List.mem_append] at hd
    rcases hd with hd | hd
    · rcases M.homDual.mem_powList hd with h | ⟨e, he, rfl⟩
      · exact K.mem_loopList_not_tree K.x_T h
      · exact K.not_tree_α (K.mem_loopList_not_tree K.x_T he)
    · rcases M.homDual.mem_powList hd with h | ⟨e, he, rfl⟩
      · exact K.mem_loopList_not_tree K.y_T h
      · exact K.not_tree_α (K.mem_loopList_not_tree K.y_T he)
  obtain ⟨n, S, hS⟩ := M.exists_curve_of_dualWalk hL hw hσ
  refine ⟨n, S, fun m => ?_⟩
  rw [hS, List.map_append, List.sum_append,
    M.homDual.sum_powList _ _ (fun d => M.flowN_α m d),
    M.homDual.sum_powList _ _ (fun d => M.flowN_α m d),
    K.sum_loopList_flowN, K.sum_loopList_flowN, TorusCoords.pairN_fst, TorusCoords.pairN_snd]
  rfl
theorem zeroClassBd : K.coords.ZeroClassBd := by
  intro n hn h0
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := K.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d =>
    M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, K.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [K.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
    ring
  have hgα : ∀ d, g (M.α d) = -g d := by
    intro d
    show M.flowN n (M.α d) - (p (M.homDual.head (M.α d)) - p (M.homDual.vert (M.α d))) =
      -(M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)))
    have hh : M.homDual.head (M.α d) = M.homDual.vert d := by
      show M.face (M.α (M.α d)) = M.face d
      rw [M.α_α']
    have hv : M.homDual.vert (M.α d) = M.homDual.head d := rfl
    rw [M.flowN_α, hh, hv]
    ring
  have hgz : ∀ z, ¬ K.T'.IsTreeDart z → ∑ d, n d * K.ωz z d = g z := by
    intro z hz
    show ∑ d, n d * M.flowN (K.T'.loop z) d = g z
    rw [← M.sum_mul_flowN_comm]
    have h1 : ∑ d, K.T'.loop z d * M.flowN n d = ∑ d, K.T'.loop z d * g d +
        ∑ d, K.T'.loop z d * (p (M.homDual.head d) - p (M.homDual.vert d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [h1, M.homDual.sum_mul_coboundary (K.T'.loop_balanced z) p, add_zero,
      Finset.sum_eq_single z]
    · rw [K.T'.loop_self z hz, one_mul]
    · intro e _ hez
      by_cases h0 : K.T'.loop z e = 0
      · rw [h0, zero_mul]
      · rcases K.T'.loop_supp z h0 with h | h
        · exact absurd h hez
        · rw [hg_dual e h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ z) h
  have hx0 : ∑ d, n d * K.ωz K.x d = 0 := by
    have := congrArg Prod.fst h0
    rw [TorusCoords.pairN_fst] at this
    simpa using this
  have hy0 : ∑ d, n d * K.ωz K.y d = 0 := by
    have := congrArg Prod.snd h0
    rw [TorusCoords.pairN_snd] at this
    simpa using this
  have hgx : g K.x = 0 := by rw [← hgz K.x K.x_T', hx0]
  have hgy : g K.y = 0 := by rw [← hgz K.y K.y_T', hy0]
  have hgsupp : ∀ d, g d ≠ 0 → K.T.IsTreeDart d := by
    intro d hd
    rcases K.cover d with h | h | rfl | rfl | rfl | rfl
    · exact h
    · exact absurd (hg_dual d h) hd
    · exact absurd hgx hd
    · exact absurd (by rw [hgα, hgx, neg_zero]) hd
    · exact absurd hgy hd
    · exact absurd (by rw [hgα, hgy, neg_zero]) hd
  have hgsum : ∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d = 0 := by
    intro v
    have e1 := hn v
    have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
        (p (M.homDual.vert d) - p (M.homDual.head d)) = 0 := M.balancedN_face p v
    have : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), g d =
        ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN n d +
          ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v),
            (p (M.homDual.vert d) - p (M.homDual.head d)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by simp only [g]; ring
    rw [this, e1, e2, add_zero]
  have hg := K.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨fun F => -p F, fun d => ?_⟩
  have := congrFun hg d
  simp only [g, Pi.zero_apply] at this
  show M.flowN n d = -p (M.homDual.vert d) - -p (M.homDual.head d)
  linarith
end TreeCotree
theorem exists_torusCoords_basis (h : M.IsTorus) [Nonempty D] :
    ∃ τ : M.TorusCoords, Nonempty τ.Basis ∧ τ.WalkSurj ∧ τ.ZeroClassBd := by
  obtain ⟨K⟩ := M.exists_treeCotree h
  exact ⟨K.coords, ⟨K.basis⟩, K.walkSurj, K.zeroClassBd⟩
end CMap
end GNW
end

-- === MOD 40: GNW.TorusHomology ===
section
open Equiv Function
namespace GNW
namespace TorusHomologyAux
lemma sameCycle_const_of_invariant {X : Type*} {π : Perm X} {v : X → ℤ} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
public def flipV (u : ℤ × ℤ) : ℤ × ℤ := (u.1, -u.2)
public def flipHom : ℤ × ℤ →+ ℤ × ℤ where
  toFun := flipV
  map_zero' := by simp [flipV]
  map_add' x y := by
    simp only [flipV, Prod.fst_add, Prod.snd_add]
    ext <;> simp; ring
@[simp] lemma flipHom_apply (u : ℤ × ℤ) : flipHom u = flipV u := rfl
@[simp] lemma flipV_flipV (u : ℤ × ℤ) : flipV (flipV u) = u := by simp [flipV]
lemma det_flipV (x y : ℤ × ℤ) : det (flipV x) (flipV y) = - det x y := by
  simp only [det, flipV]; ring
lemma flipV_ne_zero {u : ℤ × ℤ} (hu : u ≠ 0) : flipV u ≠ 0 := by
  intro h; apply hu
  rw [← flipV_flipV u, h]
  ext <;> simp [flipV]
end TorusHomologyAux
open TorusHomologyAux
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
public def radSum {A : Type*} [AddCommGroup A] (g : D → A) : A := ∑ i, (g (S.outC i) - g (S.inC i))
lemma crossingN_eq_radSum {f Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + f (M.σ c)) :
    S.crossingN f = S.radSum Q := by
  unfold crossingN radSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.sum_sector, ← S.pow_sectorLen i, potential_pow' hQ]
  ring
lemma sum_inC_succ {A : Type*} [AddCommMonoid A] (g : D → A) :
    ∑ i, g (S.inC (i + 1)) = ∑ i, g (S.inC i) :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => g (S.inC i))
lemma radSum_vert_face (a : M.Vertex → ℤ) (b : M.Face → ℤ) :
    S.radSum (fun d => a (M.vert d) + b (M.cornerFace d)) = 0 := by
  unfold radSum
  have hv : ∀ i, M.vert (S.outC i) = M.vert (S.inC i) := fun i =>
    ((M.vert_eq_iff _ _).2 (S.same_vertex i)).symm
  calc ∑ i, ((a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
          (a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i))))
      = ∑ i, (b (M.cornerFace (S.inC (i + 1))) - b (M.cornerFace (S.inC i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hv i, S.same_face i]; ring
    _ = 0 := by
        rw [Finset.sum_sub_distrib, S.sum_inC_succ (fun d => b (M.cornerFace d)), sub_self]
end VFCurve
namespace TorusCoords
variable (τ : M.TorusCoords) {n : ℕ}
lemma curveCls_eq_radSum (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = S.radSum (fun d => -G (M.σ d)) := by
  unfold curveCls segDisp VFCurve.radSum
  have h1 : ∀ i, ∑ j ∈ Finset.range (S.segLen i), τ.ω ((M.φ ^ j) (M.σ (S.outC i))) =
      G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i)) := by
    intro i
    rw [← S.pow_segLen i, potential_pow hG]
    abel
  simp only [h1]
  rw [Finset.sum_sub_distrib, S.sum_inC_succ (fun d => G (M.σ d)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel
public def RD (s : ℤ) : Prop :=
  ∀ G : D → ℤ × ℤ, (∀ d, G (M.φ d) = G d + τ.ω d) → ∀ m : D → ℤ, M.BalancedN m → ∀ Q : D → ℤ,
    (∀ c, Q (M.σ c) = Q c + M.flowN m (M.σ c)) →
    ∃ (a : M.Vertex → ℤ) (b : M.Face → ℤ), ∀ d,
      Q d + s * det (τ.pairN m) (G (M.σ d)) + a (M.vert d) = b (M.cornerFace d)
variable {τ}
lemma RD.crossingN {s : ℤ} (hRD : τ.RD s) {m : D → ℤ} (hm : M.BalancedN m)
    (S : M.VFCurve n) :
    S.crossingN (M.flowN m) = s * det (τ.pairN m) (τ.curveCls S) := by
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨a, b, hab⟩ := hRD G hG m hm Q hQ
  rw [S.crossingN_eq_radSum hQ, τ.curveCls_eq_radSum S hG]
  set p := τ.pairN m
  have hQ' : ∀ d, Q d = (-a (M.vert d) + b (M.cornerFace d)) - s * det p (G (M.σ d)) := by
    intro d; have := hab d; linarith
  have h0 : ∑ i, ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
      (-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i)))) = 0 :=
    S.radSum_vert_face (fun v => -a v) b
  unfold VFCurve.radSum
  simp only [hQ']
  rw [det_sum_right, Finset.mul_sum]
  have e : ∀ i, ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
        s * det p (G (M.σ (S.outC i)))) -
      ((-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i))) - s * det p (G (M.σ (S.inC i)))) =
      ((-a (M.vert (S.outC i)) + b (M.cornerFace (S.outC i))) -
        (-a (M.vert (S.inC i)) + b (M.cornerFace (S.inC i)))) +
      s * det p (-G (M.σ (S.outC i)) - -G (M.σ (S.inC i))) := by
    intro i
    rw [det_sub_right, det_neg_right, det_neg_right]
    ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, h0, zero_add]
variable (τ)
public def flip : M.TorusCoords where
  ω d := flipV (τ.ω d)
  ω_α d := by
    rw [τ.ω_α]; simp [flipV]
  ω_face F := by
    show ∑ d ∈ _, flipHom (τ.ω d) = 0
    rw [← map_sum, τ.ω_face, map_zero]
@[simp] lemma flip_ω (d : D) : τ.flip.ω d = flipV (τ.ω d) := rfl
lemma flip_pairN (m : D → ℤ) : τ.flip.pairN m = flipV (τ.pairN m) := by
  unfold pairN
  simp only [flip_ω]
  rw [← flipHom_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_zsmul, flipHom_apply]
lemma flip_cls (C : Finset D) : τ.flip.cls C = flipV (τ.cls C) := by
  rw [cls_eq_pairN, cls_eq_pairN, flip_pairN]
lemma flip_curveCls (S : M.VFCurve n) : τ.flip.curveCls S = flipV (τ.curveCls S) := by
  unfold curveCls segDisp
  simp only [flip_ω]
  rw [← flipHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  rfl
variable {τ}
lemma RD.flip {s : ℤ} (hRD : τ.RD s) : τ.flip.RD (-s) := by
  intro G' hG' m hm Q hQ
  have hG : ∀ d, flipV (G' (M.φ d)) = flipV (G' d) + τ.ω d := by
    intro d
    rw [hG', ← flipHom_apply, map_add, flipHom_apply, flipHom_apply, flip_ω, flipV_flipV]
  obtain ⟨a, b, hab⟩ := hRD (fun d => flipV (G' d)) hG m hm Q hQ
  refine ⟨a, b, fun d => ?_⟩
  rw [← hab d, τ.flip_pairN]
  have : det (τ.pairN m) (flipV (G' (M.σ d))) = - det (flipV (τ.pairN m)) (G' (M.σ d)) := by
    rw [← det_flipV, flipV_flipV]
  simp only [this]
  ring
variable (τ)
public def CrossingFormula : Prop :=
  ∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C → S.crossing C = det (τ.cls C) (τ.curveCls S)
public def CurveSurj : Prop :=
  ∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y
public def HasHeights : Prop :=
  ∀ C : Finset D, M.Balanced C → ∃ h : τ.cover.Face → ℤ,
    (∀ p : D × ℤ × ℤ, h (τ.cover.cornerFace (M.σ p.1, p.2)) =
      h (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
    ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det (τ.cls C) w
public def IsGood : Prop := τ.CrossingFormula ∧ τ.CurveSurj ∧ τ.HasHeights
variable {τ}
lemma RD.crossingFormula (hRD : τ.RD 1) : τ.CrossingFormula := by
  intro n S C hC
  rw [S.crossing_eq_crossingN, M.flow_eq_flowN,
    hRD.crossingN ((M.balanced_iff_balancedN C).1 hC) S, cls_eq_pairN, one_mul]
lemma RD.hasHeights (hRD : τ.RD 1) : τ.HasHeights := by
  intro C hC
  have hm : M.BalancedN (ind C) := (M.balanced_iff_balancedN C).1 hC
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨a, b, hab⟩ := hRD G hG (ind C) hm Q hQ
  set p := τ.pairN (ind C) with hp
  let v : D × ℤ × ℤ → ℤ := fun q => b (M.face q.1) + det p (q.2 - G q.1)
  have hv : ∀ q, v (τ.cover.φ q) = v q := by
    rintro ⟨e, z⟩
    simp only [v, cover_φ_apply, M.face_φ, hG]
    congr 2
    abel
  let h : τ.cover.Face → ℤ := Quotient.lift v (fun q q' hqq => sameCycle_const_of_invariant hv hqq)
  refine ⟨h, ?_, ?_⟩
  · rintro ⟨d, z⟩
    show v (τ.cover.σ (M.σ d, z)) = v (τ.cover.σ (d, z)) + M.flow C (M.σ d)
    simp only [v, cover_σ_apply]
    have e1 := hab d
    have e2 := hab (M.σ d)
    rw [M.vert_σ] at e2
    have e3 := hQ d
    unfold cornerFace at e1 e2
    rw [det_sub_right, det_sub_right, M.flow_eq_flowN]
    linarith
  · intro F w
    induction F using Quotient.inductionOn with
    | h q =>
      rcases q with ⟨e, z⟩
      show v (shift w (e, z)) = v (e, z) + det (τ.cls C) w
      rw [τ.cls_eq_pairN, ← hp]
      simp only [v, shift_apply]
      rw [show z + w - G e = (z - G e) + w by abel, det_add_right]
      ring
lemma curveSurj_of_basis (B : τ.Basis) (hW : τ.WalkSurj) {s : ℤ} (hs0 : s ≠ 0)
    (hRD : τ.RD s) : τ.CurveSurj := by
  intro Y hY
  have ht : ((s * Y.2, -(s * Y.1)) : ℤ × ℤ) ≠ 0 := by
    intro h
    apply hY
    have h1 : s * Y.2 = 0 := congrArg Prod.fst h
    have h2 : -(s * Y.1) = 0 := congrArg Prod.snd h
    have a1 : Y.2 = 0 := (mul_eq_zero.1 h1).resolve_left hs0
    have a2 : Y.1 = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left hs0
    exact Prod.ext a2 a1
  obtain ⟨n, S, hS⟩ := hW _ ht
  refine ⟨n, S, ?_⟩
  have hx := hS B.nx
  have hy := hS B.ny
  rw [hRD.crossingN B.nx_bal S, B.pair_x] at hx
  rw [hRD.crossingN B.ny_bal S, B.pair_y] at hy
  simp only [det] at hx hy
  have a1 : (τ.curveCls S).2 = Y.2 := by
    apply mul_left_cancel₀ hs0
    linear_combination hx
  have a2 : (τ.curveCls S).1 = Y.1 := by
    apply mul_left_cancel₀ hs0
    linear_combination -hy
  exact Prod.ext a2 a1
lemma flip_curveSurj (h : τ.CurveSurj) : τ.flip.CurveSurj := by
  intro Y hY
  obtain ⟨n, S, hS⟩ := h (flipV Y) (flipV_ne_zero hY)
  exact ⟨n, S, by rw [flip_curveCls, hS, flipV_flipV]⟩
lemma flip_zeroClassBd (h : τ.ZeroClassBd) : τ.flip.ZeroClassBd := by
  intro n hn h0
  apply h n hn
  rw [flip_pairN] at h0
  rw [← flipV_flipV (τ.pairN n), h0]
  ext <;> simp [flipV]
theorem exists_good_zero (h : M.IsTorus) [Nonempty D] :
    ∃ τ : M.TorusCoords, τ.IsGood ∧ τ.ZeroClassBd := by
  obtain ⟨τ, ⟨B⟩, hW, hZ⟩ := M.exists_torusCoords_basis h
  obtain ⟨s, hs⟩ := B.exists_radial
  have hRD : τ.RD s := hs
  obtain ⟨n, S, hS⟩ := hW (1, 0) (by simp)
  have hcf := hRD.crossingN B.nx_bal S
  rw [hS B.nx, B.pair_x] at hcf
  simp only [det] at hcf
  have hs1 : s * (τ.curveCls S).2 = 1 := by linear_combination -hcf
  have hs1' : s = 1 ∨ s = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hs1
  have hs0 : s ≠ 0 := by rcases hs1' with rfl | rfl <;> norm_num
  have hsurj := curveSurj_of_basis B hW hs0 hRD
  rcases hs1' with rfl | rfl
  · exact ⟨τ, ⟨hRD.crossingFormula, hsurj, hRD.hasHeights⟩, hZ⟩
  · have hRD' : τ.flip.RD 1 := by simpa using hRD.flip
    exact ⟨τ.flip, ⟨hRD'.crossingFormula, flip_curveSurj hsurj, hRD'.hasHeights⟩,
      flip_zeroClassBd hZ⟩
theorem exists_good (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords, τ.IsGood := by
  obtain ⟨τ, hτ, -⟩ := exists_good_zero h
  exact ⟨τ, hτ⟩
theorem exists_height (hτ : τ.IsGood) (C : Finset D) (hC : M.Balanced C) :
    ∃ h : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, h (τ.cover.cornerFace (M.σ p.1, p.2)) =
        h (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det (τ.cls C) w :=
  hτ.2.2 C hC
theorem flowN_eq_faceBd (hZ : τ.ZeroClassBd) (n : D → ℤ) (hn : M.BalancedN n)
    (h0 : τ.pairN n = 0) :
    ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d)) :=
  hZ n hn h0
theorem flow_eq_faceBd (hZ : τ.ZeroClassBd) (C : Finset D) (hC : M.Balanced C)
    (h0 : τ.cls C = 0) :
    ∃ b : M.Face → ℤ, ∀ d, M.flow C d = b (M.face d) - b (M.face (M.α d)) := by
  rw [cls_eq_pairN] at h0
  exact hZ (ind C) ((M.balanced_iff_balancedN C).1 hC) h0
end TorusCoords
variable (M)
theorem exists_torusCoords (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) := by
  obtain ⟨τ, hτ⟩ := TorusCoords.exists_good h
  exact ⟨τ, hτ.1, hτ.2.1⟩
theorem exists_torusCoords_height (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) ∧
    (∀ C : Finset D, M.Balanced C → ∃ hgt : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, hgt (τ.cover.cornerFace (M.σ p.1, p.2)) =
        hgt (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), hgt (τ.shiftFace w F) = hgt F + det (τ.cls C) w) := by
  obtain ⟨τ, hτ⟩ := TorusCoords.exists_good h
  exact ⟨τ, hτ.1, hτ.2.1, hτ.2.2⟩
theorem exists_torusCoords_full (h : M.IsTorus) [Nonempty D] : ∃ τ : M.TorusCoords,
    (∀ n (S : M.VFCurve n) (C : Finset D), M.Balanced C →
      S.crossing C = det (τ.cls C) (τ.curveCls S)) ∧
    (∀ Y : ℤ × ℤ, Y ≠ 0 → ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y) ∧
    (∀ C : Finset D, M.Balanced C → ∃ hgt : τ.cover.Face → ℤ,
      (∀ p : D × ℤ × ℤ, hgt (τ.cover.cornerFace (M.σ p.1, p.2)) =
        hgt (τ.cover.cornerFace p) + M.flow C (M.σ p.1)) ∧
      ∀ (F : τ.cover.Face) (w : ℤ × ℤ), hgt (τ.shiftFace w F) = hgt F + det (τ.cls C) w) ∧
    (∀ C : Finset D, M.Balanced C → τ.cls C = 0 →
      ∃ b : M.Face → ℤ, ∀ d, M.flow C d = b (M.face d) - b (M.face (M.α d))) ∧
    (∀ n : D → ℤ, M.BalancedN n → τ.pairN n = 0 →
      ∃ b : M.Face → ℤ, ∀ d, M.flowN n d = b (M.face d) - b (M.face (M.α d))) := by
  obtain ⟨τ, hτ, hZ⟩ := TorusCoords.exists_good_zero h
  exact ⟨τ, hτ.1, hτ.2.1, hτ.2.2, fun C hC h0 => TorusCoords.flow_eq_faceBd hZ C hC h0, hZ⟩
end CMap
end GNW
end

-- === MOD 41: GNW.TorusDigraph ===
section
open Equiv Function
namespace GNW
namespace CMap
open Classical
noncomputable section
section Defs
variable {D : Type*} (M : CMap D)
public abbrev Node := D ⊕ M.Vertex
public structure Arc where
  src : M.Node
  lab : Option D
  tgt : M.Node
end Defs
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
public instance : DecidableEq M.Arc := fun a b =>
  decidable_of_iff (a.src = b.src ∧ a.lab = b.lab ∧ a.tgt = b.tgt) (by
    cases a; cases b; simp)
public structure IsFamily (A : Finset D) : Prop where
  out_le : ∀ v, (A.filter fun d => M.vert d = v).card ≤ 1
  in_eq_out : ∀ v, (A.filter fun d => M.head d = v).card = (A.filter fun d => M.vert d = v).card
  α_not_mem : ∀ d ∈ A, M.α d ∉ A
public def IsNode (A : Finset D) : M.Node → Prop
  | Sum.inl d => d ∈ A
  | Sum.inr v => ∀ d ∈ A, M.vert d ≠ v
open Classical in
public noncomputable def vIn (A : Finset D) (v : M.Vertex) : M.Node :=
  if h : ∃ d ∈ A, M.head d = v then Sum.inl (Classical.choose h) else Sum.inr v
open Classical in
public noncomputable def vOut (A : Finset D) (v : M.Vertex) : M.Node :=
  if h : ∃ d ∈ A, M.vert d = v then Sum.inl (Classical.choose h) else Sum.inr v
public def IsArc (A : Finset D) (a : M.Arc) : Prop :=
  (∃ v, a = ⟨M.vIn A v, none, M.vOut A v⟩) ∨
    (∃ e, a = ⟨M.vIn A (M.vert e), some e, M.vOut A (M.head e)⟩)
public def nodeVolt (ω : D → ℤ × ℤ) : M.Node → ℤ × ℤ
  | Sum.inl d => ω d
  | Sum.inr _ => 0
public def labVolt (ω : D → ℤ × ℤ) : Option D → ℤ × ℤ
  | none => 0
  | some e => ω e
public def arcCls (ω : D → ℤ × ℤ) (a : M.Arc) : ℤ × ℤ := M.nodeVolt ω a.src + labVolt ω a.lab
public def walkCls (ω : D → ℤ × ℤ) (W : List M.Arc) : ℤ × ℤ := (W.map (M.arcCls ω)).sum
public structure IsClosedWalk (A : Finset D) (W : List M.Arc) : Prop where
  ne_nil : W ≠ []
  arc : ∀ a ∈ W, M.IsArc A a
  chain : W.map Arc.tgt = (W.rotate 1).map Arc.src
public structure IsSimpleClosedWalk (A : Finset D) (W : List M.Arc) : Prop extends M.IsClosedWalk A W where
  nodup : (W.map Arc.src).Nodup
namespace IsFamily
variable {M} {A : Finset D} (hA : M.IsFamily A)
include hA
lemma out_unique {d d' : D} (hd : d ∈ A) (hd' : d' ∈ A) (h : M.vert d = M.vert d') : d = d' :=
  Finset.card_le_one.1 (hA.out_le (M.vert d)) d (by simp [hd]) d' (by simp [hd', h])
lemma in_le (v : M.Vertex) : (A.filter fun d => M.head d = v).card ≤ 1 :=
  (hA.in_eq_out v).trans_le (hA.out_le v)
lemma in_unique {d d' : D} (hd : d ∈ A) (hd' : d' ∈ A) (h : M.head d = M.head d') : d = d' :=
  Finset.card_le_one.1 (hA.in_le (M.head d)) d (by simp [hd]) d' (by simp [hd', h])
lemma exists_head_iff (v : M.Vertex) : (∃ d ∈ A, M.head d = v) ↔ (∃ d ∈ A, M.vert d = v) := by
  have h := hA.in_eq_out v
  constructor
  · rintro ⟨d, hd, rfl⟩
    have : 0 < (A.filter fun d' => M.head d' = M.head d).card :=
      Finset.card_pos.2 ⟨d, by simp [hd]⟩
    rw [h] at this
    obtain ⟨d', hd'⟩ := Finset.card_pos.1 this
    exact ⟨d', (Finset.mem_filter.1 hd').1, (Finset.mem_filter.1 hd').2⟩
  · rintro ⟨d, hd, rfl⟩
    have : 0 < (A.filter fun d' => M.vert d' = M.vert d).card :=
      Finset.card_pos.2 ⟨d, by simp [hd]⟩
    rw [← h] at this
    obtain ⟨d', hd'⟩ := Finset.card_pos.1 this
    exact ⟨d', (Finset.mem_filter.1 hd').1, (Finset.mem_filter.1 hd').2⟩
end IsFamily
variable {M}
lemma vIn_spec {A : Finset D} {v : M.Vertex} {d : D} (h : M.vIn A v = Sum.inl d) :
    d ∈ A ∧ M.head d = v := by
  unfold vIn at h
  by_cases h1 : ∃ d ∈ A, M.head d = v
  · simp only [h1, ↓reduceDIte, Sum.inl.injEq] at h
    subst h
    exact Classical.choose_spec h1
  · simp only [h1, ↓reduceDIte, reduceCtorEq] at h
lemma vOut_spec {A : Finset D} {v : M.Vertex} {d : D} (h : M.vOut A v = Sum.inl d) :
    d ∈ A ∧ M.vert d = v := by
  unfold vOut at h
  by_cases h1 : ∃ d ∈ A, M.vert d = v
  · simp only [h1, ↓reduceDIte, Sum.inl.injEq] at h
    subst h
    exact Classical.choose_spec h1
  · simp only [h1, ↓reduceDIte, reduceCtorEq] at h
lemma vIn_eq_inr {A : Finset D} {v u : M.Vertex} (h : M.vIn A v = Sum.inr u) :
    u = v ∧ ∀ d ∈ A, M.head d ≠ v := by
  unfold vIn at h
  by_cases h1 : ∃ d ∈ A, M.head d = v
  · simp only [h1, ↓reduceDIte, reduceCtorEq] at h
  · simp only [h1, ↓reduceDIte, Sum.inr.injEq] at h
    subst h
    exact ⟨rfl, fun d hd hdv => h1 ⟨d, hd, hdv⟩⟩
lemma vOut_eq_inr {A : Finset D} {v u : M.Vertex} (h : M.vOut A v = Sum.inr u) :
    u = v ∧ ∀ d ∈ A, M.vert d ≠ v := by
  unfold vOut at h
  by_cases h1 : ∃ d ∈ A, M.vert d = v
  · simp only [h1, ↓reduceDIte, reduceCtorEq] at h
  · simp only [h1, ↓reduceDIte, Sum.inr.injEq] at h
    subst h
    exact ⟨rfl, fun d hd hdv => h1 ⟨d, hd, hdv⟩⟩
lemma vIn_injective (A : Finset D) : Injective (M.vIn A) := by
  intro v v' h
  rcases hv : M.vIn A v with d | u
  · rw [hv] at h
    rw [← (vIn_spec hv).2, ← (vIn_spec h.symm).2]
  · rw [hv] at h
    rw [← (vIn_eq_inr hv).1, (vIn_eq_inr h.symm).1]
lemma vOut_injective (A : Finset D) : Injective (M.vOut A) := by
  intro v v' h
  rcases hv : M.vOut A v with d | u
  · rw [hv] at h
    rw [← (vOut_spec hv).2, ← (vOut_spec h.symm).2]
  · rw [hv] at h
    rw [← (vOut_eq_inr hv).1, (vOut_eq_inr h.symm).1]
lemma vIn_of_not {A : Finset D} {v : M.Vertex} (h : ∀ d ∈ A, M.head d ≠ v) :
    M.vIn A v = Sum.inr v := by
  unfold vIn
  have h1 : ¬ ∃ d ∈ A, M.head d = v := fun ⟨d, hd, hdv⟩ => h d hd hdv
  simp only [h1, ↓reduceDIte]
lemma vOut_of_not {A : Finset D} {v : M.Vertex} (h : ∀ d ∈ A, M.vert d ≠ v) :
    M.vOut A v = Sum.inr v := by
  unfold vOut
  have h1 : ¬ ∃ d ∈ A, M.vert d = v := fun ⟨d, hd, hdv⟩ => h d hd hdv
  simp only [h1, ↓reduceDIte]
namespace IsFamily
variable {A : Finset D} (hA : M.IsFamily A)
include hA
lemma vIn_head {d : D} (hd : d ∈ A) : M.vIn A (M.head d) = Sum.inl d := by
  have h : ∃ d' ∈ A, M.head d' = M.head d := ⟨d, hd, rfl⟩
  unfold vIn
  simp only [h, ↓reduceDIte, Sum.inl.injEq]
  exact hA.in_unique (Classical.choose_spec h).1 hd (Classical.choose_spec h).2
lemma vOut_vert {d : D} (hd : d ∈ A) : M.vOut A (M.vert d) = Sum.inl d := by
  have h : ∃ d' ∈ A, M.vert d' = M.vert d := ⟨d, hd, rfl⟩
  unfold vOut
  simp only [h, ↓reduceDIte, Sum.inl.injEq]
  exact hA.out_unique (Classical.choose_spec h).1 hd (Classical.choose_spec h).2
lemma vIn_eq_inl_iff {v : M.Vertex} {d : D} : M.vIn A v = Sum.inl d ↔ d ∈ A ∧ M.head d = v := by
  constructor
  · exact vIn_spec
  · rintro ⟨hd, rfl⟩; exact hA.vIn_head hd
lemma vOut_eq_inl_iff {v : M.Vertex} {d : D} : M.vOut A v = Sum.inl d ↔ d ∈ A ∧ M.vert d = v := by
  constructor
  · exact vOut_spec
  · rintro ⟨hd, rfl⟩; exact hA.vOut_vert hd
lemma vIn_eq_inr_iff {v : M.Vertex} : M.vIn A v = Sum.inr v ↔ ∀ d ∈ A, M.vert d ≠ v := by
  constructor
  · intro h d hd hdv
    have := (vIn_eq_inr h).2
    obtain ⟨d', hd', h'⟩ := (hA.exists_head_iff v).2 ⟨d, hd, hdv⟩
    exact this d' hd' h'
  · intro h
    apply vIn_of_not
    intro d hd hdv
    obtain ⟨d', hd', h'⟩ := (hA.exists_head_iff v).1 ⟨d, hd, hdv⟩
    exact h d' hd' h'
omit hA in
lemma vOut_eq_inr_iff {v : M.Vertex} : M.vOut A v = Sum.inr v ↔ ∀ d ∈ A, M.vert d ≠ v := by
  constructor
  · exact fun h => (vOut_eq_inr h).2
  · exact vOut_of_not
lemma vIn_eq_inr_iff_vOut {v : M.Vertex} : M.vIn A v = Sum.inr v ↔ M.vOut A v = Sum.inr v := by
  rw [hA.vIn_eq_inr_iff, vOut_eq_inr_iff]
lemma isNode_vIn (v : M.Vertex) : M.IsNode A (M.vIn A v) := by
  rcases h : M.vIn A v with d | u
  · exact (vIn_spec h).1
  · obtain ⟨rfl, -⟩ := vIn_eq_inr h
    exact (hA.vIn_eq_inr_iff).1 h
omit hA in
lemma isNode_vOut (v : M.Vertex) : M.IsNode A (M.vOut A v) := by
  rcases h : M.vOut A v with d | u
  · exact (vOut_spec h).1
  · obtain ⟨rfl, h2⟩ := vOut_eq_inr h
    exact h2
lemma exists_vIn {x : M.Node} (hx : M.IsNode A x) : ∃ v, M.vIn A v = x := by
  rcases x with d | v
  · exact ⟨M.head d, hA.vIn_head hx⟩
  · exact ⟨v, (hA.vIn_eq_inr_iff).2 hx⟩
lemma exists_vOut {x : M.Node} (hx : M.IsNode A x) : ∃ v, M.vOut A v = x := by
  rcases x with d | v
  · exact ⟨M.vert d, hA.vOut_vert hx⟩
  · exact ⟨v, vOut_eq_inr_iff.2 hx⟩
end IsFamily
omit [Fintype D] [DecidableEq D] in
lemma walkCls_append (ω : D → ℤ × ℤ) (W W' : List M.Arc) :
    M.walkCls ω (W ++ W') = M.walkCls ω W + M.walkCls ω W' := by
  simp [walkCls]
omit [Fintype D] [DecidableEq D] in
lemma walkCls_perm (ω : D → ℤ × ℤ) {W W' : List M.Arc} (h : W.Perm W') :
    M.walkCls ω W = M.walkCls ω W' :=
  (h.map _).sum_eq
omit [Fintype D] [DecidableEq D] in
lemma walkCls_flatten (ω : D → ℤ × ℤ) (Ws : List (List M.Arc)) :
    M.walkCls ω Ws.flatten = (Ws.map (M.walkCls ω)).sum := by
  induction Ws with
  | nil => simp [walkCls]
  | cons W Ws ih => simp [walkCls_append, ih]
lemma IsClosedWalk.tgt_perm {A : Finset D} {W : List M.Arc} (hW : M.IsClosedWalk A W) :
    (W.map Arc.tgt).Perm (W.map Arc.src) := by
  rw [hW.chain, List.map_rotate]
  exact List.rotate_perm _ _
variable (M)
public def rewire0 (A : Finset D) (L : List M.Arc) : Finset D :=
  Finset.univ.filter fun d =>
    (d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) ∨ some (M.α d) ∈ L.map Arc.lab
public def rewire (A : Finset D) (L : List M.Arc) : Finset D :=
  (M.rewire0 A L).filter fun d => M.α d ∉ M.rewire0 A L
variable {M}
namespace DigraphAux
lemma isFamily_of {X : Finset D}
    (hout : ∀ d ∈ X, ∀ d' ∈ X, M.vert d = M.vert d' → d = d')
    (hin : ∀ d ∈ X, ∀ d' ∈ X, M.head d = M.head d' → d = d')
    (hex : ∀ v, (∃ d ∈ X, M.vert d = v) ↔ (∃ d ∈ X, M.head d = v))
    (hα : ∀ d ∈ X, M.α d ∉ X) : M.IsFamily X := by
  have h2 : ∀ v, (X.filter fun d => M.vert d = v).card ≤ 1 := by
    intro v
    rw [Finset.card_le_one]
    intro d hd d' hd'
    rw [Finset.mem_filter] at hd hd'
    exact hout d hd.1 d' hd'.1 (hd.2.trans hd'.2.symm)
  refine ⟨h2, ?_, hα⟩
  intro v
  have h1 : (X.filter fun d => M.head d = v).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d hd d' hd'
    rw [Finset.mem_filter] at hd hd'
    exact hin d hd.1 d' hd'.1 (hd.2.trans hd'.2.symm)
  have h3 : (X.filter fun d => M.head d = v).Nonempty ↔
      (X.filter fun d => M.vert d = v).Nonempty := by
    rw [Finset.filter_nonempty_iff, Finset.filter_nonempty_iff]
    exact (hex v).symm
  rw [← Finset.card_pos, ← Finset.card_pos] at h3
  have := h2 v
  omega
lemma isFamily_filter_α {X : Finset D}
    (hout : ∀ d ∈ X, ∀ d' ∈ X, M.vert d = M.vert d' → d = d')
    (hin : ∀ d ∈ X, ∀ d' ∈ X, M.head d = M.head d' → d = d')
    (hex : ∀ v, (∃ d ∈ X, M.vert d = v) ↔ (∃ d ∈ X, M.head d = v)) :
    M.IsFamily (X.filter fun d => M.α d ∉ X) := by
  apply isFamily_of
  · intro d hd d' hd' h
    exact hout d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1 h
  · intro d hd d' hd' h
    exact hin d (Finset.mem_filter.1 hd).1 d' (Finset.mem_filter.1 hd').1 h
  · intro v
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [Finset.mem_filter] at hd
      obtain ⟨d', hd', h'⟩ := (hex (M.vert d)).1 ⟨d, hd.1, rfl⟩
      by_cases hα : M.α d' ∈ X
      · exfalso
        have h1 : M.α d' = d := hout _ hα _ hd.1 h'
        apply hd.2
        rw [← h1, M.α_α']
        exact hd'
      · exact ⟨d', Finset.mem_filter.2 ⟨hd', hα⟩, h'⟩
    · rintro ⟨d, hd, rfl⟩
      rw [Finset.mem_filter] at hd
      obtain ⟨d', hd', h'⟩ := (hex (M.head d)).2 ⟨d, hd.1, rfl⟩
      by_cases hα : M.α d' ∈ X
      · exfalso
        have h1 : M.α d' = d := hin _ hα _ hd.1 (by simp only [head, M.α_α']; exact h')
        apply hd.2
        rw [← h1, M.α_α']
        exact hd'
      · exact ⟨d', Finset.mem_filter.2 ⟨hd', hα⟩, h'⟩
  · intro d hd h
    exact (Finset.mem_filter.1 hd).2 (Finset.mem_filter.1 h).1
section RewireAux
variable {A : Finset D} {L : List M.Arc}
lemma mem_rewire0 {d : D} : d ∈ M.rewire0 A L ↔
    (d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) ∨ some (M.α d) ∈ L.map Arc.lab := by
  unfold rewire0
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
lemma src_of_lab (hL : ∀ a ∈ L, M.IsArc A a) {a : M.Arc} (ha : a ∈ L) {e : D}
    (h : a.lab = some e) : a.src = M.vIn A (M.vert e) := by
  rcases hL a ha with ⟨v, rfl⟩ | ⟨e', rfl⟩
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
lemma mem_of_src (hL : ∀ a ∈ L, M.IsArc A a) {a : M.Arc} (ha : a ∈ L) {d : D}
    (h : a.src = Sum.inl d) : d ∈ A := by
  rcases hL a ha with ⟨v, rfl⟩ | ⟨e, rfl⟩ <;> exact (vIn_spec h).1
lemma lab_unique (hL : ∀ a ∈ L, M.IsArc A a) (hnd : (L.map Arc.src).Nodup) :
    ∀ a ∈ L, ∀ a' ∈ L, ∀ e, a.lab = some e → a'.lab = some e → a = a' := by
  intro a ha a' ha' e h h'
  exact List.inj_on_of_nodup_map hnd ha ha' ((src_of_lab hL ha h).trans (src_of_lab hL ha' h').symm)
lemma rewire0_cases (hL : ∀ a ∈ L, M.IsArc A a) {d : D} (hd : d ∈ M.rewire0 A L) :
    (d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) ∨
      ∃ a ∈ L, a.lab = some (M.α d) ∧ a.src = M.vIn A (M.head d) ∧
        a.tgt = M.vOut A (M.vert d) := by
  rcases mem_rewire0.1 hd with h | h
  · exact Or.inl h
  · right
    obtain ⟨a, ha, hlab⟩ := List.mem_map.1 h
    refine ⟨a, ha, hlab, ?_⟩
    rcases hL a ha with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · simp at hlab
    · simp only [Option.some.injEq] at hlab
      subst hlab
      simp [head]
variable (hA : M.IsFamily A) (hL : ∀ a ∈ L, M.IsArc A a) (hnd : (L.map Arc.src).Nodup)
  (hbal : (L.map Arc.tgt).Perm (L.map Arc.src))
include hA hL hnd hbal in
lemma rewire0_out_unique {d d' : D} (hd : d ∈ M.rewire0 A L) (hd' : d' ∈ M.rewire0 A L)
    (h : M.vert d = M.vert d') : d = d' := by
  have hT : (L.map Arc.tgt).Nodup := hbal.nodup_iff.2 hnd
  rcases rewire0_cases hL hd with ⟨hdA, hdS⟩ | ⟨a, ha, hla, -, hta⟩ <;>
    rcases rewire0_cases hL hd' with ⟨hdA', hdS'⟩ | ⟨a', ha', hla', -, hta'⟩
  · exact hA.out_unique hdA hdA' h
  · exfalso
    apply hdS
    rw [← hbal.mem_iff, List.mem_map]
    exact ⟨a', ha', by rw [hta', ← h, hA.vOut_vert hdA]⟩
  · exfalso
    apply hdS'
    rw [← hbal.mem_iff, List.mem_map]
    exact ⟨a, ha, by rw [hta, h, hA.vOut_vert hdA']⟩
  · have : a = a' := List.inj_on_of_nodup_map hT ha ha' (by rw [hta, hta', h])
    subst this
    rw [hla] at hla'
    exact M.α.injective (Option.some.inj hla')
include hA hL hnd in
lemma rewire0_in_unique {d d' : D} (hd : d ∈ M.rewire0 A L) (hd' : d' ∈ M.rewire0 A L)
    (h : M.head d = M.head d') : d = d' := by
  rcases rewire0_cases hL hd with ⟨hdA, hdS⟩ | ⟨a, ha, hla, hsa, -⟩ <;>
    rcases rewire0_cases hL hd' with ⟨hdA', hdS'⟩ | ⟨a', ha', hla', hsa', -⟩
  · exact hA.in_unique hdA hdA' h
  · exfalso
    apply hdS
    rw [List.mem_map]
    exact ⟨a', ha', by rw [hsa', ← h, hA.vIn_head hdA]⟩
  · exfalso
    apply hdS'
    rw [List.mem_map]
    exact ⟨a, ha, by rw [hsa, h, hA.vIn_head hdA']⟩
  · have : a = a' := List.inj_on_of_nodup_map hnd ha ha' (by rw [hsa, hsa', h])
    subst this
    rw [hla] at hla'
    exact M.α.injective (Option.some.inj hla')
include hA hL in
lemma rewire0_exists_in {v : M.Vertex}
    (hU : (⟨M.vIn A v, none, M.vOut A v⟩ : M.Arc) ∉ L)
    (hv : M.vIn A v ∈ L.map Arc.src ∨ ∃ d ∈ A, M.vert d = v) :
    ∃ d ∈ M.rewire0 A L, M.head d = v := by
  by_cases hx : M.vIn A v ∈ L.map Arc.src
  · obtain ⟨a, ha, hsa⟩ := List.mem_map.1 hx
    rcases hL a ha with ⟨w, rfl⟩ | ⟨e, rfl⟩
    · dsimp only at hsa
      have : w = v := vIn_injective A hsa
      subst this
      exact absurd ha hU
    · dsimp only at hsa
      have he : M.vert e = v := vIn_injective A hsa
      refine ⟨M.α e, mem_rewire0.2 (Or.inr ?_), ?_⟩
      · rw [List.mem_map]
        exact ⟨_, ha, by simp⟩
      · simp [head, he]
  · obtain ⟨d0, hd0, hv0⟩ := hv.resolve_left hx
    obtain ⟨d1, hd1, hv1⟩ := (hA.exists_head_iff v).2 ⟨d0, hd0, hv0⟩
    refine ⟨d1, mem_rewire0.2 (Or.inl ⟨hd1, ?_⟩), hv1⟩
    have : M.vIn A v = Sum.inl d1 := by rw [← hv1]; exact hA.vIn_head hd1
    rw [← this]
    exact hx
include hA hL hbal in
lemma rewire0_exists_out {v : M.Vertex}
    (hU : (⟨M.vIn A v, none, M.vOut A v⟩ : M.Arc) ∉ L)
    (hv : M.vOut A v ∈ L.map Arc.src ∨ ∃ d ∈ A, M.vert d = v) :
    ∃ d ∈ M.rewire0 A L, M.vert d = v := by
  by_cases hx : M.vOut A v ∈ L.map Arc.src
  · obtain ⟨a, ha, hta⟩ := List.mem_map.1 (hbal.mem_iff.2 hx)
    rcases hL a ha with ⟨w, rfl⟩ | ⟨e, rfl⟩
    · dsimp only at hta
      have : w = v := vOut_injective A hta
      subst this
      exact absurd ha hU
    · dsimp only at hta
      have he : M.head e = v := vOut_injective A hta
      refine ⟨M.α e, mem_rewire0.2 (Or.inr ?_), he⟩
      rw [List.mem_map]
      exact ⟨_, ha, by simp⟩
  · obtain ⟨d0, hd0, hv0⟩ := hv.resolve_left hx
    refine ⟨d0, mem_rewire0.2 (Or.inl ⟨hd0, ?_⟩), hv0⟩
    rw [← hA.vOut_vert hd0, hv0]
    exact hx
include hA hL hnd hbal in
lemma rewire0_in_of_out {d : D} (hd : d ∈ M.rewire0 A L) :
    ∃ d' ∈ M.rewire0 A L, M.head d' = M.vert d := by
  have hT : (L.map Arc.tgt).Nodup := hbal.nodup_iff.2 hnd
  apply rewire0_exists_in hA hL
  · intro hU
    rcases rewire0_cases hL hd with ⟨hdA, hdS⟩ | ⟨a, ha, hla, -, hta⟩
    · apply hdS
      rw [← hbal.mem_iff, List.mem_map]
      exact ⟨_, hU, hA.vOut_vert hdA⟩
    · have := List.inj_on_of_nodup_map hT hU ha hta.symm
      rw [← this] at hla
      simp at hla
  · rcases rewire0_cases hL hd with ⟨hdA, -⟩ | ⟨a, ha, -, -, hta⟩
    · exact Or.inr ⟨d, hdA, rfl⟩
    · by_cases hon : ∃ d0 ∈ A, M.vert d0 = M.vert d
      · exact Or.inr hon
      · left
        push_neg at hon
        rw [(hA.vIn_eq_inr_iff).2 hon, ← IsFamily.vOut_eq_inr_iff.2 hon, ← hbal.mem_iff,
          List.mem_map]
        exact ⟨a, ha, hta⟩
include hA hL hnd hbal in
lemma rewire0_out_of_in {d : D} (hd : d ∈ M.rewire0 A L) :
    ∃ d' ∈ M.rewire0 A L, M.vert d' = M.head d := by
  apply rewire0_exists_out hA hL hbal
  · intro hU
    rcases rewire0_cases hL hd with ⟨hdA, hdS⟩ | ⟨a, ha, hla, hsa, -⟩
    · apply hdS
      rw [List.mem_map]
      exact ⟨_, hU, hA.vIn_head hdA⟩
    · have := List.inj_on_of_nodup_map hnd hU ha hsa.symm
      rw [← this] at hla
      simp at hla
  · rcases rewire0_cases hL hd with ⟨hdA, -⟩ | ⟨a, ha, -, hsa, -⟩
    · exact Or.inr ((hA.exists_head_iff _).1 ⟨d, hdA, rfl⟩)
    · by_cases hon : ∃ d0 ∈ A, M.vert d0 = M.head d
      · exact Or.inr hon
      · left
        push_neg at hon
        rw [IsFamily.vOut_eq_inr_iff.2 hon, ← (hA.vIn_eq_inr_iff).2 hon, List.mem_map]
        exact ⟨a, ha, hsa⟩
end RewireAux
lemma sum_nodeVolt_src (ω : D → ℤ × ℤ) : ∀ {L : List M.Arc}, (L.map Arc.src).Nodup →
    (L.map fun a => M.nodeVolt ω a.src).sum =
      ∑ d ∈ Finset.univ.filter (fun d => Sum.inl d ∈ L.map Arc.src), ω d
  | [], _ => by simp
  | a :: L, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, sum_nodeVolt_src ω hnd.2]
    rcases hsrc : a.src with d0 | v
    · have hnot : d0 ∉ Finset.univ.filter (fun d => Sum.inl d ∈ L.map Arc.src) := by
        rw [Finset.mem_filter]
        rintro ⟨-, h⟩
        rw [← hsrc] at h
        exact hnd.1 h
      have hset : Finset.univ.filter (fun d => Sum.inl d ∈ (a :: L).map Arc.src) =
          insert d0 (Finset.univ.filter (fun d => Sum.inl d ∈ L.map Arc.src)) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.map_cons,
          List.mem_cons, hsrc, Sum.inl.injEq]
      simp only [hset, Finset.sum_insert hnot, nodeVolt]
    · have hset : Finset.univ.filter (fun d => Sum.inl d ∈ (a :: L).map Arc.src) =
          Finset.univ.filter (fun d => Sum.inl d ∈ L.map Arc.src) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons, List.mem_cons, hsrc,
          reduceCtorEq, false_or]
      simp only [hset, nodeVolt, zero_add]
lemma sum_labVolt (ω : D → ℤ × ℤ) : ∀ {L : List M.Arc}, L.Nodup →
    (∀ a ∈ L, ∀ a' ∈ L, ∀ e, a.lab = some e → a'.lab = some e → a = a') →
    (L.map fun a => labVolt ω a.lab).sum =
      ∑ e ∈ Finset.univ.filter (fun e => some e ∈ L.map Arc.lab), ω e
  | [], _, _ => by simp
  | a :: L, hnd, hlab => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, sum_labVolt ω hnd.2 (fun b hb b' hb' =>
      hlab b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb'))]
    rcases hl : a.lab with _ | e0
    · have hset : Finset.univ.filter (fun e => some e ∈ (a :: L).map Arc.lab) =
          Finset.univ.filter (fun e => some e ∈ L.map Arc.lab) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.map_cons, List.mem_cons, hl,
          reduceCtorEq, false_or]
      simp only [hset, labVolt, zero_add]
    · have hnot : e0 ∉ Finset.univ.filter (fun e => some e ∈ L.map Arc.lab) := by
        rw [Finset.mem_filter]
        rintro ⟨-, h⟩
        obtain ⟨b, hb, hbl⟩ := List.mem_map.1 h
        have : b = a := hlab b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e0 hbl hl
        subst this
        exact hnd.1 hb
      have hset : Finset.univ.filter (fun e => some e ∈ (a :: L).map Arc.lab) =
          insert e0 (Finset.univ.filter (fun e => some e ∈ L.map Arc.lab)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.map_cons,
          List.mem_cons, hl, Option.some.injEq]
      simp only [hset, Finset.sum_insert hnot, labVolt]
end DigraphAux
open DigraphAux
theorem rewire_isFamily {A : Finset D} (hA : M.IsFamily A) {L : List M.Arc}
    (hL : ∀ a ∈ L, M.IsArc A a) (hnd : (L.map Arc.src).Nodup)
    (hbal : (L.map Arc.tgt).Perm (L.map Arc.src)) : M.IsFamily (M.rewire A L) := by
  unfold rewire
  apply isFamily_filter_α
  · intro d hd d' hd' h
    exact rewire0_out_unique hA hL hnd hbal hd hd' h
  · intro d hd d' hd' h
    exact rewire0_in_unique hA hL hnd hd hd' h
  · intro v
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact rewire0_in_of_out hA hL hnd hbal hd
    · rintro ⟨d, hd, rfl⟩
      exact rewire0_out_of_in hA hL hnd hbal hd
theorem rewire_sum (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d) {A : Finset D}
    (hA : M.IsFamily A) {L : List M.Arc}
    (hL : ∀ a ∈ L, M.IsArc A a) (hnd : (L.map Arc.src).Nodup)
    (hbal : (L.map Arc.tgt).Perm (L.map Arc.src)) :
    ∑ d ∈ M.rewire A L, ω d = ∑ d ∈ A, ω d - M.walkCls ω L := by
  have h0 : ∑ d ∈ (M.rewire0 A L).filter (fun d => M.α d ∈ M.rewire0 A L), ω d = 0 := by
    apply Finset.sum_involution (fun d _ => M.α d)
    · intro d _
      rw [hω]
      simp
    · intro d _ _
      exact M.α_ne d
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.2, by rw [M.α_α']; exact hd.1⟩
    · intro d _
      exact M.α_α' d
  have hsplit := Finset.sum_filter_add_sum_filter_not (M.rewire0 A L)
    (fun d => M.α d ∈ M.rewire0 A L) ω
  rw [h0, zero_add] at hsplit
  have hR : ∑ d ∈ M.rewire A L, ω d = ∑ d ∈ M.rewire0 A L, ω d := hsplit
  rw [hR]
  have hdisj : Disjoint (Finset.univ.filter fun d => d ∈ A ∧ Sum.inl d ∉ L.map Arc.src)
      (Finset.univ.filter fun d => some (M.α d) ∈ L.map Arc.lab) := by
    rw [Finset.disjoint_filter]
    rintro d - ⟨hdA, hdS⟩ hd2
    apply hdS
    obtain ⟨a, ha, hla⟩ := List.mem_map.1 hd2
    rw [List.mem_map]
    refine ⟨a, ha, ?_⟩
    rw [src_of_lab hL ha hla]
    exact hA.vIn_head hdA
  have hR0 : M.rewire0 A L = (Finset.univ.filter fun d => d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) ∪
      (Finset.univ.filter fun d => some (M.α d) ∈ L.map Arc.lab) := by
    ext d
    rw [mem_rewire0, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  rw [hR0, Finset.sum_union hdisj]
  have hP1 : (Finset.univ.filter fun d => d ∈ A ∧ Sum.inl d ∉ L.map Arc.src) =
      A.filter (fun d => Sum.inl d ∉ L.map Arc.src) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hP1' : (Finset.univ.filter fun d => Sum.inl d ∈ L.map Arc.src) =
      A.filter (fun d => Sum.inl d ∈ L.map Arc.src) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨a, ha, hsa⟩ := List.mem_map.1 h
      exact mem_of_src hL ha hsa
    · exact fun h => h.2
  have hX := sum_nodeVolt_src (M := M) ω hnd
  have hY := sum_labVolt (M := M) ω (List.Nodup.of_map _ hnd) (lab_unique hL hnd)
  have hAsplit := Finset.sum_filter_add_sum_filter_not A (fun d => Sum.inl d ∈ L.map Arc.src) ω
  have hneg : ∑ d ∈ Finset.univ.filter (fun d => some (M.α d) ∈ L.map Arc.lab), ω d =
      -∑ e ∈ Finset.univ.filter (fun e => some e ∈ L.map Arc.lab), ω e := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_nbij' (fun d => M.α d) (fun e => M.α e)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.α_α'] at he ⊢
      exact he
    · intro d _
      exact M.α_α' d
    · intro e _
      exact M.α_α' e
    · intro d _
      simp [hω]
  have hW : M.walkCls ω L = (L.map fun a => M.nodeVolt ω a.src).sum +
      (L.map fun a => labVolt ω a.lab).sum := by
    unfold walkCls arcCls
    rw [List.sum_map_add]
  rw [hP1, hneg, hW, hX, hY, hP1', ← hAsplit]
  abel
theorem IsSimpleClosedWalk.rewire_isFamily {A : Finset D} (hA : M.IsFamily A) {W : List M.Arc}
    (hW : M.IsSimpleClosedWalk A W) : M.IsFamily (M.rewire A W) :=
  CMap.rewire_isFamily hA hW.arc hW.nodup hW.tgt_perm
theorem IsSimpleClosedWalk.rewire_sum (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d)
    {A : Finset D} (hA : M.IsFamily A) {W : List M.Arc} (hW : M.IsSimpleClosedWalk A W) :
    ∑ d ∈ M.rewire A W, ω d = ∑ d ∈ A, ω d - M.walkCls ω W :=
  CMap.rewire_sum ω hω hA hW.arc hW.nodup hW.tgt_perm
namespace DigraphAux
open Classical in
public noncomputable def pickArc (L : List M.Arc) (a0 : M.Arc) (x : M.Node) : M.Arc :=
  if h : ∃ a ∈ L, a.src = x then Classical.choose h else a0
lemma pickArc_mem {L : List M.Arc} {a0 : M.Arc} (ha0 : a0 ∈ L) (x : M.Node) :
    pickArc L a0 x ∈ L := by
  unfold pickArc
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact ha0
lemma pickArc_src {L : List M.Arc} {a0 : M.Arc} {x : M.Node} (hx : x ∈ L.map Arc.src) :
    (pickArc L a0 x).src = x := by
  have h : ∃ a ∈ L, a.src = x := List.mem_map.1 hx
  unfold pickArc
  rw [dif_pos h]
  exact (Classical.choose_spec h).2
lemma exists_simple_sub {L : List M.Arc} (hne : L ≠ [])
    (hbal : (L.map Arc.tgt).Perm (L.map Arc.src)) :
    ∃ W : List M.Arc, W ≠ [] ∧ (∀ a ∈ W, a ∈ L) ∧ (W.map Arc.src).Nodup ∧
      W.map Arc.tgt = (W.rotate 1).map Arc.src := by
  obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil L hne
  obtain ⟨f, hf⟩ : ∃ f : M.Node → M.Node, ∀ x, f x = (pickArc L a0 x).tgt := ⟨_, fun _ => rfl⟩
  have f_mem : ∀ x, f x ∈ L.map Arc.src := fun x => by
    rw [hf]
    exact hbal.mem_iff.1 (List.mem_map.2 ⟨pickArc L a0 x, pickArc_mem ha0 x, rfl⟩)
  have hS : ∀ k, f^[k] a0.src ∈ L.map Arc.src := by
    intro k
    cases k with
    | zero => exact List.mem_map.2 ⟨a0, ha0, rfl⟩
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact f_mem _
  obtain ⟨m, n, hmn, heq⟩ : ∃ m n, m < n ∧ f^[m] a0.src = f^[n] a0.src := by
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] a0.src)
    rcases lt_or_gt_of_ne hmn with h | h
    · exact ⟨m, n, h, heq⟩
    · exact ⟨n, m, h, heq.symm⟩
  have hper : Function.IsPeriodicPt f (n - m) (f^[m] a0.src) := by
    show f^[n - m] (f^[m] a0.src) = f^[m] a0.src
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le]
    exact heq.symm
  generalize hy : f^[m] a0.src = y at hper
  have hyS : ∀ k, f^[k] y ∈ L.map Arc.src := by
    intro k
    rw [← hy, ← Function.iterate_add_apply]
    exact hS _
  have hp := hper.minimalPeriod_pos (Nat.sub_pos_of_lt hmn)
  have hpy := Function.isPeriodicPt_minimalPeriod f y
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := y)
  generalize Function.minimalPeriod f y = p at hp hpy hinj
  refine ⟨(List.range p).map (fun k => pickArc L a0 (f^[k] y)), ?_, ?_, ?_, ?_⟩
  · simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  · intro a ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    exact pickArc_mem ha0 _
  · rw [List.map_map]
    have : (Arc.src ∘ fun k => pickArc L a0 (f^[k] y)) = fun k => f^[k] y := by
      funext k
      exact pickArc_src (hyS k)
    rw [this]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    exact hinj (List.mem_range.1 hi) (List.mem_range.1 hj) hij
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_rotate, List.getElem_range, List.length_map,
        List.length_range]
      rw [pickArc_src (hyS _), hpy.iterate_mod_apply, Function.iterate_succ_apply', hf]
end DigraphAux
open DigraphAux
theorem exists_simpleDecomp {A : Finset D} {L : List M.Arc} (hL : ∀ a ∈ L, M.IsArc A a)
    (hbal : (L.map Arc.tgt).Perm (L.map Arc.src)) :
    ∃ Ws : List (List M.Arc), (∀ W ∈ Ws, M.IsSimpleClosedWalk A W) ∧ Ws.flatten.Perm L := by
  obtain ⟨n, hn⟩ : ∃ n, L.length = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hne : L = []
    · subst hne
      exact ⟨[], by simp, by simp⟩
    obtain ⟨W, hWne, hWL, hWnd, hWch⟩ := exists_simple_sub hne hbal
    have hWnodup : W.Nodup := List.Nodup.of_map _ hWnd
    obtain ⟨W', hW'W, hW'L⟩ := hWnodup.subperm (fun a ha => hWL a ha)
    obtain ⟨L', hL'0⟩ := hW'L.exists_perm_append
    have hL' : L.Perm (W ++ L') := hL'0.trans (hW'W.append_right L')
    have hW : M.IsSimpleClosedWalk A W :=
      { ne_nil := hWne, arc := fun a ha => hL a (hWL a ha), chain := hWch, nodup := hWnd }
    have hL'arc : ∀ a ∈ L', M.IsArc A a := fun a ha =>
      hL a (hL'.mem_iff.2 (List.mem_append_right _ ha))
    have hbal' : (L'.map Arc.tgt).Perm (L'.map Arc.src) := by
      have h1 : (W.map Arc.tgt ++ L'.map Arc.tgt).Perm (W.map Arc.src ++ L'.map Arc.src) := by
        rw [← List.map_append, ← List.map_append]
        exact ((hL'.map _).symm.trans hbal).trans (hL'.map _)
      have h2 : (W.map Arc.tgt).Perm (W.map Arc.src) := hW.toIsClosedWalk.tgt_perm
      exact (List.perm_append_left_iff _).1 ((h2.symm.append_right _).trans h1)
    have hlen : L'.length < n := by
      have h1 := hL'.length_eq
      rw [List.length_append] at h1
      have h2 : 0 < W.length := List.length_pos_of_ne_nil hWne
      omega
    obtain ⟨Ws', h1, h2⟩ := ih _ hlen hL'arc hbal' rfl
    refine ⟨W :: Ws', List.forall_mem_cons.2 ⟨hW, h1⟩, ?_⟩
    rw [List.flatten_cons]
    exact (h2.append_left W).trans hL'.symm
theorem IsClosedWalk.exists_simpleDecomp (ω : D → ℤ × ℤ) {A : Finset D} {W : List M.Arc}
    (hW : M.IsClosedWalk A W) :
    ∃ Ws : List (List M.Arc), (∀ W' ∈ Ws, M.IsSimpleClosedWalk A W') ∧ Ws.flatten.Perm W ∧
      (Ws.map (M.walkCls ω)).sum = M.walkCls ω W := by
  obtain ⟨Ws, h1, h2⟩ := CMap.exists_simpleDecomp hW.arc hW.tgt_perm
  exact ⟨Ws, h1, h2, by rw [← walkCls_flatten, walkCls_perm ω h2]⟩
variable (M)
open Classical in
public noncomputable def arcAB (A B : Finset D) (v : M.Vertex) : M.Arc :=
  if h : ∃ b ∈ B, M.head b = v then
    ⟨M.vIn A v, some (M.α (Classical.choose h)), M.vOut A (M.vert (Classical.choose h))⟩
  else ⟨M.vIn A v, none, M.vOut A v⟩
public noncomputable def arcsAB (A B : Finset D) : List M.Arc :=
  (Finset.univ : Finset M.Vertex).toList.map (M.arcAB A B)
variable {M}
namespace DigraphAux
open Classical in
variable (M) in
public noncomputable def tauB (B : Finset D) (v : M.Vertex) : M.Vertex :=
  if h : ∃ b ∈ B, M.head b = v then M.vert (Classical.choose h) else v
lemma arcAB_src (A B : Finset D) (v : M.Vertex) : (M.arcAB A B v).src = M.vIn A v := by
  unfold arcAB
  split_ifs <;> rfl
lemma arcAB_tgt (A B : Finset D) (v : M.Vertex) :
    (M.arcAB A B v).tgt = M.vOut A (tauB M B v) := by
  unfold arcAB tauB
  split_ifs <;> rfl
lemma arcAB_of_mem {A B : Finset D} (hB : M.IsFamily B) {b : D} (hb : b ∈ B) :
    M.arcAB A B (M.head b) = ⟨M.vIn A (M.head b), some (M.α b), M.vOut A (M.vert b)⟩ := by
  have h : ∃ b' ∈ B, M.head b' = M.head b := ⟨b, hb, rfl⟩
  have hc : Classical.choose h = b :=
    hB.in_unique (Classical.choose_spec h).1 hb (Classical.choose_spec h).2
  unfold arcAB
  rw [dif_pos h, hc]
lemma arcAB_of_not {A B : Finset D} {v : M.Vertex} (h : ¬ ∃ b ∈ B, M.head b = v) :
    M.arcAB A B v = ⟨M.vIn A v, none, M.vOut A v⟩ := by
  unfold arcAB
  rw [dif_neg h]
lemma tauB_of_mem {B : Finset D} (hB : M.IsFamily B) {b : D} (hb : b ∈ B) :
    tauB M B (M.head b) = M.vert b := by
  have h : ∃ b' ∈ B, M.head b' = M.head b := ⟨b, hb, rfl⟩
  have hc : Classical.choose h = b :=
    hB.in_unique (Classical.choose_spec h).1 hb (Classical.choose_spec h).2
  unfold tauB
  rw [dif_pos h, hc]
lemma tauB_of_not {B : Finset D} {v : M.Vertex} (h : ¬ ∃ b ∈ B, M.head b = v) :
    tauB M B v = v := by
  unfold tauB
  rw [dif_neg h]
lemma tauB_injective {B : Finset D} (hB : M.IsFamily B) : Injective (tauB M B) := by
  intro v w hvw
  by_cases hv : ∃ b ∈ B, M.head b = v <;> by_cases hw : ∃ b ∈ B, M.head b = w
  · obtain ⟨b, hb, rfl⟩ := hv
    obtain ⟨b', hb', rfl⟩ := hw
    rw [tauB_of_mem hB hb, tauB_of_mem hB hb'] at hvw
    rw [hB.out_unique hb hb' hvw]
  · obtain ⟨b, hb, rfl⟩ := hv
    rw [tauB_of_mem hB hb, tauB_of_not hw] at hvw
    exact absurd ((hB.exists_head_iff w).2 ⟨b, hb, hvw⟩) hw
  · obtain ⟨b', hb', rfl⟩ := hw
    rw [tauB_of_not hv, tauB_of_mem hB hb'] at hvw
    exact absurd ((hB.exists_head_iff v).2 ⟨b', hb', hvw.symm⟩) hv
  · rwa [tauB_of_not hv, tauB_of_not hw] at hvw
end DigraphAux
open DigraphAux
theorem arcAB_isArc {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) (v : M.Vertex) :
    M.IsArc A (M.arcAB A B v) := by
  by_cases h : ∃ b ∈ B, M.head b = v
  · obtain ⟨b, hb, rfl⟩ := h
    rw [arcAB_of_mem hB hb]
    right
    refine ⟨M.α b, ?_⟩
    simp [head]
  · rw [arcAB_of_not h]
    exact Or.inl ⟨v, rfl⟩
theorem arcAB_src_bij {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) :
    (∀ v, M.IsNode A (M.arcAB A B v).src) ∧
      ∀ x, M.IsNode A x → ∃! v, (M.arcAB A B v).src = x := by
  refine ⟨fun v => by rw [arcAB_src]; exact hA.isNode_vIn v, fun x hx => ?_⟩
  obtain ⟨v, hv⟩ := hA.exists_vIn hx
  refine ⟨v, ?_, fun w hw => ?_⟩
  · show (M.arcAB A B v).src = x
    rw [arcAB_src]
    exact hv
  · have hw' : (M.arcAB A B w).src = x := hw
    rw [arcAB_src] at hw'
    exact vIn_injective A (hw'.trans hv.symm)
theorem arcAB_tgt_bij {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) :
    (∀ v, M.IsNode A (M.arcAB A B v).tgt) ∧
      ∀ x, M.IsNode A x → ∃! v, (M.arcAB A B v).tgt = x := by
  refine ⟨fun v => by rw [arcAB_tgt]; exact IsFamily.isNode_vOut _, fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := hA.exists_vOut hx
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective (tauB_injective hB) w
  refine ⟨v, ?_, fun u hu => ?_⟩
  · show (M.arcAB A B v).tgt = x
    rw [arcAB_tgt, hv]
    exact hw
  · have hu' : (M.arcAB A B u).tgt = x := hu
    rw [arcAB_tgt, ← hw, ← hv] at hu'
    exact tauB_injective hB (vOut_injective A hu')
theorem arcsAB_src_nodup {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) :
    ((M.arcsAB A B).map Arc.src).Nodup := by
  unfold arcsAB
  rw [List.map_map]
  refine List.Nodup.map ?_ (Finset.nodup_toList _)
  intro v w h
  simp only [Function.comp_apply, arcAB_src] at h
  exact vIn_injective A h
theorem arcsAB_tgt_perm {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B) :
    ((M.arcsAB A B).map Arc.tgt).Perm ((M.arcsAB A B).map Arc.src) := by
  have hsrc := arcsAB_src_nodup hA hB
  have htgt : ((M.arcsAB A B).map Arc.tgt).Nodup := by
    unfold arcsAB
    rw [List.map_map]
    refine List.Nodup.map ?_ (Finset.nodup_toList _)
    intro v w h
    simp only [Function.comp_apply, arcAB_tgt] at h
    exact tauB_injective hB (vOut_injective A h)
  rw [List.perm_ext_iff_of_nodup htgt hsrc]
  intro x
  simp only [arcsAB, List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw, -⟩ := (arcAB_src_bij hA hB).2 _ ((arcAB_tgt_bij hA hB).1 v)
    exact ⟨w, hw⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, hw, -⟩ := (arcAB_tgt_bij hA hB).2 _ ((arcAB_src_bij hA hB).1 v)
    exact ⟨w, hw⟩
namespace DigraphAux
lemma sum_nodeVolt_vIn (ω : D → ℤ × ℤ) {A : Finset D} (hA : M.IsFamily A) :
    ∑ v, M.nodeVolt ω (M.vIn A v) = ∑ d ∈ A, ω d := by
  have h1 : ∑ d ∈ A, ω d = ∑ v ∈ A.image M.head, M.nodeVolt ω (M.vIn A v) := by
    rw [Finset.sum_image (fun d hd d' hd' h => hA.in_unique hd hd' h)]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [hA.vIn_head hd, nodeVolt]
  rw [h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  have : ∀ d ∈ A, M.head d ≠ v := fun d hd h => hv (Finset.mem_image.2 ⟨d, hd, h⟩)
  simp only [vIn_of_not this, nodeVolt]
lemma sum_labVolt_arcAB (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d) {A B : Finset D}
    (hB : M.IsFamily B) :
    ∑ v, labVolt ω (M.arcAB A B v).lab = -∑ b ∈ B, ω b := by
  have h1 : ∑ v ∈ B.image M.head, labVolt ω (M.arcAB A B v).lab = ∑ b ∈ B, ω (M.α b) := by
    rw [Finset.sum_image (fun d hd d' hd' h => hB.in_unique hd hd' h)]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [arcAB_of_mem hB hb, labVolt]
  have h2 : ∑ v, labVolt ω (M.arcAB A B v).lab =
      ∑ v ∈ B.image M.head, labVolt ω (M.arcAB A B v).lab := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have : ¬ ∃ b ∈ B, M.head b = v := fun ⟨b, hb, h⟩ => hv (Finset.mem_image.2 ⟨b, hb, h⟩)
    simp only [arcAB_of_not this, labVolt]
  rw [h2, h1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun b _ => hω b)
end DigraphAux
open DigraphAux
theorem arcsAB_cls (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d) {A B : Finset D}
    (hA : M.IsFamily A) (hB : M.IsFamily B) :
    M.walkCls ω (M.arcsAB A B) = ∑ d ∈ A, ω d - ∑ d ∈ B, ω d := by
  unfold walkCls arcsAB
  rw [List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_def, arcCls, arcAB_src, Finset.sum_add_distrib]
  rw [sum_nodeVolt_vIn ω hA, sum_labVolt_arcAB ω hω hB, sub_eq_add_neg]
theorem arcsAB_decomp (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M.α d) = -ω d) {A B : Finset D}
    (hA : M.IsFamily A) (hB : M.IsFamily B) :
    ∃ Ws : List (List M.Arc), (∀ W ∈ Ws, M.IsSimpleClosedWalk A W) ∧
      Ws.flatten.Perm (M.arcsAB A B) ∧
      (Ws.map (M.walkCls ω)).sum = ∑ d ∈ A, ω d - ∑ d ∈ B, ω d := by
  obtain ⟨Ws, h1, h2⟩ := exists_simpleDecomp (fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact arcAB_isArc hA hB v) (arcsAB_tgt_perm hA hB)
  refine ⟨Ws, h1, h2, ?_⟩
  rw [← walkCls_flatten, walkCls_perm ω h2, arcsAB_cls ω hω hA hB]
end
end CMap
end GNW
end

-- === MOD 42: GNW.TorusLattice ===
section
namespace GNW.Lattice
public def det (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1
public def Primitive (x : ℤ × ℤ) : Prop := Int.gcd x.1 x.2 = 1
section detLemmas
variable (x y z : ℤ × ℤ) (t : ℤ)
@[simp] lemma det_self : det x x = 0 := by unfold det; ring
lemma det_comm : det y x = -det x y := by unfold det; ring
@[simp] lemma det_add_left : det (x + y) z = det x z + det y z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring
@[simp] lemma det_add_right : det x (y + z) = det x y + det x z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring
@[simp] lemma det_sub_left : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
@[simp] lemma det_sub_right : det x (y - z) = det x y - det x z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
@[simp] lemma det_neg_left : det (-x) y = -det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
@[simp] lemma det_neg_right : det x (-y) = -det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring
@[simp] lemma det_smul_left : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
@[simp] lemma det_smul_right : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
@[simp] lemma det_zero_left : det 0 x = 0 := by simp [det]
@[simp] lemma det_zero_right : det x 0 = 0 := by simp [det]
end detLemmas
lemma plucker (u v g w : ℤ × ℤ) :
    det u v * det g w + det v g * det u w + det g u * det v w = 0 := by
  unfold det; ring
lemma decomp {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    X = det X Γ • T + det T X • Γ := by
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-X.2) * h
lemma bezout {Γ : ℤ × ℤ} (h : Primitive Γ) : ∃ α β : ℤ, Γ.1 * α + Γ.2 * β = 1 := by
  refine ⟨Γ.1.gcdA Γ.2, Γ.1.gcdB Γ.2, ?_⟩
  have h1 := Int.gcd_eq_gcd_ab Γ.1 Γ.2
  have h2 : Int.gcd Γ.1 Γ.2 = 1 := h
  rw [h2, Nat.cast_one] at h1
  exact h1.symm
lemma exists_det_eq_one {Γ : ℤ × ℤ} (h : Primitive Γ) : ∃ E, det Γ E = 1 := by
  obtain ⟨α, β, hb⟩ := bezout h
  exact ⟨(-β, α), by simp only [det]; linear_combination hb⟩
lemma eq_smul_of_det_eq_zero {Γ V : ℤ × ℤ} (h : Primitive Γ) (hV : det V Γ = 0) :
    ∃ t : ℤ, V = t • Γ := by
  obtain ⟨α, β, hb⟩ := bezout h
  unfold det at hV
  refine ⟨α * V.1 + β * V.2, ?_⟩
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination (-V.1) * hb + β * hV
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination (-V.2) * hb - α * hV
lemma Primitive.ne_zero {Γ : ℤ × ℤ} (h : Primitive Γ) : Γ ≠ 0 := by
  rintro rfl
  have : Int.gcd (0 : ℤ) 0 = 1 := h
  simp at this
@[simp] lemma primitive_neg {Γ : ℤ × ℤ} : Primitive (-Γ) ↔ Primitive Γ := by
  simp only [Primitive, Prod.fst_neg, Prod.snd_neg, Int.neg_gcd, Int.gcd_neg]
lemma eq_zero_of_smul_eq_zero {t : ℤ} {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) (h : t • Γ = 0) : t = 0 := by
  have h1 : t * Γ.1 = 0 := by
    have := congrArg Prod.fst h
    rwa [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
  have h2 : t * Γ.2 = 0 := by
    have := congrArg Prod.snd h
    rwa [Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this
  by_contra ht
  apply hΓ
  have e1 : Γ.1 = 0 := (mul_eq_zero.mp h1).resolve_left ht
  have e2 : Γ.2 = 0 := (mul_eq_zero.mp h2).resolve_left ht
  exact Prod.ext e1 e2
lemma smul_cancel {t t' : ℤ} {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) (h : t • Γ = t' • Γ) : t = t' := by
  have : (t - t') • Γ = 0 := by rw [sub_smul, h, sub_self]
  linarith [eq_zero_of_smul_eq_zero hΓ this]
lemma exists_primitive {V : ℤ × ℤ} (hV : V ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ g = (Int.gcd V.1 V.2 : ℤ) ∧ ∃ P, Primitive P ∧ V = g • P := by
  have hpos : 0 < Int.gcd V.1 V.2 := by
    rw [Int.gcd_pos_iff]
    by_contra hc
    push_neg at hc
    exact hV (Prod.ext hc.1 hc.2)
  refine ⟨Int.gcd V.1 V.2, by exact_mod_cast hpos, rfl,
    (V.1 / Int.gcd V.1 V.2, V.2 / Int.gcd V.1 V.2), Int.gcd_div_gcd_div_gcd hpos, ?_⟩
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left V.1 V.2)).symm
  · simp only [Prod.smul_snd, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right V.1 V.2)).symm
lemma gcd_smul_primitive {g : ℤ} (hg : 0 ≤ g) {P : ℤ × ℤ} (hP : Primitive P) :
    (Int.gcd (g • P).1 (g • P).2 : ℤ) = g := by
  have hP' : Int.gcd P.1 P.2 = 1 := hP
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left, hP', mul_one]
  exact Int.natAbs_of_nonneg hg
lemma gcd_dvd_gcd_map (f : ℤ × ℤ →+ ℤ × ℤ) (X : ℤ × ℤ) :
    Int.gcd X.1 X.2 ∣ Int.gcd (f X).1 (f X).2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℤ × ℤ, X = (Int.gcd X.1 X.2 : ℤ) • P :=
    ⟨(X.1 / Int.gcd X.1 X.2, X.2 / Int.gcd X.1 X.2), by
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left X.1 X.2)).symm
      · simp only [Prod.smul_snd, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right X.1 X.2)).symm⟩
  have hfX : f X = (Int.gcd X.1 X.2 : ℤ) • f P := (congrArg f hP).trans (map_zsmul f _ P)
  apply Int.dvd_gcd
  · rw [hfX, Prod.smul_fst, smul_eq_mul]; exact dvd_mul_right _ _
  · rw [hfX, Prod.smul_snd, smul_eq_mul]; exact dvd_mul_right _ _
lemma gcd_map_eq (f g : ℤ × ℤ →+ ℤ × ℤ) (h : ∀ X, g (f X) = X) (X : ℤ × ℤ) :
    Int.gcd (f X).1 (f X).2 = Int.gcd X.1 X.2 := by
  apply Nat.dvd_antisymm
  · have := gcd_dvd_gcd_map g (f X)
    rwa [h] at this
  · exact gcd_dvd_gcd_map f X
public def coordHom (T Γ : ℤ × ℤ) : ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun X => (det X Γ, det T X)) (by intro X Y; ext <;> simp)
public def combHom (T Γ : ℤ × ℤ) : ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun Y => Y.1 • T + Y.2 • Γ) (by
    intro X Y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel)
lemma gcd_eq_gcd_det {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    Int.gcd X.1 X.2 = Int.gcd (det X Γ) (det T X) := by
  have := gcd_map_eq (coordHom T Γ) (combHom T Γ)
    (fun X => by
      simp only [coordHom, combHom, AddMonoidHom.mk'_apply]
      exact (decomp h X).symm) X
  simpa [coordHom] using this.symm
public structure DetEquiv where
  e : (ℤ × ℤ) ≃+ (ℤ × ℤ)
  det_map : ∀ x y, det (e x) (e y) = det x y
public def DetEquiv.ofBasis (T Γ : ℤ × ℤ) (h : det T Γ = 1) : DetEquiv where
  e :=
    { toFun := fun X => (det X Γ, det T X)
      invFun := fun Y => Y.1 • T + Y.2 • Γ
      left_inv := fun X => (decomp h X).symm
      right_inv := fun Y => by
        ext <;> simp only [det_add_left, det_add_right, det_smul_left, det_smul_right, det_self,
          h, mul_one, mul_zero, add_zero, zero_add]
      map_add' := fun X Y => by ext <;> simp }
  det_map := fun x y => by
    show det (det x Γ, det T x) (det y Γ, det T y) = det x y
    simp only [det] at h ⊢
    linear_combination (x.1 * y.2 - x.2 * y.1) * h
@[simp] lemma DetEquiv.ofBasis_apply (T Γ : ℤ × ℤ) (h : det T Γ = 1) (X : ℤ × ℤ) :
    (DetEquiv.ofBasis T Γ h).e X = (det X Γ, det T X) := rfl
theorem exists_detEquiv_primitive {a : ℤ × ℤ} (ha : Primitive a) :
    ∃ φ : DetEquiv, φ.e a = (1, 0) := by
  obtain ⟨E, hE⟩ := exists_det_eq_one ha
  exact ⟨DetEquiv.ofBasis a E hE, by rw [DetEquiv.ofBasis_apply, hE, det_self]⟩
namespace DetEquiv
variable (φ : DetEquiv)
lemma gcd_map (X : ℤ × ℤ) : Int.gcd (φ.e X).1 (φ.e X).2 = Int.gcd X.1 X.2 := by
  have := gcd_map_eq φ.e.toAddMonoidHom φ.e.symm.toAddMonoidHom (fun X => by simp) X
  simpa using this
lemma primitive_iff (X : ℤ × ℤ) : Primitive (φ.e X) ↔ Primitive X := by
  unfold Primitive; rw [φ.gcd_map]
end DetEquiv
public def sMax (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : ℤ :=
  if h : W.Nonempty then W.sup' h (fun X => det X Γ) else 0
lemma le_sMax {W : Finset (ℤ × ℤ)} {X : ℤ × ℤ} (hX : X ∈ W) (Γ : ℤ × ℤ) :
    det X Γ ≤ sMax W Γ := by
  have hW : W.Nonempty := ⟨X, hX⟩
  rw [sMax, dif_pos hW]
  exact Finset.le_sup' (fun X => det X Γ) hX
lemma exists_eq_sMax {W : Finset (ℤ × ℤ)} (h : W.Nonempty) (Γ : ℤ × ℤ) :
    ∃ X ∈ W, det X Γ = sMax W Γ := by
  rw [sMax, dif_pos h]
  obtain ⟨X, hX, he⟩ := Finset.exists_mem_eq_sup' h (fun X => det X Γ)
  exact ⟨X, hX, he.symm⟩
lemma sMax_eq_of {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} {s : ℤ}
    (hle : ∀ X ∈ W, det X Γ ≤ s) (hex : ∃ X ∈ W, det X Γ = s) : sMax W Γ = s := by
  obtain ⟨X, hX, hXs⟩ := hex
  obtain ⟨Y, hY, hYs⟩ := exists_eq_sMax ⟨X, hX⟩ Γ
  have h1 := le_sMax hX Γ
  have h2 := hle Y hY
  omega
public def NegClosed (W : Finset (ℤ × ℤ)) : Prop := ∀ X ∈ W, -X ∈ W
public def Spans (W : Finset (ℤ × ℤ)) : Prop := ∃ X ∈ W, ∃ Y ∈ W, det X Y ≠ 0
lemma exists_det_ne_zero {W : Finset (ℤ × ℤ)} (hsp : Spans W) {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) :
    ∃ X ∈ W, det X Γ ≠ 0 := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := hsp
  by_contra hc
  push_neg at hc
  have h1 := hc X hX
  have h2 := hc Y hY
  apply hΓ
  unfold det at h1 h2 hXY
  have e1 : (X.1 * Y.2 - X.2 * Y.1) * Γ.1 = 0 := by linear_combination Y.1 * h1 - X.1 * h2
  have e2 : (X.1 * Y.2 - X.2 * Y.1) * Γ.2 = 0 := by linear_combination Y.2 * h1 - X.2 * h2
  exact Prod.ext ((mul_eq_zero.mp e1).resolve_left hXY) ((mul_eq_zero.mp e2).resolve_left hXY)
lemma sMax_pos {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) {Γ : ℤ × ℤ}
    (hΓ : Γ ≠ 0) : 0 < sMax W Γ := by
  obtain ⟨X, hX, hne⟩ := exists_det_ne_zero hsp hΓ
  rcases lt_or_gt_of_ne hne with h | h
  · have := le_sMax (hn X hX) Γ
    rw [det_neg_left] at this
    linarith
  · linarith [le_sMax hX Γ]
public def IsEdgeNormal (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : Prop :=
  Primitive Γ ∧ ∃ X ∈ W, ∃ Y ∈ W, X ≠ Y ∧ det X Γ = sMax W Γ ∧ det Y Γ = sMax W Γ
public def IsMaxEdgeNormal (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : Prop :=
  IsEdgeNormal W Γ ∧ ∀ Δ, IsEdgeNormal W Δ → sMax W Δ ≤ sMax W Γ
theorem IsEdgeNormal.parallel {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} (h : IsEdgeNormal W Γ) :
    ∃ X ∈ W, ∃ Y ∈ W, X ≠ Y ∧ ∃ t : ℤ, t ≠ 0 ∧ X - Y = t • Γ := by
  obtain ⟨hp, X, hX, Y, hY, hXY, hXm, hYm⟩ := h
  obtain ⟨t, ht⟩ := eq_smul_of_det_eq_zero hp
    (show det (X - Y) Γ = 0 by rw [det_sub_left, hXm, hYm, sub_self])
  refine ⟨X, hX, Y, hY, hXY, t, ?_, ht⟩
  rintro rfl
  apply hXY
  rw [zero_smul, sub_eq_zero] at ht
  exact ht
theorem isEdgeNormal_finite (W : Finset (ℤ × ℤ)) : {Γ | IsEdgeNormal W Γ}.Finite := by
  set M : ℤ := ∑ X ∈ W, (|X.1| + |X.2|) with hMdef
  have hM : ∀ X ∈ W, |X.1| ≤ M ∧ |X.2| ≤ M := by
    intro X hX
    have := Finset.single_le_sum (f := fun X : ℤ × ℤ => |X.1| + |X.2|)
      (fun Y _ => by positivity) hX
    constructor <;> linarith [abs_nonneg X.1, abs_nonneg X.2]
  apply (Finset.Icc (-(2 * M)) (2 * M) ×ˢ Finset.Icc (-(2 * M)) (2 * M) :
    Finset (ℤ × ℤ)).finite_toSet.subset
  intro Γ hΓ
  obtain ⟨X, hX, Y, hY, -, t, ht0, ht⟩ := IsEdgeNormal.parallel hΓ
  have ht1 : 1 ≤ |t| := Int.one_le_abs ht0
  have c1 : X.1 - Y.1 = t * Γ.1 := by
    have := congrArg Prod.fst ht
    rwa [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
  have c2 : X.2 - Y.2 = t * Γ.2 := by
    have := congrArg Prod.snd ht
    rwa [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at this
  have b1 : |Γ.1| ≤ 2 * M := by
    have e : |Γ.1| ≤ |X.1 - Y.1| := by
      rw [c1, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) ht1
    have hx := abs_le.mp (hM X hX).1
    have hy := abs_le.mp (hM Y hY).1
    have : |X.1 - Y.1| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have b2 : |Γ.2| ≤ 2 * M := by
    have e : |Γ.2| ≤ |X.2 - Y.2| := by
      rw [c2, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) ht1
    have hx := abs_le.mp (hM X hX).2
    have hy := abs_le.mp (hM Y hY).2
    have : |X.2 - Y.2| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp b1, abs_le.mp b2⟩
lemma det_trans {U V X Γ : ℤ × ℤ} (hU : 0 < det Γ U) (hV : det V Γ < 0) (hX : 0 < det Γ X)
    (h1 : det U V ≤ 0) (h2 : det V X ≤ 0) : det U X ≤ 0 := by
  have hp := plucker U V Γ X
  by_contra hc
  push_neg at hc
  have a1 : 0 ≤ -det U V * det Γ X := mul_nonneg (by linarith) hX.le
  have a2 : 0 ≤ det Γ U * -det V X := mul_nonneg hU.le (by linarith)
  have a3 : det V Γ * det U X < 0 := mul_neg_of_neg_of_pos hV hc
  linarith
lemma exists_extremal (Γ : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (hS : S.Nonempty)
    (hneg : ∀ V ∈ S, det V Γ < 0) : ∃ V ∈ S, ∀ U ∈ S, det U V ≤ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert x S hx ih =>
    have hxΓ : det x Γ < 0 := hneg x (Finset.mem_insert_self x S)
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨x, Finset.mem_insert_self x S, fun U hU => ?_⟩
      rw [h] at hU
      have : U = x := by simpa using hU
      rw [this, det_self]
    · obtain ⟨V, hV, hmax⟩ := ih h (fun V hV => hneg V (Finset.mem_insert_of_mem hV))
      by_cases hxV : det x V ≤ 0
      · refine ⟨V, Finset.mem_insert_of_mem hV, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hU
        · exact hxV
        · exact hmax U hU
      · push_neg at hxV
        refine ⟨x, Finset.mem_insert_self x S, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hU
        · rw [det_self]
        · have hVx : det V x ≤ 0 := by rw [det_comm]; linarith
          have hUΓ := hneg U (Finset.mem_insert_of_mem hU)
          have hVΓ := hneg V (Finset.mem_insert_of_mem hV)
          exact det_trans (by rw [det_comm]; linarith) hVΓ (by rw [det_comm]; linarith)
            (hmax U hU) hVx
theorem exists_other_edge {W : Finset (ℤ × ℤ)} {A Γ : ℤ × ℤ}
    (hmax : ∀ X ∈ W, det X Γ ≤ det A Γ)
    (hend : ∀ X ∈ W, det X Γ = det A Γ → ∃ t : ℤ, t ≤ 0 ∧ X - A = t • Γ)
    (hlow : ∃ X ∈ W, det X Γ < det A Γ) :
    ∃ Γ', Primitive Γ' ∧ det Γ Γ' < 0 ∧ (∀ X ∈ W, det A Γ' ≤ det X Γ') ∧
      ∃ C ∈ W, C ≠ A ∧ det C Γ' = det A Γ' := by
  classical
  set H := (W.image (fun X => X - A)).filter (fun V => det V Γ < 0) with hH
  have hmemH : ∀ V, V ∈ H ↔ (∃ X ∈ W, X - A = V) ∧ det V Γ < 0 := fun V => by
    rw [hH, Finset.mem_filter, Finset.mem_image]
  have hHne : H.Nonempty := by
    obtain ⟨X, hX, hXlt⟩ := hlow
    exact ⟨X - A, (hmemH _).mpr ⟨⟨X, hX, rfl⟩, by rw [det_sub_left]; linarith⟩⟩
  obtain ⟨V, hVH, hVmax⟩ := exists_extremal Γ H hHne (fun V hV => ((hmemH V).mp hV).2)
  obtain ⟨⟨X₀, hX₀, rfl⟩, hVΓ⟩ := (hmemH _).mp hVH
  have hV0 : X₀ - A ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hVΓ; exact lt_irrefl _ hVΓ
  obtain ⟨g, hg, -, P, hP, hVP⟩ := exists_primitive hV0
  have hPΓ : det P Γ < 0 := by
    have : det (X₀ - A) Γ = g * det P Γ := by rw [hVP, det_smul_left]
    nlinarith
  refine ⟨-P, primitive_neg.mpr hP, ?_, ?_, X₀, hX₀, ?_, ?_⟩
  · rw [det_neg_right, det_comm]; linarith
  · intro X hX
    rw [det_neg_right, det_neg_right, neg_le_neg_iff]
    have key : det (X - A) P ≤ 0 := by
      rcases lt_trichotomy (det (X - A) Γ) 0 with hlt | heq | hgt
      · have h1 := hVmax (X - A) ((hmemH _).mpr ⟨⟨X, hX, rfl⟩, hlt⟩)
        rw [hVP, det_smul_right] at h1
        nlinarith
      · obtain ⟨t, ht, htX⟩ := hend X hX (by rw [det_sub_left] at heq; linarith)
        rw [htX, det_smul_left, det_comm P Γ]
        nlinarith [mul_nonneg (neg_nonneg.mpr ht) (le_of_lt (neg_pos.mpr hPΓ))]
      · exfalso
        rw [det_sub_left] at hgt
        linarith [hmax X hX]
    rw [det_sub_left] at key
    linarith
  · intro hC; apply hV0; rw [hC, sub_self]
  · rw [det_neg_right, det_neg_right, neg_inj]
    have : det (X₀ - A) P = 0 := by rw [hVP, det_smul_left, det_self, mul_zero]
    rw [det_sub_left] at this
    linarith
theorem exists_isEdgeNormal {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ Γ, IsEdgeNormal W Γ := by
  classical
  have hne : W.Nonempty := by obtain ⟨X, hX, -⟩ := hsp; exact ⟨X, hX⟩
  obtain ⟨A₀, hA₀, hA₀max⟩ := W.exists_max_image (fun X => X.1) hne
  have hA₀max' : ∀ X ∈ W, X.1 ≤ A₀.1 := fun X hX => hA₀max X hX
  set W₁ := W.filter (fun X => X.1 = A₀.1) with hW₁
  have hmemW₁ : ∀ X, X ∈ W₁ ↔ X ∈ W ∧ X.1 = A₀.1 := fun X => by
    rw [hW₁, Finset.mem_filter]
  have hW₁ne : W₁.Nonempty := ⟨A₀, (hmemW₁ A₀).mpr ⟨hA₀, rfl⟩⟩
  obtain ⟨A, hAW₁, hAmax⟩ := W₁.exists_max_image (fun X => X.2) hW₁ne
  obtain ⟨hA, hA1⟩ := (hmemW₁ A).mp hAW₁
  have hAmax' : ∀ X ∈ W, X.1 = A₀.1 → X.2 ≤ A.2 :=
    fun X hX hX1 => hAmax X ((hmemW₁ X).mpr ⟨hX, hX1⟩)
  have hdet : ∀ X : ℤ × ℤ, det X (0, 1) = X.1 := fun X => by simp [det]
  have hlow : ∃ X ∈ W, det X (0, 1) < det A (0, 1) := by
    obtain ⟨Z, hZ, hZ1⟩ : ∃ Z ∈ W, Z.1 ≠ 0 := by
      obtain ⟨X, hX, Y, hY, hXY⟩ := hsp
      by_contra hc
      push_neg at hc
      apply hXY
      simp [det, hc X hX, hc Y hY]
    have h1 := hA₀max' Z hZ
    have h2 := hA₀max' (-Z) (hn Z hZ)
    rw [Prod.fst_neg] at h2
    rcases lt_or_gt_of_ne hZ1 with h | h
    · exact ⟨Z, hZ, by rw [hdet, hdet, hA1]; linarith⟩
    · exact ⟨-Z, hn Z hZ, by rw [hdet, hdet, hA1, Prod.fst_neg]; linarith⟩
  obtain ⟨Γ', hprim, -, hmin, C, hC, hCA, hCdet⟩ := exists_other_edge (Γ := (0, 1))
    (fun X hX => by rw [hdet, hdet, hA1]; exact hA₀max' X hX)
    (fun X hX hXA => by
      rw [hdet, hdet] at hXA
      have hX2 : X.2 ≤ A.2 := hAmax' X hX (by rw [hXA, hA1])
      refine ⟨X.2 - A.2, by linarith, ?_⟩
      ext
      · simp [hXA]
      · simp)
    hlow
  have hs : sMax W (-Γ') = -det A Γ' := by
    apply sMax_eq_of
    · intro X hX; rw [det_neg_right, neg_le_neg_iff]; exact hmin X hX
    · exact ⟨A, hA, by rw [det_neg_right]⟩
  refine ⟨-Γ', primitive_neg.mpr hprim, A, hA, C, hC, hCA.symm, ?_, ?_⟩
  · rw [hs, det_neg_right]
  · rw [hs, det_neg_right, hCdet]
theorem exists_isMaxEdgeNormal {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ Γ, IsMaxEdgeNormal W Γ := by
  obtain ⟨Γ₀, hΓ₀⟩ := exists_isEdgeNormal hn hsp
  have hfin := isEdgeNormal_finite W
  have hF : hfin.toFinset.Nonempty := ⟨Γ₀, hfin.mem_toFinset.mpr hΓ₀⟩
  obtain ⟨Γ, hΓF, hΓmax⟩ := hfin.toFinset.exists_max_image (sMax W) hF
  exact ⟨Γ, hfin.mem_toFinset.mp hΓF, fun Δ hΔ => hΓmax Δ (hfin.mem_toFinset.mpr hΔ)⟩
public structure EdgeSetup (W : Finset (ℤ × ℤ)) where
  Γ : ℤ × ℤ
  A : ℤ × ℤ
  B : ℤ × ℤ
  d : ℤ
  k : ℤ
  a : ℤ × ℤ
  ℓ : ℤ
  b : ℤ × ℤ
  Γ' : ℤ × ℤ
  negClosed : NegClosed W
  spans : Spans W
  maxEdge : IsMaxEdgeNormal W Γ
  A_mem : A ∈ W
  B_mem : B ∈ W
  A_max : det A Γ = sMax W Γ
  B_max : det B Γ = sMax W Γ
  seg : ∀ X ∈ W, det X Γ = sMax W Γ → ∃ t : ℤ, 0 ≤ t ∧ t ≤ d ∧ X = A - t • Γ
  A_sub_B : A - B = d • Γ
  d_pos : 0 < d
  k_pos : 0 < k
  a_prim : Primitive a
  A_eq : A = k • a
  ℓ_pos : 0 < ℓ
  b_prim : Primitive b
  B_eq : B = ℓ • b
  Γ'_prim : Primitive Γ'
  Γ'_min : ∀ X ∈ W, det A Γ' ≤ det X Γ'
  Γ'_two : ∃ C ∈ W, C ≠ A ∧ det C Γ' = det A Γ'
  B_gt : det A Γ' < det B Γ'
  sMax_neg_Γ' : sMax W (-Γ') = -det A Γ'
  sMax_neg_Γ'_le : sMax W (-Γ') ≤ sMax W Γ
namespace EdgeSetup
theorem exists_of_max {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W)
    {Γ : ℤ × ℤ} (hΓ : IsMaxEdgeNormal W Γ) : ∃ S : EdgeSetup W, S.Γ = Γ := by
  classical
  obtain ⟨hprim, X₁, hX₁, Y₁, hY₁, hXY, hX₁m, hY₁m⟩ := hΓ.1
  have hΓ0 : Γ ≠ 0 := hprim.ne_zero
  have hNpos : 0 < sMax W Γ := sMax_pos hn hsp hΓ0
  obtain ⟨E, hE⟩ := exists_det_eq_one hprim
  set M := W.filter (fun X => det X Γ = sMax W Γ) with hM
  have hmemM : ∀ X, X ∈ M ↔ X ∈ W ∧ det X Γ = sMax W Γ := fun X => by
    rw [hM, Finset.mem_filter]
  have hMne : M.Nonempty := ⟨X₁, (hmemM X₁).mpr ⟨hX₁, hX₁m⟩⟩
  obtain ⟨A, hAM, hAmax⟩ := M.exists_max_image (fun X => det X E) hMne
  obtain ⟨B, hBM, hBmin⟩ := M.exists_min_image (fun X => det X E) hMne
  obtain ⟨hA, hAN⟩ := (hmemM A).mp hAM
  obtain ⟨hB, hBN⟩ := (hmemM B).mp hBM
  have hAmax' : ∀ X ∈ W, det X Γ = sMax W Γ → det X E ≤ det A E :=
    fun X hX hXN => hAmax X ((hmemM X).mpr ⟨hX, hXN⟩)
  have hBmin' : ∀ X ∈ W, det X Γ = sMax W Γ → det B E ≤ det X E :=
    fun X hX hXN => hBmin X ((hmemM X).mpr ⟨hX, hXN⟩)
  have hline : ∀ X ∈ W, det X Γ = sMax W Γ → X = A - (det A E - det X E) • Γ := by
    intro X hX hXN
    obtain ⟨t, ht⟩ := eq_smul_of_det_eq_zero hprim
      (show det (X - A) Γ = 0 by rw [det_sub_left, hXN, hAN, sub_self])
    have htE : det X E - det A E = t := by
      have := congrArg (fun V => det V E) ht
      simp only [det_sub_left, det_smul_left, hE, mul_one] at this
      exact this
    have h' : det A E - det X E = -t := by linarith
    rw [h', neg_smul, sub_neg_eq_add, ← ht]
    abel
  have hBA : B = A - (det A E - det B E) • Γ := hline B hB hBN
  have hd0 : 0 ≤ det A E - det B E := by have := hBmin' A hA hAN; linarith
  have hdpos : 0 < det A E - det B E := by
    rcases hd0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hXY
      have a1 := hAmax' X₁ hX₁ hX₁m
      have a2 := hAmax' Y₁ hY₁ hY₁m
      have b1 := hBmin' X₁ hX₁ hX₁m
      have b2 := hBmin' Y₁ hY₁ hY₁m
      have c1 : det A E - det X₁ E = 0 := by linarith
      have c2 : det A E - det Y₁ E = 0 := by linarith
      have e1 : X₁ = A := by
        have := hline X₁ hX₁ hX₁m
        rwa [c1, zero_smul, sub_zero] at this
      have e2 : Y₁ = A := by
        have := hline Y₁ hY₁ hY₁m
        rwa [c2, zero_smul, sub_zero] at this
      rw [e1, e2]
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hAN; linarith
  have hB0 : B ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hBN; linarith
  obtain ⟨k, hk, -, a, ha, hAa⟩ := exists_primitive hA0
  obtain ⟨ℓ, hℓ, -, b, hb, hBb⟩ := exists_primitive hB0
  obtain ⟨Γ', hprim', hΓΓ', hmin', C, hC, hCA, hCdet⟩ := exists_other_edge
    (fun X hX => by rw [hAN]; exact le_sMax hX Γ)
    (fun X hX hXA => by
      rw [hAN] at hXA
      refine ⟨-(det A E - det X E), by linarith [hAmax' X hX hXA], ?_⟩
      conv_lhs => rw [hline X hX hXA]
      rw [neg_smul]
      abel)
    ⟨-A, hn A hA, by rw [det_neg_left, hAN]; linarith⟩
  have hsneg : sMax W (-Γ') = -det A Γ' := by
    apply sMax_eq_of
    · intro X hX; rw [det_neg_right, neg_le_neg_iff]; exact hmin' X hX
    · exact ⟨A, hA, by rw [det_neg_right]⟩
  have hedge' : IsEdgeNormal W (-Γ') := by
    refine ⟨primitive_neg.mpr hprim', A, hA, C, hC, hCA.symm, ?_, ?_⟩
    · rw [hsneg, det_neg_right]
    · rw [hsneg, det_neg_right, hCdet]
  refine ⟨{ Γ := Γ, A := A, B := B, d := det A E - det B E, k := k, a := a, ℓ := ℓ, b := b,
            Γ' := Γ', negClosed := hn, spans := hsp, maxEdge := hΓ, A_mem := hA,
            B_mem := hB, A_max := hAN, B_max := hBN, seg := ?_, A_sub_B := ?_,
            d_pos := hdpos, k_pos := hk, a_prim := ha, A_eq := hAa, ℓ_pos := hℓ,
            b_prim := hb, B_eq := hBb, Γ'_prim := hprim', Γ'_min := hmin',
            Γ'_two := ⟨C, hC, hCA, hCdet⟩, B_gt := ?_, sMax_neg_Γ' := hsneg,
            sMax_neg_Γ'_le := hΓ.2 _ hedge' }, rfl⟩
  · intro X hX hXN
    exact ⟨det A E - det X E, by linarith [hAmax' X hX hXN], by linarith [hBmin' X hX hXN],
      hline X hX hXN⟩
  · conv_lhs => rw [hBA]
    abel
  · rw [hBA, det_sub_left, det_smul_left]
    nlinarith [mul_neg_of_pos_of_neg hdpos hΓΓ']
theorem nonempty {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    Nonempty (EdgeSetup W) := by
  obtain ⟨Γ, hΓ⟩ := exists_isMaxEdgeNormal hn hsp
  obtain ⟨S, -⟩ := exists_of_max hn hsp hΓ
  exact ⟨S⟩
variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)
lemma Γ_prim : Primitive S.Γ := S.maxEdge.1.1
lemma Γ_ne_zero : S.Γ ≠ 0 := S.Γ_prim.ne_zero
lemma N_pos : 0 < sMax W S.Γ := sMax_pos S.negClosed S.spans S.Γ_ne_zero
lemma k_eq_gcd : S.k = (Int.gcd S.A.1 S.A.2 : ℤ) := by
  rw [S.A_eq, gcd_smul_primitive S.k_pos.le S.a_prim]
lemma ℓ_eq_gcd : S.ℓ = (Int.gcd S.B.1 S.B.2 : ℤ) := by
  rw [S.B_eq, gcd_smul_primitive S.ℓ_pos.le S.b_prim]
lemma B_eq_A_sub : S.B = S.A - S.d • S.Γ := by
  rw [← S.A_sub_B]; abel
lemma negΓ'_edge : IsEdgeNormal W (-S.Γ') := by
  obtain ⟨C, hC, hCA, hCd⟩ := S.Γ'_two
  refine ⟨primitive_neg.mpr S.Γ'_prim, S.A, S.A_mem, C, hC, hCA.symm, ?_, ?_⟩
  · rw [S.sMax_neg_Γ', det_neg_right]
  · rw [S.sMax_neg_Γ', det_neg_right, hCd]
lemma δ_pos : 0 < det S.Γ' S.Γ := by
  have h := S.B_gt
  rw [S.B_eq_A_sub, det_sub_left, det_smul_left, det_comm S.Γ' S.Γ] at h
  nlinarith [S.d_pos]
lemma det_A_Γ'_neg : det S.A S.Γ' < 0 := by
  have := sMax_pos S.negClosed S.spans (neg_ne_zero.mpr S.Γ'_prim.ne_zero)
  rw [S.sMax_neg_Γ'] at this
  linarith
lemma neg_det_A_Γ'_le : -det S.A S.Γ' ≤ sMax W S.Γ := by
  have := S.sMax_neg_Γ'_le; rwa [S.sMax_neg_Γ'] at this
lemma A_unique {A' : ℤ × ℤ} (hA' : A' ∈ W) (hmax : det A' S.Γ = sMax W S.Γ)
    (hext : ∀ X ∈ W, det X S.Γ = sMax W S.Γ → ∃ t : ℤ, 0 ≤ t ∧ X = A' - t • S.Γ) :
    A' = S.A := by
  obtain ⟨t₁, ht₁, -, h₁⟩ := S.seg A' hA' hmax
  obtain ⟨t₂, ht₂, h₂⟩ := hext S.A S.A_mem S.A_max
  have e1 : t₁ • S.Γ = S.A - A' := by rw [h₁]; abel
  have e2 : t₂ • S.Γ = A' - S.A := by rw [h₂]; abel
  have e : (t₁ + t₂) • S.Γ = 0 := by rw [add_smul, e1, e2]; abel
  have h0 := eq_zero_of_smul_eq_zero S.Γ_ne_zero e
  have ht : t₁ = 0 := by linarith
  rw [h₁, ht, zero_smul, sub_zero]
lemma B_unique {B' : ℤ × ℤ} (hB' : B' ∈ W) (hmax : det B' S.Γ = sMax W S.Γ)
    (hext : ∀ X ∈ W, det X S.Γ = sMax W S.Γ → ∃ t : ℤ, 0 ≤ t ∧ X = B' + t • S.Γ) :
    B' = S.B := by
  obtain ⟨t₁, -, ht₁, h₁⟩ := S.seg B' hB' hmax
  obtain ⟨t₂, ht₂, h₂⟩ := hext S.B S.B_mem S.B_max
  have hB := S.B_eq_A_sub
  have e1 : S.d • S.Γ = S.A - S.B := by rw [hB]; abel
  have e2 : t₁ • S.Γ = S.A - B' := by rw [h₁]; abel
  have e3 : t₂ • S.Γ = S.B - B' := by rw [h₂]; abel
  have e : (S.d - t₁ + t₂) • S.Γ = 0 := by
    rw [add_smul, sub_smul, e1, e2, e3]; abel
  have h0 := eq_zero_of_smul_eq_zero S.Γ_ne_zero e
  have ht : t₂ = 0 := by linarith
  rw [h₂, ht, zero_smul, add_zero]
lemma A_coords (ha : S.a = (1, 0)) : S.A = (S.k, 0) := by
  rw [S.A_eq, ha]; ext <;> simp
theorem coords (ha : S.a = (1, 0)) {s₀ r p q : ℤ} (hΓ : S.Γ = (s₀, r))
    (hΓ' : S.Γ' = (p, -q)) :
    S.A = (S.k, 0) ∧ sMax W S.Γ = S.k * r ∧ 0 < r ∧ 0 < q ∧
      det S.Γ' S.Γ = p * r + q * s₀ ∧ 0 < p * r + q * s₀ ∧ S.k * q ≤ sMax W S.Γ := by
  have hA := S.A_coords ha
  have hN : sMax W S.Γ = S.k * r := by
    rw [← S.A_max, hA, hΓ]; simp [det]
  have hδ : det S.Γ' S.Γ = p * r + q * s₀ := by
    rw [hΓ, hΓ']; simp only [det]; ring
  have hAΓ' : det S.A S.Γ' = -(S.k * q) := by
    rw [hA, hΓ']; simp only [det]; ring
  have hkq : S.k * q ≤ sMax W S.Γ := by
    have := S.neg_det_A_Γ'_le; rw [hAΓ'] at this; linarith
  have hq : 0 < q := by
    have := S.det_A_Γ'_neg; rw [hAΓ'] at this; nlinarith [S.k_pos]
  have hr : 0 < r := by
    have := S.N_pos; rw [hN] at this; nlinarith [S.k_pos]
  have hδpos : 0 < p * r + q * s₀ := by rw [← hδ]; exact S.δ_pos
  exact ⟨hA, hN, hr, hq, hδ, hδpos, hkq⟩
theorem A_eq_T {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.A = sMax W S.Γ • T - det S.A T • S.Γ := by
  conv_lhs => rw [decomp hT S.A]
  rw [S.A_max, det_comm S.A T, neg_smul, sub_eq_add_neg]
theorem B_eq_T {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.B = sMax W S.Γ • T - (det S.A T + S.d) • S.Γ := by
  conv_lhs => rw [S.B_eq_A_sub]
  conv_lhs => rw [S.A_eq_T hT]
  rw [add_smul]
  abel
theorem exists_T : ∃ T, det T S.Γ = 1 ∧ 0 ≤ det S.A T ∧ det S.A T < sMax W S.Γ := by
  obtain ⟨E, hE⟩ := exists_det_eq_one S.Γ_prim
  have hN := S.N_pos
  have h1 : det E S.Γ = -1 := by rw [det_comm S.Γ E, hE]
  have key : det S.A (-E - (det S.A (-E) / sMax W S.Γ) • S.Γ) =
      det S.A (-E) % sMax W S.Γ := by
    rw [det_sub_right, det_smul_right, S.A_max, Int.emod_def]; ring
  refine ⟨-E - (det S.A (-E) / sMax W S.Γ) • S.Γ, ?_, ?_, ?_⟩
  · rw [det_sub_left, det_neg_left, det_smul_left, det_self, mul_zero, sub_zero, h1, neg_neg]
  · rw [key]; exact Int.emod_nonneg _ hN.ne'
  · rw [key]; exact Int.emod_lt_of_pos _ hN
lemma σ_coords (ha : S.a = (1, 0)) (u v : ℤ) : det S.A (u, v) = S.k * v := by
  rw [S.A_coords ha]; simp [det]
theorem exists_T_coords (ha : S.a = (1, 0)) {s₀ r : ℤ} (hΓ : S.Γ = (s₀, r)) :
    ∃ u v : ℤ, det (u, v) S.Γ = 1 ∧ 0 ≤ v ∧ v < r := by
  obtain ⟨T, hT, h0, hlt⟩ := S.exists_T
  have hN : sMax W S.Γ = S.k * r := by
    rw [← S.A_max, S.A_coords ha, hΓ]; simp [det]
  have hσ := S.σ_coords ha T.1 T.2
  have hk := S.k_pos
  refine ⟨T.1, T.2, hT, ?_, ?_⟩
  · rw [hσ] at h0; nlinarith
  · rw [hσ, hN] at hlt; nlinarith
theorem AB_coords (ha : S.a = (1, 0)) {u v : ℤ} (hT : det (u, v) S.Γ = 1) :
    S.A = sMax W S.Γ • (u, v) - (S.k * v) • S.Γ ∧
      S.B = sMax W S.Γ • (u, v) - (S.k * v + S.d) • S.Γ := by
  have h := S.σ_coords ha u v
  constructor
  · rw [← h]; exact S.A_eq_T hT
  · rw [← h]; exact S.B_eq_T hT
theorem k_eq_gcd_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.k = (Int.gcd (sMax W S.Γ) (det S.A T) : ℤ) := by
  rw [S.k_eq_gcd, gcd_eq_gcd_det hT S.A, S.A_max, det_comm S.A T, Int.gcd_neg]
theorem ℓ_eq_gcd_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.ℓ = (Int.gcd (sMax W S.Γ) (det S.A T + S.d) : ℤ) := by
  rw [S.ℓ_eq_gcd, gcd_eq_gcd_det hT S.B, S.B_max, S.B_eq_A_sub, det_sub_right,
    det_smul_right, hT, mul_one, det_comm S.A T,
    show -det S.A T - S.d = -(det S.A T + S.d) by ring, Int.gcd_neg]
end EdgeSetup
theorem a0_le_N_sub_k {N k r p q s₀ a₀ : ℤ} (hN : N = k * r) (hk : 0 < k)
    (hδ : 0 < p * r + q * s₀) (hkq : k * q ≤ N) (hr : 2 ≤ r) (ha₀ : 0 ≤ a₀)
    (h : a₀ * (p * r + q * s₀) ≤ k * q) : a₀ ≤ N - k := by
  subst hN
  rcases (show p * r + q * s₀ = 1 ∨ 2 ≤ p * r + q * s₀ by omega) with h1 | h2
  · have hqr : q ≤ r := by nlinarith
    have hqr' : q ≠ r := by
      rintro rfl
      have e : q * (p + s₀) = 1 := by linear_combination h1
      rcases Int.eq_one_or_neg_one_of_mul_eq_one e with e1 | e1 <;> omega
    have hq1 : q ≤ r - 1 := by omega
    rw [h1, mul_one] at h
    nlinarith
  · nlinarith [mul_nonneg ha₀ (by linarith : (0:ℤ) ≤ p * r + q * s₀ - 2),
      mul_nonneg hk.le (by linarith : (0:ℤ) ≤ r - 2)]
theorem EdgeSetup.a0_le {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) (ha : S.a = (1, 0))
    {s₀ r p q : ℤ} (hΓ : S.Γ = (s₀, r)) (hΓ' : S.Γ' = (p, -q)) (hr : 2 ≤ r) {a₀ : ℤ}
    (ha₀ : 0 ≤ a₀) (h : a₀ * det S.Γ' S.Γ ≤ S.k * q) : a₀ ≤ sMax W S.Γ - S.k := by
  obtain ⟨-, hN, -, -, hδ, hδpos, hkq⟩ := S.coords ha hΓ hΓ'
  rw [hδ] at h
  exact a0_le_N_sub_k hN S.k_pos hδpos hkq hr ha₀ h
theorem gcd_coprime_succ (N σ : ℤ) :
    IsCoprime (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have h1 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ σ :=
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right N σ)
  have h2 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ σ + 1 :=
    (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right N (σ + 1))
  have h3 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ 1 := by
    have := dvd_sub h2 h1
    rwa [add_sub_cancel_left] at this
  have h4 : Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) ∣ 1 := by exact_mod_cast h3
  exact Nat.dvd_one.mp h4
theorem gcd_mul_gcd_dvd (N σ : ℤ) : (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) ∣ N :=
  (gcd_coprime_succ N σ).mul_dvd (Int.gcd_dvd_left N σ) (Int.gcd_dvd_left N (σ + 1))
theorem le_and_two_mul_le {N k ℓ : ℤ} (hN : 0 < N) (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ)
    (h : k * ℓ ∣ N) : k * ℓ ≤ N ∧ 2 * ((k - 1) + (ℓ - 1)) ≤ k * ℓ :=
  ⟨Int.le_of_dvd hN h, by nlinarith⟩
theorem gcd_swap (N σ : ℤ) :
    Int.gcd N (N - σ - 1) = Int.gcd N (σ + 1) ∧ Int.gcd N (N - σ - 1 + 1) = Int.gcd N σ := by
  constructor
  · rw [show N - σ - 1 = N - (σ + 1) by ring, Int.gcd_self_sub_right]
  · rw [show N - σ - 1 + 1 = N - σ by ring, Int.gcd_self_sub_right]
theorem choose_end_int {N σ : ℤ} (hσ : 0 ≤ σ) (hσN : σ < N)
    (hk : 2 ≤ (Int.gcd N σ : ℤ)) (hℓ : 2 ≤ (Int.gcd N (σ + 1) : ℤ)) :
    ((Int.gcd N σ : ℤ) + Int.gcd N (σ + 1) - 1 ≤ N - σ ∧ (Int.gcd N σ : ℤ) ≤ σ) ∨
      ((Int.gcd N (σ + 1) : ℤ) + Int.gcd N σ - 1 ≤ N - (N - σ - 1) ∧
        (Int.gcd N (σ + 1) : ℤ) ≤ N - σ - 1) := by
  have hN : 0 < N := by omega
  have hkl : (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) ≤ N :=
    Int.le_of_dvd hN (gcd_mul_gcd_dvd N σ)
  have hprod : 2 * ((Int.gcd N σ : ℤ) + Int.gcd N (σ + 1)) - 4 ≤
      (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) := by nlinarith
  have hσk : (Int.gcd N σ : ℤ) ≤ σ := by
    have hdvd : (Int.gcd N σ : ℤ) ∣ σ := Int.gcd_dvd_right N σ
    rcases hσ.lt_or_eq with h | h
    · exact Int.le_of_dvd h hdvd
    · exfalso
      subst h
      have : Int.gcd N (0 + 1) = 1 := by simp
      rw [this] at hℓ
      norm_num at hℓ
  have hσℓ : (Int.gcd N (σ + 1) : ℤ) ≤ N - σ - 1 := by
    have hdvd : (Int.gcd N (σ + 1) : ℤ) ∣ N - σ - 1 := by
      rw [show N - σ - 1 = N - (σ + 1) by ring]
      exact dvd_sub (Int.gcd_dvd_left N (σ + 1)) (Int.gcd_dvd_right N (σ + 1))
    rcases (show 0 < N - σ - 1 ∨ N - σ - 1 = 0 by omega) with h | h
    · exact Int.le_of_dvd h hdvd
    · exfalso
      have h1 : (Int.gcd N σ : ℤ) ∣ N - σ :=
        dvd_sub (Int.gcd_dvd_left N σ) (Int.gcd_dvd_right N σ)
      rw [show N - σ = 1 by omega] at h1
      have := Int.le_of_dvd one_pos h1
      omega
  by_cases h1 : (Int.gcd N σ : ℤ) + Int.gcd N (σ + 1) - 1 ≤ N - σ
  · exact Or.inl ⟨h1, hσk⟩
  · push_neg at h1
    exact Or.inr ⟨by linarith, hσℓ⟩
theorem sigma_zero_of_gcd_eq {N σ d : ℤ} (hN : 2 ≤ N) (hσ : 0 ≤ σ) (hσN : σ < N)
    (hd : 0 < d) (hk : (Int.gcd N σ : ℤ) = N) (hℓ : (Int.gcd N (σ + d) : ℤ) = N) :
    σ = 0 ∧ N ∣ d ∧ 2 ≤ d := by
  have h1 : N ∣ σ := by
    have := Int.gcd_dvd_right N σ
    rwa [hk] at this
  have hσ0 : σ = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hσ hσN h1
  have h2 : N ∣ σ + d := by
    have := Int.gcd_dvd_right N (σ + d)
    rwa [hℓ] at this
  rw [hσ0, zero_add] at h2
  exact ⟨hσ0, h2, le_trans hN (Int.le_of_dvd hd h2)⟩
namespace EdgeSetup
variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)
theorem d_one (hd : S.d = 1) {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.k = (Int.gcd (sMax W S.Γ) (det S.A T) : ℤ) ∧
      S.ℓ = (Int.gcd (sMax W S.Γ) (det S.A T + 1) : ℤ) ∧
      IsCoprime S.k S.ℓ ∧ S.k * S.ℓ ∣ sMax W S.Γ := by
  have hk := S.k_eq_gcd_σ hT
  have hℓ := S.ℓ_eq_gcd_σ hT
  rw [hd] at hℓ
  refine ⟨hk, hℓ, ?_, ?_⟩
  · rw [hk, hℓ]; exact gcd_coprime_succ _ _
  · rw [hk, hℓ]; exact gcd_mul_gcd_dvd _ _
theorem d_one_bound (hd : S.d = 1) (hk : 2 ≤ S.k) (hℓ : 2 ≤ S.ℓ) :
    S.k * S.ℓ ≤ sMax W S.Γ ∧ 2 * ((S.k - 1) + (S.ℓ - 1)) ≤ S.k * S.ℓ := by
  obtain ⟨T, hT, -, -⟩ := S.exists_T
  exact le_and_two_mul_le S.N_pos hk hℓ (S.d_one hd hT).2.2.2
theorem sigma_zero (hk : S.k = sMax W S.Γ) (hℓ : S.ℓ = sMax W S.Γ) (hN : 2 ≤ sMax W S.Γ)
    {T : ℤ × ℤ} (hT : det T S.Γ = 1) (hσ0 : 0 ≤ det S.A T) (hσN : det S.A T < sMax W S.Γ) :
    det S.A T = 0 ∧ sMax W S.Γ ∣ S.d ∧ 2 ≤ S.d :=
  sigma_zero_of_gcd_eq hN hσ0 hσN S.d_pos ((S.k_eq_gcd_σ hT).symm.trans hk)
    ((S.ℓ_eq_gcd_σ hT).symm.trans hℓ)
end EdgeSetup
namespace DetEquiv
variable (φ : DetEquiv)
lemma sMax_image (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) :
    sMax (W.image φ.e) (φ.e Γ) = sMax W Γ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [sMax]
  · apply sMax_eq_of
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [φ.det_map]; exact le_sMax hX Γ
    · obtain ⟨X, hX, hXe⟩ := exists_eq_sMax hW Γ
      exact ⟨φ.e X, Finset.mem_image_of_mem _ hX, by rw [φ.det_map, hXe]⟩
lemma isEdgeNormal_image {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} :
    IsEdgeNormal (W.image φ.e) (φ.e Γ) ↔ IsEdgeNormal W Γ := by
  unfold IsEdgeNormal
  rw [φ.primitive_iff, φ.sMax_image]
  constructor
  · rintro ⟨hp, X', hX', Y', hY', hne, hX'm, hY'm⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [φ.det_map] at hX'm hY'm
    exact ⟨hp, X, hX, Y, hY, fun h => hne (by rw [h]), hX'm, hY'm⟩
  · rintro ⟨hp, X, hX, Y, hY, hne, hXm, hYm⟩
    exact ⟨hp, φ.e X, Finset.mem_image_of_mem _ hX, φ.e Y, Finset.mem_image_of_mem _ hY,
      fun h => hne (φ.e.injective h), by rw [φ.det_map, hXm], by rw [φ.det_map, hYm]⟩
lemma isMaxEdgeNormal_image {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} (h : IsMaxEdgeNormal W Γ) :
    IsMaxEdgeNormal (W.image φ.e) (φ.e Γ) := by
  refine ⟨φ.isEdgeNormal_image.mpr h.1, fun Δ hΔ => ?_⟩
  obtain ⟨Δ₀, rfl⟩ : ∃ Δ₀, Δ = φ.e Δ₀ := ⟨φ.e.symm Δ, (φ.e.apply_symm_apply Δ).symm⟩
  rw [φ.sMax_image, φ.sMax_image]
  exact h.2 _ (φ.isEdgeNormal_image.mp hΔ)
lemma negClosed_image {W : Finset (ℤ × ℤ)} (h : NegClosed W) : NegClosed (W.image φ.e) := by
  intro X' hX'
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
  rw [show -φ.e X = φ.e (-X) from (map_neg φ.e X).symm]
  exact Finset.mem_image_of_mem _ (h X hX)
lemma spans_image {W : Finset (ℤ × ℤ)} (h : Spans W) : Spans (W.image φ.e) := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := h
  exact ⟨φ.e X, Finset.mem_image_of_mem _ hX, φ.e Y, Finset.mem_image_of_mem _ hY,
    by rwa [φ.det_map]⟩
end DetEquiv
public def EdgeSetup.map {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) (φ : DetEquiv) :
    EdgeSetup (W.image φ.e) where
  Γ := φ.e S.Γ
  A := φ.e S.A
  B := φ.e S.B
  d := S.d
  k := S.k
  a := φ.e S.a
  ℓ := S.ℓ
  b := φ.e S.b
  Γ' := φ.e S.Γ'
  negClosed := φ.negClosed_image S.negClosed
  spans := φ.spans_image S.spans
  maxEdge := φ.isMaxEdgeNormal_image S.maxEdge
  A_mem := Finset.mem_image_of_mem _ S.A_mem
  B_mem := Finset.mem_image_of_mem _ S.B_mem
  A_max := by rw [φ.det_map, φ.sMax_image, S.A_max]
  B_max := by rw [φ.det_map, φ.sMax_image, S.B_max]
  seg := by
    intro X' hX' hX'm
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    rw [φ.det_map, φ.sMax_image] at hX'm
    obtain ⟨t, ht0, htd, hXt⟩ := S.seg X hX hX'm
    exact ⟨t, ht0, htd, by rw [hXt, map_sub, map_zsmul]⟩
  A_sub_B := by rw [← map_sub, S.A_sub_B, map_zsmul]
  d_pos := S.d_pos
  k_pos := S.k_pos
  a_prim := (φ.primitive_iff _).mpr S.a_prim
  A_eq := by rw [S.A_eq, map_zsmul]
  ℓ_pos := S.ℓ_pos
  b_prim := (φ.primitive_iff _).mpr S.b_prim
  B_eq := by rw [S.B_eq, map_zsmul]
  Γ'_prim := (φ.primitive_iff _).mpr S.Γ'_prim
  Γ'_min := by
    intro X' hX'
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    rw [φ.det_map, φ.det_map]; exact S.Γ'_min X hX
  Γ'_two := by
    obtain ⟨C, hC, hCA, hCd⟩ := S.Γ'_two
    exact ⟨φ.e C, Finset.mem_image_of_mem _ hC, fun h => hCA (φ.e.injective h),
      by rw [φ.det_map, φ.det_map, hCd]⟩
  B_gt := by rw [φ.det_map, φ.det_map]; exact S.B_gt
  sMax_neg_Γ' := by
    rw [show -φ.e S.Γ' = φ.e (-S.Γ') from (map_neg φ.e S.Γ').symm, φ.sMax_image,
      S.sMax_neg_Γ', φ.det_map]
  sMax_neg_Γ'_le := by
    rw [show -φ.e S.Γ' = φ.e (-S.Γ') from (map_neg φ.e S.Γ').symm, φ.sMax_image,
      φ.sMax_image]
    exact S.sMax_neg_Γ'_le
theorem EdgeSetup.normalize {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) :
    ∃ φ : DetEquiv, (S.map φ).a = (1, 0) :=
  exists_detEquiv_primitive S.a_prim
theorem exists_normalized {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ φ : DetEquiv, ∃ S : EdgeSetup (W.image φ.e), S.a = (1, 0) := by
  obtain ⟨S⟩ := EdgeSetup.nonempty hn hsp
  obtain ⟨φ, hφ⟩ := S.normalize
  exact ⟨φ, S.map φ, hφ⟩
public def mirror : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun X := (X.1, -X.2)
  invFun X := (X.1, -X.2)
  left_inv X := by simp
  right_inv X := by simp
  map_add' X Y := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring
@[simp] lemma mirror_apply (X : ℤ × ℤ) : mirror X = (X.1, -X.2) := rfl
lemma det_mirror (x y : ℤ × ℤ) : det (mirror x) (mirror y) = -det x y := by
  simp only [mirror_apply, det]; ring
lemma det_mirror_neg (x y : ℤ × ℤ) : det (mirror x) (mirror (-y)) = det x y := by
  rw [det_mirror, det_neg_right, neg_neg]
lemma primitive_mirror (x : ℤ × ℤ) : Primitive (mirror x) ↔ Primitive x := by
  simp only [Primitive, mirror_apply, Int.gcd_neg]
lemma sMax_mirror (W : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    sMax (W.image mirror) (mirror (-Δ)) = sMax W Δ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [sMax]
  · apply sMax_eq_of
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [det_mirror_neg]; exact le_sMax hX Δ
    · obtain ⟨X, hX, hXe⟩ := exists_eq_sMax hW Δ
      exact ⟨mirror X, Finset.mem_image_of_mem _ hX, by rw [det_mirror_neg, hXe]⟩
lemma isEdgeNormal_mirror {W : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} :
    IsEdgeNormal (W.image mirror) (mirror (-Δ)) ↔ IsEdgeNormal W Δ := by
  unfold IsEdgeNormal
  rw [primitive_mirror, primitive_neg, sMax_mirror]
  constructor
  · rintro ⟨hp, X', hX', Y', hY', hne, hX'm, hY'm⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [det_mirror_neg] at hX'm hY'm
    exact ⟨hp, X, hX, Y, hY, fun h => hne (by rw [h]), hX'm, hY'm⟩
  · rintro ⟨hp, X, hX, Y, hY, hne, hXm, hYm⟩
    exact ⟨hp, mirror X, Finset.mem_image_of_mem _ hX, mirror Y,
      Finset.mem_image_of_mem _ hY, fun h => hne (mirror.injective h),
      by rw [det_mirror_neg, hXm], by rw [det_mirror_neg, hYm]⟩
lemma isMaxEdgeNormal_mirror {W : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (h : IsMaxEdgeNormal W Δ) :
    IsMaxEdgeNormal (W.image mirror) (mirror (-Δ)) := by
  refine ⟨isEdgeNormal_mirror.mpr h.1, fun Δ' hΔ' => ?_⟩
  obtain ⟨Δ₀, rfl⟩ : ∃ Δ₀, Δ' = mirror (-Δ₀) :=
    ⟨-mirror Δ', by rw [neg_neg]; exact (mirror.apply_symm_apply Δ').symm⟩
  rw [sMax_mirror, sMax_mirror]
  exact h.2 _ (isEdgeNormal_mirror.mp hΔ')
lemma negClosed_mirror {W : Finset (ℤ × ℤ)} (h : NegClosed W) :
    NegClosed (W.image mirror) := by
  intro X' hX'
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
  rw [show -mirror X = mirror (-X) from (map_neg mirror X).symm]
  exact Finset.mem_image_of_mem _ (h X hX)
lemma spans_mirror {W : Finset (ℤ × ℤ)} (h : Spans W) : Spans (W.image mirror) := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := h
  exact ⟨mirror X, Finset.mem_image_of_mem _ hX, mirror Y, Finset.mem_image_of_mem _ hY,
    by rw [det_mirror]; exact neg_ne_zero.mpr hXY⟩
namespace EdgeSetup
variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)
theorem swap : ∃ S' : EdgeSetup (W.image mirror), S'.Γ = mirror (-S.Γ) ∧
    S'.A = mirror S.B ∧ S'.B = mirror S.A ∧ S'.d = S.d ∧ S'.k = S.ℓ ∧ S'.ℓ = S.k := by
  classical
  obtain ⟨S', hS'⟩ := exists_of_max (negClosed_mirror S.negClosed) (spans_mirror S.spans)
    (isMaxEdgeNormal_mirror S.maxEdge)
  have hA' : S'.A = mirror S.B := by
    symm
    apply S'.A_unique (Finset.mem_image_of_mem _ S.B_mem)
    · rw [hS', det_mirror_neg, sMax_mirror, S.B_max]
    · intro X' hX' hX'm
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [hS', det_mirror_neg, sMax_mirror] at hX'm
      obtain ⟨t, ht0, htd, hXt⟩ := S.seg X hX hX'm
      refine ⟨S.d - t, by linarith, ?_⟩
      rw [hS', hXt, show S.A = S.B + S.d • S.Γ by rw [S.B_eq_A_sub]; abel]
      simp only [map_add, map_sub, map_neg, map_zsmul, sub_smul, smul_neg]
      abel
  have hB' : S'.B = mirror S.A := by
    symm
    apply S'.B_unique (Finset.mem_image_of_mem _ S.A_mem)
    · rw [hS', det_mirror_neg, sMax_mirror, S.A_max]
    · intro X' hX' hX'm
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [hS', det_mirror_neg, sMax_mirror] at hX'm
      obtain ⟨t, ht0, -, hXt⟩ := S.seg X hX hX'm
      refine ⟨t, ht0, ?_⟩
      rw [hS', hXt]
      simp only [map_sub, map_neg, map_zsmul, smul_neg]
      abel
  have hm : mirror (-S.Γ) ≠ 0 := hS' ▸ S'.Γ_ne_zero
  have hd' : S'.d = S.d := by
    have h1 := S'.A_sub_B
    rw [hA', hB', hS'] at h1
    have h2 : mirror S.B - mirror S.A = S.d • mirror (-S.Γ) := by
      rw [← map_sub, ← map_zsmul, smul_neg, ← S.A_sub_B, neg_sub]
    exact smul_cancel hm (h1.symm.trans h2)
  have hk' : S'.k = S.ℓ := by
    rw [S'.k_eq_gcd, hA', S.ℓ_eq_gcd, mirror_apply]
    simp only [Int.gcd_neg]
  have hℓ' : S'.ℓ = S.k := by
    rw [S'.ℓ_eq_gcd, hB', S.k_eq_gcd, mirror_apply]
    simp only [Int.gcd_neg]
  exact ⟨S', hS', hA', hB', hd', hk', hℓ'⟩
theorem swap_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    det (mirror (T - S.Γ)) (mirror (-S.Γ)) = 1 ∧
      det (mirror S.B) (mirror (T - S.Γ)) = sMax W S.Γ - det S.A T - S.d := by
  constructor
  · rw [det_mirror_neg, det_sub_left, det_self, sub_zero, hT]
  · rw [det_mirror, det_sub_right, S.B_max, S.B_eq_A_sub, det_sub_left, det_smul_left,
      det_comm T S.Γ, hT]
    ring
theorem choose_end (hd : S.d = 1) (hk : 2 ≤ S.k) (hℓ : 2 ≤ S.ℓ) :
    ∃ W' : Finset (ℤ × ℤ), ∃ S' : EdgeSetup W', ∃ T : ℤ × ℤ,
      (W' = W ∨ W' = W.image mirror) ∧ sMax W' S'.Γ = sMax W S.Γ ∧ S'.d = 1 ∧
      ((S'.k = S.k ∧ S'.ℓ = S.ℓ) ∨ (S'.k = S.ℓ ∧ S'.ℓ = S.k)) ∧
      det T S'.Γ = 1 ∧ S'.k ≤ det S'.A T ∧
      S'.k + S'.ℓ - 1 ≤ sMax W' S'.Γ - det S'.A T := by
  obtain ⟨T, hT, h0, hlt⟩ := S.exists_T
  obtain ⟨hkg, hℓg, -, -⟩ := S.d_one hd hT
  rcases choose_end_int h0 hlt (hkg ▸ hk) (hℓg ▸ hℓ) with h | h
  · refine ⟨W, S, T, Or.inl rfl, rfl, hd, Or.inl ⟨rfl, rfl⟩, hT, ?_, ?_⟩
    · rw [hkg]; exact h.2
    · rw [hkg, hℓg]; exact h.1
  · obtain ⟨S', hΓ, hA, -, hd', hk', hℓ'⟩ := S.swap
    obtain ⟨hT', hσ'⟩ := S.swap_σ hT
    have hN' : sMax (W.image mirror) S'.Γ = sMax W S.Γ := by rw [hΓ, sMax_mirror]
    refine ⟨W.image mirror, S', mirror (T - S.Γ), Or.inr rfl, hN', hd'.trans hd,
      Or.inr ⟨hk', hℓ'⟩, by rw [hΓ]; exact hT', ?_, ?_⟩
    · rw [hA, hσ', hk', hℓg, hd]; exact h.2
    · rw [hA, hσ', hk', hℓ', hN', hd, hkg, hℓg]; linarith [h.1]
end EdgeSetup
end GNW.Lattice
end

-- === MOD 43: GNW.TorusFamilyDefs ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
section Cycles
variable (M : CMap D)
public noncomputable def famNext (A : Finset D) (d : D) : D :=
  open Classical in
  if h : ∃ e ∈ A, M.vert e = M.head d then Classical.choose h else d
public noncomputable def famCycle (A : Finset D) (d : D) : Finset D :=
  open Classical in
  A.filter fun e => ∃ k : ℕ, (M.famNext A)^[k] d = e
public noncomputable def famCycles (A : Finset D) : Finset (Finset D) :=
  A.image (M.famCycle A)
public def IsCyc (C : Finset D) : Prop :=
  M.IsFamily C ∧ C.Nonempty ∧ M.famCycles C = {C}
end Cycles
variable {M : CMap D}
namespace TorusCoords
public def IsParFamily (τ : M.TorusCoords) (A : Finset D) : Prop :=
  M.IsFamily A ∧ ∀ C ∈ M.famCycles A, ∀ C' ∈ M.famCycles A, τ.cls C = τ.cls C'
open Classical in
public noncomputable def famW (τ : M.TorusCoords) : Finset (ℤ × ℤ) :=
  (Finset.univ.filter (IsParFamily τ)).image τ.cls
end TorusCoords
end CMap
end GNW
end

-- === MOD 44: GNW.TorusFamilyCycles ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace IsFamily
variable {A : Finset D} (hA : M.IsFamily A)
include hA
lemma famNext_exists {d : D} (hd : d ∈ A) : ∃ e ∈ A, M.vert e = M.head d :=
  (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩
lemma famNext_spec {d : D} (hd : d ∈ A) :
    M.famNext A d ∈ A ∧ M.vert (M.famNext A d) = M.head d := by
  have h := hA.famNext_exists hd
  unfold famNext
  rw [dif_pos h]
  exact Classical.choose_spec h
lemma famNext_mem {d : D} (hd : d ∈ A) : M.famNext A d ∈ A := (hA.famNext_spec hd).1
lemma vert_famNext {d : D} (hd : d ∈ A) : M.vert (M.famNext A d) = M.head d :=
  (hA.famNext_spec hd).2
lemma famNext_eq_of {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.vert e = M.head d) :
    M.famNext A d = e :=
  hA.out_unique (hA.famNext_mem hd) he ((hA.vert_famNext hd).trans h.symm)
lemma famNext_inj {d d' : D} (hd : d ∈ A) (hd' : d' ∈ A)
    (h : M.famNext A d = M.famNext A d') : d = d' :=
  hA.in_unique hd hd' (by rw [← hA.vert_famNext hd, ← hA.vert_famNext hd', h])
lemma famNext_iterate_mem {d : D} (hd : d ∈ A) (k : ℕ) : (M.famNext A)^[k] d ∈ A := by
  induction k with
  | zero => simpa using hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact hA.famNext_mem ih
lemma famNext_exists_period : ∃ N, 0 < N ∧ ∀ d ∈ A, (M.famNext A)^[N] d = d := by
  classical
  let g : D → D := fun d => if d ∈ A then M.famNext A d else d
  have hg : Injective g := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [g, if_pos hx, if_pos hy] at hxy
      exact hA.famNext_inj hx hy hxy
    · simp only [g, if_pos hx, if_neg hy] at hxy
      exact absurd (hxy ▸ hA.famNext_mem hx) hy
    · simp only [g, if_neg hx, if_pos hy] at hxy
      exact absurd (hxy.symm ▸ hA.famNext_mem hy) hx
    · simpa only [g, if_neg hx, if_neg hy] using hxy
  let π : Perm D := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have hπ : ∀ d ∈ A, ∀ k : ℕ, (π ^ k) d = (M.famNext A)^[k] d := by
    intro d hd k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
      show g _ = _
      simp only [g, if_pos (hA.famNext_iterate_mem hd k)]
  refine ⟨orderOf π, orderOf_pos π, fun d hd => ?_⟩
  rw [← hπ d hd, pow_orderOf_eq_one, Perm.one_apply]
lemma famNext_iterate_mul_period {N : ℕ} (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {d : D} (hd : d ∈ A)
    (k : ℕ) : (M.famNext A)^[N * k] d = d := by
  have : IsPeriodicPt (M.famNext A) N d := hN d hd
  exact (this.mul_const k).eq
lemma famNext_iterate_symm {d e : D} (hd : d ∈ A) {k : ℕ} (h : (M.famNext A)^[k] d = e) :
    ∃ j : ℕ, (M.famNext A)^[j] e = d := by
  obtain ⟨N, hN, hper⟩ := hA.famNext_exists_period
  refine ⟨N * k - k, ?_⟩
  rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN)]
  exact hA.famNext_iterate_mul_period hper hd k
omit hA in
lemma mem_famCycle {d e : D} :
    e ∈ M.famCycle A d ↔ e ∈ A ∧ ∃ k : ℕ, (M.famNext A)^[k] d = e := by
  classical
  simp only [famCycle, Finset.mem_filter]
omit hA in
lemma famCycle_subset (d : D) : M.famCycle A d ⊆ A := by
  intro e he
  exact (mem_famCycle.1 he).1
omit hA in
lemma self_mem_famCycle {d : D} (hd : d ∈ A) : d ∈ M.famCycle A d :=
  mem_famCycle.2 ⟨hd, 0, rfl⟩
lemma famNext_mem_famCycle {d e : D} (he : e ∈ M.famCycle A d) :
    M.famNext A e ∈ M.famCycle A d := by
  obtain ⟨heA, k, hk⟩ := mem_famCycle.1 he
  refine mem_famCycle.2 ⟨hA.famNext_mem heA, k + 1, ?_⟩
  rw [Function.iterate_succ_apply', hk]
lemma famCycle_eq_of_mem {d e : D} (hd : d ∈ A) (he : e ∈ M.famCycle A d) :
    M.famCycle A e = M.famCycle A d := by
  obtain ⟨heA, k, hk⟩ := mem_famCycle.1 he
  obtain ⟨j, hj⟩ := hA.famNext_iterate_symm hd hk
  ext x
  simp only [mem_famCycle]
  constructor
  · rintro ⟨hx, i, hi⟩
    exact ⟨hx, i + k, by rw [Function.iterate_add_apply, hk, hi]⟩
  · rintro ⟨hx, i, hi⟩
    exact ⟨hx, i + j, by rw [Function.iterate_add_apply, hj, hi]⟩
omit hA in
lemma mem_famCycles_iff {C : Finset D} : C ∈ M.famCycles A ↔ ∃ d ∈ A, M.famCycle A d = C := by
  unfold famCycles
  exact Finset.mem_image
lemma famCycles_disjoint_aux {C C' : Finset D} (hC : C ∈ M.famCycles A)
    (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') : Disjoint C C' := by
  obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 hC
  obtain ⟨d', hd', rfl⟩ := mem_famCycles_iff.1 hC'
  rw [Finset.disjoint_left]
  intro x hx hx'
  apply hne
  rw [← hA.famCycle_eq_of_mem hd hx, hA.famCycle_eq_of_mem hd' hx']
lemma famCycles_vertex_disjoint_aux {C C' : Finset D} (hC : C ∈ M.famCycles A)
    (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') :
    ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d' := by
  intro d hd d' hd' hv
  obtain ⟨c, -, rfl⟩ := mem_famCycles_iff.1 hC
  obtain ⟨c', -, rfl⟩ := mem_famCycles_iff.1 hC'
  have e : d = d' := hA.out_unique (famCycle_subset c hd) (famCycle_subset c' hd') hv
  subst e
  exact Finset.disjoint_left.1 (hA.famCycles_disjoint_aux hC hC' hne) hd hd'
lemma famCycles_mem_sup {s : Finset (Finset D)} {x : D} :
    x ∈ s.sup id ↔ ∃ C ∈ s, x ∈ C := by
  simp [Finset.mem_sup]
omit hA in
lemma famCycles_sup_subset {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) : s.sup id ⊆ A := by
  intro x hx
  simp only [Finset.mem_sup, id] at hx
  obtain ⟨C, hC, hxC⟩ := hx
  obtain ⟨d, -, rfl⟩ := mem_famCycles_iff.1 (hs hC)
  exact famCycle_subset d hxC
lemma sup_famCycles_aux : (M.famCycles A).sup id = A := by
  apply Finset.Subset.antisymm (famCycles_sup_subset (Finset.Subset.refl _))
  intro d hd
  simp only [Finset.mem_sup, id]
  exact ⟨M.famCycle A d, mem_famCycles_iff.2 ⟨d, hd, rfl⟩, self_mem_famCycle hd⟩
lemma famNext_closed_isFamily {B : Finset D} (hBA : B ⊆ A) (hcl : ∀ x ∈ B, M.famNext A x ∈ B) :
    M.IsFamily B := by
  have hout : ∀ v, (B.filter fun d => M.vert d = v).card ≤ 1 := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hBA)).trans (hA.out_le v)
  have hle : ∀ v, (B.filter fun d => M.head d = v).card ≤ (B.filter fun d => M.vert d = v).card := by
    intro v
    apply Finset.card_le_card_of_injOn (M.famNext A)
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hcl x hx'.1, (hA.vert_famNext (hBA hx'.1)).trans hx'.2⟩
    · intro x hx y hy hxy
      exact hA.famNext_inj (hBA (Finset.mem_filter.1 hx).1) (hBA (Finset.mem_filter.1 hy).1) hxy
  have hsum : ∑ v, (B.filter fun d => M.head d = v).card =
      ∑ v, (B.filter fun d => M.vert d = v).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (M.head x)),
      ← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (M.vert x))]
  have heq := (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).1 hsum
  exact ⟨hout, fun v => heq v (Finset.mem_univ v), fun d hd hαd => hA.α_not_mem d (hBA hd) (hBA hαd)⟩
lemma famNext_sup_closed {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) :
    ∀ x ∈ s.sup id, M.famNext A x ∈ s.sup id := by
  intro x hx
  simp only [Finset.mem_sup, id] at hx ⊢
  obtain ⟨C, hC, hxC⟩ := hx
  obtain ⟨d, -, rfl⟩ := mem_famCycles_iff.1 (hs hC)
  exact ⟨_, hC, hA.famNext_mem_famCycle hxC⟩
lemma sup_subset_aux (s : Finset (Finset D)) (hs : s ⊆ M.famCycles A) :
    M.IsFamily (s.sup id) :=
  hA.famNext_closed_isFamily (famCycles_sup_subset hs) (hA.famNext_sup_closed hs)
lemma famNext_of_subset {B : Finset D} (hB : M.IsFamily B) (hBA : B ⊆ A) {x : D} (hx : x ∈ B) :
    M.famNext B x = M.famNext A x :=
  hA.out_unique (hBA (hB.famNext_mem hx)) (hA.famNext_mem (hBA hx))
    ((hB.vert_famNext hx).trans (hA.vert_famNext (hBA hx)).symm)
lemma famNext_iterate_of_subset {B : Finset D} (hB : M.IsFamily B) (hBA : B ⊆ A) {x : D} (hx : x ∈ B)
    (k : ℕ) : (M.famNext B)^[k] x = (M.famNext A)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      hA.famNext_of_subset hB hBA (ih ▸ hB.famNext_iterate_mem hx k)]
lemma famCycles_sup {s : Finset (Finset D)} (hs : s ⊆ M.famCycles A) :
    M.famCycles (s.sup id) = s := by
  set B := s.sup id with hBdef
  have hB : M.IsFamily B := hA.sup_subset_aux s hs
  have hBA : B ⊆ A := famCycles_sup_subset hs
  have hcyc : ∀ x ∈ B, M.famCycle B x = M.famCycle A x := by
    intro x hx
    have hsub : M.famCycle A x ⊆ B := by
      simp only [hBdef, Finset.mem_sup, id] at hx
      obtain ⟨C, hC, hxC⟩ := hx
      obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC)
      rw [hA.famCycle_eq_of_mem hd hxC]
      intro y hy
      simp only [hBdef, Finset.mem_sup, id]
      exact ⟨_, hC, hy⟩
    ext e
    simp only [mem_famCycle, hA.famNext_iterate_of_subset hB hBA hx]
    constructor
    · rintro ⟨he, k, hk⟩; exact ⟨hBA he, k, hk⟩
    · rintro ⟨he, k, hk⟩; exact ⟨hsub (mem_famCycle.2 ⟨he, k, hk⟩), k, hk⟩
  ext C
  rw [mem_famCycles_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hcyc x hx]
    simp only [hBdef, Finset.mem_sup, id] at hx
    obtain ⟨C', hC', hxC'⟩ := hx
    obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC')
    rw [hA.famCycle_eq_of_mem hd hxC']
    exact hC'
  · intro hC
    obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 (hs hC)
    have hdB : d ∈ B := by
      simp only [hBdef, Finset.mem_sup, id]
      exact ⟨_, hC, self_mem_famCycle hd⟩
    exact ⟨d, hdB, hcyc d hdB⟩
lemma mem_famCycles_aux {C : Finset D} (hC : C ∈ M.famCycles A) : M.IsCyc C ∧ C ⊆ A := by
  have hs : ({C} : Finset (Finset D)) ⊆ M.famCycles A := Finset.singleton_subset_iff.2 hC
  have h1 := hA.sup_subset_aux _ hs
  have h2 := hA.famCycles_sup hs
  simp only [Finset.sup_singleton, id] at h1 h2
  obtain ⟨d, hd, rfl⟩ := mem_famCycles_iff.1 hC
  exact ⟨⟨h1, ⟨d, self_mem_famCycle hd⟩, h2⟩, famCycle_subset d⟩
lemma famImageα_aux : M.IsFamily (A.image M.α) := by
  have hαinj : Injective M.α := M.α.injective
  have hcard : ∀ (p : D → Prop) [DecidablePred p],
      ((A.image M.α).filter p).card = (A.filter fun d => p (M.α d)).card := by
    intro p _
    rw [Finset.filter_image, Finset.card_image_of_injective _ hαinj]
  refine ⟨fun v => ?_, fun v => ?_, fun d hd hαd => ?_⟩
  · rw [hcard]
    have : (A.filter fun d => M.vert (M.α d) = v) = A.filter fun d => M.head d = v := rfl
    rw [this]
    exact hA.in_le v
  · rw [hcard, hcard]
    have e1 : (A.filter fun d => M.head (M.α d) = v) = A.filter fun d => M.vert d = v := by
      simp [head]
    have e2 : (A.filter fun d => M.vert (M.α d) = v) = A.filter fun d => M.head d = v := rfl
    rw [e1, e2, hA.in_eq_out v]
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hαd
    rw [M.α_α'] at hyx
    exact hA.α_not_mem y hy (hyx ▸ hx)
lemma famBalanced_aux : M.Balanced A := fun v => (hA.in_eq_out v).symm
lemma famNext_reverse {N : ℕ} (hN0 : 0 < N) (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {x : D}
    (hx : x ∈ A) :
    M.famNext (A.image M.α) (M.α x) = M.α ((M.famNext A)^[N - 1] x) := by
  apply hA.famImageα_aux.famNext_eq_of (Finset.mem_image_of_mem _ hx)
    (Finset.mem_image_of_mem _ (hA.famNext_iterate_mem hx _))
  show M.vert (M.α ((M.famNext A)^[N - 1] x)) = M.vert (M.α (M.α x))
  rw [M.α_α']
  show M.head ((M.famNext A)^[N - 1] x) = M.vert x
  rw [← hA.vert_famNext (hA.famNext_iterate_mem hx _), ← Function.iterate_succ_apply' (M.famNext A),
    Nat.succ_eq_add_one, Nat.sub_add_cancel hN0, hN x hx]
lemma famNext_iterate_reverse {N : ℕ} (hN0 : 0 < N) (hN : ∀ d ∈ A, (M.famNext A)^[N] d = d) {x : D}
    (hx : x ∈ A) (k : ℕ) :
    (M.famNext (A.image M.α))^[k] (M.α x) = M.α ((M.famNext A)^[(N - 1) * k] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hA.famNext_reverse hN0 hN (hA.famNext_iterate_mem hx _),
      ← Function.iterate_add_apply, Nat.mul_succ, Nat.add_comm]
lemma famCycle_reverse {x : D} (hx : x ∈ A) :
    M.famCycle (A.image M.α) (M.α x) = (M.famCycle A x).image M.α := by
  obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
  have hA' := hA.famImageα_aux
  ext e
  constructor
  · intro he
    obtain ⟨-, k, rfl⟩ := mem_famCycle.1 he
    rw [hA.famNext_iterate_reverse hN0 hN hx]
    exact Finset.mem_image_of_mem _ (mem_famCycle.2 ⟨hA.famNext_iterate_mem hx _, _, rfl⟩)
  · intro he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hyA, k, rfl⟩ := mem_famCycle.1 hy
    have hyA' : M.α ((M.famNext A)^[k] x) ∈ A.image M.α := Finset.mem_image_of_mem _ hyA
    have hxy : M.α x ∈ M.famCycle (A.image M.α) (M.α ((M.famNext A)^[k] x)) := by
      refine mem_famCycle.2 ⟨Finset.mem_image_of_mem _ hx, k, ?_⟩
      rw [hA.famNext_iterate_reverse hN0 hN hyA, ← Function.iterate_add_apply]
      congr 1
      have : (N - 1) * k + k = N * k := by
        rcases N with _ | N
        · omega
        · simp only [Nat.add_sub_cancel]; ring
      rw [this, hA.famNext_iterate_mul_period hN hx k]
    rw [hA'.famCycle_eq_of_mem hyA' hxy]
    exact self_mem_famCycle hyA'
lemma famCycles_reverse :
    M.famCycles (A.image M.α) = (M.famCycles A).image (Finset.image M.α) := by
  unfold famCycles
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact hA.famCycle_reverse hx
end IsFamily
namespace TorusCoords
variable {τ : M.TorusCoords}
lemma cls_sup_famCycles {A : Finset D} (hA : M.IsFamily A) {s : Finset (Finset D)}
    (hs : s ⊆ M.famCycles A) : τ.cls (s.sup id) = ∑ C ∈ s, τ.cls C := by
  unfold cls
  rw [Finset.sup_eq_biUnion, Finset.sum_biUnion]
  · rfl
  · intro C hC C' hC' hne
    exact hA.famCycles_disjoint_aux (hs hC) (hs hC') hne
lemma cls_eq_sum_famCycles_aux {A : Finset D} (hA : M.IsFamily A) :
    τ.cls A = ∑ C ∈ M.famCycles A, τ.cls C := by
  conv_lhs => rw [← hA.sup_famCycles_aux]
  exact cls_sup_famCycles hA (Finset.Subset.refl _)
lemma cls_famImageα_aux (A : Finset D) : τ.cls (A.image M.α) = - τ.cls A := by
  unfold cls
  rw [Finset.sum_image (fun x _ y _ h => M.α.injective h), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun d _ => τ.ω_α d
lemma mem_famW_aux {X : ℤ × ℤ} : X ∈ famW τ ↔ ∃ A, IsParFamily τ A ∧ τ.cls A = X := by
  unfold famW
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
end TorusCoords
namespace IsCyc
variable {C : Finset D} (hC : M.IsCyc C)
include hC
lemma isFamily : M.IsFamily C := hC.1
lemma nonempty : C.Nonempty := hC.2.1
lemma famCycles_eq : M.famCycles C = {C} := hC.2.2
lemma famCycle_eq {d : D} (hd : d ∈ C) : M.famCycle C d = C := by
  have : M.famCycle C d ∈ M.famCycles C := IsFamily.mem_famCycles_iff.2 ⟨d, hd, rfl⟩
  rw [hC.famCycles_eq] at this
  exact Finset.mem_singleton.1 this
lemma exists_iterate {d e : D} (hd : d ∈ C) (he : e ∈ C) : ∃ k : ℕ, (M.famNext C)^[k] d = e := by
  rw [← hC.famCycle_eq hd] at he
  exact (IsFamily.mem_famCycle.1 he).2
lemma isParFamily (τ : M.TorusCoords) : τ.IsParFamily C := by
  refine ⟨hC.isFamily, fun C₁ h₁ C₂ h₂ => ?_⟩
  rw [hC.famCycles_eq, Finset.mem_singleton] at h₁ h₂
  rw [h₁, h₂]
lemma cls_mem_famW (τ : M.TorusCoords) : τ.cls C ∈ τ.famW :=
  TorusCoords.mem_famW_aux.2 ⟨C, hC.isParFamily τ, rfl⟩
end IsCyc
lemma IsFamily.cls_mem_closure_famW {A : Finset D} (hA : M.IsFamily A) (τ : M.TorusCoords) :
    τ.cls A ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)) := by
  rw [TorusCoords.cls_eq_sum_famCycles_aux hA]
  refine AddSubgroup.sum_mem _ fun C hC => AddSubgroup.subset_closure ?_
  exact (hA.mem_famCycles_aux hC).1.cls_mem_famW τ
end CMap
end GNW
end

-- === MOD 45: GNW.TorusFamilyHeight ===
section
open Equiv Function
namespace GNW
namespace CMap
namespace TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace FamHeight
lemma sameCycle_const {X : Type*} {π : Perm X} {v : X → ℤ} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hv]
    exact ih
  | pred i ih =>
    have hinv : ∀ y, v (π⁻¹ y) = v y := fun y => by
      rw [← hv (π⁻¹ y)]; simp
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma ediv_step {m t s : ℤ} (hm : 0 < m) (hdvd : m ∣ t) (hs : s = t - 1) :
    s / m = t / m - 1 := by
  obtain ⟨k, rfl⟩ := hdvd
  subst hs
  rw [Int.mul_ediv_cancel_left _ hm.ne',
    show m * k - 1 = (m - 1) + (k - 1) * m by ring, Int.add_mul_ediv_right _ _ hm.ne',
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
lemma vert_pow (k : ℕ) (c : D) : M.vert ((M.σ ^ k) c) = M.vert c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
lemma hgt_face {X : ℤ × ℤ} {h : τ.cover.Face → ℤ}
    (hsh : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det X w)
    (d : D) (z : ℤ × ℤ) : h (τ.cover.face (d, z)) = h (τ.cover.face (d, 0)) + det X z := by
  have e : τ.cover.face (d, z) = τ.shiftFace z (τ.cover.face (d, 0)) := by
    simp only [shiftFace_face, shift_apply, zero_add]
  rw [e, hsh]
lemma hgt_σ {C : Finset D} {h : τ.cover.Face → ℤ}
    (hσ : ∀ p : D × ℤ × ℤ, h (τ.cover.cornerFace (M.σ p.1, p.2)) =
      h (τ.cover.cornerFace p) + M.flow C (M.σ p.1))
    (x : D) : h (τ.cover.face (M.σ x, 0)) = h (τ.cover.face (x, 0)) + M.flow C x := by
  have := hσ (M.σ.symm x, 0)
  simp only [CMap.cornerFace, cover_σ_apply, Equiv.apply_symm_apply] at this
  exact this
lemma hgt_φ {X : ℤ × ℤ} {h : τ.cover.Face → ℤ}
    (hsh : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h (τ.shiftFace w F) = h F + det X w) (d : D) :
    h (τ.cover.face (d, 0)) = h (τ.cover.face (M.σ (M.α d), 0)) + det X (τ.ω d) := by
  have e : τ.cover.φ (d, 0) = (M.σ (M.α d), τ.ω d) := by
    rw [cover_φ_apply]; exact Prod.ext rfl (zero_add _)
  rw [← hgt_face hsh, ← e, τ.cover.face_φ]
lemma cornerFace_α (d : D) (z : ℤ × ℤ) :
    τ.cover.cornerFace (d, z) = τ.cover.cornerFace (M.α (M.σ d), z - τ.ω (M.α (M.σ d))) := by
  unfold CMap.cornerFace
  rw [← τ.cover.face_α_eq_face_σ (M.α (M.σ d), z - τ.ω (M.α (M.σ d)))]
  simp only [cover_α_apply, cover_σ_apply, α_α', sub_add_cancel]
lemma crossingN_of_height {f : D → ℤ} {Y : ℤ × ℤ} (hgt : τ.cover.Face → ℤ)
    (hσ : ∀ p : D × ℤ × ℤ, hgt (τ.cover.cornerFace (M.σ p.1, p.2)) =
      hgt (τ.cover.cornerFace p) + f (M.σ p.1))
    (hsh : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), hgt (τ.shiftFace w F) = hgt F + det Y w)
    {n : ℕ} (S : M.VFCurve n) : S.crossingN f = det Y (τ.curveCls S) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : D → ℤ, ∀ c, Q c = hgt (τ.cover.cornerFace (c, 0)) :=
    ⟨_, fun _ => rfl⟩
  have hQ : ∀ c, Q (M.σ c) = Q c + f (M.σ c) := by
    intro c
    rw [hQdef, hQdef]
    exact hσ (c, 0)
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨P', hP'def⟩ : ∃ P' : D → ℤ, ∀ d, P' d = hgt (τ.cover.face (d, G d)) :=
    ⟨_, fun _ => rfl⟩
  have hP' : ∀ d, P' (M.φ d) = P' d := by
    intro d
    rw [hP'def, hP'def, hG, ← τ.cover.face_φ (d, G d), cover_φ_apply]
  let b : M.Face → ℤ := Quotient.lift P' (fun x y hxy => sameCycle_const hP' hxy)
  have hb : ∀ d, b (M.face d) = P' d := fun _ => rfl
  have hQ' : ∀ c, Q c = b (M.cornerFace c) - det Y (G (M.σ c)) := by
    intro c
    have e : τ.cover.cornerFace (c, 0) =
        τ.shiftFace (-G (M.σ c)) (τ.cover.face (M.σ c, G (M.σ c))) := by
      rw [shiftFace_face, shift_apply]
      show τ.cover.face (M.σ c, 0) = _
      simp
    rw [hQdef, e, hsh, det_neg_right, CMap.cornerFace, hb, hP'def]
    ring
  rw [S.crossingN_eq_radSum hQ, τ.curveCls_eq_radSum S hG]
  unfold VFCurve.radSum
  have e : ∀ i, Q (S.outC i) - Q (S.inC i) =
      (b (M.cornerFace (S.outC i)) - b (M.cornerFace (S.inC i))) +
        det Y (-G (M.σ (S.outC i)) - -G (M.σ (S.inC i))) := by
    intro i
    rw [hQ', hQ', det_sub_right, det_neg_right, det_neg_right]
    ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, det_sum_right]
  have h0 := S.radSum_vert_face (fun _ => (0 : ℤ)) b
  unfold VFCurve.radSum at h0
  simp only [zero_add] at h0
  rw [h0, zero_add]
lemma walk {A : Finset D} (hA : M.IsFamily A) {P : D → ℤ}
    (hP : ∀ x, P (M.σ x) = P x + M.flow A x) {d : D} (hd : d ∈ A) :
    P (M.famNext A d) = P (M.σ (M.α d)) := by
  have hd'A : M.famNext A d ∈ A := hA.famNext_mem hd
  have hvu : M.vert (M.σ (M.α d)) = M.head d := by rw [M.vert_σ]; rfl
  have hvd' : M.vert (M.famNext A d) = M.head d := hA.vert_famNext hd
  have hex : ∃ k : ℕ, (M.σ ^ k) (M.σ (M.α d)) = M.famNext A d :=
    ((M.vert_eq_iff _ _).1 (hvu.trans hvd'.symm)).exists_nat_pow_eq
  have hK := Nat.find_spec hex
  have hz : ∀ j ∈ Finset.range (Nat.find hex), M.flow A ((M.σ ^ j) (M.σ (M.α d))) = 0 := by
    intro j hj
    have hjK : j < Nat.find hex := Finset.mem_range.1 hj
    have hvx : M.vert ((M.σ ^ j) (M.σ (M.α d))) = M.head d := (vert_pow j _).trans hvu
    have h1 : (M.σ ^ j) (M.σ (M.α d)) ∉ A := by
      intro hxA
      exact Nat.find_min hex hjK (hA.out_unique hxA hd'A (hvx.trans hvd'.symm))
    have h2 : M.α ((M.σ ^ j) (M.σ (M.α d))) ∉ A := by
      intro hxA
      have e1 : M.α ((M.σ ^ j) (M.σ (M.α d))) = d := by
        refine hA.in_unique hxA hd ?_
        show M.vert (M.α (M.α ((M.σ ^ j) (M.σ (M.α d))))) = M.head d
        rw [M.α_α']
        exact hvx
      have hxd : (M.σ ^ j) (M.σ (M.α d)) = M.α d := by
        have := congrArg M.α e1
        rwa [M.α_α'] at this
      have hper : (M.σ ^ (j + 1)) (M.σ (M.α d)) = M.σ (M.α d) := by
        rw [pow_succ', Perm.mul_apply, hxd]
      apply Nat.find_min hex (m := Nat.find hex - (j + 1)) (by omega)
      have hsplit : (M.σ ^ Nat.find hex) (M.σ (M.α d)) =
          (M.σ ^ (Nat.find hex - (j + 1))) (M.σ (M.α d)) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show j + 1 ≤ Nat.find hex by omega)]
        rw [pow_add, Perm.mul_apply, hper]
      exact hsplit.symm.trans hK
    simp [flow, h1, h2]
  rw [← hK, potential_pow hP, Finset.sum_eq_zero hz, add_zero]
end FamHeight
open FamHeight
theorem cls_cyc_primitive_aux (hτ : τ.IsGood) {C : Finset D} (hC : M.IsCyc C) :
    τ.cls C = 0 ∨ Lattice.Primitive (τ.cls C) := by
  by_cases h0 : τ.cls C = 0
  · exact Or.inl h0
  right
  obtain ⟨m, hm, -, p, hp, hXp⟩ := Lattice.exists_primitive h0
  have hA := hC.isFamily
  obtain ⟨h, hσ, hsh⟩ := exists_height hτ C hA.famBalanced_aux
  have hdetX : ∀ z, det (τ.cls C) z = m * det p z := by
    intro z
    rw [hXp]
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  obtain ⟨P, hP⟩ : ∃ P : D → ℤ, ∀ d, P d = h (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  have hPσ : ∀ x, P (M.σ x) = P x + M.flow C x := by
    intro x; rw [hP, hP]; exact hgt_σ hσ x
  have hPφ : ∀ d, P d = P (M.σ (M.α d)) + det (τ.cls C) (τ.ω d) := by
    intro d; rw [hP, hP]; exact hgt_φ hsh d
  have hface : ∀ d z, h (τ.cover.face (d, z)) = P d + det (τ.cls C) z := by
    intro d z; rw [hP]; exact hgt_face hsh d z
  have hstep : ∀ d ∈ C, m ∣ P (M.σ d) - P (M.σ (M.famNext C d)) := by
    intro d hd
    have hd' := hA.famNext_mem hd
    have e1 := hPσ d
    have e2 := hPσ (M.famNext C d)
    have e3 := hPφ d
    have e4 := walk hA hPσ hd
    have f1 : M.flow C d = 1 := by simp [flow, hd, hA.α_not_mem d hd]
    have f2 : M.flow C (M.famNext C d) = 1 := by simp [flow, hd', hA.α_not_mem _ hd']
    rw [f1] at e1
    rw [f2] at e2
    exact ⟨det p (τ.ω d), by linarith [hdetX (τ.ω d)]⟩
  obtain ⟨d₀, hd₀⟩ := hC.nonempty
  have hmod : ∀ e ∈ C, m ∣ P (M.σ e) - P (M.σ d₀) := by
    intro e he
    obtain ⟨k, rfl⟩ := hC.exists_iterate hd₀ he
    clear he
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := hstep _ (hA.famNext_iterate_mem hd₀ k)
      have e : P (M.σ (M.famNext C ((M.famNext C)^[k] d₀))) - P (M.σ d₀) =
          (P (M.σ ((M.famNext C)^[k] d₀)) - P (M.σ d₀)) -
            (P (M.σ ((M.famNext C)^[k] d₀)) - P (M.σ (M.famNext C ((M.famNext C)^[k] d₀)))) := by
        ring
      rw [e]
      exact dvd_sub ih this
  have hcorner : ∀ e ∈ C, ∀ z, m ∣ h (τ.cover.cornerFace (e, z)) - P (M.σ d₀) := by
    intro e he z
    have e1 : h (τ.cover.cornerFace (e, z)) = P (M.σ e) + m * det p z := by
      rw [← hdetX, ← hface]
      rfl
    rw [e1, show P (M.σ e) + m * det p z - P (M.σ d₀) =
      (P (M.σ e) - P (M.σ d₀)) + m * det p z by ring]
    exact dvd_add (hmod e he) (Dvd.intro _ rfl)
  generalize P (M.σ d₀) = c₀ at hcorner
  obtain ⟨h', hh'⟩ : ∃ h' : τ.cover.Face → ℤ, ∀ F, h' F = (h F - c₀) / m := ⟨_, fun _ => rfl⟩
  have hsh' : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), h' (τ.shiftFace w F) = h' F + det p w := by
    intro F w
    rw [hh', hh', hsh, hdetX, show h F + m * det p w - c₀ = (h F - c₀) + det p w * m by ring,
      Int.add_mul_ediv_right _ _ hm.ne']
  have hσ' : ∀ q : D × ℤ × ℤ, h' (τ.cover.cornerFace (M.σ q.1, q.2)) =
      h' (τ.cover.cornerFace q) + M.flow C (M.σ q.1) := by
    rintro ⟨d, z⟩
    have e0 := hσ (d, z)
    rw [hh', hh']
    dsimp only at e0 ⊢
    by_cases h1 : M.σ d ∈ C
    · have h2 : M.α (M.σ d) ∉ C := hA.α_not_mem _ h1
      have hf : M.flow C (M.σ d) = 1 := by simp [flow, h1, h2]
      rw [hf] at e0 ⊢
      have := ediv_step hm (hcorner _ h1 z) (s := h (τ.cover.cornerFace (d, z)) - c₀)
        (by rw [e0]; ring)
      linarith
    · by_cases h3 : M.α (M.σ d) ∈ C
      · have hf : M.flow C (M.σ d) = -1 := by simp [flow, h1, h3]
        rw [hf] at e0 ⊢
        have hc := hcorner _ h3 (z - τ.ω (M.α (M.σ d)))
        rw [← cornerFace_α] at hc
        have := ediv_step hm hc (s := h (τ.cover.cornerFace (M.σ d, z)) - c₀)
          (by rw [e0]; ring)
        linarith
      · have hf : M.flow C (M.σ d) = 0 := by simp [flow, h1, h3]
        rw [hf] at e0 ⊢
        rw [e0, add_zero, add_zero]
  obtain ⟨E, hE⟩ := Lattice.exists_det_eq_one hp
  have hE' : det p E = 1 := hE
  have hE0 : E ≠ 0 := by
    rintro rfl
    simp [det] at hE'
  obtain ⟨n, S, hS⟩ := hτ.2.1 E hE0
  have e1 := hτ.1 n S C hA.famBalanced_aux
  have e2 := crossingN_of_height h' hσ' hsh' S
  rw [S.crossing_eq_crossingN, e2, hS, hdetX, hE'] at e1
  have hm1 : m = 1 := by linarith
  rw [hXp, hm1, one_smul]
  exact hp
theorem det_cls_eq_zero_of_disjoint_aux (hτ : τ.IsGood) {C C' : Finset D} (hC : M.IsFamily C)
    (hC' : M.IsFamily C') (hdisj : ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d') :
    det (τ.cls C) (τ.cls C') = 0 := by
  obtain ⟨h, hσ, hsh⟩ := exists_height hτ C' hC'.famBalanced_aux
  obtain ⟨G, hGdef⟩ : ∃ G : D → ℤ, ∀ d, G d = h (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  have hGσ : ∀ x, G (M.σ x) = G x + M.flow C' x := by
    intro x; rw [hGdef, hGdef]; exact hgt_σ hσ x
  have hGφ : ∀ d, G d = G (M.σ (M.α d)) + det (τ.cls C') (τ.ω d) := by
    intro d; rw [hGdef, hGdef]; exact hgt_φ hsh d
  have hoff : ∀ x, (∀ e ∈ C', M.vert e ≠ M.vert x) → M.flow C' x = 0 := by
    intro x hx
    have h1 : x ∉ C' := fun hxC => hx x hxC rfl
    have h2 : M.α x ∉ C' := by
      intro hxC
      obtain ⟨e, he, hev⟩ := (hC'.exists_head_iff (M.vert x)).1
        ⟨M.α x, hxC, by show M.vert (M.α (M.α x)) = M.vert x; rw [M.α_α']⟩
      exact hx e he hev
    simp [flow, h1, h2]
  let a : M.Vertex → ℤ := fun v => G (Quotient.out v)
  have ha : ∀ x, (∀ e ∈ C', M.vert e ≠ M.vert x) → G x = a (M.vert x) := by
    intro x hx
    have hsc : M.σ.SameCycle (Quotient.out (M.vert x)) x :=
      (M.vert_eq_iff _ _).1 (Quotient.out_eq (M.vert x))
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    show G x = G (Quotient.out (M.vert x))
    have hv0 : M.vert (Quotient.out (M.vert x)) = M.vert x := Quotient.out_eq (M.vert x)
    have hz : ∀ j ∈ Finset.range k, M.flow C' ((M.σ ^ j) (Quotient.out (M.vert x))) = 0 := by
      intro j _
      apply hoff
      rw [vert_pow, hv0]
      exact hx
    have := potential_pow hGσ k (Quotient.out (M.vert x))
    rw [hk, Finset.sum_eq_zero hz, add_zero] at this
    exact this
  have hdet : ∀ d ∈ C, det (τ.cls C') (τ.ω d) = a (M.vert d) - a (M.head d) := by
    intro d hd
    have hv1 : ∀ e ∈ C', M.vert e ≠ M.vert d := fun e he h => hdisj d hd e he h.symm
    have hv2 : ∀ e ∈ C', M.vert e ≠ M.vert (M.σ (M.α d)) := by
      intro e he h
      rw [M.vert_σ] at h
      exact hdisj _ (hC.famNext_mem hd) e he ((hC.vert_famNext hd).trans h.symm)
    have e1 := ha d hv1
    have e2 := ha _ hv2
    rw [M.vert_σ] at e2
    have e3 := hGφ d
    have : M.head d = M.vert (M.α d) := rfl
    rw [this]
    linarith
  have hsum : ∑ d ∈ C, a (M.vert d) = ∑ d ∈ C, a (M.head d) := by
    rw [← Finset.sum_fiberwise' C M.vert a, ← Finset.sum_fiberwise' C M.head a]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, Finset.sum_const, hC.in_eq_out v]
  have hX : det (τ.cls C') (τ.cls C) = 0 := by
    show det (τ.cls C') (∑ d ∈ C, τ.ω d) = 0
    rw [det_sum_right, Finset.sum_congr rfl hdet, Finset.sum_sub_distrib, hsum, sub_self]
  have e : det (τ.cls C) (τ.cls C') = - det (τ.cls C') (τ.cls C) := by
    unfold det; ring
  rw [e, hX, neg_zero]
theorem det_cls_curveCls_le_aux (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) : det (τ.cls A) (τ.curveCls S) ≤ n + 1 := by
  rw [← hτ.1 n S A hA.famBalanced_aux]
  unfold VFCurve.crossing
  have hi : ∀ i, ∑ d ∈ S.sector i, M.flow A d ≤ 1 := by
    intro i
    have hv : ∀ d ∈ S.sector i, M.vert d = M.vert (S.inC i) := by
      intro d hd
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
      exact vert_pow _ _
    calc ∑ d ∈ S.sector i, M.flow A d
        ≤ ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) := by
          apply Finset.sum_le_sum
          intro d _
          unfold flow
          split_ifs <;> norm_num
      _ = (((S.sector i).filter (· ∈ A)).card : ℤ) := by rw [Finset.sum_boole]
      _ ≤ ((A.filter fun d => M.vert d = M.vert (S.inC i)).card : ℤ) := by
          exact_mod_cast Finset.card_le_card fun d hd => by
            rw [Finset.mem_filter] at hd ⊢
            exact ⟨hd.2, hv d hd.1⟩
      _ ≤ 1 := by exact_mod_cast hA.out_le _
  calc ∑ i, ∑ d ∈ S.sector i, M.flow A d ≤ ∑ _i : Fin (n + 1), (1 : ℤ) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = n + 1 := by simp
end TorusCoords
end CMap
end GNW
end

-- === MOD 46: GNW.TorusFamilySpans ===
section
open Equiv Function
namespace GNW
namespace CMap
namespace FamSpans
lemma list_sum_map_flatMap {α β γ : Type*} [AddCommMonoid γ] (l : List α) (g : α → List β)
    (f : β → γ) : ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]
lemma list_sum_map_range {γ : Type*} [AddCommMonoid γ] (k : ℕ) (f : ℕ → γ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp
lemma telescope_mset {ι β : Type*} (P : ι → ℕ → β) (k : ι → ℕ) (l : List ι) :
    (((l.flatMap fun i => (List.range (k i)).map fun j => P i (j + 1)) : List β) : Multiset β) +
        ((l.map fun i => P i 0 : List β) : Multiset β) =
      (((l.flatMap fun i => (List.range (k i)).map fun j => P i j) : List β) : Multiset β) +
        ((l.map fun i => P i (k i) : List β) : Multiset β) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e : ((List.range (k i + 1)).map fun j => P i j) =
        P i 0 :: (List.range (k i)).map fun j => P i (j + 1) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have e' : ((List.range (k i + 1)).map fun j => P i j) =
        (List.range (k i)).map (fun j => P i j) ++ [P i (k i)] := by
      rw [List.range_succ, List.map_append]
      rfl
    have key : ((((List.range (k i)).map fun j => P i (j + 1)) : List β) : Multiset β) + {P i 0} =
        ((((List.range (k i)).map fun j => P i j) : List β) : Multiset β) + {P i (k i)} := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_coe, ← e, e', ← Multiset.coe_add,
        Multiset.coe_singleton]
    simp only [List.flatMap_cons, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.singleton_add]
    rw [add_add_add_comm, key, ih, add_add_add_comm]
lemma telescope_perm {ι β : Type*} (P : ι → ℕ → β) (k : ι → ℕ) (l : List ι)
    (hc : (l.map fun i => P i (k i)).Perm (l.map fun i => P i 0)) :
    (l.flatMap fun i => (List.range (k i)).map fun j => P i (j + 1)).Perm
      (l.flatMap fun i => (List.range (k i)).map fun j => P i j) := by
  have h := telescope_mset P k l
  rw [Multiset.coe_eq_coe.2 hc] at h
  exact Multiset.coe_eq_coe.1 (add_right_cancel h)
lemma finRange_add_one_perm (n : ℕ) :
    ((List.finRange (n + 1)).map fun i : Fin (n + 1) => i + 1).Perm (List.finRange (n + 1)) := by
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map (add_left_injective 1))
    (List.nodup_finRange _)]
  intro a
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨a - 1, sub_add_cancel a 1⟩
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
lemma isFamily_empty : M.IsFamily (∅ : Finset D) :=
  ⟨fun _ => by simp, fun _ => by simp, fun _ hd => by simp at hd⟩
variable (M) in
public noncomputable def emptyArc (x : D) : M.Arc :=
  ⟨M.vIn ∅ (M.vert x), some x, M.vOut ∅ (M.head x)⟩
lemma emptyArc_isArc (x : D) : M.IsArc ∅ (emptyArc M x) := Or.inr ⟨x, rfl⟩
lemma emptyArc_src (x : D) : (emptyArc M x).src = Sum.inr (M.vert x) := by
  show M.vIn ∅ (M.vert x) = _
  exact vIn_of_not (by simp)
lemma emptyArc_tgt (x : D) : (emptyArc M x).tgt = Sum.inr (M.vert (M.φ x)) := by
  show M.vOut ∅ (M.head x) = _
  have h : M.vOut ∅ (M.head x) = Sum.inr (M.head x) := vOut_of_not (by simp)
  rw [h]
  simp [head]
lemma arcCls_emptyArc (ω : D → ℤ × ℤ) (x : D) : M.arcCls ω (emptyArc M x) = ω x := by
  unfold arcCls
  rw [emptyArc_src]
  simp [nodeVolt, labVolt, emptyArc]
variable {n : ℕ} (S : M.VFCurve n)
public def segHalf (i : Fin (n + 1)) (j : ℕ) : D := (M.φ ^ j) (M.σ (S.outC i))
lemma segHalf_succ (i : Fin (n + 1)) (j : ℕ) :
    segHalf S i (j + 1) = M.φ (segHalf S i j) := by
  simp only [segHalf, pow_succ', Perm.mul_apply]
public noncomputable def segArcs (i : Fin (n + 1)) : List M.Arc :=
  (List.range (S.segLen i)).map fun j => emptyArc M (segHalf S i j)
public noncomputable def arcs : List M.Arc := (List.finRange (n + 1)).flatMap (segArcs S)
lemma arcs_isArc : ∀ a ∈ arcs S, M.IsArc ∅ a := by
  intro a ha
  simp only [arcs, segArcs, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨i, -, j, -, rfl⟩ := ha
  exact emptyArc_isArc _
lemma map_src_arcs : (arcs S).map Arc.src =
    (List.finRange (n + 1)).flatMap fun i => (List.range (S.segLen i)).map fun j =>
      (Sum.inr (M.vert (segHalf S i j)) : M.Node) := by
  unfold arcs segArcs
  rw [List.map_flatMap]
  refine congrArg (fun f => List.flatMap f _) (funext fun i => ?_)
  rw [List.map_map]
  exact List.map_congr_left fun j _ => emptyArc_src _
lemma map_tgt_arcs : (arcs S).map Arc.tgt =
    (List.finRange (n + 1)).flatMap fun i => (List.range (S.segLen i)).map fun j =>
      (Sum.inr (M.vert (segHalf S i (j + 1))) : M.Node) := by
  unfold arcs segArcs
  rw [List.map_flatMap]
  refine congrArg (fun f => List.flatMap f _) (funext fun i => ?_)
  rw [List.map_map]
  exact List.map_congr_left fun j _ => by
    rw [segHalf_succ]
    exact emptyArc_tgt _
lemma arcs_perm : ((arcs S).map Arc.tgt).Perm ((arcs S).map Arc.src) := by
  have hcyc : ((List.finRange (n + 1)).map fun i =>
      (Sum.inr (M.vert (segHalf S i (S.segLen i))) : M.Node)).Perm
      ((List.finRange (n + 1)).map fun i => (Sum.inr (M.vert (segHalf S i 0)) : M.Node)) := by
    have e1 : ((List.finRange (n + 1)).map fun i =>
        (Sum.inr (M.vert (segHalf S i (S.segLen i))) : M.Node)) =
        ((List.finRange (n + 1)).map fun i : Fin (n + 1) => i + 1).map
          fun i => (Sum.inr (M.vert (S.inC i)) : M.Node) := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => by
        show (Sum.inr (M.vert (segHalf S i (S.segLen i))) : M.Node) =
          Sum.inr (M.vert (S.inC (i + 1)))
        rw [segHalf, S.pow_segLen i, M.vert_σ]
    have e2 : ((List.finRange (n + 1)).map fun i =>
        (Sum.inr (M.vert (segHalf S i 0)) : M.Node)) =
        (List.finRange (n + 1)).map fun i => (Sum.inr (M.vert (S.inC i)) : M.Node) :=
      List.map_congr_left fun i _ => by
        rw [segHalf, pow_zero, Perm.one_apply, M.vert_σ, (M.vert_eq_iff _ _).2 (S.same_vertex i)]
    rw [e1, e2]
    exact (finRange_add_one_perm n).map _
  rw [map_tgt_arcs, map_src_arcs]
  exact telescope_perm (fun i j => (Sum.inr (M.vert (segHalf S i j)) : M.Node)) S.segLen _ hcyc
lemma walkCls_arcs (τ : M.TorusCoords) : M.walkCls τ.ω (arcs S) = τ.curveCls S := by
  unfold walkCls arcs TorusCoords.curveCls
  rw [list_sum_map_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ((segArcs S i).map (M.arcCls τ.ω)).sum = τ.segDisp S i
  unfold segArcs TorusCoords.segDisp
  rw [List.map_map, ← list_sum_map_range]
  congr 1
  exact List.map_congr_left fun j _ => arcCls_emptyArc _ _
end FamSpans
namespace TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
theorem curveCls_mem_closure_famW {n : ℕ} (S : M.VFCurve n) :
    τ.curveCls S ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)) := by
  rw [← FamSpans.walkCls_arcs S τ]
  obtain ⟨Ws, hWs, hperm⟩ :=
    CMap.exists_simpleDecomp (FamSpans.arcs_isArc S) (FamSpans.arcs_perm S)
  rw [← walkCls_perm τ.ω hperm, walkCls_flatten]
  apply AddSubgroup.list_sum_mem
  intro y hy
  obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hy
  have hfam := (hWs W hW).rewire_isFamily FamSpans.isFamily_empty
  have hsum := (hWs W hW).rewire_sum τ.ω τ.ω_α FamSpans.isFamily_empty
  rw [Finset.sum_empty, zero_sub] at hsum
  have h : M.walkCls τ.ω W = -τ.cls (M.rewire ∅ W) := by
    unfold TorusCoords.cls
    rw [hsum, neg_neg]
  rw [h]
  exact neg_mem (hfam.cls_mem_closure_famW τ)
theorem famW_spans_aux (hτ : τ.IsGood) : Lattice.Spans (famW τ) := by
  by_contra hns
  have h0 : ∀ X ∈ (τ.famW : Set (ℤ × ℤ)), ∀ Y ∈ (τ.famW : Set (ℤ × ℤ)), GNW.det X Y = 0 := by
    intro X hX Y hY
    by_contra hne
    exact hns ⟨X, hX, Y, hY, hne⟩
  have h1 : ∀ Y ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)),
      ∀ X ∈ (τ.famW : Set (ℤ × ℤ)), GNW.det X Y = 0 := by
    intro Y hY
    induction hY using AddSubgroup.closure_induction with
    | mem y hy => exact fun X hX => h0 X hX y hy
    | zero => exact fun X _ => GNW.det_zero_right X
    | add y z _ _ hy hz =>
      exact fun X hX => by rw [GNW.det_add_right, hy X hX, hz X hX, add_zero]
    | neg y _ hy => exact fun X hX => by rw [GNW.det_neg_right, hy X hX, neg_zero]
  have h2 : ∀ X ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)),
      ∀ Y ∈ AddSubgroup.closure (τ.famW : Set (ℤ × ℤ)), GNW.det X Y = 0 := by
    intro X hX
    induction hX using AddSubgroup.closure_induction with
    | mem x hx => exact fun Y hY => h1 Y hY x hx
    | zero => exact fun Y _ => GNW.det_zero_left Y
    | add x z _ _ hx hz =>
      exact fun Y hY => by rw [GNW.det_add_left, hx Y hY, hz Y hY, add_zero]
    | neg x _ hx => exact fun Y hY => by rw [GNW.det_neg_left, hx Y hY, neg_zero]
  obtain ⟨n₁, S₁, h₁⟩ := hτ.2.1 (1, 0) (by simp)
  obtain ⟨n₂, S₂, h₂⟩ := hτ.2.1 (0, 1) (by simp)
  have h := h2 _ (curveCls_mem_closure_famW S₁) _ (curveCls_mem_closure_famW S₂)
  rw [h₁, h₂] at h
  simp [GNW.det] at h
end TorusCoords
end CMap
end GNW
end

-- === MOD 47: GNW.TorusFamily ===
section
open Equiv Function
namespace GNW
lemma lattice_det_eq (x y : ℤ × ℤ) : Lattice.det x y = det x y := rfl
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
variable {M : CMap D}
theorem IsFamily.mem_famCycles {A C : Finset D} (hA : M.IsFamily A) (hC : C ∈ M.famCycles A) :
    M.IsCyc C ∧ C ⊆ A :=
  hA.mem_famCycles_aux hC
theorem IsFamily.famCycles_disjoint {A C C' : Finset D} (hA : M.IsFamily A)
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') : Disjoint C C' :=
  hA.famCycles_disjoint_aux hC hC' hne
theorem IsFamily.famCycles_vertex_disjoint {A C C' : Finset D} (hA : M.IsFamily A)
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') :
    ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d' :=
  hA.famCycles_vertex_disjoint_aux hC hC' hne
theorem IsFamily.sup_famCycles {A : Finset D} (hA : M.IsFamily A) :
    (M.famCycles A).sup id = A :=
  hA.sup_famCycles_aux
theorem IsFamily.sup_subset {A : Finset D} (hA : M.IsFamily A) (s : Finset (Finset D))
    (hs : s ⊆ M.famCycles A) : M.IsFamily (s.sup id) :=
  hA.sup_subset_aux s hs
theorem IsFamily.reverse {A : Finset D} (hA : M.IsFamily A) : M.IsFamily (A.image M.α) :=
  hA.famImageα_aux
theorem IsFamily.balanced {A : Finset D} (hA : M.IsFamily A) : M.Balanced A :=
  hA.famBalanced_aux
namespace TorusCoords
variable {τ : M.TorusCoords}
theorem cls_eq_sum_famCycles {A : Finset D} (hA : M.IsFamily A) :
    τ.cls A = ∑ C ∈ M.famCycles A, τ.cls C :=
  cls_eq_sum_famCycles_aux hA
theorem cls_reverse {A : Finset D} (hA : M.IsFamily A) : τ.cls (A.image M.α) = - τ.cls A :=
  cls_famImageα_aux A
theorem cls_cyc_primitive (hτ : τ.IsGood) {C : Finset D} (hC : M.IsCyc C) :
    τ.cls C = 0 ∨ Lattice.Primitive (τ.cls C) :=
  cls_cyc_primitive_aux hτ hC
theorem det_cls_eq_zero_of_disjoint (hτ : τ.IsGood) {C C' : Finset D} (hC : M.IsFamily C)
    (hC' : M.IsFamily C') (hdisj : ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d') :
    det (τ.cls C) (τ.cls C') = 0 :=
  det_cls_eq_zero_of_disjoint_aux hτ hC hC' hdisj
theorem det_cls_curveCls_le (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) : det (τ.cls A) (τ.curveCls S) ≤ n + 1 :=
  det_cls_curveCls_le_aux hτ hA S
theorem mem_famW {X : ℤ × ℤ} : X ∈ famW τ ↔ ∃ A, IsParFamily τ A ∧ τ.cls A = X :=
  mem_famW_aux
theorem zero_mem_famW : (0 : ℤ × ℤ) ∈ famW τ := by
  rw [mem_famW]
  refine ⟨∅, ⟨⟨fun v => by simp, fun v => by simp, fun d hd => by simp at hd⟩, ?_⟩, ?_⟩
  · intro C hC
    simp [famCycles] at hC
  · simp [cls]
theorem famW_negClosed : Lattice.NegClosed (famW τ) := by
  intro X hX
  obtain ⟨A, ⟨hA, hpar⟩, rfl⟩ := mem_famW.1 hX
  refine mem_famW.2 ⟨A.image M.α, ⟨hA.reverse, ?_⟩, cls_reverse hA⟩
  intro C hC C' hC'
  rw [hA.famCycles_reverse, Finset.mem_image] at hC hC'
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨C₀', hC₀', rfl⟩ := hC'
  rw [cls_famImageα_aux, cls_famImageα_aux, hpar C₀ hC₀ C₀' hC₀']
theorem famW_spans (hτ : τ.IsGood) (hM : M.IsTorus) : Lattice.Spans (famW τ) :=
  famW_spans_aux hτ
theorem famW_realize (hτ : τ.IsGood) {X a : ℤ × ℤ} {k : ℤ} (hX : X ∈ famW τ) (hk : 0 < k)
    (ha : Lattice.Primitive a) (hXa : X = k • a) :
    ∃ A, IsParFamily τ A ∧ τ.cls A = X ∧ ((M.famCycles A).card : ℤ) = k ∧
      ∀ C ∈ M.famCycles A, τ.cls C = a := by
  obtain ⟨A, ⟨hA, hsame⟩, rfl⟩ := mem_famW.1 hX
  have ha0 : a ≠ 0 := ha.ne_zero
  have hX0 : τ.cls A ≠ 0 := by
    intro h0
    rw [h0] at hXa
    exact hk.ne' (Lattice.eq_zero_of_smul_eq_zero ha0 hXa.symm)
  have hne : (M.famCycles A).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hX0 (by rw [cls_eq_sum_famCycles hA, h, Finset.sum_empty])
  obtain ⟨C₀, hC₀⟩ := hne
  set c := τ.cls C₀ with hcdef
  have hsum : τ.cls A = ((M.famCycles A).card : ℤ) • c := by
    rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl (fun C hC => hsame C hC C₀ hC₀),
      Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hX0
    rw [hsum, h0, smul_zero]
  have hcp : Lattice.Primitive c :=
    (cls_cyc_primitive hτ (hA.mem_famCycles hC₀).1).resolve_left hc0
  have hg1 := Lattice.gcd_smul_primitive (Nat.cast_nonneg (M.famCycles A).card) hcp
  have hg2 := Lattice.gcd_smul_primitive hk.le ha
  rw [← hsum, hXa, hg2] at hg1
  have hkk : k • c = k • a := by rw [← hXa, hsum, hg1]
  have hca : c = a := by
    have h1 := congrArg Prod.fst hkk
    have h2 := congrArg Prod.snd hkk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    exact Prod.ext (mul_left_cancel₀ hk.ne' h1) (mul_left_cancel₀ hk.ne' h2)
  exact ⟨A, ⟨hA, hsame⟩, rfl, hg1.symm, fun C hC => (hsame C hC C₀ hC₀).trans hca⟩
private lemma det_sum_left' {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (Y : ℤ × ℤ) :
    det (∑ i ∈ s, f i) Y = ∑ i ∈ s, det (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_left, ih]
private lemma exists_cycle_dir (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) :
    ∃ p : ℤ × ℤ, ∀ C ∈ M.famCycles A, τ.cls C = 0 ∨ τ.cls C = p ∨ τ.cls C = -p := by
  by_cases h : ∃ C₀ ∈ M.famCycles A, τ.cls C₀ ≠ 0
  · obtain ⟨C₀, hC₀, hne⟩ := h
    have hp : Lattice.Primitive (τ.cls C₀) :=
      (cls_cyc_primitive hτ (hA.mem_famCycles hC₀).1).resolve_left hne
    refine ⟨τ.cls C₀, fun C hC => ?_⟩
    by_cases hCC : C = C₀
    · subst hCC
      exact Or.inr (Or.inl rfl)
    rcases cls_cyc_primitive hτ (hA.mem_famCycles hC).1 with h0 | hCp
    · exact Or.inl h0
    have hdet : Lattice.det (τ.cls C) (τ.cls C₀) = 0 :=
      det_cls_eq_zero_of_disjoint hτ (hA.mem_famCycles hC).1.isFamily
        (hA.mem_famCycles hC₀).1.isFamily (hA.famCycles_vertex_disjoint hC hC₀ hCC)
    obtain ⟨t, ht⟩ := Lattice.eq_smul_of_det_eq_zero hp hdet
    have ht1 : Int.natAbs t = 1 := by
      have h1 := hCp
      rw [ht] at h1
      have hp' : Int.gcd (τ.cls C₀).1 (τ.cls C₀).2 = 1 := hp
      unfold Lattice.Primitive at h1
      simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left, hp', mul_one]
        using h1
    rcases Int.natAbs_eq_iff.1 ht1 with h1 | h1
    · right; left
      rw [ht, h1]
      simp
    · right; right
      rw [ht, h1]
      simp
  · push_neg at h
    exact ⟨0, fun C hC => Or.inl (h C hC)⟩
private lemma exists_posPart (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (Y : ℤ × ℤ) :
    ∃ B, IsParFamily τ B ∧ det (τ.cls A) Y ≤ det (τ.cls B) Y ∧
      (det (τ.cls A) Y = det (τ.cls B) Y → 0 < det (τ.cls A) Y → τ.cls A = τ.cls B) := by
  obtain ⟨p, hp⟩ := exists_cycle_dir hτ hA
  have hs : (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y) ⊆ M.famCycles A :=
    Finset.filter_subset _ _
  have key : ∀ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y),
      (τ.cls C = p ∧ 0 < det p Y) ∨ (τ.cls C = -p ∧ det p Y < 0) := by
    intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 hC
    rcases hp C hC1 with h0 | h0 | h0
    · rw [h0, det_zero_left] at hC2
      exact absurd hC2 (lt_irrefl 0)
    · left
      rw [h0] at hC2
      exact ⟨h0, hC2⟩
    · right
      rw [h0, det_neg_left] at hC2
      exact ⟨h0, by linarith⟩
  have hsplit : det (τ.cls A) Y =
      ∑ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y), det (τ.cls C) Y +
      ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y := by
    rw [cls_eq_sum_famCycles hA, det_sum_left', Finset.sum_filter_add_sum_filter_not]
  have hB : det (τ.cls (((M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y)).sup id)) Y =
      ∑ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y), det (τ.cls C) Y := by
    rw [cls_sup_famCycles hA hs, det_sum_left']
  have hneg : ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y ≤ 0 :=
    Finset.sum_nonpos (fun C hC => not_lt.1 (Finset.mem_filter.1 hC).2)
  refine ⟨((M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y)).sup id,
    ⟨hA.sup_subset _ hs, ?_⟩, ?_, ?_⟩
  · rw [hA.famCycles_sup hs]
    intro C hC C' hC'
    rcases key C hC with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key C' hC' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h1, h1']
    · linarith
    · linarith
    · rw [h1, h1']
  · rw [hsplit, hB]
    linarith
  · intro heq hpos
    rw [hB] at heq
    have hz : ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y = 0 := by
      linarith
    have hz' := (Finset.sum_eq_zero_iff_of_nonpos
      (fun C hC => not_lt.1 (Finset.mem_filter.1 hC).2)).1 hz
    have hpY : det p Y ≠ 0 := by
      intro hpY
      have : det (τ.cls A) Y = 0 := by
        rw [cls_eq_sum_famCycles hA, det_sum_left']
        refine Finset.sum_eq_zero fun C hC => ?_
        rcases hp C hC with h0 | h0 | h0
        · rw [h0, det_zero_left]
        · rw [h0, hpY]
        · rw [h0, det_neg_left, hpY, neg_zero]
      linarith
    have hzero : ∀ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), τ.cls C = 0 := by
      intro C hC
      have hd := hz' C hC
      rcases hp C (Finset.mem_filter.1 hC).1 with h0 | h0 | h0
      · exact h0
      · rw [h0] at hd
        exact absurd hd hpY
      · rw [h0, det_neg_left, neg_eq_zero] at hd
        exact absurd hd hpY
    rw [cls_sup_famCycles hA hs, cls_eq_sum_famCycles hA,
      ← Finset.sum_filter_add_sum_filter_not (M.famCycles A) (fun C => 0 < det (τ.cls C) Y),
      Finset.sum_eq_zero hzero, add_zero]
theorem det_cls_le_sMax (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (Y : ℤ × ℤ) :
    det (τ.cls A) Y ≤ Lattice.sMax (famW τ) Y := by
  obtain ⟨B, hB, hle, -⟩ := exists_posPart hτ hA Y
  exact le_trans hle (Lattice.le_sMax (mem_famW.2 ⟨B, hB, rfl⟩) Y)
theorem cls_mem_famW_of_eq_sMax (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {Y : ℤ × ℤ} (hpos : 0 < Lattice.sMax (famW τ) Y)
    (h : det (τ.cls A) Y = Lattice.sMax (famW τ) Y) : τ.cls A ∈ famW τ := by
  obtain ⟨B, hB, hle, heq⟩ := exists_posPart hτ hA Y
  have hBW : τ.cls B ∈ famW τ := mem_famW.2 ⟨B, hB, rfl⟩
  have h2 : det (τ.cls B) Y ≤ Lattice.sMax (famW τ) Y := Lattice.le_sMax hBW Y
  rw [heq (by linarith) (by linarith)]
  exact hBW
end TorusCoords
end CMap
end GNW
end

-- === MOD 48: GNW.EmbeddingArc ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} (M : CMap D)
public structure VFArc (bL bR : M.Face) (m : ℕ) where
  inC : Fin (m + 1) → D
  outC : Fin (m + 1) → D
  same_vertex : ∀ i, M.σ.SameCycle (inC i) (outC i)
  ne : ∀ i, inC i ≠ outC i
  start : M.cornerFace (inC 0) = bL
  stop : M.cornerFace (outC (Fin.last m)) = bR
  same_face : ∀ i : Fin m, M.cornerFace (outC i.castSucc) = M.cornerFace (inC i.succ)
namespace VFArc
variable {M} {bL bR : M.Face} {m : ℕ} (A : M.VFArc bL bR m)
public def vertex (i : Fin (m + 1)) : M.Vertex := M.vert (A.inC i)
public def innerFace (i : Fin m) : M.Face := M.cornerFace (A.outC i.castSucc)
public def IsSimple : Prop :=
  Injective A.vertex ∧ Injective A.innerFace ∧ (∀ i, A.innerFace i ≠ bL ∧ A.innerFace i ≠ bR) ∧
    bL ≠ bR
public def pairs : List (D × D) := (List.finRange (m + 1)).map fun i => (A.inC i, A.outC i)
public def cut [DecidableEq D] : CMap D := M.splitCorners A.pairs
end VFArc
end GNW.CMap
end

-- === MOD 49: GNW.EmbeddingCut ===
section
open Equiv Function Equiv.Perm Fin.NatCast
namespace GNW
namespace CMap
variable {α : Type*}
section PermAux
lemma pow_apply_eq_of_agree (f g : Perm α) (z : α) (m : ℕ)
    (h : ∀ k < m, g ((f ^ k) z) = f ((f ^ k) z)) : (g ^ m) z = (f ^ m) z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply, ih (fun k hk => h k (by omega)), h m (by omega), pow_succ',
      mul_apply]
lemma sameCycle_pow_apply (f : Perm α) (z : α) (k : ℕ) : f.SameCycle z ((f ^ k) z) :=
  ⟨k, by simp [zpow_natCast]⟩
variable [Fintype α] [DecidableEq α]
lemma exists_first_hit (f : Perm α) (z a b : α) (h : ∃ m : ℕ, (f ^ m) z = a ∨ (f ^ m) z = b) :
    ∃ m : ℕ, ((f ^ m) z = a ∨ (f ^ m) z = b) ∧ ∀ k < m, (f ^ k) z ≠ a ∧ (f ^ k) z ≠ b := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun k hk => ?_⟩
  have := Nat.find_min h hk
  exact ⟨fun h' => this (Or.inl h'), fun h' => this (Or.inr h')⟩
lemma exists_first_hit_of_sameCycle {f : Perm α} {z b : α} (h : f.SameCycle z b) :
    ∃ m : ℕ, (f ^ m) z = b ∧ ∀ k < m, (f ^ k) z ≠ b := by
  classical
  have h' : ∃ m : ℕ, (f ^ m) z = b := sameCycle_iff_nat.1 h
  exact ⟨Nat.find h', Nat.find_spec h', fun k hk => Nat.find_min h' hk⟩
lemma exists_hit_after (f : Perm α) {a b : α} (h : f.SameCycle a b) :
    ∃ m : ℕ, (f ^ m) (f a) = b ∧ ∀ k < m, (f ^ k) (f a) ≠ a ∧ (f ^ k) (f a) ≠ b := by
  have h1 : f.SameCycle (f a) b := (SameCycle.refl f a).apply_left.trans h
  obtain ⟨m, hm, hmin⟩ := exists_first_hit_of_sameCycle h1
  refine ⟨m, hm, fun k hk => ⟨fun hka => ?_, hmin k hk⟩⟩
  have hk1 : (f ^ (k + 1)) a = a := by rw [pow_succ, mul_apply]; exact hka
  have hmk : 1 ≤ m - k := by omega
  have : (f ^ (m - k - 1)) (f a) = b := by
    rw [← hm]
    have e1 : (f ^ (m - k - 1)) (f a) = (f ^ (m - k)) a := by
      rw [← mul_apply (f ^ (m - k - 1)) f, ← pow_succ, Nat.sub_add_cancel hmk]
    have e2 : (f ^ (m - k)) ((f ^ (k + 1)) a) = (f ^ m) (f a) := by
      rw [← mul_apply (f ^ (m - k)) (f ^ (k + 1)) a, ← pow_add,
        show m - k + (k + 1) = m + 1 by omega, pow_succ, mul_apply]
    rw [e1, ← e2, hk1]
  exact hmin (m - k - 1) (by omega) this
theorem sameCycle_iff_first_hit {f g : Perm α} {a b z : α} (hz : f.SameCycle z a)
    (hagree : ∀ w, f.SameCycle z w → w ≠ a → w ≠ b → g w = f w)
    (hsep : ¬ g.SameCycle a b) :
    g.SameCycle z b ↔ ∃ m : ℕ, (f ^ m) z = b ∧ ∀ k < m, (f ^ k) z ≠ a := by
  classical
  constructor
  · intro hzb
    obtain ⟨m, hm, hmin⟩ := exists_first_hit f z a b
      (let ⟨m, hm⟩ := sameCycle_iff_nat.1 hz; ⟨m, Or.inl hm⟩)
    rcases hm with hm | hm
    · exfalso
      have : (g ^ m) z = a := by
        rw [pow_apply_eq_of_agree f g z m (fun k hk =>
          hagree _ (sameCycle_pow_apply f z k) (hmin k hk).1 (hmin k hk).2), hm]
      exact hsep ((sameCycle_iff_nat.2 ⟨m, this⟩).symm.trans hzb)
    · exact ⟨m, hm, fun k hk => (hmin k hk).1⟩
  · rintro ⟨m, hm, hma⟩
    have hex : ∃ m : ℕ, (f ^ m) z = b := ⟨m, hm⟩
    have hle : Nat.find hex ≤ m := Nat.find_min' hex hm
    refine sameCycle_iff_nat.2 ⟨Nat.find hex, ?_⟩
    rw [pow_apply_eq_of_agree f g z _ (fun k hk => hagree _ (sameCycle_pow_apply f z k)
      (hma k (by omega)) (Nat.find_min hex hk)), Nat.find_spec hex]
theorem sameCycle_iff_of_agree {f g : Perm α} {z : α}
    (hagree : ∀ w, f.SameCycle z w → g w = f w) (w : α) :
    g.SameCycle z w ↔ f.SameCycle z w := by
  have key : ∀ m : ℕ, (g ^ m) z = (f ^ m) z := fun m =>
    pow_apply_eq_of_agree f g z m (fun k _ => hagree _ (sameCycle_pow_apply f z k))
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  simp only [key]
lemma sameCycle_mul_swap_or {f : Perm α} {x y z : α} (hne : x ≠ y) (hxy : f.SameCycle x y)
    (hz : f.SameCycle z x) :
    (f * swap x y).SameCycle z x ∨ (f * swap x y).SameCycle z y := by
  have hsep := not_sameCycle_mul_swap_of_sameCycle hne hxy
  have e := sameCycle_mul_swap_iff_of_not (f := f * swap x y) hsep z x
  rw [mul_swap_mul_swap] at e
  rcases e.1 hz with h | ⟨h, -⟩
  · exact Or.inl h
  · exact h
end PermAux
section SwapProd
variable [DecidableEq α] {β : Type*}
lemma prod_map_swap_apply_of_forall_ne (l : List β) (a b : β → α) (z : α)
    (hz : ∀ p ∈ l, z ≠ a p ∧ z ≠ b p) : (l.map fun p => swap (a p) (b p)).prod z = z := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply]
    rw [ih (fun p hp => hz p (List.mem_cons_of_mem _ hp))]
    exact swap_apply_of_ne_of_ne (hz q List.mem_cons_self).1 (hz q List.mem_cons_self).2
lemma prod_map_swap_apply_left {l : List β} (hl : l.Nodup) {a b : β → α} (ha : Injective a)
    (hb : Injective b) (hab : ∀ p q, a p ≠ b q) {p : β} (hp : p ∈ l) :
    (l.map fun p => swap (a p) (b p)).prod (a p) = b p := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, mul_apply]
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [prod_map_swap_apply_of_forall_ne l a b (a p)]
      · exact swap_apply_left _ _
      · intro r hr
        refine ⟨fun h => ?_, hab p r⟩
        exact hl.1 (ha h ▸ hr)
    · rw [ih hl.2 hp']
      have hpq : p ≠ q := fun h => hl.1 (h ▸ hp')
      exact swap_apply_of_ne_of_ne (hab q p).symm (hb.ne hpq)
lemma prod_map_swap_apply_right {l : List β} (hl : l.Nodup) {a b : β → α} (ha : Injective a)
    (hb : Injective b) (hab : ∀ p q, a p ≠ b q) {p : β} (hp : p ∈ l) :
    (l.map fun p => swap (a p) (b p)).prod (b p) = a p := by
  have := prod_map_swap_apply_left hl hb ha (fun p q h => hab q p h.symm) hp
  simpa only [swap_comm] using this
lemma finRange_map_eq_range_map {γ : Type*} (n : ℕ) (g : Fin (n + 1) → γ) :
    (List.finRange (n + 1)).map g = (List.range (n + 1)).map fun j : ℕ => g (j : Fin (n + 1)) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  funext i
  simp
lemma range_succ_prod (f : Perm α) (s : ℕ → Perm α) (k : ℕ) :
    f * ((List.range (k + 1)).map s).prod = f * ((List.range k).map s).prod * s k := by
  rw [List.range_succ, List.map_append, List.prod_append]
  simp [mul_assoc]
end SwapProd
section Chain
variable [Fintype α] [DecidableEq α]
theorem numCycles_chain_split (f : Perm α) (C E : ℕ → α) (N : ℕ)
    (hne : ∀ j < N, C j ≠ E j) (hsame : ∀ j < N, f.SameCycle (C j) (E j))
    (hdist : ∀ i < N, ∀ j < N, i ≠ j → ¬ f.SameCycle (C i) (C j)) :
    numCycles (f * ((List.range N).map fun j => swap (C j) (E j)).prod) = numCycles f + N := by
  have key : ∀ k ≤ N,
      numCycles (f * ((List.range k).map fun j => swap (C j) (E j)).prod) = numCycles f + k ∧
      ∀ j, k ≤ j → j < N → ∀ w,
        (f * ((List.range k).map fun j => swap (C j) (E j)).prod).SameCycle (C j) w ↔
          f.SameCycle (C j) w := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      simp only [range_succ_prod]
      generalize f * ((List.range k).map fun j => swap (C j) (E j)).prod = g at ih1 ih2 ⊢
      have hk' : g.SameCycle (C k) (E k) := (ih2 k le_rfl (by omega) _).2 (hsame k (by omega))
      refine ⟨?_, ?_⟩
      · rw [numCycles_mul_swap_of_sameCycle (hne k (by omega)) hk', ih1]
        omega
      · intro j hj1 hj2 w
        have a1 : ¬ g.SameCycle (C j) (C k) := by
          rw [ih2 j (by omega) hj2]
          exact hdist j hj2 k (by omega) (by omega)
        have a2 : ¬ g.SameCycle (C j) (E k) := by
          rw [ih2 j (by omega) hj2]
          intro h
          exact hdist j hj2 k (by omega) (by omega) (h.trans (hsame k (by omega)).symm)
        rw [sameCycle_mul_swap_iff_of_avoid a1 a2, ih2 j (by omega) hj2]
  exact (key N le_rfl).1
public def mergedU (f : Perm α) (a : α) (Y : ℕ → α) (k : ℕ) (z : α) : Prop :=
  f.SameCycle z a ∨ ∃ j < k, f.SameCycle z (Y j)
lemma mergedU_of_sameCycle {f : Perm α} {a : α} {Y : ℕ → α} {k : ℕ} {z w : α}
    (h : f.SameCycle z w) (hw : mergedU f a Y k w) : mergedU f a Y k z := by
  rcases hw with hw | ⟨j, hj, hw⟩
  · exact Or.inl (h.trans hw)
  · exact Or.inr ⟨j, hj, h.trans hw⟩
lemma mergedU_succ {f : Perm α} {a : α} {Y : ℕ → α} {k : ℕ} {z : α} :
    mergedU f a Y (k + 1) z ↔ mergedU f a Y k z ∨ f.SameCycle z (Y k) := by
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inl (Or.inr ⟨j, hj, h⟩)
      · exact Or.inr h
  · rintro ((h | ⟨j, hj, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨j, by omega, h⟩
    · exact Or.inr ⟨k, by omega, h⟩
theorem chain_merge_gen (f : Perm α) (a : α) (X Y : ℕ → α) (N : ℕ)
    (hX : ∀ k < N, mergedU f a Y k (X k))
    (hY : ∀ k < N, ¬ mergedU f a Y k (Y k)) :
    ∀ k ≤ N,
      (∀ z w, (f * ((List.range k).map fun j => swap (X j) (Y j)).prod).SameCycle z w ↔
        f.SameCycle z w ∨ (mergedU f a Y k z ∧ mergedU f a Y k w)) ∧
      numCycles (f * ((List.range k).map fun j => swap (X j) (Y j)).prod) + k =
        numCycles f := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun z w => ?_, by simp⟩
    simp only [List.range_zero, List.map_nil, List.prod_nil, mul_one, mergedU,
      Nat.not_lt_zero, false_and, exists_false, or_false]
    exact ⟨Or.inl, fun h => h.elim id fun h' => h'.1.trans h'.2.symm⟩
  | succ k ih =>
    obtain ⟨ihr, ihc⟩ := ih (by omega)
    simp only [range_succ_prod]
    generalize f * ((List.range k).map fun j => swap (X j) (Y j)).prod = g at ihr ihc ⊢
    have hxU : mergedU f a Y k (X k) := hX k (by omega)
    have hyU : ¬ mergedU f a Y k (Y k) := hY k (by omega)
    have hxy : ¬ f.SameCycle (X k) (Y k) := fun h => hyU (mergedU_of_sameCycle h.symm hxU)
    have hnot : ¬ g.SameCycle (X k) (Y k) := by
      rw [ihr]
      rintro (h | ⟨-, h⟩)
      exacts [hxy h, hyU h]
    have hkey : ∀ z, (g.SameCycle z (X k) ∨ g.SameCycle z (Y k)) ↔ mergedU f a Y (k + 1) z := by
      intro z
      rw [mergedU_succ, ihr, ihr]
      have h1 : f.SameCycle z (X k) → mergedU f a Y k z := fun h => mergedU_of_sameCycle h hxU
      tauto
    refine ⟨fun z w => ?_, ?_⟩
    · rw [sameCycle_mul_swap_iff_of_not hnot, hkey, hkey, ihr]
      have hz : mergedU f a Y k z → mergedU f a Y (k + 1) z := fun h => mergedU_succ.2 (Or.inl h)
      have hw : mergedU f a Y k w → mergedU f a Y (k + 1) w := fun h => mergedU_succ.2 (Or.inl h)
      tauto
    · have := numCycles_mul_swap_of_not_sameCycle hnot
      omega
theorem chain_merge (f : Perm α) (X Y : ℕ → α) (n : ℕ)
    (h0 : f.SameCycle (X 0) (Y n))
    (hstep : ∀ k < n, f.SameCycle (X (k + 1)) (Y k))
    (hdist : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ¬ f.SameCycle (Y i) (Y j)) :
    ∀ k ≤ n,
      (∀ z w, (f * ((List.range k).map fun j => swap (X j) (Y j)).prod).SameCycle z w ↔
        f.SameCycle z w ∨ (mergedU f (Y n) Y k z ∧ mergedU f (Y n) Y k w)) ∧
      numCycles (f * ((List.range k).map fun j => swap (X j) (Y j)).prod) + k =
        numCycles f := by
  apply chain_merge_gen
  · intro k hk
    cases k with
    | zero => exact Or.inl h0
    | succ k' => exact Or.inr ⟨k', by omega, hstep k' (by omega)⟩
  · intro k hk
    rintro (h | ⟨j, hj, h⟩)
    · exact hdist k (by omega) n le_rfl (by omega) h
    · exact hdist k (by omega) j (by omega) (by omega) h
theorem chain_merge_final (f : Perm α) (X Y : ℕ → α) (n : ℕ)
    (h0 : f.SameCycle (X 0) (Y n))
    (hstep : ∀ k < n, f.SameCycle (X (k + 1)) (Y k))
    (hne : X n ≠ Y n)
    (hdist : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ¬ f.SameCycle (Y i) (Y j)) :
    numCycles (f * ((List.range (n + 1)).map fun j => swap (X j) (Y j)).prod) + n =
        numCycles f + 1 ∧
      ¬ (f * ((List.range (n + 1)).map fun j => swap (X j) (Y j)).prod).SameCycle (X n) (Y n) := by
  obtain ⟨hr, hc⟩ := chain_merge f X Y n h0 hstep hdist n le_rfl
  have hxU : mergedU f (Y n) Y n (X n) := by
    cases n with
    | zero => exact Or.inl h0
    | succ n' => exact Or.inr ⟨n', by omega, hstep n' (by omega)⟩
  have hyU : mergedU f (Y n) Y n (Y n) := Or.inl (SameCycle.refl _ _)
  simp only [range_succ_prod]
  generalize f * ((List.range n).map fun j => swap (X j) (Y j)).prod = g at hr hc ⊢
  have hg : g.SameCycle (X n) (Y n) := (hr _ _).2 (Or.inr ⟨hxU, hyU⟩)
  refine ⟨?_, not_sameCycle_mul_swap_of_sameCycle hne hg⟩
  rw [numCycles_mul_swap_of_sameCycle hne hg]
  omega
end Chain
section Split
variable {D : Type*} [DecidableEq D] (M : CMap D)
lemma eq_of_σ_α_eq {M N : CMap D} (hσ : M.σ = N.σ) (hα : M.α = N.α) : M = N := by
  obtain ⟨σ₁, α₁, _, _⟩ := M
  obtain ⟨σ₂, α₂, _, _⟩ := N
  simp only at hσ hα
  subst hσ hα
  rfl
lemma swap_mul_α (x y : D) : swap x y * M.α = M.α * swap (M.α x) (M.α y) := by
  rw [swap_mul_eq_mul_swap]
  simp [Perm.inv_def, α_symm_apply]
lemma prod_swap_mul_α (cs : List (D × D)) :
    (cs.map fun p => swap p.1 p.2).prod * M.α =
      M.α * (cs.map fun p => swap (M.α p.1) (M.α p.2)).prod := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih, ← mul_assoc, swap_mul_α, mul_assoc]
theorem splitCorners_φ (cs : List (D × D)) :
    (M.splitCorners cs).φ = M.φ * (cs.map fun p => swap (M.α p.1) (M.α p.2)).prod := by
  show M.σ * (cs.map fun p => swap p.1 p.2).prod * M.α = M.σ * M.α * _
  rw [mul_assoc, prod_swap_mul_α, mul_assoc]
@[simp] lemma splitCorners_σ (cs : List (D × D)) :
    (M.splitCorners cs).σ = M.σ * (cs.map fun p => swap p.1 p.2).prod := rfl
lemma prod_swap_apply_of_not_mem (cs : List (D × D)) (z : D)
    (hz : z ∉ cs.flatMap fun p => [p.1, p.2]) : (cs.map fun p => swap p.1 p.2).prod z = z := by
  apply prod_map_swap_apply_of_forall_ne cs Prod.fst Prod.snd z
  intro p hp
  refine ⟨fun h => hz ?_, fun h => hz ?_⟩ <;>
    exact List.mem_flatMap.2 ⟨p, hp, by simp [h]⟩
lemma prod_swap_mul_self (cs : List (D × D)) (h : (cs.flatMap fun p => [p.1, p.2]).Nodup) :
    (cs.map fun p => swap p.1 p.2).prod * (cs.map fun p => swap p.1 p.2).prod = 1 := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at h
    obtain ⟨⟨-, h1⟩, h2, h3⟩ := h
    simp only [List.map_cons, List.prod_cons]
    set P := (cs.map fun p => swap p.1 p.2).prod
    have hP1 : P p.1 = p.1 := prod_swap_apply_of_not_mem cs _ h1
    have hP2 : P p.2 = p.2 := prod_swap_apply_of_not_mem cs _ h2
    have hc : P * swap p.1 p.2 = swap p.1 p.2 * P := by
      rw [mul_swap_eq_swap_mul, hP1, hP2]
    rw [mul_assoc, ← mul_assoc P, hc, mul_assoc, ih h3, mul_one, swap_mul_self]
theorem splitCorners_splitCorners (cs : List (D × D))
    (h : (cs.flatMap fun p => [p.1, p.2]).Nodup) :
    (M.splitCorners cs).splitCorners cs = M := by
  have hP := prod_swap_mul_self cs h
  obtain ⟨σ, α, h1, h2⟩ := M
  simp only [splitCorners, mul_assoc, hP, mul_one]
lemma numV_eq_numCycles [Fintype D] : M.numV = numCycles M.σ := rfl
lemma numF_eq_numCycles [Fintype D] : M.numF = numCycles M.φ := rfl
@[simp] lemma splitCorners_numE (cs : List (D × D)) : (M.splitCorners cs).numE = M.numE := rfl
@[simp] lemma splitCorners_single_σ (c e : D) :
    (M.splitCorners [(c, e)]).σ = M.σ * swap c e := by
  simp
variable [Fintype D] {M}
theorem numV_splitCorners_single {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e) :
    (M.splitCorners [(c, e)]).numV = M.numV + 1 := by
  rw [numV_eq_numCycles, numV_eq_numCycles, splitCorners_single_σ]
  exact numCycles_mul_swap_of_sameCycle hne h
lemma splitCorners_single_σ_left (c e : D) :
    (M.splitCorners [(c, e)]).σ c = M.σ e := by simp
lemma splitCorners_single_σ_right (c e : D) :
    (M.splitCorners [(c, e)]).σ e = M.σ c := by simp
theorem splitCorners_single_vert_ne {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e) :
    (M.splitCorners [(c, e)]).vert c ≠ (M.splitCorners [(c, e)]).vert e := by
  rw [Ne, vert_eq_iff, splitCorners_single_σ]
  exact not_sameCycle_mul_swap_of_sameCycle hne h
theorem splitCorners_single_vert_eq_left {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e)
    (z : D) :
    (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert c ↔
      ∃ m : ℕ, (M.σ ^ m) z = c ∧ ∀ k < m, (M.σ ^ k) z ≠ e := by
  rw [vert_eq_iff, splitCorners_single_σ]
  by_cases hz : M.σ.SameCycle z e
  · refine sameCycle_iff_first_hit (f := M.σ) (a := e) (b := c) hz
      (fun w _ hwe hwc => mul_swap_apply_of_ne hwc hwe) ?_
    intro h'
    exact not_sameCycle_mul_swap_of_sameCycle hne h h'.symm
  · have hzc : ¬ M.σ.SameCycle z c := fun h' => hz (h'.trans h)
    rw [sameCycle_mul_swap_iff_of_avoid hzc hz]
    constructor
    · intro h'; exact absurd h' hzc
    · rintro ⟨m, hm, -⟩
      exact absurd (sameCycle_iff_nat.2 ⟨m, hm⟩) hzc
theorem splitCorners_single_vert_eq_right {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e)
    (z : D) :
    (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert e ↔
      ∃ m : ℕ, (M.σ ^ m) z = e ∧ ∀ k < m, (M.σ ^ k) z ≠ c := by
  have e1 : M.splitCorners [(c, e)] = M.splitCorners [(e, c)] := by
    obtain ⟨σ, α, h1, h2⟩ := M
    simp [splitCorners, swap_comm]
  rw [e1]
  exact splitCorners_single_vert_eq_left hne.symm h.symm z
theorem splitCorners_single_vert_cases {c e : D} (hne : c ≠ e) (h : M.σ.SameCycle c e)
    {z : D} (hz : M.vert z = M.vert c) :
    (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert c ∨
      (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert e := by
  rw [vert_eq_iff, vert_eq_iff, splitCorners_single_σ]
  exact sameCycle_mul_swap_or hne h ((M.vert_eq_iff _ _).1 hz)
theorem splitCorners_single_vert_eq_iff_of_ne {c e : D} (h : M.σ.SameCycle c e) {z : D}
    (hz : M.vert z ≠ M.vert c) (w : D) :
    (M.splitCorners [(c, e)]).vert z = (M.splitCorners [(c, e)]).vert w ↔
      M.vert z = M.vert w := by
  rw [vert_eq_iff, vert_eq_iff, splitCorners_single_σ]
  rw [Ne, vert_eq_iff] at hz
  exact sameCycle_mul_swap_iff_of_avoid hz (fun h' => hz (h'.trans h.symm)) w
end Split
lemma natCast_inj_of_lt {n i j : ℕ} (hi : i < n + 1) (hj : j < n + 1)
    (h : (i : Fin (n + 1)) = (j : Fin (n + 1))) : i = j := by
  have := congrArg Fin.val h
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
namespace VFCurve
variable {D : Type*} [DecidableEq D] {M : CMap D} {n : ℕ} (S : M.VFCurve n)
lemma vert_inC (i : Fin (n + 1)) : M.vert (S.inC i) = S.vertex i := rfl
lemma vert_outC (i : Fin (n + 1)) : M.vert (S.outC i) = S.vertex i :=
  ((M.vert_eq_iff _ _).2 (S.same_vertex i)).symm
lemma face_α_outC (i : Fin (n + 1)) : M.face (M.α (S.outC i)) = S.face i :=
  (M.cornerFace_eq _).symm
lemma face_α_inC (i : Fin (n + 1)) : M.face (M.α (S.inC i)) = S.face (i - 1) := by
  rw [← M.cornerFace_eq]
  unfold VFCurve.face
  rw [S.same_face (i - 1), sub_add_cancel]
@[simp] lemma cut_α : S.cut.α = M.α := rfl
lemma pairs_map_swap :
    S.pairs.map (fun p => swap p.1 p.2) =
      (List.finRange (n + 1)).map fun i => swap (S.inC i) (S.outC i) := by
  simp only [pairs, List.map_map]
  rfl
lemma pairs_map_swap_α :
    S.pairs.map (fun p => swap (M.α p.1) (M.α p.2)) =
      (List.finRange (n + 1)).map fun i => swap (M.α (S.inC i)) (M.α (S.outC i)) := by
  simp only [pairs, List.map_map]
  rfl
lemma cut_σ :
    S.cut.σ = M.σ * ((List.finRange (n + 1)).map fun i => swap (S.inC i) (S.outC i)).prod := by
  rw [← pairs_map_swap]
  rfl
lemma cut_φ :
    S.cut.φ = M.φ *
      ((List.finRange (n + 1)).map fun i => swap (M.α (S.inC i)) (M.α (S.outC i))).prod := by
  rw [← pairs_map_swap_α]
  exact M.splitCorners_φ S.pairs
lemma cut_φ_range :
    S.cut.φ = M.φ * ((List.range (n + 1)).map fun j : ℕ =>
      swap (M.α (S.inC (j : Fin (n + 1)))) (M.α (S.outC (j : Fin (n + 1))))).prod := by
  rw [cut_φ, finRange_map_eq_range_map]
variable {S}
lemma inC_injective (hS : S.IsSimple) : Injective S.inC := fun i j h =>
  hS.1 (by rw [← vert_inC, ← vert_inC, h])
lemma outC_injective (hS : S.IsSimple) : Injective S.outC := fun i j h =>
  hS.1 (by rw [← vert_outC, ← vert_outC, h])
lemma inC_ne_outC (hS : S.IsSimple) (i j : Fin (n + 1)) : S.inC i ≠ S.outC j := by
  intro h
  by_cases hij : i = j
  · subst hij
    exact S.ne i h
  · exact hij (hS.1 (by rw [← vert_inC, ← vert_outC, h]))
theorem cut_σ_inC (hS : S.IsSimple) (i : Fin (n + 1)) : S.cut.σ (S.inC i) = M.σ (S.outC i) := by
  rw [cut_σ, mul_apply, prod_map_swap_apply_left (List.nodup_finRange _) (inC_injective hS)
    (outC_injective hS) (inC_ne_outC hS) (List.mem_finRange i)]
theorem cut_σ_outC (hS : S.IsSimple) (i : Fin (n + 1)) : S.cut.σ (S.outC i) = M.σ (S.inC i) := by
  rw [cut_σ, mul_apply, prod_map_swap_apply_right (List.nodup_finRange _) (inC_injective hS)
    (outC_injective hS) (inC_ne_outC hS) (List.mem_finRange i)]
lemma cut_σ_of_ne {z : D} (hz : ∀ i, z ≠ S.inC i ∧ z ≠ S.outC i) : S.cut.σ z = M.σ z := by
  rw [cut_σ, mul_apply, prod_map_swap_apply_of_forall_ne _ _ _ _ (fun i _ => hz i)]
lemma cut_φ_α_inC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.φ (M.α (S.inC i)) = M.φ (M.α (S.outC i)) := by
  rw [φ_apply, cut_α, α_α', cut_σ_inC hS, φ_apply, α_α']
lemma cut_φ_α_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.φ (M.α (S.outC i)) = M.φ (M.α (S.inC i)) := by
  rw [φ_apply, cut_α, α_α', cut_σ_outC hS, φ_apply, α_α']
lemma cut_φ_of_ne {z : D} (hz : ∀ i, M.α z ≠ S.inC i ∧ M.α z ≠ S.outC i) :
    S.cut.φ z = M.φ z := by
  rw [φ_apply, cut_α, cut_σ_of_ne hz, φ_apply]
lemma cut_φ_agree_on_face (hS : S.IsSimple) (i : Fin (n + 1)) (w : D)
    (hw : M.φ.SameCycle (M.α (S.outC i)) w) (h1 : w ≠ M.α (S.outC i))
    (h2 : w ≠ M.α (S.inC (i + 1))) : S.cut.φ w = M.φ w := by
  have hface := (M.face_eq_iff _ _).2 hw
  rw [face_α_outC] at hface
  apply cut_φ_of_ne
  intro j
  constructor
  · intro hj
    have hw' : w = M.α (S.inC j) := by rw [← hj, α_α']
    rw [hw', face_α_inC] at hface
    apply h2
    rw [hw', hS.2 hface, sub_add_cancel]
  · intro hj
    have hw' : w = M.α (S.outC j) := by rw [← hj, α_α']
    rw [hw', face_α_outC] at hface
    apply h1
    rw [hw', hS.2 hface]
variable [Fintype D]
theorem cut_numV (hS : S.IsSimple) : S.cut.numV = M.numV + (n + 1) := by
  rw [numV_eq_numCycles, numV_eq_numCycles, cut_σ, finRange_map_eq_range_map]
  apply numCycles_chain_split M.σ (fun j => S.inC (j : Fin (n + 1)))
    (fun j => S.outC (j : Fin (n + 1))) (n + 1)
  · intro j _
    exact S.ne _
  · intro j _
    exact S.same_vertex _
  · intro i hi j hj hij h
    exact hij (natCast_inj_of_lt hi hj (hS.1 ((M.vert_eq_iff _ _).2 h)))
lemma chain_hyps (hS : S.IsSimple) :
    M.φ.SameCycle (M.α (S.inC ((0 : ℕ) : Fin (n + 1)))) (M.α (S.outC ((n : ℕ) : Fin (n + 1)))) ∧
    (∀ k < n, M.φ.SameCycle (M.α (S.inC ((k + 1 : ℕ) : Fin (n + 1))))
      (M.α (S.outC ((k : ℕ) : Fin (n + 1))))) ∧
    M.α (S.inC ((n : ℕ) : Fin (n + 1))) ≠ M.α (S.outC ((n : ℕ) : Fin (n + 1))) ∧
    (∀ i ≤ n, ∀ j ≤ n, i ≠ j → ¬ M.φ.SameCycle (M.α (S.outC ((i : ℕ) : Fin (n + 1))))
      (M.α (S.outC ((j : ℕ) : Fin (n + 1))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ((n : ℕ) : Fin (n + 1)) + 1 = 0 := by simp
    rw [← M.face_eq_iff, ← M.cornerFace_eq, ← M.cornerFace_eq, S.same_face, h1]
    simp
  · intro k _
    rw [← M.face_eq_iff, ← M.cornerFace_eq, ← M.cornerFace_eq, S.same_face, Nat.cast_succ]
  · intro h
    exact S.ne _ (M.α.injective h)
  · intro i hi j hj hij h
    have := (M.face_eq_iff _ _).2 h
    rw [face_α_outC, face_α_outC] at this
    exact hij (natCast_inj_of_lt (by omega) (by omega) (hS.2 this))
theorem cut_numF (hS : S.IsSimple) : S.cut.numF + n + 1 = M.numF + 2 := by
  obtain ⟨h0, hstep, hne, hdist⟩ := chain_hyps hS
  have := (chain_merge_final M.φ (fun j => M.α (S.inC (j : Fin (n + 1))))
    (fun j => M.α (S.outC (j : Fin (n + 1)))) n h0 hstep hne hdist).1
  rw [numF_eq_numCycles, numF_eq_numCycles, cut_φ_range]
  omega
theorem cut_numE : S.cut.numE = M.numE := rfl
theorem cut_euler (hS : S.IsSimple) : S.cut.euler = M.euler + 2 := by
  have h1 := cut_numV hS
  have h2 : ((S.cut.numF : ℕ) : ℤ) + n + 1 = M.numF + 2 := by exact_mod_cast cut_numF hS
  unfold euler
  rw [cut_numE, h1]
  push_cast
  linarith
theorem cut_splitCorners_pairs (hS : S.IsSimple) : S.cut.splitCorners S.pairs = M := by
  set P := ((List.finRange (n + 1)).map fun i => swap (S.inC i) (S.outC i)).prod with hP_def
  have hl : ∀ i, P (S.inC i) = S.outC i := fun i =>
    prod_map_swap_apply_left (List.nodup_finRange (n + 1)) (inC_injective hS)
      (outC_injective hS) (inC_ne_outC hS) (List.mem_finRange i)
  have hr : ∀ i, P (S.outC i) = S.inC i := fun i =>
    prod_map_swap_apply_right (List.nodup_finRange (n + 1)) (inC_injective hS)
      (outC_injective hS) (inC_ne_outC hS) (List.mem_finRange i)
  have hPP : P * P = 1 := by
    ext z
    simp only [mul_apply, one_apply]
    by_cases h : ∃ i, z = S.inC i ∨ z = S.outC i
    · obtain ⟨i, rfl | rfl⟩ := h
      · rw [hl, hr]
      · rw [hr, hl]
    · have hfix : P z = z := prod_map_swap_apply_of_forall_ne _ _ _ _
        (fun i _ => ⟨fun e => h ⟨i, Or.inl e⟩, fun e => h ⟨i, Or.inr e⟩⟩)
      rw [hfix, hfix]
  have hσ : S.cut.σ = M.σ * P := cut_σ S
  refine eq_of_σ_α_eq ?_ rfl
  rw [splitCorners_σ, pairs_map_swap, hσ, mul_assoc, ← hP_def, hPP, mul_one]
theorem cut_sameCycle_inC_succ (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.φ.SameCycle (M.α (S.inC i)) (M.α (S.inC (i + 1))) := by
  have hsc : M.φ.SameCycle (M.α (S.outC i)) (M.α (S.inC (i + 1))) := by
    rw [← M.face_eq_iff, face_α_outC, face_α_inC, add_sub_cancel_right]
  obtain ⟨m, hm, hmin⟩ := exists_hit_after M.φ hsc
  have hwalk : (S.cut.φ ^ m) (M.φ (M.α (S.outC i))) = M.α (S.inC (i + 1)) := by
    rw [pow_apply_eq_of_agree M.φ S.cut.φ _ m (fun k hk => cut_φ_agree_on_face hS i _
      ((SameCycle.refl _ _).apply_right.trans (sameCycle_pow_apply _ _ k))
      (hmin k hk).1 (hmin k hk).2), hm]
  have h1 : S.cut.φ.SameCycle (M.α (S.inC i)) (M.φ (M.α (S.outC i))) := by
    rw [← cut_φ_α_inC hS i]
    exact (SameCycle.refl _ _).apply_right
  exact h1.trans (sameCycle_iff_nat.2 ⟨m, hwalk⟩)
theorem cut_sameCycle_outC_succ (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.φ.SameCycle (M.α (S.outC (i + 1))) (M.α (S.outC i)) := by
  have hsc : M.φ.SameCycle (M.α (S.inC (i + 1))) (M.α (S.outC i)) := by
    rw [← M.face_eq_iff, face_α_outC, face_α_inC, add_sub_cancel_right]
  obtain ⟨m, hm, hmin⟩ := exists_hit_after M.φ hsc
  have hwalk : (S.cut.φ ^ m) (M.φ (M.α (S.inC (i + 1)))) = M.α (S.outC i) := by
    rw [pow_apply_eq_of_agree M.φ S.cut.φ _ m (fun k hk => cut_φ_agree_on_face hS i _
      (hsc.symm.trans ((SameCycle.refl _ _).apply_right.trans (sameCycle_pow_apply _ _ k)))
      (hmin k hk).2 (hmin k hk).1), hm]
  have h1 : S.cut.φ.SameCycle (M.α (S.outC (i + 1))) (M.φ (M.α (S.inC (i + 1)))) := by
    rw [← cut_φ_α_outC hS (i + 1)]
    exact (SameCycle.refl _ _).apply_right
  exact h1.trans (sameCycle_iff_nat.2 ⟨m, hwalk⟩)
lemma cut_sameCycle_inC_zero (hS : S.IsSimple) (k : ℕ) :
    S.cut.φ.SameCycle (M.α (S.inC 0)) (M.α (S.inC (k : Fin (n + 1)))) := by
  induction k with
  | zero => simpa using SameCycle.refl S.cut.φ (M.α (S.inC 0))
  | succ k ih =>
    rw [Nat.cast_succ]
    exact ih.trans (cut_sameCycle_inC_succ hS _)
lemma cut_sameCycle_outC_zero (hS : S.IsSimple) (k : ℕ) :
    S.cut.φ.SameCycle (M.α (S.outC 0)) (M.α (S.outC (k : Fin (n + 1)))) := by
  induction k with
  | zero => simpa using SameCycle.refl S.cut.φ (M.α (S.outC 0))
  | succ k ih =>
    rw [Nat.cast_succ]
    exact ih.trans (cut_sameCycle_outC_succ hS _).symm
theorem cut_sameCycle_inC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.φ.SameCycle (M.α (S.inC i)) (M.α (S.inC j)) := by
  have hi := cut_sameCycle_inC_zero hS i.val
  have hj := cut_sameCycle_inC_zero hS j.val
  rw [Fin.cast_val_eq_self] at hi hj
  exact hi.symm.trans hj
theorem cut_sameCycle_outC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.φ.SameCycle (M.α (S.outC i)) (M.α (S.outC j)) := by
  have hi := cut_sameCycle_outC_zero hS i.val
  have hj := cut_sameCycle_outC_zero hS j.val
  rw [Fin.cast_val_eq_self] at hi hj
  exact hi.symm.trans hj
theorem cut_not_sameCycle_inC_outC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    ¬ S.cut.φ.SameCycle (M.α (S.inC i)) (M.α (S.outC j)) := by
  obtain ⟨h0, hstep, hne, hdist⟩ := chain_hyps hS
  have hfin := (chain_merge_final M.φ (fun j => M.α (S.inC (j : Fin (n + 1))))
    (fun j => M.α (S.outC (j : Fin (n + 1)))) n h0 hstep hne hdist).2
  rw [← cut_φ_range] at hfin
  intro h
  exact hfin (((cut_sameCycle_inC hS _ _).trans h).trans (cut_sameCycle_outC hS _ _))
theorem cut_cornerFace_inC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.cut.cornerFace (S.inC j) := by
  rw [cornerFace_eq, cornerFace_eq, face_eq_iff]
  exact cut_sameCycle_inC hS i j
theorem cut_cornerFace_outC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.cut.cornerFace (S.outC j) := by
  rw [cornerFace_eq, cornerFace_eq, face_eq_iff]
  exact cut_sameCycle_outC hS i j
theorem cut_cornerFace_inC_ne_outC (hS : S.IsSimple) (i j : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) ≠ S.cut.cornerFace (S.outC j) := by
  rw [cornerFace_eq, cornerFace_eq, Ne, face_eq_iff]
  exact cut_not_sameCycle_inC_outC hS i j
theorem cut_cornerFace_inC_eq_face (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.inC i) = S.cut.face (M.σ (S.outC i)) := by
  unfold cornerFace
  rw [cut_σ_inC hS]
theorem cut_cornerFace_outC_eq_face (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.cornerFace (S.outC i) = S.cut.face (M.σ (S.inC i)) := by
  unfold cornerFace
  rw [cut_σ_outC hS]
theorem cut_face_eq_iff_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) (w : D) :
    S.cut.face z = S.cut.face w ↔ M.face z = M.face w := by
  rw [face_eq_iff, face_eq_iff]
  apply sameCycle_iff_of_agree
  intro w' hw'
  have hf : M.face z = M.face w' := (M.face_eq_iff _ _).2 hw'
  apply cut_φ_of_ne
  intro j
  constructor
  · intro h
    have : w' = M.α (S.inC j) := by rw [← h, α_α']
    rw [this, face_α_inC] at hf
    exact hz _ hf
  · intro h
    have : w' = M.α (S.outC j) := by rw [← h, α_α']
    rw [this, face_α_outC] at hf
    exact hz _ hf
theorem cut_face_eq_inC_iff (hS : S.IsSimple) {z : D} {i : Fin (n + 1)}
    (hz : M.face z = S.face i) :
    S.cut.face z = S.cut.cornerFace (S.inC 0) ↔
      ∃ m : ℕ, (M.φ ^ m) z = M.α (S.inC (i + 1)) ∧ ∀ k < m, (M.φ ^ k) z ≠ M.α (S.outC i) := by
  have hz' : M.φ.SameCycle z (M.α (S.outC i)) :=
    (M.face_eq_iff _ _).1 (hz.trans (face_α_outC S i).symm)
  rw [cut_cornerFace_inC hS 0 (i + 1), cornerFace_eq, face_eq_iff]
  exact sameCycle_iff_first_hit hz'
    (fun w hw h1 h2 => cut_φ_agree_on_face hS i w (hz'.symm.trans hw) h1 h2)
    (fun h => cut_not_sameCycle_inC_outC hS (i + 1) i h.symm)
theorem cut_face_eq_outC_iff (hS : S.IsSimple) {z : D} {i : Fin (n + 1)}
    (hz : M.face z = S.face i) :
    S.cut.face z = S.cut.cornerFace (S.outC 0) ↔
      ∃ m : ℕ, (M.φ ^ m) z = M.α (S.outC i) ∧ ∀ k < m, (M.φ ^ k) z ≠ M.α (S.inC (i + 1)) := by
  have hz' : M.φ.SameCycle z (M.α (S.inC (i + 1))) := by
    apply (M.face_eq_iff _ _).1
    rw [hz, face_α_inC, add_sub_cancel_right]
  rw [cut_cornerFace_outC hS 0 i, cornerFace_eq, face_eq_iff]
  have hsc : M.φ.SameCycle (M.α (S.outC i)) (M.α (S.inC (i + 1))) := by
    rw [← M.face_eq_iff, face_α_outC, face_α_inC, add_sub_cancel_right]
  exact sameCycle_iff_first_hit hz'
    (fun w hw h1 h2 => cut_φ_agree_on_face hS i w (hsc.trans (hz'.symm.trans hw)) h2 h1)
    (fun h => cut_not_sameCycle_inC_outC hS (i + 1) i h)
theorem cut_face_of_mem (hS : S.IsSimple) {z : D} {i : Fin (n + 1)} (hz : M.face z = S.face i) :
    S.cut.face z = S.cut.cornerFace (S.inC 0) ∨ S.cut.face z = S.cut.cornerFace (S.outC 0) := by
  have hz' : M.φ.SameCycle z (M.α (S.outC i)) :=
    (M.face_eq_iff _ _).1 (hz.trans (face_α_outC S i).symm)
  obtain ⟨m, hm, hmin⟩ := exists_first_hit M.φ z (M.α (S.outC i)) (M.α (S.inC (i + 1)))
    (let ⟨m, hm⟩ := sameCycle_iff_nat.1 hz'; ⟨m, Or.inl hm⟩)
  rcases hm with hm | hm
  · exact Or.inr ((cut_face_eq_outC_iff hS hz).2 ⟨m, hm, fun k hk => (hmin k hk).2⟩)
  · exact Or.inl ((cut_face_eq_inC_iff hS hz).2 ⟨m, hm, fun k hk => (hmin k hk).1⟩)
theorem cut_face_ne_new_of_not_mem {z : D} (hz : ∀ i, M.face z ≠ S.face i) :
    S.cut.face z ≠ S.cut.cornerFace (S.inC 0) ∧ S.cut.face z ≠ S.cut.cornerFace (S.outC 0) := by
  rw [cornerFace_eq, cornerFace_eq, cut_α, Ne, Ne, cut_face_eq_iff_of_not_mem hz,
    cut_face_eq_iff_of_not_mem hz, face_α_inC, face_α_outC]
  exact ⟨hz _, hz _⟩
end VFCurve
lemma natCast_eq_castSucc {m j : ℕ} (hj : j < m) :
    ((j : ℕ) : Fin (m + 1)) = (⟨j, hj⟩ : Fin m).castSucc :=
  Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; rfl)
lemma natCast_succ_eq_succ {m j : ℕ} (hj : j < m) :
    ((j + 1 : ℕ) : Fin (m + 1)) = (⟨j, hj⟩ : Fin m).succ :=
  Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; rfl)
namespace VFArc
variable {D : Type*} [DecidableEq D] {M : CMap D} {bL bR : M.Face} {m : ℕ}
  (A : M.VFArc bL bR m)
lemma vert_inC (i : Fin (m + 1)) : M.vert (A.inC i) = A.vertex i := rfl
lemma vert_outC (i : Fin (m + 1)) : M.vert (A.outC i) = A.vertex i :=
  ((M.vert_eq_iff _ _).2 (A.same_vertex i)).symm
lemma face_α_inC_zero : M.face (M.α (A.inC 0)) = bL := by
  rw [← M.cornerFace_eq]
  exact A.start
lemma face_α_inC_succ (i : Fin m) : M.face (M.α (A.inC i.succ)) = A.innerFace i := by
  rw [← M.cornerFace_eq, ← A.same_face]
  rfl
lemma face_α_outC_castSucc (i : Fin m) :
    M.face (M.α (A.outC i.castSucc)) = A.innerFace i :=
  (M.cornerFace_eq _).symm
lemma face_α_outC_last : M.face (M.α (A.outC (Fin.last m))) = bR := by
  rw [← M.cornerFace_eq]
  exact A.stop
@[simp] lemma cut_α : A.cut.α = M.α := rfl
lemma pairs_map_swap :
    A.pairs.map (fun p => swap p.1 p.2) =
      (List.finRange (m + 1)).map fun i => swap (A.inC i) (A.outC i) := by
  simp only [pairs, List.map_map]
  rfl
lemma pairs_map_swap_α :
    A.pairs.map (fun p => swap (M.α p.1) (M.α p.2)) =
      (List.finRange (m + 1)).map fun i => swap (M.α (A.inC i)) (M.α (A.outC i)) := by
  simp only [pairs, List.map_map]
  rfl
lemma cut_σ :
    A.cut.σ = M.σ * ((List.finRange (m + 1)).map fun i => swap (A.inC i) (A.outC i)).prod := by
  rw [← pairs_map_swap]
  rfl
lemma cut_φ_range :
    A.cut.φ = M.φ * ((List.range (m + 1)).map fun j : ℕ =>
      swap (M.α (A.inC (j : Fin (m + 1)))) (M.α (A.outC (j : Fin (m + 1))))).prod := by
  rw [← finRange_map_eq_range_map (g := fun i => swap (M.α (A.inC i)) (M.α (A.outC i))),
    ← pairs_map_swap_α]
  exact M.splitCorners_φ A.pairs
public def OnFace (z : D) : Prop :=
  M.face z = bL ∨ M.face z = bR ∨ ∃ i, M.face z = A.innerFace i
lemma face_α_outC_nat {j : ℕ} (hj : j < m) :
    M.face (M.α (A.outC (j : Fin (m + 1)))) = A.innerFace ⟨j, hj⟩ := by
  rw [natCast_eq_castSucc hj, face_α_outC_castSucc]
lemma face_α_outC_nat_last : M.face (M.α (A.outC (m : Fin (m + 1)))) = bR := by
  rw [Fin.natCast_eq_last, face_α_outC_last]
lemma face_α_inC_nat_succ {j : ℕ} (hj : j < m) :
    M.face (M.α (A.inC ((j + 1 : ℕ) : Fin (m + 1)))) = A.innerFace ⟨j, hj⟩ := by
  rw [natCast_succ_eq_succ hj, face_α_inC_succ]
variable {A}
lemma mergedU_iff_onFace (z : D) :
    mergedU M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) (m + 1) z ↔
      A.OnFace z := by
  unfold mergedU OnFace
  rw [← M.face_eq_iff, face_α_inC_zero]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, hj, h⟩
    rw [← M.face_eq_iff] at h
    rcases Nat.lt_or_ge j m with hjm | hjm
    · exact Or.inr ⟨_, h.trans (A.face_α_outC_nat hjm)⟩
    · obtain rfl : j = m := by omega
      exact Or.inl (h.trans A.face_α_outC_nat_last)
  · rintro (h | ⟨i, h⟩)
    · exact ⟨m, by omega, (M.face_eq_iff _ _).1 (h.trans A.face_α_outC_nat_last.symm)⟩
    · refine ⟨i.val, by omega, (M.face_eq_iff _ _).1 (h.trans ?_)⟩
      rw [A.face_α_outC_nat i.isLt]
lemma chain_hyps (hA : A.IsSimple) :
    (∀ k < m + 1, mergedU M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) k
      (M.α (A.inC (k : Fin (m + 1))))) ∧
    (∀ k < m + 1, ¬ mergedU M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) k
      (M.α (A.outC (k : Fin (m + 1))))) := by
  obtain ⟨-, hinj, hne, hLR⟩ := hA
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · cases k with
    | zero =>
      left
      simpa using SameCycle.refl M.φ (M.α (A.inC 0))
    | succ k =>
      right
      refine ⟨k, by omega, (M.face_eq_iff _ _).1 ?_⟩
      rw [A.face_α_inC_nat_succ (by omega), A.face_α_outC_nat (by omega)]
  · rintro (h | ⟨j, hj, h⟩)
    · rw [← M.face_eq_iff, face_α_inC_zero] at h
      rcases Nat.lt_or_ge k m with hkm | hkm
      · rw [A.face_α_outC_nat hkm] at h
        exact (hne _).1 h
      · obtain rfl : k = m := by omega
        rw [A.face_α_outC_nat_last] at h
        exact hLR h.symm
    · rw [← M.face_eq_iff] at h
      simp only at h
      rw [A.face_α_outC_nat (show j < m by omega)] at h
      rcases Nat.lt_or_ge k m with hkm | hkm
      · rw [A.face_α_outC_nat hkm] at h
        have := congrArg Fin.val (hinj h)
        simp only at this
        omega
      · obtain rfl : k = m := by omega
        rw [A.face_α_outC_nat_last] at h
        exact (hne _).2 h.symm
variable [Fintype D]
theorem cut_numV (hA : A.IsSimple) : A.cut.numV = M.numV + (m + 1) := by
  rw [numV_eq_numCycles, numV_eq_numCycles, cut_σ, finRange_map_eq_range_map]
  apply numCycles_chain_split M.σ (fun j => A.inC (j : Fin (m + 1)))
    (fun j => A.outC (j : Fin (m + 1))) (m + 1)
  · intro j _
    exact A.ne _
  · intro j _
    exact A.same_vertex _
  · intro i hi j hj hij h
    exact hij (natCast_inj_of_lt hi hj (hA.1 ((M.vert_eq_iff _ _).2 h)))
theorem cut_face_eq_iff (hA : A.IsSimple) (z w : D) :
    A.cut.face z = A.cut.face w ↔ M.face z = M.face w ∨ (A.OnFace z ∧ A.OnFace w) := by
  obtain ⟨hX, hY⟩ := chain_hyps hA
  rw [face_eq_iff, face_eq_iff, cut_φ_range,
    ((chain_merge_gen M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.inC (j : Fin (m + 1))))
      (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) (m + 1) hX hY) (m + 1) le_rfl).1 z w,
    mergedU_iff_onFace, mergedU_iff_onFace]
theorem cut_numF (hA : A.IsSimple) : A.cut.numF + (m + 1) = M.numF := by
  obtain ⟨hX, hY⟩ := chain_hyps hA
  rw [numF_eq_numCycles, numF_eq_numCycles, cut_φ_range]
  exact ((chain_merge_gen M.φ (M.α (A.inC 0)) (fun j : ℕ => M.α (A.inC (j : Fin (m + 1))))
    (fun j : ℕ => M.α (A.outC (j : Fin (m + 1)))) (m + 1) hX hY) (m + 1) le_rfl).2
theorem cut_numE : A.cut.numE = M.numE := rfl
theorem cut_euler (hA : A.IsSimple) : A.cut.euler = M.euler := by
  have h1 := cut_numV hA
  have h2 : ((A.cut.numF : ℕ) : ℤ) + (m + 1) = M.numF := by exact_mod_cast cut_numF hA
  unfold euler
  rw [cut_numE, h1]
  push_cast
  linarith
theorem cut_face_eq_bnd (hA : A.IsSimple) {z : D} (hz : A.OnFace z) :
    A.cut.face z = A.cut.cornerFace (A.inC 0) := by
  rw [cornerFace_eq, cut_α, cut_face_eq_iff hA]
  exact Or.inr ⟨hz, Or.inl A.face_α_inC_zero⟩
theorem cut_face_eq_bnd_of_bL (hA : A.IsSimple) {z : D} (hz : M.face z = bL) :
    A.cut.face z = A.cut.cornerFace (A.inC 0) :=
  cut_face_eq_bnd hA (Or.inl hz)
theorem cut_face_eq_bnd_of_bR (hA : A.IsSimple) {z : D} (hz : M.face z = bR) :
    A.cut.face z = A.cut.cornerFace (A.inC 0) :=
  cut_face_eq_bnd hA (Or.inr (Or.inl hz))
theorem cut_face_eq_bnd_of_inner (hA : A.IsSimple) {z : D} {i : Fin m}
    (hz : M.face z = A.innerFace i) : A.cut.face z = A.cut.cornerFace (A.inC 0) :=
  cut_face_eq_bnd hA (Or.inr (Or.inr ⟨i, hz⟩))
theorem cut_face_eq_bnd_iff (hA : A.IsSimple) (z : D) :
    A.cut.face z = A.cut.cornerFace (A.inC 0) ↔ A.OnFace z := by
  refine ⟨fun h => ?_, cut_face_eq_bnd hA⟩
  rw [cornerFace_eq, cut_α, cut_face_eq_iff hA, face_α_inC_zero] at h
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact h
theorem cut_face_eq_iff_of_not_onFace (hA : A.IsSimple) {z : D} (hz : ¬ A.OnFace z) (w : D) :
    A.cut.face z = A.cut.face w ↔ M.face z = M.face w := by
  rw [cut_face_eq_iff hA]
  tauto
end VFArc
end CMap
end GNW
end

-- === MOD 50: GNW.EmbeddingGlue ===
section
open Equiv Function
namespace GNW
lemma Perm.sameCycle_of_sameCycle_of_apply {α : Type*} {f τ : Perm α}
    (h : ∀ x, f.SameCycle (τ x) x) {d e : α} (hde : τ.SameCycle d e) : f.SameCycle d e := by
  obtain ⟨n, rfl⟩ := hde
  suffices key : ∀ n : ℤ, f.SameCycle ((τ ^ n) d) d from (key n).symm
  intro n
  induction n using Int.induction_on with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    exact (h _).trans ih
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
    have := h (τ⁻¹ ((τ ^ (-(n : ℤ))) d))
    rw [show τ (τ⁻¹ ((τ ^ (-(n : ℤ))) d)) = (τ ^ (-(n : ℤ))) d by simp] at this
    exact this.symm.trans ih
namespace CMap
variable {D : Type*} [DecidableEq D] (M : CMap D)
public def PairsAtVertices (cs : List (D × D)) : Prop := ∀ p ∈ cs, M.σ.SameCycle p.1 p.2
lemma prod_swap_sameCycle (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.σ.SameCycle ((cs.map fun p => swap p.1 p.2).prod d) d := by
  induction cs generalizing d with
  | nil => exact Perm.SameCycle.refl _ _
  | cons p cs ih =>
    have hp : M.σ.SameCycle p.1 p.2 := h p (by simp)
    have hcs : M.PairsAtVertices cs := fun q hq => h q (by simp [hq])
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
    have h1 := ih hcs d
    set x := (cs.map fun p => swap p.1 p.2).prod d
    have h2 : M.σ.SameCycle (swap p.1 p.2 x) x := by
      by_cases hx1 : x = p.1
      · rw [hx1, swap_apply_left]; exact hp.symm
      by_cases hx2 : x = p.2
      · rw [hx2, swap_apply_right]; exact hp
      rw [swap_apply_of_ne_of_ne hx1 hx2]
    exact h2.trans h1
lemma splitCorners_σ_sameCycle (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.σ.SameCycle ((M.splitCorners cs).σ d) d := by
  show M.σ.SameCycle (M.σ ((cs.map fun p => swap p.1 p.2).prod d)) d
  exact Perm.sameCycle_apply_left.2 (M.prod_swap_sameCycle cs h d)
lemma sameCycle_of_splitCorners (cs : List (D × D)) (h : M.PairsAtVertices cs) {d e : D}
    (hde : (M.splitCorners cs).σ.SameCycle d e) : M.σ.SameCycle d e :=
  Perm.sameCycle_of_sameCycle_of_apply (M.splitCorners_σ_sameCycle cs h) hde
public def splitProj (cs : List (D × D)) (h : M.PairsAtVertices cs) :
    (M.splitCorners cs).Vertex → M.Vertex :=
  Quotient.lift M.vert (fun _ _ hde => (M.vert_eq_iff _ _).2 (M.sameCycle_of_splitCorners cs h hde))
@[simp] lemma splitProj_vert (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.splitProj cs h ((M.splitCorners cs).vert d) = M.vert d := rfl
@[simp] lemma splitProj_head (cs : List (D × D)) (h : M.PairsAtVertices cs) (d : D) :
    M.splitProj cs h ((M.splitCorners cs).head d) = M.head d := rfl
lemma splitProj_surjective (cs : List (D × D)) (h : M.PairsAtVertices cs) :
    Surjective (M.splitProj cs h) := by
  intro v
  obtain ⟨d, rfl⟩ := M.vert_surjective v
  exact ⟨_, M.splitProj_vert cs h d⟩
lemma Adj.splitProj {cs : List (D × D)} (h : M.PairsAtVertices cs)
    {u v : (M.splitCorners cs).Vertex} (huv : (M.splitCorners cs).Adj u v) :
    M.Adj (M.splitProj cs h u) (M.splitProj cs h v) := by
  obtain ⟨d, rfl, rfl⟩ := huv
  exact ⟨d, rfl, rfl⟩
public def _milestoneProp_2 : Prop := ∀ {D : Type} [DecidableEq D] (M : CMap D) [Fintype D] (cs : List (D × D)) (h : M.PairsAtVertices cs)
    (F : Finset D) (v : M.Vertex), (F.filter fun d => M.vert d = v).card =
      ∑ u ∈ Finset.univ.filter (fun u => M.splitProj cs h u = v),
        (F.filter fun d => (M.splitCorners cs).vert d = u).card
omit [DecidableEq D] in
lemma VFCurve.pairsAtVertices {n : ℕ} (S : M.VFCurve n) : M.PairsAtVertices S.pairs := by
  intro p hp
  simp only [VFCurve.pairs, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  exact S.same_vertex i
end CMap
end GNW
end

-- === MOD 51: GNW.EmbeddingCylinder ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [DecidableEq D] {M : CMap D}
lemma reach_of_face_eq [Finite D] (K : CMap D) {a b : D} (h : K.face a = K.face b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b := by
  rw [face_eq_iff] at h
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih.tail (Or.inr rfl)).tail (Or.inl rfl)
theorem VFCurve.cut_isSphere [Fintype D] {n : ℕ} {S : M.VFCurve n} (hM : M.IsTorus)
    (hS : S.IsSimple) (hc : S.cut.Connected) : S.cut.IsSphere :=
  ⟨hc, by rw [VFCurve.cut_euler hS, hM.2]; norm_num⟩
namespace VFArc
variable {bL bR : M.Face} {m : ℕ} {A : M.VFArc bL bR m}
lemma inC_injective (hA : A.IsSimple) : Injective A.inC := fun i j h =>
  hA.1 (by simp only [vertex, h])
lemma outC_injective (hA : A.IsSimple) : Injective A.outC := fun i j h =>
  hA.1 (by rw [← vert_outC, ← vert_outC, h])
lemma inC_ne_outC (hA : A.IsSimple) (i j : Fin (m + 1)) : A.inC i ≠ A.outC j := by
  intro h
  by_cases hij : i = j
  · subst hij
    exact A.ne i h
  · exact hij (hA.1 (show M.vert (A.inC i) = A.vertex j by rw [h, vert_outC]))
theorem cut_σ_inC (hA : A.IsSimple) (i : Fin (m + 1)) : A.cut.σ (A.inC i) = M.σ (A.outC i) := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_left (List.nodup_finRange _) (inC_injective hA)
    (outC_injective hA) (inC_ne_outC hA) (List.mem_finRange i)]
theorem cut_σ_outC (hA : A.IsSimple) (i : Fin (m + 1)) : A.cut.σ (A.outC i) = M.σ (A.inC i) := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_right (List.nodup_finRange _) (inC_injective hA)
    (outC_injective hA) (inC_ne_outC hA) (List.mem_finRange i)]
lemma cut_σ_of_ne {z : D} (hz : ∀ i, z ≠ A.inC i ∧ z ≠ A.outC i) : A.cut.σ z = M.σ z := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_of_forall_ne _ _ _ _ (fun i _ => hz i)]
lemma onFace_α_inC (i : Fin (m + 1)) : A.OnFace (M.α (A.inC i)) := by
  induction i using Fin.cases with
  | zero => exact Or.inl A.face_α_inC_zero
  | succ j => exact Or.inr (Or.inr ⟨j, A.face_α_inC_succ j⟩)
lemma onFace_α_outC (i : Fin (m + 1)) : A.OnFace (M.α (A.outC i)) := by
  induction i using Fin.lastCases with
  | last => exact Or.inr (Or.inl A.face_α_outC_last)
  | cast j => exact Or.inr (Or.inr ⟨j, A.face_α_outC_castSucc j⟩)
lemma cut_face_σ_inC_eq_outC [Fintype D] (hA : A.IsSimple) (i : Fin (m + 1)) :
    A.cut.face (A.cut.σ (A.inC i)) = A.cut.face (A.cut.σ (A.outC i)) := by
  rw [← face_α_eq_face_σ, ← face_α_eq_face_σ, cut_α,
    cut_face_eq_bnd hA (onFace_α_inC i), cut_face_eq_bnd hA (onFace_α_outC i)]
theorem cut_connected [Fintype D] (hM : M.Connected) (hA : A.IsSimple) : A.cut.Connected := by
  have step : ∀ x y, (y = M.σ x ∨ y = M.α x) →
      Relation.ReflTransGen (fun x y => y = A.cut.σ x ∨ y = A.cut.α x) x y := by
    rintro x y (rfl | rfl)
    · by_cases hx : ∃ i, x = A.inC i ∨ x = A.outC i
      · obtain ⟨i, rfl | rfl⟩ := hx
        · rw [← cut_σ_outC hA i]
          exact Relation.ReflTransGen.head (Or.inl rfl)
            (reach_of_face_eq _ (cut_face_σ_inC_eq_outC hA i))
        · rw [← cut_σ_inC hA i]
          exact Relation.ReflTransGen.head (Or.inl rfl)
            (reach_of_face_eq _ (cut_face_σ_inC_eq_outC hA i).symm)
      · push_neg at hx
        exact Relation.ReflTransGen.single (Or.inl (cut_σ_of_ne hx).symm)
    · exact Relation.ReflTransGen.single (Or.inr rfl)
  intro d e
  induction hM d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.trans (step _ _ hxy)
theorem cut_isSphere [Fintype D] (hM : M.IsSphere) (hA : A.IsSimple) : A.cut.IsSphere :=
  ⟨cut_connected hM.1 hA, by rw [cut_euler hA, hM.2]⟩
lemma pairsAtVertices (A : M.VFArc bL bR m) : M.PairsAtVertices A.pairs := by
  intro p hp
  simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  exact A.same_vertex i
end VFArc
end GNW.CMap
end

-- === MOD 52: GNW.EmbeddingApex ===
section
open Equiv Function
namespace GNW.CMap
section Label
variable {α β : Type*} [Fintype α] [DecidableEq α]
theorem natCard_sameCycle_eq_range (f : Perm α) (g : α → β)
    (hinv : ∀ x, g (f x) = g x) (hfib : ∀ x y, g x = g y → f.SameCycle x y) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card (Set.range g) := by
  have hpow : ∀ n : ℕ, ∀ x, g ((f ^ n) x) = g x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Perm.mul_apply, hinv, ih]
  have hresp : ∀ x y, f.SameCycle x y → g x = g y := by
    intro x y h
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact (hpow n x).symm
  let F : Quotient (Perm.SameCycle.setoid f) → Set.range g :=
    Quotient.lift (fun x => ⟨g x, x, rfl⟩) (fun x y h => Subtype.ext (hresp x y h))
  refine Nat.card_eq_of_bijective F ⟨?_, ?_⟩
  · intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (hfib _ _ (congrArg Subtype.val hab))
  · rintro ⟨_, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩
theorem natCard_sameCycle_eq_of_surjective (f : Perm α) (g : α → β)
    (hinv : ∀ x, g (f x) = g x) (hfib : ∀ x y, g x = g y → f.SameCycle x y)
    (hsurj : Surjective g) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) = Nat.card β := by
  rw [natCard_sameCycle_eq_range f g hinv hfib, Set.range_eq_univ.2 hsurj, Nat.card_univ]
lemma label_eq_of_sameCycle {f : Perm α} {g : α → β} (hinv : ∀ x, g (f x) = g x) {x y : α}
    (h : f.SameCycle x y) : g x = g y := by
  have hpow : ∀ n : ℕ, ∀ x, g ((f ^ n) x) = g x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Perm.mul_apply, hinv, ih]
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
  exact (hpow n x).symm
lemma sameCycle_of_step {γ : Type*} [Fintype γ] [DecidableEq γ] {f : Perm α} {g : Perm γ}
    (ι : γ → α) (h : ∀ y, f.SameCycle (ι y) (ι (g y))) {y z : γ} (hyz : g.SameCycle y z) :
    f.SameCycle (ι y) (ι z) := by
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 hyz
  clear hyz
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (h _)
end Label
section SwapProd
variable {β ι : Type*} [DecidableEq β] (a b : ι → β)
public def swapProd (l : List ι) : Perm β := (l.map fun i => swap (a i) (b i)).prod
variable {a b}
lemma swapProd_cons (j : ι) (l : List ι) :
    swapProd a b (j :: l) = swap (a j) (b j) * swapProd a b l := by
  simp [swapProd]
lemma swapProd_apply_of_ne {l : List ι} {x : β} (hx : ∀ i ∈ l, x ≠ a i ∧ x ≠ b i) :
    swapProd a b l x = x := by
  induction l with
  | nil => simp [swapProd]
  | cons j l ih =>
    rw [swapProd_cons, Perm.mul_apply, ih (fun i hi => hx i (List.mem_cons_of_mem _ hi))]
    have := hx j List.mem_cons_self
    exact swap_apply_of_ne_of_ne this.1 this.2
variable (ha : Injective a) (hb : Injective b) (hab : ∀ i j, a i ≠ b j)
include ha hb hab
lemma swapProd_apply_left {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    swapProd a b l (a i) = b i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [swapProd_cons, Perm.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [swapProd_apply_of_ne (fun k hk => ⟨fun h => hl.1 (by rw [ha h]; exact hk), hab i k⟩),
        swap_apply_left]
    · rw [ih hl.2 ((List.mem_cons.1 hi).resolve_left hij)]
      exact swap_apply_of_ne_of_ne (fun h => hab j i h.symm) (fun h => hij (hb h))
lemma swapProd_apply_right {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    swapProd a b l (b i) = a i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [swapProd_cons, Perm.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [swapProd_apply_of_ne (fun k hk => ⟨fun h => hab k i h.symm,
          fun h => hl.1 (by rw [hb h]; exact hk)⟩), swap_apply_right]
    · rw [ih hl.2 ((List.mem_cons.1 hi).resolve_left hij)]
      exact swap_apply_of_ne_of_ne (fun h => hij (ha h)) (hab i j)
end SwapProd
public def apexRot (m : ℕ) : Perm (Fin (m + 1) × Bool) where
  toFun p := if p.2 then (p.1 - 1, true) else p
  invFun p := if p.2 then (p.1 + 1, true) else p
  left_inv p := by rcases p with ⟨i, _ | _⟩ <;> simp
  right_inv p := by rcases p with ⟨i, _ | _⟩ <;> simp
@[simp] lemma apexRot_true (m : ℕ) (i : Fin (m + 1)) : apexRot m (i, true) = (i - 1, true) := rfl
@[simp] lemma apexRot_false (m : ℕ) (i : Fin (m + 1)) : apexRot m (i, false) = (i, false) := rfl
public def apexFlip (m : ℕ) : Perm (Fin (m + 1) × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp
@[simp] lemma apexFlip_apply (m : ℕ) (p : Fin (m + 1) × Bool) : apexFlip m p = (p.1, !p.2) := rfl
variable {D : Type*} [DecidableEq D]
public def apexSwaps (m : ℕ) (c : Fin (m + 1) → D) : Perm (D ⊕ (Fin (m + 1) × Bool)) :=
  swapProd (fun i => Sum.inl (c i)) (fun i => Sum.inr (i, false)) (List.finRange (m + 1))
public def addApex (M : CMap D) (m : ℕ) (c : Fin (m + 1) → D) : CMap (D ⊕ (Fin (m + 1) × Bool)) where
  σ := Perm.sumCongr M.σ (apexRot m) * apexSwaps m c
  α := Perm.sumCongr M.α (apexFlip m)
  α_α := by rintro (d | ⟨i, b⟩) <;> simp
  α_ne := by rintro (d | ⟨i, b⟩) <;> simp [M.α_ne]
variable (M : CMap D) (m : ℕ) (c : Fin (m + 1) → D)
section Apply
variable {m c}
lemma apexSwaps_inl_c (hc : Injective c) (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inl (c i)) = Sum.inr (i, false) :=
  swapProd_apply_left (a := fun i => Sum.inl (c i)) (b := fun i => Sum.inr (i, false))
    (fun _ _ h => hc (Sum.inl_injective h)) (fun _ _ h => by simpa using h)
    (fun _ _ => Sum.inl_ne_inr) (List.nodup_finRange _) (List.mem_finRange i)
lemma apexSwaps_inr_false (hc : Injective c) (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inr (i, false)) = Sum.inl (c i) :=
  swapProd_apply_right (a := fun i => Sum.inl (c i)) (b := fun i => Sum.inr (i, false))
    (fun _ _ h => hc (Sum.inl_injective h)) (fun _ _ h => by simpa using h)
    (fun _ _ => Sum.inl_ne_inr) (List.nodup_finRange _) (List.mem_finRange i)
lemma apexSwaps_inl_of {d : D} (hd : ∀ i, d ≠ c i) : apexSwaps m c (Sum.inl d) = Sum.inl d :=
  swapProd_apply_of_ne (fun i _ => ⟨fun h => hd i (Sum.inl_injective h), Sum.inl_ne_inr⟩)
lemma apexSwaps_inr_true (i : Fin (m + 1)) :
    apexSwaps m c (Sum.inr (i, true)) = Sum.inr (i, true) :=
  swapProd_apply_of_ne (fun _ _ => ⟨Sum.inr_ne_inl, fun h => by simp at h⟩)
@[simp] lemma addApex_α_inl (d : D) : (M.addApex m c).α (Sum.inl d) = Sum.inl (M.α d) := rfl
@[simp] lemma addApex_α_inr (i : Fin (m + 1)) (b : Bool) :
    (M.addApex m c).α (Sum.inr (i, b)) = Sum.inr (i, !b) := rfl
lemma addApex_σ_inl_c (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inl (c i)) = Sum.inr (i, false) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inl_c hc i]
lemma addApex_σ_inl_of {d : D} (hd : ∀ i, d ≠ c i) :
    (M.addApex m c).σ (Sum.inl d) = Sum.inl (M.σ d) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inl_of hd]
lemma addApex_σ_inr_false (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inr (i, false)) = Sum.inl (M.σ (c i)) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inr_false hc i]
lemma addApex_σ_inr_true (i : Fin (m + 1)) :
    (M.addApex m c).σ (Sum.inr (i, true)) = Sum.inr (i - 1, true) := by
  simp [addApex, Perm.mul_apply, apexSwaps_inr_true i]
lemma addApex_φ_inl_αc (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inl (M.α (c i))) = Sum.inr (i, false) := by
  rw [φ_apply, addApex_α_inl, M.α_α', addApex_σ_inl_c M hc]
lemma addApex_φ_inl_of {d : D} (hd : ∀ i, d ≠ M.α (c i)) :
    (M.addApex m c).φ (Sum.inl d) = Sum.inl (M.φ d) := by
  rw [φ_apply, addApex_α_inl, addApex_σ_inl_of M, φ_apply]
  intro i h
  exact hd i (by rw [← h, M.α_α'])
lemma addApex_φ_inr_true (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inr (i, true)) = Sum.inl (M.σ (c i)) := by
  rw [φ_apply, addApex_α_inr, Bool.not_true, addApex_σ_inr_false M hc]
lemma addApex_φ_inr_false (i : Fin (m + 1)) :
    (M.addApex m c).φ (Sum.inr (i, false)) = Sum.inr (i - 1, true) := by
  rw [φ_apply, addApex_α_inr, Bool.not_false, addApex_σ_inr_true M]
end Apply
section VertexEdge
variable [Fintype D] {m}
lemma addApex_σ_sameCycle_true {c : Fin (m + 1) → D} (i j : Fin (m + 1)) :
    (M.addApex m c).σ.SameCycle (Sum.inr (i, true)) (Sum.inr (j, true)) := by
  have step : ∀ k : Fin (m + 1),
      (M.addApex m c).σ.SameCycle (Sum.inr (k, true)) (Sum.inr (k - 1, true)) := by
    intro k
    have := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inr (k, true))).apply_right
    rwa [addApex_σ_inr_true] at this
  have toZero : ∀ n : ℕ, ∀ k : Fin (m + 1), k.val = n →
      (M.addApex m c).σ.SameCycle (Sum.inr (k, true)) (Sum.inr (0, true)) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by ext; simpa using hk
      exact Perm.SameCycle.refl _ _
    | succ n ih =>
      intro k hk
      have hk0 : k ≠ 0 := fun h => by simp [h] at hk
      refine (step k).trans (ih _ ?_)
      simp [Fin.coe_sub_one, hk0, hk]
  exact (toZero _ i rfl).trans (toZero _ j rfl).symm
public def apexVLabel (c : Fin (m + 1) → D) : D ⊕ (Fin (m + 1) × Bool) → M.Vertex ⊕ Unit
  | Sum.inl d => Sum.inl (M.vert d)
  | Sum.inr (i, false) => Sum.inl (M.vert (c i))
  | Sum.inr (_, true) => Sum.inr ()
theorem addApex_numV {c : Fin (m + 1) → D} (hc : Injective c) :
    (M.addApex m c).numV = M.numV + 1 := by
  have hinv : ∀ x, M.apexVLabel c ((M.addApex m c).σ x) = M.apexVLabel c x := by
    rintro (d | ⟨i, _ | _⟩)
    · by_cases hd : ∃ i, d = c i
      · obtain ⟨i, rfl⟩ := hd
        rw [addApex_σ_inl_c M hc]; rfl
      · push_neg at hd
        rw [addApex_σ_inl_of M hd]
        simp [apexVLabel]
    · rw [addApex_σ_inr_false M hc]; simp [apexVLabel]
    · rw [addApex_σ_inr_true]; rfl
  have stepL : ∀ y : D, (M.addApex m c).σ.SameCycle (Sum.inl y) (Sum.inl (M.σ y)) := by
    intro y
    by_cases hy : ∃ i, y = c i
    · obtain ⟨i, rfl⟩ := hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right.apply_right
      rwa [addApex_σ_inl_c M hc, addApex_σ_inr_false M hc] at h
    · push_neg at hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl y)).apply_right
      rwa [addApex_σ_inl_of M hy] at h
  let base : M.Vertex ⊕ Unit → D ⊕ (Fin (m + 1) × Bool) := fun v =>
    match v with
    | Sum.inl v => Sum.inl v.out
    | Sum.inr _ => Sum.inr (0, true)
  have hl : ∀ d : D, (M.addApex m c).σ.SameCycle (Sum.inl d) (Sum.inl (M.vert d).out) :=
    fun d => sameCycle_of_step Sum.inl stepL ((M.vert_eq_iff _ _).1 (Quotient.out_eq _).symm)
  have hbase : ∀ x, (M.addApex m c).σ.SameCycle x (base (M.apexVLabel c x)) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact hl d
    · have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right
      rw [addApex_σ_inl_c M hc] at h
      exact h.symm.trans (hl (c i))
    · exact M.addApex_σ_sameCycle_true i 0
  have hfib : ∀ x y, M.apexVLabel c x = M.apexVLabel c y →
      (M.addApex m c).σ.SameCycle x y := by
    intro x y h
    have hy := hbase y
    rw [← h] at hy
    exact (hbase x).trans hy.symm
  have hsurj : Surjective (M.apexVLabel c) := by
    rintro (v | u)
    · exact ⟨Sum.inl v.out, congrArg Sum.inl (Quotient.out_eq v)⟩
    · exact ⟨Sum.inr (0, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).σ)) = Nat.card M.Vertex + 1
  rw [natCard_sameCycle_eq_of_surjective _ _ hinv hfib hsurj, Nat.card_sum, Nat.card_unique (α := Unit)]
public def apexELabel : D ⊕ (Fin (m + 1) × Bool) → M.Edge ⊕ Fin (m + 1)
  | Sum.inl d => Sum.inl (M.edge d)
  | Sum.inr (i, _) => Sum.inr i
theorem addApex_numE (c : Fin (m + 1) → D) : (M.addApex m c).numE = M.numE + (m + 1) := by
  have hinv : ∀ x, M.apexELabel ((M.addApex m c).α x) = M.apexELabel (m := m) x := by
    rintro (d | ⟨i, b⟩) <;> simp [apexELabel]
  have hl : ∀ d : D, (M.addApex m c).α.SameCycle (Sum.inl d) (Sum.inl (M.edge d).out) :=
    fun d => sameCycle_of_step Sum.inl (fun y => (Perm.SameCycle.refl _ _).apply_right)
      ((M.edge_eq_iff _ _).1 (Quotient.out_eq _).symm)
  let base : M.Edge ⊕ Fin (m + 1) → D ⊕ (Fin (m + 1) × Bool) := fun v =>
    match v with
    | Sum.inl e => Sum.inl e.out
    | Sum.inr i => Sum.inr (i, true)
  have hbase : ∀ x, (M.addApex m c).α.SameCycle x (base (M.apexELabel x)) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact hl d
    · exact (Perm.SameCycle.refl _ _).apply_right
    · exact Perm.SameCycle.refl _ _
  have hfib : ∀ x y, M.apexELabel (m := m) x = M.apexELabel y →
      (M.addApex m c).α.SameCycle x y := by
    intro x y h
    have hy := hbase y
    rw [← h] at hy
    exact (hbase x).trans hy.symm
  have hsurj : Surjective (M.apexELabel (m := m)) := by
    rintro (e | i)
    · exact ⟨Sum.inl e.out, congrArg Sum.inl (Quotient.out_eq e)⟩
    · exact ⟨Sum.inr (i, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).α)) = Nat.card M.Edge + (m + 1)
  rw [natCard_sameCycle_eq_of_surjective _ _ hinv hfib hsurj, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin]
end VertexEdge
theorem addApex_connected {m : ℕ} {c : Fin (m + 1) → D} (hc : Injective c) (hM : M.Connected) :
    (M.addApex m c).Connected := by
  intro x y
  have stepσ : ∀ x, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x ((M.addApex m c).σ x) :=
    fun x => Relation.ReflTransGen.single (Or.inl rfl)
  have stepα : ∀ x, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x ((M.addApex m c).α x) :=
    fun x => Relation.ReflTransGen.single (Or.inr rfl)
  have hinl : ∀ d e : D, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) (Sum.inl d) (Sum.inl e) := by
    intro d e
    have h := hM d e
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rcases hst with rfl | rfl
      · rename_i b _
        by_cases hb : ∃ i, b = c i
        · obtain ⟨i, rfl⟩ := hb
          have h1 := stepσ (Sum.inl (c i))
          rw [addApex_σ_inl_c M hc] at h1
          have h2 := stepσ (Sum.inr (i, false))
          rw [addApex_σ_inr_false M hc] at h2
          exact (ih.trans h1).trans h2
        · push_neg at hb
          have h1 := stepσ (Sum.inl b)
          rw [addApex_σ_inl_of M hb] at h1
          exact ih.trans h1
      · exact ih.trans (stepα _)
  have toInl : ∀ x, ∃ d, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) x (Sum.inl d) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact ⟨d, Relation.ReflTransGen.refl⟩
    · have h1 := stepσ (Sum.inr (i, false))
      rw [addApex_σ_inr_false M hc] at h1
      exact ⟨_, h1⟩
    · have h0 := stepα (Sum.inr (i, true))
      have h1 := stepσ (Sum.inr (i, false))
      rw [addApex_σ_inr_false M hc] at h1
      exact ⟨_, h0.trans h1⟩
  have fromInl : ∀ y, ∃ e, Relation.ReflTransGen
      (fun x y => y = (M.addApex m c).σ x ∨ y = (M.addApex m c).α x) (Sum.inl e) y := by
    rintro (d | ⟨i, _ | _⟩)
    · exact ⟨d, Relation.ReflTransGen.refl⟩
    · have h1 := stepσ (Sum.inl (c i))
      rw [addApex_σ_inl_c M hc] at h1
      exact ⟨_, h1⟩
    · have h1 := stepσ (Sum.inl (c i))
      rw [addApex_σ_inl_c M hc] at h1
      exact ⟨_, h1.trans (stepα _)⟩
  obtain ⟨d, hd⟩ := toInl x
  obtain ⟨e, he⟩ := fromInl y
  exact (hd.trans (hinl d e)).trans he
section Faces
variable [Fintype D] {m}
public def FirstHitAt (d : D) (j : Fin (m + 1)) (n : ℕ) : Prop :=
  (M.φ ^ n) d = M.α (c j) ∧ ∀ k < n, ∀ j', (M.φ ^ k) d ≠ M.α (c j')
public def FirstHit (d : D) (j : Fin (m + 1)) : Prop := ∃ n, M.FirstHitAt c d j n
variable {M c}
lemma FirstHitAt.unique (hc : Injective c) {d : D} {j₁ j₂ : Fin (m + 1)} {n₁ n₂ : ℕ}
    (h₁ : M.FirstHitAt c d j₁ n₁) (h₂ : M.FirstHitAt c d j₂ n₂) : j₁ = j₂ ∧ n₁ = n₂ := by
  have hn : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with h | h | h
    · exact absurd h₁.1 (h₂.2 n₁ h j₁)
    · exact h
    · exact absurd h₂.1 (h₁.2 n₂ h j₂)
  subst hn
  exact ⟨hc (M.α.injective (h₁.1.symm.trans h₂.1)), rfl⟩
lemma FirstHit.unique (hc : Injective c) {d : D} {j₁ j₂ : Fin (m + 1)}
    (h₁ : M.FirstHit c d j₁) (h₂ : M.FirstHit c d j₂) : j₁ = j₂ := by
  obtain ⟨_, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  exact (h₁.unique hc h₂).1
lemma firstHitAt_self (j : Fin (m + 1)) : M.FirstHitAt c (M.α (c j)) j 0 :=
  ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
lemma firstHitAt_succ_iff {d : D} (hd : ∀ j, d ≠ M.α (c j)) {j : Fin (m + 1)} {n : ℕ} :
    M.FirstHitAt c d j (n + 1) ↔ M.FirstHitAt c (M.φ d) j n := by
  have hp : ∀ k, (M.φ ^ (k + 1)) d = (M.φ ^ k) (M.φ d) := fun k => by
    rw [pow_succ, Perm.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← hp]; exact h1, fun k hk j' => by rw [← hp]; exact h2 (k + 1) (by omega) j'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [hp]; exact h1, fun k hk j' => ?_⟩
    rcases k with _ | k
    · simpa using hd j'
    · rw [hp]; exact h2 k (by omega) j'
lemma FirstHitAt.of_le {d₀ : D} {j : Fin (m + 1)} {n k : ℕ} (h : M.FirstHitAt c d₀ j n)
    (hk : k ≤ n) : M.FirstHitAt c ((M.φ ^ k) d₀) j (n - k) := by
  refine ⟨?_, fun t ht j' => ?_⟩
  · rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hk]; exact h.1
  · rw [← Perm.mul_apply, ← pow_add]; exact h.2 (t + k) (by omega) j'
lemma exists_firstHitAt {d : D} (h : ∃ n j, (M.φ ^ n) d = M.α (c j)) :
    ∃ j n, M.FirstHitAt c d j n := by
  classical
  obtain ⟨j, hj⟩ := Nat.find_spec h
  exact ⟨j, Nat.find h, hj, fun k hk j' hk' => Nat.find_min h hk ⟨j', hk'⟩⟩
lemma addApex_φ_pow_inl {d : D} (hd : ∀ n j, (M.φ ^ n) d ≠ M.α (c j)) (n : ℕ) :
    ((M.addApex m c).φ ^ n) (Sum.inl d) = Sum.inl ((M.φ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, addApex_φ_inl_of M (hd n), ← Perm.mul_apply, ← pow_succ']
lemma addApex_sameCycle_of_firstHit (hc : Injective c) {d : D} {j : Fin (m + 1)}
    (h : M.FirstHit c d j) : (M.addApex m c).φ.SameCycle (Sum.inl d) (Sum.inr (j, false)) := by
  obtain ⟨n, h1, h2⟩ := h
  have hk : ∀ k ≤ n, ((M.addApex m c).φ ^ k) (Sum.inl d) = Sum.inl ((M.φ ^ k) d) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkn
      rw [pow_succ', Perm.mul_apply, ih (by omega),
        addApex_φ_inl_of M (fun i => h2 k (by omega) i), ← Perm.mul_apply, ← pow_succ']
  exact sameCycle_iff_nat.2 ⟨n + 1, by
    rw [pow_succ', Perm.mul_apply, hk n le_rfl, h1, addApex_φ_inl_αc M hc]⟩
lemma addApex_sameCycle_inr_false (j : Fin (m + 1)) :
    (M.addApex m c).φ.SameCycle (Sum.inr (j, false)) (Sum.inr (j - 1, true)) := by
  have := (Perm.SameCycle.refl (M.addApex m c).φ (Sum.inr (j, false))).apply_right
  rwa [addApex_φ_inr_false] at this
variable (M c) in
open Classical in
public noncomputable def apexFLabel : D ⊕ (Fin (m + 1) × Bool) → M.Face ⊕ Fin (m + 1)
  | Sum.inl d => if h : ∃ j, M.FirstHit c d j then Sum.inr (h.choose - 1) else Sum.inl (M.face d)
  | Sum.inr (i, true) => Sum.inr i
  | Sum.inr (i, false) => Sum.inr (i - 1)
lemma apexFLabel_inl_of_firstHit (hc : Injective c) {d : D} {j : Fin (m + 1)}
    (h : M.FirstHit c d j) : M.apexFLabel c (Sum.inl d) = Sum.inr (j - 1) := by
  have hex : ∃ j, M.FirstHit c d j := ⟨j, h⟩
  rw [apexFLabel, dif_pos hex, hex.choose_spec.unique hc h]
lemma apexFLabel_inl_of_not {d : D} (h : ∀ j, ¬ M.FirstHit c d j) :
    M.apexFLabel c (Sum.inl d) = Sum.inl (M.face d) := by
  rw [apexFLabel, dif_neg (not_exists.2 h)]
@[simp] lemma apexFLabel_inr_true (i : Fin (m + 1)) :
    M.apexFLabel c (Sum.inr (i, true)) = Sum.inr i := rfl
@[simp] lemma apexFLabel_inr_false (i : Fin (m + 1)) :
    M.apexFLabel c (Sum.inr (i, false)) = Sum.inr (i - 1) := rfl
lemma apexFLabel_eq_inl {x : D ⊕ (Fin (m + 1) × Bool)} {F : M.Face}
    (h : M.apexFLabel c x = Sum.inl F) :
    ∃ d, x = Sum.inl d ∧ (∀ j, ¬ M.FirstHit c d j) ∧ M.face d = F := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hex : ∃ j, M.FirstHit c d j
    · rw [apexFLabel, dif_pos hex] at h; cases h
    · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at h
      exact ⟨d, rfl, not_exists.1 hex, Sum.inl_injective h⟩
  · cases h
  · cases h
lemma apexFLabel_φ (hc : Injective c) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))
    (x : D ⊕ (Fin (m + 1) × Bool)) :
    M.apexFLabel c ((M.addApex m c).φ x) = M.apexFLabel c x := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ j, d = M.α (c j)
    · obtain ⟨j, rfl⟩ := hd
      rw [addApex_φ_inl_αc M hc, apexFLabel_inl_of_firstHit hc ⟨0, firstHitAt_self j⟩,
        apexFLabel_inr_false]
    · push_neg at hd
      rw [addApex_φ_inl_of M hd]
      by_cases hex : ∃ j, M.FirstHit c (M.φ d) j
      · obtain ⟨j, n, hn⟩ := hex
        rw [apexFLabel_inl_of_firstHit hc ⟨n, hn⟩,
          apexFLabel_inl_of_firstHit hc ⟨n + 1, (firstHitAt_succ_iff hd).2 hn⟩]
      · have hex' : ∀ j, ¬ M.FirstHit c d j := by
          rintro j ⟨n, hn⟩
          rcases n with _ | n
          · exact hd j hn.1
          · exact hex ⟨j, n, (firstHitAt_succ_iff hd).1 hn⟩
        rw [apexFLabel_inl_of_not (not_exists.1 hex), apexFLabel_inl_of_not hex', face_φ]
  · rw [addApex_φ_inr_false, apexFLabel_inr_true, apexFLabel_inr_false]
  · rw [addApex_φ_inr_true M hc, apexFLabel_inl_of_firstHit hc (hseg i), apexFLabel_inr_true,
      add_sub_cancel_right]
lemma addApex_sameCycle_of_apexFLabel (hc : Injective c) {x : D ⊕ (Fin (m + 1) × Bool)}
    {i : Fin (m + 1)} (h : M.apexFLabel c x = Sum.inr i) :
    (M.addApex m c).φ.SameCycle x (Sum.inr (i, true)) := by
  rcases x with d | ⟨i', _ | _⟩
  · by_cases hex : ∃ j, M.FirstHit c d j
    · obtain ⟨j, hj⟩ := hex
      rw [apexFLabel_inl_of_firstHit hc hj] at h
      obtain rfl := Sum.inr_injective h
      exact (addApex_sameCycle_of_firstHit hc hj).trans (addApex_sameCycle_inr_false j)
    · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at h; cases h
  · rw [apexFLabel_inr_false] at h
    obtain rfl := Sum.inr_injective h
    exact addApex_sameCycle_inr_false i'
  · rw [apexFLabel_inr_true] at h
    obtain rfl := Sum.inr_injective h
    exact Perm.SameCycle.refl _ _
lemma addApex_sameCycle_of_apexFLabel_inl {x y : D ⊕ (Fin (m + 1) × Bool)}
    {F : M.Face} (hx : M.apexFLabel c x = Sum.inl F) (hy : M.apexFLabel c y = Sum.inl F) :
    (M.addApex m c).φ.SameCycle x y := by
  obtain ⟨d, rfl, hd, rfl⟩ := apexFLabel_eq_inl hx
  obtain ⟨e, rfl, -, he⟩ := apexFLabel_eq_inl hy
  have hnot : ∀ n j, (M.φ ^ n) d ≠ M.α (c j) := by
    intro n j h
    obtain ⟨j', n', h'⟩ := exists_firstHitAt (c := c) ⟨n, j, h⟩
    exact hd j' ⟨n', h'⟩
  obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 ((M.face_eq_iff d e).1 he.symm)
  exact sameCycle_iff_nat.2 ⟨n, addApex_φ_pow_inl hnot n⟩
theorem addApex_numF (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) :
    (M.addApex m c).numF = M.numF + m := by
  have hαB : ∀ j, M.face (M.α (c j)) = B := fun j => (M.cornerFace_eq (c j)).symm.trans (hB j)
  have hitB : ∀ d j, M.FirstHit c d j → M.face d = B := by
    rintro d j ⟨n, h1, -⟩
    rw [← hαB j, ← h1]
    exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
  have hfib : ∀ x y, M.apexFLabel c x = M.apexFLabel c y → (M.addApex m c).φ.SameCycle x y := by
    intro x y h
    rcases hx : M.apexFLabel c x with F | i
    · rw [hx] at h
      exact addApex_sameCycle_of_apexFLabel_inl hx h.symm
    · rw [hx] at h
      exact (addApex_sameCycle_of_apexFLabel hc hx).trans
        (addApex_sameCycle_of_apexFLabel hc h.symm).symm
  have hrange : Set.range (M.apexFLabel c) = {z | z ≠ Sum.inl B} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩ hx
      obtain ⟨d, rfl, hd, hdB⟩ := apexFLabel_eq_inl hx
      obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 ((M.face_eq_iff d (M.α (c 0))).1 (hdB.trans (hαB 0).symm))
      obtain ⟨j, n', h'⟩ := exists_firstHitAt (c := c) ⟨n, 0, hn⟩
      exact hd j ⟨n', h'⟩
    · intro hz
      rcases z with F | i
      · obtain ⟨d, rfl⟩ := M.face_surjective F
        have hd : ∀ j, ¬ M.FirstHit c d j := fun j h => hz (by rw [hitB d j h])
        exact ⟨Sum.inl d, apexFLabel_inl_of_not hd⟩
      · exact ⟨Sum.inr (i, true), rfl⟩
  show Nat.card (Quotient (Perm.SameCycle.setoid (M.addApex m c).φ)) = Nat.card M.Face + m
  rw [natCard_sameCycle_eq_range _ _ (apexFLabel_φ hc hseg) hfib, hrange, Set.coe_ofPred]
  have h := Nat.card_congr (Equiv.optionSubtypeNe (Sum.inl B : M.Face ⊕ Fin (m + 1)))
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_sum,
    Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin,
    ← Nat.card_eq_fintype_card] at h
  omega
theorem addApex_face_apex_iff (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c i)) (i + 1) n) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).φ.SameCycle (Sum.inr (i, true)) x ↔
      x = Sum.inr (i, true) ∨ x = Sum.inr (i + 1, false) ∨
        ∃ k ≤ n, x = Sum.inl ((M.φ ^ k) (M.σ (c i))) := by
  have hαB : ∀ j, M.face (M.α (c j)) = B := fun j => (M.cornerFace_eq (c j)).symm.trans (hB j)
  have hσB : ∀ j, M.face (M.σ (c j)) = B := hB
  constructor
  · intro h
    have hl := (label_eq_of_sameCycle (apexFLabel_φ hc hseg) h).symm
    rw [apexFLabel_inr_true] at hl
    rcases x with d | ⟨i', _ | _⟩
    · right; right
      by_cases hex : ∃ j, M.FirstHit c d j
      · obtain ⟨j, nd, hd1, hd2⟩ := hex
        rw [apexFLabel_inl_of_firstHit hc ⟨nd, hd1, hd2⟩] at hl
        have hj : j = i + 1 := by rw [← Sum.inr_injective hl, sub_add_cancel]
        subst hj
        have hdB : M.face d = B := by
          rw [← hαB (i + 1), ← hd1]
          exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
        have hex : ∃ s, ∃ j, (M.φ ^ s) (M.σ (c j)) = d := by
          obtain ⟨s, hs⟩ := sameCycle_iff_nat.1
            ((M.face_eq_iff (M.σ (c i)) d).1 ((hσB i).trans hdB.symm))
          exact ⟨s, i, hs⟩
        classical
        obtain ⟨j, hj⟩ := Nat.find_spec hex
        set s := Nat.find hex with hs_def
        have hmin : ∀ r < s, ∀ j', (M.φ ^ r) (M.σ (c j)) ≠ M.α (c j') := by
          intro r hr j' h
          have h1 : (M.φ ^ (r + 1)) (M.σ (c j)) = M.σ (c j') := by
            rw [pow_succ', Perm.mul_apply, h, φ_apply, M.α_α']
          have h2 : (M.φ ^ (s - (r + 1))) (M.σ (c j')) = d := by
            rw [← h1, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (show r + 1 ≤ s by omega), hj]
          exact Nat.find_min hex (show s - (r + 1) < s by omega) ⟨j', h2⟩
        have hfa : M.FirstHitAt c (M.σ (c j)) (i + 1) (s + nd) := by
          refine ⟨by rw [add_comm s nd, pow_add, Perm.mul_apply, hj, hd1], fun k hk j' => ?_⟩
          by_cases hks : k < s
          · exact hmin k hks j'
          · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hks)
            rw [add_comm s t, pow_add, Perm.mul_apply, hj]
            exact hd2 t (by omega) j'
        obtain ⟨nj, hnj⟩ := hseg j
        have hji : j = i := add_right_cancel (hfa.unique hc hnj).1.symm
        subst hji
        have := (hfa.unique hc hn).2
        exact ⟨s, by omega, by rw [hj]⟩
      · rw [apexFLabel_inl_of_not (not_exists.1 hex)] at hl; cases hl
    · right; left
      rw [apexFLabel_inr_false] at hl
      rw [← Sum.inr_injective hl, sub_add_cancel]
    · left
      rw [apexFLabel_inr_true] at hl
      rw [Sum.inr_injective hl]
  · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
    · exact Perm.SameCycle.refl _ _
    · exact (addApex_sameCycle_of_apexFLabel hc (by rw [apexFLabel_inr_false, add_sub_cancel_right])).symm
    · refine (addApex_sameCycle_of_apexFLabel hc ?_).symm
      rw [apexFLabel_inl_of_firstHit hc ⟨n - k, hn.of_le hk⟩, add_sub_cancel_right]
theorem addApex_face_inl_iff {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) {d : D}
    (hd : M.face d ≠ B) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).φ.SameCycle (Sum.inl d) x ↔ ∃ e, x = Sum.inl e ∧ M.φ.SameCycle d e := by
  have hnot : ∀ n j, (M.φ ^ n) d ≠ M.α (c j) := by
    intro n j h
    apply hd
    rw [← (M.cornerFace_eq (c j)).symm.trans (hB j), ← h]
    exact (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact ⟨_, addApex_φ_pow_inl hnot n, (Perm.SameCycle.refl _ _).pow_right⟩
  · rintro ⟨e, rfl, h⟩
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 h
    exact sameCycle_iff_nat.2 ⟨n, addApex_φ_pow_inl hnot n⟩
theorem addApex_euler (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : (M.addApex m c).euler = M.euler := by
  unfold euler
  rw [addApex_numV M hc, addApex_numE M c, addApex_numF hc hB hseg]
  push_cast
  ring
theorem addApex_isSphere (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (hM : M.IsSphere) :
    (M.addApex m c).IsSphere :=
  ⟨addApex_connected M hc hM.1, (addApex_euler hc hB hseg).trans hM.2⟩
theorem addApex_isTorus (hc : Injective c) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) (hM : M.IsTorus) :
    (M.addApex m c).IsTorus :=
  ⟨addApex_connected M hc hM.1, (addApex_euler hc hB hseg).trans hM.2⟩
end Faces
end GNW.CMap
end

-- === MOD 53: GNW.DiscBasic ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
public def degIn (F : Finset D) (v : M.Vertex) : ℕ := (F.filter fun d => M.vert d = v).card
public def FReach (F : Finset D) : M.Vertex → M.Vertex → Prop :=
  Relation.ReflTransGen fun v w => ∃ d ∈ F, M.vert d = v ∧ M.head d = w
end CMap
public structure Pairing (n : ℕ) where
  π : Fin n → Fin n
  invol : ∀ i, π (π i) = i
namespace Pairing
variable {n : ℕ} (P : Pairing n)
public def NonCrossing : Prop := ∀ i j : Fin n, i < j → j < P.π i → P.π i < P.π j → False
public def leaves : Finset (Fin n) :=
  Finset.univ.filter fun i => P.π i = i ∨ (P.π i).val = (i.val + 1) % n
end Pairing
public structure Disc {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D) where
  x0 : D
  n : ℕ
  sphere : M.IsSphere
  deg_ω : (Finset.univ.filter fun d => M.vert d = M.vert x0).card = n
  head_ne : ∀ d, M.vert d = M.vert x0 → M.head d ≠ M.vert x0
  term_inj : ∀ i j : Fin n, M.head ((M.σ ^ (i : ℕ)) x0) = M.head ((M.σ ^ (j : ℕ)) x0) → i = j
  noLoop : ∀ d, M.head d ≠ M.vert d
  noMulti : ∀ d e, M.vert d = M.vert e → M.head d = M.head e → d = e
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
public def ω : M.Vertex := M.vert K.x0
public def tDart (i : Fin K.n) : D := (M.σ ^ (i : ℕ)) K.x0
public def t (i : Fin K.n) : M.Vertex := M.head (K.tDart i)
public structure IsLinkage (P : Pairing K.n) (F : Finset D) : Prop where
  α_mem : ∀ d ∈ F, M.α d ∈ F
  avoid : ∀ d ∈ F, M.vert d ≠ K.ω
  deg_le : ∀ v, M.degIn F v ≤ 2
  deg_t : ∀ i, M.degIn F (K.t i) = if P.π i = i then 0 else 1
  deg_ne_one : ∀ v, (∀ i, v ≠ K.t i) → M.degIn F v ≠ 1
  conn : ∀ i, M.FReach F (K.t i) (K.t (P.π i))
  noCycle : ∀ d ∈ F, ∃ i, M.FReach F (M.vert d) (K.t i)
public def Sel (F : Finset D) (v : M.Vertex) : Prop := M.degIn F v ≠ 0 ∨ ∃ i, v = K.t i
public def IsDiscDart (d : D) : Prop := M.vert d ≠ K.ω ∧ M.head d ≠ K.ω
public def SameComp (F : Finset D) : M.Vertex → M.Vertex → Prop :=
  Relation.ReflTransGen fun v w => ∃ d, K.IsDiscDart d ∧ M.vert d = v ∧ M.head d = w ∧
    ¬ K.Sel F v ∧ ¬ K.Sel F w
public def attach (F : Finset D) (v : M.Vertex) : Set M.Vertex :=
  {u | K.Sel F u ∧ ∃ w d, K.SameComp F v w ∧ K.IsDiscDart d ∧ M.vert d = w ∧ M.head d = u}
public def IsTutte (F : Finset D) : Prop :=
  ∀ v, v ≠ K.ω → ¬ K.Sel F v → (K.attach F v).ncard ≤ 3
public def Spans (F : Finset D) : Prop := ∀ v, v ≠ K.ω → K.Sel F v
end Disc
end GNW
end

-- === MOD 54: GNW.DiscPG ===
section
open Classical
namespace GNW
public structure PDisc (V : Type*) (n : ℕ) where
  Γ : PGraph V
  ω : V
  t : Fin n → V
  ω_mem : ω ∈ Γ.verts
  t_adj : ∀ i, Γ.adj ω (t i)
  t_all : ∀ v, Γ.adj ω v → ∃ i, t i = v
  t_inj : Function.Injective t
  t_rot : ∀ i, Γ.rot ω (t i) = t (finRotate n i)
namespace PDisc
variable {V : Type*} {n : ℕ} (D : PDisc V n)
public def seg (i : Fin n) : Set V := {x | x ≠ D.ω ∧ D.Γ.OnFace (D.t i) D.ω x}
public def ReachOff (A : Set V) : V → V → Prop :=
  D.Γ.ReachIn {z | z ∈ D.Γ.verts ∧ z ≠ D.ω ∧ z ∉ A}
public structure Linkage (P : Pairing n) where
  path : Fin n → List V
  isPath : ∀ i, D.Γ.IsPathFT (path i) (D.t i) (D.t (P.π i))
  symm : ∀ i, path (P.π i) = (path i).reverse
  avoid : ∀ i, D.ω ∉ path i
  disj : ∀ i j, j ≠ i → j ≠ P.π i → List.Disjoint (path i) (path j)
variable {D}
public noncomputable def Linkage.sel {P : Pairing n} (L : D.Linkage P) : Finset V :=
  Finset.univ.biUnion fun i => (L.path i).toFinset
public noncomputable def Linkage.S {P : Pairing n} (L : D.Linkage P) : Finset V := insert D.ω L.sel
public def Linkage.IsTutte {P : Pairing n} (L : D.Linkage P) : Prop := D.Γ.IsTutte L.S
public def Linkage.Ctrl {P : Pairing n} (L : D.Linkage P) (i : Fin n) : Prop :=
  D.Γ.Controls L.S (D.seg i)
public def Linkage.CtrlLeaves {P : Pairing n} (L : D.Linkage P) : Prop :=
  ∀ i, P.π i = finRotate n i → L.Ctrl i
end PDisc
end GNW
end

-- === MOD 55: GNW.EmbeddingPGraph ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} (M : CMap D)
public structure IsSimple : Prop where
  head_ne : ∀ d, M.head d ≠ M.vert d
  eq_of_vert_head : ∀ d e, M.vert d = M.vert e → M.head d = M.head e → d = e
@[simp] lemma vert_α (d : D) : M.vert (M.α d) = M.head d := rfl
@[simp] lemma head_α (d : D) : M.head (M.α d) = M.vert d := by
  simp [head]
lemma vert_φ (d : D) : M.vert (M.φ d) = M.head d := by
  simp [φ_apply]
lemma vert_σ_pow (n : ℕ) (d : D) : M.vert ((M.σ ^ n) d) = M.vert d :=
  (M.vert_eq_iff _ _).2 ((Perm.SameCycle.refl _ d).pow_right).symm
lemma face_φ_pow (n : ℕ) (d : D) : M.face ((M.φ ^ n) d) = M.face d :=
  (M.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ d).pow_right).symm
lemma adj_vert_head (d : D) : M.Adj (M.vert d) (M.head d) := ⟨d, rfl, rfl⟩
variable {M}
namespace IsSimple
variable (hS : M.IsSimple)
include hS
lemma eq_of_adj {d : D} (h : M.Adj (M.vert d) (M.head d)) : h.choose = d :=
  hS.eq_of_vert_head _ _ h.choose_spec.1 h.choose_spec.2
lemma adj_irrefl (v : M.Vertex) : ¬ M.Adj v v := by
  rintro ⟨d, rfl, h⟩
  exact hS.head_ne d h
end IsSimple
lemma adj_symm {v u : M.Vertex} (h : M.Adj v u) : M.Adj u v := by
  obtain ⟨d, rfl, rfl⟩ := h
  exact ⟨M.α d, rfl, M.head_α d⟩
variable (M) in
open Classical in
public noncomputable def pRot (v u : M.Vertex) : M.Vertex :=
  if h : M.Adj v u then M.head (M.σ h.choose) else u
lemma pRot_of_not {v u : M.Vertex} (h : ¬ M.Adj v u) : M.pRot v u = u := by
  rw [pRot, dif_neg h]
lemma IsSimple.pRot_dart (hS : M.IsSimple) (d : D) :
    M.pRot (M.vert d) (M.head d) = M.head (M.σ d) := by
  rw [pRot, dif_pos (M.adj_vert_head d), hS.eq_of_adj]
lemma IsSimple.pRot_adj (hS : M.IsSimple) {v u : M.Vertex} (h : M.Adj v u) :
    M.Adj v (M.pRot v u) := by
  obtain ⟨d, rfl, rfl⟩ := h
  rw [hS.pRot_dart]
  exact ⟨M.σ d, M.vert_σ d, rfl⟩
lemma IsSimple.pRot_inj (hS : M.IsSimple) {v u w : M.Vertex} (hu : M.Adj v u) (hw : M.Adj v w)
    (h : M.pRot v u = M.pRot v w) : u = w := by
  obtain ⟨d, rfl, rfl⟩ := hu
  obtain ⟨e, he, rfl⟩ := hw
  rw [hS.pRot_dart, ← he, hS.pRot_dart] at h
  have : M.σ d = M.σ e := hS.eq_of_vert_head _ _ (by rw [M.vert_σ, M.vert_σ, he]) h
  rw [M.σ.injective this]
lemma IsSimple.pRot_iterate (hS : M.IsSimple) (d : D) (n : ℕ) :
    (M.pRot (M.vert d))^[n] (M.head d) = M.head ((M.σ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, ← M.vert_σ_pow n d, hS.pRot_dart, pow_succ', Perm.mul_apply]
lemma IsSimple.pRot_orbit [Finite D] (hS : M.IsSimple) {v u w : M.Vertex} (hu : M.Adj v u)
    (hw : M.Adj v w) : ∃ n, (M.pRot v)^[n] u = w := by
  obtain ⟨d, rfl, rfl⟩ := hu
  obtain ⟨e, he, rfl⟩ := hw
  obtain ⟨n, hn⟩ := ((M.vert_eq_iff d e).1 he.symm).exists_nat_pow_eq
  exact ⟨n, by rw [hS.pRot_iterate, hn]⟩
section Jordan
open Classical in
public noncomputable def pairSide (s : D → Prop) (u v : M.Vertex) : Bool :=
  if h : M.Adj u v then @decide (s h.choose) (Classical.dec _) else false
lemma IsSimple.pairSide_dart (hS : M.IsSimple) (s : D → Prop) (d : D) :
    M.pairSide s (M.vert d) (M.head d) = @decide (s d) (Classical.dec _) := by
  rw [pairSide, dif_pos (M.adj_vert_head d)]
  congr 1
  exact congrArg s (hS.eq_of_adj _)
lemma IsSimple.pairSide_dart_rev (hS : M.IsSimple) (s : D → Prop) (d : D) :
    M.pairSide s (M.head d) (M.vert d) = @decide (s (M.α d)) (Classical.dec _) := by
  have := hS.pairSide_dart s (M.α d)
  rwa [M.head_α] at this
theorem IsSimple.jordan [Fintype D] [DecidableEq D] (hS : M.IsSimple) (hs : M.IsSphere)
    (E : M.Vertex → M.Vertex → Prop) (hEs : ∀ {u v}, E u v → E v u) (hEadj : ∀ {u v}, E u v → M.Adj u v)
    (hEv : ∀ v, ∃ F : Finset M.Vertex, (∀ u, u ∈ F ↔ E v u) ∧ Even F.card) :
    ∃ s : M.Vertex → M.Vertex → Bool, (∀ {u v}, M.Adj u v → s v (M.pRot v u) = s u v) ∧
      (∀ {u v}, M.Adj u v → (s u v ≠ s v u ↔ E u v)) := by
  classical
  let Ed : Finset D := Finset.univ.filter fun d => E (M.vert d) (M.head d)
  have hmem : ∀ d, d ∈ Ed ↔ E (M.vert d) (M.head d) := fun d => by simp [Ed]
  have hEα : ∀ d ∈ Ed, M.α d ∈ Ed := by
    intro d hd
    rw [hmem] at hd ⊢
    rw [vert_α, head_α]
    exact hEs hd
  have hev : ∀ v, Even (Ed.filter fun d => M.vert d = v).card := by
    intro v
    obtain ⟨F, hF, hFe⟩ := hEv v
    convert hFe using 1
    refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, hmem] at hd
      rw [hF, ← hd.2]
      exact hd.1
    · intro d₁ h₁ d₂ h₂ h
      rw [Finset.mem_filter] at h₁ h₂
      exact hS.eq_of_vert_head _ _ (h₁.2.trans h₂.2.symm) h
    · intro u hu
      rw [hF] at hu
      obtain ⟨d, hd, rfl⟩ := hEadj hu
      refine ⟨d, ?_, rfl⟩
      rw [Finset.mem_filter, hmem, hd]
      exact ⟨hu, rfl⟩
  obtain ⟨s, hsφ, hsE⟩ := M.even_side hs Ed hEα hev
  refine ⟨M.pairSide s, ?_, ?_⟩
  · rintro _ _ ⟨d, rfl, rfl⟩
    have h1 : M.pRot (M.head d) (M.vert d) = M.head (M.φ d) := by
      have := hS.pRot_dart (M.α d)
      rwa [M.head_α] at this
    rw [h1, hS.pairSide_dart s d, ← M.vert_φ d, hS.pairSide_dart s (M.φ d)]
    simp only [decide_eq_decide]
    exact hsφ d
  · rintro _ _ ⟨d, rfl, rfl⟩
    rw [hS.pairSide_dart s d, hS.pairSide_dart_rev s d, ← hmem, hsE d]
    by_cases h1 : s d <;> by_cases h2 : s (M.α d) <;> simp [h1, h2]
end Jordan
section ToPGraph
variable [Fintype D] [DecidableEq D]
variable (M) in
public noncomputable def toPGraph (hS : M.IsSimple) (hs : M.IsSphere) : PGraph M.Vertex where
  verts := Finset.univ
  adj := M.Adj
  adj_symm := adj_symm
  adj_irrefl := hS.adj_irrefl
  adj_mem := fun _ => Finset.mem_univ _
  rot := M.pRot
  rot_adj := hS.pRot_adj
  rot_inj := hS.pRot_inj
  rot_orbit := hS.pRot_orbit
  jordan := by
    intro E hEs hEadj hEv
    exact hS.jordan hs E hEs hEadj fun v =>
      ⟨_, fun u => by simp, hEv v⟩
variable (hS : M.IsSimple) (hs : M.IsSphere)
@[simp] lemma toPGraph_verts : (M.toPGraph hS hs).verts = Finset.univ := rfl
@[simp] lemma toPGraph_adj : (M.toPGraph hS hs).adj = M.Adj := rfl
@[simp] lemma toPGraph_rot : (M.toPGraph hS hs).rot = M.pRot := rfl
lemma toPGraph_card_verts : (M.toPGraph hS hs).verts.card = M.numV := by
  rw [toPGraph_verts, Finset.card_univ, numV, Nat.card_eq_fintype_card]
lemma toPGraph_rot_dart (d : D) :
    (M.toPGraph hS hs).rot (M.vert d) (M.head d) = M.head (M.σ d) := hS.pRot_dart d
open Classical in
lemma toPGraph_degree (v : M.Vertex) :
    ((M.toPGraph hS hs).verts.filter fun u => (M.toPGraph hS hs).adj v u).card =
      (Finset.univ.filter fun d => M.vert d = v).card := by
  symm
  refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    rw [toPGraph_verts, toPGraph_adj, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, d, hd.2, rfl⟩
  · intro d₁ h₁ d₂ h₂ h
    rw [Finset.mem_filter] at h₁ h₂
    exact hS.eq_of_vert_head _ _ (h₁.2.trans h₂.2.symm) h
  · intro u hu
    rw [toPGraph_verts, toPGraph_adj, Finset.mem_filter] at hu
    obtain ⟨d, hd, rfl⟩ := hu.2
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, rfl⟩
theorem toPGraph_connected : (M.toPGraph hS hs).Connected := by
  rintro u - v -
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨e, rfl⟩ := M.vert_surjective v
  induction hs.1 d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    rcases hxy with rfl | rfl
    · rwa [M.vert_σ]
    · refine ih.tail ⟨M.adj_vert_head _, ?_, ?_⟩ <;> simp
end ToPGraph
section Faces
variable (M) in
public def dartPair (d : D) : M.Vertex × M.Vertex := (M.vert d, M.head d)
@[simp] lemma dartPair_fst (d : D) : (M.dartPair d).1 = M.vert d := rfl
@[simp] lemma dartPair_snd (d : D) : (M.dartPair d).2 = M.head d := rfl
lemma IsSimple.dartPair_injective (hS : M.IsSimple) : Injective M.dartPair := fun d e h =>
  hS.eq_of_vert_head d e (congrArg Prod.fst h) (congrArg Prod.snd h)
lemma adj_iff_exists_dartPair {u v : M.Vertex} : M.Adj u v ↔ ∃ d, M.dartPair d = (u, v) := by
  constructor
  · rintro ⟨d, rfl, rfl⟩; exact ⟨d, rfl⟩
  · rintro ⟨d, h⟩
    exact ⟨d, congrArg Prod.fst h, congrArg Prod.snd h⟩
lemma dartPair_α (d : D) : M.dartPair (M.α d) = (M.head d, M.vert d) := by
  simp [dartPair]
lemma IsSimple.dartPair_φ (hS : M.IsSimple) (d : D) :
    M.dartPair (M.φ d) = ((M.dartPair d).2, M.pRot (M.dartPair d).2 (M.dartPair d).1) := by
  have := hS.pRot_dart (M.α d)
  rw [M.head_α] at this
  simp only [dartPair, M.vert_φ, Prod.mk.injEq, true_and]
  rw [← M.vert_α d, this, φ_apply]
variable [Fintype D] [DecidableEq D] (hS : M.IsSimple) (hs : M.IsSphere)
theorem toPGraph_dartSeq (d : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = M.dartPair ((M.φ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PGraph.dartSeq, ih, pow_succ', Perm.mul_apply, hS.dartPair_φ]
    rfl
theorem toPGraph_faceSeq (d : D) (n : ℕ) :
    (M.toPGraph hS hs).faceSeq (M.vert d) (M.head d) n = M.vert ((M.φ ^ n) d) := by
  rw [PGraph.faceSeq, toPGraph_dartSeq]
  rfl
theorem toPGraph_dartSeq_eq_iff (d e : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = M.dartPair e ↔ (M.φ ^ n) d = e := by
  rw [toPGraph_dartSeq]
  exact hS.dartPair_injective.eq_iff
theorem toPGraph_dartSeq_eq_self_iff (d : D) (n : ℕ) :
    (M.toPGraph hS hs).dartSeq (M.vert d) (M.head d) n = (M.vert d, M.head d) ↔
      (M.φ ^ n) d = d :=
  toPGraph_dartSeq_eq_iff hS hs d d n
theorem toPGraph_dartOnFace_iff (d : D) (a b : M.Vertex) :
    (M.toPGraph hS hs).DartOnFace (M.vert d) (M.head d) a b ↔
      ∃ e, M.face e = M.face d ∧ M.vert e = a ∧ M.head e = b := by
  constructor
  · rintro ⟨n, hn⟩
    rw [toPGraph_dartSeq] at hn
    exact ⟨(M.φ ^ n) d, M.face_φ_pow n d, congrArg Prod.fst hn, congrArg Prod.snd hn⟩
  · rintro ⟨e, he, rfl, rfl⟩
    obtain ⟨n, hn⟩ := ((M.face_eq_iff d e).1 he.symm).exists_nat_pow_eq
    exact ⟨n, by rw [toPGraph_dartSeq, hn]; rfl⟩
theorem toPGraph_onFace_iff (d : D) (x : M.Vertex) :
    (M.toPGraph hS hs).OnFace (M.vert d) (M.head d) x ↔ ∃ e, M.face e = M.face d ∧ M.vert e = x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [toPGraph_faceSeq] at hn
    exact ⟨(M.φ ^ n) d, M.face_φ_pow n d, hn⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨n, hn⟩ := ((M.face_eq_iff d e).1 he.symm).exists_nat_pow_eq
    exact ⟨n, by rw [toPGraph_faceSeq, hn]⟩
theorem toPGraph_dartOnFace_dart_iff (d e : D) :
    (M.toPGraph hS hs).DartOnFace (M.vert d) (M.head d) (M.vert e) (M.head e) ↔
      M.face e = M.face d := by
  rw [toPGraph_dartOnFace_iff]
  constructor
  · rintro ⟨e', he', h1, h2⟩
    rw [← hS.eq_of_vert_head _ _ h1 h2]; exact he'
  · intro h; exact ⟨e, h, rfl, rfl⟩
end Faces
section Apex
variable (M) [Fintype D] [DecidableEq D] {m : ℕ} {c : Fin (m + 1) → D}
omit [Fintype D] [DecidableEq D] in
lemma vert_out (v : M.Vertex) : M.vert v.out = v := Quotient.out_eq v
lemma injective_of_vert_comp (hcv : Injective fun i => M.vert (c i)) : Injective c :=
  fun i j h => hcv (by simp only [h])
lemma apexVLabel_σ (hc : Injective c) (x : D ⊕ (Fin (m + 1) × Bool)) :
    M.apexVLabel c ((M.addApex m c).σ x) = M.apexVLabel c x := by
  rcases x with d | ⟨i, _ | _⟩
  · by_cases hd : ∃ i, d = c i
    · obtain ⟨i, rfl⟩ := hd
      rw [addApex_σ_inl_c M hc]; rfl
    · push_neg at hd
      rw [addApex_σ_inl_of M hd]
      simp [apexVLabel]
  · rw [addApex_σ_inr_false M hc]; simp [apexVLabel]
  · rw [addApex_σ_inr_true]; rfl
lemma addApex_sameCycle_of_apexVLabel (hc : Injective c) {x y : D ⊕ (Fin (m + 1) × Bool)}
    (h : M.apexVLabel c x = M.apexVLabel c y) : (M.addApex m c).σ.SameCycle x y := by
  have stepL : ∀ y : D, (M.addApex m c).σ.SameCycle (Sum.inl y) (Sum.inl (M.σ y)) := by
    intro y
    by_cases hy : ∃ i, y = c i
    · obtain ⟨i, rfl⟩ := hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right.apply_right
      rwa [addApex_σ_inl_c M hc, addApex_σ_inr_false M hc] at h
    · push_neg at hy
      have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl y)).apply_right
      rwa [addApex_σ_inl_of M hy] at h
  let base : M.Vertex ⊕ Unit → D ⊕ (Fin (m + 1) × Bool) := fun v =>
    match v with
    | Sum.inl v => Sum.inl v.out
    | Sum.inr _ => Sum.inr (0, true)
  have hl : ∀ d : D, (M.addApex m c).σ.SameCycle (Sum.inl d) (Sum.inl (M.vert d).out) :=
    fun d => sameCycle_of_step Sum.inl stepL ((M.vert_eq_iff _ _).1 (Quotient.out_eq _).symm)
  have hbase : ∀ x, (M.addApex m c).σ.SameCycle x (base (M.apexVLabel c x)) := by
    rintro (d | ⟨i, _ | _⟩)
    · exact hl d
    · have h := (Perm.SameCycle.refl (M.addApex m c).σ (Sum.inl (c i))).apply_right
      rw [addApex_σ_inl_c M hc] at h
      exact h.symm.trans (hl (c i))
    · exact M.addApex_σ_sameCycle_true i 0
  have hy := hbase y
  rw [← h] at hy
  exact (hbase x).trans hy.symm
theorem addApex_vert_eq_iff (hc : Injective c) (x y : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).vert x = (M.addApex m c).vert y ↔ M.apexVLabel c x = M.apexVLabel c y := by
  rw [vert_eq_iff]
  exact ⟨label_eq_of_sameCycle (M.apexVLabel_σ hc), M.addApex_sameCycle_of_apexVLabel hc⟩
theorem addApex_isSimple (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i)) :
    (M.addApex m c).IsSimple := by
  have hc := M.injective_of_vert_comp hcv
  refine ⟨fun x => ?_, fun x y h1 h2 => ?_⟩
  · rw [head, Ne, M.addApex_vert_eq_iff hc]
    rcases x with d | ⟨i, _ | _⟩
    · simpa [apexVLabel] using hS.head_ne d
    · simp [apexVLabel]
    · simp [apexVLabel]
  · rw [head, head, M.addApex_vert_eq_iff hc] at h2
    rw [M.addApex_vert_eq_iff hc] at h1
    rcases x with d | ⟨i, _ | _⟩ <;> rcases y with e | ⟨j, _ | _⟩ <;>
      simp [apexVLabel] at h1 h2 ⊢
    · exact hS.eq_of_vert_head d e h1 h2
    · exact hcv h1
    · exact hcv h2
variable (m c) in
public def apexVertex : (M.addApex m c).Vertex := (M.addApex m c).vert (Sum.inr (0, true))
variable (c) in
public noncomputable def apexIncl (v : M.Vertex) : (M.addApex m c).Vertex :=
  (M.addApex m c).vert (Sum.inl v.out)
lemma addApex_vert_inr_true (j : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (j, true)) = M.apexVertex m c :=
  ((M.addApex m c).vert_eq_iff _ _).2 (M.addApex_σ_sameCycle_true j 0)
lemma addApex_vert_inr_false (hc : Injective c) (j : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (j, false)) = (M.addApex m c).vert (Sum.inl (c j)) := by
  rw [← addApex_σ_inl_c M hc j, vert_σ]
lemma addApex_vert_inl (hc : Injective c) (d : D) :
    (M.addApex m c).vert (Sum.inl d) = M.apexIncl c (M.vert d) := by
  rw [apexIncl, M.addApex_vert_eq_iff hc]
  simp only [apexVLabel, vert_out]
lemma addApex_head_inl (hc : Injective c) (d : D) :
    (M.addApex m c).head (Sum.inl d) = M.apexIncl c (M.head d) := by
  rw [head, addApex_α_inl, addApex_vert_inl M hc, vert_α]
lemma addApex_head_inr_true (hc : Injective c) (j : Fin (m + 1)) :
    (M.addApex m c).head (Sum.inr (j, true)) = M.apexIncl c (M.vert (c j)) := by
  rw [head, addApex_α_inr, Bool.not_true, addApex_vert_inr_false M hc, addApex_vert_inl M hc]
lemma addApex_head_inr_false (j : Fin (m + 1)) :
    (M.addApex m c).head (Sum.inr (j, false)) = M.apexVertex m c := by
  rw [head, addApex_α_inr, Bool.not_false, addApex_vert_inr_true]
lemma apexIncl_injective (hc : Injective c) : Injective (M.apexIncl c) := by
  intro u v h
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨e, rfl⟩ := M.vert_surjective v
  rw [← addApex_vert_inl M hc, ← addApex_vert_inl M hc, M.addApex_vert_eq_iff hc] at h
  simpa [apexVLabel] using h
lemma apexIncl_ne_apexVertex (hc : Injective c) (v : M.Vertex) :
    M.apexIncl c v ≠ M.apexVertex m c := by
  rw [apexIncl, apexVertex, Ne, M.addApex_vert_eq_iff hc]
  simp [apexVLabel]
lemma eq_apexVertex_or_apexIncl (hc : Injective c) (x : (M.addApex m c).Vertex) :
    x = M.apexVertex m c ∨ ∃ v, x = M.apexIncl c v := by
  obtain ⟨y, rfl⟩ := (M.addApex m c).vert_surjective x
  rcases y with d | ⟨i, _ | _⟩
  · exact Or.inr ⟨_, addApex_vert_inl M hc d⟩
  · exact Or.inr ⟨_, (addApex_vert_inr_false M hc i).trans (addApex_vert_inl M hc _)⟩
  · exact Or.inl (addApex_vert_inr_true M i)
lemma addApex_vert_eq_apexVertex_iff (hc : Injective c) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).vert x = M.apexVertex m c ↔ ∃ j, x = Sum.inr (j, true) := by
  rw [apexVertex, M.addApex_vert_eq_iff hc]
  rcases x with d | ⟨i, _ | _⟩ <;> simp [apexVLabel]
theorem addApex_adj_apexIncl_iff (hc : Injective c) (u v : M.Vertex) :
    (M.addApex m c).Adj (M.apexIncl c u) (M.apexIncl c v) ↔ M.Adj u v := by
  constructor
  · rintro ⟨x, hx, hy⟩
    rcases x with d | ⟨i, _ | _⟩
    · rw [addApex_vert_inl M hc] at hx
      rw [addApex_head_inl M hc] at hy
      exact ⟨d, apexIncl_injective M hc hx, apexIncl_injective M hc hy⟩
    · rw [addApex_head_inr_false] at hy
      exact absurd hy.symm (apexIncl_ne_apexVertex M hc v)
    · rw [addApex_vert_inr_true] at hx
      exact absurd hx.symm (apexIncl_ne_apexVertex M hc u)
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨Sum.inl d, addApex_vert_inl M hc d, addApex_head_inl M hc d⟩
theorem addApex_adj_apexVertex_iff (hc : Injective c) (x : (M.addApex m c).Vertex) :
    (M.addApex m c).Adj (M.apexVertex m c) x ↔ ∃ j, x = M.apexIncl c (M.vert (c j)) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc y).1 hy
    exact ⟨j, addApex_head_inr_true M hc j⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Sum.inr (j, true), addApex_vert_inr_true M j, addApex_head_inr_true M hc j⟩
variable (c) in
public noncomputable def apexEnd (i : Fin (m + 1)) : (M.addApex m c).Vertex :=
  M.apexIncl c (M.vert (c (-i)))
lemma apexEnd_dart (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (-i, true)) = M.apexVertex m c ∧
      (M.addApex m c).head (Sum.inr (-i, true)) = M.apexEnd c i :=
  ⟨addApex_vert_inr_true M _, addApex_head_inr_true M hc _⟩
lemma apexEnd_dart_rev (hc : Injective c) (i : Fin (m + 1)) :
    (M.addApex m c).vert (Sum.inr (-i, false)) = M.apexEnd c i ∧
      (M.addApex m c).head (Sum.inr (-i, false)) = M.apexVertex m c :=
  ⟨(addApex_vert_inr_false M hc _).trans (addApex_vert_inl M hc _), addApex_head_inr_false M _⟩
public noncomputable def apexPDisc (hS : M.IsSimple) (hs : M.IsSphere)
    (hcv : Injective fun i => M.vert (c i)) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : PDisc (M.addApex m c).Vertex (m + 1) where
  Γ := (M.addApex m c).toPGraph (M.addApex_isSimple hS hcv)
    (addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs)
  ω := M.apexVertex m c
  t := M.apexEnd c
  ω_mem := Finset.mem_univ _
  t_adj i := by
    have h := apexEnd_dart M (M.injective_of_vert_comp hcv) i
    exact ⟨_, h.1, h.2⟩
  t_all v h := by
    have hc := M.injective_of_vert_comp hcv
    obtain ⟨j, rfl⟩ := (addApex_adj_apexVertex_iff M hc v).1 h
    exact ⟨-j, by rw [apexEnd, neg_neg]⟩
  t_inj i j h := by
    have hc := M.injective_of_vert_comp hcv
    exact neg_injective (hcv (apexIncl_injective M hc h))
  t_rot i := by
    have hc := M.injective_of_vert_comp hcv
    change (M.addApex m c).pRot _ _ = _
    obtain ⟨h1, h2⟩ := apexEnd_dart M hc i
    rw [← h1, ← h2, (M.addApex_isSimple hS hcv).pRot_dart, addApex_σ_inr_true,
      addApex_head_inr_true M hc, finRotate_apply, apexEnd]
    congr 3
    abel
section ApexRot
variable {M} (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i))
include hS hcv
theorem addApex_pRot_incl {d : D} (hd : ∀ j, d ≠ c j) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert d)) (M.apexIncl c (M.head d)) =
      M.apexIncl c (M.pRot (M.vert d) (M.head d)) := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inl_of M hd, addApex_head_inl M hc, hS.pRot_dart]
theorem addApex_pRot_incl_c (j : Fin (m + 1)) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert (c j))) (M.apexIncl c (M.head (c j))) =
      M.apexVertex m c := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inl_c M hc, addApex_head_inr_false]
theorem addApex_pRot_apexVertex (j : Fin (m + 1)) :
    (M.addApex m c).pRot (M.apexIncl c (M.vert (c j))) (M.apexVertex m c) =
      M.apexIncl c (M.head (M.σ (c j))) := by
  have hc := M.injective_of_vert_comp hcv
  have h1 : (M.addApex m c).vert (Sum.inr (j, false)) = M.apexIncl c (M.vert (c j)) :=
    (addApex_vert_inr_false M hc j).trans (addApex_vert_inl M hc _)
  rw [← h1, ← addApex_head_inr_false M j, (M.addApex_isSimple hS hcv).pRot_dart,
    addApex_σ_inr_false M hc, addApex_head_inl M hc]
end ApexRot
theorem addApex_onFace_of_ne (hS : M.IsSimple) (hcv : Injective fun i => M.vert (c i))
    (hs : (M.addApex m c).IsSphere) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) {d : D}
    (hd : M.face d ≠ B) (x : (M.addApex m c).Vertex) :
    ((M.addApex m c).toPGraph (M.addApex_isSimple hS hcv) hs).OnFace
        (M.apexIncl c (M.vert d)) (M.apexIncl c (M.head d)) x ↔
      ∃ e, M.face e = M.face d ∧ M.apexIncl c (M.vert e) = x := by
  have hc := M.injective_of_vert_comp hcv
  rw [← addApex_vert_inl M hc, ← addApex_head_inl M hc, toPGraph_onFace_iff]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [face_eq_iff] at he'
    obtain ⟨e, rfl, he⟩ := (addApex_face_inl_iff hB hd e').1 he'.symm
    exact ⟨e, ((M.face_eq_iff _ _).2 he).symm, (addApex_vert_inl M hc e).symm⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨Sum.inl e, ?_, addApex_vert_inl M hc e⟩
    rw [face_eq_iff]
    exact ((addApex_face_inl_iff hB hd _).2 ⟨e, rfl, (M.face_eq_iff _ _).1 he.symm⟩).symm
section ApexPDisc
variable (hS : M.IsSimple) (hs : M.IsSphere) (hcv : Injective fun i => M.vert (c i))
  {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))
@[simp] lemma apexPDisc_ω : (M.apexPDisc hS hs hcv hB hseg).ω = M.apexVertex m c := rfl
@[simp] lemma apexPDisc_t : (M.apexPDisc hS hs hcv hB hseg).t = M.apexEnd c := rfl
@[simp] lemma apexPDisc_Γ : (M.apexPDisc hS hs hcv hB hseg).Γ =
    (M.addApex m c).toPGraph (M.addApex_isSimple hS hcv)
      (addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs) := rfl
theorem apexPDisc_seg (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c (-i - 1))) (-i) n) (x : (M.addApex m c).Vertex) :
    x ∈ (M.apexPDisc hS hs hcv hB hseg).seg i ↔
      x = M.apexEnd c i ∨ ∃ k ≤ n, x = M.apexIncl c (M.vert ((M.φ ^ k) (M.σ (c (-i - 1))))) := by
  have hc := M.injective_of_vert_comp hcv
  have hj : -i - 1 + 1 = -i := sub_add_cancel _ _
  have hn' : M.FirstHitAt c (M.σ (c (-i - 1))) (-i - 1 + 1) n := by rw [hj]; exact hn
  have hface := addApex_face_apex_iff (M := M) hc hB hseg (-i - 1) hn'
  obtain ⟨h1, h2⟩ := apexEnd_dart_rev M hc i
  simp only [PDisc.seg, Set.mem_ofPred_eq, apexPDisc_ω, apexPDisc_t, apexPDisc_Γ]
  rw [← h1, ← h2, toPGraph_onFace_iff, h2]
  have hsame : ∀ e, (M.addApex m c).face e = (M.addApex m c).face (Sum.inr (-i, false)) ↔
      (M.addApex m c).φ.SameCycle (Sum.inr (-i - 1, true)) e := by
    intro e
    have h0 : (M.addApex m c).φ.SameCycle (Sum.inr (-i - 1, true)) (Sum.inr (-i, false)) := by
      have := (hface (Sum.inr (-i - 1 + 1, false))).2 (Or.inr (Or.inl rfl))
      rwa [hj] at this
    rw [face_eq_iff]
    exact ⟨fun h => h0.trans h.symm, fun h => (h0.symm.trans h).symm⟩
  simp only [hsame, hface]
  constructor
  · rintro ⟨hx, e, he, rfl⟩
    rcases he with rfl | rfl | ⟨k, hk, rfl⟩
    · exact absurd (addApex_vert_inr_true M _) hx
    · left; rw [hj]
    · right; exact ⟨k, hk, addApex_vert_inl M hc _⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨fun h => ?_, Sum.inr (-i - 1 + 1, false), Or.inr (Or.inl rfl), by rw [hj]⟩
      exact apexIncl_ne_apexVertex M hc (M.vert (c (-i))) (h1.symm.trans h)
    · exact ⟨apexIncl_ne_apexVertex M hc _, _, Or.inr (Or.inr ⟨k, hk, rfl⟩),
        addApex_vert_inl M hc _⟩
end ApexPDisc
section ApexDisc
open Fin.NatCast
lemma addApex_σ_pow_inr_true (k : ℕ) (j : Fin (m + 1)) :
    ((M.addApex m c).σ ^ k) (Sum.inr (j, true)) = Sum.inr (j - (k : Fin (m + 1)), true) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, addApex_σ_inr_true, Nat.cast_succ, sub_sub]
lemma addApex_card_apexVertex (hc : Injective c) :
    (Finset.univ.filter fun d => (M.addApex m c).vert d = M.apexVertex m c).card = m + 1 := by
  have h : (Finset.univ : Finset (Fin (m + 1))).card =
      (Finset.univ.filter fun d => (M.addApex m c).vert d = M.apexVertex m c).card := by
    refine Finset.card_bij (fun j _ => Sum.inr (j, true)) ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, addApex_vert_inr_true M j⟩
    · intro j₁ _ j₂ _ h
      simpa using h
    · intro x hx
      obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc x).1 (Finset.mem_filter.1 hx).2
      exact ⟨j, Finset.mem_univ _, rfl⟩
  rw [← h, Finset.card_univ, Fintype.card_fin]
public noncomputable def apexDisc (hS : M.IsSimple) (hs : M.IsSphere)
    (hcv : Injective fun i => M.vert (c i)) {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B)
    (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1)) : Disc (M.addApex m c) where
  x0 := Sum.inr (0, true)
  n := m + 1
  sphere := addApex_isSphere (M.injective_of_vert_comp hcv) hB hseg hs
  deg_ω := M.addApex_card_apexVertex (M.injective_of_vert_comp hcv)
  head_ne d hd := by
    have hc := M.injective_of_vert_comp hcv
    obtain ⟨j, rfl⟩ := (addApex_vert_eq_apexVertex_iff M hc d).1 hd
    rw [addApex_head_inr_true M hc]
    exact apexIncl_ne_apexVertex M hc _
  term_inj i j h := by
    have hc := M.injective_of_vert_comp hcv
    rw [addApex_σ_pow_inr_true, addApex_σ_pow_inr_true, Fin.cast_val_eq_self,
      Fin.cast_val_eq_self, addApex_head_inr_true M hc, addApex_head_inr_true M hc] at h
    exact sub_right_injective (hcv (apexIncl_injective M hc h))
  noLoop := (M.addApex_isSimple hS hcv).head_ne
  noMulti := (M.addApex_isSimple hS hcv).eq_of_vert_head
variable (hS : M.IsSimple) (hs : M.IsSphere) (hcv : Injective fun i => M.vert (c i))
  {B : M.Face} (hB : ∀ i, M.cornerFace (c i) = B) (hseg : ∀ i, M.FirstHit c (M.σ (c i)) (i + 1))
@[simp] lemma apexDisc_x0 : (M.apexDisc hS hs hcv hB hseg).x0 = Sum.inr (0, true) := rfl
@[simp] lemma apexDisc_n : (M.apexDisc hS hs hcv hB hseg).n = m + 1 := rfl
lemma apexDisc_ω : (M.apexDisc hS hs hcv hB hseg).ω = M.apexVertex m c := rfl
theorem apexDisc_tDart (i : Fin (m + 1)) :
    (M.apexDisc hS hs hcv hB hseg).tDart i = Sum.inr (-i, true) := by
  change ((M.addApex m c).σ ^ (i : ℕ)) (Sum.inr (0, true)) = _
  rw [addApex_σ_pow_inr_true, Fin.cast_val_eq_self, zero_sub]
theorem apexDisc_t (i : Fin (m + 1)) :
    (M.apexDisc hS hs hcv hB hseg).t i = M.apexEnd c i := by
  change (M.addApex m c).head ((M.apexDisc hS hs hcv hB hseg).tDart i) = _
  rw [apexDisc_tDart]
  exact addApex_head_inr_true M (M.injective_of_vert_comp hcv) _
theorem apexDisc_cornerFace_tDart (i : Fin (m + 1)) :
    (M.addApex m c).cornerFace ((M.apexDisc hS hs hcv hB hseg).tDart i) =
      (M.addApex m c).face (Sum.inr (-i - 1, true)) := by
  rw [apexDisc_tDart, cornerFace, addApex_σ_inr_true]
theorem apexDisc_gap_iff (i : Fin (m + 1)) {n : ℕ}
    (hn : M.FirstHitAt c (M.σ (c (-i - 1))) (-i) n) (x : D ⊕ (Fin (m + 1) × Bool)) :
    (M.addApex m c).face x = (M.addApex m c).cornerFace ((M.apexDisc hS hs hcv hB hseg).tDart i) ↔
      x = Sum.inr (-i - 1, true) ∨ x = Sum.inr (-i, false) ∨
        ∃ k ≤ n, x = Sum.inl ((M.φ ^ k) (M.σ (c (-i - 1)))) := by
  have hc := M.injective_of_vert_comp hcv
  have hj : -i - 1 + 1 = -i := sub_add_cancel _ _
  have hn' : M.FirstHitAt c (M.σ (c (-i - 1))) (-i - 1 + 1) n := by rw [hj]; exact hn
  have hface := addApex_face_apex_iff (M := M) hc hB hseg (-i - 1) hn' x
  rw [hj] at hface
  rw [apexDisc_cornerFace_tDart, face_eq_iff, ← hface]
  exact ⟨fun h => h.symm, fun h => h.symm⟩
end ApexDisc
end Apex
end GNW.CMap
end

-- === MOD 56: GNW.TorusCylBasic ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
open Classical in
public noncomputable def sectorOf (N : CMap D) (c e : D) : Finset D :=
  Finset.univ.filter fun d => ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = d ∧
    ∀ j' : ℕ, 0 < j' → j' < j → (N.σ ^ j') c ≠ e
variable {M : CMap D}
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
lemma sector_eq_sectorOf (i : Fin (n + 1)) : S.sector i = M.sectorOf (S.inC i) (S.outC i) := by
  classical
  ext d
  simp only [VFCurve.sector, sectorOf, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, Nat.succ_pos _, rfl, fun j' hj'0 hj'j => S.sectorLen_min i (by omega) hj'0⟩
  · rintro ⟨J, hJ0, rfl, hJ⟩
    by_cases hJL : J ≤ S.sectorLen i
    · exact ⟨J - 1, by omega, by rw [Nat.sub_add_cancel hJ0]⟩
    · exact absurd (S.pow_sectorLen i) (hJ _ (S.sectorLen_pos i) (by omega))
public def hIn : S.cut.Face := S.cut.cornerFace (S.inC 0)
public def hOut : S.cut.Face := S.cut.cornerFace (S.outC 0)
variable {S}
lemma mem_sector_vert {i : Fin (n + 1)} {d : D} (hd : d ∈ S.sector i) : M.vert d = S.vertex i := by
  unfold VFCurve.sector at hd
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
lemma pow_inC_ne_inC {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ≠ S.inC i := by
  intro h
  have hL := S.pow_sectorLen i
  have h2 : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - t)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - t) + t by omega, pow_add, Perm.mul_apply, h]
  rw [h2] at hL
  by_cases h0 : S.sectorLen i - t = 0
  · rw [h0, pow_zero, Perm.one_apply] at hL; exact S.ne i hL
  · exact S.sectorLen_min i (by omega) (by omega) hL
lemma inC_not_mem_sector (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  unfold VFCurve.sector at h
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hj
  exact pow_inC_ne_inC (S := S) (Nat.succ_pos j) (by omega) hj'
lemma outC_mem_sector (i : Fin (n + 1)) : S.outC i ∈ S.sector i := by
  have hpos := S.sectorLen_pos i
  unfold VFCurve.sector
  refine Finset.mem_image.2 ⟨S.sectorLen i - 1, by rw [Finset.mem_range]; omega, ?_⟩
  rw [Nat.sub_add_cancel hpos]; exact S.pow_sectorLen i
lemma pow_mem_sector {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ∈ S.sector i := by
  unfold VFCurve.sector
  exact Finset.mem_image.2 ⟨t - 1, by rw [Finset.mem_range]; omega, by rw [Nat.sub_add_cancel ht0]⟩
lemma not_corner_of_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i)
    (hxe : x ≠ S.outC i) : ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij; exact ⟨fun h => inC_not_mem_sector (S := S) j (h ▸ hx), hxe⟩
  · have hv : M.vert x ≠ S.vertex j := by
      rw [mem_sector_vert hx]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩
lemma cut_σ_pow_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    ∀ t, 1 ≤ t → t ≤ S.sectorLen i → (S.cut.σ ^ t) (S.outC i) = (M.σ ^ t) (S.inC i) := by
  intro t ht1 htL
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp [VFCurve.cut_σ_outC hS]
    · rw [pow_succ', Perm.mul_apply, ih ht0 (by omega), pow_succ' M.σ t, Perm.mul_apply]
      have hmem : (M.σ ^ t) (S.inC i) ∈ S.sector i := pow_mem_sector ht0 (by omega)
      have hne : (M.σ ^ t) (S.inC i) ≠ S.outC i := S.sectorLen_min i (by omega) ht0
      exact VFCurve.cut_σ_of_ne (S := S) (not_corner_of_mem_sector hS hmem hne)
lemma cut_σ_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i) :
    S.cut.σ x ∈ S.sector i := by
  by_cases hxe : x = S.outC i
  · rw [hxe, VFCurve.cut_σ_outC hS]
    simpa using pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)
  · rw [VFCurve.cut_σ_of_ne (S := S) (not_corner_of_mem_sector hS hx hxe)]
    unfold VFCurve.sector at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < S.sectorLen i := by
      by_contra hcon
      apply hxe
      rw [show j + 1 = S.sectorLen i by omega]; exact S.pow_sectorLen i
    rw [← Perm.mul_apply, ← pow_succ']
    exact pow_mem_sector (by omega) (by omega)
theorem cut_vert_eq_outC_iff (hS : S.IsSimple) (i : Fin (n + 1)) (d : D) :
    S.cut.vert d = S.cut.vert (S.outC i) ↔ d ∈ S.sector i := by
  rw [CMap.vert_eq_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := sameCycle_iff_nat.1 h.symm
    rw [← hk]
    clear hk
    induction k with
    | zero => simpa using outC_mem_sector (S := S) i
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact cut_σ_mem_sector hS ih
  · intro hd
    unfold VFCurve.sector at hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    rw [Finset.mem_range] at hj
    exact (sameCycle_iff_nat.2 ⟨j + 1, cut_σ_pow_outC hS i (j + 1) (by omega) (by omega)⟩).symm
theorem cut_vert_eq_inC_iff (hS : S.IsSimple) (i : Fin (n + 1)) (d : D) :
    S.cut.vert d = S.cut.vert (S.inC i) ↔ M.vert d = S.vertex i ∧ d ∉ S.sector i := by
  constructor
  · intro h
    refine ⟨?_, fun hd => ?_⟩
    · have h' := h
      rw [CMap.vert_eq_iff] at h'
      exact (M.vert_eq_iff _ _).2 (M.sameCycle_of_splitCorners S.pairs S.pairsAtVertices h')
    · have h1 := (cut_vert_eq_outC_iff hS i d).2 hd
      exact inC_not_mem_sector (S := S) i ((cut_vert_eq_outC_iff hS i (S.inC i)).1 (h.symm.trans h1))
  · rintro ⟨hdv, hds⟩
    set Mi := M.splitCorners [(S.inC i, S.outC i)] with hMi
    have hpair : M.PairsAtVertices [(S.inC i, S.outC i)] := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact S.same_vertex i
    have hagree : ∀ w, M.vert w = S.vertex i → S.cut.σ w = Mi.σ w := by
      intro w hw
      by_cases h1 : w = S.inC i
      · rw [h1, VFCurve.cut_σ_inC hS]; simp [hMi]
      by_cases h2 : w = S.outC i
      · rw [h2, VFCurve.cut_σ_outC hS]; simp [hMi]
      rw [VFCurve.cut_σ_of_ne (S := S) (fun j => ?_)]
      · simp [hMi, splitCorners, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      · by_cases hij : j = i
        · subst hij; exact ⟨h1, h2⟩
        · have hv : M.vert w ≠ S.vertex j := by rw [hw]; exact fun h => hij (hS.1 h).symm
          exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩
    have hequiv : ∀ z, M.vert z = S.vertex i → ∀ w,
        (S.cut.vert z = S.cut.vert w ↔ Mi.vert z = Mi.vert w) := by
      intro z hz w
      rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
      refine sameCycle_iff_of_agree (fun w' hw' => hagree w' ?_) w
      have := M.sameCycle_of_splitCorners _ hpair hw'
      rw [← hz]; exact ((M.vert_eq_iff _ _).2 this).symm
    have hcv : M.vert d = M.vert (S.inC i) := hdv
    rcases M.splitCorners_single_vert_cases (S.ne i) (S.same_vertex i) hcv with h | h
    · exact (hequiv d hdv _).2 h
    · exfalso
      have h' := (hequiv d hdv _).2 h
      exact hds ((cut_vert_eq_outC_iff hS i d).1 h')
theorem cut_vert_eq_iff_of_not {d : D} (hd : ∀ i, M.vert d ≠ S.vertex i) (d' : D) :
    S.cut.vert d = S.cut.vert d' ↔ M.vert d = M.vert d' := by
  rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
  refine sameCycle_iff_of_agree (fun w hw => ?_) d'
  have hwv : M.vert w = M.vert d := ((M.vert_eq_iff _ _).2 hw).symm
  refine VFCurve.cut_σ_of_ne (S := S) (fun i => ⟨fun h => hd i ?_, fun h => hd i ?_⟩)
  · rw [← hwv, h]; rfl
  · rw [← hwv, h]; exact VFCurve.vert_outC S i
theorem vert_eq_of_cut_vert_eq {d d' : D} (h : S.cut.vert d = S.cut.vert d') :
    M.vert d = M.vert d' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact M.sameCycle_of_splitCorners S.pairs S.pairsAtVertices h
end VFCurve
private lemma reach_of_sameCycle_aux (K : CMap D) {a b : D} (h : K.σ.SameCycle a b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (Or.inl rfl)
private lemma reach_symm_aux (K : CMap D) {a b : D}
    (h : Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    rcases hxy with rfl | rfl
    · exact (reach_of_sameCycle_aux K
        (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))).trans ih
    · have h1 : Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) (K.α x) x :=
        Relation.ReflTransGen.single (Or.inr (K.α_α' x).symm)
      exact h1.trans ih
namespace TorusCoords
variable {τ : M.TorusCoords}
theorem tight_local (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    (∃ d ∈ A, d ∈ S.sector i) ∧ (∀ d ∈ A, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ A, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  have hsec : ∀ j, ∀ d ∈ S.sector j, M.vert d = S.vertex j := by
    intro j d hd
    unfold VFCurve.sector at hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  set a : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (· ∈ A)).card with ha
  set b : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (fun d => M.α d ∈ A)).card with hb
  have hflow : ∀ j, ∑ d ∈ S.sector j, M.flow A d = (a j : ℤ) - b j := by
    intro j
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : ∀ j, a j ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hA.out_le (S.vertex j))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hsec j d hd.1⟩
  have hsum : ∑ j, ((a j : ℤ) - b j) = n + 1 := by
    have h1 := hτ.1 n S A hA.balanced
    unfold VFCurve.crossing at h1
    simp only [hflow] at h1
    rw [h1, ← hSN]; push_cast; ring
  have hone : ∀ j, (a j : ℤ) - b j = 1 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ((a j : ℤ) - b j) := by
      intro j _; have := ha1 j; omega
    have hz : ∑ j, (1 - ((a j : ℤ) - b j)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz j (Finset.mem_univ _)
    linarith
  have hai : a i = 1 := by have := hone i; have := ha1 i; omega
  have hbi : b i = 0 := by have := hone i; have := ha1 i; omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ A)).Nonempty := by
    rw [← Finset.card_pos]; change 0 < a i; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨⟨d0, hd0.2, hd0.1⟩, fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hA.out_unique hd hd0.2 (hdv.trans (hsec i d0 hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ A) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b i := Finset.card_pos.2 ⟨_, this⟩
    omega
theorem cut_connected_of_tight (hM : M.Connected) (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) : S.cut.Connected := by
  classical
  have hsymm : ∀ a b, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) b a :=
    fun a b h => reach_symm_aux S.cut h
  have hα : ∀ a, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a (M.α a) :=
    fun a => Relation.ReflTransGen.single (Or.inr rfl)
  have hvert : ∀ a b, S.cut.vert a = S.cut.vert b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b :=
    fun a b h => reach_of_sameCycle_aux S.cut ((S.cut.vert_eq_iff a b).1 h)
  have hface : ∀ a b, S.cut.φ.SameCycle a b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b :=
    fun a b h => reach_of_face_eq S.cut ((S.cut.face_eq_iff a b).2 h)
  have hin : ∀ i j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.inC i) (S.inC j) := fun i j =>
    (hα _).trans ((hface _ _ (VFCurve.cut_sameCycle_inC hS i j)).trans (hsymm _ _ (hα _)))
  have hout : ∀ i j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC i) (S.outC j) := fun i j =>
    (hα _).trans ((hface _ _ (VFCurve.cut_sameCycle_outC hS i j)).trans (hsymm _ _ (hα _)))
  have key : ∃ j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC 0) (S.inC j) := by
    obtain ⟨d0, hd0A, hd0s⟩ := (tight_local hτ hA S hSN 0).1
    have hd0v : M.vert d0 = S.vertex 0 := VFCurve.mem_sector_vert hd0s
    have hR0 : Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0) d0 :=
      hvert _ _ ((VFCurve.cut_vert_eq_outC_iff hS 0 d0).2 hd0s).symm
    have hhit : ∀ d ∈ A, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) d → ∀ j, M.head d = S.vertex j →
        Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0) (S.inC j) := by
      intro d hdA hRd j hj
      have h3 := (tight_local hτ hA S hSN j).2.2 d hdA hj
      have hv : M.vert (M.α d) = S.vertex j := by rw [← hj]; rfl
      exact (hRd.trans (hα d)).trans (hvert _ _ ((VFCurve.cut_vert_eq_inC_iff hS j _).2 ⟨hv, h3⟩))
    by_contra hno
    push_neg at hno
    have hstep : ∀ d ∈ A, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) d →
        Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0)
          (M.famNext A d) ∧ ∀ j, M.head d ≠ S.vertex j := by
      intro d hdA hRd
      have hnot : ∀ j, M.head d ≠ S.vertex j := fun j hj => hno j (hhit d hdA hRd j hj)
      refine ⟨?_, hnot⟩
      have hv : M.vert (M.α d) = M.head d := rfl
      have hcv : S.cut.vert (M.α d) = S.cut.vert (M.famNext A d) :=
        (VFCurve.cut_vert_eq_iff_of_not (by rw [hv]; exact hnot) _).2
          (by rw [hv, hA.vert_famNext hdA])
      exact (hRd.trans (hα d)).trans (hvert _ _ hcv)
    have hall : ∀ t, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) ((M.famNext A)^[t] d0) := by
      intro t
      induction t with
      | zero => exact hR0
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep _ (hA.famNext_iterate_mem hd0A t) ih).1
    obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
    have heA : (M.famNext A)^[N - 1] d0 ∈ A := hA.famNext_iterate_mem hd0A _
    have hfe : M.famNext A ((M.famNext A)^[N - 1] d0) = d0 := by
      have h := hN d0 hd0A
      rw [show N = N - 1 + 1 by omega, Function.iterate_succ_apply'] at h
      exact h
    apply (hstep _ heA (hall _)).2 0
    rw [← hA.vert_famNext heA, hfe, hd0v]
  obtain ⟨j0, hj0⟩ := key
  have hio : ∀ i, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC i) (S.inC i) := fun i => (hout i 0).trans (hj0.trans (hin j0 i))
  have step : ∀ x y, (y = M.σ x ∨ y = M.α x) →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) x y := by
    rintro x y (rfl | rfl)
    · by_cases hx : ∃ i, x = S.inC i ∨ x = S.outC i
      · obtain ⟨i, rfl | rfl⟩ := hx
        · rw [← VFCurve.cut_σ_outC hS i]
          exact (hsymm _ _ (hio i)).trans (Relation.ReflTransGen.single (Or.inl rfl))
        · rw [← VFCurve.cut_σ_inC hS i]
          exact (hio i).trans (Relation.ReflTransGen.single (Or.inl rfl))
      · push_neg at hx
        exact Relation.ReflTransGen.single (Or.inl (VFCurve.cut_σ_of_ne hx).symm)
    · exact Relation.ReflTransGen.single (Or.inr rfl)
  intro d e
  induction hM d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.trans (step _ _ hxy)
theorem cut_isSphere_of_tight (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) : S.cut.IsSphere :=
  VFCurve.cut_isSphere hM hS (cut_connected_of_tight hM.1 hτ hA hS hSN)
end TorusCoords
variable {n : ℕ} (S : M.VFCurve n)
public structure CylArc where
  m : ℕ
  bL : S.cut.Face
  bR : S.cut.Face
  arc : S.cut.VFArc bL bR m
  simple : arc.IsSimple
  holes : (bL = S.hOut ∧ bR = S.hIn) ∨ (bL = S.hIn ∧ bR = S.hOut)
  inner : ∀ k : Fin (m + 1), 0 < k.val → k.val < m → ∀ i, M.vert (arc.inC k) ≠ S.vertex i
  start : ∀ i, M.vert (arc.inC 0) = S.vertex i →
    arc.inC 0 = S.inC i ∨ arc.inC 0 = S.outC i ∨
      (m = 0 ∧ (arc.outC (Fin.last m) = S.inC i ∨ arc.outC (Fin.last m) = S.outC i))
  stop : ∀ i, M.vert (arc.outC (Fin.last m)) = S.vertex i →
    arc.outC (Fin.last m) = S.inC i ∨ arc.outC (Fin.last m) = S.outC i ∨
      (m = 0 ∧ (arc.inC 0 = S.inC i ∨ arc.inC 0 = S.outC i))
namespace CylArc
variable {S} (CA : CylArc S)
public noncomputable def sector (k : Fin (CA.m + 1)) : Finset D := S.cut.sectorOf (CA.arc.inC k) (CA.arc.outC k)
public def Split (d : D) : Prop :=
  (∃ i, M.vert d = S.vertex i) ∨ ∃ k, S.cut.vert d = CA.arc.vertex k
public def High (d : D) : Prop :=
  (∀ i, M.vert d = S.vertex i → d ∈ S.sector i) ∧
    ∀ k, S.cut.vert d = CA.arc.vertex k → d ∈ CA.sector k
public def Low (d : D) : Prop :=
  (∀ i, M.vert d = S.vertex i → d ∉ S.sector i) ∧
    ∀ k, S.cut.vert d = CA.arc.vertex k → d ∉ CA.sector k
public def APos (A : Finset D) : Prop :=
  (∀ k, ∀ d ∈ A, S.cut.vert d = CA.arc.vertex k → d ∈ CA.sector k) ∧
  (∀ k, ∀ e ∈ A, S.cut.head e = CA.arc.vertex k → M.α e ∉ CA.sector k) ∧
  ∀ k, (∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) → ∃ d ∈ A, S.cut.vert d = CA.arc.vertex k
public abbrev disc : CMap D := CA.arc.cut
theorem vert_eq_of_disc_vert_eq {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') : M.vert d = M.vert d' := by
  apply VFCurve.vert_eq_of_cut_vert_eq (S := S)
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h
theorem disc_vert_eq_of_not_split {d d' : D} (hd : ¬ CA.Split d) (h : M.vert d = M.vert d') :
    CA.disc.vert d = CA.disc.vert d' := by
  have hS0 : ∀ i, M.vert d ≠ S.vertex i := fun i hi => hd (Or.inl ⟨i, hi⟩)
  have hA0 : ∀ k, S.cut.vert d ≠ CA.arc.vertex k := fun k hk => hd (Or.inr ⟨k, hk⟩)
  have hcut : S.cut.vert d = S.cut.vert d' := (VFCurve.cut_vert_eq_iff_of_not hS0 d').2 h
  rw [CMap.vert_eq_iff] at hcut ⊢
  refine (sameCycle_iff_of_agree (f := S.cut.σ) (g := CA.disc.σ) (fun w hw => ?_) d').2 hcut
  have hwv : S.cut.vert w = S.cut.vert d := ((S.cut.vert_eq_iff _ _).2 hw).symm
  refine VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨fun hk => hA0 k ?_, fun hk => hA0 k ?_⟩)
  · rw [← hwv, hk]; rfl
  · rw [← hwv, hk]; exact (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k).symm
theorem split_iff_of_vert_eq {d d' : D} (h : M.vert d = M.vert d') : CA.Split d ↔ CA.Split d' := by
  by_cases hS0 : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hS0
    exact ⟨fun _ => Or.inl ⟨i, h ▸ hi⟩, fun _ => Or.inl ⟨i, hi⟩⟩
  · push_neg at hS0
    have hcut : S.cut.vert d = S.cut.vert d' := (VFCurve.cut_vert_eq_iff_of_not hS0 d').2 h
    unfold Split
    constructor
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · exact absurd hi (hS0 i)
      · exact Or.inr ⟨k, hcut.symm.trans hk⟩
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · exact absurd (h.trans hi) (hS0 i)
      · exact Or.inr ⟨k, hcut.trans hk⟩
theorem disc_isSphere (hZ : S.cut.IsSphere) : CA.disc.IsSphere := VFArc.cut_isSphere hZ CA.simple
theorem disc_isSimple (hMs : M.IsSimple) : CA.disc.IsSimple := by
  refine ⟨fun d h => ?_, fun d e hv hh => ?_⟩
  · exact hMs.head_ne d (CA.vert_eq_of_disc_vert_eq h)
  · exact hMs.eq_of_vert_head d e (CA.vert_eq_of_disc_vert_eq hv) (CA.vert_eq_of_disc_vert_eq hh)
end CylArc
end GNW.CMap
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1

def H1 : Prop := GNW.CMap._milestoneProp_2

def H2 : Prop := GNW.CMap._milestoneProp_2 → GNW.GrunbaumNashWilliams.{0}

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R2.H2 := by
  intro h1 h2 _
  exact h2 (@h1)

end OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1
