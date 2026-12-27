import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

-- === MOD 151: GNW.TorusFoldDiscCore ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
theorem fReach_of_parity {L : Finset D} (hL : ∀ d ∈ L, M.α d ∈ L) {x y : M.Vertex} (hxy : x ≠ y)
    (hpar : ∀ v, ((M.degIn L v : ℕ) : ZMod 2) = (if v = x then 1 else 0) + (if v = y then 1 else 0)) :
    M.FReach L x y := by
  classical
  set C := Finset.univ.filter fun v => M.FReach L x v with hC
  set E := L.filter fun d => M.vert d ∈ C with hE
  have hEeven : ((E.card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => M.α d) ?_ ?_ ?_ ?_
    · intro d _; simp only [Nat.cast_one]; decide
    · intro d _ _; exact M.α_ne d
    · intro d hd
      simp only [E, C, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨hL d hd.1, hd.2.tail ⟨d, hd.1, rfl, rfl⟩⟩
    · intro d _; simp
  have hsum : E.card = ∑ v ∈ C, M.degIn L v := by
    rw [Finset.card_eq_sum_card_fiberwise (s := E) (f := M.vert) (t := C)
      (fun d hd => (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [CMap.degIn_eq_card, hE, Finset.filter_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hv, h3⟩
  rw [hsum, Nat.cast_sum] at hEeven
  simp only [hpar, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hEeven
  have hxC : x ∈ C := by simp [C]; exact Relation.ReflTransGen.refl
  by_contra hyC
  have hyC' : y ∉ C := by simpa [C] using hyC
  simp only [hxC, hyC', ite_true, ite_false] at hEeven
  exact absurd hEeven (by decide)
omit [Fintype D] [DecidableEq D] in
lemma fd_fReach_restrict {A B : Finset D} (I : M.Vertex → Prop)
    (hstep : ∀ d ∈ A, I (M.vert d) → d ∈ B ∧ I (M.head d)) {u w : M.Vertex}
    (hu : I u) (h : M.FReach A u w) : M.FReach B u w ∧ I w := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hu⟩
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hB, hI⟩ := hstep d hd ih2
    exact ⟨ih1.tail ⟨d, hB, rfl, rfl⟩, hI⟩
lemma fd_degIn_eq_zero_iff {A : Finset D} {v : M.Vertex} :
    M.degIn A v = 0 ↔ ∀ d ∈ A, M.vert d ≠ v := by
  rw [degIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
lemma fd_degIn_ne_zero {A : Finset D} {d : D} (hd : d ∈ A) : M.degIn A (M.vert d) ≠ 0 := by
  rw [degIn_eq_card]
  exact Finset.card_ne_zero.2 ⟨d, Finset.mem_filter.2 ⟨hd, rfl⟩⟩
lemma fd_eq_of_fReach {A : Finset D} {u w : M.Vertex} (h0 : M.degIn A u = 0)
    (h : M.FReach A u w) : w = u :=
  (M.fd_fReach_restrict (B := A) (fun x => x = u)
    (fun d hd hv => ((M.fd_degIn_eq_zero_iff.1 h0) d hd hv).elim) rfl h).2
omit [Fintype D] [DecidableEq D] in
lemma fd_vert_σ_pow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
omit [Fintype D] [DecidableEq D] in
lemma fd_vert_σ_symm (d : D) : M.vert (M.σ.symm d) = M.vert d := by
  conv_rhs => rw [← M.σ.apply_symm_apply d]
  rw [M.vert_σ]
lemma fd_path_deg_le {L Q : Finset D} {x y : M.Vertex} (h : M.IsSimplePathIn L Q x y)
    (v : M.Vertex) : M.degIn Q v ≤ 2 := by
  by_cases hx : v = x
  · rw [hx, h.deg_x]; omega
  by_cases hy : v = y
  · rw [hy, h.deg_y]; omega
  rcases h.deg_mid v hx hy with h' | h' <;> omega
end CMap
public def stripVal (Kk e1 j : ℕ) : ℤ :=
  if j < Kk then (j : ℤ) + 1 else if j < 2 * Kk + e1 then (2 * Kk + e1 : ℤ) - 1 - j else 0
public def foldVal (Kk e1 s e j : ℕ) : ℤ :=
  if j < Kk then (j : ℤ) + 1 - (if s ≤ j + 1 then 2 else 0)
  else if j < 2 * Kk + e1 then
    ((2 * Kk + e1 : ℤ) - 1 - j) - (if (e : ℤ) ≤ (2 * Kk + e1 : ℤ) - 1 - j then 2 else 0)
  else 0
public def fdShift (m x : ℤ) : ℤ := if m ≤ x then x - 2 else x
public def fdPrev (n k : ℕ) : ℕ := if k = 0 then n - 1 else k - 1
public def fdOuter (Kk e1 s e k : ℕ) : Prop :=
  (k < Kk ∧ (k + 1 < s ∨ e < k + 1)) ∨
    (Kk + e1 ≤ k ∧ k < 2 * Kk + e1 ∧ (2 * Kk + e1 - k < s ∨ e < 2 * Kk + e1 - k))
public def fdFixed (Kk e1 k : ℕ) : Prop := (Kk ≤ k ∧ k < Kk + e1) ∨ 2 * Kk + e1 ≤ k
public def fdLevF (Kk e1 k : ℕ) : ℤ := if k < Kk then (k : ℤ) + 1 else (2 * Kk + e1 : ℤ) - k
public def fdLevG (Kk e1 s e k : ℕ) : ℤ :=
  if k < Kk then (if k ≤ s then (s : ℤ) - 1 else (k : ℤ) - 1)
  else (if (e : ℤ) - 1 ≤ (2 * Kk + e1 : ℤ) - k then (e : ℤ) - 1 else (2 * Kk + e1 : ℤ) - k)
section FoldArith
variable {Kk e1 e2 s e k : ℕ}
lemma fd_classify (heK : e ≤ Kk) (hk : k < 2 * Kk + e1 + e2) :
    InBlock Kk e1 s e k ∨ fdOuter Kk e1 s e k ∨ fdFixed Kk e1 k := by
  unfold InBlock fdOuter fdFixed; omega
lemma fd_levF_step (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hK : 1 ≤ Kk) (hk : k < 2 * Kk + e1 + e2)
    (h : ¬ fdFixed Kk e1 k) (c : ℤ) :
    Disc.IsStep (c + fdLevF Kk e1 k) (c + stripVal Kk e1 (fdPrev (2 * Kk + e1 + e2) k))
      (c + stripVal Kk e1 k) := by
  unfold fdFixed at h
  unfold Disc.IsStep fdLevF stripVal fdPrev
  split_ifs <;> omega
lemma fd_block_levF (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : InBlock Kk e1 s e k) :
    ¬ fdFixed Kk e1 k ∧ (s : ℤ) ≤ fdLevF Kk e1 k ∧ fdLevF Kk e1 k ≤ e := by
  unfold InBlock at h
  unfold fdFixed fdLevF
  refine ⟨by omega, ?_⟩
  split_ifs <;> omega
lemma fd_outer_facts (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : fdOuter Kk e1 s e k) :
    ¬ fdFixed Kk e1 k ∧ ¬ InBlock Kk e1 s e k ∧ (fdLevF Kk e1 k < s ∨ (e : ℤ) < fdLevF Kk e1 k) := by
  unfold fdOuter at h
  unfold fdFixed InBlock fdLevF
  refine ⟨by omega, by omega, ?_⟩
  split_ifs <;> omega
lemma fd_fixed_facts (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : fdFixed Kk e1 k) :
    stripVal Kk e1 (fdPrev (2 * Kk + e1 + e2) k) = stripVal Kk e1 k ∧
    (stripVal Kk e1 k < s ∨ (e : ℤ) ≤ stripVal Kk e1 k) ∧
    foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k) = foldVal Kk e1 s e k ∧
    stripNat Kk e1 k = k ∧ ¬ InBlock Kk e1 s e k := by
  unfold fdFixed at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stripVal fdPrev; split_ifs <;> omega
  · unfold stripVal; split_ifs <;> omega
  · unfold foldVal fdPrev; split_ifs <;> omega
  · unfold stripNat; split_ifs <;> omega
  · unfold InBlock; omega
lemma fd_block_levG (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : InBlock Kk e1 s e k) (c t : ℤ) :
    Disc.IsStep t (c + foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k)) (c + foldVal Kk e1 s e k) ↔
      t = c + fdLevG Kk e1 s e k := by
  unfold InBlock at h
  unfold Disc.IsStep fdLevG foldVal fdPrev
  split_ifs <;> constructor <;> intro h' <;> omega
set_option maxHeartbeats 2000000 in
lemma fd_block_sfn (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hk : k < 2 * Kk + e1 + e2) (h : InBlock Kk e1 s e k) :
    InBlock Kk e1 s e (stripFoldNat Kk e1 s e k) ∧ stripFoldNat Kk e1 s e k ≠ k ∧
      fdLevG Kk e1 s e (stripFoldNat Kk e1 s e k) = fdLevG Kk e1 s e k := by
  generalize hy : stripFoldNat Kk e1 s e k = y
  unfold stripFoldNat stripNat at hy
  unfold InBlock at h ⊢
  unfold fdLevG
  refine ⟨?_, ?_, ?_⟩
  · split_ifs at hy <;> omega
  · split_ifs at hy <;> omega
  · split_ifs at hy <;> subst hy <;> split_ifs <;> omega
set_option maxHeartbeats 1000000 in
lemma fd_block_pair (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (h : InBlock Kk e1 s e k) {k' : ℕ} (h' : InBlock Kk e1 s e k')
    (hl : fdLevG Kk e1 s e k = fdLevG Kk e1 s e k') :
    k' = k ∨ k' = stripFoldNat Kk e1 s e k := by
  unfold InBlock at h h'
  generalize hy : stripFoldNat Kk e1 s e k = y
  unfold stripFoldNat stripNat at hy
  unfold fdLevG at hl
  split_ifs at hl <;> split_ifs at hy <;> omega
lemma fd_nonblock_sfn (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (h : ¬ InBlock Kk e1 s e k) :
    stripFoldNat Kk e1 s e k = stripNat Kk e1 k := by
  unfold InBlock at h
  unfold stripFoldNat
  split_ifs <;> omega
lemma fd_nonfixed_stripNat (hk : k < 2 * Kk + e1 + e2) (h : ¬ fdFixed Kk e1 k) :
    stripNat Kk e1 k ≠ k := by
  unfold fdFixed at h
  unfold stripNat
  split_ifs <;> omega
lemma fd_gap_bounds (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) (j : ℕ) (c : ℤ) :
    fdShift (c + s) (c + stripVal Kk e1 j) ≤ c + foldVal Kk e1 s e j ∧
    c + foldVal Kk e1 s e j ≤ fdShift (c + e) (c + stripVal Kk e1 j) := by
  unfold fdShift stripVal foldVal
  constructor <;> split_ifs <;> omega
lemma fd_foldVal_dist (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk) {i j : ℕ} {Dd : ℤ}
    (h : |stripVal Kk e1 i - stripVal Kk e1 j| ≤ Dd)
    (hx : i < Kk → Kk ≤ j → j < 2 * Kk + e1 → s ≤ i + 1 → i + 1 ≤ 2 * Kk + e1 - 1 - j →
      2 * Kk + e1 - 1 - j < e → ((2 * Kk + e1 - 1 - j : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) + 2 ≤ Dd)
    (hy : j < Kk → Kk ≤ i → i < 2 * Kk + e1 → s ≤ j + 1 → j + 1 ≤ 2 * Kk + e1 - 1 - i →
      2 * Kk + e1 - 1 - i < e → ((2 * Kk + e1 - 1 - i : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) + 2 ≤ Dd) :
    |foldVal Kk e1 s e i - foldVal Kk e1 s e j| ≤ Dd := by
  rw [abs_le] at h ⊢
  unfold stripVal at h
  unfold foldVal
  split_ifs at h ⊢ <;> omega
end FoldArith
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
lemma fd_prev_val (k : Fin K.n) : (K.prev k : ℕ) = if (k : ℕ) = 0 then K.n - 1 else k - 1 := by
  have hn := K.n_pos
  have hk := k.isLt
  show ((k : ℕ) + K.n - 1) % K.n = _
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show (k : ℕ) + K.n - 1 = (k - 1) + K.n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
lemma fd_gap_congr {a : ℕ} (h : a < K.n) {i : Fin K.n} (hai : a = i) : K.gap ⟨a, h⟩ = K.gap i := by
  subst hai; rfl
variable {K} in
lemma IsLip.fd_shift {f : M.Face → ℤ} (hf : K.IsLip f) (m : ℤ) :
    K.IsLip fun X => fdShift m (f X) := by
  intro c c' hcc hc
  have h := hf c c' hcc hc
  simp only [fdShift]
  rw [abs_le] at h ⊢
  split_ifs <;> constructor <;> omega
lemma fd_level_eq {f : M.Face → ℤ} (hf : K.IsLip f) {F : Finset D}
    (hJ : ∀ d, d ∈ F ↔ ∃ t, d ∈ K.layer f t) {d d' : D} (hd : d ∈ F) (hd' : d' ∈ F)
    (hv : M.vert d = M.vert d') : M.level f d = M.level f d' := by
  obtain ⟨t, ht⟩ := (hJ d).1 hd
  obtain ⟨t', ht'⟩ := (hJ d').1 hd'
  rw [K.level_of_mem_layer ht, K.level_of_mem_layer ht']
  exact K.layer_unique hf (M.fd_degIn_ne_zero ht) (by rw [hv]; exact M.fd_degIn_ne_zero ht')
lemma fd_flat {f : M.Face → ℤ} {F : Finset D}
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (k : Fin K.n) (h0 : M.degIn F (K.t k) = 0) (hfk : f (K.gap (K.prev k)) = f (K.gap k)) :
    ∀ c', M.vert c' = K.t k → f (M.cornerFace c') = f (K.gap k) := by
  have hvx : M.vert (M.α (K.tDart k)) = K.t k := K.vert_α_tDart k
  have hstep : ∀ d, M.vert d = K.t k → f (M.face (M.σ d)) = f (M.face d) := by
    intro d hd
    rw [← M.face_α_eq_face_σ]
    by_cases hh : M.head d = K.ω
    · rw [K.eq_α_tDart hd hh, CMap.α_α', K.face_tDart, K.face_α_tDart, hfk]
    · have hv : M.vert d ≠ K.ω := by rw [hd]; exact K.t_ne_ω k
      have hnot : d ∉ F := fun hdF => (M.fd_degIn_eq_zero_iff.1 h0) d hdF hd
      by_contra hne
      exact hnot ((hFf d hv hh).2 (Ne.symm hne))
  have hpow : ∀ m : ℕ, f (M.face ((M.σ ^ m) (M.α (K.tDart k)))) = f (K.gap k) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, Perm.one_apply]; rw [K.face_α_tDart]
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, hstep _ (by rw [M.fd_vert_σ_pow, hvx]), ih]
  intro c' hc'
  have hsc : M.σ.SameCycle (M.α (K.tDart k)) c' := (M.vert_eq_iff _ _).1 (by rw [hvx, hc'])
  obtain ⟨m, -, hm⟩ := hsc.exists_pow_eq'
  rw [CMap.cornerFace, ← hm, ← Perm.mul_apply, ← pow_succ', hpow]
theorem fd_exists_fold_witness {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F', K.IsLinkage P' F' ∧ ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d)) := by
  classical
  have hkn : ∀ k : Fin K.n, (k : ℕ) < 2 * Kk + e1 + e2 := fun k => by have := k.isLt; omega
  have hK1 : 1 ≤ Kk := by omega
  have hprev : ∀ k : Fin K.n, (K.prev k : ℕ) = fdPrev (2 * Kk + e1 + e2) k := by
    intro k; rw [K.fd_prev_val]; unfold fdPrev; split_ifs <;> omega
  have hJ : ∀ d, d ∈ F ↔ ∃ t, d ∈ K.layer f t := by
    intro d
    constructor
    · intro hd
      have hv := hF.avoid d hd
      have hh : M.head d ≠ K.ω := hF.avoid _ (hF.α_mem d hd)
      have hne := (hFf d hv hh).1 hd
      have hle := hf.faces hv
      rw [abs_le] at hle
      refine ⟨max (f (M.face d)) (f (M.face (M.α d))), K.mem_layer.2 ⟨hv, hh, ?_⟩⟩
      unfold IsStep
      rcases le_total (f (M.face d)) (f (M.face (M.α d))) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    · rintro ⟨t, ht⟩
      obtain ⟨hv, hh, hst⟩ := K.mem_layer.1 ht
      refine (hFf d hv hh).2 ?_
      unfold IsStep at hst; omega
  have hlev : ∀ {d d' : D}, d ∈ F → d' ∈ F → M.vert d = M.vert d' → M.level f d = M.level f d' :=
    fun hd hd' hv => K.fd_level_eq hf hJ hd hd' hv
  have hrange : ∀ d0 ∈ F, ∀ X, M.IsCornerFace (M.vert d0) X →
      M.level f d0 - 1 ≤ f X ∧ f X ≤ M.level f d0 := by
    intro d0 hd0 X hX
    obtain ⟨t, ht⟩ := (hJ d0).1 hd0
    rw [K.level_of_mem_layer ht]
    obtain ⟨hv, -, hst⟩ := K.mem_layer.1 ht
    have a1 := hf.le hv hX (M.isCornerFace_face d0)
    have a2 := hf.le hv hX (M.isCornerFace_face_α d0)
    rw [abs_le] at a1 a2
    unfold IsStep at hst
    omega
  obtain ⟨val, hvaldef⟩ : ∃ val : Fin K.n → ℤ, ∀ j, val j = c + foldVal Kk e1 s e j :=
    ⟨_, fun _ => rfl⟩
  have hval : ∀ i j : Fin K.n, |val i - val j| ≤ (K.faceDist (K.gap i) (K.gap j) : ℤ) := by
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    have h1 := hf.abs_sub_le_faceDist (K.gap i) (K.gap j)
    rw [hgap, hgap, show c + stripVal Kk e1 i - (c + stripVal Kk e1 j) =
      stripVal Kk e1 i - stripVal Kk e1 j by ring] at h1
    rw [hvaldef, hvaldef, show c + foldVal Kk e1 s e i - (c + foldVal Kk e1 s e j) =
      foldVal Kk e1 s e i - foldVal Kk e1 s e j by ring]
    refine fd_foldVal_dist hs hse heK h1 ?_ ?_
    · intro h1' h2' h3' h4' h5' h6'
      have := hdist ((i : ℕ) + 1) (2 * Kk + e1 - 1 - (j : ℕ)) (by omega) (by omega) h4' h5' h6'
      rw [K.fd_gap_congr _ (show (i : ℕ) + 1 - 1 = i by omega),
        K.fd_gap_congr _ (show 2 * Kk + e1 - 1 - (2 * Kk + e1 - 1 - (j : ℕ)) = j by omega)] at this
      exact this
    · intro h1' h2' h3' h4' h5' h6'
      have := hdist ((j : ℕ) + 1) (2 * Kk + e1 - 1 - (i : ℕ)) (by omega) (by omega) h4' h5' h6'
      rw [K.fd_gap_congr _ (show (j : ℕ) + 1 - 1 = j by omega),
        K.fd_gap_congr _ (show 2 * Kk + e1 - 1 - (2 * Kk + e1 - 1 - (i : ℕ)) = i by omega)] at this
      rw [show K.faceDist (K.gap i) (K.gap j) = K.faceDist (K.gap j) (K.gap i) from
        SimpleGraph.dist_comm]
      exact this
  obtain ⟨g, hgLip, hgdef⟩ : ∃ g : M.Face → ℤ, K.IsLip g ∧ ∀ X,
      g X = max (fdShift (c + s) (f X)) (min (fdShift (c + e) (f X)) (K.extend val X)) :=
    ⟨_, (hf.fd_shift _).max ((hf.fd_shift _).min (K.extend_isLip val)), fun _ => rfl⟩
  have hgform : ∀ X, (f X < c + s → g X = f X) ∧ (c + e ≤ f X → g X = f X - 2) := by
    intro X
    constructor
    · intro h
      rw [hgdef]; unfold fdShift
      rw [if_neg (show ¬ (c + (s : ℤ) ≤ f X) by omega),
        if_neg (show ¬ (c + (e : ℤ) ≤ f X) by omega)]
      exact max_eq_left (min_le_left _ _)
    · intro h
      rw [hgdef]; unfold fdShift
      rw [if_pos (show c + (s : ℤ) ≤ f X by omega), if_pos (show c + (e : ℤ) ≤ f X by omega)]
      exact max_eq_left (min_le_left _ _)
  have hgval : ∀ j : Fin K.n, g (K.gap j) = c + foldVal Kk e1 s e j := by
    intro j
    obtain ⟨h1, h2⟩ := fd_gap_bounds (Kk := Kk) (e1 := e1) hs hse heK (j : ℕ) c
    rw [hgdef, K.extend_gap val hval j, hgap, hvaldef, min_eq_right h2, max_eq_right h1]
  have hstF : ∀ k : Fin K.n, ¬ fdFixed Kk e1 k → K.Straddles f (c + fdLevF Kk e1 k) k := by
    intro k hk
    unfold Straddles
    rw [hgap, hgap, hprev]
    exact fd_levF_step he1 he2 hK1 (hkn k) hk c
  have hstG : ∀ (k : Fin K.n) (t : ℤ), K.Straddles g t k ↔
      IsStep t (c + foldVal Kk e1 s e (fdPrev (2 * Kk + e1 + e2) k)) (c + foldVal Kk e1 s e k) := by
    intro k t
    unfold Straddles
    rw [hgval, hgval, hprev]
  have hFat : ∀ k : Fin K.n, ¬ fdFixed Kk e1 k →
      (∃ d ∈ F, M.vert d = K.t k) ∧ ∀ d ∈ F, M.vert d = K.t k → M.level f d = c + fdLevF Kk e1 k := by
    intro k hk
    have hodd := (K.layer_deg_t_odd_iff hf _ k).2 (hstF k hk)
    have hne : M.degIn (K.layer f (c + fdLevF Kk e1 k)) (K.t k) ≠ 0 := (Odd.pos hodd).ne'
    constructor
    · rw [CMap.degIn_eq_card] at hne
      obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 hne
      rw [Finset.mem_filter] at hd
      exact ⟨d, (hJ d).2 ⟨_, hd.1⟩, hd.2⟩
    · intro d hd hv
      obtain ⟨t', ht'⟩ := (hJ d).1 hd
      rw [K.level_of_mem_layer ht']
      exact K.layer_unique hf (M.fd_degIn_ne_zero ht') (by rw [hv]; exact hne)
  obtain ⟨O, hOdef⟩ : ∃ O : Finset D, ∀ d, d ∈ O ↔
      d ∈ F ∧ (M.level f d < c + s ∨ c + e < M.level f d) :=
    ⟨F.filter fun d => M.level f d < c + s ∨ c + e < M.level f d, fun d => Finset.mem_filter⟩
  have hOF : ∀ d ∈ O, d ∈ F := fun d hd => ((hOdef d).1 hd).1
  have hOα : ∀ d ∈ O, M.α d ∈ O := by
    intro d hd
    obtain ⟨h1, h2⟩ := (hOdef d).1 hd
    exact (hOdef _).2 ⟨hF.α_mem d h1, by rw [M.level_α]; exact h2⟩
  have hOF' : ∀ d0 ∈ O, ∀ d ∈ F, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 d hd hv
    have h0 := (hOdef d0).1 hd0
    exact (hOdef d).2 ⟨hd, by rw [hlev hd h0.1 hv]; exact h0.2⟩
  have hgO : ∀ d0 ∈ O, ∀ X, M.IsCornerFace (M.vert d0) X →
      (M.level f d0 < c + s → g X = f X) ∧ (c + e < M.level f d0 → g X = f X - 2) := by
    intro d0 hd0 X hX
    obtain ⟨r1, r2⟩ := hrange d0 (hOF d0 hd0) X hX
    exact ⟨fun h => (hgform X).1 (by omega), fun h => (hgform X).2 (by omega)⟩
  have hOlayer : ∀ d0 ∈ O, ∀ t, ∀ d ∈ K.layer g t, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 t d hd hvd
    obtain ⟨hv, hh, hst⟩ := K.mem_layer.1 hd
    have h0 := (hOdef d0).1 hd0
    have c1 : M.IsCornerFace (M.vert d0) (M.face d) := by
      rw [← hvd]; exact M.isCornerFace_face d
    have c2 : M.IsCornerFace (M.vert d0) (M.face (M.α d)) := by
      rw [← hvd]; exact M.isCornerFace_face_α d
    have g1 := hgO d0 hd0 _ c1
    have g2 := hgO d0 hd0 _ c2
    have hne : f (M.face d) ≠ f (M.face (M.α d)) := by
      intro heq
      unfold IsStep at hst
      rcases h0.2 with h | h
      · rw [g1.1 h, g2.1 h, heq] at hst; omega
      · rw [g1.2 h, g2.2 h, heq] at hst; omega
    exact hOF' d0 hd0 d ((hFf d hv hh).2 hne) hvd
  have hreachO : ∀ d0 ∈ O, ∀ w, M.FReach F (M.vert d0) w →
      M.FReach O (M.vert d0) w ∧ ∀ d ∈ F, M.vert d = w → d ∈ O := by
    intro d0 hd0 w hw
    refine M.fd_fReach_restrict (fun x => ∀ d ∈ F, M.vert d = x → d ∈ O) ?_ ?_ hw
    · intro d hd hI
      refine ⟨hI d hd rfl, ?_⟩
      intro d' hd' hv'
      exact hOF' (M.α d) (hOα d (hI d hd rfl)) d' hd' hv'
    · intro d hd hv
      exact hOF' d0 hd0 d hd hv
  have hBlockU : ∀ k : Fin K.n, InBlock Kk e1 s e k → ∀ d0 ∈ O, M.vert d0 ≠ K.t k := by
    intro k hk d0 hd0 hv
    obtain ⟨hnf, h1, h2⟩ := fd_block_levF hs hse heK hk
    have hd0' := (hOdef d0).1 hd0
    have := (hFat k hnf).2 d0 hd0'.1 hv
    rw [this] at hd0'
    rcases hd0'.2 with h | h <;> omega
  have hOuterT : ∀ k : Fin K.n, fdOuter Kk e1 s e k → ∃ d0 ∈ O, M.vert d0 = K.t k := by
    intro k hk
    obtain ⟨hnf, -, hlv⟩ := fd_outer_facts hs hse heK hk
    obtain ⟨⟨d, hd, hv⟩, hl⟩ := hFat k hnf
    refine ⟨d, (hOdef d).2 ⟨hd, ?_⟩, hv⟩
    rw [hl d hd hv]
    rcases hlv with h | h <;> omega
  have hNonblockP' : ∀ k : Fin K.n, ¬ InBlock Kk e1 s e k → P'.π k = P.π k := by
    intro k hk
    exact Fin.ext (by rw [hP', hP, fd_nonblock_sfn hs hse heK hk])
  have hFixedP : ∀ k : Fin K.n, fdFixed Kk e1 k → P.π k = k ∧ P'.π k = k := by
    intro k hk
    obtain ⟨-, -, -, hsn, hnb⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    have h1 : P.π k = k := Fin.ext (by rw [hP]; exact hsn)
    exact ⟨h1, by rw [hNonblockP' k hnb, h1]⟩
  have hFixedDeg : ∀ k : Fin K.n, fdFixed Kk e1 k → M.degIn F (K.t k) = 0 := by
    intro k hk
    rw [hF.deg_t k, if_pos (hFixedP k hk).1]
  have hFixedG : ∀ k : Fin K.n, fdFixed Kk e1 k → ∀ t, ∀ d ∈ K.layer g t, M.vert d ≠ K.t k := by
    intro k hk t d hd hvd
    obtain ⟨hsv, hrng, -, -, -⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    have hflat := K.fd_flat hFf k (hFixedDeg k hk) (by rw [hgap, hgap, hprev, hsv])
    obtain ⟨-, -, hst⟩ := K.mem_layer.1 hd
    have e1' : f (M.face d) = c + stripVal Kk e1 k := by
      rw [show M.face d = M.cornerFace (M.σ.symm d) by
          rw [CMap.cornerFace, M.σ.apply_symm_apply],
        hflat _ (by rw [M.fd_vert_σ_symm]; exact hvd), hgap]
    have e2' : f (M.face (M.α d)) = c + stripVal Kk e1 k := by
      rw [← M.cornerFace_eq, hflat _ hvd, hgap]
    unfold IsStep at hst
    rcases hrng with h | h
    · rw [(hgform (M.face d)).1 (by rw [e1']; omega),
        (hgform (M.face (M.α d))).1 (by rw [e2']; omega), e1', e2'] at hst
      omega
    · rw [(hgform (M.face d)).2 (by rw [e1']; omega),
        (hgform (M.face (M.α d))).2 (by rw [e2']; omega), e1', e2'] at hst
      omega
  have hFixedNoSt : ∀ k : Fin K.n, fdFixed Kk e1 k → ∀ t, ¬ K.Straddles g t k := by
    intro k hk t h
    obtain ⟨-, -, hfv, -, -⟩ := fd_fixed_facts he1 he2 hs hse heK (hkn k) hk
    rw [hstG, hfv] at h
    unfold IsStep at h; omega
  have hBlockP' : ∀ k : Fin K.n, InBlock Kk e1 s e k →
      InBlock Kk e1 s e (P'.π k) ∧ P'.π k ≠ k ∧ fdLevG Kk e1 s e (P'.π k) = fdLevG Kk e1 s e k := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := fd_block_sfn hs hse heK (hkn k) hk
    rw [← hP' k] at h1 h2 h3
    exact ⟨h1, fun h => h2 (congrArg Fin.val h), h3⟩
  have hBlockSt : ∀ k : Fin K.n, InBlock Kk e1 s e k → ∀ t,
      K.Straddles g t k ↔ t = c + fdLevG Kk e1 s e k := by
    intro k hk t
    rw [hstG]
    exact fd_block_levG he1 he2 hs hse heK (hkn k) hk c t
  obtain ⟨L', hL'⟩ : ∃ L' : ℤ → Finset D, ∀ t d, d ∈ L' t ↔ d ∈ K.layer g t ∧ d ∉ O :=
    ⟨fun t => (K.layer g t).filter (· ∉ O), fun t d => Finset.mem_filter⟩
  have hL'α : ∀ t, ∀ d ∈ L' t, M.α d ∈ L' t := by
    intro t d hd
    obtain ⟨h1, h2⟩ := (hL' t d).1 hd
    refine (hL' t _).2 ⟨K.α_mem_layer h1, fun h => h2 ?_⟩
    have := hOα _ h
    rwa [CMap.α_α'] at this
  have hL'zero : ∀ t, ∀ d ∈ L' t, ∀ d0 ∈ O, M.vert d ≠ M.vert d0 := by
    intro t d hd d0 hd0 hv
    obtain ⟨h1, h2⟩ := (hL' t d).1 hd
    exact h2 (hOlayer d0 hd0 t d h1 hv)
  have hL'deg0 : ∀ t, ∀ d0 ∈ O, M.degIn (L' t) (M.vert d0) = 0 := fun t d0 hd0 =>
    M.fd_degIn_eq_zero_iff.2 fun d hd => hL'zero t d hd d0 hd0
  have hL'eq : ∀ t v, (∀ d0 ∈ O, M.vert d0 ≠ v) →
      M.degIn (L' t) v = M.degIn (K.layer g t) v := by
    intro t v hv
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter, hL']
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun hO => hv d hO h3⟩, h3⟩
  have hQex : ∀ t, ∃ Qt : Finset D,
      (∀ d ∈ Qt, ∃ a b : Fin K.n, a ≠ b ∧ M.IsSimplePathIn (L' t) Qt (K.t a) (K.t b)) ∧
      (∀ a b : Fin K.n, a ≠ b → InBlock Kk e1 s e a → InBlock Kk e1 s e b →
        K.Straddles g t a → K.Straddles g t b → M.IsSimplePathIn (L' t) Qt (K.t a) (K.t b)) := by
    intro t
    by_cases hex : ∃ a : Fin K.n, InBlock Kk e1 s e a ∧ K.Straddles g t a
    · obtain ⟨a, ha, hsa⟩ := hex
      obtain ⟨hbB, hba, hlv⟩ := hBlockP' a ha
      have hta : t = c + fdLevG Kk e1 s e a := (hBlockSt a ha t).1 hsa
      have hsb : K.Straddles g t (P'.π a) := (hBlockSt _ hbB t).2 (by rw [hlv]; exact hta)
      have honly : ∀ k : Fin K.n, InBlock Kk e1 s e k → K.Straddles g t k → k = a ∨ k = P'.π a := by
        intro k hk hsk
        have htk := (hBlockSt k hk t).1 hsk
        rcases fd_block_pair hs hse heK ha hk (by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext (by rw [h, hP']))
      have hab : K.t a ≠ K.t (P'.π a) := K.t_injective.ne hba.symm
      have hpar : ∀ v, ((M.degIn (L' t) v : ℕ) : ZMod 2) =
          (if v = K.t a then 1 else 0) + (if v = K.t (P'.π a) then 1 else 0) := by
        intro v
        by_cases hv : ∃ d0 ∈ O, M.vert d0 = v
        · obtain ⟨d0, hd0, rfl⟩ := hv
          rw [hL'deg0 t d0 hd0, if_neg (hBlockU a ha d0 hd0), if_neg (hBlockU _ hbB d0 hd0)]
          simp
        · push_neg at hv
          rw [hL'eq t v hv]
          by_cases hω : v = K.ω
          · subst hω
            rw [K.layer_deg_ω, if_neg (K.t_ne_ω a).symm, if_neg (K.t_ne_ω _).symm]
            simp
          by_cases ht : ∃ k, v = K.t k
          · obtain ⟨k, rfl⟩ := ht
            by_cases hsk : K.Straddles g t k
            · rw [(ZMod.natCast_eq_one_iff_odd).2 ((K.layer_deg_t_odd_iff hgLip t k).2 hsk)]
              have hkB : InBlock Kk e1 s e k := by
                rcases fd_classify (s := s) heK (hkn k) with h | h | h
                · exact h
                · obtain ⟨d0, hd0, hv0⟩ := hOuterT k h
                  exact absurd hv0 (hv d0 hd0)
                · exact absurd hsk (hFixedNoSt k h t)
              rcases honly k hkB hsk with h | h
              · rw [h, if_pos rfl, if_neg hab]; simp
              · rw [h, if_pos rfl, if_neg hab.symm]; simp
            · have hev := Nat.not_odd_iff_even.1 (mt (K.layer_deg_t_odd_iff hgLip t k).1 hsk)
              rw [(ZMod.natCast_eq_zero_iff_even).2 hev]
              have hka : k ≠ a := fun h => hsk (h ▸ hsa)
              have hkb : k ≠ P'.π a := fun h => hsk (h ▸ hsb)
              rw [if_neg (K.t_injective.ne hka), if_neg (K.t_injective.ne hkb)]
              simp
          · have ht' : ∀ k, v ≠ K.t k := fun k h => ht ⟨k, h⟩
            rw [(ZMod.natCast_eq_zero_iff_even).2 (K.layer_deg_even hgLip t hω ht'),
              if_neg (ht' a), if_neg (ht' _)]
            simp
      obtain ⟨Qt, hQt⟩ := K.exists_simplePath (hL'α t) hab (M.fReach_of_parity (hL'α t) hab hpar)
      refine ⟨Qt, fun _ _ => ⟨a, P'.π a, hba.symm, hQt⟩, ?_⟩
      intro a' b' hne ha' hb' hsa' hsb'
      rcases honly a' ha' hsa' with h1 | h1 <;> rcases honly b' hb' hsb' with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; exact hQt
      · rw [h1, h2]; exact hQt.symm
      · exact absurd (h1.trans h2.symm) hne
    · refine ⟨∅, fun d hd => by simp at hd, ?_⟩
      intro a b _ ha _ hsa _
      exact absurd ⟨a, ha, hsa⟩ hex
  choose Q hQpath hQall using hQex
  have hQL' : ∀ t, ∀ d ∈ Q t, d ∈ L' t := by
    intro t d hd
    obtain ⟨a, b, -, hp⟩ := hQpath t d hd
    exact hp.sub hd
  have hsub : ∀ t, Q t ⊆ K.layer g t := fun t d hd => ((hL' t d).1 (hQL' t d hd)).1
  have hQO : ∀ t, ∀ d ∈ Q t, ∀ d0 ∈ O, M.vert d ≠ M.vert d0 :=
    fun t d hd => hL'zero t d (hQL' t d hd)
  obtain ⟨U, hUdef⟩ : ∃ U, U = M.layerUnion g Q := ⟨_, rfl⟩
  have hU : ∀ d, d ∈ U ↔ ∃ t, d ∈ Q t := by intro d; rw [hUdef]; exact K.mem_layerUnion hsub
  have hmemF' : ∀ d, d ∈ O ∪ U ↔ d ∈ O ∨ ∃ t, d ∈ Q t := by
    intro d; rw [Finset.mem_union, hU]
  have hF'O : ∀ d0 ∈ O, ∀ d ∈ O ∪ U, M.vert d = M.vert d0 → d ∈ O := by
    intro d0 hd0 d hd hv
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact h
    · exact absurd hv (hQO t d ht d0 hd0)
  have hdegT : ∀ d0 ∈ O, M.degIn (O ∪ U) (M.vert d0) = M.degIn F (M.vert d0) := by
    intro d0 hd0
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hOF d (hF'O d0 hd0 d h1 h2), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Finset.mem_union_left _ (hOF' d0 hd0 d h1 h2), h2⟩
  have hdegU : ∀ v, (∀ d0 ∈ O, M.vert d0 ≠ v) → M.degIn (O ∪ U) v = M.degIn U v := by
    intro v hv
    rw [CMap.degIn_eq_card, CMap.degIn_eq_card]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h2 (hv d h1)
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
  have hdegQ : ∀ t, ∀ d1 ∈ Q t, M.degIn (O ∪ U) (M.vert d1) = M.degIn (Q t) (M.vert d1) := by
    intro t d1 hd1
    rw [hdegU _ (fun d0 hd0 h => hQO t d1 hd1 d0 hd0 h.symm), hUdef]
    exact K.degIn_layerUnion_eq hgLip hsub hd1
  have hdeg0 : ∀ v, (∀ d0 ∈ O, M.vert d0 ≠ v) → (∀ t, ∀ d ∈ Q t, M.vert d ≠ v) →
      M.degIn (O ∪ U) v = 0 := by
    intro v h1 h2
    rw [hdegU v h1, hUdef]
    exact K.degIn_layerUnion_zero hsub h2
  have hFixedDeg' : ∀ k : Fin K.n, fdFixed Kk e1 k → M.degIn (O ∪ U) (K.t k) = 0 := by
    intro k hk
    apply hdeg0
    · intro d0 hd0 hv
      exact (M.fd_degIn_eq_zero_iff.1 (hFixedDeg k hk)) d0 (hOF d0 hd0) hv
    · intro t d hd hv
      exact hFixedG k hk t d (hsub t hd) hv
  have hBlockPath : ∀ k : Fin K.n, InBlock Kk e1 s e k →
      M.IsSimplePathIn (L' (c + fdLevG Kk e1 s e k)) (Q (c + fdLevG Kk e1 s e k)) (K.t k)
        (K.t (P'.π k)) := by
    intro k hk
    obtain ⟨hbB, hne, hlv⟩ := hBlockP' k hk
    exact hQall _ k (P'.π k) hne.symm hk hbB ((hBlockSt k hk _).2 rfl)
      ((hBlockSt _ hbB _).2 (by rw [hlv]))
  refine ⟨O ∪ U, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact Finset.mem_union_left _ (hOα d h)
    · obtain ⟨a, b, -, hp⟩ := hQpath t d ht
      exact (hmemF' _).2 (Or.inr ⟨t, hp.α_mem d ht⟩)
  ·
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · exact hF.avoid d (hOF d h)
    · exact (K.mem_layer.1 (hsub t ht)).1
  ·
    intro v
    by_cases h1 : ∃ d0 ∈ O, M.vert d0 = v
    · obtain ⟨d0, hd0, rfl⟩ := h1
      rw [hdegT d0 hd0]; exact hF.deg_le _
    by_cases h2 : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h2
      rw [hdegQ t d hd]
      obtain ⟨a, b, -, hp⟩ := hQpath t d hd
      exact M.fd_path_deg_le hp _
    · push_neg at h1 h2
      rw [hdeg0 v h1 h2]; omega
  ·
    intro i
    rcases fd_classify (s := s) heK (hkn i) with hb | ho | hx
    · have hne := (hBlockP' i hb).2.1
      have hp := hBlockPath i hb
      have hpos : 0 < M.degIn (Q (c + fdLevG Kk e1 s e i)) (K.t i) := by rw [hp.deg_x]; omega
      rw [CMap.degIn_eq_card] at hpos
      obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hd
      rw [if_neg hne, ← hd.2, hdegQ _ d hd.1, hd.2, hp.deg_x]
    · obtain ⟨d0, hd0, hv⟩ := hOuterT i ho
      rw [hNonblockP' i (fd_outer_facts hs hse heK ho).2.1, ← hv, hdegT d0 hd0, hv]
      exact hF.deg_t i
    · rw [(hFixedP i hx).2, if_pos rfl]
      exact hFixedDeg' i hx
  ·
    intro v hv
    by_cases h1 : ∃ d0 ∈ O, M.vert d0 = v
    · obtain ⟨d0, hd0, rfl⟩ := h1
      rw [hdegT d0 hd0]; exact hF.deg_ne_one _ hv
    by_cases h2 : ∃ t, ∃ d ∈ Q t, M.vert d = v
    · obtain ⟨t, d, hd, rfl⟩ := h2
      rw [hdegQ t d hd]
      obtain ⟨a, b, -, hp⟩ := hQpath t d hd
      rcases hp.deg_mid _ (hv a) (hv b) with h | h <;> omega
    · push_neg at h1 h2
      rw [hdeg0 v h1 h2]; omega
  ·
    intro i
    rcases fd_classify (s := s) heK (hkn i) with hb | ho | hx
    · exact M.fReach_mono (fun d hd => (hmemF' d).2 (Or.inr ⟨_, hd⟩)) (hBlockPath i hb).reach
    · obtain ⟨d0, hd0, hv⟩ := hOuterT i ho
      rw [hNonblockP' i (fd_outer_facts hs hse heK ho).2.1]
      have := hF.conn i
      rw [← hv] at this ⊢
      exact M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) (hreachO d0 hd0 _ this).1
    · rw [(hFixedP i hx).2]; exact Relation.ReflTransGen.refl
  ·
    intro d hd
    rcases (hmemF' d).1 hd with h | ⟨t, ht⟩
    · obtain ⟨i, hi⟩ := hF.noCycle d (hOF d h)
      exact ⟨i, M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) (hreachO d h _ hi).1⟩
    · obtain ⟨a, b, -, hp⟩ := hQpath t d ht
      exact ⟨a, M.fReach_mono (fun x hx => (hmemF' x).2 (Or.inr ⟨t, hx⟩)) (hp.conn d ht)⟩
  ·
    intro j hj d
    rcases fd_classify (s := s) heK (hkn j) with hb | ho | hx
    · exact absurd hb hj
    · obtain ⟨d0, hd0, hv⟩ := hOuterT j ho
      rw [← hv]
      constructor
      · rintro ⟨hdF, hr⟩
        obtain ⟨hr', hall⟩ := hreachO d0 hd0 _ hr
        exact ⟨Finset.mem_union_left _ (hall d hdF rfl),
          M.fReach_mono (fun x hx => Finset.mem_union_left _ hx) hr'⟩
      · rintro ⟨hdF', hr⟩
        have hstep : ∀ d' ∈ O ∪ U, (∀ x ∈ O ∪ U, M.vert x = M.vert d' → x ∈ O) →
            d' ∈ F ∧ (∀ x ∈ O ∪ U, M.vert x = M.head d' → x ∈ O) := by
          intro d' hd' hI
          exact ⟨hOF d' (hI d' hd' rfl),
            fun x hx hvx => hF'O (M.α d') (hOα d' (hI d' hd' rfl)) x hx hvx⟩
        obtain ⟨hr', hI⟩ := M.fd_fReach_restrict (fun w => ∀ x ∈ O ∪ U, M.vert x = w → x ∈ O)
          hstep (fun x hx hvx => hF'O d0 hd0 x hx hvx) hr
        exact ⟨hOF d (hI d hdF' rfl), hr'⟩
    · have h0F := hFixedDeg j hx
      have h0F' := hFixedDeg' j hx
      constructor
      · rintro ⟨hdF, hr⟩
        exact absurd (M.fd_eq_of_fReach h0F hr) ((M.fd_degIn_eq_zero_iff.1 h0F) d hdF)
      · rintro ⟨hdF', hr⟩
        exact absurd (M.fd_eq_of_fReach h0F' hr) ((M.fd_degIn_eq_zero_iff.1 h0F') d hdF')
end Disc
end GNW
end

-- === MOD 152: GNW.TorusFoldDisc ===
section
open Equiv Function
namespace GNW
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
theorem exists_fold_witness {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F', K.IsLinkage P' F' ∧ ∀ j : Fin K.n, ¬ InBlock Kk e1 s e j → ∀ d,
      (d ∈ F ∧ M.FReach F (K.t j) (M.vert d)) ↔ (d ∈ F' ∧ M.FReach F' (K.t j) (M.vert d)) :=
  K.fd_exists_fold_witness he1 he2 hs hse heK hn P P' hP hP' F hF f hf c hgap hFf hdist
theorem exists_fold_tutte {Kk e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s)
    (hse : s < e) (heK : e ≤ Kk) (hn : K.n = 2 * Kk + e1 + e2) (P P' : Pairing K.n)
    (hP : ∀ j : Fin K.n, (P.π j : ℕ) = stripNat Kk e1 j)
    (hP' : ∀ j : Fin K.n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j)
    (F : Finset D) (hF : K.IsLinkage P F) (f : M.Face → ℤ) (hf : K.IsLip f) (c : ℤ)
    (hgap : ∀ j : Fin K.n, f (K.gap j) = c + stripVal Kk e1 j)
    (hFf : ∀ d, M.vert d ≠ K.ω → M.head d ≠ K.ω → (d ∈ F ↔ f (M.face d) ≠ f (M.face (M.α d))))
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * Kk + e1 - 1 - j < K.n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * Kk + e1 - 1 - j, hj⟩)) :
    ∃ F'', K.IsLinkage P' F'' ∧ K.IsTutte F'' := by
  obtain ⟨F', hF', hsame⟩ := K.exists_fold_witness he1 he2 hs hse heK hn P P' hP hP' F hF f hf c
    hgap hFf hdist
  exact K.cor3 he1 he2 hs hse heK hn P P' hP hP' F F' hF hF' hsame
end Disc
end GNW
end

-- === MOD 153: GNW.TorusHamilton ===
section
namespace GNW
open SimpleGraph
private lemma isHamiltonianCycle_iff_isCycle_and_forall_mem_support_m153 {V : Type*} [DecidableEq V]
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
theorem isHamiltonian_of_twoRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (hHG : H ≤ G) (h2 : ∀ v, (H.neighborSet v).ncard = 2)
    (hconn : H.Connected) : G.IsHamiltonian := by
  intro _
  obtain ⟨v⟩ := hconn.nonempty
  have hcyc : H.IsCycles := fun w _ => h2 w
  have hn : (H.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [h2 v]; norm_num
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) rfl hn
  refine ⟨v, p.mapLe hHG, ?_⟩
  rw [isHamiltonianCycle_iff_isCycle_and_forall_mem_support_m153]
  refine ⟨hp.mapLe hHG, fun w => ?_⟩
  have hw : w ∈ (H.connectedComponentMk v).supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hconn.preconnected w v
  rw [← hverts, Walk.mem_verts_toSubgraph] at hw
  simpa [Walk.mapLe, Walk.support_map] using hw
end GNW
end

-- === MOD 154: GNW.TorusFoldGlue ===
section
open Equiv Function
namespace GNW
namespace Disc
open SimpleGraph
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
theorem isHamiltonian_of_glue {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : M.Vertex → V) (P : Pairing K.n) (F : Finset D) (hF : K.IsLinkage P F)
    (hspan : K.Spans F)
    (hedge : ∀ d, K.IsDiscDart d → G.Adj (p (M.vert d)) (p (M.head d)))
    (hinj : ∀ d d', K.IsDiscDart d → K.IsDiscDart d' → p (M.vert d) = p (M.vert d') →
      p (M.head d) = p (M.head d') → d = d')
    (hsurj : ∀ x : V, ∃ v, v ≠ K.ω ∧ p v = x)
    (hint : ∀ v w, v ≠ K.ω → w ≠ K.ω → v ≠ w → p v = p w → ∃ i, v = K.t i)
    (hdeg : ∀ i : Fin K.n,
      (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i) ∧ P.π j ≠ j).card = 2)
    (hconn : ∀ i j : Fin K.n,
      Relation.ReflTransGen (fun a b : Fin K.n => P.π a = b ∨ p (K.t a) = p (K.t b)) i j) :
    G.IsHamiltonian := by
  classical
  have hdisc : ∀ d ∈ F, K.IsDiscDart d := fun d hd =>
    ⟨hF.avoid d hd, hF.avoid (M.α d) (hF.α_mem d hd)⟩
  set rel : V → V → Prop := fun x y => ∃ d ∈ F, p (M.vert d) = x ∧ p (M.head d) = y with hrel
  set H : SimpleGraph V := SimpleGraph.fromRel rel with hH
  have hrel_symm : ∀ x y, rel x y → rel y x := by
    rintro x y ⟨d, hd, rfl, rfl⟩
    exact ⟨M.α d, hF.α_mem d hd, rfl, by simp [CMap.head]⟩
  have hrel_ne : ∀ x y, rel x y → x ≠ y := by
    rintro x y ⟨d, hd, rfl, rfl⟩
    exact (hedge d (hdisc d hd)).ne
  have hadj : ∀ x y, H.Adj x y ↔ rel x y := by
    intro x y
    rw [hH, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact hrel_symm _ _ h
    · intro h
      exact ⟨hrel_ne _ _ h, Or.inl h⟩
  have hHG : H ≤ G := by
    intro x y h
    obtain ⟨d, hd, rfl, rfl⟩ := (hadj x y).1 h
    exact hedge d (hdisc d hd)
  have hdeg_ω : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.degIn F v = 2 := by
    intro v hv hvt
    have hsel := hspan v hv
    have h0 : M.degIn F v ≠ 0 := by
      rcases hsel with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (hvt i)
    have h1 := hF.deg_ne_one v hvt
    have h2 := hF.deg_le v
    omega
  have hcard2 : ∀ x : V, (F.filter fun d => p (M.vert d) = x).card = 2 := by
    intro x
    obtain ⟨v₀, hv₀, rfl⟩ := hsurj x
    by_cases ht : ∃ i, v₀ = K.t i
    · obtain ⟨i, rfl⟩ := ht
      have hsplit : (F.filter fun d => p (M.vert d) = p (K.t i)) =
          (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i)).biUnion
            fun j => F.filter fun d => M.vert d = K.t j := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hd, hpd⟩
          have hvd : M.vert d ≠ K.ω := hF.avoid d hd
          by_cases heq : M.vert d = K.t i
          · exact ⟨i, rfl, hd, heq⟩
          · obtain ⟨j, hj⟩ := hint (M.vert d) (K.t i) hvd (K.t_ne_ω i) heq hpd
            exact ⟨j, by rw [← hj]; exact hpd, hd, hj⟩
        · rintro ⟨j, hj, hd, hvd⟩
          exact ⟨hd, by rw [hvd]; exact hj⟩
      rw [hsplit, Finset.card_biUnion]
      · have : ∀ j ∈ (Finset.univ.filter fun j : Fin K.n => p (K.t j) = p (K.t i)),
            (F.filter fun d => M.vert d = K.t j).card = if P.π j = j then 0 else 1 := by
          intro j _
          have := hF.deg_t j
          rw [CMap.degIn_eq_card] at this
          exact this
        rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, zero_add,
          Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_filter]
        rw [← hdeg i]
      · intro j _ j' _ hjj'
        rw [Function.onFun, Finset.disjoint_left]
        intro d hd hd'
        rw [Finset.mem_filter] at hd hd'
        exact hjj' (K.t_injective (hd.2.symm.trans hd'.2))
    · simp only [not_exists] at ht
      have hsame : (F.filter fun d => p (M.vert d) = p v₀) = F.filter fun d => M.vert d = v₀ := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hd, hpd⟩
          refine ⟨hd, ?_⟩
          by_contra hne
          obtain ⟨i, hi⟩ := hint v₀ (M.vert d) hv₀ (hF.avoid d hd) (Ne.symm hne) hpd.symm
          exact ht i hi
        · rintro ⟨hd, rfl⟩
          exact ⟨hd, rfl⟩
      rw [hsame]
      exact hdeg_ω v₀ hv₀ ht
  have h2 : ∀ x, (H.neighborSet x).ncard = 2 := by
    intro x
    have hset : H.neighborSet x =
        (((F.filter fun d => p (M.vert d) = x).image fun d => p (M.head d) : Finset V) : Set V) := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, hadj]
      constructor
      · rintro ⟨d, hd, h1, h2⟩
        exact ⟨d, ⟨hd, h1⟩, h2⟩
      · rintro ⟨d, ⟨hd, h1⟩, h2⟩
        exact ⟨d, hd, h1, h2⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, hcard2]
    intro d hd d' hd' heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd hd'
    exact hinj d d' (hdisc d hd.1) (hdisc d' hd'.1) (hd.2.trans hd'.2.symm) heq
  have hreachF : ∀ u w, M.FReach F u w → H.Reachable (p u) (p w) := by
    intro u w h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hst ih =>
      obtain ⟨d, hd, rfl, rfl⟩ := hst
      exact ih.trans ((hadj _ _).2 ⟨d, hd, rfl, rfl⟩).reachable
  have hreachT : ∀ i j : Fin K.n, H.Reachable (p (K.t i)) (p (K.t j)) := by
    intro i j
    induction hconn i j with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hst ih =>
      rename_i b c _
      rcases hst with h | h
      · rw [← h]; exact ih.trans (hreachF _ _ (hF.conn b))
      · rw [← h]; exact ih
  have i0 : Fin K.n := ⟨0, K.n_pos⟩
  have hbase : ∀ x, H.Reachable x (p (K.t i0)) := by
    intro x
    obtain ⟨v₀, hv₀, rfl⟩ := hsurj x
    rcases hspan v₀ hv₀ with h | ⟨i, rfl⟩
    · obtain ⟨d, hd⟩ := Finset.card_ne_zero.1 h
      rw [Finset.mem_filter] at hd
      obtain ⟨i, hi⟩ := hF.noCycle d hd.1
      rw [hd.2] at hi
      exact (hreachF _ _ hi).trans (hreachT i i0)
    · exact hreachT i i0
  have hconnH : H.Connected := by
    have : Nonempty V := ⟨p (K.t i0)⟩
    exact SimpleGraph.Connected.mk fun x y => (hbase x).trans (hbase y).symm
  exact isHamiltonian_of_twoRegular G H hHG h2 hconnH
end Disc
end GNW
namespace GNW
theorem stripFold_conn {β : Type*} {Kk e1 e2 s e n : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (hn : n = 2 * Kk + e1 + e2) (P' : Pairing n)
    (hP' : ∀ j : Fin n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j) (π : Fin n → β)
    (H1 : ∀ (i : ℕ) (hi1 : i - 1 < n) (hi2 : 2 * Kk + e1 - i < n), s ≤ i → i ≤ e →
      Relation.ReflTransGen (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b)
        ⟨2 * Kk + e1 - i, hi2⟩ ⟨i - 1, hi1⟩)
    (H2 : ∀ a : Fin n, ∃ (i : ℕ) (hi1 : i - 1 < n), s ≤ i ∧ i ≤ e ∧
      Relation.ReflTransGen (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b)
        a ⟨i - 1, hi1⟩) :
    ∀ a b : Fin n, Relation.ReflTransGen (fun a b : Fin n => P'.π a = b ∨ π a = π b) a b := by
  set R : Fin n → Fin n → Prop := fun a b => P'.π a = b ∨ π a = π b with hR
  have hRsymm : ∀ a b, R a b → R b a := by
    rintro a b (h | h)
    · left; rw [← h, P'.invol]
    · right; exact h.symm
  have hsymm : ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hRsymm _ _ hbc) ih
  have hout : ∀ a b, Relation.ReflTransGen
      (fun a b : Fin n => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b) a b →
      Relation.ReflTransGen R a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ?_
      rcases hbc with ⟨-, h⟩ | h
      · exact Or.inl h
      · exact Or.inr h
  have hlt : ∀ i, 1 ≤ i → i ≤ Kk → i - 1 < n := fun i h1 h2 => by omega
  have hlt' : ∀ i, 1 ≤ i → i ≤ Kk → 2 * Kk + e1 - i < n := fun i h1 h2 => by omega
  set p : ℕ → Fin n := fun i => if h : i - 1 < n then ⟨i - 1, h⟩ else ⟨0, by omega⟩ with hp
  have hpi : ∀ i (h : i - 1 < n), p i = ⟨i - 1, h⟩ := fun i h => by simp [hp, h]
  have hblock : ∀ i, s ≤ i → i ≤ e → Relation.ReflTransGen R (p i) (p s) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro his hie
      by_cases h0 : i = s
      · subst h0; exact Relation.ReflTransGen.refl
      by_cases h1 : i = s + 1
      · subst h1
        refine Relation.ReflTransGen.single (Or.inl ?_)
        apply Fin.ext
        rw [hpi (s + 1) (hlt (s + 1) (by omega) (by omega)), hpi s (hlt s hs (by omega)), hP']
        unfold stripFoldNat
        simp only
        split_ifs <;> omega
      ·
        have hq : P'.π (p i) = ⟨2 * Kk + e1 - (i - 2), hlt' (i - 2) (by omega) (by omega)⟩ := by
          apply Fin.ext
          rw [hpi i (hlt i (by omega) (by omega)), hP']
          unfold stripFoldNat
          simp only
          split_ifs <;> omega
        have h2 := H1 (i - 2) (hlt (i - 2) (by omega) (by omega)) (hlt' (i - 2) (by omega) (by omega))
          (by omega) (by omega)
        have h3 : Relation.ReflTransGen R (p i) (p (i - 2)) := by
          refine Relation.ReflTransGen.head (Or.inl hq) ?_
          rw [hpi (i - 2) (hlt (i - 2) (by omega) (by omega))]
          exact hout _ _ h2
        exact h3.trans (ih (i - 2) (by omega) (by omega) (by omega))
  have hall : ∀ a, Relation.ReflTransGen R a (p s) := by
    intro a
    obtain ⟨i, hi1, his, hie, ha⟩ := H2 a
    have := hblock i his hie
    rw [hpi i hi1] at this
    exact (hout _ _ ha).trans this
  intro a b
  exact (hall a).trans (hsymm _ _ (hall b))
end GNW
end

-- === MOD 155: GNW.TorusFoldCyc ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
namespace FoldCyc
open FamHeight
lemma vert_of_mem_sector {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) {d : D}
    (hd : d ∈ S.sector i) : M.vert d = M.vert (S.inC i) := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
  exact vert_pow _ _
lemma mem_sector {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) {j : ℕ} (hj : j < S.sectorLen i) :
    (M.σ ^ (j + 1)) (S.inC i) ∈ S.sector i :=
  Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩
lemma sum_ind_le_one {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) ≤ 1 := by
  calc ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0)
      = (((S.sector i).filter (· ∈ A)).card : ℤ) := by rw [Finset.sum_boole]
    _ ≤ ((A.filter fun d => M.vert d = M.vert (S.inC i)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card fun d hd => by
          rw [Finset.mem_filter] at hd ⊢
          exact ⟨hd.2, vert_of_mem_sector S i hd.1⟩
    _ ≤ 1 := by exact_mod_cast hA.out_le _
lemma sum_flow_eq (A : Finset D) {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow A d = ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) -
      ∑ d ∈ S.sector i, (if M.α d ∈ A then (1 : ℤ) else 0) := by
  unfold flow
  rw [Finset.sum_sub_distrib]
lemma sector_flow_le_one {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, M.flow A d ≤ 1 := by
  rw [sum_flow_eq]
  have h1 := sum_ind_le_one hA S i
  have h2 : 0 ≤ ∑ d ∈ S.sector i, (if M.α d ∈ A then (1 : ℤ) else 0) :=
    Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num
  linarith
lemma α_not_mem_of_sector {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) (h1 : ∑ d ∈ S.sector i, M.flow A d = 1) {d : D} (hd : d ∈ S.sector i) :
    M.α d ∉ A := by
  intro hαd
  rw [sum_flow_eq] at h1
  have h2 := sum_ind_le_one hA S i
  have h3 : (if M.α d ∈ A then (1 : ℤ) else 0) ≤
      ∑ x ∈ S.sector i, (if M.α x ∈ A then (1 : ℤ) else 0) :=
    Finset.single_le_sum (f := fun x => if M.α x ∈ A then (1 : ℤ) else 0)
      (fun x _ => by split_ifs <;> norm_num) hd
  simp only [hαd, ↓reduceIte] at h3
  linarith
lemma exists_mem_sector {A : Finset D} {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1))
    (h1 : ∑ d ∈ S.sector i, M.flow A d = 1) : ∃ d ∈ S.sector i, d ∈ A := by
  by_contra hne
  have h0 : ∑ d ∈ S.sector i, M.flow A d ≤ 0 := by
    refine Finset.sum_nonpos fun d hd => ?_
    have : d ∉ A := fun hdA => hne ⟨d, hd, hdA⟩
    unfold flow
    simp only [this, ↓reduceIte]
    split_ifs <;> norm_num
  linarith
end FoldCyc
open FoldCyc FamHeight
theorem sector_flow_eq_one (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow A d = 1 := by
  have hcr := hτ.1 n S A hA.balanced
  unfold VFCurve.crossing at hcr
  rw [← hSA] at hcr
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ∑ d ∈ S.sector j, M.flow A d :=
    fun j _ => sub_nonneg.2 (sector_flow_le_one hA S j)
  have h0 : ∑ j, (1 - ∑ d ∈ S.sector j, M.flow A d) = 0 := by
    rw [Finset.sum_sub_distrib, hcr]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hle).1 h0 i (Finset.mem_univ _)
  linarith
theorem exists_mem_vertex (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∃ d ∈ A, M.vert d = S.vertex i := by
  obtain ⟨d, hd, hdA⟩ := exists_mem_sector S i (sector_flow_eq_one hτ hA S hSA i)
  exact ⟨d, hdA, vert_of_mem_sector S i hd⟩
theorem dvd_sub_of_mem_cyc (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a) {k : ℕ} (hk : (M.famCycles A).card = k) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {C : Finset D} (hC : C ∈ M.famCycles A) {i j : Fin (n + 1)}
    (hi : ∃ d ∈ C, M.vert d = S.vertex i) (hj : ∃ d ∈ C, M.vert d = S.vertex j) :
    (k : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
  classical
  obtain ⟨hCcyc, hCA⟩ := hA.mem_famCycles hC
  have hCf : M.IsFamily C := hCcyc.isFamily
  have hclsA : τ.cls A = k • a := by
    rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const, hk]
  have hdetA : ∀ w, det (τ.cls A) w = (k : ℤ) * det (τ.cls C) w := by
    intro w
    rw [hclsA, hcyc C hC]
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  obtain ⟨hgA, hσA, hshA⟩ := exists_height hτ A hA.balanced
  obtain ⟨hgC, hσC, hshC⟩ := exists_height hτ C hCf.balanced
  obtain ⟨PA, hPA⟩ : ∃ P : D → ℤ, ∀ d, P d = hgA (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ P : D → ℤ, ∀ d, P d = hgC (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  have hPAσ : ∀ x, PA (M.σ x) = PA x + M.flow A x := by
    intro x; rw [hPA, hPA]; exact hgt_σ hσA x
  have hPCσ : ∀ x, PC (M.σ x) = PC x + M.flow C x := by
    intro x; rw [hPC, hPC]; exact hgt_σ hσC x
  have hPAφ : ∀ d, PA d = PA (M.σ (M.α d)) + det (τ.cls A) (τ.ω d) := by
    intro d; rw [hPA, hPA]; exact hgt_φ hshA d
  have hPCφ : ∀ d, PC d = PC (M.σ (M.α d)) + det (τ.cls C) (τ.ω d) := by
    intro d; rw [hPC, hPC]; exact hgt_φ hshC d
  obtain ⟨f, hfdef⟩ : ∃ f : D → ℤ, ∀ x, f x = M.flow A x - (k : ℤ) * M.flow C x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D → ℤ, ∀ d, Ψ d = PA d - (k : ℤ) * PC d := ⟨_, fun _ => rfl⟩
  have hΨσ : ∀ x, Ψ (M.σ x) = Ψ x + f x := by
    intro x; rw [hΨ, hΨ, hPAσ, hPCσ, hfdef]; ring
  have hΨφ : ∀ d, Ψ (M.φ d) = Ψ d := by
    intro d
    have e1 := hPAφ d
    have e2 := hPCφ d
    rw [hdetA] at e1
    rw [hΨ, hΨ, M.φ_apply]
    linear_combination -e1 + (k : ℤ) * e2
  have hΨface : ∀ x y, M.face x = M.face y → Ψ x = Ψ y := fun x y h =>
    sameCycle_const hΨφ ((M.face_eq_iff x y).1 h)
  have hΨnext : ∀ d ∈ C, Ψ (M.famNext C d) = Ψ d := by
    intro d hd
    have e1 := walk hA hPAσ (hCA hd)
    have e2 := walk hCf hPCσ hd
    have e3 := hA.famNext_of_subset hCf hCA hd
    rw [← hΨφ d, M.φ_apply, hΨ, hΨ, e2, e3, e1]
  obtain ⟨d₀, hd₀C, hd₀v⟩ := hi
  have hΨC : ∀ d ∈ C, Ψ d = Ψ d₀ := by
    intro d hd
    obtain ⟨t, rfl⟩ := hCcyc.exists_iterate hd₀C hd
    clear hd
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', hΨnext _ (hCf.famNext_iterate_mem hd₀C t), ih]
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : D → ℤ, ∀ c, Φ c = Ψ (M.σ c) := ⟨_, fun _ => rfl⟩
  have hΦ : ∀ c, Φ (M.σ c) = Φ c + f (M.σ c) := by
    intro c; rw [hΦdef, hΦdef, hΨσ]
  have hsec : ∀ i, Φ (S.outC i) = Φ (S.inC i) + ∑ d ∈ S.sector i, f d := by
    intro i
    rw [S.sum_sector f i, ← S.pow_sectorLen i, potential_pow' hΦ]
  have hstep : ∀ i : Fin (n + 1), (k : ℤ) ∣ Φ (S.inC (i + 1)) - Φ (S.inC i) - 1 := by
    intro i
    have e1 : Φ (S.outC i) = Φ (S.inC (i + 1)) := by
      rw [hΦdef, hΦdef]
      exact hΨface _ _ (S.same_face i)
    have e2 := hsec i
    have e3 : ∑ d ∈ S.sector i, f d =
        ∑ d ∈ S.sector i, M.flow A d - (k : ℤ) * ∑ d ∈ S.sector i, M.flow C d := by
      simp only [hfdef]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [sector_flow_eq_one hτ hA S hSA i] at e3
    refine ⟨-∑ d ∈ S.sector i, M.flow C d, ?_⟩
    rw [← e1, e2, e3]
    ring
  have hind : ∀ i : Fin (n + 1), (k : ℤ) ∣ Φ (S.inC i) - Φ (S.inC 0) - ((i : ℕ) : ℤ) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h1 := hstep i.castSucc
      rw [Fin.coeSucc_eq_succ] at h1
      have h2 := dvd_add h1 ih
      rwa [show (Φ (S.inC i.succ) - Φ (S.inC i.castSucc) - 1) +
            (Φ (S.inC i.castSucc) - Φ (S.inC 0) - ((i.castSucc : ℕ) : ℤ)) =
            Φ (S.inC i.succ) - Φ (S.inC 0) - ((i.succ : ℕ) : ℤ) by
          simp only [Fin.val_succ, Fin.val_castSucc]
          push_cast
          ring] at h2
  have hon : ∀ i : Fin (n + 1), (∃ d ∈ C, M.vert d = S.vertex i) → Φ (S.inC i) = Ψ d₀ := by
    rintro i ⟨o, hoC, hov⟩
    have hs1 := sector_flow_eq_one hτ hA S hSA i
    obtain ⟨o', ho'sec, ho'A⟩ := exists_mem_sector S i hs1
    have hoo' : o' = o :=
      hA.out_unique ho'A (hCA hoC) ((vert_of_mem_sector S i ho'sec).trans hov.symm)
    have ho'C : o' ∈ C := hoo' ▸ hoC
    obtain ⟨r, hr, hro⟩ := Finset.mem_image.1 ho'sec
    have hrm : r < S.sectorLen i := Finset.mem_range.1 hr
    have hex : ∃ r, (M.σ ^ (r + 1)) (S.inC i) = o' := ⟨r, hro⟩
    have hr₀spec : (M.σ ^ (Nat.find hex + 1)) (S.inC i) = o' := Nat.find_spec hex
    have hr₀le : Nat.find hex ≤ r := Nat.find_min' hex hro
    have hz : ∀ j ∈ Finset.range (Nat.find hex), f ((M.σ ^ (j + 1)) (S.inC i)) = 0 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hxsec : (M.σ ^ (j + 1)) (S.inC i) ∈ S.sector i := mem_sector S i (by omega)
      have hαx : M.α ((M.σ ^ (j + 1)) (S.inC i)) ∉ A := α_not_mem_of_sector hA S i hs1 hxsec
      have hxo : (M.σ ^ (j + 1)) (S.inC i) ≠ o' := Nat.find_min hex hj'
      have hxA : (M.σ ^ (j + 1)) (S.inC i) ∉ A := fun hxA => hxo (hA.out_unique hxA ho'A
        ((vert_of_mem_sector S i hxsec).trans (vert_of_mem_sector S i ho'sec).symm))
      have hxC : (M.σ ^ (j + 1)) (S.inC i) ∉ C := fun h => hxA (hCA h)
      have hαxC : M.α ((M.σ ^ (j + 1)) (S.inC i)) ∉ C := fun h => hαx (hCA h)
      rw [hfdef]
      simp [flow, hxA, hαx, hxC, hαxC]
    have hfo : f o' = 1 - k := by
      rw [hfdef]
      simp [flow, ho'A, hA.α_not_mem _ ho'A, ho'C, hCf.α_not_mem _ ho'C]
    have e1 := potential_pow' hΦ (Nat.find hex + 1) (S.inC i)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero hz, hr₀spec, hfo] at e1
    have e2 : Φ o' = Ψ o' + f o' := by rw [hΦdef, hΨσ]
    rw [hfo] at e2
    rw [← hΨC o' ho'C]
    linarith
  have hYi := hon i ⟨d₀, hd₀C, hd₀v⟩
  have hYj := hon j hj
  have h := dvd_sub (hind j) (hind i)
  rw [hYi, hYj] at h
  rwa [show (Ψ d₀ - Φ (S.inC 0) - ((j : ℕ) : ℤ)) - (Ψ d₀ - Φ (S.inC 0) - ((i : ℕ) : ℤ)) =
      (i : ℤ) - (j : ℤ) by ring] at h
end GNW.CMap.TorusCoords
end

-- === MOD 156: GNW.TorusTightDefs ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
lemma tdet_sub_left (x y z : ℤ × ℤ) : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
section RowNext
variable (M : CMap D)
public noncomputable def rowNext (A : Finset D) (d : D) : D :=
  open Classical in
  if h : ∃ e ∈ A, M.vert e = M.head d then Classical.choose h else d
public noncomputable def rowPrev (A : Finset D) (d : D) : D :=
  open Classical in
  if h : ∃ e ∈ A, M.head e = M.vert d then Classical.choose h else d
public noncomputable def orb (A : Finset D) (d : D) : Finset D :=
  open Classical in
  A.filter fun e => ∃ k : ℕ, (M.rowNext A)^[k] d = e
end RowNext
namespace IsFamily
variable {M : CMap D} {A : Finset D} (hA : M.IsFamily A)
include hA
lemma rowNext_spec {d : D} (hd : d ∈ A) : M.rowNext A d ∈ A ∧ M.vert (M.rowNext A d) = M.head d := by
  have h : ∃ e ∈ A, M.vert e = M.head d := (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩
  unfold rowNext
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h
lemma rowPrev_spec {d : D} (hd : d ∈ A) : M.rowPrev A d ∈ A ∧ M.head (M.rowPrev A d) = M.vert d := by
  have h : ∃ e ∈ A, M.head e = M.vert d := (hA.exists_head_iff (M.vert d)).2 ⟨d, hd, rfl⟩
  unfold rowPrev
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h
lemma rowNext_mem {d : D} (hd : d ∈ A) : M.rowNext A d ∈ A := (hA.rowNext_spec hd).1
lemma vert_rowNext {d : D} (hd : d ∈ A) : M.vert (M.rowNext A d) = M.head d :=
  (hA.rowNext_spec hd).2
lemma rowPrev_mem {d : D} (hd : d ∈ A) : M.rowPrev A d ∈ A := (hA.rowPrev_spec hd).1
lemma head_rowPrev {d : D} (hd : d ∈ A) : M.head (M.rowPrev A d) = M.vert d :=
  (hA.rowPrev_spec hd).2
lemma rowNext_rowPrev {d : D} (hd : d ∈ A) : M.rowNext A (M.rowPrev A d) = d :=
  hA.out_unique (hA.rowNext_mem (hA.rowPrev_mem hd)) hd
    (by rw [hA.vert_rowNext (hA.rowPrev_mem hd), hA.head_rowPrev hd])
lemma rowPrev_rowNext {d : D} (hd : d ∈ A) : M.rowPrev A (M.rowNext A d) = d :=
  hA.in_unique (hA.rowPrev_mem (hA.rowNext_mem hd)) hd
    (by rw [hA.head_rowPrev (hA.rowNext_mem hd), hA.vert_rowNext hd])
lemma eq_rowPrev {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.head e = M.vert d) :
    e = M.rowPrev A d :=
  hA.in_unique he (hA.rowPrev_mem hd) (by rw [h, hA.head_rowPrev hd])
lemma eq_rowNext {d e : D} (hd : d ∈ A) (he : e ∈ A) (h : M.vert e = M.head d) :
    e = M.rowNext A d :=
  hA.out_unique he (hA.rowNext_mem hd) (by rw [h, hA.vert_rowNext hd])
lemma vIn_vert {d : D} (hd : d ∈ A) : M.vIn A (M.vert d) = Sum.inl (M.rowPrev A d) := by
  rw [← hA.head_rowPrev hd]
  exact hA.vIn_head (hA.rowPrev_mem hd)
end IsFamily
namespace VFCurve
variable {M : CMap D} {n : ℕ} (S : M.VFCurve n)
lemma tsum_inC_succ {A : Type*} [AddCommMonoid A] (g : D → A) :
    ∑ i, g (S.inC (i + 1)) = ∑ i, g (S.inC i) :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => g (S.inC i))
end VFCurve
namespace TorusCoords
variable {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
theorem curveCls_eq_sumG (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = ∑ i, (G (M.σ (S.inC (i + 1))) - G (M.σ (S.outC i))) := by
  unfold curveCls segDisp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← S.pow_segLen i, potential_pow hG]
  abel
theorem curveCls_eq_sumG' (S : M.VFCurve n) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    τ.curveCls S = ∑ i, (G (M.σ (S.inC i)) - G (M.σ (S.outC i))) := by
  rw [τ.curveCls_eq_sumG S hG, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    S.tsum_inC_succ (fun d => G (M.σ d))]
public structure TightSetup (τ : M.TorusCoords) where
  A : Finset D
  hA : M.IsFamily A
  Y : ℤ × ℤ
  p : ℤ × ℤ
  hp : Lattice.Primitive p
  hpY : 0 < det p Y
  hcyc : ∀ d ∈ A, ∑ e ∈ M.orb A d, τ.ω e = p
  hN : 0 < det (τ.cls A) Y
  G : D → ℤ × ℤ
  hG : ∀ d, G (M.φ d) = G d + τ.ω d
  P : M.Node → ℤ
  hP : ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + det (M.arcCls τ.ω a) Y
  H : D × ℤ × ℤ → ℤ
  H_σ : ∀ (d : D) (z : ℤ × ℤ), H (M.σ d, z) = H (d, z) + M.flow A (M.σ d)
  H_face : ∀ (d : D) (z : ℤ × ℤ) (d' : D) (z' : ℤ × ℤ), M.face (M.σ d) = M.face (M.σ d') →
    z - G (M.σ d) = z' - G (M.σ d') → H (d, z) = H (d', z')
  H_shift : ∀ (d : D) (z w : ℤ × ℤ), H (d, z + w) = H (d, z) + det (τ.cls A) w
  hsurj : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y
namespace TightSetup
variable {τ : M.TorusCoords} (T : τ.TightSetup)
public noncomputable def lo (q : D × ℤ × ℤ) : ℤ :=
  T.P (M.vIn T.A (M.vert q.1)) + det (q.2 - M.nodeVolt τ.ω (M.vIn T.A (M.vert q.1))) T.Y
public noncomputable def hi (q : D × ℤ × ℤ) : ℤ := T.P (M.vOut T.A (M.vert q.1)) + det q.2 T.Y
public def lev (o : D) (z : ℤ × ℤ) : ℤ := T.H (M.σ.symm o, z)
public def IsX (o : D) (z : ℤ × ℤ) : Prop := o ∈ T.A ∧ T.lo (o, z) ≤ 0 ∧ 0 < T.hi (o, z)
public def g (q : D × ℤ × ℤ) : Prop := 0 < T.lo q ∨ 0 < T.lo (τ.cover.α q)
lemma lo_σ (d : D) (z : ℤ × ℤ) : T.lo (M.σ d, z) = T.lo (d, z) := by
  simp [lo]
lemma hi_σ (d : D) (z : ℤ × ℤ) : T.hi (M.σ d, z) = T.hi (d, z) := by
  simp [hi]
lemma lo_of_vert {d d' : D} (h : M.vert d = M.vert d') (z : ℤ × ℤ) :
    T.lo (d, z) = T.lo (d', z) := by
  simp [lo, h]
lemma hi_of_vert {d d' : D} (h : M.vert d = M.vert d') (z : ℤ × ℤ) :
    T.hi (d, z) = T.hi (d', z) := by
  simp [hi, h]
lemma lo_shift (d : D) (z w : ℤ × ℤ) : T.lo (d, z + w) = T.lo (d, z) + det w T.Y := by
  simp only [lo]
  rw [show z + w - M.nodeVolt τ.ω (M.vIn T.A (M.vert d)) =
    (z - M.nodeVolt τ.ω (M.vIn T.A (M.vert d))) + w by abel, det_add_left]
  ring
lemma hi_shift (d : D) (z w : ℤ × ℤ) : T.hi (d, z + w) = T.hi (d, z) + det w T.Y := by
  simp only [hi, det_add_left]
  ring
lemma lo_shiftY (d : D) (z : ℤ × ℤ) : T.lo (d, z + T.Y) = T.lo (d, z) := by
  rw [lo_shift, det_self, add_zero]
lemma hi_shiftY (d : D) (z : ℤ × ℤ) : T.hi (d, z + T.Y) = T.hi (d, z) := by
  rw [hi_shift, det_self, add_zero]
lemma lo_le_hi (q : D × ℤ × ℤ) : T.lo q ≤ T.hi q := by
  have h := T.hP ⟨M.vIn T.A (M.vert q.1), none, M.vOut T.A (M.vert q.1)⟩
    (Or.inl ⟨M.vert q.1, rfl⟩)
  simp only [arcCls, labVolt, add_zero] at h
  simp only [lo, hi]
  rw [tdet_sub_left]
  linarith
lemma lo_le_hi_α (q : D × ℤ × ℤ) : T.lo q ≤ T.hi (τ.cover.α q) := by
  have h := T.hP ⟨M.vIn T.A (M.vert q.1), some q.1, M.vOut T.A (M.head q.1)⟩
    (Or.inr ⟨q.1, rfl⟩)
  simp only [arcCls, labVolt] at h
  simp only [lo, hi, cover_α_apply]
  have e : M.vert (M.α q.1) = M.head q.1 := rfl
  rw [e, tdet_sub_left, det_add_left]
  rw [det_add_left] at h
  linarith
lemma lo_le_hi_α' (q : D × ℤ × ℤ) : T.lo (τ.cover.α q) ≤ T.hi q := by
  have h := T.lo_le_hi_α (τ.cover.α q)
  rwa [τ.cover.α_α] at h
lemma lev_shift (o : D) (z w : ℤ × ℤ) : T.lev o (z + w) = T.lev o z + det (τ.cls T.A) w :=
  T.H_shift _ _ _
lemma hi_of_mem {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.hi (o, z) = T.P (Sum.inl o) + det z T.Y := by
  simp only [hi]
  rw [T.hA.vOut_vert ho]
lemma lo_of_mem {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lo (o, z) = T.P (Sum.inl (M.rowPrev T.A o)) + det (z - τ.ω (M.rowPrev T.A o)) T.Y := by
  simp only [lo]
  rw [T.hA.vIn_vert ho]
  rfl
lemma isX_shiftY {o : D} {z : ℤ × ℤ} : T.IsX o (z + T.Y) ↔ T.IsX o z := by
  simp only [IsX, lo_shiftY, hi_shiftY]
end TightSetup
end TorusCoords
end CMap
end GNW
end

-- === MOD 157: GNW.TorusFoldCut ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D]
theorem sum_smul_eq_neg_sum_pot (M' : CMap D) (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M'.α d) = -ω d)
    (c : D → ℤ) (g : M'.Face → ℤ)
    (hg : ∀ e, g (M'.face (M'.α e)) = g (M'.face e) + (c e - c (M'.α e))) :
    ∑ d, c d • ω d = -∑ d, g (M'.face d) • ω d := by
  set X := ∑ d, c d • ω d with hX
  set Y := ∑ d, g (M'.face d) • ω d with hY
  have hcα : ∑ d, c (M'.α d) • ω d = -X := by
    rw [← Equiv.sum_comp M'.α (fun d => c (M'.α d) • ω d)]
    simp only [M'.α_α', hω, smul_neg, Finset.sum_neg_distrib, hX]
  have hgα : ∑ d, g (M'.face (M'.α d)) • ω d = -Y := by
    rw [← Equiv.sum_comp M'.α (fun d => g (M'.face (M'.α d)) • ω d)]
    simp only [M'.α_α', hω, smul_neg, Finset.sum_neg_distrib, hY]
  have h1 : ∑ d, (c d - c (M'.α d)) • ω d = X + X := by
    simp only [sub_smul, Finset.sum_sub_distrib, hcα, ← hX, sub_neg_eq_add]
  have h2 : ∑ d, (c d - c (M'.α d)) • ω d = -Y - Y := by
    have e : ∀ d, (c d - c (M'.α d)) = g (M'.face (M'.α d)) - g (M'.face d) := fun d => by
      rw [hg]; ring
    simp only [e, sub_smul, Finset.sum_sub_distrib, hgα, ← hY]
  have h3 : X + X = -Y - Y := h1.symm.trans h2
  have h4 := congrArg Prod.fst h3
  have h5 := congrArg Prod.snd h3
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
    Prod.snd_neg] at h4 h5
  exact Prod.ext (by simp only [Prod.fst_neg]; linarith) (by simp only [Prod.snd_neg]; linarith)
namespace VFCurve
variable {M : CMap D} {n : ℕ} (S : M.VFCurve n)
theorem sum_pot_smul_ω_cut (τ : M.TorusCoords) (hS : S.IsSimple) (g : S.cut.Face → ℤ) :
    ∑ d, g (S.cut.face d) • τ.ω d =
      (g (S.cut.cornerFace (S.inC 0)) - g (S.cut.cornerFace (S.outC 0))) • τ.curveCls S := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  set Hin := S.cut.cornerFace (S.inC 0) with hHin
  set Hout := S.cut.cornerFace (S.outC 0) with hHout
  have hsplit : ∀ d, τ.ω d = (G (S.cut.φ d) - G d) - (G (S.cut.φ d) - G (M.φ d)) := by
    intro d; rw [hG]; abel
  have htel : ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G d) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    have : ∑ d, g (S.cut.face d) • G (S.cut.φ d) = ∑ d, g (S.cut.face d) • G d := by
      rw [← Equiv.sum_comp S.cut.φ (fun d => g (S.cut.face d) • G d)]
      simp only [S.cut.face_φ]
    rw [this, sub_self]
  set T1 : Finset D := Finset.univ.image fun i => M.α (S.inC i) with hT1
  set T2 : Finset D := Finset.univ.image fun i => M.α (S.outC i) with hT2
  have hinj1 : Injective fun i => M.α (S.inC i) :=
    fun i j h => inC_injective hS (M.α.injective h)
  have hinj2 : Injective fun i => M.α (S.outC i) :=
    fun i j h => outC_injective hS (M.α.injective h)
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
    exact inC_ne_outC hS i j (M.α.injective hj).symm
  have hzero : ∀ d ∉ T1 ∪ T2, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) = 0 := by
    intro d hd
    have hne : ∀ i, M.α d ≠ S.inC i ∧ M.α d ≠ S.outC i := by
      intro i
      constructor
      · intro h
        apply hd
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [← h, M.α_α']
      · intro h
        apply hd
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [← h, M.α_α']
    rw [cut_φ_of_ne hne, sub_self, smul_zero]
  have hface_in : ∀ i, S.cut.face (M.α (S.inC i)) = Hin := by
    intro i
    rw [hHin, ← cut_α S, ← cornerFace_eq, cut_cornerFace_inC hS i 0]
  have hface_out : ∀ i, S.cut.face (M.α (S.outC i)) = Hout := by
    intro i
    rw [hHout, ← cut_α S, ← cornerFace_eq, cut_cornerFace_outC hS i 0]
  have hcorr : ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) =
      (g Hin - g Hout) • ∑ i, (G (M.σ (S.outC i)) - G (M.σ (S.inC i))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (T1 ∪ T2)) (fun d _ hd => hzero d hd),
      Finset.sum_union hdisj, hT1, hT2, Finset.sum_image (fun i _ j _ h => hinj1 h),
      Finset.sum_image (fun i _ j _ h => hinj2 h)]
    simp only [hface_in, hface_out, cut_φ_α_inC hS, cut_φ_α_outC hS, M.φ_apply, M.α_α']
    try rw [Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, ← neg_sub (G (M.σ (S.outC i))) (G (M.σ (S.inC i))), smul_neg]
    abel
  have hcls := τ.curveCls_eq_sumG' S hG
  calc ∑ d, g (S.cut.face d) • τ.ω d
      = ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G d) -
          ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [← smul_sub, ← hsplit]
    _ = (g Hin - g Hout) • τ.curveCls S := by
        rw [htel, hcorr, zero_sub, hcls, ← smul_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [neg_sub]
theorem pairN_eq_of_cut_pot (τ : M.TorusCoords) (hS : S.IsSimple) (c : D → ℤ)
    (g : S.cut.Face → ℤ) (hg : ∀ e, g (S.cut.face (M.α e)) = g (S.cut.face e) + M.flowN c e) :
    τ.pairN c =
      (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0))) • τ.curveCls S := by
  unfold TorusCoords.pairN
  rw [sum_smul_eq_neg_sum_pot S.cut τ.ω (fun d => τ.ω_α d) c g (fun e => hg e),
    sum_pot_smul_ω_cut S τ hS g, ← neg_smul, neg_sub]
end VFCurve
end CMap
end GNW
end

-- === MOD 158: GNW.TorusFoldHA ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma ha_exists_high (d : D) (hd : CA.Split d) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ M.vert (CD.c (-j)) = M.vert d := by
  obtain ⟨d', hd'v, hd'H⟩ := CD.high_ex d hd
  have hs' : CA.Split d' := (CA.split_iff_of_vert_eq hd'v).2 hd
  obtain ⟨j, hj⟩ := CD.split d' hs'
  refine ⟨j, ?_, (CA.vert_eq_of_disc_vert_eq hj).symm.trans hd'v⟩
  by_contra hjK
  push_neg at hjK
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h1 | h1
  · exact (CD.mixed j (Or.inl ⟨hjK, h1⟩) d' hj).1 hd'H
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h2 | h2
  · exact CylArc.lk_not_high_low hs' hd'H (CD.low j h1 h2 d' hj)
  · exact (CD.mixed j (Or.inr h2) d' hj).1 hd'H
public def _milestoneProp_6 : Prop := ∀ {D : Type} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hS : S.IsSimple), CD.Kk = n + 1 + (Finset.univ.filter fun k : Fin (CA.m + 1) =>
      ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).card
public def haAK (A : Finset D) : Finset (D ⊕ (Fin (CD.m' + 1) × Bool)) :=
  (A ∪ A.image M.α).map ⟨Sum.inl, Sum.inl_injective⟩
lemma mem_haAK_inl {A : Finset D} {z : D} : Sum.inl z ∈ CD.haAK A ↔ z ∈ A ∨ M.α z ∈ A := by
  simp only [haAK, Finset.mem_map, Finset.mem_union, Finset.mem_image,
    Function.Embedding.coeFn_mk, Sum.inl.injEq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with hw | ⟨a, ha, rfl⟩
    · exact Or.inl hw
    · right; rw [M.α_α']; exact ha
  · rintro (h | h)
    · exact ⟨z, Or.inl h, rfl⟩
    · exact ⟨z, Or.inr ⟨M.α z, h, M.α_α' z⟩, rfl⟩
lemma exists_inl_of_mem_haAK {A : Finset D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)}
    (hx : x ∈ CD.haAK A) : ∃ z, x = Sum.inl z := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hx
  exact ⟨z, rfl⟩
end CylDisc
namespace CylArc
variable (CA : CylArc S)
public def haOut (A : Finset D) (d0 : D) : Finset D := A.filter fun z => CA.disc.vert z = CA.disc.vert d0
public def haIn (A : Finset D) (d0 : D) : Finset D :=
  A.filter fun e => CA.disc.vert (M.α e) = CA.disc.vert d0
variable {CA}
lemma ha_cnt_not_split {A : Finset D} (hA : M.IsFamily A) {d0 : D} (h0 : ¬ CA.Split d0) :
    (CA.haOut A d0).card = (CA.haIn A d0).card ∧ (CA.haOut A d0).card ≤ 1 := by
  have e1 : CA.haOut A d0 = A.filter fun z => M.vert z = M.vert d0 := by
    unfold haOut
    exact Finset.filter_congr fun z _ => CylArc.lk_disc_vert_iff_of_not_split h0 z
  have e2 : CA.haIn A d0 = A.filter fun e => M.head e = M.vert d0 := by
    unfold haIn
    exact Finset.filter_congr fun e _ => CylArc.lk_disc_vert_iff_of_not_split h0 (M.α e)
  rw [e1, e2]
  exact ⟨(hA.in_eq_out _).symm, hA.out_le _⟩
end CylArc
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma ha_deg {A : Finset D} (hA : M.IsFamily A) (d0 : D) :
    (CA.disc.addApex CD.m' CD.c).degIn (CD.haAK A)
        ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)) =
      (CA.haOut A d0).card + (CA.haIn A d0).card := by
  classical
  have e : (CD.haAK A).filter (fun x => (CA.disc.addApex CD.m' CD.c).vert x =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d0)) =
      (CA.haOut A d0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (CA.haIn A d0).image (fun e => Sum.inl (M.α e)) := by
    ext x
    rcases x with z | p
    · rw [Finset.mem_filter, mem_haAK_inl, lk_vert_inl, Finset.mem_union, Finset.mem_map,
        Finset.mem_image]
      simp only [CylArc.haOut, CylArc.haIn, Finset.mem_filter, Function.Embedding.coeFn_mk, Sum.inl.injEq]
      constructor
      · rintro ⟨hz | hz, hv⟩
        · exact Or.inl ⟨z, ⟨hz, hv⟩, rfl⟩
        · refine Or.inr ⟨M.α z, ⟨hz, ?_⟩, M.α_α' z⟩
          rw [M.α_α']; exact hv
      · rintro (⟨w, ⟨hw, hv⟩, rfl⟩ | ⟨w, ⟨hw, hv⟩, rfl⟩)
        · exact ⟨Or.inl hw, hv⟩
        · refine ⟨Or.inr ?_, hv⟩
          rw [M.α_α']; exact hw
    · rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_image]
      simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false,
        iff_false, not_and]
      intro hx
      obtain ⟨z, hz⟩ := CD.exists_inl_of_mem_haAK hx
      cases hz
  have hdisj : Disjoint ((CA.haOut A d0).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((CA.haIn A d0).image
        (fun e => (Sum.inl (M.α e) : D ⊕ (Fin (CD.m' + 1) × Bool)))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 hx'
    simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq] at hwz
    subst hwz
    exact hA.α_not_mem w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hz).1
  have hinj : Injective (fun e : D => (Sum.inl (M.α e) : D ⊕ (Fin (CD.m' + 1) × Bool))) :=
    fun a b h => M.α.injective (Sum.inl_injective h)
  show ((CD.haAK A).filter _).card = _
  rw [e, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_image_of_injective _ hinj]
lemma ha_cnt_term {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) {d0 : D}
    {j : Fin (CD.m' + 1)} (hj : CA.disc.vert d0 = CA.disc.vert (CD.c (-j))) :
    (CA.haOut A d0).card + (CA.haIn A d0).card = if CD.pairing.π j = j then 0 else 1 := by
  classical
  have hHi := fun {d : D} (hd : d ∈ A) => CylArc.lk_high_of_mem hτ hA hSN hpos hd
  have hLo := fun {e : D} (he : e ∈ A) => CylArc.lk_low_of_mem hτ hA hSN hpos he
  have h0 : CA.Split d0 := CylArc.lk_split_of_disc_vert hj.symm (CD.term_split (-j))
  have hMj : M.vert d0 = M.vert (CD.c (-j)) := CA.vert_eq_of_disc_vert_eq hj
  have hfix := CD.pairing_fix_iff' j
  have hjlt := j.isLt
  have hn := CD.hn
  rcases Nat.lt_or_ge j.val CD.Kk with hjH | hjH
  ·
    obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
    have hd1 : CA.disc.vert d1 = CA.disc.vert d0 :=
      (CD.high_all j hjH d1 (hd1v.trans hMj) (hHi hd1A)).trans hj.symm
    have hout : CA.haOut A d0 = {d1} := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hzA, hzv⟩
        exact hA.out_unique hzA hd1A ((CA.vert_eq_of_disc_vert_eq hzv).trans hd1v.symm)
      · rintro rfl
        exact ⟨hd1A, hd1⟩
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      have hh := CD.high j hjH (M.α e) (hev.trans hj)
      exact CylArc.lk_not_high_low (CylArc.lk_split_of_disc_vert hev.symm h0) hh (hLo heA)
    have hnf : ¬ CD.pairing.π j = j := fun h => by
      rcases hfix.1 h with h' | h' <;> omega
    rw [hout, hin, if_neg hnf]
    simp
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with hjM | hjM
  ·
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) z (hzv.trans hj)).1 (hHi hzA)
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      exact (CD.mixed j (Or.inl ⟨hjH, hjM⟩) (M.α e) (hev.trans hj)).2 (hLo heA)
    have hf : CD.pairing.π j = j := hfix.2 (Or.inl ⟨hjH, hjM⟩)
    rw [hout, hin, if_pos hf]
    simp
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with hjL | hjL
  ·
    obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos h0
    obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert d0)).2 ⟨d1, hd1A, hd1v⟩
    have he1 : CA.disc.vert (M.α e1) = CA.disc.vert d0 :=
      (CD.low_all j hjM hjL (M.α e1) (he1v.trans hMj) (hLo he1A)).trans hj.symm
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      have hl := CD.low j hjM hjL z (hzv.trans hj)
      exact CylArc.lk_not_high_low (CylArc.lk_split_of_disc_vert hzv.symm h0) (hHi hzA) hl
    have hin : CA.haIn A d0 = {e1} := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heA, hev⟩
        exact hA.in_unique heA he1A ((CA.vert_eq_of_disc_vert_eq hev).trans he1v.symm)
      · rintro rfl
        exact ⟨he1A, he1⟩
    have hnf : ¬ CD.pairing.π j = j := fun h => by
      rcases hfix.1 h with h' | h' <;> omega
    rw [hout, hin, if_neg hnf]
    simp
  ·
    have hout : CA.haOut A d0 = ∅ := by
      ext z
      simp only [CylArc.haOut, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hzA hzv
      exact (CD.mixed j (Or.inr hjL) z (hzv.trans hj)).1 (hHi hzA)
    have hin : CA.haIn A d0 = ∅ := by
      ext e
      simp only [CylArc.haIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro heA hev
      exact (CD.mixed j (Or.inr hjL) (M.α e) (hev.trans hj)).2 (hLo heA)
    have hf : CD.pairing.π j = j := hfix.2 (Or.inr hjL)
    rw [hout, hin, if_pos hf]
    simp
lemma ha_two_cases {α : Type*} {x y a b k : α} (hab : a ≠ b) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) (hk : k = x ∨ k = y) : k = a ∨ k = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hk with rfl | rfl <;> simp_all
lemma ha_svNat_eq {K e1 : ℕ} (he1 : e1 ≤ 1) (j : ℕ) : (svNat K e1 j : ℤ) = stripVal K e1 j := by
  unfold svNat stripVal
  split_ifs <;> omega
theorem ha_main {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hmeet : ∀ w ∈ A, ∃ t : ℕ, CA.Split ((M.famNext A)^[t] w)) :
    ∃ (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ), (CD.K hMs hZ).IsLip f ∧
      (∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
        f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z) ∧
      (∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) ∧
      (∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
        (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
        (x ∈ CD.haAK A ↔ f ((CA.disc.addApex CD.m' CD.c).face x) ≠
          f ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x)))) ∧
      (CD.K hMs hZ).IsLinkage CD.pairing (CD.haAK A) := by
  classical
  have hbal : (CA.disc.addApex CD.m' CD.c).BalancedN (ind (CD.lkA A)) :=
    ((CA.disc.addApex CD.m' CD.c).balanced_iff_balancedN _).1 (CD.lk_balanced hτ hA hSN hpos)
  obtain ⟨b, hb⟩ := (CD.K hMs hZ).sphere.exists_facePotential _ hbal
  have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
  have hKn2 : (CD.K hMs hZ).n = 2 * CD.Kk + CD.e1 + CD.e2 := hKn.trans CD.hn
  have htD : ∀ i : Fin (CD.K hMs hZ).n,
      (CD.K hMs hZ).tDart i = Sum.inr (-(Fin.cast hKn i), true) := fun i =>
    CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
      (Fin.cast hKn i)
  have ht : ∀ i : Fin (CD.K hMs hZ).n, (CD.K hMs hZ).t i =
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-(Fin.cast hKn i)))) := by
    intro i
    show (CA.disc.addApex CD.m' CD.c).head ((CD.K hMs hZ).tDart i) = _
    rw [htD, head, addApex_α_inr, Bool.not_true]
    exact CA.disc.addApex_vert_inr_false CD.lk_hc (-(Fin.cast hKn i))
  have hgap : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) - b ((CD.K hMs hZ).gap i) =
        hStep CD.Kk CD.e1 i.val := by
    intro i
    rw [← (CD.K hMs hZ).face_tDart, ← (CD.K hMs hZ).face_α_tDart, ← hb, htD]
    simp only [CMap.flowN, CMap.ind, addApex_α_inr, Bool.not_true, mem_lkA_inr_true,
      mem_lkA_inr_false, lkHi, lkLo, neg_neg, Fin.val_cast, hStep]
  obtain ⟨β, hβ⟩ : ∃ β, β = b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev ⟨0, (CD.K hMs hZ).n_pos⟩)) :=
    ⟨_, rfl⟩
  have hval : ∀ k (hk : k < (CD.K hMs hZ).n),
      b ((CD.K hMs hZ).gap ⟨k, hk⟩) = β - (svNat CD.Kk CD.e1 k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := hgap ⟨0, hk⟩
      rw [svNat_zero, hβ]
      simp only at h1
      linarith
    | succ k ih =>
      intro hk
      have h1 := hgap ⟨k + 1, hk⟩
      have hprev : (CD.K hMs hZ).prev ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
        apply Fin.ext
        show (k + 1 + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n = k
        rw [show k + 1 + (CD.K hMs hZ).n - 1 = k + (CD.K hMs hZ).n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hprev, ih (by omega)] at h1
      rw [svNat_succ]
      simp only at h1
      linarith
  have hval' : ∀ i : Fin (CD.K hMs hZ).n,
      b ((CD.K hMs hZ).gap i) = β - (svNat CD.Kk CD.e1 i.val : ℤ) :=
    fun i => hval i.val i.isLt
  have hvalP : ∀ i : Fin (CD.K hMs hZ).n, b ((CD.K hMs hZ).gap ((CD.K hMs hZ).prev i)) =
      β - (svNat CD.Kk CD.e1 ((i.val + (2 * CD.Kk + CD.e1 + CD.e2) - 1) %
        (2 * CD.Kk + CD.e1 + CD.e2)) : ℤ) := by
    intro i
    rw [hval' ((CD.K hMs hZ).prev i)]
    have : ((CD.K hMs hZ).prev i).val = (i.val + (CD.K hMs hZ).n - 1) % (CD.K hMs hZ).n := rfl
    rw [this]
    generalize (i : ℕ) = iv
    rw [hKn2]
  have hstr : ∀ (t : ℤ) (i : Fin (CD.K hMs hZ).n),
      (CD.K hMs hZ).Straddles b t i ↔ StrQ CD.Kk CD.e1 (β - t) i.val := by
    intro t i
    unfold Disc.Straddles
    rw [hvalP i, hval' i]
    have := i.isLt
    exact isStep_sv_iff CD.he1 CD.he2 (by omega) β t
  have hcount : ∀ t, (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 0 ∨
      (Finset.univ.filter ((CD.K hMs hZ).Straddles b t)).card = 2 := by
    intro t
    have e : Finset.univ.filter ((CD.K hMs hZ).Straddles b t) =
        Finset.univ.filter fun i : Fin (CD.K hMs hZ).n => StrQ CD.Kk CD.e1 (β - t) i.val :=
      Finset.filter_congr fun i _ => hstr t i
    rw [e]
    exact card_strQ hKn2 (β - t)
  have hLip : (CD.K hMs hZ).IsLip b := by
    intro c c' hcc hcω
    rcases CD.lk_vert_cases ((CA.disc.addApex CD.m' CD.c).vert c) with h | ⟨d0, hd0⟩
    · exact absurd h hcω
    · obtain ⟨hO, hI, -, -⟩ := CD.lk_vertex hτ hA hSN hpos d0
      refine abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) b _ hb
        (fun x _ => (CA.disc.addApex CD.m' CD.c).flowN_ind_cases _ x) ?_ ?_ hd0 (hcc.symm.trans hd0)
      · intro x y hx hy hfx hfy
        exact Finset.card_le_one.1 hO x
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfx, hx⟩) y
          (CD.mem_lkOut.2 ⟨(CA.disc.addApex CD.m' CD.c).mem_of_flowN_ind_eq_one hfy, hy⟩)
      · intro x y hx hy hfx hfy
        apply (CA.disc.addApex CD.m' CD.c).α.injective
        exact Finset.card_le_one.1 hI _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfx,
            by rw [CMap.head_α]; exact hx⟩) _
          (CD.mem_lkIn.2 ⟨(CA.disc.addApex CD.m' CD.c).α_mem_of_flowN_ind_eq_neg_one hfy,
            by rw [CMap.head_α]; exact hy⟩)
  have hP : ∀ i, CD.pairing.π i ≠ i →
      ∃ t, (CD.K hMs hZ).Straddles b t i ∧ (CD.K hMs hZ).Straddles b t (CD.pairing.π i) := by
    intro i hi
    have hi' : stripNat CD.Kk CD.e1 i.val ≠ i.val := fun h => hi (Fin.ext h)
    obtain ⟨u, hu1, hu2⟩ := strQ_pair hi'
    refine ⟨β - u, (hstr _ _).2 ?_, (hstr _ _).2 ?_⟩
    · rw [sub_sub_cancel]; exact hu1
    · rw [sub_sub_cancel]; exact hu2
  have hflowA : ∀ z : D,
      (CA.disc.addApex CD.m' CD.c).flowN (ind (CD.lkA A)) (Sum.inl z) = M.flow A z := by
    intro z
    show ind (CD.lkA A) (Sum.inl z) - ind (CD.lkA A) (Sum.inl (M.α z)) =
      (if z ∈ A then 1 else 0) - (if M.α z ∈ A then 1 else 0)
    simp only [CMap.ind, mem_lkA_inl]
  have hfz : ∀ z : D, -b ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
      -b ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z := by
    intro z
    have h := hb (Sum.inl z)
    rw [hflowA] at h
    have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
    rw [hα] at h
    linarith
  have hvω : ∀ z : D, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl z) ≠ (CD.K hMs hZ).ω :=
    fun z h => CD.lk_vert_inr_true 0 z h.symm
  have hkey : ∀ u t : ℤ, (u ≠ u + t ↔ t ≠ 0) := by
    intro u t
    constructor
    · intro h h'; apply h; omega
    · intro h h'; apply h; omega
  have hFf : ∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
      (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
      (x ∈ CD.haAK A ↔ -b ((CA.disc.addApex CD.m' CD.c).face x) ≠
        -b ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x))) := by
    intro x hx1 hx2
    rcases x with z | ⟨i, _ | _⟩
    · rw [mem_haAK_inl]
      have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
      rw [hα, hfz z, hkey]
      have hnb : ¬ (z ∈ A ∧ M.α z ∈ A) := fun h => hA.α_not_mem z h.1 h.2
      unfold CMap.flow
      by_cases h1 : z ∈ A <;> by_cases h2 : M.α z ∈ A <;> simp [h1, h2] at hnb ⊢
    · exact absurd (CA.disc.addApex_head_inr_false i) hx2
    · exact absurd (CA.disc.addApex_vert_inr_true i) hx1
  have hterm : ∀ u : D, CA.Split u → ∃ i : Fin (CD.K hMs hZ).n,
      (CA.disc.addApex CD.m' CD.c).vert (Sum.inl u) = (CD.K hMs hZ).t i := by
    intro u hu
    obtain ⟨j, hj⟩ := CD.split u hu
    refine ⟨Fin.cast hKn.symm j, ?_⟩
    rw [ht]
    exact (CD.lk_vert_inl _ _).2 hj
  have hreach : ∀ w ∈ A, ∃ i, (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w)) ((CD.K hMs hZ).t i) := by
    intro w hw
    obtain ⟨t0, ht0⟩ := hmeet w hw
    have key : ∀ s : ℕ, (∃ i, (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
        ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w)) ((CD.K hMs hZ).t i)) ∨
        (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
          ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w))
          ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl ((M.famNext A)^[s] w))) := by
      intro s
      induction s with
      | zero => exact Or.inr Relation.ReflTransGen.refl
      | succ s ih =>
        rcases ih with h | h
        · exact Or.inl h
        · have huA : (M.famNext A)^[s] w ∈ A := hA.famNext_iterate_mem hw s
          have hstep : (CA.disc.addApex CD.m' CD.c).FReach (CD.haAK A)
              ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl w))
              ((CA.disc.addApex CD.m' CD.c).vert (Sum.inl (M.α ((M.famNext A)^[s] w)))) :=
            h.tail ⟨Sum.inl ((M.famNext A)^[s] w), (CD.mem_haAK_inl).2 (Or.inl huA), rfl, rfl⟩
          by_cases hsp : CA.Split (M.α ((M.famNext A)^[s] w))
          · obtain ⟨i, hi⟩ := hterm _ hsp
            exact Or.inl ⟨i, hi ▸ hstep⟩
          · right
            rw [Function.iterate_succ_apply']
            have hv : M.vert (M.α ((M.famNext A)^[s] w)) =
                M.vert (M.famNext A ((M.famNext A)^[s] w)) := (hA.vert_famNext huA).symm
            have hd := CA.disc_vert_eq_of_not_split hsp hv
            rw [← (CD.lk_vert_inl _ _).2 hd]
            exact hstep
    rcases key t0 with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hterm _ ht0
      exact ⟨i, hi ▸ h⟩
  have hdegω : (CA.disc.addApex CD.m' CD.c).degIn (CD.haAK A)
      ((CA.disc.addApex CD.m' CD.c).vert (Sum.inr (0, true))) = 0 := by
    show ((CD.haAK A).filter _).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
    exact fun h => CD.lk_vert_inr_true 0 z h.symm
  refine ⟨fun F => -b F, -β, ?_, hfz, ?_, hFf, ?_⟩
  ·
    intro c c' hcc hcω
    have := hLip c c' hcc hcω
    show |-b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
      -b ((CA.disc.addApex CD.m' CD.c).cornerFace c')| ≤ 1
    rw [show -b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
        -b ((CA.disc.addApex CD.m' CD.c).cornerFace c') =
        -(b ((CA.disc.addApex CD.m' CD.c).cornerFace c) -
          b ((CA.disc.addApex CD.m' CD.c).cornerFace c')) by ring, abs_neg]
    exact this
  ·
    intro j
    show -b ((CD.K hMs hZ).gap j) = _
    rw [hval' j, ha_svNat_eq CD.he1]
    ring
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      have hα : (CA.disc.addApex CD.m' CD.c).α (Sum.inl z) = Sum.inl (M.α z) := rfl
      rw [hα, mem_haAK_inl, M.α_α']
      rcases (CD.mem_haAK_inl).1 hx with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      exact hvω z
    · intro v
      rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
      · rw [h, hdegω]; omega
      · rw [CD.ha_deg hA d0]
        by_cases h0 : CA.Split d0
        · obtain ⟨j, hj⟩ := CD.split d0 h0
          rw [CD.ha_cnt_term hτ hA hSN hpos hj]
          split_ifs <;> omega
        · have := CA.ha_cnt_not_split hA h0
          omega
    · intro i
      rw [ht i, CD.ha_deg hA, CD.ha_cnt_term hτ hA hSN hpos (j := Fin.cast hKn i) rfl]
      rfl
    · intro v hv
      rcases CD.lk_vert_cases v with h | ⟨d0, rfl⟩
      · rw [h, hdegω]; omega
      · rw [CD.ha_deg hA d0]
        by_cases h0 : CA.Split d0
        · exfalso
          obtain ⟨i, hi⟩ := hterm d0 h0
          exact hv i hi
        · have := CA.ha_cnt_not_split hA h0
          omega
    · intro i
      by_cases hπ : CD.pairing.π i = i
      · rw [hπ]; exact Relation.ReflTransGen.refl
      · obtain ⟨t, hi, hπi⟩ := hP i hπ
        have honly : ∀ k, (CD.K hMs hZ).Straddles b t k → k = i ∨ k = CD.pairing.π i := by
          intro k hk
          rcases hcount t with h0 | h2
          · exact absurd h0 (Finset.card_ne_zero.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
          · obtain ⟨x, y, -, hs⟩ := Finset.card_eq_two.1 h2
            have mem : ∀ z, (CD.K hMs hZ).Straddles b t z → z = x ∨ z = y := by
              intro z hz
              have hz' : z ∈ Finset.univ.filter ((CD.K hMs hZ).Straddles b t) :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩
              rw [hs] at hz'
              simpa using hz'
            exact ha_two_cases (Ne.symm hπ) (mem _ hi) (mem _ hπi) (mem _ hk)
        have hR := (CD.K hMs hZ).layer_fReach hLip (Ne.symm hπ) hi hπi honly
        refine (CA.disc.addApex CD.m' CD.c).fReach_mono ?_ hR
        intro x hx
        obtain ⟨h1, h2, h3⟩ := (CD.K hMs hZ).mem_layer.1 hx
        refine (hFf x h1 h2).2 ?_
        unfold Disc.IsStep at h3
        intro h
        omega
    · intro x hx
      obtain ⟨z, rfl⟩ := CD.exists_inl_of_mem_haAK hx
      rcases (CD.mem_haAK_inl).1 hx with hz | hz
      · exact hreach z hz
      · obtain ⟨i, hi⟩ := hreach (M.α z) hz
        exact ⟨i, Relation.ReflTransGen.head ⟨Sum.inl z, hx, rfl, rfl⟩ hi⟩
end CylDisc
namespace CylDisc
theorem ha_meet_of_cyc {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (CA : CylArc S) :
    ∀ w ∈ A, ∃ t : ℕ, CA.Split ((M.famNext A)^[t] w) := by
  classical
  intro w hw
  have hCm : M.famCycle A w ∈ M.famCycles A := IsFamily.mem_famCycles_iff.2 ⟨w, hw, rfl⟩
  obtain ⟨hCcyc, -⟩ := hA.mem_famCycles hCm
  have hCf : M.IsFamily (M.famCycle A w) := hCcyc.isFamily
  suffices h : ∃ e ∈ M.famCycle A w, ∃ i, M.vert e = S.vertex i by
    obtain ⟨e, he, i, hi⟩ := h
    obtain ⟨-, t, ht⟩ := IsFamily.mem_famCycle.1 he
    exact ⟨t, Or.inl ⟨i, by rw [ht]; exact hi⟩⟩
  by_contra hno
  push_neg at hno
  have hcr := hτ.1 n S (M.famCycle A w) hCf.balanced
  unfold VFCurve.crossing at hcr
  have hz : ∀ i, ∀ d ∈ S.sector i, M.flow (M.famCycle A w) d = 0 := by
    intro i d hd
    have hdv : M.vert d = S.vertex i := VFCurve.mem_sector_vert hd
    have h1 : d ∉ M.famCycle A w := fun h => hno d h i hdv
    have h2 : M.α d ∉ M.famCycle A w := by
      intro h
      have hin := hCf.in_eq_out (S.vertex i)
      have hpos : 0 < ((M.famCycle A w).filter fun x => M.head x = S.vertex i).card := by
        refine Finset.card_pos.2 ⟨M.α d, Finset.mem_filter.2 ⟨h, ?_⟩⟩
        show M.vert (M.α (M.α d)) = S.vertex i
        rw [M.α_α']; exact hdv
      have hzero : ((M.famCycle A w).filter fun x => M.vert x = S.vertex i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; exact hno x hx i
      omega
    unfold CMap.flow
    rw [if_neg h1, if_neg h2, sub_zero]
  have hsum0 : ∑ i, ∑ d ∈ S.sector i, M.flow (M.famCycle A w) d = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun d hd => hz i d hd
  rw [hsum0, hcyc _ hCm] at hcr
  have hclsA : τ.cls A = (M.famCycles A).card • a := by
    rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const]
  have hk : det (τ.cls A) (τ.curveCls S) =
      ((M.famCycles A).card : ℤ) * det a (τ.curveCls S) := by
    rw [hclsA]
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hk, ← hcr, mul_zero] at hSN
  omega
end CylDisc
end GNW.CMap
end

-- === MOD 159: GNW.TorusFoldHam ===
section
open SimpleGraph Function
namespace GNW.CMap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem CylDisc.isHamiltonian_of_spanning_fold (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hspan : (CD.K ρ.toCMap_isSimple hZ).Spans F)
    (hconn : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b) :
    G.IsHamiltonian := by
  classical
  have hc : Injective CD.c := CD.spn_hc
  have hω : (CD.K ρ.toCMap_isSimple hZ).ω = CA.disc.apexVertex CD.m' CD.c := rfl
  have ht : ∀ j, (CD.K ρ.toCMap_isSimple hZ).t j =
      CA.disc.apexIncl CD.c (CA.disc.vert (CD.c (-j))) := fun j =>
    CA.disc.apexDisc_t (CA.disc_isSimple ρ.toCMap_isSimple) (CA.disc_isSphere hZ) CD.hcv CD.hB
      CD.hseg j
  have hvl : ∀ d : G.Dart, (CA.disc.addApex CD.m' CD.c).vert (Sum.inl d) =
      CA.disc.apexIncl CD.c (CA.disc.vert d) := fun d => CA.disc.addApex_vert_inl hc d
  have hneω : ∀ u, CA.disc.apexIncl CD.c u ≠ (CD.K ρ.toCMap_isSimple hZ).ω := fun u => by
    rw [hω]; exact CA.disc.apexIncl_ne_apexVertex hc u
  have hinl : ∀ w, w ≠ (CD.K ρ.toCMap_isSimple hZ).ω →
      ∃ e : G.Dart, w = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) := by
    intro w hw
    rcases CA.disc.eq_apexVertex_or_apexIncl hc w with h | ⟨u, rfl⟩
    · exact absurd (h.trans hω.symm) hw
    · obtain ⟨e, rfl⟩ := CA.disc.vert_surjective u
      exact ⟨e, (hvl e).symm⟩
  have hdd : ∀ x, (CD.K ρ.toCMap_isSimple hZ).IsDiscDart x → ∃ e : G.Dart, x = Sum.inl e := by
    rintro (d | ⟨i, _ | _⟩) ⟨h1, h2⟩
    · exact ⟨d, rfl⟩
    · exact absurd (CA.disc.addApex_head_inr_false i) h2
    · exact absurd (CA.disc.addApex_vert_inr_true i) h1
  have hpt : ∀ j, CD.spnProj ((CD.K ρ.toCMap_isSimple hZ).t j) = (CD.c (-j)).fst := by
    intro j
    rw [ht j, ← hvl]
    exact CD.spnProj_vert_inl _
  have hHL : ∀ d, CA.Split d → CA.High d → CA.Low d → False := by
    rintro d (⟨i, hi⟩ | ⟨k, hk⟩) hH hL
    · exact hL.1 i hi (hH.1 i hi)
    · exact hL.2 k hk (hH.2 k hk)
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  refine Disc.isHamiltonian_of_glue (CD.K ρ.toCMap_isSimple hZ) G CD.spnProj P F hF hspan
    ?_ ?_ ?_ ?_ ?_ ?_
  ·
    intro d hd
    obtain ⟨e, rfl⟩ := hdd d hd
    rw [CD.spnProj_vert_inl, CD.spnProj_head_inl]
    exact e.adj
  ·
    intro d d' hd hd' h1 h2
    obtain ⟨e, rfl⟩ := hdd d hd
    obtain ⟨e', rfl⟩ := hdd d' hd'
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at h1
    rw [CD.spnProj_head_inl, CD.spnProj_head_inl] at h2
    exact congrArg Sum.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
  ·
    intro x
    obtain ⟨w, hw⟩ := hconnG.exists_adj_of_two_le_card hcard x
    refine ⟨(CA.disc.addApex CD.m' CD.c).vert (Sum.inl ⟨(x, w), hw⟩), ?_, rfl⟩
    rw [hvl]
    exact hneω _
  ·
    intro v w hv hw hvw hp
    obtain ⟨d, rfl⟩ := hinl v hv
    obtain ⟨e, rfl⟩ := hinl w hw
    rw [CD.spnProj_vert_inl, CD.spnProj_vert_inl] at hp
    have h1 : ρ.toCMap.vert d = ρ.toCMap.vert e := (ρ.vert_eq_vert_iff d e).2 hp
    by_cases hs : CA.Split d
    · obtain ⟨j, hj⟩ := CD.split d hs
      exact ⟨j, (hvl d).trans ((congrArg (CA.disc.apexIncl CD.c) hj).trans (ht j).symm)⟩
    · exact (hvw (by rw [hvl, hvl, CA.disc_vert_eq_of_not_split hs h1])).elim
  ·
    intro i
    have hsu : CA.Split (CD.c (-i)) := CD.term_split (-i)
    obtain ⟨dh, hdh, hH⟩ := CD.high_ex (CD.c (-i)) hsu
    obtain ⟨dl, hdl, hL⟩ := CD.low_ex (CD.c (-i)) hsu
    have hsdh : CA.Split dh := (CA.split_iff_of_vert_eq hdh).2 hsu
    have hsdl : CA.Split dl := (CA.split_iff_of_vert_eq hdl).2 hsu
    obtain ⟨jh, hjh⟩ := CD.split dh hsdh
    obtain ⟨jl, hjl⟩ := CD.split dl hsdl
    have hjhK : jh.val < CD.Kk := by
      by_contra hcon
      by_cases hlow : CD.Kk + CD.e1 ≤ jh.val ∧ jh.val < 2 * CD.Kk + CD.e1
      · exact hHL dh hsdh hH (CD.low jh hlow.1 hlow.2 dh hjh)
      · exact (CD.mixed jh (by omega) dh hjh).1 hH
    have hjlK : CD.Kk + CD.e1 ≤ jl.val ∧ jl.val < 2 * CD.Kk + CD.e1 := by
      by_contra hcon
      by_cases hhigh : jl.val < CD.Kk
      · exact hHL dl hsdl (CD.high jl hhigh dl hjl) hL
      · exact (CD.mixed jl (by omega) dl hjl).2 hL
    have hvh : ρ.toCMap.vert (CD.c (-jh)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjh.symm).trans hdh
    have hvlo : ρ.toCMap.vert (CD.c (-jl)) = ρ.toCMap.vert (CD.c (-i)) :=
      (CA.vert_eq_of_disc_vert_eq hjl.symm).trans hdl
    have hnfix : ∀ j : Fin (CD.m' + 1), P.π j ≠ j ↔
        (j.val < CD.Kk ∨ (CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1)) := by
      intro j
      have hj := j.isLt
      have hn := CD.hn
      rw [Ne, hfix j, CD.pairing_fix_iff j]
      constructor <;> intro h <;> omega
    have hne : jh ≠ jl := by
      rintro rfl
      omega
    rw [Finset.card_eq_two]
    refine ⟨jh, jl, hne, Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · obtain ⟨-, hp, hP⟩ := Finset.mem_filter.1 hj
      have hv : ρ.toCMap.vert (CD.c (-j)) = ρ.toCMap.vert (CD.c (-i)) :=
        (ρ.vert_eq_vert_iff _ _).2 ((hpt j).symm.trans (hp.trans (hpt i)))
      rcases (hnfix j).1 hP with hj' | hj'
      · have h1 := CD.high_all j hj' dh (hdh.trans hv.symm) hH
        have hjj : j = jh := neg_injective (CD.hcv (h1.symm.trans hjh))
        rw [hjj]
        exact Finset.mem_insert_self _ _
      · have h1 := CD.low_all j hj'.1 hj'.2 dl (hdl.trans hv.symm) hL
        have hjj : j = jl := neg_injective (CD.hcv (h1.symm.trans hjl))
        rw [hjj]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with hj | hj
      · rw [hj]
        exact ⟨(hpt jh).trans (((ρ.vert_eq_vert_iff _ _).1 hvh).trans (hpt i).symm),
          (hnfix _).2 (Or.inl hjhK)⟩
      · rw [Finset.mem_singleton.1 hj]
        exact ⟨(hpt jl).trans (((ρ.vert_eq_vert_iff _ _).1 hvlo).trans (hpt i).symm),
          (hnfix _).2 (Or.inr hjlK)⟩
  ·
    intro a b
    have hab := hconn a b
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      rename_i y z _
      refine ih.tail ?_
      rcases hst with h | h
      · exact Or.inl h
      · exact Or.inr ((hpt y).trans (((ρ.vert_eq_vert_iff _ _).1 h).trans (hpt z).symm))
end GNW.CMap
end

-- === MOD 160: GNW.TorusFoldSetup ===
section
open Equiv Function SimpleGraph
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
namespace CylDisc
variable {n : ℕ} {S : M.VFCurve n} {CA : CylArc S} (CD : CylDisc CA)
theorem Kk_eq (hS : S.IsSimple) : CD.Kk = n + 1 + CA.a0 := by
  classical
  have hn := CD.hn
  have hHL : ∀ d, CA.Split d → CA.High d → CA.Low d → False := by
    intro d hd hH hL
    rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
    · exact hL.1 i hi (hH.1 i hi)
    · exact hL.2 k hk (hH.2 k hk)
  have hTcard : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).card = CD.Kk := by
    have h1 : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).map Fin.valEmbedding =
        Finset.range CD.Kk := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, h1, Finset.card_range]
  have hgX : (Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)).image
      (fun j => M.vert (CD.c (-j))) = (Finset.univ.filter (fun d => CA.Split d)).image M.vert := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, -, rfl⟩; exact ⟨CD.c (-j), CD.term_split _, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨d', hd'v, hH⟩ := CD.high_ex d hd
      have hd's : CA.Split d' := (CA.split_iff_of_vert_eq hd'v).2 hd
      obtain ⟨j, hj⟩ := CD.split d' hd's
      refine ⟨j, ?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        by_cases hlow : CD.Kk + CD.e1 ≤ j.val ∧ j.val < 2 * CD.Kk + CD.e1
        · exact hHL d' hd's hH (CD.low j hlow.1 hlow.2 d' hj)
        · exact (CD.mixed j (by omega) d' hj).1 hH
      · rw [← hd'v]; exact (CA.vert_eq_of_disc_vert_eq hj).symm
  have hginj : Set.InjOn (fun j => M.vert (CD.c (-j)))
      ↑(Finset.univ.filter (fun j : Fin (CD.m' + 1) => j.val < CD.Kk)) := by
    intro j hj j' hj' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
    have hH : CA.High (CD.c (-j)) := CD.high j hj _ rfl
    have h2 := CD.high_all j' hj' (CD.c (-j)) h hH
    exact neg_injective (CD.hcv h2)
  have hKX : CD.Kk = ((Finset.univ.filter (fun d => CA.Split d)).image M.vert).card := by
    rw [← hTcard, ← hgX, Finset.card_image_of_injOn hginj]
  have hX : (Finset.univ.filter (fun d => CA.Split d)).image M.vert =
      Finset.univ.image S.vertex ∪
        (Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
          (fun k => M.vert (CA.arc.inC k)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases hon : ∃ i, M.vert d = S.vertex i
      · obtain ⟨i, hi⟩ := hon; exact Or.inl ⟨i, hi.symm⟩
      · push_neg at hon
        rcases hd with ⟨i, hi⟩ | ⟨k, hk⟩
        · exact absurd hi (hon i)
        · have hv : M.vert (CA.arc.inC k) = M.vert d :=
            VFCurve.vert_eq_of_cut_vert_eq (S := S) hk.symm
          exact Or.inr ⟨k, fun i h => hon i (hv.symm.trans h), hv⟩
    · rintro (⟨i, rfl⟩ | ⟨k, -, rfl⟩)
      · obtain ⟨d, hd⟩ := M.vert_surjective (S.vertex i)
        exact ⟨d, Or.inl ⟨i, hd⟩, hd⟩
      · exact ⟨CA.arc.inC k, Or.inr ⟨k, rfl⟩, rfl⟩
  have hdisj : Disjoint (Finset.univ.image S.vertex)
      ((Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
        (fun k => M.vert (CA.arc.inC k))) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    obtain ⟨i, rfl⟩ := hv1
    obtain ⟨k, hk, hkv⟩ := hv2
    exact hk i hkv
  have hY1 : (Finset.univ.image S.vertex).card = n + 1 := by
    rw [Finset.card_image_of_injective _ hS.1, Finset.card_univ, Fintype.card_fin]
  have hY2 : ((Finset.univ.filter fun k : Fin (CA.m + 1) => ∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i).image
      (fun k => M.vert (CA.arc.inC k))).card = CA.a0 := by
    rw [Finset.card_image_of_injOn]
    · unfold CylArc.a0
      congr 1
    · intro k hk k' hk' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk hk'
      have h1 : S.cut.vert (CA.arc.inC k) = S.cut.vert (CA.arc.inC k') :=
        (VFCurve.cut_vert_eq_iff_of_not hk _).2 h
      exact CA.simple.1 h1
  rw [hKX, hX, Finset.card_union_of_disjoint hdisj, hY1, hY2]
theorem exists_heightA {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A) :
    ∃ (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ), (CD.K hMs hZ).IsLip f ∧
      (∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
        f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z) ∧
      (∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) ∧
      (∀ x, (CA.disc.addApex CD.m' CD.c).vert x ≠ (CD.K hMs hZ).ω →
        (CA.disc.addApex CD.m' CD.c).head x ≠ (CD.K hMs hZ).ω →
        (x ∈ CD.AK A ↔ f ((CA.disc.addApex CD.m' CD.c).face x) ≠
          f ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α x)))) ∧
      (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A) :=
  CD.ha_main hMs hZ hτ hA hSN hpos (CylDisc.ha_meet_of_cyc hτ hA hcyc hSN CA)
end CylDisc
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem CylDisc.spans' (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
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
    have hπj : P.π j ≠ j := fun h => by
      have := (CD.pairing_fix_iff j).1 ((hfix j).1 h)
      omega
    have hπj' : P.π j' ≠ j' := fun h => by
      have := (CD.pairing_fix_iff j').1 ((hfix j').1 h)
      omega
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
theorem CylDisc.isHamiltonian_of_spanning (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {n : ℕ} {S : ρ.toCMap.VFCurve n} {CA : CylArc S} (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    (P : Pairing (CD.m' + 1)) (hfix : ∀ j, P.π j = j ↔ CD.pairing.π j = j)
    (F : Finset (G.Dart ⊕ (Fin (CD.m' + 1) × Bool)))
    (hF : (CD.K ρ.toCMap_isSimple hZ).IsLinkage P F)
    (hspan : (CD.K ρ.toCMap_isSimple hZ).Spans F)
    (hconn : ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => P.π a = b ∨ ρ.toCMap.vert (CD.c (-a)) = ρ.toCMap.vert (CD.c (-b))) a b) :
    G.IsHamiltonian :=
  CylDisc.isHamiltonian_of_spanning_fold h4 ρ CD hZ P hfix F hF hspan hconn
end GNW.CMap
end

-- === MOD 161: GNW.TorusSphere ===
section
open Equiv Function
namespace GNW
namespace CMap
variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)
variable {M} in
lemma facePot_iff (hf : M.Face → ℤ) (f : D → ℤ) :
    (∀ d, hf (M.cornerFace (M.σ d)) = hf (M.cornerFace d) + f (M.σ d)) ↔
      ∀ e, hf (M.face (M.α e)) = hf (M.face e) + f e := by
  constructor
  · intro H e
    have := H (M.σ.symm e)
    rw [Equiv.apply_symm_apply, M.cornerFace_eq e] at this
    have h2 : M.cornerFace (M.σ.symm e) = M.face e := by
      unfold cornerFace; rw [Equiv.apply_symm_apply]
    rwa [h2] at this
  · intro H d
    rw [M.cornerFace_eq (M.σ d), H (M.σ d)]
    rfl
theorem facePot_unique (hc : M.Connected) {f : D → ℤ} {h₁ h₂ : M.Face → ℤ}
    (H₁ : ∀ d, h₁ (M.cornerFace (M.σ d)) = h₁ (M.cornerFace d) + f (M.σ d))
    (H₂ : ∀ d, h₂ (M.cornerFace (M.σ d)) = h₂ (M.cornerFace d) + f (M.σ d)) :
    ∃ c : ℤ, ∀ F, h₁ F = h₂ F + c := by
  rw [facePot_iff] at H₁ H₂
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    refine ⟨h₁ (M.face d0) - h₂ (M.face d0), fun F => ?_⟩
    obtain ⟨e, rfl⟩ := M.face_surjective F
    have key : ∀ x, h₁ (M.face (M.α x)) - h₂ (M.face (M.α x)) = h₁ (M.face x) - h₂ (M.face x) :=
      fun x => by rw [H₁, H₂]; ring
    have key2 : ∀ x, h₁ (M.face (M.σ x)) - h₂ (M.face (M.σ x)) =
        h₁ (M.face x) - h₂ (M.face x) := fun x => by
      rw [← M.face_α_eq_face_σ, key]
    have : h₁ (M.face e) - h₂ (M.face e) = h₁ (M.face d0) - h₂ (M.face d0) := by
      induction hc d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [key2]; exact ih
        · rw [key]; exact ih
    linarith
  · refine ⟨0, fun F => ?_⟩
    obtain ⟨e, -⟩ := M.face_surjective F
    exact absurd ⟨e⟩ hD
lemma chainBd_smul (k : ℤ) (m : D → ℤ) (v : M.Vertex) :
    M.chainBd (k • m) v = k * M.chainBd m v := by
  simp only [chainBd, flowN, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
lemma chainBd_sum_smul_single {ι : Type*} (s : Finset ι) (c : ι → ℤ) (e : ι → D)
    (v : M.Vertex) :
    M.chainBd (∑ i ∈ s, c i • Pi.single (e i) 1) v =
      ∑ i ∈ s, c i * ((if M.vert (e i) = v then 1 else 0) - (if M.head (e i) = v then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, M.chainBd_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, M.chainBd_add, M.chainBd_smul,
      M.chainBd_single, ih]
lemma chainBd_ind (F : Finset D) (v : M.Vertex) :
    M.chainBd (ind F) v =
      ((F.filter fun d => M.vert d = v).card : ℤ) - (F.filter fun d => M.head d = v).card := by
  have e1 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind F d =
      ((F.filter fun d => M.vert d = v).card : ℤ) := by
    rw [Finset.sum_filter, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      by_cases h : M.vert d = v <;> simp [h, hd, ind]
    · intro d _ hd
      by_cases h : M.vert d = v <;> simp [h, hd, ind]
  have e2 : ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), ind F (M.α d) =
      ((F.filter fun d => M.head d = v).card : ℤ) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp M.α]
    simp only [M.α_α']
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ F)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      by_cases h : M.head d = v
      · have : M.vert (M.α d) = v := h
        simp [this, h, hd, ind]
      · have : M.vert (M.α d) ≠ v := h
        simp [this, h, hd, ind]
    · intro d _ hd
      by_cases h : M.vert (M.α d) = v <;> simp [h, hd, ind]
  simp only [chainBd, flowN, Finset.sum_sub_distrib, e1, e2]
public structure TreePair where
  r : M.Vertex
  T : M.BFSTree (fun _ => True) r
  r' : M.homDual.Vertex
  T' : M.homDual.BFSTree (fun d => ¬ T.IsTreeDart d) r'
theorem exists_treePair (hc : M.Connected) [Nonempty D] : Nonempty M.TreePair := by
  classical
  obtain ⟨d0⟩ := ‹Nonempty D›
  have hreach : ∀ v, Relation.ReflTransGen (M.AStep fun _ => True) (M.vert d0) v := by
    intro v
    obtain ⟨e, rfl⟩ := M.vert_surjective v
    induction hc d0 e with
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
    have hcb : ∀ d, b (M.face (M.α d)) = b (M.face d) := fun d => by
      have := congrFun hf d
      simp only [flowN, Pi.zero_apply] at this
      linarith
    have hall : ∀ e, b (M.face e) = b (M.face d0) := by
      intro e
      induction hc d0 e with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with rfl | rfl
        · rw [← M.face_α_eq_face_σ, hcb]; exact ih
        · rw [hcb]; exact ih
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
  exact ⟨⟨_, T, _, T'⟩⟩
lemma nonempty_of_isSphere (hs : M.IsSphere) : Nonempty D := by
  by_contra hD
  rw [not_nonempty_iff] at hD
  have hV : IsEmpty M.Vertex :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.vert_surjective v; exact hD.false d⟩
  have hE : IsEmpty M.Edge :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.edge_surjective v; exact hD.false d⟩
  have hF : IsEmpty M.Face :=
    ⟨fun v => by obtain ⟨d, -⟩ := M.face_surjective v; exact hD.false d⟩
  have := hs.2
  simp [euler, numV, numE, numF, Nat.card_of_isEmpty] at this
namespace TreePair
variable {M} (P : M.TreePair)
lemma dual_not_tree {d : D} (h : P.T'.IsTreeDart d) : ¬ P.T.IsTreeDart d := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  · exact P.T'.par_A u hu
  · exact fun h' => P.T'.par_A u hu ((P.T.isTreeDart_α).1 h')
theorem cover_of_sphere (hs : M.IsSphere) (d : D) : P.T.IsTreeDart d ∨ P.T'.IsTreeDart d := by
  classical
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hV : Fintype.card M.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.vert d⟩
  have hF : Fintype.card M.homDual.Vertex ≥ 1 := Fintype.card_pos_iff.2 ⟨M.homDual.vert d⟩
  have heu : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge +
      Fintype.card M.homDual.Vertex = 2 := by
    have := hs.2
    unfold euler numV numE numF at this
    simp only [Nat.card_eq_fintype_card] at this
    have eF : Fintype.card M.Face = Fintype.card M.homDual.Vertex :=
      Fintype.card_congr (Equiv.refl _)
    rw [eF] at this
    exact this
  let E1 : Finset M.Edge := P.T.edges
  let E2 : Finset M.Edge := P.T'.edges
  have hmem1 : ∀ d, M.edge d ∈ E1 ↔ P.T.IsTreeDart d := P.T.mem_edges_edge
  have hmem2 : ∀ d, M.edge d ∈ E2 ↔ P.T'.IsTreeDart d := P.T'.mem_edges_edge
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact P.dual_not_tree ((hmem2 d).1 he2) ((hmem1 d).1 he1)
  have hc1 : E1.card = Fintype.card M.Vertex - 1 := P.T.card_edges
  have hc2 : E2.card = Fintype.card M.homDual.Vertex - 1 := P.T'.card_edges
  have hL : (E1 ∪ E2)ᶜ.card = 0 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hd : M.edge d ∈ (E1 ∪ E2)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h' => h1 ((hmem1 d).1 h'), fun h' => h2 ((hmem2 d).1 h')⟩
  rw [Finset.card_eq_zero] at hL
  rw [hL] at hd
  simp at hd
end TreePair
theorem exists_facePot_of_sphere (hs : M.IsSphere) {n : D → ℤ} (hn : M.BalancedN n) :
    ∃ hf : M.Face → ℤ, ∀ d, hf (M.cornerFace (M.σ d)) = hf (M.cornerFace d) + M.flowN n (M.σ d) := by
  classical
  haveI := M.nonempty_of_isSphere hs
  obtain ⟨P⟩ := M.exists_treePair hs.1
  have hcov := P.cover_of_sphere hs
  have hfα : ∀ d, M.flowN n (M.homDual.α d) = -M.flowN n d := fun d => M.flowN_α n d
  set p := P.T'.pot (M.flowN n) with hp
  let g : D → ℤ := fun d => M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d))
  have hg_dual : ∀ d, P.T'.IsTreeDart d → g d = 0 := by
    intro d hd
    show M.flowN n d - (p (M.homDual.head d) - p (M.homDual.vert d)) = 0
    rw [P.T'.eq_coboundary_of_isTreeDart (M.flowN n) hfα hd, ← hp]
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
  have hgsupp : ∀ d, g d ≠ 0 → P.T.IsTreeDart d := fun d hd =>
    (hcov d).resolve_right (fun h => hd (hg_dual d h))
  have hg := P.T.eq_zero_of_balanced g hgα hgsum hgsupp
  refine ⟨p, (facePot_iff p _).2 fun e => ?_⟩
  have := congrFun hg e
  simp only [g, Pi.zero_apply] at this
  show p (M.homDual.head e) = p (M.homDual.vert e) + M.flowN n e
  linarith
end CMap
namespace Disc
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (K : Disc M)
private lemma vert_σpow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d :=
  (M.vert_eq_iff _ _).2 (Perm.SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast]⟩)
private lemma vert_tDart' (i : Fin K.n) : M.vert (K.tDart i) = K.ω := vert_σpow _ _
private lemma t_ne_ω'_m161 (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (vert_tDart' K i)
private lemma tDart_inj' {i j : Fin K.n} (h : K.tDart i = K.tDart j) : i = j :=
  K.term_inj i j (congrArg M.head h)
private lemma σpow_n : (M.σ ^ K.n) K.x0 = K.x0 := by
  classical
  set S := Finset.univ.filter (fun d => M.vert d = M.vert K.x0) with hSdef
  have hS : S.card = K.n := K.deg_ω
  have himg : Finset.univ.image K.tDart = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd
      obtain ⟨i, rfl⟩ := hd
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact vert_tDart' K i
    · rw [hS, Finset.card_image_of_injective _ (fun i j h => tDart_inj' K h), Finset.card_univ,
        Fintype.card_fin]
  have hmem : (M.σ ^ K.n) K.x0 ∈ S := by
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact vert_σpow _ _
  rw [← himg] at hmem
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
  have hlt := i.isLt
  by_cases h0 : (i : ℕ) = 0
  · have : K.tDart i = K.x0 := by
      show (M.σ ^ (i : ℕ)) K.x0 = K.x0
      rw [h0, pow_zero, Perm.one_apply]
    rw [← hi, this]
  · exfalso
    have key : (M.σ ^ (K.n - i)) K.x0 = K.x0 := by
      apply (M.σ ^ (i : ℕ)).injective
      rw [← Perm.mul_apply, ← pow_add, show (i : ℕ) + (K.n - i) = K.n by omega]
      exact hi.symm
    have := tDart_inj' K (i := ⟨K.n - i, by omega⟩) (j := ⟨0, by omega⟩) (by
      show (M.σ ^ (K.n - i)) K.x0 = (M.σ ^ 0) K.x0
      rw [key, pow_zero, Perm.one_apply])
    have := congrArg Fin.val this
    simp only at this
    omega
private lemma σpow_mod (a : ℕ) : (M.σ ^ a) K.x0 = (M.σ ^ (a % K.n)) K.x0 := by
  have hq : ∀ q : ℕ, (M.σ ^ (K.n * q)) K.x0 = K.x0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, σpow_n K, ih]
  conv_lhs => rw [← Nat.mod_add_div a K.n]
  rw [pow_add, Perm.mul_apply, hq]
public def closeChain (n : D → ℤ) (c : Fin K.n → ℤ) : D → ℤ :=
  n + ∑ i, c i • Pi.single (K.tDart i) 1
lemma closeChain_apply (n : D → ℤ) (c : Fin K.n → ℤ) (d : D) :
    K.closeChain n c d = n d + ∑ i, c i * (if d = K.tDart i then 1 else 0) := by
  simp only [closeChain, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
private lemma corr_tDart (c : Fin K.n → ℤ) (j : Fin K.n) :
    ∑ i, c i * (if K.tDart j = K.tDart i then (1 : ℤ) else 0) = c j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg (fun h => hij (tDart_inj' K h).symm), mul_zero]
  · simp
private lemma corr_off (c : Fin K.n → ℤ) {d : D} (hd : M.vert d ≠ K.ω) :
    ∑ i, c i * (if d = K.tDart i then (1 : ℤ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (fun h => hd (by rw [h]; exact vert_tDart' K i)), mul_zero]
lemma chainBd_closeChain (n : D → ℤ) (c : Fin K.n → ℤ) (v : M.Vertex) :
    M.chainBd (K.closeChain n c) v =
      M.chainBd n v + ∑ i, c i * ((if K.ω = v then 1 else 0) - (if K.t i = v then 1 else 0)) := by
  unfold closeChain
  rw [M.chainBd_add, M.chainBd_sum_smul_single]
  simp only [vert_tDart' K]
  rfl
theorem balancedN_closeChain (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i) (hω : M.chainBd n K.ω = 0)
    (hsum : ∑ i, c i = 0) : M.BalancedN (K.closeChain n c) := by
  intro v
  show M.chainBd (K.closeChain n c) v = 0
  rw [K.chainBd_closeChain]
  by_cases hvω : v = K.ω
  · subst hvω
    rw [hω, zero_add]
    have : ∀ i, c i * ((if K.ω = K.ω then (1 : ℤ) else 0) - (if K.t i = K.ω then 1 else 0)) =
        c i := fun i => by rw [if_pos rfl, if_neg (t_ne_ω'_m161 K i)]; ring
    rw [Finset.sum_congr rfl (fun i _ => this i), hsum]
  · by_cases hvt : ∃ j, v = K.t j
    · obtain ⟨j, rfl⟩ := hvt
      rw [hterm, Finset.sum_eq_single j]
      · rw [if_neg (fun h => hvω h.symm), if_pos rfl]
        ring
      · intro i _ hij
        rw [if_neg (fun h => hvω h.symm),
          if_neg (show ¬ K.t i = K.t j from fun h => hij (K.term_inj i j h))]
        ring
      · simp
    · have hvt' : ∀ i, v ≠ K.t i := fun i h => hvt ⟨i, h⟩
      rw [hbal v hvω hvt', zero_add]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (fun h => hvω h.symm), if_neg (fun h => hvt' i h.symm)]
      ring
public abbrev prevIdx (i : Fin K.n) : Fin K.n :=
  ⟨((i : ℕ) + K.n - 1) % K.n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
private lemma σ_tDart_prevIdx (i : Fin K.n) : M.σ (K.tDart (K.prevIdx i)) = K.tDart i := by
  have hlt := i.isLt
  show M.σ ((M.σ ^ (((i : ℕ) + K.n - 1) % K.n)) K.x0) = (M.σ ^ (i : ℕ)) K.x0
  rw [← Perm.mul_apply, ← pow_succ', σpow_mod K (((i : ℕ) + K.n - 1) % K.n + 1), Nat.mod_add_mod,
    show (i : ℕ) + K.n - 1 + 1 = i + K.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
theorem exists_facePot_closeChain (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i) (hω : M.chainBd n K.ω = 0)
    (hsum : ∑ i, c i = 0) :
    ∃ h : M.Face → ℤ,
      (∀ d, h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN (K.closeChain n c) (M.σ d)) ∧
      (∀ d, M.vert d ≠ K.ω → M.head (M.σ d) ≠ K.ω →
        h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN n (M.σ d)) ∧
      (∀ i : Fin K.n, h (M.cornerFace (K.tDart i)) =
        h (M.cornerFace (K.tDart (K.prevIdx i))) + c i + M.flowN n (K.tDart i)) := by
  obtain ⟨h, hh⟩ := M.exists_facePot_of_sphere K.sphere
    (K.balancedN_closeChain n c hbal hterm hω hsum)
  refine ⟨h, hh, fun d hd hd' => ?_, fun i => ?_⟩
  · rw [hh d]
    congr 1
    have hv : M.vert (M.σ d) ≠ K.ω := by rw [M.vert_σ]; exact hd
    have hv' : M.vert (M.α (M.σ d)) ≠ K.ω := hd'
    simp only [CMap.flowN, K.closeChain_apply, corr_off K c hv, corr_off K c hv']
    ring
  · have := hh (K.tDart (K.prevIdx i))
    rw [σ_tDart_prevIdx K i] at this
    rw [this]
    have hv' : M.vert (M.α (K.tDart i)) ≠ K.ω := t_ne_ω'_m161 K i
    simp only [CMap.flowN, K.closeChain_apply, corr_tDart K c i, corr_off K c hv']
    ring
theorem exists_facePot_disc (n : D → ℤ) (c : Fin K.n → ℤ)
    (hbal : ∀ v, v ≠ K.ω → (∀ i, v ≠ K.t i) → M.chainBd n v = 0)
    (hterm : ∀ i, M.chainBd n (K.t i) = c i)
    (havoid : ∀ d, M.vert d = K.ω → M.flowN n d = 0) (hsum : ∑ i, c i = 0) :
    ∃ h : M.Face → ℤ,
      (∀ d, M.vert d ≠ K.ω → M.head (M.σ d) ≠ K.ω →
        h (M.cornerFace (M.σ d)) = h (M.cornerFace d) + M.flowN n (M.σ d)) ∧
      (∀ i : Fin K.n, h (M.cornerFace (K.tDart i)) =
        h (M.cornerFace (K.tDart (K.prevIdx i))) + c i) := by
  have hω : M.chainBd n K.ω = 0 :=
    Finset.sum_eq_zero fun d hd => havoid d (Finset.mem_filter.1 hd).2
  obtain ⟨h, -, h2, h3⟩ := K.exists_facePot_closeChain n c hbal hterm hω hsum
  refine ⟨h, h2, fun i => ?_⟩
  rw [h3 i, havoid _ (vert_tDart' K i), add_zero]
end Disc
end GNW
end

-- === MOD 162: GNW.TorusFoldHB ===
section
open Equiv Function
namespace GNW.CMap
section Corner
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem hb_abs_corner_sub_le (N : CMap E) (b : N.Face → ℤ) (f : E → ℤ)
    (hb : ∀ x, f x = b (N.face x) - b (N.face (N.α x))) {v : N.Vertex} (x₀ : E)
    (hx₀ : N.vert x₀ = v)
    (hf : ∀ x, N.vert x = v → x ≠ x₀ → f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hp : ∀ x y, N.vert x = v → N.vert y = v → x ≠ x₀ → y ≠ x₀ → f x = 1 → f y = 1 → x = y)
    (hq : ∀ x y, N.vert x = v → N.vert y = v → x ≠ x₀ → y ≠ x₀ → f x = -1 → f y = -1 → x = y)
    {c c' : E} (hc : N.vert c = v) (hc' : N.vert c' = v) :
    |b (N.cornerFace c) - b (N.cornerFace c')| ≤ 1 := by
  classical
  have hstep : ∀ y, b (N.cornerFace (N.σ y)) = b (N.cornerFace y) + -f (N.σ y) := by
    intro y; rw [hb, N.cornerFace_eq (N.σ y), cornerFace]; ring
  have hpot : ∀ k, b (N.cornerFace ((N.σ ^ k) x₀)) =
      b (N.cornerFace x₀) + ∑ t ∈ Finset.range k, -f ((N.σ ^ (t + 1)) x₀) :=
    fun k => potential_pow' (π := N.σ) (h := fun x => -f x)
      (G := fun y => b (N.cornerFace y)) hstep k x₀
  have hvp : ∀ k, N.vert ((N.σ ^ k) x₀) = v := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [pow_succ', Perm.mul_apply, N.vert_σ, ih]
  have hbound : ∀ T : Finset E, (∀ x ∈ T, N.vert x = v ∧ x ≠ x₀) → |∑ x ∈ T, f x| ≤ 1 := by
    intro T hT
    have hpt : ∀ x ∈ T,
        f x = (if f x = 1 then (1 : ℤ) else 0) - (if f x = -1 then (1 : ℤ) else 0) := by
      intro x hx
      rcases hf x (hT x hx).1 (hT x hx).2 with h | h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have h1 : (T.filter (fun x => f x = 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hp x y (hT x hx.1).1 (hT y hy.1).1 (hT x hx.1).2 (hT y hy.1).2 hx.2 hy.2
    have h2 : (T.filter (fun x => f x = -1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hq x y (hT x hx.1).1 (hT y hy.1).1 (hT x hx.1).2 (hT y hy.1).2 hx.2 hy.2
    rw [abs_le]
    constructor <;> omega
  have key : ∀ k k', k' ≤ k → (∀ t < k, (N.σ ^ (t + 1)) x₀ ≠ x₀) →
      (∀ s t, s < t → t < k → (N.σ ^ (s + 1)) x₀ ≠ (N.σ ^ (t + 1)) x₀) →
      |b (N.cornerFace ((N.σ ^ k) x₀)) - b (N.cornerFace ((N.σ ^ k') x₀))| ≤ 1 := by
    intro k k' hkk h1 h2
    rw [hpot k, hpot k', ← Finset.sum_range_add_sum_Ico _ hkk]
    simp only [Finset.sum_neg_distrib]
    rw [show ∀ a b c : ℤ, a + (-b + -c) - (a + -b) = -c from fun a b c => by ring, abs_neg]
    have e2 : ∑ t ∈ Finset.Ico k' k, f ((N.σ ^ (t + 1)) x₀) =
        ∑ x ∈ (Finset.Ico k' k).image (fun t => (N.σ ^ (t + 1)) x₀), f x := by
      rw [Finset.sum_image]
      intro s hs t ht hst
      simp only [Finset.coe_Ico, Set.mem_Ico] at hs ht
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h2 s t hlt ht.2 hst
      · exact h2 t s hlt hs.2 hst.symm
    rw [e2]
    apply hbound
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Ico] at ht
    exact ⟨hvp _, h1 t ht.2⟩
  have hgood : ∀ y, N.vert y = v → ∃ k, (N.σ ^ k) x₀ = y ∧ (∀ t < k, (N.σ ^ (t + 1)) x₀ ≠ x₀) ∧
      ∀ s t, s < t → t < k → (N.σ ^ (s + 1)) x₀ ≠ (N.σ ^ (t + 1)) x₀ := by
    intro y hy
    have hex : ∃ k : ℕ, (N.σ ^ k) x₀ = y :=
      ((N.vert_eq_iff x₀ y).1 (hx₀.trans hy.symm)).exists_nat_pow_eq
    have hback : ∀ p, 0 < p → p ≤ Nat.find hex → (N.σ ^ p) x₀ ≠ x₀ := by
      intro p hp0 hpk heq
      apply Nat.find_min hex (show Nat.find hex - p < Nat.find hex by omega)
      have h1 : (N.σ ^ Nat.find hex) x₀ = (N.σ ^ (Nat.find hex - p)) ((N.σ ^ p) x₀) := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hpk]
      rw [heq] at h1
      rw [← h1]
      exact Nat.find_spec hex
    refine ⟨Nat.find hex, Nat.find_spec hex, fun t ht => hback (t + 1) (by omega) (by omega), ?_⟩
    intro s t hst ht heq
    apply hback (t - s) (by omega) (by omega)
    apply (N.σ ^ (s + 1)).injective
    rw [← Perm.mul_apply, ← pow_add, show s + 1 + (t - s) = t + 1 by omega, ← heq]
  obtain ⟨k, hk, hk1, hk2⟩ := hgood c hc
  obtain ⟨k', hk', hk1', hk2'⟩ := hgood c' hc'
  rcases le_total k' k with h | h
  · have := key k k' h hk1 hk2
    rwa [hk, hk'] at this
  · have := key k' k h hk1' hk2'
    rw [hk, hk'] at this
    rwa [abs_sub_comm]
end Corner
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
lemma hb_sum_sector {τ : M.TorusCoords} (hτ : τ.IsGood) {C : Finset D} (hC : M.IsFamily C)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls C) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow C d = 1 := by
  classical
  obtain ⟨⟨d0, hd0C, hd0s⟩, -, hin⟩ := TorusCoords.tight_local hτ hC S hSN i
  simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : (S.sector i).filter (· ∈ C) = {d0} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hds, hdC⟩
      exact hC.out_unique hdC hd0C
        ((VFCurve.mem_sector_vert hds).trans (VFCurve.mem_sector_vert hd0s).symm)
    · rintro rfl
      exact ⟨hd0s, hd0C⟩
  have h2 : (S.sector i).filter (fun d => M.α d ∈ C) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hds hαd
    have := hin (M.α d) hαd (by
      show M.vert (M.α (M.α d)) = S.vertex i
      rw [M.α_α']
      exact VFCurve.mem_sector_vert hds)
    rw [M.α_α'] at this
    exact this hds
  rw [h1, h2]
  simp
lemma hb_sum_vertex {C : Finset D} (hC : M.IsFamily C) (v : M.Vertex) :
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flow C d = 0 :=
  (M.balanced_iff_balancedN C).1 hC.balanced v
lemma hb_arc_step {τ : M.TorusCoords} (hτ : τ.IsGood) (hS : S.IsSimple) (CA : CylArc S)
    {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S)) (hpos : CA.APos A)
    (g : S.cut.Face → ℤ)
    (hg : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
      g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)))
    (k : Fin (CA.m + 1)) :
    g (S.cut.cornerFace (CA.arc.inC k)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
  classical
  have hex : ∃ t : ℕ, (S.cut.σ ^ t) (CA.arc.inC k) = CA.arc.outC k :=
    (CA.arc.same_vertex k).exists_nat_pow_eq
  obtain ⟨T, hTe, hTmin⟩ : ∃ T, (S.cut.σ ^ T) (CA.arc.inC k) = CA.arc.outC k ∧
      ∀ t < T, (S.cut.σ ^ t) (CA.arc.inC k) ≠ CA.arc.outC k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exfalso
      apply CA.arc.ne k
      rw [h, pow_zero, Perm.one_apply] at hTe
      exact hTe
    · exact h
  have hpot : g (S.cut.cornerFace (CA.arc.outC k)) = g (S.cut.cornerFace (CA.arc.inC k)) +
      ∑ s ∈ Finset.range T, (M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) := by
    rw [← hTe]
    exact potential_pow' (π := S.cut.σ) (h := fun x => M.flow A x - M.flow B x)
      (G := fun y => g (S.cut.cornerFace y)) hg T _
  have hvert : ∀ s, S.cut.vert ((S.cut.σ ^ s) (CA.arc.inC k)) = CA.arc.vertex k := by
    intro s
    induction s with
    | zero => rw [pow_zero, Perm.one_apply]; rfl
    | succ s ih => rw [pow_succ', Perm.mul_apply, S.cut.vert_σ, ih]
  have hsec : ∀ x, x ∈ CA.sector k ↔ ∃ s < T, (S.cut.σ ^ (s + 1)) (CA.arc.inC k) = x := by
    intro x
    simp only [CylArc.sector, sectorOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj0, rfl, hj⟩
      refine ⟨j - 1, ?_, by rw [Nat.sub_add_cancel hj0]⟩
      by_contra hjT
      exact hj T hT0 (by omega) hTe
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s + 1, Nat.succ_pos s, rfl, fun j' _ hj' => hTmin j' (by omega)⟩
  have aux : ∀ s t, s < t → t < T →
      (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ≠ (S.cut.σ ^ (t + 1)) (CA.arc.inC k) := by
    intro s t hst ht h
    have h1 : (S.cut.σ ^ (t - s)) (CA.arc.inC k) = CA.arc.inC k := by
      apply (S.cut.σ ^ (s + 1)).injective
      rw [← Perm.mul_apply, ← pow_add, show s + 1 + (t - s) = t + 1 by omega, ← h]
    apply hTmin (T - (t - s)) (by omega)
    have h2 : (S.cut.σ ^ T) (CA.arc.inC k) =
        (S.cut.σ ^ (T - (t - s))) ((S.cut.σ ^ (t - s)) (CA.arc.inC k)) := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [h1] at h2
    rw [← h2]
    exact hTe
  have hinj : ∀ s t, s < T → t < T →
      (S.cut.σ ^ (s + 1)) (CA.arc.inC k) = (S.cut.σ ^ (t + 1)) (CA.arc.inC k) → s = t := by
    intro s t hs ht h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact aux s t hlt ht h
    · exact aux t s hlt hs h.symm
  have hnoin : ∀ s < T, M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) ∉ A := by
    intro s hs hαA
    have hys : (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ CA.sector k := (hsec _).2 ⟨s, hs, rfl⟩
    have hhead : S.cut.head (M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) = CA.arc.vertex k := by
      show S.cut.vert (M.α (M.α ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)))) = CA.arc.vertex k
      rw [M.α_α']
      exact hvert (s + 1)
    exact hpos.2.1 k _ hαA hhead (by rw [M.α_α']; exact hys)
  have hcard : ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card ≤
      ((Finset.range T).filter (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A)).card := by
    have hB1 : ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      rw [Finset.mem_filter, Finset.mem_range] at hs ht
      refine hinj s t hs.1 ht.1 (hB.out_unique hs.2 ht.2 ?_)
      exact VFCurve.vert_eq_of_cut_vert_eq ((hvert (s + 1)).trans (hvert (t + 1)).symm)
    rcases Nat.eq_zero_or_pos ((Finset.range T).filter
        (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B)).card with h0 | hp0
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨s, hs⟩ := Finset.card_pos.1 hp0
      rw [Finset.mem_filter, Finset.mem_range] at hs
      have hxv := hvert (s + 1)
      obtain ⟨d', hd'A, hd'v⟩ : ∃ d' ∈ A, S.cut.vert d' = CA.arc.vertex k := by
        by_cases hon : ∃ i, M.vert ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) = S.vertex i
        · obtain ⟨i, hi⟩ := hon
          have hxs := (TorusCoords.tight_local hτ hB S hSNB i).2.1 _ hs.2 hi
          obtain ⟨d', hd'A, hd's⟩ := (TorusCoords.tight_local hτ hA S hSN i).1
          exact ⟨d', hd'A, (((VFCurve.cut_vert_eq_outC_iff hS i d').2 hd's).trans
            ((VFCurve.cut_vert_eq_outC_iff hS i _).2 hxs).symm).trans hxv⟩
        · push_neg at hon
          have hM : M.vert (CA.arc.inC k) = M.vert ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) :=
            VFCurve.vert_eq_of_cut_vert_eq hxv.symm
          exact hpos.2.2 k (fun i h => hon i (hM.symm.trans h))
      obtain ⟨s', hs', hs'e⟩ := (hsec d').1 (hpos.1 k d' hd'A hd'v)
      have h1 : 1 ≤ ((Finset.range T).filter
          (fun s => (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A)).card :=
        Finset.card_pos.2 ⟨s', Finset.mem_filter.2 ⟨Finset.mem_range.2 hs', by rw [hs'e]; exact hd'A⟩⟩
      omega
  have hle : ∀ s ∈ Finset.range T,
      ((if (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ A then (1 : ℤ) else 0) -
        (if (S.cut.σ ^ (s + 1)) (CA.arc.inC k) ∈ B then (1 : ℤ) else 0)) ≤
      M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) := by
    intro s hs
    have hnA := hnoin s (Finset.mem_range.1 hs)
    unfold CMap.flow
    rw [if_neg hnA]
    split_ifs <;> omega
  have hsum : 0 ≤ ∑ s ∈ Finset.range T, (M.flow A ((S.cut.σ ^ (s + 1)) (CA.arc.inC k)) -
        M.flow B ((S.cut.σ ^ (s + 1)) (CA.arc.inC k))) := by
    refine le_trans ?_ (Finset.sum_le_sum hle)
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    exact sub_nonneg.2 (by exact_mod_cast hcard)
  rw [hpot]
  linarith
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
lemma hb_face_step (hS : S.IsSimple) {w : D} (hw : ∀ j, w ≠ M.α (CD.c j)) :
    S.cut.face (CA.disc.φ w) = S.cut.face w := by
  obtain ⟨-, harc, -⟩ := CD.order hS
  have h1 : ∀ k, M.α w ≠ CA.arc.inC k ∧ M.α w ≠ CA.arc.outC k := by
    intro k
    obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := harc k
    exact ⟨fun h => hw j (by rw [hj, ← h, M.α_α']), fun h => hw j' (by rw [hj', ← h, M.α_α'])⟩
  have h2 : CA.disc.φ w = S.cut.φ w := by
    rw [φ_apply, φ_apply]
    exact VFArc.cut_σ_of_ne (A := CA.arc) h1
  rw [h2, face_φ]
lemma hb_face_firstHit (hS : S.IsSimple) {z : D} {j : Fin (CD.m' + 1)} {k : ℕ}
    (h : CA.disc.FirstHitAt CD.c z j k) : S.cut.face z = S.cut.face (M.α (CD.c j)) := by
  have key : ∀ t ≤ k, S.cut.face ((CA.disc.φ ^ t) z) = S.cut.face z := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', Perm.mul_apply, CD.hb_face_step hS (h.2 t (by omega)), ih (by omega)]
  calc S.cut.face z = S.cut.face ((CA.disc.φ ^ k) z) := (key k le_rfl).symm
    _ = S.cut.face (M.α (CD.c j)) := congrArg S.cut.face h.1
lemma hb_face_of_not_B (hS : S.IsSimple) {z z' : D} (hz : CA.disc.face z ≠ CD.B)
    (h : CA.disc.φ.SameCycle z z') : S.cut.face z = S.cut.face z' := by
  have hne : ∀ t j, (CA.disc.φ ^ t) z ≠ M.α (CD.c j) := by
    intro t j hj
    apply hz
    have h1 : CA.disc.face z = CA.disc.face ((CA.disc.φ ^ t) z) :=
      (CA.disc.face_eq_iff _ _).2 ((Perm.SameCycle.refl _ _).pow_right)
    rw [h1, hj]
    exact (CA.disc.cornerFace_eq (CD.c j)).symm.trans (CD.hB j)
  have key : ∀ t, S.cut.face ((CA.disc.φ ^ t) z) = S.cut.face z := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Perm.mul_apply, CD.hb_face_step hS (hne t), ih]
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact (key k).symm
lemma hb_face_wd (hS : S.IsSimple) {z z' : D}
    (h : (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) =
      (CA.disc.addApex CD.m' CD.c).face (Sum.inl z')) :
    S.cut.face z = S.cut.face z' := by
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have h' := ((CA.disc.addApex CD.m' CD.c).face_eq_iff _ _).1 h
  by_cases hz : CA.disc.face z = CD.B
  · by_cases hz' : CA.disc.face z' = CD.B
    · have hfh : ∀ w, CA.disc.face w = CD.B → ∃ j k, CA.disc.FirstHitAt CD.c w j k := by
        intro w hw
        apply exists_firstHitAt
        have h1 : CA.disc.face w = CA.disc.face (M.α (CD.c 0)) :=
          hw.trans ((CA.disc.cornerFace_eq (CD.c 0)).symm.trans (CD.hB 0)).symm
        obtain ⟨t, ht⟩ := ((CA.disc.face_eq_iff _ _).1 h1).exists_nat_pow_eq
        exact ⟨t, 0, ht⟩
      obtain ⟨j, k, hk⟩ := hfh z hz
      obtain ⟨j', k', hk'⟩ := hfh z' hz'
      have h1 := addApex_sameCycle_of_firstHit (M := CA.disc) hc ⟨k, hk⟩
      have h2 := addApex_sameCycle_of_firstHit (M := CA.disc) hc ⟨k', hk'⟩
      have h4 : (CA.disc.addApex CD.m' CD.c).φ.SameCycle (Sum.inr (j, false))
          (Sum.inr (j - 1, true)) := by
        rw [← addApex_φ_inr_false (M := CA.disc) (c := CD.c) j]
        exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      have h3 : (CA.disc.addApex CD.m' CD.c).φ.SameCycle (Sum.inr (j - 1, true))
          (Sum.inr (j', false)) := h4.symm.trans (h1.symm.trans (h'.trans h2))
      obtain ⟨nn, hnn⟩ := CD.hseg (j - 1)
      rcases (addApex_face_apex_iff (M := CA.disc) hc CD.hB CD.hseg (j - 1) hnn _).1 h3 with
        h5 | h5 | ⟨_, _, h5⟩
      · simp at h5
      · have hjj : j' = j := by
          have h6 := Prod.mk.inj (Sum.inr_injective h5)
          rw [h6.1, sub_add_cancel]
        rw [CD.hb_face_firstHit hS hk, CD.hb_face_firstHit hS hk', hjj]
      · exact absurd h5 Sum.inr_ne_inl
    · obtain ⟨e, he, hze⟩ := (addApex_face_inl_iff (M := CA.disc) CD.hB hz' _).1 h'.symm
      cases Sum.inl_injective he
      exact (CD.hb_face_of_not_B hS hz' hze).symm
  · obtain ⟨e, he, hze⟩ := (addApex_face_inl_iff (M := CA.disc) CD.hB hz _).1 h'
    cases Sum.inl_injective he
    exact CD.hb_face_of_not_B hS hz hze
theorem heightB_core {τ : M.TorusCoords} (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hτ : τ.IsGood) (hS : S.IsSimple) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd0 : 0 < d) (hpos : CA.APos A)
    (f : (CA.disc.addApex CD.m' CD.c).Face → ℤ) (c0 : ℤ)
    (hfstep : ∀ z : D, f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α z))) =
      f ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) + M.flow A z)
    (hfgap : ∀ j, f ((CD.K hMs hZ).gap j) = c0 + stripVal CD.Kk CD.e1 j) :
    ∃ φ : (CA.disc.addApex CD.m' CD.c).Face → ℤ, (CD.K hMs hZ).IsLip φ ∧
      ∀ (i j : ℕ) (hi : i - 1 < (CD.K hMs hZ).n)
        (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K hMs hZ).n),
        CD.Kk < n + 1 + i → i < n + 1 → CD.Kk < n + 1 + j → j < n + 1 →
        φ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) - φ ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) =
          (i : ℤ) - j - d := by
  classical
  obtain ⟨-, -, hSc, -, hE3'⟩ := CD.order hS
  have hc : Injective CD.c := CA.disc.injective_of_vert_comp CD.hcv
  have hSNB : ((n + 1 : ℕ) : ℤ) = det (τ.cls B) (τ.curveCls S) := hSN.trans hSB.symm
  obtain ⟨nAB, hnAB⟩ : ∃ nAB : D → ℤ, ∀ x, nAB x = ind A x - ind B x := ⟨_, fun _ => rfl⟩
  have hflowAB : ∀ x, M.flowN nAB x = M.flow A x - M.flow B x := by
    intro x
    simp only [CMap.flowN, hnAB, CMap.flow, CMap.ind]
    ring
  have hbal : S.cut.BalancedN nAB := by
    intro v
    obtain ⟨d0, rfl⟩ := S.cut.vert_surjective v
    have hF : ∀ x, S.cut.flowN nAB x = M.flow A x - M.flow B x := fun x => hflowAB x
    simp only [hF, Finset.sum_sub_distrib]
    by_cases hv : ∃ i, M.vert d0 = S.vertex i
    · obtain ⟨i, hi⟩ := hv
      have hsA := hb_sum_sector hτ hA hSN i
      have hsB := hb_sum_sector hτ hB hSNB i
      have hvA := hb_sum_vertex hA (S.vertex i)
      have hvB := hb_sum_vertex hB (S.vertex i)
      by_cases hs : d0 ∈ S.sector i
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_outC_iff hS i d0).2 hs]
          exact VFCurve.cut_vert_eq_outC_iff hS i x
        rw [e, hsA, hsB, sub_self]
      · have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
            (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(VFCurve.cut_vert_eq_inC_iff hS i d0).2 ⟨hi, hs⟩]
          exact VFCurve.cut_vert_eq_inC_iff hS i x
        have hsec : (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
            (fun x => x ∈ S.sector i) = S.sector i := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨VFCurve.mem_sector_vert h, h⟩⟩
        have hsplit : ∀ C : Finset D,
            ∑ x ∈ (Finset.univ.filter fun x => M.vert x = S.vertex i).filter
              (fun x => x ∉ S.sector i), M.flow C x =
            ∑ x ∈ Finset.univ.filter (fun x => M.vert x = S.vertex i), M.flow C x -
              ∑ x ∈ S.sector i, M.flow C x := by
          intro C
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun x => M.vert x = S.vertex i) (fun x => x ∈ S.sector i), hsec]
          ring
        rw [e, hsplit, hsplit, hvA, hvB, hsA, hsB]
        ring
    · push_neg at hv
      have e : Finset.univ.filter (fun x => S.cut.vert x = S.cut.vert d0) =
          Finset.univ.filter (fun x => M.vert x = M.vert d0) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [eq_comm, VFCurve.cut_vert_eq_iff_of_not hv x, eq_comm]
      rw [e, hb_sum_vertex hA, hb_sum_vertex hB, sub_self]
  obtain ⟨g, hg⟩ := S.cut.exists_facePot_of_sphere hZ hbal
  have hg2 : ∀ x, g (S.cut.face (M.α x)) = g (S.cut.face x) + M.flowN nAB x :=
    (facePot_iff g (S.cut.flowN nAB)).1 hg
  have hgd : g S.hOut - g S.hIn = d := by
    have hpair := VFCurve.pairN_eq_of_cut_pot S τ hS nAB g hg2
    have hpAB : τ.pairN nAB = τ.cls A - τ.cls B := by
      rw [τ.cls_eq_pairN, τ.cls_eq_pairN]
      unfold TorusCoords.pairN
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hnAB, sub_smul]
    rw [hpAB, hd] at hpair
    have hC : τ.curveCls S ≠ 0 := by
      intro h
      rw [h] at hSN
      simp only [det, Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero] at hSN
      omega
    have h0 : (d - (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)))) •
        τ.curveCls S = 0 := by
      rw [sub_smul, hpair, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · show g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0)) = d
      linarith
    · exact absurd h hC
  have hbL : CA.bL = S.hIn := by
    have hgc : ∀ x, g (S.cut.cornerFace (S.cut.σ x)) =
        g (S.cut.cornerFace x) + (M.flow A (S.cut.σ x) - M.flow B (S.cut.σ x)) :=
      fun x => (hg x).trans (congrArg (g (S.cut.cornerFace x) + ·) (hflowAB (S.cut.σ x)))
    have hmono : ∀ k : Fin (CA.m + 1),
        g (S.cut.cornerFace (CA.arc.inC 0)) ≤ g (S.cut.cornerFace (CA.arc.outC k)) := by
      intro k
      induction k using Fin.induction with
      | zero => exact hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc 0
      | succ i ih =>
        have h2 := hb_arc_step hτ hS CA hA hB hSN hSNB hpos g hgc i.succ
        rw [← CA.arc.same_face i] at h2
        linarith
    have hLR : g CA.bL ≤ g CA.bR := by
      have h := hmono (Fin.last CA.m)
      rwa [CA.arc.start, CA.arc.stop] at h
    rcases CA.holes with ⟨hL, hR⟩ | ⟨hL, -⟩
    · exfalso
      rw [hL, hR] at hLR
      linarith
    · exact hL
  obtain ⟨r₀, r₁, hE3⟩ := hE3' hbL
  obtain ⟨gt, hgt⟩ : ∃ gt : (CA.disc.addApex CD.m' CD.c).Face → ℤ,
      ∀ z, gt ((CA.disc.addApex CD.m' CD.c).face (Sum.inl z)) = g (S.cut.face z) := by
    refine ⟨fun F => if h : ∃ z, (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) = F then
      g (S.cut.face h.choose) else 0, fun z => ?_⟩
    have h : ∃ z', (CA.disc.addApex CD.m' CD.c).face (Sum.inl z') =
        (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) := ⟨z, rfl⟩
    show (if h : ∃ z', (CA.disc.addApex CD.m' CD.c).face (Sum.inl z') =
        (CA.disc.addApex CD.m' CD.c).face (Sum.inl z) then g (S.cut.face h.choose) else 0) = _
    rw [dif_pos h]
    exact congrArg g (CD.hb_face_wd hS h.choose_spec)
  obtain ⟨φ, hφ⟩ : ∃ φ : (CA.disc.addApex CD.m' CD.c).Face → ℤ, ∀ F, φ F = f F - gt F :=
    ⟨_, fun _ => rfl⟩
  have hφstep : ∀ e, φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α e))) =
      φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) + M.flow B e := by
    intro e
    rw [hφ, hφ, hfstep e, hgt, hgt, hg2 e, hflowAB e]
    ring
  refine ⟨φ, ?_, ?_⟩
  ·
    intro x x' hxx hxω
    have hω : ∀ j, (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (j, true)) ≠
        (CA.disc.addApex CD.m' CD.c).vert x := by
      intro j h
      exact hxω (h.symm.trans (CA.disc.addApex_vert_inr_true j))
    have hx0 : ∃ x₀, (CA.disc.addApex CD.m' CD.c).vert x₀ = (CA.disc.addApex CD.m' CD.c).vert x ∧
        ∀ y, (CA.disc.addApex CD.m' CD.c).vert y = (CA.disc.addApex CD.m' CD.c).vert x →
          y ≠ x₀ → ∃ e, y = Sum.inl e := by
      by_cases h : ∃ j, (CA.disc.addApex CD.m' CD.c).vert (Sum.inr (j, false)) =
          (CA.disc.addApex CD.m' CD.c).vert x
      · obtain ⟨j, hj⟩ := h
        refine ⟨Sum.inr (j, false), hj, fun y hy hne => ?_⟩
        rcases y with e | ⟨j', _ | _⟩
        · exact ⟨e, rfl⟩
        · exfalso
          apply hne
          have h1 := (CA.disc.addApex_vert_eq_iff hc _ _).1 (hy.trans hj.symm)
          simp only [apexVLabel, Sum.inl.injEq] at h1
          rw [CD.hcv h1]
        · exact absurd hy (hω j')
      · push_neg at h
        refine ⟨x, rfl, fun y hy hne => ?_⟩
        rcases y with e | ⟨j', _ | _⟩
        · exact ⟨e, rfl⟩
        · exact absurd hy (h j')
        · exact absurd hy (hω j')
    obtain ⟨x₀, hx₀v, hx₀⟩ := hx0
    have hfK : ∀ e, φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) -
        φ ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α (Sum.inl e))) =
          -M.flow B e := by
      intro e
      show φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl e)) -
        φ ((CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α e))) = _
      rw [hφstep e]
      ring
    have hvert_inl : ∀ e e', (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e) =
        (CA.disc.addApex CD.m' CD.c).vert (Sum.inl e') → M.vert e = M.vert e' := by
      intro e e' h
      have h1 := (CA.disc.addApex_vert_eq_iff hc _ _).1 h
      simp only [apexVLabel, Sum.inl.injEq] at h1
      exact CA.vert_eq_of_disc_vert_eq h1
    have hfl3 : ∀ e, M.flow B e = -1 ∨ M.flow B e = 0 ∨ M.flow B e = 1 := by
      intro e
      unfold CMap.flow
      split_ifs <;> simp
    have hflp : ∀ e, M.flow B e = 1 → e ∈ B := by
      intro e h
      by_contra h2
      unfold CMap.flow at h
      simp only [h2, if_false, zero_sub] at h
      split_ifs at h <;> omega
    have hfln : ∀ e, M.flow B e = -1 → M.α e ∈ B := by
      intro e h
      by_contra h2
      unfold CMap.flow at h
      simp only [h2, if_false, sub_zero] at h
      split_ifs at h <;> omega
    refine hb_abs_corner_sub_le (CA.disc.addApex CD.m' CD.c) φ
      (fun y => φ ((CA.disc.addApex CD.m' CD.c).face y) -
        φ ((CA.disc.addApex CD.m' CD.c).face ((CA.disc.addApex CD.m' CD.c).α y)))
      (fun y => rfl) x₀ hx₀v ?_ ?_ ?_ rfl hxx.symm
    · intro y hy hne
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      simp only [hfK]
      rcases hfl3 e with h | h | h <;> rw [h] <;> norm_num
    · intro y y' hy hy' hne hne' hfy hfy'
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      obtain ⟨e', rfl⟩ := hx₀ y' hy' hne'
      simp only [hfK] at hfy hfy'
      have h1 : M.α e ∈ B := hfln e (by linarith)
      have h2 : M.α e' ∈ B := hfln e' (by linarith)
      have h3 : M.vert e = M.vert e' := hvert_inl e e' (hy.trans hy'.symm)
      have h4 := hB.in_unique h1 h2 (by
        show M.vert (M.α (M.α e)) = M.vert (M.α (M.α e'))
        rw [M.α_α', M.α_α', h3])
      rw [M.α.injective h4]
    · intro y y' hy hy' hne hne' hfy hfy'
      obtain ⟨e, rfl⟩ := hx₀ y hy hne
      obtain ⟨e', rfl⟩ := hx₀ y' hy' hne'
      simp only [hfK] at hfy hfy'
      have h1 : e ∈ B := hflp e (by linarith)
      have h2 : e' ∈ B := hflp e' (by linarith)
      rw [hB.out_unique h1 h2 (hvert_inl e e' (hy.trans hy'.symm))]
  ·
    intro i j hi hj hKi hi1 hKj hj1
    have hn := CD.hn
    have he1 := CD.he1
    have hKn : (CD.K hMs hZ).n = CD.m' + 1 := rfl
    have hmn : n + 1 ≤ CD.m' + 1 := by
      choose jf hjf using fun i => (hSc i).2
      have hinj : Injective jf := fun a b h =>
        VFCurve.outC_injective hS (by rw [← hjf a, ← hjf b, h])
      simpa using Fintype.card_le_of_injective jf hinj
    have hKk : n + 1 ≤ CD.Kk := by
      by_contra hlt
      push_neg at hlt
      have p1 : 2 * CD.Kk + CD.e1 - (n + 1) < CD.m' + 1 := by omega
      have h1 := (hE3 (n + 1) (by omega) p1 (by omega) le_rfl).2
      have p2 : 2 * CD.Kk + CD.e1 - (n + 1) + 1 - 1 < CD.m' + 1 := by omega
      have h2 := (hE3 (2 * CD.Kk + CD.e1 - (n + 1) + 1) p2 (by omega) (by omega) (by omega)).1
      have e : (⟨2 * CD.Kk + CD.e1 - (n + 1), p1⟩ : Fin (CD.m' + 1)) =
          ⟨2 * CD.Kk + CD.e1 - (n + 1) + 1 - 1, p2⟩ := Fin.ext (by simp)
      rw [e, h2] at h1
      exact VFCurve.inC_ne_outC hS _ _ h1.symm
    have htD : ∀ x : Fin (CD.K hMs hZ).n,
        (CD.K hMs hZ).tDart x = Sum.inr (-(Fin.cast hKn x), true) := fun x =>
      CA.disc.apexDisc_tDart (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg
        (Fin.cast hKn x)
    have hgapF : ∀ (x : Fin (CD.K hMs hZ).n) (y : Fin (CD.m' + 1)), x.val = y.val →
        (CD.K hMs hZ).gap x = (CA.disc.addApex CD.m' CD.c).face (Sum.inl (M.α (CD.c (-y)))) := by
      intro x y hxy
      have hy : Fin.cast hKn x = y := Fin.ext hxy
      rw [← (CD.K hMs hZ).face_α_tDart x, htD x, hy, addApex_α_inr, Bool.not_true,
        ← addApex_φ_inl_αc CA.disc hc (-y), face_φ]
      rfl
    have hφgap : ∀ (a : ℕ) (hx : a < (CD.K hMs hZ).n) (y : Fin (CD.m' + 1)), a = y.val →
        φ ((CD.K hMs hZ).gap ⟨a, hx⟩) =
          c0 + stripVal CD.Kk CD.e1 a - g (S.cut.face (M.α (CD.c (-y)))) := by
      intro a hx y hay
      rw [hφ, hfgap ⟨a, hx⟩, hgapF ⟨a, hx⟩ y hay, hgt]
    have hout : ∀ k, S.cut.face (M.α (S.outC k)) = S.hOut := by
      intro k
      show S.cut.face (S.cut.α (S.outC k)) = S.cut.cornerFace (S.outC 0)
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_outC hS k 0]
    have hin : ∀ k, S.cut.face (M.α (S.inC k)) = S.hIn := by
      intro k
      show S.cut.face (S.cut.α (S.inC k)) = S.cut.cornerFace (S.inC 0)
      rw [← S.cut.cornerFace_eq, VFCurve.cut_cornerFace_inC hS k 0]
    have hi₁ : i - 1 < CD.m' + 1 := hi
    have hp := (hE3 i hi₁ (by omega) hKi (by omega)).1
    have hpv : φ ((CD.K hMs hZ).gap ⟨i - 1, hi⟩) = c0 + i - g S.hOut := by
      rw [hφgap (i - 1) hi ⟨i - 1, hi₁⟩ rfl, hp, hout]
      have hsv : stripVal CD.Kk CD.e1 (i - 1) = i := by
        unfold stripVal
        rw [if_pos (by omega)]
        omega
      rw [hsv]
    have hq2 : 2 * CD.Kk + CD.e1 - (j + 1) < CD.m' + 1 := by omega
    have hq := (hE3 (j + 1) (by omega) hq2 (by omega) (by omega)).2
    have hqv : φ ((CD.K hMs hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) = c0 + j - g S.hIn := by
      rw [hφgap _ hj ⟨2 * CD.Kk + CD.e1 - (j + 1), hq2⟩
        (by change _ = 2 * CD.Kk + CD.e1 - (j + 1); omega), hq, hin]
      have hsv : stripVal CD.Kk CD.e1 (2 * CD.Kk + CD.e1 - 1 - j) = j := by
        unfold stripVal
        rw [if_neg (by omega), if_pos (by omega)]
        omega
      rw [hsv]
    rw [hpv, hqv]
    linarith
end CylDisc
end GNW.CMap
end

-- === MOD 163: GNW.TorusFoldConnComb ===
section
namespace GNW
lemma stripFoldNat_of_out {Kk e1 s e t : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ Kk)
    (ht : t < Kk) (hout : ¬ (s ≤ t + 1 ∧ t + 1 ≤ e)) :
    stripFoldNat Kk e1 s e t = 2 * Kk + e1 - 1 - t := by
  unfold stripFoldNat stripNat
  split_ifs <;> omega
lemma not_inBlock_of_out {Kk e1 s e t : ℕ} (heK : e ≤ Kk) (ht : t < Kk)
    (hout : ¬ (s ≤ t + 1 ∧ t + 1 ≤ e)) : ¬ InBlock Kk e1 s e t := by
  unfold InBlock
  omega
theorem foldConn_of_tau {β γ : Type*} {Kk e1 e2 s e n : ℕ} (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ Kk) (hn : n = 2 * Kk + e1 + e2) (P' : Pairing n)
    (hP' : ∀ j : Fin n, (P'.π j : ℕ) = stripFoldNat Kk e1 s e j) (π : Fin n → β)
    (pF qF : Fin Kk → Fin n) (hpF : ∀ t, (pF t : ℕ) = t)
    (hqF : ∀ t, (qF t : ℕ) = 2 * Kk + e1 - 1 - t)
    (τ : Fin Kk → Fin Kk) (cyc : Fin Kk → γ)
    (h1 : ∀ t, π (qF t) = π (pF (τ t)))
    (h2 : ∀ t, cyc (τ t) = cyc t)
    (h3 : ∀ t t' : Fin Kk, s ≤ t.val + 1 → t.val + 1 ≤ e → s ≤ t'.val + 1 → t'.val + 1 ≤ e →
      cyc t = cyc t' → t = t')
    (h4 : ∀ t, ∃ t' : Fin Kk, (s ≤ t'.val + 1 ∧ t'.val + 1 ≤ e) ∧ cyc t' = cyc t)
    (h5 : ∀ t t', cyc t' = cyc t → ∃ a : ℕ, τ^[a] t = t')
    (h6 : ∀ x : Fin n, ∃ t, π x = π (pF t)) :
    ∀ a b : Fin n, Relation.ReflTransGen (fun a b : Fin n => P'.π a = b ∨ π a = π b) a b := by
  classical
  set Rout : Fin n → Fin n → Prop :=
    fun a b => (¬ InBlock Kk e1 s e a ∧ P'.π a = b) ∨ π a = π b with hRout
  have hpq : ∀ t : Fin Kk, ¬ (s ≤ t.val + 1 ∧ t.val + 1 ≤ e) → Rout (pF t) (qF t) := by
    intro t ht
    left
    refine ⟨?_, Fin.ext ?_⟩
    · rw [hpF]
      exact not_inBlock_of_out heK t.isLt ht
    · rw [hP', hpF, hqF]
      exact stripFoldNat_of_out hs hse heK t.isLt ht
  have hqp : ∀ t : Fin Kk, Rout (qF t) (pF (τ t)) := fun t => Or.inr (h1 t)
  have hchain : ∀ (a : ℕ) (t : Fin Kk),
      (∀ b < a, ¬ (s ≤ (τ^[b] t).val + 1 ∧ (τ^[b] t).val + 1 ≤ e)) →
      Relation.ReflTransGen Rout (pF t) (pF (τ^[a] t)) := by
    intro a
    induction a with
    | zero => intro t _; exact Relation.ReflTransGen.refl
    | succ a ih =>
      intro t hb
      have h0 := ih t (fun b hb' => hb b (by omega))
      have hstep : Relation.ReflTransGen Rout (pF (τ^[a] t)) (pF (τ^[a + 1] t)) := by
        rw [Function.iterate_succ_apply']
        exact (Relation.ReflTransGen.single (hpq _ (hb a (by omega)))).tail (hqp _)
      exact h0.trans hstep
  have hcyc_iter : ∀ (b : ℕ) (u : Fin Kk), cyc (τ^[b] u) = cyc u := by
    intro b
    induction b with
    | zero => intro u; rfl
    | succ b ih => intro u; rw [Function.iterate_succ_apply', h2, ih]
  refine stripFold_conn hs hse heK hn P' hP' π ?_ ?_
  ·
    intro i hi1 hi2 hsi hie
    set t : Fin Kk := ⟨i - 1, by omega⟩ with ht
    have htb : s ≤ t.val + 1 ∧ t.val + 1 ≤ e := by
      simp only [ht]
      omega
    have eq1 : (⟨2 * Kk + e1 - i, hi2⟩ : Fin n) = qF t := Fin.ext (by rw [hqF]; simp only [ht]; omega)
    have eq2 : (⟨i - 1, hi1⟩ : Fin n) = pF t := Fin.ext (by rw [hpF])
    rw [eq1, eq2]
    have hex : ∃ a, τ^[a] (τ t) = t := h5 (τ t) t (h2 t).symm
    have ha₀ : τ^[Nat.find hex] (τ t) = t := Nat.find_spec hex
    have hmin : ∀ b < Nat.find hex,
        ¬ (s ≤ (τ^[b] (τ t)).val + 1 ∧ (τ^[b] (τ t)).val + 1 ≤ e) := by
      intro b hb hin
      have hc : cyc (τ^[b] (τ t)) = cyc t := (hcyc_iter b (τ t)).trans (h2 t)
      exact Nat.find_min hex hb (h3 _ _ hin.1 hin.2 htb.1 htb.2 hc)
    have hc := hchain (Nat.find hex) (τ t) hmin
    rw [ha₀] at hc
    exact (Relation.ReflTransGen.single (hqp t)).trans hc
  ·
    intro x
    obtain ⟨t, ht⟩ := h6 x
    obtain ⟨t', ht'b, ht'c⟩ := h4 t
    have hex : ∃ a, s ≤ (τ^[a] t).val + 1 ∧ (τ^[a] t).val + 1 ≤ e := by
      obtain ⟨a, ha⟩ := h5 t t' ht'c
      exact ⟨a, by rw [ha]; exact ht'b⟩
    have hspec := Nat.find_spec hex
    have hc := hchain (Nat.find hex) t (fun b hb => Nat.find_min hex hb)
    refine ⟨(τ^[Nat.find hex] t).val + 1, by have := (τ^[Nat.find hex] t).isLt; omega,
      hspec.1, hspec.2, ?_⟩
    have eq : (⟨(τ^[Nat.find hex] t).val + 1 - 1, by have := (τ^[Nat.find hex] t).isLt; omega⟩ :
        Fin n) = pF (τ^[Nat.find hex] t) := Fin.ext (by rw [hpF]; simp)
    rw [eq]
    exact (Relation.ReflTransGen.single (show Rout x (pF t) from Or.inr ht)).trans hc
end GNW
end

-- === MOD 164: GNW.TorusFoldConn ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}
namespace CylDisc
variable {CA : CylArc S} (CD : CylDisc CA)
include CD in
lemma fc_not_out_in {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {x x' : D} (hx : x ∈ A) (hxs : CA.Split x) (hx' : M.α x' ∈ A)
    (hv : CA.disc.vert x = CA.disc.vert x') : False := by
  have hH := CylArc.lk_high_of_mem hτ hA hSN hpos hx
  have hL : CA.Low x' := by
    have := CylArc.lk_low_of_mem hτ hA hSN hpos hx'
    rwa [M.α_α'] at this
  have hx's : CA.Split x' := CylArc.lk_split_of_disc_vert hv hxs
  obtain ⟨j, hj⟩ := CD.split x hxs
  rcases Nat.lt_or_ge j.val CD.Kk with h1 | h1
  · exact CylArc.lk_not_high_low hx's (CD.high j h1 x' (hv.symm.trans hj)) hL
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h2 | h2
  · exact (CD.mixed j (Or.inl ⟨h1, h2⟩) x hj).1 hH
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h3 | h3
  · exact CylArc.lk_not_high_low hxs hH (CD.low j h2 h3 x hj)
  · exact (CD.mixed j (Or.inr h3) x hj).1 hH
lemma fc_exists_hi {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    {d : D} (hd : CA.Split d) :
    ∃ j : Fin (CD.m' + 1), j.val < CD.Kk ∧ ∃ d1 ∈ A,
      CA.disc.vert d1 = CA.disc.vert (CD.c (-j)) ∧ M.vert d1 = M.vert d := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos hd
  have hd1s : CA.Split d1 := (CA.split_iff_of_vert_eq hd1v).2 hd
  obtain ⟨j, hj⟩ := CD.split d1 hd1s
  have hH := CylArc.lk_high_of_mem hτ hA hSN hpos hd1A
  refine ⟨j, ?_, d1, hd1A, hj, hd1v⟩
  by_contra hjK
  have hjK' : CD.Kk ≤ j.val := not_lt.1 hjK
  rcases Nat.lt_or_ge j.val (CD.Kk + CD.e1) with h2 | h2
  · exact (CD.mixed j (Or.inl ⟨hjK', h2⟩) d1 hj).1 hH
  rcases Nat.lt_or_ge j.val (2 * CD.Kk + CD.e1) with h3 | h3
  · exact CylArc.lk_not_high_low hd1s hH (CD.low j h2 h3 d1 hj)
  · exact (CD.mixed j (Or.inr h3) d1 hj).1 hH
lemma fc_exists_out {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) :
    ∃ d ∈ A, CA.disc.vert d = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos (CD.term_split (-j))
  exact ⟨d1, hd1A, CD.high_all j hj d1 hd1v (CylArc.lk_high_of_mem hτ hA hSN hpos hd1A)⟩
lemma fc_exists_in {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (j : Fin (CD.m' + 1)) (h1 : CD.Kk + CD.e1 ≤ j.val) (h2 : j.val < 2 * CD.Kk + CD.e1) :
    ∃ e ∈ A, CA.disc.vert (M.α e) = CA.disc.vert (CD.c (-j)) := by
  obtain ⟨d1, hd1A, hd1v⟩ := CylArc.lk_exists_out hτ hA hSN hpos (CD.term_split (-j))
  obtain ⟨e1, he1A, he1v⟩ := (hA.exists_head_iff (M.vert (CD.c (-j)))).2 ⟨d1, hd1A, hd1v⟩
  exact ⟨e1, he1A, CD.low_all j h1 h2 (M.α e1) he1v (CylArc.lk_low_of_mem hτ hA hSN hpos he1A)⟩
lemma fc_K_t (hMs : M.IsSimple) (hZ : S.cut.IsSphere) (i : Fin (CD.m' + 1)) :
    (CD.K hMs hZ).t i = (CA.disc.addApex CD.m' CD.c).vert (Sum.inl (CD.c (-i))) := by
  rw [CA.disc.addApex_vert_inl CD.lk_hc]
  exact CA.disc.apexDisc_t (CA.disc_isSimple hMs) (CA.disc_isSphere hZ) CD.hcv CD.hB CD.hseg i
lemma fc_mem_AK {A : Finset D} {x : D ⊕ (Fin (CD.m' + 1) × Bool)} :
    x ∈ CD.AK A ↔ ∃ y, x = Sum.inl y ∧ (y ∈ A ∨ M.α y ∈ A) := by
  unfold AK
  simp only [Finset.mem_map, Finset.mem_union, Finset.mem_image, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, rfl, ?_⟩
    rcases hy with hy | ⟨z, hz, rfl⟩
    · exact Or.inl hy
    · right
      rwa [M.α_α']
  · rintro ⟨y, rfl, hy⟩
    refine ⟨y, ?_, rfl⟩
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr ⟨M.α y, hy, M.α_α' y⟩
lemma fc_seg {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hMs : M.IsSimple) (hZ : S.cut.IsSphere)
    (hFlink : (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A))
    (j : Fin (CD.m' + 1)) (hj : j.val < CD.Kk) {o : D} (ho : o ∈ A)
    (hov : CA.disc.vert o = CA.disc.vert (CD.c (-j))) {R : ℕ}
    (hR : CA.Split (M.α ((M.famNext A)^[R] o)))
    (hRmin : ∀ r < R, ¬ CA.Split (M.α ((M.famNext A)^[r] o))) :
    M.head ((M.famNext A)^[R] o) = M.vert (CD.c (-(CD.pairing.π j))) := by
  have hos : CA.Split o := CylArc.lk_split_of_disc_vert hov.symm (CD.term_split (-j))
  have hfr : ∀ r, (M.famNext A)^[r] o ∈ A := hA.famNext_iterate_mem ho
  have hstep : ∀ y y', (∃ r, r ≤ R ∧ (y = (M.famNext A)^[r] o ∨ M.α y = (M.famNext A)^[r] o)) →
      (y' ∈ A ∨ M.α y' ∈ A) → CA.disc.vert y' = CA.disc.vert (M.α y) →
      ∃ r, r ≤ R ∧ (y' = (M.famNext A)^[r] o ∨ M.α y' = (M.famNext A)^[r] o) := by
    rintro y y' ⟨r, hrR, hy | hy⟩ hy' hv
    · subst hy
      have hMv : M.vert y' = M.head ((M.famNext A)^[r] o) := CA.vert_eq_of_disc_vert_eq hv
      rcases hy' with hy' | hy'
      · rcases Nat.lt_or_ge r R with hr | hr
        · refine ⟨r + 1, by omega, Or.inl ?_⟩
          rw [Function.iterate_succ_apply']
          exact (hA.famNext_eq_of (hfr r) hy' hMv).symm
        · have hrR' : r = R := by omega
          subst hrR'
          exact (CD.fc_not_out_in hτ hA hSN hpos hy' ((CA.split_iff_of_vert_eq hMv).2 hR)
            (by rw [M.α_α']; exact hfr r) hv).elim
      · refine ⟨r, hrR, Or.inr ?_⟩
        exact hA.in_unique hy' (hfr r) (by rw [CMap.head_α]; exact hMv)
    · have hMv : M.vert y' = M.vert ((M.famNext A)^[r] o) := by
        rw [← hy]; exact CA.vert_eq_of_disc_vert_eq hv
      rcases hy' with hy' | hy'
      · exact ⟨r, hrR, Or.inl (hA.out_unique hy' (hfr r) hMv)⟩
      · rcases Nat.eq_zero_or_pos r with hr0 | hr0
        · subst hr0
          exact (CD.fc_not_out_in hτ hA hSN hpos ho hos hy'
            (by rw [hv, hy]; rfl)).elim
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          refine ⟨r', by omega, Or.inr ?_⟩
          apply hA.in_unique hy' (hfr r')
          rw [CMap.head_α, hMv, Function.iterate_succ_apply']
          exact hA.vert_famNext (hfr r')
  have hall : ∀ z, (CA.disc.addApex CD.m' CD.c).FReach (CD.AK A) ((CD.K hMs hZ).t j) z →
      ∀ y, (y ∈ A ∨ M.α y ∈ A) → (CA.disc.addApex CD.m' CD.c).vert (Sum.inl y) = z →
        ∃ r, r ≤ R ∧ (y = (M.famNext A)^[r] o ∨ M.α y = (M.famNext A)^[r] o) := by
    intro z hz
    induction hz with
    | refl =>
      intro y hy hyz
      rw [CD.fc_K_t hMs hZ j, CD.lk_vert_inl] at hyz
      rcases hy with hy | hy
      · exact ⟨0, Nat.zero_le _, Or.inl
          (hA.out_unique hy ho (CA.vert_eq_of_disc_vert_eq (hyz.trans hov.symm)))⟩
      · exact (CD.fc_not_out_in hτ hA hSN hpos ho hos hy (hov.trans hyz.symm)).elim
    | tail _ hst ih =>
      obtain ⟨d, hd, hdv, hdh⟩ := hst
      obtain ⟨y, rfl, hy⟩ := CD.fc_mem_AK.1 hd
      have hSy := ih y hy hdv
      intro y' hy' hy'w
      have hv : CA.disc.vert y' = CA.disc.vert (M.α y) := by
        have h := hdh.trans hy'w.symm
        rw [CD.lk_head_inl] at h
        exact h.symm
      exact hstep y y' hSy hy' hv
  have hreach := hFlink.conn j
  have hπj : (CD.pairing.π j).val = 2 * CD.Kk + CD.e1 - 1 - j.val := by
    show stripNat CD.Kk CD.e1 j = _
    unfold stripNat
    simp [hj]
  obtain ⟨e', he'A, he'v⟩ := CD.fc_exists_in hτ hA hSN hpos (CD.pairing.π j) (by omega) (by omega)
  obtain ⟨r, hrR, h | h⟩ := hall _ hreach (M.α e') (Or.inr (by rw [M.α_α']; exact he'A))
    (by rw [CD.fc_K_t hMs hZ, CD.lk_vert_inl]; exact he'v)
  · exact (hA.α_not_mem _ he'A (by rw [h]; exact hfr r)).elim
  · rw [M.α_α'] at h
    have hhead : M.head ((M.famNext A)^[r] o) = M.vert (CD.c (-(CD.pairing.π j))) := by
      rw [← h]
      exact CA.vert_eq_of_disc_vert_eq he'v
    have hrR' : r = R := by
      by_contra hne
      exact hRmin r (lt_of_le_of_ne hrR hne)
        ((CA.split_iff_of_vert_eq hhead).2 (CD.term_split _))
    rw [← hrR']
    exact hhead
theorem fold_conn_core {τ : M.TorusCoords} (hM : M.IsTorus) (hMs : M.IsSimple)
    (hZ : S.cut.IsSphere) (hτ : τ.IsGood) (hS : S.IsSimple) {A : Finset D} (hA : M.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a) {k : ℕ}
    (hk : (M.famCycles A).card = k)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (hpos : CA.APos A)
    (hFlink : (CD.K hMs hZ).IsLinkage CD.pairing (CD.AK A))
    {s e : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) (hek : e + 1 = s + k)
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1) :
    ∀ a b : Fin (CD.m' + 1), Relation.ReflTransGen
      (fun a b => (CD.foldPairing s e hs hse heK).π a = b ∨
        M.vert (CD.c (-a)) = M.vert (CD.c (-b))) a b := by
  classical
  have hn := CD.hn
  obtain ⟨pF, hpF⟩ : ∃ pF : Fin CD.Kk → Fin (CD.m' + 1), ∀ t, (pF t : ℕ) = t :=
    ⟨fun t => ⟨t, by have := t.isLt; omega⟩, fun t => rfl⟩
  obtain ⟨qF, hqF⟩ : ∃ qF : Fin CD.Kk → Fin (CD.m' + 1),
      ∀ t, (qF t : ℕ) = 2 * CD.Kk + CD.e1 - 1 - t :=
    ⟨fun t => ⟨2 * CD.Kk + CD.e1 - 1 - t, by have := t.isLt; omega⟩, fun t => rfl⟩
  have hpq : ∀ t, CD.pairing.π (pF t) = qF t := by
    intro t
    apply Fin.ext
    show stripNat CD.Kk CD.e1 (pF t) = _
    rw [hpF, hqF]
    unfold stripNat
    simp [t.isLt]
  have hhi : ∀ t, ∃ d ∈ A, CA.disc.vert d = CA.disc.vert (CD.c (-(pF t))) :=
    fun t => CD.fc_exists_out hτ hA hSN hpos (pF t) (by rw [hpF]; exact t.isLt)
  choose o hoA hov using hhi
  have hos : ∀ t, CA.Split (o t) := fun t =>
    CylArc.lk_split_of_disc_vert (hov t).symm (CD.term_split _)
  have hoinj : ∀ t t', o t = o t' → t = t' := by
    intro t t' h
    have h1 : CA.disc.vert (CD.c (-(pF t))) = CA.disc.vert (CD.c (-(pF t'))) := by
      rw [← hov t, ← hov t', h]
    have h2 := neg_injective (CD.hcv h1)
    apply Fin.ext
    rw [← hpF t, ← hpF t', h2]
  have hfr : ∀ t r, (M.famNext A)^[r] (o t) ∈ A := fun t => hA.famNext_iterate_mem (hoA t)
  have hRex : ∀ t, ∃ R, CA.Split (M.α ((M.famNext A)^[R] (o t))) ∧
      ∀ r < R, ¬ CA.Split (M.α ((M.famNext A)^[r] (o t))) := by
    intro t
    obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
    have hex : ∃ r, CA.Split (M.α ((M.famNext A)^[r] (o t))) := by
      have h := hN (o t) (hoA t)
      rw [show N = N - 1 + 1 by omega, Function.iterate_succ_apply'] at h
      have hv : M.vert (o t) = M.head ((M.famNext A)^[N - 1] (o t)) := by
        rw [← hA.vert_famNext (hfr t (N - 1)), h]
      exact ⟨N - 1, (CA.split_iff_of_vert_eq hv).1 (hos t)⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  choose R hR hRmin using hRex
  have htnex : ∀ t, ∃ t' : Fin CD.Kk,
      M.vert (CD.c (-(pF t'))) = M.head ((M.famNext A)^[R t] (o t)) := by
    intro t
    obtain ⟨j, hj, d1, -, hd1, hd1v⟩ := CD.fc_exists_hi hτ hA hSN hpos (hR t)
    refine ⟨⟨j, hj⟩, ?_⟩
    have hj' : pF ⟨j, hj⟩ = j := Fin.ext (hpF _)
    rw [hj']
    exact (CA.vert_eq_of_disc_vert_eq hd1).symm.trans hd1v
  choose tn htn using htnex
  have hseg : ∀ t, M.head ((M.famNext A)^[R t] (o t)) = M.vert (CD.c (-(qF t))) := by
    intro t
    rw [← hpq t]
    exact CD.fc_seg hτ hA hSN hpos hMs hZ hFlink (pF t) (by rw [hpF]; exact t.isLt) (hoA t)
      (hov t) (hR t) (hRmin t)
  have hnext : ∀ t, M.famNext A ((M.famNext A)^[R t] (o t)) = o (tn t) := by
    intro t
    apply hA.famNext_eq_of (hfr t (R t)) (hoA (tn t))
    rw [CA.vert_eq_of_disc_vert_eq (hov (tn t)), htn t]
  have h1 : ∀ t, M.vert (CD.c (-(qF t))) = M.vert (CD.c (-(pF (tn t)))) := by
    intro t
    rw [htn t, hseg t]
  have h2 : ∀ t, M.famCycle A (o (tn t)) = M.famCycle A (o t) := by
    intro t
    apply hA.famCycle_eq_of_mem (hoA t)
    refine IsFamily.mem_famCycle.2 ⟨hoA _, R t + 1, ?_⟩
    rw [Function.iterate_succ_apply', hnext]
  obtain ⟨-, -, -, ⟨r₀, r₁, hE3⟩, -⟩ := CD.order hS
  have hblk : ∀ t : Fin CD.Kk, s ≤ t.val + 1 → t.val + 1 ≤ e →
      M.vert (o t) = S.vertex ⟨(r₀ + (t.val + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    intro t h1 h2
    have hi : t.val + 1 - 1 < CD.m' + 1 := by have := t.isLt; omega
    have hi' : 2 * CD.Kk + CD.e1 - (t.val + 1) < CD.m' + 1 := by omega
    have hE := (hE3 (t.val + 1) hi hi' (by omega) (by omega)).1
    have hpe : (⟨t.val + 1 - 1, hi⟩ : Fin (CD.m' + 1)) = pF t := Fin.ext (by rw [hpF]; simp)
    rw [hpe] at hE
    rw [CA.vert_eq_of_disc_vert_eq (hov t), hE]
  have hkN : (k : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := by
    have hclsA : τ.cls A = k • a := by
      rw [TorusCoords.cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const, hk]
    rw [hSN, hclsA]
    refine ⟨det a (τ.curveCls S), ?_⟩
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have h3 : ∀ t t' : Fin CD.Kk, s ≤ t.val + 1 → t.val + 1 ≤ e → s ≤ t'.val + 1 →
      t'.val + 1 ≤ e → M.famCycle A (o t) = M.famCycle A (o t') → t = t' := by
    intro t t' h1 h2 h1' h2' hcc
    have hC : M.famCycle A (o t) ∈ M.famCycles A :=
      IsFamily.mem_famCycles_iff.2 ⟨o t, hoA t, rfl⟩
    have hd := TorusCoords.dvd_sub_of_mem_cyc hτ hA hcyc hk S hSN hC
      ⟨o t, IsFamily.self_mem_famCycle (hoA t), hblk t h1 h2⟩
      ⟨o t', by rw [hcc]; exact IsFamily.self_mem_famCycle (hoA t'), hblk t' h1' h2'⟩
    obtain ⟨c1, hc1⟩ := hd
    obtain ⟨c2, hc2⟩ := hkN
    have e1 := Nat.mod_add_div (r₀ + (t.val + 1)) (n + 1)
    have e2 := Nat.mod_add_div (r₀ + (t'.val + 1)) (n + 1)
    have e1' : (((r₀ + (t.val + 1)) % (n + 1) : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) =
        (r₀ : ℤ) + ((t.val : ℤ) + 1) := by exact_mod_cast e1
    have e2' : (((r₀ + (t'.val + 1)) % (n + 1) : ℕ) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ) =
        (r₀ : ℤ) + ((t'.val : ℤ) + 1) := by exact_mod_cast e2
    have hdiff : (k : ℤ) ∣ (t.val : ℤ) - t'.val := by
      refine ⟨c1 + c2 * ((((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) -
        (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ)), ?_⟩
      simp only at hc1
      linear_combination e2' - e1' + hc1 + ((((r₀ + (t.val + 1)) / (n + 1) : ℕ) : ℤ) -
        (((r₀ + (t'.val + 1)) / (n + 1) : ℕ) : ℤ)) * hc2
    have h0 := Int.eq_zero_of_abs_lt_dvd hdiff (by rw [abs_lt]; constructor <;> omega)
    apply Fin.ext
    omega
  have h4 : ∀ t : Fin CD.Kk, ∃ t' : Fin CD.Kk, (s ≤ t'.val + 1 ∧ t'.val + 1 ≤ e) ∧
      M.famCycle A (o t') = M.famCycle A (o t) := by
    obtain ⟨g, hg⟩ : ∃ g : ℕ → Finset D, ∀ x (hx : x < CD.Kk), g x = M.famCycle A (o ⟨x, hx⟩) :=
      ⟨fun x => if hx : x < CD.Kk then M.famCycle A (o ⟨x, hx⟩) else ∅,
        fun x hx => by simp [hx]⟩
    have hsub : (Finset.Ico (s - 1) e).image g ⊆ M.famCycles A := by
      intro C hC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
      rw [Finset.mem_Ico] at hx
      rw [hg x (by omega)]
      exact IsFamily.mem_famCycles_iff.2 ⟨_, hoA _, rfl⟩
    have hinj : Set.InjOn g (Finset.Ico (s - 1) e : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
      have hxK : x < CD.Kk := by omega
      have hyK : y < CD.Kk := by omega
      rw [hg x hxK, hg y hyK] at hxy
      have := h3 ⟨x, hxK⟩ ⟨y, hyK⟩ (by show s ≤ x + 1; omega) (by show x + 1 ≤ e; omega)
        (by show s ≤ y + 1; omega) (by show y + 1 ≤ e; omega) hxy
      exact congrArg Fin.val this
    have hcard : ((Finset.Ico (s - 1) e).image g).card = k := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
      omega
    have heq : (Finset.Ico (s - 1) e).image g = M.famCycles A :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hk])
    intro t
    have hC : M.famCycle A (o t) ∈ (Finset.Ico (s - 1) e).image g := by
      rw [heq]
      exact IsFamily.mem_famCycles_iff.2 ⟨_, hoA t, rfl⟩
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.1 hC
    rw [Finset.mem_Ico] at hx
    have hxK : x < CD.Kk := by omega
    refine ⟨⟨x, hxK⟩, ⟨by show s ≤ x + 1; omega, by show x + 1 ≤ e; omega⟩, ?_⟩
    rw [← hg x hxK]
    exact hgx
  have h5 : ∀ t t' : Fin CD.Kk, M.famCycle A (o t') = M.famCycle A (o t) →
      ∃ a : ℕ, tn^[a] t = t' := by
    intro t t' hcc
    have hmem : o t' ∈ M.famCycle A (o t) := by
      rw [← hcc]
      exact IsFamily.self_mem_famCycle (hoA t')
    obtain ⟨-, m, hm⟩ := IsFamily.mem_famCycle.1 hmem
    have hclaim : ∀ m, ∃ a r, r ≤ R (tn^[a] t) ∧
        (M.famNext A)^[m] (o t) = (M.famNext A)^[r] (o (tn^[a] t)) := by
      intro m
      induction m with
      | zero => exact ⟨0, 0, Nat.zero_le _, rfl⟩
      | succ m ih =>
        obtain ⟨a, r, hr, h⟩ := ih
        rcases Nat.lt_or_ge r (R (tn^[a] t)) with hlt | hge
        · refine ⟨a, r + 1, hlt, ?_⟩
          rw [Function.iterate_succ_apply' (M.famNext A) m, h,
            Function.iterate_succ_apply' (M.famNext A) r]
        · have hrR : r = R (tn^[a] t) := by omega
          refine ⟨a + 1, 0, Nat.zero_le _, ?_⟩
          rw [Function.iterate_succ_apply' (M.famNext A) m, h, hrR, hnext,
            Function.iterate_zero_apply, Function.iterate_succ_apply' tn]
    obtain ⟨a, r, hr, h⟩ := hclaim m
    rw [hm] at h
    refine ⟨a, ?_⟩
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      exact (hoinj _ _ h).symm
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      exfalso
      have hv : M.vert (o t') = M.head ((M.famNext A)^[r'] (o (tn^[a] t))) := by
        rw [h, Function.iterate_succ_apply', hA.vert_famNext (hfr _ r')]
      exact hRmin (tn^[a] t) r' (by omega) ((CA.split_iff_of_vert_eq hv).1 (hos t'))
  have h6 : ∀ x : Fin (CD.m' + 1), ∃ t, M.vert (CD.c (-x)) = M.vert (CD.c (-(pF t))) := by
    intro x
    obtain ⟨j, hj, d1, -, hd1, hd1v⟩ := CD.fc_exists_hi hτ hA hSN hpos (CD.term_split (-x))
    refine ⟨⟨j, hj⟩, ?_⟩
    have hj' : pF ⟨j, hj⟩ = j := Fin.ext (hpF _)
    rw [hj', ← hd1v]
    exact CA.vert_eq_of_disc_vert_eq hd1
  exact foldConn_of_tau hs hse heK CD.hn (CD.foldPairing s e hs hse heK) (fun j => rfl)
    (fun x => M.vert (CD.c (-x))) pF qF hpF hqF tn (fun t => M.famCycle A (o t))
    h1 h2 h3 h4 h5 h6
end CylDisc
end GNW.CMap
end

-- === MOD 165: GNW.TorusSpanCyc ===
section
namespace GNW
open SimpleGraph CMap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem isHamiltonian_of_spanning_cyc (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    (hspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v)
    (h1 : (ρ.toCMap.famCycles A).card = 1) : G.IsHamiltonian := by
  classical
  set M := ρ.toCMap with hMdef
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  have hout : ∀ u : V, ∃ d ∈ A, d.fst = u := by
    intro u
    obtain ⟨w, huw⟩ := hconnG.exists_adj_of_two_le_card hcard u
    obtain ⟨d, hd, hdv⟩ := hspan (M.vert (⟨(u, w), huw⟩ : G.Dart))
    exact ⟨d, hd, (ρ.vert_eq_vert_iff d _).1 hdv⟩
  have hin : ∀ u : V, ∃ d ∈ A, d.snd = u := by
    intro u
    obtain ⟨d, hd, hdu⟩ := hout u
    obtain ⟨e, he, heu⟩ := (hA.exists_head_iff (M.vert d)).2 ⟨d, hd, rfl⟩
    exact ⟨e, he, by rw [← hdu]; exact (ρ.head_eq_vert_iff e d).1 heu⟩
  have out_uniq : ∀ d ∈ A, ∀ d' ∈ A, d.fst = d'.fst → d = d' := fun d hd d' hd' h =>
    hA.out_unique hd hd' ((ρ.vert_eq_vert_iff d d').2 h)
  have in_uniq : ∀ d ∈ A, ∀ d' ∈ A, d.snd = d'.snd → d = d' := by
    intro d hd d' hd' h
    apply hA.in_unique hd hd'
    obtain ⟨e, -, he⟩ := hout d.snd
    have h2 : M.head d = M.vert e := (ρ.head_eq_vert_iff d e).2 he.symm
    have h3 : M.head d' = M.vert e := (ρ.head_eq_vert_iff d' e).2 (h.symm.trans he.symm)
    rw [h2, h3]
  let R : V → V → Prop := fun u v => ∃ d ∈ A, d.fst = u ∧ d.snd = v
  let H : SimpleGraph V := SimpleGraph.fromRel R
  have hHG : H ≤ G := by
    intro u v huv
    rcases huv with ⟨-, ⟨d, -, rfl, rfl⟩ | ⟨d, -, rfl, rfl⟩⟩
    · exact d.adj
    · exact d.adj.symm
  have hnbr : ∀ u, (H.neighborSet u).ncard = 2 := by
    intro u
    obtain ⟨d, hd, hdu⟩ := hout u
    obtain ⟨e, he, heu⟩ := hin u
    have hne : d.snd ≠ e.fst := by
      intro h
      have : e = d.symm := by
        ext
        · simp [h]
        · simp [heu, hdu]
      apply hA.α_not_mem d hd
      have : M.α d = e := by rw [this]; rfl
      rw [this]; exact he
    have hset : H.neighborSet u = {d.snd, e.fst} := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, H, SimpleGraph.fromRel_adj, R, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, ⟨d', hd', hfst, hsnd⟩ | ⟨d', hd', hfst, hsnd⟩⟩
        · left; rw [← hsnd, out_uniq d' hd' d hd (hfst.trans hdu.symm)]
        · right; rw [← hfst, in_uniq d' hd' e he (hsnd.trans heu.symm)]
      · rintro (rfl | rfl)
        · refine ⟨?_, Or.inl ⟨d, hd, hdu, rfl⟩⟩
          rw [← hdu]; exact d.adj.ne
        · refine ⟨?_, Or.inr ⟨e, he, rfl, heu⟩⟩
          rw [← heu]; exact e.adj.ne.symm
    rw [hset, Set.ncard_pair hne]
  have hstep : ∀ d ∈ A, H.Reachable d.fst (M.famNext A d).fst ∧ M.famNext A d ∈ A := by
    intro d hd
    have hex : ∃ e ∈ A, M.vert e = M.head d := by
      obtain ⟨e, he, h⟩ := (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩
      exact ⟨e, he, h⟩
    have hspec : M.famNext A d ∈ A ∧ M.vert (M.famNext A d) = M.head d := by
      unfold CMap.famNext
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    refine ⟨?_, hspec.1⟩
    have hfst : (M.famNext A d).fst = d.snd := ((ρ.head_eq_vert_iff d _).1 hspec.2.symm).symm
    rw [hfst]
    exact SimpleGraph.Adj.reachable ⟨d.adj.ne, Or.inl ⟨d, hd, rfl, rfl⟩⟩
  have hiter : ∀ d ∈ A, ∀ k : ℕ, H.Reachable d.fst ((M.famNext A)^[k] d).fst ∧
      (M.famNext A)^[k] d ∈ A := by
    intro d hd k
    induction k with
    | zero => exact ⟨SimpleGraph.Reachable.refl _, hd⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1', h2'⟩ := hstep _ ih.2
      exact ⟨ih.1.trans h1', h2'⟩
  have hconn : H.Connected := by
    have : Nonempty V := hconnG.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨du, hdu, rfl⟩ := hout u
    obtain ⟨dv, hdv, rfl⟩ := hout v
    have hcu : M.famCycle A du ∈ M.famCycles A := Finset.mem_image_of_mem _ hdu
    have hcv : M.famCycle A dv ∈ M.famCycles A := Finset.mem_image_of_mem _ hdv
    have heq : M.famCycle A dv = M.famCycle A du :=
      Finset.card_le_one.1 h1.le _ hcv _ hcu
    have hmem : dv ∈ M.famCycle A du := by
      rw [← heq]; unfold CMap.famCycle; simp only [Finset.mem_filter]
      exact ⟨hdv, 0, rfl⟩
    unfold CMap.famCycle at hmem
    simp only [Finset.mem_filter] at hmem
    obtain ⟨-, k, hk⟩ := hmem
    have := (hiter du hdu k).1
    rw [hk] at this
    exact this
  exact isHamiltonian_of_twoRegular G H hHG hnbr hconn
end GNW
end

-- === MOD 166: GNW.TorusMirror ===
section
open Equiv Function
namespace GNW
namespace TorusMirrorAux
lemma perm_apply_inv {X : Type*} (f : Perm X) (x : X) : f (f⁻¹ x) = x := f.apply_symm_apply x
lemma perm_inv_apply {X : Type*} (f : Perm X) (x : X) : f⁻¹ (f x) = x := f.symm_apply_apply x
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
      rw [← hv (π⁻¹ y), perm_apply_inv]
    rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, hinv]
    exact ih
lemma choose_congr {X : Sort*} {P Q : X → Prop} (hPQ : P = Q) (h1 : ∃ x, P x) (h2 : ∃ x, Q x) :
    Classical.choose h1 = Classical.choose h2 := by
  subst hPQ
  rfl
@[simp] lemma lmirror_mirror (x : ℤ × ℤ) : Lattice.mirror (Lattice.mirror x) = x := by
  simp [Lattice.mirror_apply]
lemma det_lmirror (x y : ℤ × ℤ) : det (Lattice.mirror x) (Lattice.mirror y) = -det x y := by
  simp only [det, Lattice.mirror_apply]; ring
lemma lmirror_ne_zero {x : ℤ × ℤ} (hx : x ≠ 0) : Lattice.mirror x ≠ 0 := by
  intro h
  apply hx
  rw [← lmirror_mirror x, h, map_zero]
lemma α_inv_apply {D : Type*} (M : CMap D) (d : D) : M.α⁻¹ d = M.α d := M.α_symm_apply d
end TorusMirrorAux
open TorusMirrorAux
namespace CMap
variable {D : Type*} (M : CMap D)
public def reverse : CMap D where
  σ := M.σ⁻¹
  α := M.α
  α_α := M.α_α
  α_ne := M.α_ne
@[simp] lemma reverse_σ : M.reverse.σ = M.σ⁻¹ := rfl
@[simp] lemma reverse_α : M.reverse.α = M.α := rfl
lemma reverse_reverse : M.reverse.reverse = M := by
  cases M
  simp [reverse]
lemma reverse_φ : M.reverse.φ = M.α * M.φ⁻¹ * M.α⁻¹ := by
  ext d
  simp only [reverse_σ, reverse_α, Perm.mul_apply, φ, mul_inv_rev, α_inv_apply, α_α']
public def vertEquiv : M.Vertex ≃ M.reverse.Vertex :=
  Quotient.congr (Equiv.refl D) fun a b => by
    show M.σ.SameCycle a b ↔ M.σ⁻¹.SameCycle a b
    exact Perm.sameCycle_inv.symm
@[simp] lemma vertEquiv_vert (d : D) : M.vertEquiv (M.vert d) = M.reverse.vert d := rfl
lemma reverse_vert (d : D) : M.reverse.vert d = M.vertEquiv (M.vert d) := rfl
lemma reverse_head (d : D) : M.reverse.head d = M.vertEquiv (M.head d) := rfl
lemma reverse_vert_eq_iff (d e : D) :
    M.reverse.vert d = M.reverse.vert e ↔ M.vert d = M.vert e := by
  rw [reverse_vert, reverse_vert, Equiv.apply_eq_iff_eq]
lemma reverse_vert_eq_iff' (d : D) (v : M.reverse.Vertex) :
    M.reverse.vert d = v ↔ M.vert d = M.vertEquiv.symm v := by
  rw [reverse_vert]
  exact M.vertEquiv.eq_symm_apply.symm
lemma reverse_head_eq_iff' (d : D) (v : M.reverse.Vertex) :
    M.reverse.head d = v ↔ M.head d = M.vertEquiv.symm v :=
  M.reverse_vert_eq_iff' (M.α d) v
public def faceEquiv : M.reverse.Face ≃ M.Face :=
  Quotient.congr M.α fun a b => by
    show M.reverse.φ.SameCycle a b ↔ M.φ.SameCycle (M.α a) (M.α b)
    rw [reverse_φ, Perm.sameCycle_conj, Perm.sameCycle_inv, α_inv_apply, α_inv_apply]
@[simp] lemma faceEquiv_face (c : D) : M.faceEquiv (M.reverse.face c) = M.face (M.α c) := rfl
lemma faceEquiv_face' (c : D) : M.faceEquiv (M.reverse.face c) = M.cornerFace c :=
  (M.cornerFace_eq c).symm
lemma faceEquiv_cornerFace (c : D) :
    M.faceEquiv (M.reverse.cornerFace c) = M.cornerFace (M.σ⁻¹ c) :=
  M.faceEquiv_face' (M.σ⁻¹ c)
lemma faceEquiv_cornerFace_σ (c : D) :
    M.faceEquiv (M.reverse.cornerFace (M.σ c)) = M.cornerFace c := by
  rw [faceEquiv_cornerFace, perm_inv_apply]
lemma reverse_numV : M.reverse.numV = M.numV := Nat.card_congr M.vertEquiv.symm
lemma reverse_numE : M.reverse.numE = M.numE := rfl
lemma reverse_numF : M.reverse.numF = M.numF := Nat.card_congr M.faceEquiv
lemma reverse_euler : M.reverse.euler = M.euler := by
  unfold euler
  rw [reverse_numV, reverse_numE, reverse_numF]
variable {M} in
lemma Connected.reverse [Finite D] (h : M.Connected) : M.reverse.Connected := by
  have hstep : ∀ x : D, Relation.ReflTransGen
      (fun x y => y = M.reverse.σ x ∨ y = M.reverse.α x) x (M.σ x) := by
    intro x
    have hs : (M.σ⁻¹).SameCycle x (M.σ x) :=
      Perm.sameCycle_inv.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail (Or.inl ?_)
      rw [pow_succ', Perm.mul_apply]
      rfl
  unfold Connected at h ⊢
  intro d e
  induction h d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact ih.trans (hstep _)
    · exact ih.tail (Or.inr rfl)
lemma reverse_connected_iff [Finite D] : M.reverse.Connected ↔ M.Connected := by
  constructor
  · intro h
    have := h.reverse
    rwa [reverse_reverse] at this
  · exact Connected.reverse
lemma reverse_isTorus_iff [Finite D] : M.reverse.IsTorus ↔ M.IsTorus := by
  unfold IsTorus
  rw [reverse_connected_iff, reverse_euler]
section Finite
variable {M} [Fintype D] [DecidableEq D]
lemma reverse_filter_vert (A : Finset D) (v : M.reverse.Vertex) :
    (A.filter fun d => M.reverse.vert d = v) = A.filter fun d => M.vert d = M.vertEquiv.symm v :=
  Finset.filter_congr fun d _ => M.reverse_vert_eq_iff' d v
lemma reverse_filter_head (A : Finset D) (v : M.reverse.Vertex) :
    (A.filter fun d => M.reverse.head d = v) = A.filter fun d => M.head d = M.vertEquiv.symm v :=
  Finset.filter_congr fun d _ => M.reverse_head_eq_iff' d v
lemma reverse_isFamily_iff (A : Finset D) : M.reverse.IsFamily A ↔ M.IsFamily A := by
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, h.α_not_mem⟩
    · have := h.out_le (M.vertEquiv v)
      rwa [reverse_filter_vert, Equiv.symm_apply_apply] at this
    · have := h.in_eq_out (M.vertEquiv v)
      rwa [reverse_filter_vert, reverse_filter_head, Equiv.symm_apply_apply] at this
  · intro h
    refine ⟨fun v => ?_, fun v => ?_, h.α_not_mem⟩
    · rw [reverse_filter_vert]
      exact h.out_le _
    · rw [reverse_filter_vert, reverse_filter_head]
      exact h.in_eq_out _
lemma reverse_balanced_iff (C : Finset D) : M.reverse.Balanced C ↔ M.Balanced C := by
  constructor
  · intro h v
    have := h (M.vertEquiv v)
    rwa [reverse_filter_vert, reverse_filter_head, Equiv.symm_apply_apply] at this
  · intro h v
    rw [reverse_filter_vert, reverse_filter_head]
    exact h _
@[simp] lemma reverse_flow (C : Finset D) : M.reverse.flow C = M.flow C := rfl
@[simp] lemma reverse_flowN (n : D → ℤ) : M.reverse.flowN n = M.flowN n := rfl
lemma reverse_famNext (A : Finset D) : M.reverse.famNext A = M.famNext A := by
  funext d
  have hiff : (∃ e ∈ A, M.reverse.vert e = M.reverse.head d) ↔ (∃ e ∈ A, M.vert e = M.head d) :=
    exists_congr fun e => and_congr_right' (M.reverse_vert_eq_iff e (M.α d))
  unfold famNext
  by_cases h : ∃ e ∈ A, M.vert e = M.head d
  · rw [dif_pos (hiff.2 h), dif_pos h]
    refine choose_congr ?_ _ _
    funext e
    exact propext (and_congr_right' (M.reverse_vert_eq_iff e (M.α d)))
  · rw [dif_neg (mt hiff.1 h), dif_neg h]
lemma reverse_famCycle (A : Finset D) : M.reverse.famCycle A = M.famCycle A := by
  funext d
  unfold famCycle
  rw [reverse_famNext]
lemma reverse_famCycles (A : Finset D) : M.reverse.famCycles A = M.famCycles A := by
  unfold famCycles
  rw [reverse_famCycle]
lemma reverse_isCyc_iff (C : Finset D) : M.reverse.IsCyc C ↔ M.IsCyc C := by
  unfold IsCyc
  rw [reverse_isFamily_iff, reverse_famCycles]
namespace VFCurve
variable {n : ℕ}
public def reverse (S : M.VFCurve n) : M.reverse.VFCurve n where
  inC i := M.σ (S.inC i)
  outC i := M.σ (S.outC i)
  same_vertex i := by
    show (M.σ⁻¹).SameCycle (M.σ (S.inC i)) (M.σ (S.outC i))
    rw [Perm.sameCycle_inv, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
    exact S.same_vertex i
  ne i h := S.ne i (M.σ.injective h)
  same_face i := by
    show M.reverse.cornerFace (M.σ (S.outC i)) = M.reverse.cornerFace (M.σ (S.inC (i + 1)))
    apply M.faceEquiv.injective
    rw [faceEquiv_cornerFace_σ, faceEquiv_cornerFace_σ]
    exact S.same_face i
@[simp] lemma reverse_inC (S : M.VFCurve n) (i : Fin (n + 1)) : S.reverse.inC i = M.σ (S.inC i) :=
  rfl
@[simp] lemma reverse_outC (S : M.VFCurve n) (i : Fin (n + 1)) :
    S.reverse.outC i = M.σ (S.outC i) := rfl
public def ofReverse (S : M.reverse.VFCurve n) : M.VFCurve n where
  inC i := M.σ⁻¹ (S.inC i)
  outC i := M.σ⁻¹ (S.outC i)
  same_vertex i := by
    show M.σ.SameCycle (M.σ⁻¹ (S.inC i)) (M.σ⁻¹ (S.outC i))
    rw [← Perm.sameCycle_inv, Perm.sameCycle_apply_left, Perm.sameCycle_apply_right]
    exact S.same_vertex i
  ne i h := S.ne i ((M.σ⁻¹).injective h)
  same_face i := by
    show M.cornerFace (M.σ⁻¹ (S.outC i)) = M.cornerFace (M.σ⁻¹ (S.inC (i + 1)))
    rw [← faceEquiv_cornerFace, ← faceEquiv_cornerFace, S.same_face i]
lemma reverse_ofReverse (S : M.reverse.VFCurve n) : (ofReverse S).reverse = S := by
  cases S
  simp only [reverse, ofReverse, perm_apply_inv]
lemma ofReverse_reverse (S : M.VFCurve n) : ofReverse S.reverse = S := by
  cases S
  simp only [reverse, ofReverse, perm_inv_apply]
lemma exists_reverse (S : M.reverse.VFCurve n) : ∃ S₀ : M.VFCurve n, S₀.reverse = S :=
  ⟨ofReverse S, reverse_ofReverse S⟩
lemma reverse_injective : Injective (reverse : M.VFCurve n → M.reverse.VFCurve n) := by
  intro S S' h
  rw [← ofReverse_reverse S, h, ofReverse_reverse]
lemma reverse_vertex (S : M.VFCurve n) (i : Fin (n + 1)) :
    S.reverse.vertex i = M.vertEquiv (S.vertex i) := by
  show M.reverse.vert (M.σ (S.inC i)) = M.reverse.vert (S.inC i)
  rw [reverse_vert_eq_iff, vert_σ]
lemma faceEquiv_reverse_face (S : M.VFCurve n) (i : Fin (n + 1)) :
    M.faceEquiv (S.reverse.face i) = S.face i :=
  M.faceEquiv_cornerFace_σ (S.outC i)
lemma reverse_isSimple_iff (S : M.VFCurve n) : S.reverse.IsSimple ↔ S.IsSimple := by
  have hv : S.reverse.vertex = M.vertEquiv ∘ S.vertex := funext S.reverse_vertex
  have hf : S.reverse.face = M.faceEquiv.symm ∘ S.face := funext fun i =>
    M.faceEquiv.eq_symm_apply.2 (S.faceEquiv_reverse_face i)
  unfold IsSimple
  rw [hv, hf, Equiv.comp_injective, Equiv.comp_injective]
lemma reverse_crossing (S : M.VFCurve n) {C : Finset D} (hC : M.Balanced C) :
    S.reverse.crossing C = -S.crossing C := by
  have hm : M.BalancedN (ind C) := (M.balanced_iff_balancedN C).1 hC
  obtain ⟨Q, hQ⟩ := M.exists_sigmaPotential hm
  obtain ⟨Q', hQ'def⟩ : ∃ Q' : D → ℤ, ∀ e, Q' e = -Q e + M.flowN (ind C) e :=
    ⟨_, fun _ => rfl⟩
  have hQ' : ∀ c, Q' (M.reverse.σ c) = Q' c + M.flowN (ind C) (M.reverse.σ c) := by
    intro c
    have := hQ (M.σ⁻¹ c)
    rw [perm_apply_inv] at this
    rw [hQ'def, hQ'def, reverse_σ]
    linarith
  rw [S.reverse.crossing_eq_crossingN C, S.crossing_eq_crossingN C, reverse_flow, M.flow_eq_flowN,
    S.reverse.crossingN_eq_radSum hQ', S.crossingN_eq_radSum hQ]
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reverse_outC, reverse_inC, hQ'def, hQ'def, hQ, hQ]
  ring
end VFCurve
namespace TorusCoords
variable (τ : M.TorusCoords)
public def mirror : M.reverse.TorusCoords where
  ω d := Lattice.mirror (τ.ω d)
  ω_α d := by
    show Lattice.mirror (τ.ω (M.α d)) = -Lattice.mirror (τ.ω d)
    rw [τ.ω_α, map_neg]
  ω_face F := by
    show ∑ d ∈ Finset.univ.filter (fun d => M.reverse.face d = F), Lattice.mirror (τ.ω d) = 0
    have h1 : (Finset.univ.filter fun d => M.reverse.face d = F) =
        Finset.univ.filter fun d => M.face (M.α d) = M.faceEquiv F := by
      apply Finset.filter_congr
      intro d _
      rw [← faceEquiv_face, Equiv.apply_eq_iff_eq]
    have h2 : ∑ d ∈ Finset.univ.filter (fun d => M.face (M.α d) = M.faceEquiv F), τ.ω d =
        -∑ e ∈ Finset.univ.filter (fun e => M.face e = M.faceEquiv F), τ.ω e := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_nbij' (fun d => M.α d) (fun e => M.α e)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact hd
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, α_α'] at he ⊢
        exact he
      · intro d _
        exact M.α_α' d
      · intro e _
        exact M.α_α' e
      · intro d _
        simp [τ.ω_α]
    rw [h1, ← map_sum, h2, τ.ω_face, neg_zero, map_zero]
@[simp] lemma mirror_ω (d : D) : τ.mirror.ω d = Lattice.mirror (τ.ω d) := rfl
lemma mirror_cls (C : Finset D) : τ.mirror.cls C = Lattice.mirror (τ.cls C) := by
  unfold cls
  rw [map_sum]
  rfl
lemma mirror_pairN (m : D → ℤ) : τ.mirror.pairN m = Lattice.mirror (τ.pairN m) := by
  unfold pairN
  rw [map_sum]
  simp only [mirror_ω, map_zsmul]
lemma mirror_curveCls {n : ℕ} (S : M.VFCurve n) :
    τ.mirror.curveCls S.reverse = Lattice.mirror (τ.curveCls S) := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨G', hG'def⟩ : ∃ G' : D → ℤ × ℤ, ∀ e, G' e = Lattice.mirror (G (M.σ e)) :=
    ⟨_, fun _ => rfl⟩
  have hG' : ∀ d, G' (M.reverse.φ d) = G' d + τ.mirror.ω d := by
    intro d
    have h1 := hG (M.α d)
    rw [φ_apply, α_α', τ.ω_α] at h1
    rw [hG'def, hG'def, φ_apply, reverse_σ, reverse_α, perm_apply_inv, mirror_ω, ← map_add,
      h1]
    congr 1
    abel
  rw [τ.mirror.curveCls_eq_radSum S.reverse hG', τ.curveCls_eq_radSum S hG]
  unfold VFCurve.radSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [VFCurve.reverse_outC, VFCurve.reverse_inC, reverse_σ, perm_inv_apply, hG'def,
    map_sub, map_neg]
lemma cover_cornerFace_mirror (d : D) (z : ℤ × ℤ) :
    τ.cover.cornerFace (M.reverse.φ d, Lattice.mirror (z + τ.mirror.ω d)) =
      τ.cover.cornerFace (d, Lattice.mirror z) := by
  unfold cornerFace
  simp only [cover_σ_apply, φ_apply, reverse_σ, reverse_α, perm_apply_inv, map_add, mirror_ω,
    lmirror_mirror]
  rw [← τ.cover.face_φ (M.α d, Lattice.mirror z + τ.ω d)]
  congr 1
  simp [τ.ω_α]
variable {τ}
theorem IsGood.mirror (hτ : τ.IsGood) : τ.mirror.IsGood := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S' C hC
    obtain ⟨S, rfl⟩ := VFCurve.exists_reverse S'
    have hC' : M.Balanced C := (reverse_balanced_iff C).1 hC
    rw [S.reverse_crossing hC', hτ.1 n S C hC', mirror_cls, mirror_curveCls, det_lmirror]
  · intro Y hY
    obtain ⟨n, S, hS⟩ := hτ.2.1 (Lattice.mirror Y) (lmirror_ne_zero hY)
    exact ⟨n, S.reverse, by rw [mirror_curveCls, hS, lmirror_mirror]⟩
  · intro C hC
    have hC' : M.Balanced C := (reverse_balanced_iff C).1 hC
    obtain ⟨h, h1, h2⟩ := hτ.2.2 C hC'
    obtain ⟨v, hvdef⟩ : ∃ v : D × ℤ × ℤ → ℤ,
        ∀ q, v q = -h (τ.cover.cornerFace (q.1, Lattice.mirror q.2)) := ⟨_, fun _ => rfl⟩
    have hv : ∀ q, v (τ.mirror.cover.φ q) = v q := by
      rintro ⟨d, z⟩
      simp only [hvdef, cover_φ_apply]
      rw [τ.cover_cornerFace_mirror d z]
    let h' : τ.mirror.cover.Face → ℤ :=
      Quotient.lift v (fun q q' hqq => sameCycle_const hv hqq)
    refine ⟨h', ?_, ?_⟩
    · rintro ⟨c, z⟩
      show v (τ.mirror.cover.σ (M.reverse.σ c, z)) =
        v (τ.mirror.cover.σ (c, z)) + M.reverse.flow C (M.reverse.σ c)
      simp only [hvdef, cover_σ_apply, reverse_flow, reverse_σ]
      have := h1 (M.σ⁻¹ (M.σ⁻¹ c), Lattice.mirror z)
      simp only [perm_apply_inv] at this
      linarith
    · intro F w
      induction F using Quotient.inductionOn with
      | h q =>
        rcases q with ⟨d, z⟩
        show v (shift w (d, z)) = v (d, z) + det (τ.mirror.cls C) w
        simp only [hvdef, shift_apply, mirror_cls, map_add]
        have := h2 (τ.cover.cornerFace (d, Lattice.mirror z)) (Lattice.mirror w)
        have e : τ.shiftFace (Lattice.mirror w) (τ.cover.cornerFace (d, Lattice.mirror z)) =
            τ.cover.cornerFace (d, Lattice.mirror z + Lattice.mirror w) := rfl
        rw [e] at this
        rw [this]
        simp only [det, Lattice.mirror_apply]
        ring
variable (τ)
lemma mirror_isParFamily_iff (A : Finset D) : τ.mirror.IsParFamily A ↔ τ.IsParFamily A := by
  unfold IsParFamily
  rw [reverse_isFamily_iff, reverse_famCycles]
  simp only [mirror_cls, EmbeddingLike.apply_eq_iff_eq]
lemma famW_mirror : famW τ.mirror = (famW τ).image Lattice.mirror := by
  ext X
  simp only [famW, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mirror_isParFamily_iff, mirror_cls]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨A, hA, rfl⟩
lemma sMax_famW_mirror (Δ : ℤ × ℤ) :
    Lattice.sMax (famW τ.mirror) (Lattice.mirror (-Δ)) = Lattice.sMax (famW τ) Δ := by
  rw [famW_mirror, Lattice.sMax_mirror]
end TorusCoords
end Finite
end CMap
end GNW
namespace SimpleGraph.RotationSystem
open GNW GNW.TorusMirrorAux
variable {V : Type*} {G : SimpleGraph V} (ρ : G.RotationSystem)
public def reverse : G.RotationSystem where
  σ := ρ.σ⁻¹
  fst_σ d := by
    have := ρ.fst_σ (ρ.σ⁻¹ d)
    rw [perm_apply_inv] at this
    exact this.symm
  sameCycle d e h := Perm.sameCycle_inv.2 (ρ.sameCycle d e h)
lemma reverse_toCMap : ρ.reverse.toCMap = ρ.toCMap.reverse := rfl
lemma reverse_numFaces : ρ.reverse.numFaces = ρ.numFaces := by
  unfold numFaces
  rw [reverse_toCMap, GNW.CMap.reverse_numF]
lemma reverse_euler : ρ.reverse.euler = ρ.euler := by
  unfold euler
  rw [reverse_numFaces]
end SimpleGraph.RotationSystem
end

-- === MOD 167: GNW.TorusFold ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
set_option maxHeartbeats 800000 in
theorem fold_core (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (CA : CylArc S) (hpos : CA.APos A) (CD : CylDisc CA) (hZ : S.cut.IsSphere)
    {s e : ℕ} (hs : 1 ≤ s) (hse : s < e) (heK : e ≤ CD.Kk) (hek : e + 1 = s + k)
    (hs0 : CD.Kk < n + 1 + s) (heN : e ≤ n + 1)
    (hdist : ∀ (i j : ℕ) (hi : i - 1 < (CD.K ρ.toCMap_isSimple hZ).n)
      (hj : 2 * CD.Kk + CD.e1 - 1 - j < (CD.K ρ.toCMap_isSimple hZ).n), s ≤ i → i ≤ j → j < e →
      (j : ℤ) - i + 2 ≤ (CD.K ρ.toCMap_isSimple hZ).faceDist ((CD.K ρ.toCMap_isSimple hZ).gap ⟨i - 1, hi⟩)
        ((CD.K ρ.toCMap_isSimple hZ).gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)) :
    G.IsHamiltonian := by
  classical
  have hMs := ρ.toCMap_isSimple
  set K := CD.K hMs hZ with hKdef
  have hn : K.n = 2 * CD.Kk + CD.e1 + CD.e2 := CD.hn
  obtain ⟨f, c0, hfL, -, hfgap, hFf, hFlink⟩ := CD.exists_heightA hMs hZ hτ hA hcyc hSA hpos
  set P' := CD.foldPairing s e hs hse heK with hP'def
  obtain ⟨F'', hF'', hT''⟩ := K.exists_fold_tutte CD.he1 CD.he2 hs hse heK hn CD.pairing P'
    (fun j => rfl) (fun j => rfl) (CD.AK A) hFlink f hfL c0 hfgap hFf hdist
  have hfix : ∀ j, P'.π j = j ↔ CD.pairing.π j = j := by
    intro j
    have hj := j.isLt
    have h1 := CD.hn
    have h2 := CD.he1
    have h3 := CD.he2
    simp only [hP'def, CylDisc.foldPairing, CylDisc.pairing, Fin.ext_iff]
    unfold stripFoldNat stripNat
    split_ifs <;> omega
  have hspan := CD.spans' h4 hnp ρ hZ P' hfix F'' hF'' hT''
  exact CD.isHamiltonian_of_spanning h4 ρ hZ P' hfix F'' hF'' hspan
    (CD.fold_conn_core hT hMs hZ hτ hS hA hcyc hk hSA hpos hFlink hs hse heK hek hs0 heN)
theorem fold_hamiltonian_pos (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : 2 ≤ d)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  classical
  have hMs := ρ.toCMap_isSimple
  obtain ⟨CA, hpos, hCA⟩ := exists_cylArc_short hT hτ hA S hS hSA S' hS' hS'A hδ
  have ha0 : (CA.a0 : ℤ) ≤ n + 1 - k := hshort _ (by positivity) hCA
  have hak : CA.a0 + k ≤ n + 1 := by omega
  have hZ : S.cut.IsSphere := cut_isSphere_of_tight hT hτ hA hS hSA
  obtain ⟨CD⟩ := CA.exists_cylDisc hS
  have hKk := CD.Kk_eq hS
  set K := CD.K hMs hZ with hKdef
  obtain ⟨f, c0, -, hfstep, hfgap, -, -⟩ := CD.exists_heightA hMs hZ hτ hA hcyc hSA hpos
  obtain ⟨φ, hφL, hφgap⟩ :=
    CD.heightB_core hMs hZ hτ hS hA hB hSA hSB hd (by omega) hpos f c0 hfstep hfgap
  have hdist : ∀ (i j : ℕ) (hi : i - 1 < K.n) (hj : 2 * CD.Kk + CD.e1 - 1 - j < K.n),
      CA.a0 + 1 ≤ i → i ≤ j → j < CA.a0 + k →
      (j : ℤ) - i + 2 ≤ K.faceDist (K.gap ⟨i - 1, hi⟩) (K.gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩) := by
    intro i j hi hj h1 h2 h3
    have e := hφgap i j hi hj (by omega) (by omega) (by omega) (by omega)
    have hle := hφL.abs_sub_le_faceDist (K.gap ⟨i - 1, hi⟩)
      (K.gap ⟨2 * CD.Kk + CD.e1 - 1 - j, hj⟩)
    rw [e] at hle
    have : (j : ℤ) - i + d ≤ |(i : ℤ) - j - d| := by
      rw [abs_sub_comm]; exact le_trans (le_of_eq (by ring)) (le_abs_self _)
    linarith
  exact fold_core h4 hnp ρ hT hτ hA hcyc hk S hS hSA CA hpos CD hZ (s := CA.a0 + 1)
    (e := CA.a0 + k) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hdist
theorem fold_hamiltonian_one (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    (hk : (ρ.toCMap.famCycles A).card = 1)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0) :
    G.IsHamiltonian := by
  obtain ⟨A', hA', hspan, -, hcard, -⟩ :=
    exists_spanning_family h4 hnp ρ hT hτ hA ha.ne_zero hcyc S hS hSA S' hS' hS'A hδ
  exact isHamiltonian_of_spanning_cyc h4 ρ hA' hspan (hcard.trans hk)
theorem fold_hamiltonian_neg (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hk2 : 2 ≤ k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : d ≤ -2)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  classical
  have hdm : ∀ x y : ℤ × ℤ, det (Lattice.mirror (-x)) (Lattice.mirror y) = det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show (-x1) * (-y2) - (-(-x2)) * y1 = x1 * y2 - x2 * y1
    ring
  have hmm : ∀ x y : ℤ × ℤ, det (Lattice.mirror x) (Lattice.mirror y) = -det x y := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    show x1 * (-y2) - (-x2) * y1 = -(x1 * y2 - x2 * y1)
    ring
  have hT' : ρ.reverse.toCMap.IsTorus := by
    rw [SimpleGraph.RotationSystem.reverse_toCMap]
    exact (CMap.reverse_isTorus_iff ρ.toCMap).2 hT
  have hA' : ρ.reverse.toCMap.IsFamily (A.image ρ.toCMap.α) :=
    (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 hA.reverse
  have hB' : ρ.reverse.toCMap.IsFamily (B.image ρ.toCMap.α) :=
    (CMap.reverse_isFamily_iff (M := ρ.toCMap) _).2 hB.reverse
  have hclsA : τ.mirror.cls (A.image ρ.toCMap.α) = Lattice.mirror (-τ.cls A) := by
    rw [τ.mirror_cls, cls_reverse hA]
  have hclsB : τ.mirror.cls (B.image ρ.toCMap.α) = Lattice.mirror (-τ.cls B) := by
    rw [τ.mirror_cls, cls_reverse hB]
  have hcS := τ.mirror_curveCls S
  have hcS' := τ.mirror_curveCls S'
  have hcyc' : ∀ C ∈ ρ.reverse.toCMap.famCycles (A.image ρ.toCMap.α),
      τ.mirror.cls C = Lattice.mirror (-a) := by
    intro C hC
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, hA.famCycles_reverse,
      Finset.mem_image] at hC
    obtain ⟨C0, hC0, rfl⟩ := hC
    rw [τ.mirror_cls, cls_reverse (hA.mem_famCycles hC0).1.isFamily, hcyc C0 hC0]
  have hk' : (ρ.reverse.toCMap.famCycles (A.image ρ.toCMap.α)).card = k := by
    rw [SimpleGraph.RotationSystem.reverse_toCMap, CMap.reverse_famCycles, hA.famCycles_reverse,
      Finset.card_image_of_injective _ (Finset.image_injective ρ.toCMap.α.injective), hk]
  have hSr : S.reverse.IsSimple := (CMap.VFCurve.reverse_isSimple_iff S).2 hS
  have hS'r : S'.reverse.IsSimple := (CMap.VFCurve.reverse_isSimple_iff S').2 hS'
  have hSA' : ((n + 1 : ℕ) : ℤ) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) := by
    rw [hclsA, hcS, hdm]; exact hSA
  have hSB' : det (τ.mirror.cls (B.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S.reverse) := by
    rw [hclsA, hclsB, hcS, hdm, hdm]; exact hSB
  have hd' : τ.mirror.cls (A.image ρ.toCMap.α) - τ.mirror.cls (B.image ρ.toCMap.α) =
      (-d) • τ.mirror.curveCls S.reverse := by
    rw [hclsA, hclsB, hcS, ← map_sub, ← map_zsmul]
    congr 1
    rw [neg_smul, ← hd]; abel
  have hS'A' : ((n' + 1 : ℕ) : ℤ) =
      det (τ.mirror.cls (A.image ρ.toCMap.α)) (τ.mirror.curveCls S'.reverse) := by
    rw [hclsA, hcS', hdm]; exact hS'A
  have hδ' : det (τ.mirror.curveCls S'.reverse) (τ.mirror.curveCls S.reverse) ≠ 0 := by
    rw [hcS', hcS, hmm]; exact neg_ne_zero.2 hδ
  have hshort' : ∀ a₀ : ℤ, 0 ≤ a₀ →
      a₀ * |det (τ.mirror.curveCls S'.reverse) (τ.mirror.curveCls S.reverse)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k := by
    intro a₀ h0 h
    rw [hcS', hcS, hmm, abs_neg] at h
    exact hshort a₀ h0 h
  exact fold_hamiltonian_pos h4 hnp ρ.reverse hT' (τ := τ.mirror) hτ.mirror hA' hB' hcyc' hk' hk2
    S.reverse hSr hSA' hSB' hd' (by linarith) S'.reverse hS'r hS'A' hδ' hshort'
theorem fold_hamiltonian (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    {a : ℤ × ℤ} (ha : Lattice.Primitive a) (hcyc : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a)
    {k : ℕ} (hk : (ρ.toCMap.famCycles A).card = k)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    {d : ℤ} (hd : τ.cls A - τ.cls B = d • τ.curveCls S) (hd2 : 2 ≤ |d|)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h0 : τ.cls A = 0 := by
      rw [cls_eq_sum_famCycles hA, Finset.card_eq_zero.1 hk, Finset.sum_empty]
    rw [h0, det_zero_left] at hSA
    omega
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have : k = 1 := by omega
    subst this
    exact fold_hamiltonian_one h4 hnp ρ hT hτ hA ha hcyc hk S hS hSA S' hS' hS'A hδ
  rcases le_or_gt 0 d with hd0 | hd0
  · exact fold_hamiltonian_pos h4 hnp ρ hT hτ hA hB hcyc hk hk2 S hS hSA hSB hd
      (by rw [abs_of_nonneg hd0] at hd2; exact hd2) S' hS' hS'A hδ hshort
  · exact fold_hamiltonian_neg h4 hnp ρ hT hτ hA hB ha hcyc hk hk2 S hS hSA hSB hd
      (by rw [abs_of_neg hd0] at hd2; linarith) S' hS' hS'A hδ hshort
end GNW.CMap.TorusCoords
end

-- === MOD 168: GNW.TorusFiveAbstract ===
section
namespace GNW.Five
open GNW
universe u
public structure RowGraph : Type (u + 1) where
  X : Type u
  add : X → ℤ × ℤ → X
  add_zero : ∀ g, add g 0 = g
  add_add : ∀ g v w, add (add g v) w = add g (v + w)
  add_inj : ∀ g v w, add g v = add g w → v = w
  row : X → ℤ
  Acls : ℤ × ℤ
  row_add : ∀ g w, row (add g w) = row g + det Acls w
  next : Equiv.Perm X
  row_next : ∀ g, row (next g) = row g
  next_add : ∀ g w, next (add g w) = add (next g) w
  same_row : ∀ g h, row g = row h → ∃ k : ℤ, (next ^ k) g = h
  next_pow_ne : ∀ g (k : ℤ), k ≠ 0 → (next ^ k) g ≠ g
  arc : X → X → Prop
  arc_next : ∀ g, arc g (next g)
  arc_row : ∀ g h, arc g h → row h ≤ row g + 1 ∧ row g ≤ row h + 1
  arc_add : ∀ g h w, arc g h → arc (add g w) (add h w)
  Γ : ℤ × ℤ
  T : ℤ × ℤ
  hTΓ : det T Γ = 1
  k : ℕ
  ℓ : ℕ
  hk2 : 2 ≤ k
  hℓ2 : 2 ≤ ℓ
  hσk : (k : ℤ) ≤ det Acls T
  hβ : (k : ℤ) + ℓ - 1 ≤ det Acls Γ - det Acls T
  hNkℓ : (k : ℤ) * ℓ ≤ det Acls Γ
  seven : ∀ g w, Relation.ReflTransGen arc g (add g w) →
    0 ≤ det w Γ ∧ (det w Γ = 0 → ∃ j : ℕ, w = (j : ℤ) • Γ)
  cycΓ : ∃ g, Relation.ReflTransGen arc g (add g Γ)
namespace RowGraph
variable (Rg : RowGraph)
public def Reach : Rg.X → Rg.X → Prop := Relation.ReflTransGen Rg.arc
public structure IsSep (R : Set Rg.X) : Prop where
  closed : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R
  periodic : ∀ g, g ∈ R ↔ Rg.add g Rg.Γ ∈ R
  shiftT : ∀ g, g ∈ R → Rg.add g Rg.T ∈ R
  strictT : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∈ R ∧ Rg.add ((Rg.next ^ k) g) (-Rg.T) ∉ R
  row_in : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∈ R
  row_out : ∀ g, ∃ k : ℤ, (Rg.next ^ k) g ∉ R
public def ShortArc : Prop :=
  ∀ R : Set Rg.X, Rg.IsSep R → ∀ g h, g ∈ R → Rg.Reach g h →
    ((Rg.ℓ : ℤ) ≤ Rg.row g - Rg.row h → Rg.add h (-Rg.T) ∈ R) ∧
    (2 * ((Rg.ℓ : ℤ) - 1) ≤ Rg.row g - Rg.row h - 1 → Rg.add h (-(2 • Rg.T)) ∈ R)
public def RewiringPoints (Pm Qm : Rg.X) : Prop :=
  let P := Rg.next Pm
  let Q := Rg.next Qm
  Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) ∧
  Rg.Reach Pm Qm ∧ Rg.Reach P Q ∧ ¬ Rg.Reach P Qm ∧
  (∀ h : ℤ, ¬ Rg.Reach P (Rg.add Qm (h • Rg.Γ))) ∧
  (∀ h : ℤ, h ≤ -1 → ¬ Rg.Reach P (Rg.add Qm (Rg.T + h • Rg.Γ))) ∧
  (∀ w : ℤ × ℤ, w ≠ 0 → ∀ g,
    ((Rg.Reach P g ∧ Rg.Reach g Q) ∨ (Rg.Reach Pm g ∧ Rg.Reach g Qm)) →
    ¬ ((Rg.Reach P (Rg.add g w) ∧ Rg.Reach (Rg.add g w) Q) ∨
       (Rg.Reach Pm (Rg.add g w) ∧ Rg.Reach (Rg.add g w) Qm))) ∧
  (∃ R : Set Rg.X, Rg.IsSep R ∧ P ∈ R ∧ Pm ∉ R ∧ Q ∈ R ∧ Qm ∉ R)
end RowGraph
namespace Rew
variable {Rg : RowGraph}
lemma det_zsmul_r (x y : ℤ × ℤ) (a : ℤ) : det x (a • y) = a * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma det_zsmul_l (x y : ℤ × ℤ) (a : ℤ) : det (a • x) y = a * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
variable (Rg) in
lemma k_ge : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
variable (Rg) in
lemma l_ge : (2 : ℤ) ≤ Rg.ℓ := by exact_mod_cast Rg.hℓ2
variable (Rg) in
lemma N_pos : 0 < det Rg.Acls Rg.Γ := by
  nlinarith [Rg.hNkℓ, k_ge Rg, l_ge Rg]
variable (Rg) in
lemma decompTΓ (X : ℤ × ℤ) : X = det X Rg.Γ • Rg.T + det Rg.T X • Rg.Γ := by
  have h := Rg.hTΓ
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (-X.2) * h
lemma eq_of_det_one {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) : w = Rg.T + det Rg.T w • Rg.Γ := by
  conv_lhs => rw [decompTΓ Rg w]
  rw [hw, one_smul]
lemma eq_of_det_zero {w : ℤ × ℤ} (hw : det w Rg.Γ = 0) : w = det Rg.T w • Rg.Γ := by
  conv_lhs => rw [decompTΓ Rg w]
  rw [hw, zero_smul, zero_add]
lemma reach_refl (g : Rg.X) : Rg.Reach g g := Relation.ReflTransGen.refl
lemma reach_trans {a b c : Rg.X} (h1 : Rg.Reach a b) (h2 : Rg.Reach b c) : Rg.Reach a c :=
  Relation.ReflTransGen.trans h1 h2
lemma reach_arc {a b : Rg.X} (h : Rg.arc a b) : Rg.Reach a b := Relation.ReflTransGen.single h
lemma reach_next (g : Rg.X) : Rg.Reach g (Rg.next g) := reach_arc (Rg.arc_next g)
lemma reach_congr {a b a' b' : Rg.X} (h : Rg.Reach a b) (ha : a = a') (hb : b = b') :
    Rg.Reach a' b' := by
  subst ha; subst hb; exact h
lemma reach_shift {a b : Rg.X} (h : Rg.Reach a b) (v : ℤ × ℤ) :
    Rg.Reach (Rg.add a v) (Rg.add b v) := by
  unfold RowGraph.Reach at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Rg.arc_add _ _ _ hbc)
lemma shift_cancel (g : Rg.X) (v : ℤ × ℤ) : Rg.add (Rg.add g v) (-v) = g := by
  rw [Rg.add_add, add_neg_cancel, Rg.add_zero]
lemma shift_cancel' (g : Rg.X) (v : ℤ × ℤ) : Rg.add (Rg.add g (-v)) v = g := by
  rw [Rg.add_add, neg_add_cancel, Rg.add_zero]
lemma shift_comm (g : Rg.X) (v w : ℤ × ℤ) :
    Rg.add (Rg.add g v) w = Rg.add (Rg.add g w) v := by
  rw [Rg.add_add, Rg.add_add, add_comm]
lemma reach_mem {R : Set Rg.X} (hcl : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R) {g h : Rg.X}
    (hr : Rg.Reach g h) (hg : g ∈ R) : h ∈ R := by
  unfold RowGraph.Reach at hr
  induction hr with
  | refl => exact hg
  | tail _ hbc ih => exact hcl _ _ ih hbc
lemma reach_iter {g : Rg.X} {v : ℤ × ℤ} (h : Rg.Reach g (Rg.add g v)) (n : ℕ) :
    Rg.Reach g (Rg.add g ((n : ℤ) • v)) := by
  induction n with
  | zero => simpa [Rg.add_zero] using reach_refl g
  | succ n ih =>
    have h2 := reach_shift ih v
    rw [Rg.add_add] at h2
    have e : ((n + 1 : ℕ) : ℤ) • v = (n : ℤ) • v + v := by push_cast; rw [add_smul, one_smul]
    rw [e]
    exact reach_trans h h2
lemma reach_cross {x y : Rg.X} (h : Rg.Reach x y) :
    ∀ r : ℤ, Rg.row x ≤ r → r ≤ Rg.row y → ∃ z, Rg.Reach x z ∧ Rg.Reach z y ∧ Rg.row z = r := by
  unfold RowGraph.Reach at h
  induction h with
  | refl => intro r h1 h2; exact ⟨x, reach_refl x, reach_refl x, le_antisymm h1 h2⟩
  | @tail b c hxb hbc ih =>
    intro r h1 h2
    by_cases hr : r ≤ Rg.row b
    · obtain ⟨z, hxz, hzb, hz⟩ := ih r h1 hr
      exact ⟨z, hxz, reach_trans hzb (reach_arc hbc), hz⟩
    · have := (Rg.arc_row b c hbc).1
      exact ⟨c, Relation.ReflTransGen.tail hxb hbc, reach_refl c, by omega⟩
lemma reach_pow (g : Rg.X) (n : ℕ) : Rg.Reach g ((Rg.next ^ n) g) := by
  induction n with
  | zero => simpa using reach_refl g
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact reach_trans ih (reach_next _)
lemma reach_of_pow {z y : Rg.X} {n : ℕ} (h : (Rg.next ^ n) z = y) : Rg.Reach z y := by
  subst h; exact reach_pow z n
lemma row_pow (n : ℕ) (g : Rg.X) : Rg.row ((Rg.next ^ n) g) = Rg.row g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Rg.row_next, ih]
lemma pow_shift (n : ℕ) (g : Rg.X) (v : ℤ × ℤ) :
    (Rg.next ^ n) (Rg.add g v) = Rg.add ((Rg.next ^ n) g) v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, Rg.next_add]
lemma row_zpow (j : ℤ) (g : Rg.X) : Rg.row ((Rg.next ^ j) g) = Rg.row g := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [zpow_natCast, row_pow]
  · have h := row_pow n ((Rg.next ^ (-(n : ℤ))) g)
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at h
    exact h.symm
lemma row_cases {z y : Rg.X} (h : Rg.row z = Rg.row y) :
    (∃ n : ℕ, (Rg.next ^ n) z = y) ∨ (∃ n : ℕ, (Rg.next ^ n) (Rg.next y) = z) := by
  obtain ⟨j, hj⟩ := Rg.same_row z y h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · left; exact ⟨n, by rwa [zpow_natCast] at hj⟩
  · have hz : (Rg.next ^ n) y = z := by
      rw [← hj, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Equiv.Perm.one_apply]
    rcases n with _ | n
    · left; exact ⟨0, by simpa using hz.symm⟩
    · right; refine ⟨n, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hz
public def RG (x y : Rg.X) : Prop := ∃ a : ℤ, Rg.Reach x (Rg.add y (a • Rg.Γ))
public def InC (g₀ x : Rg.X) : Prop := RG x g₀ ∧ RG g₀ x
public def C1 (g₀ y : Rg.X) : Prop := InC g₀ (Rg.add y (-Rg.T))
public def IsLeft (g₀ y : Rg.X) : Prop :=
  C1 g₀ y ∧ ∀ z, C1 g₀ z → Rg.row z = Rg.row y → ∃ n : ℕ, (Rg.next ^ n) y = z
lemma RG_refl (x : Rg.X) : RG x x := ⟨0, by rw [zero_smul, Rg.add_zero]; exact reach_refl x⟩
lemma RG_of_reach {x y : Rg.X} (h : Rg.Reach x y) : RG x y :=
  ⟨0, by rw [zero_smul, Rg.add_zero]; exact h⟩
lemma RG_trans {x y z : Rg.X} (h1 : RG x y) (h2 : RG y z) : RG x z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨b + a, ?_⟩
  have h := reach_shift hb (a • Rg.Γ)
  rw [Rg.add_add, ← add_smul] at h
  exact reach_trans ha h
lemma RG_shift {x y : Rg.X} (h : RG x y) (v : ℤ × ℤ) : RG (Rg.add x v) (Rg.add y v) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [shift_comm]; exact reach_shift ha v⟩
lemma RG_addΓ_right {x y : Rg.X} (a : ℤ) : RG x (Rg.add y (a • Rg.Γ)) ↔ RG x y := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨a + b, by rwa [Rg.add_add, ← add_smul] at hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    rw [Rg.add_add, ← add_smul, show a + (b - a) = b by ring]; exact hb
lemma RG_addΓ_left {x y : Rg.X} (a : ℤ) : RG (Rg.add x (a • Rg.Γ)) y ↔ RG x y := by
  constructor
  · intro h
    have h2 := RG_shift h (-(a • Rg.Γ))
    rw [shift_cancel, ← neg_smul, RG_addΓ_right] at h2
    exact h2
  · intro h
    have h2 := RG_shift h (a • Rg.Γ)
    rwa [RG_addΓ_right] at h2
lemma InC_of {g₀ u u' x : Rg.X} (hu : InC g₀ u) (hu' : InC g₀ u') (h1 : RG u x) (h2 : RG x u') :
    InC g₀ x :=
  ⟨RG_trans h2 hu'.1, RG_trans hu.2 h1⟩
lemma InC_addΓ {g₀ x : Rg.X} (a : ℤ) : InC g₀ (Rg.add x (a • Rg.Γ)) ↔ InC g₀ x := by
  unfold InC; rw [RG_addΓ_left, RG_addΓ_right]
lemma C1_shiftT {g₀ x : Rg.X} : C1 g₀ (Rg.add x Rg.T) ↔ InC g₀ x := by
  unfold C1; rw [shift_cancel]
lemma C1_addΓ {g₀ y : Rg.X} {a : ℤ} : C1 g₀ (Rg.add y (a • Rg.Γ)) ↔ C1 g₀ y := by
  unfold C1; rw [shift_comm, InC_addΓ]
section Cycle
variable {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ))
include hg₀
lemma InC_large {x y : Rg.X} (hx : InC g₀ x) (hy : InC g₀ y) :
    ∃ t₀ : ℤ, ∀ t, t₀ ≤ t → Rg.Reach x (Rg.add y (t • Rg.Γ)) := by
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hy.2
  refine ⟨a + b, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = t - a - b :=
    ⟨(t - a - b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h1 := reach_shift (reach_iter hg₀ n) (a • Rg.Γ)
  have h2 := reach_shift hb ((n : ℤ) • Rg.Γ + a • Rg.Γ)
  rw [Rg.add_add] at h1 h2
  refine reach_trans ha (reach_trans h1 ?_)
  have e : t • Rg.Γ = b • Rg.Γ + ((n : ℤ) • Rg.Γ + a • Rg.Γ) := by
    rw [← add_smul, ← add_smul, hn]; congr 1; ring
  rw [e]; exact h2
lemma class_order {c c' : Rg.X} (hc : InC g₀ c) (hc' : InC g₀ c') {v v' : ℤ × ℤ}
    (h : Rg.Reach (Rg.add c v) (Rg.add c' v')) : det v Rg.Γ ≤ det v' Rg.Γ := by
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hc' hc
  have h1 := reach_trans h (reach_shift (ht t₀ le_rfl) v')
  have e : Rg.add (Rg.add c (t₀ • Rg.Γ)) v' = Rg.add (Rg.add c v) (t₀ • Rg.Γ + v' - v) := by
    ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
  rw [e] at h1
  have h2 := (Rg.seven _ _ h1).1
  simp only [sub_eq_add_neg, GNW.det_add_left, GNW.det_neg_left, det_zsmul_l, GNW.det_self,
    mul_zero, zero_add] at h2
  linarith
lemma C1_not_reach {z x : Rg.X} (hz : C1 g₀ z) (hx : InC g₀ x) : ¬ Rg.Reach z x := by
  intro h
  have h' : Rg.Reach (Rg.add (Rg.add z (-Rg.T)) Rg.T) (Rg.add x 0) := by
    rw [shift_cancel', Rg.add_zero]; exact h
  have := class_order hg₀ hz hx h'
  rw [Rg.hTΓ, GNW.det_zero_left] at this
  omega
lemma exists_InC_row (r : ℤ) : ∃ x, InC g₀ x ∧ Rg.row x = r := by
  have hN := N_pos Rg
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross hg₀ (Rg.row g₀ + (r - Rg.row g₀) % det Rg.Acls Rg.Γ)
    (by have := Int.emod_nonneg (r - Rg.row g₀) hN.ne'; linarith)
    (by have := Int.emod_lt_of_pos (r - Rg.row g₀) hN; rw [Rg.row_add]; linarith)
  refine ⟨Rg.add z (((r - Rg.row g₀) / det Rg.Acls Rg.Γ) • Rg.Γ), ?_, ?_⟩
  · rw [InC_addΓ]
    exact ⟨⟨1, by rw [one_smul]; exact hz2⟩, RG_of_reach hz1⟩
  · rw [Rg.row_add, det_zsmul_r, hz]
    have := Int.emod_add_ediv_mul (r - Rg.row g₀) (det Rg.Acls Rg.Γ)
    linarith
lemma exists_left (r : ℤ) : ∃ y, IsLeft g₀ y ∧ Rg.row y = r := by
  obtain ⟨x₀, hx₀, hr₀⟩ := exists_InC_row hg₀ r
  obtain ⟨x₁, hx₁, hr₁⟩ := exists_InC_row hg₀ (r - det Rg.Acls Rg.T)
  obtain ⟨j₁, hj₁⟩ := Rg.same_row x₀ (Rg.add x₁ Rg.T) (by rw [Rg.row_add, hr₀, hr₁]; ring)
  have hbdd : ∃ b : ℤ, ∀ j : ℤ, C1 g₀ ((Rg.next ^ j) x₀) → b ≤ j := by
    refine ⟨0, fun j hj => ?_⟩
    by_contra hneg
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -j by omega)
    apply C1_not_reach hg₀ hj hx₀
    refine reach_of_pow (n := n) ?_
    rw [← zpow_natCast, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  obtain ⟨lb, hlb, hmin⟩ := Int.exists_least_of_bdd hbdd
    ⟨j₁, show C1 g₀ ((Rg.next ^ j₁) x₀) by rw [hj₁, C1_shiftT]; exact hx₁⟩
  refine ⟨(Rg.next ^ lb) x₀, ⟨hlb, fun z hz hzr => ?_⟩, ?_⟩
  · rw [row_zpow] at hzr
    obtain ⟨j, hj⟩ := Rg.same_row x₀ z hzr.symm
    have hle := hmin j (show C1 g₀ ((Rg.next ^ j) x₀) by rw [hj]; exact hz)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j - lb by omega)
    refine ⟨n, ?_⟩
    rw [← zpow_natCast, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hj]
  · rw [row_zpow, hr₀]
end Cycle
lemma IsLeft.reach {g₀ y z : Rg.X} (hy : IsLeft g₀ y) (hz : C1 g₀ z) (hr : Rg.row z = Rg.row y) :
    Rg.Reach y z := by
  obtain ⟨n, hn⟩ := hy.2 z hz hr; exact reach_of_pow hn
lemma IsLeft.addΓ {g₀ y : Rg.X} (hy : IsLeft g₀ y) (a : ℤ) : IsLeft g₀ (Rg.add y (a • Rg.Γ)) := by
  refine ⟨C1_addΓ.2 hy.1, fun z hz hzr => ?_⟩
  have hz' : C1 g₀ (Rg.add z ((-a) • Rg.Γ)) := C1_addΓ.2 hz
  obtain ⟨n, hn⟩ := hy.2 _ hz' (by rw [Rg.row_add, hzr, Rg.row_add, det_zsmul_r, det_zsmul_r]; ring)
  refine ⟨n, ?_⟩
  rw [pow_shift, hn, Rg.add_add, ← add_smul, neg_add_cancel, zero_smul, Rg.add_zero]
lemma left_step {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {y y' : Rg.X}
    (hy : IsLeft g₀ y) (hy' : IsLeft g₀ y') (hr : Rg.row y' = Rg.row y + 1) : Rg.Reach y y' := by
  have hN := N_pos Rg
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hy'.1 hy'.1
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  have e0 : -Rg.T + (t • Rg.Γ + (Rg.T + (-t) • Rg.Γ)) = 0 := by (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring)
  have h1 : Rg.Reach (Rg.add y' ((-t) • Rg.Γ)) y' := by
    refine reach_congr (reach_shift (ht t htt) (Rg.T + (-t) • Rg.Γ)) ?_ ?_
    · ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
    · rw [Rg.add_add, Rg.add_add, e0, Rg.add_zero]
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross h1 (Rg.row y)
    (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_le_mul_of_nonneg_right ht1 hN.le])
    (by omega)
  have hzC : C1 g₀ z := by
    refine InC_of hy'.1 hy'.1 ((RG_addΓ_left (-t)).1 ?_) (RG_of_reach (reach_shift hz2 (-Rg.T)))
    rw [shift_comm]
    exact RG_of_reach (reach_shift hz1 (-Rg.T))
  exact reach_trans (hy.reach hzC hz) hz2
lemma left_mono_nat {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) (n : ℕ) :
    ∀ {y y' : Rg.X}, IsLeft g₀ y → IsLeft g₀ y' → Rg.row y' = Rg.row y + n → Rg.Reach y y' := by
  induction n with
  | zero => intro y y' hy hy' hr; exact hy.reach hy'.1 (by simpa using hr)
  | succ n ih =>
    intro y y' hy hy' hr
    obtain ⟨y'', hy'', hr''⟩ := exists_left hg₀ (Rg.row y + n)
    exact reach_trans (ih hy hy'' hr'') (left_step hg₀ hy'' hy' (by rw [hr, hr'']; push_cast; ring))
lemma left_mono {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {y y' : Rg.X}
    (hy : IsLeft g₀ y) (hy' : IsLeft g₀ y') (h : Rg.row y ≤ Rg.row y') : Rg.Reach y y' := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Rg.row y' - Rg.row y by omega)
  exact left_mono_nat hg₀ n hy hy' (by omega)
lemma exists_row0 {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) :
    ∃ i₀ : ℤ, ∀ x, InC g₀ x → Rg.row x = i₀ → ∀ y, IsLeft g₀ y →
      Rg.row y = i₀ + ((Rg.k : ℤ) - 1) → ¬ Rg.Reach (Rg.add x Rg.T) y := by
  by_contra hcon
  push_neg at hcon
  have hN := N_pos Rg
  have hα : 1 ≤ det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1) := by linarith [Rg.hσk]
  have step : ∀ y y', IsLeft g₀ y → IsLeft g₀ y' →
      Rg.row y' = Rg.row y + (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)) → Rg.Reach y' y := by
    intro y y' hy hy' hr
    obtain ⟨x, hx, hxr, y₁, hy₁, hy₁r, hreach⟩ := hcon (Rg.row y - ((Rg.k : ℤ) - 1))
    have h1 : Rg.Reach y₁ y := left_mono hg₀ hy₁ hy (by rw [hy₁r]; linarith)
    have h2 : Rg.Reach y' (Rg.add x Rg.T) :=
      hy'.reach (C1_shiftT.2 hx) (by rw [Rg.row_add, hxr, hr]; ring)
    exact reach_trans h2 (reach_trans hreach h1)
  have iter : ∀ n : ℕ, ∀ y y', IsLeft g₀ y → IsLeft g₀ y' →
      Rg.row y' = Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)) → Rg.Reach y' y := by
    intro n
    induction n with
    | zero => intro y y' hy hy' hr; exact left_mono hg₀ hy' hy (by simp at hr; omega)
    | succ n ih =>
      intro y y' hy hy' hr
      obtain ⟨y'', hy'', hr''⟩ :=
        exists_left hg₀ (Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)))
      exact reach_trans (step y'' y' hy'' hy' (by rw [hr, hr'']; push_cast; ring))
        (ih y y'' hy hy'' hr'')
  obtain ⟨y, hy, -⟩ := exists_left hg₀ 0
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hN.le
  obtain ⟨y'', hy'', hr''⟩ :=
    exists_left hg₀ (Rg.row y + n * (det Rg.Acls Rg.T - ((Rg.k : ℤ) - 1)))
  have h1 : Rg.Reach (Rg.add y Rg.Γ) y'' := by
    have := left_mono hg₀ (hy.addΓ 1) hy'' (by
      rw [Rg.row_add, hr'', det_zsmul_r, ← hn]
      nlinarith [mul_le_mul_of_nonneg_left hα hN.le])
    rwa [one_smul] at this
  have h2 := reach_trans h1 (iter n y y'' hy hy'' hr'')
  have h3 : Rg.Reach (Rg.add y Rg.Γ) (Rg.add (Rg.add y Rg.Γ) (-Rg.Γ)) := by
    rw [shift_cancel]; exact h2
  obtain ⟨j, hj⟩ := (Rg.seven _ _ h3).2 (by rw [GNW.det_neg_left, GNW.det_self, neg_zero])
  have := congrArg (det Rg.T) hj
  rw [GNW.det_neg_right, det_zsmul_r, Rg.hTΓ] at this
  omega
lemma not_C1_of_left_next {g₀ Qm : Rg.X} (hQ : IsLeft g₀ (Rg.next Qm)) : ¬ C1 g₀ Qm := by
  intro h
  obtain ⟨n, hn⟩ := hQ.2 Qm h (Rg.row_next Qm).symm
  apply Rg.next_pow_ne Qm ((n + 1 : ℕ) : ℤ) (by omega)
  rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, hn]
lemma reach_Qm {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {c Qm : Rg.X} (hc : InC g₀ c)
    (hQ : IsLeft g₀ (Rg.next Qm)) (hr : Rg.row Qm = Rg.row c + ((Rg.k : ℤ) - 1)) :
    Rg.Reach c Qm := by
  have hN := N_pos Rg
  have hk := k_ge Rg
  obtain ⟨t₀, ht⟩ := InC_large hg₀ hc hc
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  have hNk : (Rg.k : ℤ) - 1 < det Rg.Acls Rg.Γ := by nlinarith [Rg.hNkℓ, l_ge Rg]
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross (ht t htt) (Rg.row Qm) (by omega)
    (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_le_mul_of_nonneg_right ht1 hN.le])
  have hzC : InC g₀ z := InC_of hc hc (RG_of_reach hz1) ⟨t, hz2⟩
  rcases row_cases hz with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact reach_trans hz1 (reach_of_pow hn)
  · exact absurd (reach_of_pow hn) (C1_not_reach hg₀ hQ.1 hzC)
public def SepOf (g₀ : Rg.X) (u : ℤ × ℤ) : Set Rg.X := {g | ∀ x, InC g₀ x → ¬ Rg.Reach g (Rg.add x u)}
lemma mem_SepOf {g₀ g : Rg.X} {u : ℤ × ℤ} :
    g ∈ SepOf g₀ u ↔ ∀ x, InC g₀ x → ¬ Rg.Reach g (Rg.add x u) := Iff.rfl
lemma isSep_of {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) {R : Set Rg.X} (u : ℤ × ℤ)
    (hcl : ∀ g h, g ∈ R → Rg.arc g h → h ∈ R) (hper : ∀ g, g ∈ R ↔ Rg.add g Rg.Γ ∈ R)
    (hin : ∀ x, InC g₀ x → Rg.add x (u + Rg.T) ∈ R)
    (hout : ∀ x, InC g₀ x → Rg.add x u ∉ R) : Rg.IsSep R where
  closed := hcl
  periodic := hper
  shiftT := by
    intro g hg
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls u)
    rcases row_cases (z := g) (y := Rg.add x u) (by rw [Rg.row_add, hxr]; ring) with
      ⟨n, hn⟩ | ⟨n, hn⟩
    · exact absurd (reach_mem hcl (reach_of_pow hn) hg) (hout x hx)
    · have h1 := reach_shift (reach_trans (reach_next _) (reach_of_pow hn)) Rg.T
      rw [Rg.add_add] at h1
      exact reach_mem hcl h1 (hin x hx)
  strictT := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls (u + Rg.T))
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x (u + Rg.T)) (by rw [Rg.row_add, hxr]; ring)
    refine ⟨j, ?_, ?_⟩
    · rw [hj]; exact hin x hx
    · rw [hj, Rg.add_add, add_neg_cancel_right]; exact hout x hx
  row_in := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls (u + Rg.T))
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x (u + Rg.T)) (by rw [Rg.row_add, hxr]; ring)
    exact ⟨j, by rw [hj]; exact hin x hx⟩
  row_out := by
    intro g
    obtain ⟨x, hx, hxr⟩ := exists_InC_row hg₀ (Rg.row g - det Rg.Acls u)
    obtain ⟨j, hj⟩ := Rg.same_row g (Rg.add x u) (by rw [Rg.row_add, hxr]; ring)
    exact ⟨j, by rw [hj]; exact hout x hx⟩
lemma isSep_SepOf {g₀ : Rg.X} (hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)) (u : ℤ × ℤ) :
    Rg.IsSep (SepOf g₀ u) := by
  refine isSep_of hg₀ u ?_ ?_ ?_ ?_
  · intro g h hg hgh
    rw [mem_SepOf] at hg ⊢
    intro x hx hr
    exact hg x hx (reach_trans (reach_arc hgh) hr)
  · intro g
    simp only [mem_SepOf]
    constructor
    · intro hg x hx hr
      apply hg (Rg.add x ((-1 : ℤ) • Rg.Γ)) ((InC_addΓ _).2 hx)
      have := reach_shift hr (-Rg.Γ)
      rw [shift_cancel] at this
      rw [shift_comm, neg_one_smul]; exact this
    · intro hg x hx hr
      apply hg (Rg.add x ((1 : ℤ) • Rg.Γ)) ((InC_addΓ _).2 hx)
      have := reach_shift hr Rg.Γ
      rw [shift_comm, one_smul]; exact this
  · intro x hx
    rw [mem_SepOf]
    intro x' hx' hr
    have := class_order hg₀ hx hx' hr
    rw [GNW.det_add_left, Rg.hTΓ] at this
    omega
  · intro x hx h
    rw [mem_SepOf] at h
    exact h x hx (reach_refl _)
public structure Choice (Rg : RowGraph) where
  g₀ : Rg.X
  hg₀ : Rg.Reach g₀ (Rg.add g₀ Rg.Γ)
  c : Rg.X
  Pm : Rg.X
  Qm : Rg.X
  hc : InC g₀ c
  hcPm : Rg.Reach c Pm
  hPmrow : Rg.row Pm = Rg.row c
  hQ : IsLeft g₀ (Rg.next Qm)
  hQrow : Rg.row Qm = Rg.row c + ((Rg.k : ℤ) - 1)
  hPmQm : Rg.Reach Pm Qm
  hPQ : Rg.Reach (Rg.next Pm) (Rg.next Qm)
  hPQm : ¬ Rg.Reach (Rg.next Pm) Qm
  hrow0 : ∀ x, InC g₀ x → Rg.row x = Rg.row c → ∀ y, IsLeft g₀ y →
    Rg.row y = Rg.row c + ((Rg.k : ℤ) - 1) → ¬ Rg.Reach (Rg.add x Rg.T) y
namespace Choice
variable (D : Choice Rg)
lemma reach_cP : Rg.Reach D.c (Rg.next D.Pm) := reach_trans D.hcPm (reach_next _)
lemma reach_cQm : Rg.Reach D.c D.Qm := reach_trans D.hcPm D.hPmQm
lemma row_P : Rg.row (Rg.next D.Pm) = Rg.row D.c := by rw [Rg.row_next, D.hPmrow]
lemma C1_not_reach_Qm {x : Rg.X} (hx : C1 D.g₀ x) (a : ℤ) :
    ¬ Rg.Reach x (Rg.add D.Qm (a • Rg.Γ)) := by
  intro h
  apply not_C1_of_left_next D.hQ
  refine InC_of hx D.hQ.1 ⟨a, ?_⟩ (RG_of_reach (reach_shift (reach_next D.Qm) (-Rg.T)))
  rw [shift_comm]; exact reach_shift h (-Rg.T)
lemma ten_pos {h : ℤ} (hh : 0 < h) : ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (h • Rg.Γ)) := by
  intro hr
  have hN := N_pos Rg
  have hk := k_ge Rg
  have hhN : 0 < h * det Rg.Acls Rg.Γ := mul_pos hh hN
  obtain ⟨z, hz1, hz2, hz⟩ := reach_cross hr (Rg.row D.Qm) (by rw [D.row_P, D.hQrow]; linarith)
    (by rw [Rg.row_add, det_zsmul_r]; linarith)
  rcases row_cases hz with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact D.hPQm (reach_trans hz1 (reach_of_pow hn))
  · exact D.C1_not_reach_Qm D.hQ.1 h (reach_trans (reach_of_pow hn) hz2)
lemma P_not_C0 {x : Rg.X} (hx : InC D.g₀ x) : ¬ Rg.Reach (Rg.next D.Pm) x := by
  intro hr
  obtain ⟨t₀, ht⟩ := InC_large D.hg₀ hx D.hc
  obtain ⟨t, ht1, htt⟩ : ∃ t : ℤ, 1 ≤ t ∧ t₀ ≤ t := ⟨max t₀ 1, le_max_right _ _, le_max_left _ _⟩
  exact D.ten_pos (h := t) (by omega)
    (reach_trans hr (reach_trans (ht t htt) (reach_shift D.reach_cQm _)))
lemma isSep_PR : Rg.IsSep {g | RG (Rg.next D.Pm) g} := by
  refine isSep_of D.hg₀ 0 ?_ ?_ ?_ ?_
  · intro g h hg hgh
    exact RG_trans hg (RG_of_reach (reach_arc hgh))
  · intro g
    show RG _ g ↔ RG _ (Rg.add g Rg.Γ)
    have := RG_addΓ_right (x := Rg.next D.Pm) (y := g) 1
    rw [one_smul] at this
    exact this.symm
  · intro x hx
    show RG _ _
    rw [zero_add]
    obtain ⟨t₀, ht⟩ := InC_large D.hg₀ D.hQ.1 hx
    refine RG_trans (RG_of_reach D.hPQ) ⟨t₀, ?_⟩
    have := reach_shift (ht t₀ le_rfl) Rg.T
    rwa [shift_cancel', shift_comm] at this
  · intro x hx hmem
    obtain ⟨a, ha⟩ := (show RG _ _ from hmem)
    exact D.P_not_C0 ((InC_addΓ a).2 (by rwa [Rg.add_zero])) ha
lemma ten (hS : Rg.ShortArc) (h : ℤ) : ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (h • Rg.Γ)) := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · intro hr
    have hN := N_pos Rg
    have hP : Rg.next D.Pm ∈ SepOf D.g₀ 0 := by
      rw [mem_SepOf]; intro x hx; rw [Rg.add_zero]; exact D.P_not_C0 hx
    have hrow : (Rg.ℓ : ℤ) ≤ Rg.row (Rg.next D.Pm) - Rg.row (Rg.add D.Qm (h • Rg.Γ)) := by
      rw [D.row_P, Rg.row_add, D.hQrow, det_zsmul_r]
      nlinarith [Rg.hβ, Rg.hσk, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -h by omega) hN.le]
    have hmem := (hS _ (isSep_SepOf D.hg₀ 0) _ _ hP hr).1 hrow
    rw [mem_SepOf] at hmem
    refine hmem (Rg.add (Rg.add (Rg.next D.Qm) (-Rg.T)) (h • Rg.Γ)) ((InC_addΓ h).2 D.hQ.1) ?_
    refine reach_congr (reach_shift (reach_next D.Qm) (h • Rg.Γ + -Rg.T)) ?_ ?_ <;> ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
  · rw [zero_smul, Rg.add_zero]; exact D.hPQm
  · exact D.ten_pos hh
lemma eleven (hS : Rg.ShortArc) (h : ℤ) (hh : h ≤ -1) :
    ¬ Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm (Rg.T + h • Rg.Γ)) := by
  intro hr
  have hN := N_pos Rg
  have hrow : (Rg.ℓ : ℤ) ≤ Rg.row (Rg.next D.Pm) - Rg.row (Rg.add D.Qm (Rg.T + h • Rg.Γ)) := by
    rw [D.row_P, Rg.row_add, D.hQrow, GNW.det_add_right, det_zsmul_r]
    nlinarith [Rg.hβ, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -h by omega) hN.le]
  have hmem := (hS _ D.isSep_PR _ _ (RG_refl _) hr).1 hrow
  obtain ⟨a, ha⟩ := (show RG _ _ from hmem)
  apply D.ten hS (h + a)
  refine reach_congr ha rfl ?_
  ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
public def J (g : Rg.X) : Prop :=
  (Rg.Reach (Rg.next D.Pm) g ∧ Rg.Reach g (Rg.next D.Qm)) ∨ (Rg.Reach D.Pm g ∧ Rg.Reach g D.Qm)
lemma det_le_one {s e : Rg.X} {w : ℤ × ℤ} (hs : Rg.Reach D.c s) (he : Rg.Reach e (Rg.next D.Qm))
    (h : Rg.Reach (Rg.add s w) e) : det w Rg.Γ ≤ 1 := by
  have h1 := reach_trans (reach_shift hs w) (reach_trans h he)
  have h2 : Rg.Reach (Rg.add D.c w) (Rg.add (Rg.add (Rg.next D.Qm) (-Rg.T)) Rg.T) := by
    rwa [shift_cancel']
  have := class_order D.hg₀ D.hc D.hQ.1 h2
  rwa [Rg.hTΓ] at this
lemma C1_cw {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) : C1 D.g₀ (Rg.add D.c w) := by
  unfold C1
  rw [Rg.add_add, eq_of_det_one hw,
    show Rg.T + det Rg.T w • Rg.Γ + -Rg.T = det Rg.T w • Rg.Γ by abel]
  exact (InC_addΓ _).2 D.hc
lemma n1_e {s : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 1) (hs : Rg.Reach D.c s) :
    ¬ Rg.Reach (Rg.add s w) D.Qm := by
  intro h
  apply D.C1_not_reach_Qm (D.C1_cw hw) 0
  rw [zero_smul, Rg.add_zero]
  exact reach_trans (reach_shift hs w) h
lemma n1_s {e : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 1)
    (h : Rg.Reach (Rg.add (Rg.next D.Pm) w) e) (he : Rg.Reach e (Rg.next D.Qm)) : False := by
  have hC : InC D.g₀ (Rg.add (Rg.add (Rg.next D.Pm) w) (-Rg.T)) :=
    InC_of (D.C1_cw hw) D.hQ.1 (RG_of_reach (reach_shift (reach_shift D.reach_cP w) (-Rg.T)))
      (RG_of_reach (reach_shift (reach_trans h he) (-Rg.T)))
  rw [Rg.add_add, eq_of_det_one hw,
    show Rg.T + det Rg.T w • Rg.Γ + -Rg.T = det Rg.T w • Rg.Γ by abel, InC_addΓ] at hC
  exact D.P_not_C0 hC (reach_refl _)
lemma n1_main (hS : Rg.ShortArc) {w : ℤ × ℤ} (hw : det w Rg.Γ = 1)
    (hB : Rg.Reach (Rg.add D.Pm w) (Rg.next D.Qm))
    (hA : Rg.Reach (Rg.next D.Pm) (Rg.add D.Qm w)) : False := by
  rw [eq_of_det_one hw] at hA hB
  by_cases hh : 0 ≤ det Rg.T w
  · have hN := N_pos Rg
    have h1 : Rg.Reach (Rg.add (Rg.next D.Qm) ((-(det Rg.T w)) • Rg.Γ)) (Rg.next D.Qm) :=
      left_mono D.hg₀ (D.hQ.addΓ _) D.hQ
        (by rw [Rg.row_add, det_zsmul_r]; nlinarith [mul_nonneg hh hN.le])
    have h2 : Rg.Reach (Rg.add D.Pm Rg.T) (Rg.add (Rg.next D.Qm) ((-(det Rg.T w)) • Rg.Γ)) := by
      refine reach_congr (reach_shift hB ((-(det Rg.T w)) • Rg.Γ)) ?_ rfl
      ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
    exact D.hrow0 D.c D.hc rfl (Rg.next D.Qm) D.hQ (by rw [Rg.row_next, D.hQrow])
      (reach_trans (reach_shift D.hcPm Rg.T) (reach_trans h2 h1))
  · exact D.eleven hS (det Rg.T w) (by omega) hA
lemma n0 (hS : Rg.ShortArc) {s e : Rg.X} {w : ℤ × ℤ} (hw : det w Rg.Γ = 0)
    (hpos : 0 < det Rg.T w) (hs : Rg.Reach D.Pm s) (he : Rg.Reach e (Rg.next D.Qm))
    (h : Rg.Reach (Rg.add s w) e) : False := by
  have hN := N_pos Rg
  have hk := k_ge Rg
  have hl := l_ge Rg
  have hr := reach_trans (reach_shift hs w) (reach_trans h he)
  have hmemP : Rg.add D.Pm w ∈ SepOf D.g₀ (-Rg.T) := by
    rw [mem_SepOf]
    intro x hx hx'
    have := class_order D.hg₀ D.hc hx (reach_trans (reach_shift D.hcPm w) hx')
    rw [hw, GNW.det_neg_left, Rg.hTΓ] at this
    omega
  have hrow : 2 * ((Rg.ℓ : ℤ) - 1) ≤ Rg.row (Rg.add D.Pm w) - Rg.row (Rg.next D.Qm) - 1 := by
    rw [eq_of_det_zero hw, Rg.row_add, Rg.row_next, D.hQrow, D.hPmrow, det_zsmul_r]
    nlinarith [Rg.hNkℓ, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ det Rg.T w by omega) hN.le,
      mul_nonneg (show (0 : ℤ) ≤ Rg.k - 2 by omega) (show (0 : ℤ) ≤ Rg.ℓ - 1 by omega)]
  have hmem := (hS _ (isSep_SepOf D.hg₀ (-Rg.T)) _ _ hmemP hr).2 hrow
  rw [mem_SepOf] at hmem
  apply hmem (Rg.add (Rg.next D.Qm) (-Rg.T)) D.hQ.1
  refine reach_congr (reach_refl (Rg.add (Rg.next D.Qm) (-(2 • Rg.T)))) rfl ?_
  ((try simp only [GNW.Five.RowGraph.add_add]) <;> congr 1 <;> (ext <;> (try simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, two_nsmul, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]) <;> ring))
lemma no_overlap_pos (hS : Rg.ShortArc) {w : ℤ × ℤ}
    (hw : 0 < det w Rg.Γ ∨ (det w Rg.Γ = 0 ∧ 0 < det Rg.T w)) {g : Rg.X}
    (hg : D.J g) (hgw : D.J (Rg.add g w)) : False := by
  have cP : Rg.Reach D.c (Rg.next D.Pm) := D.reach_cP
  have cPm : Rg.Reach D.c D.Pm := D.hcPm
  have PmP : Rg.Reach D.Pm (Rg.next D.Pm) := reach_next _
  have PmPm : Rg.Reach D.Pm D.Pm := reach_refl _
  have QmQ : Rg.Reach D.Qm (Rg.next D.Qm) := reach_next _
  have QQ : Rg.Reach (Rg.next D.Qm) (Rg.next D.Qm) := reach_refl _
  rcases hw with hpos | ⟨h0, hT⟩
  · have hone : ∀ {s e : Rg.X}, Rg.Reach D.c s → Rg.Reach e (Rg.next D.Qm) →
        Rg.Reach (Rg.add s w) e → det w Rg.Γ = 1 := by
      intro s e hs he h; have := D.det_le_one hs he h; omega
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hgw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_s (hone cP QQ hB) hB QQ
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_e (hone cP QmQ hB) cP hB
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_main hS (hone cPm QQ hB) hB (reach_trans h3 (reach_shift h2 w))
    · have hB := reach_trans (reach_shift h1 w) h4
      exact D.n1_e (hone cPm QmQ hB) cPm hB
  · rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hgw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact D.n0 hS h0 hT PmP QQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmP QmQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmPm QQ (reach_trans (reach_shift h1 w) h4)
    · exact D.n0 hS h0 hT PmPm QmQ (reach_trans (reach_shift h1 w) h4)
lemma rewiring (hS : Rg.ShortArc) : Rg.RewiringPoints D.Pm D.Qm := by
  refine ⟨by rw [D.hQrow, D.hPmrow], D.hPmQm, D.hPQ, D.hPQm, D.ten hS,
    fun h hh => D.eleven hS h hh, ?_, ⟨{g | RG (Rg.next D.Pm) g}, D.isSep_PR, RG_refl _, ?_,
      RG_of_reach D.hPQ, ?_⟩⟩
  rotate_left
  · rintro ⟨a, ha⟩
    exact D.ten hS a (reach_trans ha (reach_shift D.hPmQm _))
  · rintro ⟨a, ha⟩
    exact D.ten hS a ha
  intro w hw0 g hg hgw
  by_cases hlex : 0 < det w Rg.Γ ∨ (det w Rg.Γ = 0 ∧ 0 < det Rg.T w)
  · exact D.no_overlap_pos hS hlex hg hgw
  · refine D.no_overlap_pos hS (w := -w) (g := Rg.add g w) ?_ hgw ?_
    · rw [GNW.det_neg_left, GNW.det_neg_right]
      by_contra hcon
      apply hw0
      push_neg at hlex hcon
      obtain ⟨h1, h2⟩ := hlex
      obtain ⟨h3, h4⟩ := hcon
      have ha : det w Rg.Γ = 0 := by omega
      have hb1 := h2 ha
      have hb2 := h4 (by omega)
      rw [decompTΓ Rg w, ha, show det Rg.T w = 0 by omega, zero_smul, zero_smul, add_zero]
    · show D.J (Rg.add (Rg.add g w) (-w))
      rw [shift_cancel]; exact hg
end Choice
end Rew
namespace RowGraph
variable (Rg : RowGraph)
theorem exists_rewiring_points (hS : Rg.ShortArc) : ∃ Pm Qm, Rg.RewiringPoints Pm Qm := by
  classical
  obtain ⟨g₀, hg₀⟩ := Rg.cycΓ
  obtain ⟨i₀, hi₀⟩ := Rew.exists_row0 hg₀
  obtain ⟨c, hc, hcr⟩ := Rew.exists_InC_row hg₀ i₀
  obtain ⟨d₀, hd₀, hd₀r⟩ := Rew.exists_left hg₀ i₀
  obtain ⟨Q, hQ, hQr⟩ := Rew.exists_left hg₀ (i₀ + ((Rg.k : ℤ) - 1))
  have hQQ : Rg.next (Rg.next.symm Q) = Q := Equiv.apply_symm_apply Rg.next Q
  have hQ' : Rew.IsLeft g₀ (Rg.next (Rg.next.symm Q)) := by rw [hQQ]; exact hQ
  have hQmr : Rg.row (Rg.next.symm Q) = Rg.row c + ((Rg.k : ℤ) - 1) := by
    have := Rg.row_next (Rg.next.symm Q)
    rw [hQQ] at this
    rw [← this, hQr, hcr]
  have hcQm : Rg.Reach c (Rg.next.symm Q) := Rew.reach_Qm hg₀ hc hQ' hQmr
  obtain ⟨nd, hnd⟩ : ∃ n : ℕ, (Rg.next ^ n) c = d₀ := by
    rcases Rew.row_cases (z := d₀) (y := c) (by rw [hd₀r, hcr]) with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact absurd (Rew.reach_of_pow hn) (Rew.C1_not_reach hg₀ hd₀.1 hc)
    · exact ⟨n + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hn]⟩
  have hd₀Qm : ¬ Rg.Reach d₀ (Rg.next.symm Q) := by
    intro h
    apply Rew.not_C1_of_left_next hQ'
    exact Rew.InC_of hd₀.1 hQ'.1 (Rew.RG_of_reach (Rew.reach_shift h (-Rg.T)))
      (Rew.RG_of_reach (Rew.reach_shift (Rew.reach_next _) (-Rg.T)))
  have hex : ∃ n : ℕ, ¬ Rg.Reach ((Rg.next ^ n) c) (Rg.next.symm Q) :=
    ⟨nd, by rw [hnd]; exact hd₀Qm⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ nd := Nat.find_min' hex (by rw [hnd]; exact hd₀Qm)
  obtain ⟨n', hn'⟩ : ∃ n', Nat.find hex = n' + 1 := by
    rcases hfind : Nat.find hex with _ | n'
    · exact absurd hcQm (by rw [hfind] at hspec; simpa using hspec)
    · exact ⟨n', rfl⟩
  have hPP : Rg.next ((Rg.next ^ n') c) = (Rg.next ^ (Nat.find hex)) c := by
    rw [hn', pow_succ', Equiv.Perm.mul_apply]
  have hPmQm : Rg.Reach ((Rg.next ^ n') c) (Rg.next.symm Q) := by
    by_contra h
    exact Nat.find_min hex (show n' < Nat.find hex by omega) h
  have hPd₀ : Rg.Reach (Rg.next ((Rg.next ^ n') c)) d₀ := by
    rw [hPP]
    refine Rew.reach_of_pow (n := nd - Nat.find hex) ?_
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hnd]
  have hd₀Q : Rg.Reach d₀ Q :=
    Rew.left_mono hg₀ hd₀ hQ (by rw [hd₀r, hQr]; linarith [Rew.k_ge Rg])
  let D : Rew.Choice Rg :=
    { g₀ := g₀, hg₀ := hg₀, c := c, Pm := (Rg.next ^ n') c, Qm := Rg.next.symm Q,
      hc := hc, hcPm := Rew.reach_pow c n', hPmrow := Rew.row_pow n' c, hQ := hQ',
      hQrow := hQmr, hPmQm := hPmQm,
      hPQ := by rw [hQQ]; exact Rew.reach_trans hPd₀ hd₀Q,
      hPQm := by rw [hPP]; exact hspec,
      hrow0 := by rw [hcr]; exact hi₀ }
  exact ⟨D.Pm, D.Qm, D.rewiring hS⟩
end RowGraph
end GNW.Five
end

-- === MOD 169: GNW.TorusTightVertexPf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
private lemma tv_vert_pow (n : ℕ) (c : D) : M.vert ((M.σ ^ n) c) = M.vert c := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]
  | succ n ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
private lemma tv_r_ne {o : D} (ho : o ∈ T.A) : M.α (M.rowPrev T.A o) ≠ o := by
  intro h
  apply T.hA.α_not_mem _ (T.hA.rowPrev_mem ho)
  rw [h]; exact ho
private lemma tv_vert_r {o : D} (ho : o ∈ T.A) : M.vert (M.α (M.rowPrev T.A o)) = M.vert o :=
  T.hA.head_rowPrev ho
private lemma tv_flow_o {o : D} (ho : o ∈ T.A) : M.flow T.A o = 1 := by
  simp [CMap.flow, ho, T.hA.α_not_mem o ho]
private lemma tv_flow_r {o : D} (ho : o ∈ T.A) : M.flow T.A (M.α (M.rowPrev T.A o)) = -1 := by
  have hiA := T.hA.rowPrev_mem ho
  simp [CMap.flow, hiA, T.hA.α_not_mem _ hiA]
private lemma tv_flow_zero {o c : D} (ho : o ∈ T.A) (hc : M.vert c = M.vert o) (h1 : c ≠ o)
    (h2 : c ≠ M.α (M.rowPrev T.A o)) : M.flow T.A c = 0 := by
  have n1 : c ∉ T.A := fun h => h1 (T.hA.out_unique h ho hc)
  have n2 : M.α c ∉ T.A := by
    intro h
    apply h2
    have e : M.α c = M.rowPrev T.A o := T.hA.eq_rowPrev ho h (by
      show M.vert (M.α (M.α c)) = M.vert o
      rw [M.α_α']; exact hc)
    rw [← e, M.α_α']
  simp [CMap.flow, n1, n2]
theorem vertex_struct_pf {o : D} (ho : o ∈ T.A) : ∃ m L : ℕ, 0 < m ∧ m < L ∧
    (M.σ ^ L) o = o ∧ (M.σ ^ m) o = M.α (M.rowPrev T.A o) ∧
    (∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j) ∧
    (∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c) ∧
    (∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z) := by
  classical
  have hex : ∃ n, 0 < n ∧ (M.σ ^ n) o = o :=
    ⟨orderOf M.σ, orderOf_pos M.σ, by rw [pow_orderOf_eq_one, Perm.one_apply]⟩
  obtain ⟨L, hL, hLmin⟩ : ∃ L, (0 < L ∧ (M.σ ^ L) o = o) ∧
      ∀ n, 0 < n → n < L → (M.σ ^ n) o ≠ o :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn hnL h => Nat.find_min hex hnL ⟨hn, h⟩⟩
  have hinj : ∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j := by
    have aux : ∀ i j, i < j → j < L → (M.σ ^ i) o = (M.σ ^ j) o → False := by
      intro i j hij hj h
      apply hLmin (j - i) (by omega) (by omega)
      apply (M.σ ^ i).injective
      rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega, h]
    intro i j hi hj h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (aux i j hij hj h).elim
    · exact hij
    · exact (aux j i hij hi h.symm).elim
  have hpow : ∀ k, (M.σ ^ (L * k)) o = o := by
    intro k
    induction k with
    | zero => rw [Nat.mul_zero, pow_zero, Perm.one_apply]
    | succ k ih => rw [show L * (k + 1) = L * k + L by ring, pow_add, Perm.mul_apply, hL.2, ih]
  have hcov : ∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c := by
    intro c hc
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff o c).1 hc.symm).exists_nat_pow_eq
    refine ⟨n % L, Nat.mod_lt _ hL.1, ?_⟩
    rw [← hn]
    conv_rhs => rw [← Nat.mod_add_div n L]
    rw [pow_add, Perm.mul_apply, hpow]
  obtain ⟨m, hmL, hm⟩ := hcov _ (tv_vert_r T ho)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      apply tv_r_ne T ho
      rw [← hm, h, pow_zero, Perm.one_apply]
    · exact h
  have hH0 : ∀ z, T.H (o, z) = T.lev o z + 1 := by
    intro z
    have e := T.H_σ (M.σ.symm o) z
    rw [Equiv.apply_symm_apply, tv_flow_o T ho] at e
    exact e
  have hH : ∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) =
      if j < m then T.lev o z + 1 else T.lev o z := by
    intro j
    induction j with
    | zero =>
      intro _ z
      rw [if_pos hm0, pow_zero, Perm.one_apply, hH0]
    | succ j ih =>
      intro hj z
      have e : T.H ((M.σ ^ (j + 1)) o, z) =
          T.H ((M.σ ^ j) o, z) + M.flow T.A ((M.σ ^ (j + 1)) o) := by
        rw [pow_succ', Perm.mul_apply]; exact T.H_σ _ z
      rw [e, ih (by omega) z]
      have hne : (M.σ ^ (j + 1)) o ≠ o := hLmin (j + 1) (by omega) hj
      by_cases hjm : j + 1 = m
      · have hr : (M.σ ^ (j + 1)) o = M.α (M.rowPrev T.A o) := by rw [hjm, hm]
        rw [hr, tv_flow_r T ho, if_pos (by omega : j < m), if_neg (by omega : ¬ (j + 1 < m))]
        ring
      · have hnr : (M.σ ^ (j + 1)) o ≠ M.α (M.rowPrev T.A o) := by
          intro h
          apply hjm
          rw [← hm] at h
          exact hinj _ _ hj hmL h
        rw [tv_flow_zero T ho (tv_vert_pow _ _) hne hnr, add_zero]
        by_cases h1 : j + 1 < m
        · rw [if_pos (by omega : j < m), if_pos h1]
        · rw [if_neg (by omega : ¬ j < m), if_neg h1]
  exact ⟨m, L, hm0, hmL, hL.2, hm, hinj, hcov, hH⟩
theorem H_step_pf {c c' : D} (h : M.vert c = M.vert c') (z : ℤ × ℤ) :
    T.H (c', z) ≤ T.H (c, z) + 1 ∧
    (T.H (c', z) = T.H (c, z) + 1 → ∃ o ∈ T.A, M.vert o = M.vert c ∧ T.H (c, z) = T.lev o z) := by
  by_cases hex : ∃ o ∈ T.A, M.vert o = M.vert c
  · obtain ⟨o, ho, hoc⟩ := hex
    obtain ⟨m, L, -, -, -, -, -, hcov, hH⟩ := T.vertex_struct_pf ho
    have key : ∀ d, M.vert d = M.vert o →
        T.H (d, z) = T.lev o z ∨ T.H (d, z) = T.lev o z + 1 := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := hcov d hd
      rw [hH j hj z]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have k1 := key c hoc.symm
    have k2 := key c' (h.symm.trans hoc.symm)
    refine ⟨by omega, fun he => ⟨o, ho, hoc, by omega⟩⟩
  · push_neg at hex
    have hflow : ∀ e, M.vert e = M.vert c → M.flow T.A e = 0 := by
      intro e he
      have n1 : e ∉ T.A := fun h' => hex e h' he
      have n2 : M.α e ∉ T.A := by
        intro h'
        obtain ⟨d, hd, hdv⟩ := (T.hA.exists_head_iff (M.vert c)).1 ⟨M.α e, h', by
          show M.vert (M.α (M.α e)) = M.vert c
          rw [M.α_α']; exact he⟩
        exact hex d hd hdv
      simp [CMap.flow, n1, n2]
    have hconst : ∀ n : ℕ, T.H ((M.σ ^ n) c, z) = T.H (c, z) := by
      intro n
      induction n with
      | zero => rw [pow_zero, Perm.one_apply]
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, T.H_σ, ih,
          hflow (M.σ ((M.σ ^ n) c)) (by rw [M.vert_σ, tv_vert_pow]), add_zero]
    obtain ⟨n, hn⟩ := ((M.vert_eq_iff c c').1 h).exists_nat_pow_eq
    rw [← hn, hconst n]
    exact ⟨by omega, fun h' => by exfalso; omega⟩
theorem lev_rowNext_pf {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lev (M.rowNext T.A o) (z + τ.ω o) = T.lev o z := by
  have ho'' := T.hA.rowNext_mem ho
  obtain ⟨m, L, -, hmL, -, hm, -, -, hH⟩ := T.vertex_struct_pf ho''
  rw [T.hA.rowPrev_rowNext ho] at hm
  have h1 := hH m hmL (z + τ.ω o)
  rw [if_neg (lt_irrefl m), hm] at h1
  rw [← h1]
  show T.H (M.α o, z + τ.ω o) = T.H (M.σ.symm o, z)
  apply T.H_face
  · rw [Equiv.apply_symm_apply]
    exact M.face_φ o
  · rw [Equiv.apply_symm_apply]
    have hg : T.G (M.σ (M.α o)) = T.G o + τ.ω o := T.hG o
    rw [hg]
    abel
theorem not_g_of_hi_pf {q : D × ℤ × ℤ} (h : T.hi q ≤ 0) : ¬ T.g q := by
  unfold g
  rintro (h1 | h1)
  · linarith [T.lo_le_hi q]
  · linarith [T.lo_le_hi_α' q]
theorem g_of_lo_pf {q : D × ℤ × ℤ} (h : 0 < T.lo q) : T.g q := Or.inl h
theorem g_α_pf (q : D × ℤ × ℤ) : T.g (τ.cover.α q) ↔ T.g q := by
  unfold g
  rw [τ.cover.α_α]
  exact Or.comm
theorem g_out_pf {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : T.g (o, z) := by
  obtain ⟨ho, -, hhi⟩ := hx
  have e : T.lo (M.α o, z + τ.ω o) = T.P (Sum.inl o) + det z T.Y := by
    show T.P (M.vIn T.A (M.head o)) +
        det (z + τ.ω o - M.nodeVolt τ.ω (M.vIn T.A (M.head o))) T.Y = _
    rw [T.hA.vIn_head ho]
    show T.P (Sum.inl o) + det (z + τ.ω o - τ.ω o) T.Y = _
    rw [add_sub_cancel_right]
  refine Or.inr ?_
  show 0 < T.lo (M.α o, z + τ.ω o)
  rw [e, ← T.hi_of_mem ho]
  exact hhi
theorem not_g_in_pf {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : ¬ T.g (M.α (M.rowPrev T.A o), z) := by
  obtain ⟨ho, hlo, -⟩ := hx
  have hiA := T.hA.rowPrev_mem ho
  have e1 : T.lo (M.α (M.rowPrev T.A o), z) = T.lo (o, z) :=
    T.lo_of_vert (tv_vert_r T ho) z
  have e2 : τ.cover.α (M.α (M.rowPrev T.A o), z) =
      (M.rowPrev T.A o, z - τ.ω (M.rowPrev T.A o)) := by
    simp only [cover_α_apply, CMap.α_α', τ.ω_α, sub_eq_add_neg]
  have h2 := T.lo_le_hi (M.rowPrev T.A o, z - τ.ω (M.rowPrev T.A o))
  rw [T.hi_of_mem hiA] at h2
  have hlo' := hlo
  rw [T.lo_of_mem ho] at hlo'
  unfold g
  rw [e1, e2]
  rintro (h | h) <;> linarith
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 170: GNW.TorusTightVertex ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem vertex_struct {o : D} (ho : o ∈ T.A) : ∃ m L : ℕ, 0 < m ∧ m < L ∧
    (M.σ ^ L) o = o ∧ (M.σ ^ m) o = M.α (M.rowPrev T.A o) ∧
    (∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j) ∧
    (∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c) ∧
    (∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z) :=
  T.vertex_struct_pf ho
theorem H_step {c c' : D} (h : M.vert c = M.vert c') (z : ℤ × ℤ) :
    T.H (c', z) ≤ T.H (c, z) + 1 ∧
    (T.H (c', z) = T.H (c, z) + 1 → ∃ o ∈ T.A, M.vert o = M.vert c ∧ T.H (c, z) = T.lev o z) :=
  T.H_step_pf h z
theorem lev_rowNext {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.lev (M.rowNext T.A o) (z + τ.ω o) = T.lev o z :=
  T.lev_rowNext_pf ho z
theorem not_g_of_hi {q : D × ℤ × ℤ} (h : T.hi q ≤ 0) : ¬ T.g q :=
  T.not_g_of_hi_pf h
theorem g_of_lo {q : D × ℤ × ℤ} (h : 0 < T.lo q) : T.g q :=
  T.g_of_lo_pf h
theorem g_α (q : D × ℤ × ℤ) : T.g (τ.cover.α q) ↔ T.g q :=
  T.g_α_pf q
theorem g_out {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : T.g (o, z) :=
  T.g_out_pf hx
theorem not_g_in {o : D} {z : ℤ × ℤ} (hx : T.IsX o z) : ¬ T.g (M.α (M.rowPrev T.A o), z) :=
  T.not_g_in_pf hx
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 171: GNW.TorusTightLiftPf ===
section
open Equiv Function
open Fin.NatCast
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
private lemma liftPf_ivt (a : ℕ → ℤ) (ha : ∀ k, a (k + 1) ≤ a k + 1) (u : ℤ) (h0 : a 0 ≤ u) :
    ∀ m, u < a m → ∃ k < m, a k = u ∧ a (k + 1) = a k + 1 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    by_cases hm : u < a m
    · obtain ⟨k, hk, h1, h2⟩ := ih hm
      exact ⟨k, by omega, h1, h2⟩
    · have := ha m
      exact ⟨m, by omega, by omega, by omega⟩
private lemma liftPf_det_smul (x y : ℤ × ℤ) (s : ℤ) : det x (s • y) = s * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem exists_lev_pf (v : ℤ) : ∃ o ∈ T.A, ∃ z : ℤ × ℤ, T.lev o z = v := by
  obtain ⟨n, S, hS⟩ := T.hsurj
  have hN : 0 < det (τ.cls T.A) T.Y := T.hN
  obtain ⟨inN, hinN⟩ : ∃ f : ℕ → D, ∀ k, f k = S.inC (k : Fin (n + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨outN, houtN⟩ : ∃ f : ℕ → D, ∀ k, f k = S.outC (k : Fin (n + 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hz⟩ : ∃ f : ℕ → ℤ × ℤ, ∀ k, f k = ∑ j ∈ Finset.range k,
      (T.G (M.σ (inN (j + 1))) - T.G (M.σ (outN j))) := ⟨_, fun _ => rfl⟩
  have hz0 : z 0 = 0 := by rw [hz]; simp
  have hzs : ∀ k, z (k + 1) = z k + (T.G (M.σ (inN (k + 1))) - T.G (M.σ (outN k))) := by
    intro k; rw [hz, hz, Finset.sum_range_succ]
  have hzY : z (n + 1) = T.Y := by
    rw [← hS, τ.curveCls_eq_sumG S T.hG, hz, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hinN, houtN, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
  have hin0 : inN (n + 1) = inN 0 := by
    rw [hinN, hinN, Fin.natCast_self, Nat.cast_zero]
  have hvert : ∀ k, M.vert (inN k) = M.vert (outN k) := fun k => by
    rw [hinN, houtN]; exact (M.vert_eq_iff _ _).2 (S.same_vertex _)
  have hface : ∀ k, T.H (outN k, z k) = T.H (inN (k + 1), z (k + 1)) := by
    intro k
    apply T.H_face
    · have h := S.same_face (k : Fin (n + 1))
      rw [hinN, houtN, Nat.cast_succ]
      exact h
    · rw [hzs]; abel
  obtain ⟨a, ha⟩ : ∃ f : ℕ → ℤ, ∀ k, f k = T.H (inN k, z k) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ k, a (k + 1) ≤ a k + 1 := by
    intro k
    rw [ha, ha, ← hface]
    exact (T.H_step (hvert k) (z k)).1
  have hrise : ∀ k, a (k + 1) = a k + 1 → ∃ o ∈ T.A, T.lev o (z k) = a k := by
    intro k hk
    rw [ha, ha, ← hface] at hk
    obtain ⟨o, ho, -, he⟩ := (T.H_step (hvert k) (z k)).2 hk
    exact ⟨o, ho, by rw [ha, he]⟩
  have hwrap : a (n + 1) = a 0 + det (τ.cls T.A) T.Y := by
    rw [ha, ha, hin0, hzY, hz0, ← T.H_shift, zero_add]
  have hall : ∀ u, a 0 ≤ u → u < a 0 + det (τ.cls T.A) T.Y →
      ∃ o ∈ T.A, ∃ w : ℤ × ℤ, T.lev o w = u := by
    intro u h0 h1
    obtain ⟨k, -, hk1, hk2⟩ := liftPf_ivt a hstep u h0 (n + 1) (by rw [hwrap]; exact h1)
    obtain ⟨o, ho, hl⟩ := hrise k hk2
    exact ⟨o, ho, z k, hl.trans hk1⟩
  have hr0 := Int.emod_nonneg (v - a 0) hN.ne'
  have hr1 := Int.emod_lt_of_pos (v - a 0) hN
  obtain ⟨o, ho, w, hw⟩ := hall (a 0 + (v - a 0) % det (τ.cls T.A) T.Y)
    (by linarith) (by linarith)
  refine ⟨o, ho, w + ((v - a 0) / det (τ.cls T.A) T.Y) • T.Y, ?_⟩
  rw [T.lev_shift, liftPf_det_smul, hw]
  have := Int.emod_def (v - a 0) (det (τ.cls T.A) T.Y)
  linear_combination this
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 172: GNW.TorusTightLift ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem exists_lev (v : ℤ) : ∃ o ∈ T.A, ∃ z : ℤ × ℤ, T.lev o z = v :=
  T.exists_lev_pf v
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 173: GNW.TorusTightRowsPf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
lemma rowsPf_iter_mem {d : D} (hd : d ∈ T.A) (j : ℕ) : (M.rowNext T.A)^[j] d ∈ T.A := by
  induction j with
  | zero => simpa using hd
  | succ j ih => rw [Function.iterate_succ_apply']; exact T.hA.rowNext_mem ih
lemma rowsPf_periodic {d : D} (hd : d ∈ T.A) : d ∈ periodicPts (M.rowNext T.A) := by
  let σA : Equiv.Perm {x // x ∈ T.A} :=
    { toFun := fun x => ⟨M.rowNext T.A x, T.hA.rowNext_mem x.2⟩
      invFun := fun x => ⟨M.rowPrev T.A x, T.hA.rowPrev_mem x.2⟩
      left_inv := fun x => Subtype.ext (T.hA.rowPrev_rowNext x.2)
      right_inv := fun x => Subtype.ext (T.hA.rowNext_rowPrev x.2) }
  have hpow : ∀ n : ℕ, ∀ x : {x // x ∈ T.A}, ((σA ^ n) x : D) = (M.rowNext T.A)^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  refine ⟨orderOf σA, orderOf_pos σA, ?_⟩
  have h := hpow (orderOf σA) ⟨d, hd⟩
  rw [pow_orderOf_eq_one] at h
  exact h.symm
lemma rowsPf_L_pos {d : D} (hd : d ∈ T.A) : 0 < minimalPeriod (M.rowNext T.A) d :=
  minimalPeriod_pos_of_mem_periodicPts (T.rowsPf_periodic hd)
lemma rowsPf_iter_eq_of_mod (d : D) {m n : ℕ}
    (h : m % minimalPeriod (M.rowNext T.A) d = n % minimalPeriod (M.rowNext T.A) d) :
    (M.rowNext T.A)^[m] d = (M.rowNext T.A)^[n] d := by
  rw [← iterate_mod_minimalPeriod_eq (n := m), h, iterate_mod_minimalPeriod_eq]
lemma rowsPf_mem_orb {d e : D} :
    e ∈ M.orb T.A d ↔ e ∈ T.A ∧ ∃ k : ℕ, (M.rowNext T.A)^[k] d = e := by
  classical
  simp only [orb, Finset.mem_filter]
lemma rowsPf_self_mem {d : D} (hd : d ∈ T.A) : d ∈ M.orb T.A d :=
  T.rowsPf_mem_orb.2 ⟨hd, 0, rfl⟩
lemma rowsPf_orb_eq {d : D} (hd : d ∈ T.A) :
    M.orb T.A d = (Finset.range (minimalPeriod (M.rowNext T.A) d)).image
      (fun j => (M.rowNext T.A)^[j] d) := by
  ext e
  rw [T.rowsPf_mem_orb, Finset.mem_image]
  constructor
  · rintro ⟨_, k, rfl⟩
    exact ⟨k % _, Finset.mem_range.2 (Nat.mod_lt _ (T.rowsPf_L_pos hd)),
      iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨T.rowsPf_iter_mem hd j, j, rfl⟩
lemma rowsPf_sum_period {d : D} (hd : d ∈ T.A) :
    ∑ j ∈ Finset.range (minimalPeriod (M.rowNext T.A) d), τ.ω ((M.rowNext T.A)^[j] d) = T.p := by
  rw [← T.hcyc d hd, T.rowsPf_orb_eq hd, Finset.sum_image]
  intro i hi j hj hij
  exact iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij
lemma rowsPf_orb_eq_of_mem {c x : D} (hc : c ∈ T.A) (hx : x ∈ M.orb T.A c) :
    M.orb T.A x = M.orb T.A c := by
  rw [T.rowsPf_mem_orb] at hx
  obtain ⟨_, k, hk⟩ := hx
  ext e
  rw [T.rowsPf_mem_orb, T.rowsPf_mem_orb]
  constructor
  · rintro ⟨he, m, rfl⟩
    exact ⟨he, m + k, by rw [Function.iterate_add_apply, hk]⟩
  · rintro ⟨he, m, rfl⟩
    refine ⟨he, m + (k + 1) * minimalPeriod (M.rowNext T.A) c - k, ?_⟩
    have hL := T.rowsPf_L_pos hc
    rw [← hk, ← Function.iterate_add_apply]
    apply T.rowsPf_iter_eq_of_mod
    have e1 : m + (k + 1) * minimalPeriod (M.rowNext T.A) c - k + k =
        m + (k + 1) * minimalPeriod (M.rowNext T.A) c := by
      have : k + 1 ≤ (k + 1) * minimalPeriod (M.rowNext T.A) c :=
        Nat.le_mul_of_pos_right _ hL
      omega
    rw [e1, Nat.add_mul_mod_self_right]
public noncomputable def rowsPf_nx (q : D × ℤ × ℤ) : D × ℤ × ℤ := (M.rowNext T.A q.1, q.2 + τ.ω q.1)
public noncomputable def rowsPf_S (o : D) (j : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.range j, τ.ω ((M.rowNext T.A)^[i] o)
lemma rowsPf_nx_iter (j : ℕ) (q : D × ℤ × ℤ) :
    T.rowsPf_nx^[j] q = ((M.rowNext T.A)^[j] q.1, q.2 + T.rowsPf_S q.1 j) := by
  induction j with
  | zero => simp [rowsPf_S]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [rowsPf_nx, rowsPf_S, Function.iterate_succ_apply', Finset.sum_range_succ, add_assoc]
lemma rowsPf_nx_iter_mem {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    (T.rowsPf_nx^[j] q).1 ∈ T.A := by
  rw [rowsPf_nx_iter]
  exact T.rowsPf_iter_mem hq j
lemma rowsPf_nx_period {o : D} (ho : o ∈ T.A) (z : ℤ × ℤ) :
    T.rowsPf_nx^[minimalPeriod (M.rowNext T.A) o] (o, z) = (o, z + T.p) := by
  rw [rowsPf_nx_iter]
  simp only [rowsPf_S]
  rw [iterate_minimalPeriod, T.rowsPf_sum_period ho]
lemma rowsPf_nx_period_mul {o : D} (ho : o ∈ T.A) (c : ℕ) (z : ℤ × ℤ) :
    T.rowsPf_nx^[c * minimalPeriod (M.rowNext T.A) o] (o, z) = (o, z + (c : ℤ) • T.p) := by
  induction c generalizing z with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, T.rowsPf_nx_period ho, ih]
    congr 1
    push_cast
    rw [add_smul, one_smul]
    abel
lemma rowsPf_lev_iter {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    T.lev (T.rowsPf_nx^[j] q).1 (T.rowsPf_nx^[j] q).2 = T.lev q.1 q.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (T.lev_rowNext (T.rowsPf_nx_iter_mem hq j) _).trans ih
lemma rowsPf_lo_nx {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) : T.lo (T.rowsPf_nx q) = T.hi q := by
  obtain ⟨o, z⟩ := q
  simp only [rowsPf_nx]
  rw [T.lo_of_mem (T.hA.rowNext_mem hq), T.hA.rowPrev_rowNext hq, T.hi_of_mem hq,
    add_sub_cancel_right]
lemma rowsPf_hi_mono {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) (j : ℕ) :
    T.hi q ≤ T.hi (T.rowsPf_nx^[j] q) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    calc T.hi q ≤ T.hi (T.rowsPf_nx^[j] q) := ih
      _ = T.lo (T.rowsPf_nx (T.rowsPf_nx^[j] q)) := (T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq j)).symm
      _ ≤ _ := T.lo_le_hi _
lemma rowsPf_lo_ge {q : D × ℤ × ℤ} (hq : q.1 ∈ T.A) {m : ℕ} (hm : 1 ≤ m) :
    T.hi q ≤ T.lo (T.rowsPf_nx^[m] q) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply', T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq m')]
  exact T.rowsPf_hi_mono hq m'
lemma rowsPf_eq_of_common {q₀ : D × ℤ × ℤ} (h₀ : q₀.1 ∈ T.A) {a b : ℕ}
    (h₁ : T.IsX (T.rowsPf_nx^[a] q₀).1 (T.rowsPf_nx^[a] q₀).2)
    (h₂ : T.IsX (T.rowsPf_nx^[b] q₀).1 (T.rowsPf_nx^[b] q₀).2) :
    T.rowsPf_nx^[a] q₀ = T.rowsPf_nx^[b] q₀ := by
  wlog hab : a ≤ b generalizing a b with H
  · exact (H h₂ h₁ (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rfl
  · exfalso
    have hge := T.rowsPf_lo_ge (T.rowsPf_nx_iter_mem h₀ a) (m := c) hc
    rw [← Function.iterate_add_apply, add_comm c a] at hge
    have hx1 : 0 < T.hi (T.rowsPf_nx^[a] q₀) := h₁.2.2
    have hx2 : T.lo (T.rowsPf_nx^[a + c] q₀) ≤ 0 := h₂.2.1
    omega
public noncomputable def rowsPf_k : ℕ := (T.A.image (M.orb T.A)).card
lemma rowsPf_filter_orb {c : D} (hc : c ∈ T.A) :
    T.A.filter (fun x => M.orb T.A x = M.orb T.A c) = M.orb T.A c := by
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    rw [← h]
    exact T.rowsPf_self_mem hx
  · intro hx
    exact ⟨(T.rowsPf_mem_orb.1 hx).1, T.rowsPf_orb_eq_of_mem hc hx⟩
lemma rowsPf_cls : τ.cls T.A = T.rowsPf_k • T.p := by
  unfold rowsPf_k TorusCoords.cls
  rw [← Finset.sum_const]
  symm
  apply Finset.sum_image'
  intro c hc
  rw [T.rowsPf_filter_orb hc, T.hcyc c hc]
lemma rowsPf_det_smul (c : ℤ) (x y : ℤ × ℤ) : det (c • x) y = c * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma rowsPf_det_cls (w : ℤ × ℤ) : det (τ.cls T.A) w = (T.rowsPf_k : ℤ) * det T.p w := by
  rw [T.rowsPf_cls, ← natCast_zsmul, rowsPf_det_smul]
lemma rowsPf_k_pos : 0 < (T.rowsPf_k : ℤ) := by
  have h := T.hN
  rw [rowsPf_det_cls] at h
  have := T.hpY
  rcases Nat.eq_zero_or_pos T.rowsPf_k with h0 | h0
  · rw [h0] at h
    simp at h
  · exact_mod_cast h0
public noncomputable def rowsPf_res (o : D) : ℤ := T.lev o 0 % (T.rowsPf_k : ℤ)
lemma rowsPf_lev_mod (o : D) (z : ℤ × ℤ) : T.lev o z % (T.rowsPf_k : ℤ) = T.rowsPf_res o := by
  have h := T.lev_shift o 0 z
  rw [zero_add, rowsPf_det_cls] at h
  rw [h, rowsPf_res, Int.add_mul_emod_self_left]
lemma rowsPf_res_rowNext {o : D} (ho : o ∈ T.A) :
    T.rowsPf_res (M.rowNext T.A o) = T.rowsPf_res o := by
  rw [← T.rowsPf_lev_mod (M.rowNext T.A o) (0 + τ.ω o), T.lev_rowNext ho, rowsPf_lev_mod]
lemma rowsPf_res_iter {o : D} (ho : o ∈ T.A) (j : ℕ) :
    T.rowsPf_res ((M.rowNext T.A)^[j] o) = T.rowsPf_res o := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', T.rowsPf_res_rowNext (T.rowsPf_iter_mem ho j), ih]
lemma rowsPf_res_orb {o e : D} (ho : o ∈ T.A) (he : e ∈ M.orb T.A o) :
    T.rowsPf_res e = T.rowsPf_res o := by
  obtain ⟨_, k, rfl⟩ := T.rowsPf_mem_orb.1 he
  exact T.rowsPf_res_iter ho k
public noncomputable def rowsPf_lab (C : Finset D) : ℤ :=
  open Classical in
  if h : ∃ d ∈ T.A, M.orb T.A d = C then T.rowsPf_res (Classical.choose h) else 0
lemma rowsPf_lab_orb {d : D} (hd : d ∈ T.A) : T.rowsPf_lab (M.orb T.A d) = T.rowsPf_res d := by
  have h : ∃ d' ∈ T.A, M.orb T.A d' = M.orb T.A d := ⟨d, hd, rfl⟩
  unfold rowsPf_lab
  rw [dif_pos h]
  obtain ⟨hc, hco⟩ := Classical.choose_spec h
  generalize Classical.choose h = c at hc hco ⊢
  have hmem : c ∈ M.orb T.A d := by
    rw [← hco]
    exact T.rowsPf_self_mem hc
  exact T.rowsPf_res_orb hd hmem
lemma rowsPf_injOn : Set.InjOn T.rowsPf_lab (T.A.image (M.orb T.A) : Set (Finset D)) := by
  apply Finset.card_image_iff.mp
  apply le_antisymm Finset.card_image_le
  have hsub : Finset.Ico (0 : ℤ) T.rowsPf_k ⊆ (T.A.image (M.orb T.A)).image T.rowsPf_lab := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨o, ho, z, hz⟩ := T.exists_lev r
    rw [Finset.mem_image]
    refine ⟨M.orb T.A o, Finset.mem_image_of_mem _ ho, ?_⟩
    rw [T.rowsPf_lab_orb ho, ← T.rowsPf_lev_mod o z, hz, Int.emod_eq_of_lt hr.1 hr.2]
  have h := Finset.card_le_card hsub
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at h
  exact h
lemma rowsPf_same_orb {o₁ o₂ : D} (h₁ : o₁ ∈ T.A) (h₂ : o₂ ∈ T.A) {z₁ z₂ : ℤ × ℤ}
    (h : T.lev o₁ z₁ = T.lev o₂ z₂) : ∃ j, (M.rowNext T.A)^[j] o₁ = o₂ := by
  have hres : T.rowsPf_res o₁ = T.rowsPf_res o₂ := by
    rw [← T.rowsPf_lev_mod o₁ z₁, ← T.rowsPf_lev_mod o₂ z₂, h]
  have hlab : T.rowsPf_lab (M.orb T.A o₁) = T.rowsPf_lab (M.orb T.A o₂) := by
    rw [T.rowsPf_lab_orb h₁, T.rowsPf_lab_orb h₂, hres]
  have horb := T.rowsPf_injOn (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₁))
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h₂)) hlab
  have hmem : o₂ ∈ M.orb T.A o₁ := by
    rw [horb]
    exact T.rowsPf_self_mem h₂
  exact (T.rowsPf_mem_orb.1 hmem).2
lemma rowsPf_unique {o₁ o₂ : D} {z₁ z₂ : ℤ × ℤ} (h₁ : T.IsX o₁ z₁) (h₂ : T.IsX o₂ z₂)
    (hl : T.lev o₁ z₁ = T.lev o₂ z₂) : (o₁, z₁) = (o₂, z₂) := by
  have ho₁ : o₁ ∈ T.A := h₁.1
  have ho₂ : o₂ ∈ T.A := h₂.1
  obtain ⟨j, hj⟩ := T.rowsPf_same_orb ho₁ ho₂ hl
  have hiter : T.rowsPf_nx^[j] (o₁, z₁) = (o₂, z₁ + T.rowsPf_S o₁ j) := by
    rw [rowsPf_nx_iter, hj]
  have hlev : T.lev o₂ (z₁ + T.rowsPf_S o₁ j) = T.lev o₁ z₁ := by
    have h := T.rowsPf_lev_iter (q := (o₁, z₁)) ho₁ j
    rw [hiter] at h
    exact h
  have hw : det T.p (z₂ - (z₁ + T.rowsPf_S o₁ j)) = 0 := by
    have h := T.lev_shift o₂ (z₁ + T.rowsPf_S o₁ j) (z₂ - (z₁ + T.rowsPf_S o₁ j))
    rw [add_sub_cancel, rowsPf_det_cls, hlev, hl] at h
    have hk := T.rowsPf_k_pos
    have h0 : (T.rowsPf_k : ℤ) * det T.p (z₂ - (z₁ + T.rowsPf_S o₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · exact h'
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero T.hp (V := z₂ - (z₁ + T.rowsPf_S o₁ j)) (by
    simp only [det] at hw
    simp only [Lattice.det]
    linarith)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, s = a - b := ⟨s.toNat, (-s).toNat, (Int.toNat_sub_toNat_neg s).symm⟩
  have e1 : T.rowsPf_nx^[b * minimalPeriod (M.rowNext T.A) o₁] (o₁, z₁ - (b : ℤ) • T.p) =
      (o₁, z₁) := by
    rw [T.rowsPf_nx_period_mul ho₁, sub_add_cancel]
  have e2 : T.rowsPf_nx^[j + a * minimalPeriod (M.rowNext T.A) o₁] (o₁, z₁ - (b : ℤ) • T.p) =
      (o₂, z₂) := by
    rw [Function.iterate_add_apply, T.rowsPf_nx_period_mul ho₁, rowsPf_nx_iter]
    simp only
    rw [hj]
    congr 1
    have hz : z₂ = (z₂ - (z₁ + T.rowsPf_S o₁ j)) + (z₁ + T.rowsPf_S o₁ j) := by abel
    rw [hz, hs, hab, sub_smul]
    abel
  rw [← e1, ← e2]
  exact T.rowsPf_eq_of_common ho₁ (by rw [e1]; exact h₁) (by rw [e2]; exact h₂)
lemma rowsPf_exists (v : ℤ) : ∃ q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v := by
  obtain ⟨o, ho, z, hz⟩ := T.exists_lev v
  have hpY := T.hpY
  have hhi0 : T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p) ≤ 0 := by
    rw [sub_eq_add_neg, T.hi_shift, det_neg_left, rowsPf_det_smul]
    have h3 : T.hi (o, z) ≤ ((T.hi (o, z)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((T.hi (o, z)).toNat : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hlev0 : T.lev o (z - ((T.hi (o, z)).toNat : ℤ) • T.p) = v := by
    have hd : det T.p (-(((T.hi (o, z)).toNat : ℤ) • T.p)) = 0 := by
      simp only [det, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [sub_eq_add_neg, T.lev_shift, rowsPf_det_cls, hz, hd, mul_zero, add_zero]
  have hq0 : (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p).1 ∈ T.A := ho
  have hex : ∃ j, 0 < T.hi (T.rowsPf_nx^[j] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) := by
    refine ⟨(1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat *
      minimalPeriod (M.rowNext T.A) o, ?_⟩
    rw [T.rowsPf_nx_period_mul ho, T.hi_shift, rowsPf_det_smul]
    have h3 : 1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p) ≤
        ((1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((1 - T.hi (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)).toNat : ℤ) :=
      Int.natCast_nonneg _
    nlinarith
  obtain ⟨j₀, hj₀, hmin⟩ : ∃ j₀, 0 < T.hi (T.rowsPf_nx^[j₀] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) ∧
      ∀ m < j₀, ¬ 0 < T.hi (T.rowsPf_nx^[m] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hj₀ne : j₀ ≠ 0 := by
    rintro rfl
    exact absurd hhi0 (not_le.2 hj₀)
  obtain ⟨j, rfl⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
  refine ⟨T.rowsPf_nx^[j + 1] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p),
    ⟨T.rowsPf_nx_iter_mem hq0 (j + 1), ?_, hj₀⟩, ?_⟩
  · show T.lo (T.rowsPf_nx^[j + 1] (o, z - ((T.hi (o, z)).toNat : ℤ) • T.p)) ≤ 0
    rw [Function.iterate_succ_apply', T.rowsPf_lo_nx (T.rowsPf_nx_iter_mem hq0 j)]
    exact not_lt.1 (hmin j (by omega))
  · rw [T.rowsPf_lev_iter hq0 (j + 1)]
    exact hlev0
theorem existsUnique_X_pf (v : ℤ) : ∃! q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v := by
  obtain ⟨q, hq⟩ := T.rowsPf_exists v
  exact ⟨q, hq, fun q' hq' => T.rowsPf_unique hq'.1 hq.1 (hq'.2.trans hq.2.symm)⟩
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 174: GNW.TorusTightRows ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem existsUnique_X (v : ℤ) : ∃! q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v :=
  T.existsUnique_X_pf v
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 175: GNW.TorusTightStripPf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
private lemma strip_two (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide
private lemma strip_ind_xor (p q : Prop) [Decidable p] [Decidable q] [Decidable (¬(p ↔ q))] :
    (if ¬(p ↔ q) then (1 : ZMod 2) else 0) = (if p then 1 else 0) + (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q
  · have h : ¬¬(p ↔ q) := fun h => h (iff_of_true hp hq)
    rw [if_neg h, if_pos hp, if_pos hq]
    exact (strip_two 1).symm
  · have h : ¬(p ↔ q) := fun h => hq (h.1 hp)
    rw [if_pos h, if_pos hp, if_neg hq, add_zero]
  · have h : ¬(p ↔ q) := fun h => hp (h.2 hq)
    rw [if_pos h, if_neg hp, if_pos hq, zero_add]
  · have h : ¬¬(p ↔ q) := fun h => h (iff_of_false hp hq)
    rw [if_neg h, if_neg hp, if_neg hq, add_zero]
private lemma strip_tele (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f j + f (j + 1)) = f 0 + f n := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact (strip_two _).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    linear_combination strip_two (f n)
private lemma strip_card_odd (b : ℕ → Prop) (n : ℕ) (hb0 : b 0) (hbn : ¬ b n) (S : Finset ℕ)
    (hS : ∀ j, j ∈ S ↔ j < n ∧ ¬(b j ↔ b (j + 1))) : ((S.card : ℕ) : ZMod 2) = 1 := by
  classical
  have hSe : S = (Finset.range n).filter fun j => ¬(b j ↔ b (j + 1)) := by
    ext j; simp [hS]
  subst hSe
  rw [Finset.natCast_card_filter]
  calc ∑ j ∈ Finset.range n, (if ¬(b j ↔ b (j + 1)) then (1 : ZMod 2) else 0)
      = ∑ j ∈ Finset.range n, ((fun i => if b i then (1 : ZMod 2) else 0) j +
          (fun i => if b i then (1 : ZMod 2) else 0) (j + 1)) :=
        Finset.sum_congr rfl fun j _ => strip_ind_xor _ _
    _ = (fun i => if b i then (1 : ZMod 2) else 0) 0 +
          (fun i => if b i then (1 : ZMod 2) else 0) n := strip_tele _ n
    _ = 1 := by simp [hb0, hbn]
private lemma strip_face_even (Fc : M.Face) (K : ℤ × ℤ) (S : Finset D)
    (hS : ∀ e, e ∈ S ↔ M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e))) :
    ((S.card : ℕ) : ZMod 2) = 0 := by
  classical
  have hSe : S = Finset.univ.filter fun e =>
      M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e)) := by
    ext e; simp [hS]
  subst hSe
  rw [Finset.natCast_card_filter]
  have h1 : ∀ e : D, (if (M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e)))
      then (1 : ZMod 2) else 0) =
      (if M.face e = Fc then (if T.g (M.σ.symm e, K + T.G e) then (1 : ZMod 2) else 0) else 0) +
      (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    intro e
    by_cases hf : M.face e = Fc
    · rw [if_pos hf, if_pos hf]
      exact (if_congr (and_iff_right hf) rfl rfl).trans (strip_ind_xor _ _)
    · have h : ¬(M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e))) :=
        fun h => hf h.1
      rw [if_neg h, if_neg hf, if_neg hf, add_zero]
  have h2 : ∀ e : D,
      (if M.face (M.φ e) = Fc then
        (if T.g (M.σ.symm (M.φ e), K + T.G (M.φ e)) then (1 : ZMod 2) else 0) else 0) =
      (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    intro e
    have hs : M.σ.symm (M.φ e) = M.α e := by
      rw [M.φ_apply, Equiv.symm_apply_apply]
    have hgα : T.g (M.σ.symm (M.φ e), K + T.G (M.φ e)) ↔ T.g (e, K + T.G e) := by
      rw [hs, T.hG, ← add_assoc]
      exact T.g_α (e, K + T.G e)
    rw [M.face_φ]
    by_cases hf : M.face e = Fc
    · rw [if_pos hf, if_pos hf]
      by_cases hg : T.g (e, K + T.G e)
      · rw [if_pos (hgα.2 hg), if_pos hg]
      · rw [if_neg (fun h => hg (hgα.1 h)), if_neg hg]
    · rw [if_neg hf, if_neg hf]
  have h3 : ∑ e, (if M.face e = Fc then
        (if T.g (M.σ.symm e, K + T.G e) then (1 : ZMod 2) else 0) else 0) =
      ∑ e, (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    rw [← Equiv.sum_comp M.φ]
    exact Finset.sum_congr rfl fun e _ => h2 e
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib, h3]
  exact strip_two _
private lemma strip_vert_pow (j : ℕ) (d : D) : M.vert ((M.σ ^ j) d) = M.vert d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]
private lemma strip_pow_succ (j : ℕ) (d : D) : (M.σ ^ (j + 1)) d = M.σ ((M.σ ^ j) d) := by
  rw [pow_succ', Perm.mul_apply]
private lemma strip_change_X {c : D} {w : ℤ × ℤ} (h : ¬(T.g (c, w) ↔ T.g (M.σ c, w))) :
    ∃ o₂ ∈ T.A, M.vert o₂ = M.vert c ∧ T.IsX o₂ w := by
  have hlo : T.lo (c, w) ≤ 0 := by
    by_contra hlo
    push_neg at hlo
    exact h ⟨fun _ => T.g_of_lo (by rw [T.lo_σ]; exact hlo), fun _ => T.g_of_lo hlo⟩
  have hhi : 0 < T.hi (c, w) := by
    by_contra hhi
    push_neg at hhi
    exact h ⟨fun h1 => absurd h1 (T.not_g_of_hi hhi),
      fun h1 => absurd h1 (T.not_g_of_hi (by rw [T.hi_σ]; exact hhi))⟩
  rcases hv : M.vOut T.A (M.vert c) with o₂ | u
  · obtain ⟨ho₂, hvo⟩ := vOut_spec hv
    refine ⟨o₂, ho₂, hvo, ho₂, ?_, ?_⟩
    · rw [T.lo_of_vert hvo]; exact hlo
    · rw [T.hi_of_vert hvo]; exact hhi
  · obtain ⟨rfl, -⟩ := vOut_eq_inr hv
    have hin : M.vIn T.A (M.vert c) = Sum.inr (M.vert c) := T.hA.vIn_eq_inr_iff_vOut.2 hv
    exfalso
    have hlh : T.lo (c, w) = T.hi (c, w) := by
      simp only [lo, hi, hin, hv]
      simp [nodeVolt]
    omega
private lemma strip_fiber {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1)
    (hneg : ¬ ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c'))
    {m L : ℕ} (hmL : m < L)
    (hinj : ∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j)
    (hsurj : ∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c)
    (hH : ∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z)
    (Cs : Finset ℕ)
    (hCs : ∀ j, j ∈ Cs ↔ j < m ∧ ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)))
    {j₀ : ℕ} (hj₀ : j₀ ∈ Cs) (Fib : Finset ℕ)
    (hFib : ∀ j, j ∈ Fib ↔ j ∈ Cs ∧ M.face ((M.σ ^ (j + 1)) o) = M.face ((M.σ ^ (j₀ + 1)) o) ∧
      z - T.G ((M.σ ^ (j + 1)) o) = z - T.G ((M.σ ^ (j₀ + 1)) o)) :
    ((Fib.card : ℕ) : ZMod 2) = 0 := by
  classical
  have hj₀m : j₀ < m := ((hCs j₀).1 hj₀).1
  have hHj₀ : T.H ((M.σ ^ j₀) o, z) = v + 1 := by
    rw [hH j₀ (by omega) z, if_pos hj₀m, hl]
  have hcard : Fib.card = (Finset.univ.filter fun e =>
      M.face e = M.face ((M.σ ^ (j₀ + 1)) o) ∧
        ¬(T.g (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) ↔
          T.g (e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e))).card := by
    refine Finset.card_bij (fun j _ => (M.σ ^ (j + 1)) o) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjC, hf, hG⟩ := (hFib j).1 hj
      obtain ⟨-, hch⟩ := (hCs j).1 hjC
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hf, ?_⟩
      have hK : z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G ((M.σ ^ (j + 1)) o) = z := by
        rw [← hG]; abel
      have hs : M.σ.symm ((M.σ ^ (j + 1)) o) = (M.σ ^ j) o := by
        rw [strip_pow_succ, Equiv.symm_apply_apply]
      rw [hK, hs]
      exact hch
    · intro a ha b hb hab
      have ha' := ((hCs a).1 ((hFib a).1 ha).1).1
      have hb' := ((hCs b).1 ((hFib b).1 hb).1).1
      have := hinj (a + 1) (b + 1) (by omega) (by omega) hab
      omega
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨-, hfe, hch⟩ := he
      have hσ : M.σ (M.σ.symm e) = e := Equiv.apply_symm_apply _ _
      have hch' : ¬(T.g (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) ↔
          T.g (M.σ (M.σ.symm e), z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) := by
        rw [hσ]; exact hch
      obtain ⟨o₂, ho₂, hvo₂, hxo₂⟩ := T.strip_change_X hch'
      have hHc : T.H (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v + 1 := by
        rw [← hHj₀]
        apply T.H_face
        · rw [hσ, hfe, strip_pow_succ]
        · rw [hσ, ← strip_pow_succ]; abel
      obtain ⟨m₂, L₂, -, -, -, -, -, hsurj₂, hH₂⟩ := T.vertex_struct ho₂
      obtain ⟨i, hi, hie⟩ := hsurj₂ (M.σ.symm e) hvo₂.symm
      have hH2 := hH₂ i hi (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)
      rw [hie, hHc] at hH2
      have hlev : T.lev o₂ (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v ∨
          T.lev o₂ (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v + 1 := by
        split_ifs at hH2 <;> omega
      rcases hlev with hlv | hlv
      ·
        have heq := (T.existsUnique_X v).unique
          (y₁ := (o₂, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) (y₂ := (o, z)) ⟨hxo₂, hlv⟩ ⟨hx, hl⟩
        obtain ⟨ho, hw⟩ := Prod.mk.inj heq
        rw [hw] at hHc hch
        obtain ⟨j, hjL, hje⟩ := hsurj (M.σ.symm e) (by rw [← hvo₂, ho])
        have hjm : j < m := by
          by_contra hjm
          have h' := hH j hjL z
          rw [if_neg hjm, hje, hHc, hl] at h'
          omega
        have hje1 : (M.σ ^ (j + 1)) o = e := by rw [strip_pow_succ, hje, hσ]
        refine ⟨j, (hFib j).2 ⟨(hCs j).2 ⟨hjm, ?_⟩, ?_, ?_⟩, hje1⟩
        · rw [hje1, hje]; exact hch
        · rw [hje1]; exact hfe
        · rw [hje1]; linear_combination -hw
      ·
        have heq := (T.existsUnique_X (v + 1)).unique
          (y₁ := (o₂, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) (y₂ := (o', z')) ⟨hxo₂, hlv⟩
          ⟨hx', hl'⟩
        obtain ⟨ho, hw⟩ := Prod.mk.inj heq
        exfalso
        apply hneg
        refine ⟨(M.σ ^ j₀) o, M.σ.symm e, strip_vert_pow _ _, hHj₀, ?_, ?_, ?_, ?_⟩
        · rw [← hvo₂, ho]
        · rw [← hw]; exact hHc
        · rw [hσ, hfe, strip_pow_succ]
        · rw [hσ, ← hw, ← strip_pow_succ]; abel
  rw [hcard]
  exact T.strip_face_even (M.face ((M.σ ^ (j₀ + 1)) o)) (z - T.G ((M.σ ^ (j₀ + 1)) o)) _
    fun e => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
theorem exists_strip_pf {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1) :
    ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c') := by
  classical
  by_contra hneg
  obtain ⟨m, L, -, hmL, -, hm, hinj, hsurj, hH⟩ := T.vertex_struct hx.1
  have hCs : ∀ j, j ∈ (Finset.range m).filter
      (fun j => ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z))) ↔
      j < m ∧ ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_range]
  have hodd := strip_card_odd (fun j => T.g ((M.σ ^ j) o, z)) m
    (by show T.g ((M.σ ^ 0) o, z); simpa using T.g_out hx)
    (by show ¬ T.g ((M.σ ^ m) o, z); rw [hm]; exact T.not_g_in hx) _ hCs
  have heven : ((((Finset.range m).filter
      (fun j => ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)))).card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_card_image
      (fun j => (M.face ((M.σ ^ (j + 1)) o), z - T.G ((M.σ ^ (j + 1)) o))), Nat.cast_sum]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hκ
    exact T.strip_fiber hx hl hx' hl' hneg hmL hinj hsurj hH _ hCs hj₀ _ fun j => by
      simp only [Finset.mem_filter, Prod.mk.injEq]
  rw [hodd] at heven
  exact absurd heven (by decide)
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 176: GNW.TorusTightStrip ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem exists_strip {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1) :
    ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c') :=
  T.exists_strip_pf hx hl hx' hl'
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 177: GNW.TorusTightCurvePf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
private lemma curvePf_det_smul (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
private lemma curvePf_det_smul_left (x y : ℤ × ℤ) (t : ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem exists_curve_X_pf : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
    (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
    (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) := by
  have hX : ∀ v : ℤ, ∃ q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v :=
    fun v => (T.existsUnique_X v).exists
  choose q hqX hqL using hX
  have hper : ∀ s : ℤ, q (s + det (τ.cls T.A) T.Y) = ((q s).1, (q s).2 + T.Y) := by
    intro s
    refine (T.existsUnique_X (s + det (τ.cls T.A) T.Y)).unique ⟨hqX _, hqL _⟩ ⟨?_, ?_⟩
    · exact T.isX_shiftY.2 (hqX s)
    · show T.lev (q s).1 ((q s).2 + T.Y) = s + det (τ.cls T.A) T.Y
      rw [T.lev_shift, hqL s]
  choose c c' hcv hcH hc'v hc'H hface hcG using
    fun s : ℤ => T.exists_strip (hqX s) (hqL s) (hqX (s + 1)) (hqL (s + 1))
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le T.hN.le
  have hm1 : 1 ≤ m := by have := T.hN; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hqN : q ((n : ℤ) + 1) = ((q 0).1, (q 0).2 + T.Y) := by
    have e : (n : ℤ) + 1 = 0 + det (τ.cls T.A) T.Y := by omega
    rw [e, hper 0]
  have hin : ∀ i : Fin (n + 1),
      M.vert (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)) = M.vert (q ((i : ℕ) : ℤ)).1 ∧
      T.H (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ), (q ((i : ℕ) : ℤ)).2) = ((i : ℕ) : ℤ) := by
    intro i
    rw [Fin.coe_sub_one]
    split_ifs with h0
    · subst h0
      have h3 := hc'v (n : ℤ)
      have h4 := hc'H (n : ℤ)
      rw [hqN] at h3 h4
      dsimp only at h3 h4
      rw [T.H_shift] at h4
      simp only [Fin.val_zero, Nat.cast_zero]
      refine ⟨h3, ?_⟩
      omega
    · have hi : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have e : (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) := by omega
      have h3 := hc'v (((i : ℕ) - 1 : ℕ) : ℤ)
      have h4 := hc'H (((i : ℕ) - 1 : ℕ) : ℤ)
      rw [e] at h3 h4
      exact ⟨h3, h4⟩
  have hterm : ∀ s : ℤ, T.G (M.σ (c' s)) - T.G (M.σ (c s)) = (q (s + 1)).2 - (q s).2 := by
    intro s
    have e := hcG s
    calc T.G (M.σ (c' s)) - T.G (M.σ (c s))
        = ((q s).2 - T.G (M.σ (c s))) - ((q s).2 - T.G (M.σ (c' s))) := by abel
      _ = ((q (s + 1)).2 - T.G (M.σ (c' s))) - ((q s).2 - T.G (M.σ (c' s))) := by rw [e]
      _ = (q (s + 1)).2 - (q s).2 := by abel
  have hsum : ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) =
      (q ((n : ℤ) + 1)).2 - (q 0).2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (q ((k : ℤ) + 1)).2 - (q (k : ℤ)).2) (n + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => (q (k : ℤ)).2) (n + 1)
    push_cast at h2
    exact h2
  let S : M.VFCurve n :=
    { inC := fun i => c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)
      outC := fun i => c ((i : ℕ) : ℤ)
      same_vertex := fun i => (M.vert_eq_iff _ _).1 ((hin i).1.trans (hcv _).symm)
      ne := fun i h => by
        have h' : c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ) = c ((i : ℕ) : ℤ) := h
        have h1 := (hin i).2
        have h2 := hcH ((i : ℕ) : ℤ)
        rw [h'] at h1
        omega
      same_face := fun i => by
        show M.face (M.σ (c ((i : ℕ) : ℤ))) =
          M.face (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ)))
        rw [add_sub_cancel_right]
        exact hface _ }
  refine ⟨n, S, ?_, hm.symm, fun i => ⟨(q ((i : ℕ) : ℤ)).1, (q ((i : ℕ) : ℤ)).2,
    hqX _, (hin i).1⟩, ?_⟩
  swap
  · intro o z hx
    set N : ℤ := det (τ.cls T.A) T.Y with hNdef
    have hNpos : 0 < N := T.hN
    set v := T.lev o z with hv
    set r := v % N with hr
    set t := v / N with ht
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hNpos.ne'
    have hrN : r < N := Int.emod_lt_of_pos _ hNpos
    have hvrt : v = r + N * t := (Int.emod_add_mul_ediv v N).symm
    have hqr : q r = (o, z + (-t) • T.Y) := by
      refine (T.existsUnique_X r).unique ⟨hqX r, hqL r⟩ ⟨?_, ?_⟩
      · obtain ⟨hoA, hlo, hhi⟩ := hx
        refine ⟨hoA, ?_, ?_⟩
        · show T.lo (o, z + (-t) • T.Y) ≤ 0
          rw [T.lo_shift, curvePf_det_smul_left, det_self, mul_zero, add_zero]; exact hlo
        · show 0 < T.hi (o, z + (-t) • T.Y)
          rw [T.hi_shift, curvePf_det_smul_left, det_self, mul_zero, add_zero]; exact hhi
      · show T.lev o (z + (-t) • T.Y) = r
        rw [T.lev_shift, curvePf_det_smul, ← hv, ← hNdef]
        linarith
    obtain ⟨rn, hrn⟩ := Int.eq_ofNat_of_zero_le hr0
    have hrn' : rn < n + 1 := by omega
    refine ⟨⟨rn, hrn'⟩, ?_⟩
    show M.vert (S.inC ⟨rn, hrn'⟩) = M.vert o
    rw [(hin ⟨rn, hrn'⟩).1]
    show M.vert (q ((rn : ℕ) : ℤ)).1 = M.vert o
    rw [← hrn, hqr]
  rw [τ.curveCls_eq_sumG S T.hG]
  calc ∑ i : Fin (n + 1), (T.G (M.σ (S.inC (i + 1))) - T.G (M.σ (S.outC i)))
      = ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show T.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - T.G (M.σ (c ((i : ℕ) : ℤ))) = _
        rw [add_sub_cancel_right]
        exact hterm _
    _ = (q ((n : ℤ) + 1)).2 - (q 0).2 := hsum
    _ = T.Y := by rw [hqN]; exact add_sub_cancel_left _ _
theorem exists_curve_pf : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y := by
  obtain ⟨n, S, h1, h2, -, -⟩ := T.exists_curve_X_pf
  exact ⟨n, S, h1, h2⟩
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 178: GNW.TorusTightCurve ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)
theorem exists_curve : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y :=
  T.exists_curve_pf
theorem exists_curve_X : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = T.Y ∧
    ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
    (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
    (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) :=
  T.exists_curve_X_pf
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 179: GNW.TorusTightSimplePf ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def tspChain (M : CMap D) : M.Face → List (D × D) → M.Face → Prop
  | F, [], F' => F = F'
  | F, p :: L, F' => M.cornerFace p.1 = F ∧ tspChain M (M.cornerFace p.2) L F'
lemma tspChain_cons {F F' : M.Face} {p : D × D} {L : List (D × D)} :
    tspChain M F (p :: L) F' ↔ M.cornerFace p.1 = F ∧ tspChain M (M.cornerFace p.2) L F' :=
  Iff.rfl
lemma tspChain_head : ∀ {L : List (D × D)} {F F' : M.Face}, tspChain M F L F' →
    ∀ (hL : 0 < L.length), M.cornerFace (L[0]'hL).1 = F
  | [], _, _, _, hL => by simp at hL
  | _ :: _, _, _, h, _ => (tspChain_cons.1 h).1
lemma tspChain_succ : ∀ (L : List (D × D)) (F F' : M.Face), tspChain M F L F' →
    ∀ (k : ℕ) (hk : k + 1 < L.length),
      M.cornerFace (L[k]'(by omega)).2 = M.cornerFace (L[k + 1]'hk).1
  | [], _, _, _, k, hk => by simp at hk
  | p :: L, F, F', h, 0, hk => by
      have h2 := (tspChain_cons.1 h).2
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact (tspChain_head h2 (by rw [List.length_cons] at hk; omega)).symm
  | p :: L, F, F', h, k + 1, hk => by
      simp only [List.getElem_cons_succ]
      exact tspChain_succ L _ _ (tspChain_cons.1 h).2 k (by rw [List.length_cons] at hk; omega)
lemma tspChain_last : ∀ (L : List (D × D)) (F F' : M.Face), tspChain M F L F' →
    ∀ (k : ℕ) (hk : k + 1 = L.length), M.cornerFace (L[k]'(by omega)).2 = F'
  | [], _, _, _, k, hk => by simp at hk
  | [p], F, F', h, 0, _ => (tspChain_cons.1 h).2
  | p :: q :: L, F, F', h, 0, hk => by simp at hk
  | [p], F, F', h, k + 1, hk => by simp at hk
  | p :: q :: L, F, F', h, k + 1, hk => by
      simp only [List.getElem_cons_succ]
      exact tspChain_last (q :: L) _ _ (tspChain_cons.1 h).2 k
        (by simp only [List.length_cons] at hk ⊢; omega)
lemma tsp_getElem_eq {α : Type*} (L : List α) {a b : ℕ} (h : a = b) (ha : a < L.length)
    (hb : b < L.length) : L[a] = L[b] := by
  subst h; rfl
public def tspK (M : CMap D) (G : D → ℤ × ℤ) (p : D × D) : ℤ × ℤ := G (M.σ p.1) - G (M.σ p.2)
public def tspNd (L : List (D × D)) : List (D × D) := L.filter fun p => decide (p.1 ≠ p.2)
lemma tsp_sum_filter (G : D → ℤ × ℤ) (L : List (D × D)) :
    ((tspNd L).map (tspK M G)).sum = (L.map (tspK M G)).sum := by
  unfold tspNd
  induction L with
  | nil => rfl
  | cons p L ih =>
    by_cases hp : p.1 = p.2
    · rw [List.filter_cons_of_neg (by simpa using hp), ih, List.map_cons, List.sum_cons]
      simp [tspK, hp]
    · rw [List.filter_cons_of_pos (by simpa using hp), List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons, ih]
lemma tspChain_filter (L : List (D × D)) (F F' : M.Face) (h : tspChain M F L F') :
    tspChain M F (tspNd L) F' := by
  unfold tspNd
  induction L generalizing F with
  | nil => exact h
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := tspChain_cons.1 h
    by_cases hp : p.1 = p.2
    · rw [List.filter_cons_of_neg (by simpa using hp)]
      have := ih _ h2
      rwa [← hp, h1] at this
    · rw [List.filter_cons_of_pos (by simpa using hp)]
      exact tspChain_cons.2 ⟨h1, ih _ h2⟩
theorem tsp_curve_of_chain (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (L : List (D × D)) (m : ℕ) (hm : L.length = m + 1)
    (F : M.Face) (hL : tspChain M F L F) (hsc : ∀ p ∈ L, M.σ.SameCycle p.1 p.2)
    (hnd : ∀ p ∈ L, p.1 ≠ p.2) :
    ∃ S : M.VFCurve m, τ.curveCls S = (L.map (tspK M G)).sum := by
  have hlt : ∀ i : Fin (m + 1), i.val < L.length := fun i => by have := i.isLt; omega
  refine ⟨⟨fun i => (L[i.val]'(hlt i)).1, fun i => (L[i.val]'(hlt i)).2,
    fun i => hsc _ (List.getElem_mem _), fun i => hnd _ (List.getElem_mem _), fun i => ?_⟩, ?_⟩
  · show M.cornerFace (L[i.val]'(hlt i)).2 = M.cornerFace (L[(i + 1).val]'(hlt (i + 1))).1
    by_cases hi : i = Fin.last m
    · have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = 0 := by rw [Fin.val_add_one, if_pos hi]
      have h2 : i.val + 1 = L.length := by rw [hi, Fin.val_last, hm]
      rw [tsp_getElem_eq L h1 (hlt _) (by omega), tspChain_last L F F hL i.val h2,
        tspChain_head hL (by omega)]
    · have h1 : ((i + 1 : Fin (m + 1)) : ℕ) = i.val + 1 := by rw [Fin.val_add_one, if_neg hi]
      have h2 : i.val + 1 < L.length := by
        have : i.val ≠ m := fun h => hi (Fin.ext (by rw [h, Fin.val_last]))
        have := i.isLt
        omega
      rw [tsp_getElem_eq L h1 (hlt _) h2]
      exact tspChain_succ L F F hL i.val h2
  · rw [τ.curveCls_eq_sumG' _ hG]
    exact (Fin.sum_congr' (fun j : Fin L.length => tspK M G L[j.1]) hm.symm).trans
      (Fin.sum_univ_fun_getElem L (tspK M G))
theorem tsp_curve_or_zero (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) (L : List (D × D)) (F : M.Face)
    (hL : tspChain M F L F) (hsc : ∀ p ∈ L, M.σ.SameCycle p.1 p.2) :
    (L.map (tspK M G)).sum = 0 ∨
      ∃ m, m + 1 ≤ L.length ∧ ∃ S : M.VFCurve m, τ.curveCls S = (L.map (tspK M G)).sum := by
  have hsum := tsp_sum_filter (M := M) G L
  have hlen : (tspNd L).length ≤ L.length := List.length_filter_le _ _
  have hch : tspChain M F (tspNd L) F := tspChain_filter L F F hL
  have hmem : ∀ p ∈ tspNd L, M.σ.SameCycle p.1 p.2 ∧ p.1 ≠ p.2 := by
    intro p hp
    simp only [tspNd, List.mem_filter] at hp
    exact ⟨hsc p hp.1, by simpa using hp.2⟩
  rcases hc : (tspNd L).length with _ | m
  · left
    rw [← hsum, List.eq_nil_of_length_eq_zero hc]
    rfl
  · right
    obtain ⟨S, hS⟩ := tsp_curve_of_chain τ hG (tspNd L) m hc F hch (fun p hp => (hmem p hp).1)
      (fun p hp => (hmem p hp).2)
    exact ⟨m, by omega, S, hS.trans hsum⟩
theorem tsp_lattice {Y XA XB Z₁ Z₂ : ℤ × ℤ} (hY : Lattice.Primitive Y) (hne : XB ≠ XA)
    (hBY : det XB Y = det XA Y) {c₁ c₂ : ℤ} (hc : c₁ + c₂ ≤ det XA Y) (hc₁ : 1 ≤ c₁)
    (hc₂ : 1 ≤ c₂) (hA₁ : det XA Z₁ ≤ c₁) (hA₂ : det XA Z₂ ≤ c₂) (hB₁ : det XB Z₁ ≤ c₁)
    (hB₂ : det XB Z₂ ≤ c₂) (hZ : Z₁ + Z₂ = Y) : False := by
  have eA : det XA Y = det XA Z₁ + det XA Z₂ := by rw [← hZ, det_add_right]
  have eB : det XB Y = det XB Z₁ + det XB Z₂ := by rw [← hZ, det_add_right]
  have a1 : det XA Z₁ = c₁ := by linarith
  have a2 : det XA Z₂ = c₂ := by linarith
  have b1 : det XB Z₁ = c₁ := by linarith
  have b2 : det XB Z₂ = c₂ := by linarith
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero hY (V := XA - XB) (by
    simp only [Lattice.det, Prod.fst_sub, Prod.snd_sub]
    simp only [det] at hBY
    linear_combination (-1 : ℤ) * hBY)
  have hs1 : XA.1 - XB.1 = s * Y.1 := by
    have := congrArg Prod.fst hs
    simpa using this
  have hs2 : XA.2 - XB.2 = s * Y.2 := by
    have := congrArg Prod.snd hs
    simpa using this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hne
    ext
    · linarith
    · linarith
  have key : ∀ Z : ℤ × ℤ, det XA Z = det XB Z → ∃ t : ℤ, Z = t • Y := by
    intro Z hZ'
    apply Lattice.eq_smul_of_det_eq_zero hY
    simp only [det] at hZ'
    simp only [Lattice.det]
    have h0 : s * (Z.1 * Y.2 - Z.2 * Y.1) = 0 := by
      linear_combination (-1 : ℤ) * hZ' + Z.2 * hs1 - Z.1 * hs2
    exact (mul_eq_zero.1 h0).resolve_left hs0
  obtain ⟨t₁, rfl⟩ := key Z₁ (by rw [a1, b1])
  obtain ⟨t₂, rfl⟩ := key Z₂ (by rw [a2, b2])
  have d1 : det XA (t₁ • Y) = t₁ * det XA Y := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have d2 : det XA (t₂ • Y) = t₂ * det XA Y := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [d1] at a1
  rw [d2] at a2
  have hN : 0 < det XA Y := by linarith
  have ht₁ : 0 < t₁ := by
    by_contra h
    nlinarith
  have ht₂ : 0 < t₂ := by
    by_contra h
    nlinarith
  have e1 : det XA Y ≤ t₁ * det XA Y := by nlinarith
  have e2 : det XA Y ≤ t₂ * det XA Y := by nlinarith
  linarith
theorem tsp_split (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA) {n : ℕ} (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m)
    {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    (l₁ l₂ : List (D × D)) (F₁ F₂ : M.Face) (h₁ : tspChain M F₁ l₁ F₁)
    (h₂ : tspChain M F₂ l₂ F₂)
    (hsc₁ : ∀ p ∈ l₁, M.σ.SameCycle p.1 p.2) (hsc₂ : ∀ p ∈ l₂, M.σ.SameCycle p.1 p.2)
    (hlen : l₁.length + l₂.length = n + 1) (hpos₁ : 1 ≤ l₁.length) (hpos₂ : 1 ≤ l₂.length)
    (hsum : (l₁.map (tspK M G)).sum + (l₂.map (tspK M G)).sum = Y) : False := by
  rcases tsp_curve_or_zero τ hG l₁ F₁ h₁ hsc₁ with z₁ | ⟨m₁, hm₁, S₁, hS₁⟩ <;>
    rcases tsp_curve_or_zero τ hG l₂ F₂ h₂ hsc₂ with z₂ | ⟨m₂, hm₂, S₂, hS₂⟩
  · exact hY.ne_zero (by rw [← hsum, z₁, z₂, add_zero])
  · have := hmin m₂ S₂ (by rw [hS₂, ← hsum, z₁, zero_add])
    omega
  · have := hmin m₁ S₁ (by rw [hS₁, ← hsum, z₂, add_zero])
    omega
  · refine tsp_lattice hY hne hBY (c₁ := (m₁ : ℤ) + 1) (c₂ := (m₂ : ℤ) + 1) ?_ (by omega)
      (by omega) (hwdA m₁ S₁) (hwdA m₂ S₂) (hwdB m₁ S₁) (hwdB m₂ S₂)
      (by rw [hS₁, hS₂, hsum])
    rw [← hn]
    push_cast
    omega
lemma tsp_sum_range'_add {A : Type*} [AddCommMonoid A] (h : ℕ → A) (a l₁ l₂ : ℕ) :
    ((List.range' a (l₁ + l₂)).map h).sum =
      ((List.range' a l₁).map h).sum + ((List.range' (a + l₁) l₂).map h).sum := by
  rw [← List.range'_append_1, List.map_append, List.sum_append]
lemma tsp_sum_split4 {A : Type*} [AddCommMonoid A] (h : ℕ → A) (i x y : ℕ) :
    ((List.range' i (x + 1 + (y + 1))).map h).sum =
      h i + ((List.range' (i + 1) x).map h).sum +
        (h (i + (x + 1)) + ((List.range' (i + (x + 1) + 1) y).map h).sum) := by
  rw [tsp_sum_range'_add h i (x + 1) (y + 1)]
  simp only [List.range'_succ, List.map_cons, List.sum_cons]
lemma tsp_sum_period {A : Type*} [AddCommMonoid A] (h : ℕ → A) (N : ℕ)
    (hper : ∀ k, h (k + N) = h k) :
    ∀ a, ((List.range' a N).map h).sum = ((List.range' 0 N).map h).sum
  | 0 => rfl
  | a + 1 => by
    rw [← tsp_sum_period h N hper a]
    cases N with
    | zero => rfl
    | succ N =>
      rw [tsp_sum_range'_add h (a + 1) N 1, List.range'_succ (s := a) (n := N), List.map_cons,
        List.sum_cons]
      have e : ((List.range' (a + 1 + N) 1).map h).sum = h a := by
        rw [List.range'_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          show a + 1 + N = a + (N + 1) by omega, hper]
      rw [e]
      exact add_comm _ _
lemma tsp_sum_range'_zero {A : Type*} [AddCommMonoid A] (h : ℕ → A) :
    ∀ N : ℕ, ((List.range' 0 N).map h).sum = ∑ i : Fin N, h i
  | 0 => by simp
  | N + 1 => by
    rw [tsp_sum_range'_add h 0 N 1, tsp_sum_range'_zero h N, Fin.sum_univ_castSucc]
    simp
public def tspF {n : ℕ} (S : M.VFCurve n) (k : ℕ) : D × D :=
  (S.inC (Fin.ofNat (n + 1) k), S.outC (Fin.ofNat (n + 1) k))
lemma tspF_face {n : ℕ} (S : M.VFCurve n) (k : ℕ) :
    M.cornerFace (tspF S k).2 = M.cornerFace (tspF S (k + 1)).1 := by
  have e : Fin.ofNat (n + 1) (k + 1) = Fin.ofNat (n + 1) k + 1 := by
    apply Fin.ext
    rw [Fin.val_add]
    exact Nat.add_mod k 1 (n + 1)
  simp only [tspF, e]
  exact S.same_face _
lemma tspF_per {n : ℕ} (S : M.VFCurve n) (k : ℕ) : tspF S (k + (n + 1)) = tspF S k := by
  have e : Fin.ofNat (n + 1) (k + (n + 1)) = Fin.ofNat (n + 1) k :=
    Fin.ext (Nat.add_mod_right k (n + 1))
  simp only [tspF, e]
lemma tspF_val {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    tspF S i.val = (S.inC i, S.outC i) := by
  have e : Fin.ofNat (n + 1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [tspF, e]
lemma tspF_sc {n : ℕ} (S : M.VFCurve n) (k : ℕ) : M.σ.SameCycle (tspF S k).1 (tspF S k).2 :=
  S.same_vertex _
lemma tspF_chain {n : ℕ} (S : M.VFCurve n) (a len : ℕ) :
    tspChain M (M.cornerFace (tspF S a).1) ((List.range' a len).map (tspF S))
      (M.cornerFace (tspF S (a + len)).1) := by
  induction len generalizing a with
  | zero => exact rfl
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, tspChain_cons]
    refine ⟨rfl, ?_⟩
    rw [tspF_face S a, show a + (len + 1) = a + 1 + len by omega]
    exact ih (a + 1)
lemma tspF_sum (τ : M.TorusCoords) {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {n : ℕ} (S : M.VFCurve n) (a : ℕ) :
    (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = τ.curveCls S := by
  rw [List.map_map, tsp_sum_period (tspK M G ∘ tspF S) (n + 1)
      (fun k => by simp only [Function.comp_apply, tspF_per]) a,
    tsp_sum_range'_zero, τ.curveCls_eq_sumG' S hG]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, tspF_val, tspK]
theorem isSimple_of_min_pf (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m) : S.IsSimple := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hsplit := tsp_split τ hY hwdA hwdB hBY hne hn hmin hG
  have hsum : ∀ a, (((List.range' a (n + 1)).map (tspF S)).map (tspK M G)).sum = Y :=
    fun a => (tspF_sum τ hG S a).trans hS
  have hmemsc : ∀ (a len : ℕ), ∀ p ∈ (List.range' a len).map (tspF S),
      M.σ.SameCycle p.1 p.2 := by
    intro a len p hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact tspF_sc S k
  have vkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.vert (tspF S a).1 = M.vert (tspF S b).1 → False := by
    intro a b hab hbn hv
    have hsc := (M.vert_eq_iff _ _).1 hv
    have c1 := tspF_chain S (a + 1) (b - a - 1)
    rw [show a + 1 + (b - a - 1) = b by omega, ← tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + a - b)
    rw [show b + 1 + (n + a - b) = a + (n + 1) by omega, tspF_per, ← tspF_face S b] at c2
    have hs := hsum a
    rw [List.map_map, show n + 1 = b - a - 1 + 1 + (n + a - b + 1) by omega, tsp_sum_split4,
      show a + (b - a - 1 + 1) = b by omega] at hs
    refine hsplit (((tspF S b).1, (tspF S a).2) :: (List.range' (a + 1) (b - a - 1)).map (tspF S))
      (((tspF S a).1, (tspF S b).2) :: (List.range' (b + 1) (n + a - b)).map (tspF S))
      (M.cornerFace (tspF S b).1) (M.cornerFace (tspF S a).1)
      (tspChain_cons.2 ⟨rfl, c1⟩) (tspChain_cons.2 ⟨rfl, c2⟩) ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.symm.trans (tspF_sc S a)
      · exact hmemsc _ _ p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hsc.trans (tspF_sc S b)
      · exact hmemsc _ _ p hp
    · simp only [List.length_cons, List.length_map, List.length_range']
      omega
    · rw [← hs]
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_apply, tspK]
      abel
  have fkey : ∀ a b : ℕ, a < b → b ≤ n →
      M.cornerFace (tspF S a).2 = M.cornerFace (tspF S b).2 → False := by
    intro a b hab hbn hf
    have c1 := tspF_chain S (a + 1) (b - a)
    rw [show a + 1 + (b - a) = b + 1 by omega, ← tspF_face S b, ← hf, tspF_face S a] at c1
    have c2 := tspF_chain S (b + 1) (n + 1 - (b - a))
    rw [show b + 1 + (n + 1 - (b - a)) = a + 1 + (n + 1) by omega, tspF_per, ← tspF_face S b,
      ← hf, tspF_face S a] at c2
    have hs := hsum (a + 1)
    rw [List.map_map, show n + 1 = (b - a) + (n + 1 - (b - a)) by omega, tsp_sum_range'_add,
      show a + 1 + (b - a) = b + 1 by omega] at hs
    refine hsplit ((List.range' (a + 1) (b - a)).map (tspF S))
      ((List.range' (b + 1) (n + 1 - (b - a))).map (tspF S))
      (M.cornerFace (tspF S (a + 1)).1) (M.cornerFace (tspF S (a + 1)).1) c1 c2
      (hmemsc _ _) (hmemsc _ _) ?_ ?_ ?_ ?_
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · simp only [List.length_map, List.length_range']
      omega
    · rw [List.map_map, List.map_map]
      exact hs
  show Injective S.vertex ∧ Injective S.face
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.vertex k = M.vert (tspF S k.val).1 := fun k => by
      simp only [tspF_val, VFCurve.vertex]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact vkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact vkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
  · by_contra hij'
    have hne' : i.val ≠ j.val := fun h => hij' (Fin.ext h)
    have hv : ∀ k : Fin (n + 1), S.face k = M.cornerFace (tspF S k.val).2 := fun k => by
      simp only [tspF_val, VFCurve.face]
    rw [hv, hv] at hij
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact fkey _ _ h (Nat.le_of_lt_succ j.isLt) hij
    · exact fkey _ _ h (Nat.le_of_lt_succ i.isLt) hij.symm
end GNW.CMap.TorusCoords
end

-- === MOD 180: GNW.TorusTightSimple ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
theorem isSimple_of_min (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y)
    (hmin : ∀ m (S' : M.VFCurve m), τ.curveCls S' = Y → n ≤ m) : S.IsSimple :=
  isSimple_of_min_pf τ hY hwdA hwdB hBY hne S hS hn hmin
theorem isSimple_of_card (τ : M.TorusCoords) {Y XA XB : ℤ × ℤ} (hY : Lattice.Primitive Y)
    (hwdA : ∀ m (S : M.VFCurve m), det XA (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hwdB : ∀ m (S : M.VFCurve m), det XB (τ.curveCls S) ≤ (m : ℤ) + 1)
    (hBY : det XB Y = det XA Y) (hne : XB ≠ XA)
    {n : ℕ} (S : M.VFCurve n) (hS : τ.curveCls S = Y) (hn : ((n + 1 : ℕ) : ℤ) = det XA Y) :
    S.IsSimple :=
  isSimple_of_min τ hY hwdA hwdB hBY hne S hS hn fun m S' hS' => by
    have h := hwdA m S'
    rw [hS', ← hn] at h
    push_cast at h
    omega
end GNW.CMap.TorusCoords
end

-- === MOD 181: GNW.TorusPotentialPf ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
private def potWalk (M : CMap D) (A : Finset D) : M.Node → List M.Arc → Prop
  | _, [] => True
  | x, a :: W => a.src = x ∧ M.IsArc A a ∧ potWalk M A a.tgt W
private lemma potWalk_split {A : Finset D} (b : M.Arc) (V : List M.Arc) :
    ∀ (U : List M.Arc) (y : M.Node), potWalk M A y (U ++ b :: V) →
      U.map Arc.src ++ [b.src] = y :: U.map Arc.tgt ∧ (∀ u ∈ U, M.IsArc A u) ∧
        potWalk M A b.src (b :: V) := by
  intro U
  induction U with
  | nil =>
    intro y h
    simp only [List.nil_append, potWalk] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1
    exact ⟨rfl, by simp, rfl, h2, h3⟩
  | cons u U ih =>
    intro y h
    simp only [List.cons_append, potWalk] at h
    obtain ⟨rfl, hu, h'⟩ := h
    obtain ⟨hc, hU, hb⟩ := ih u.tgt h'
    refine ⟨?_, ?_, hb⟩
    · simp only [List.map_cons, List.cons_append, hc]
    · intro c hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hu
      · exact hU c hc'
private lemma potWalk_reduce {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∀ (W : List M.Arc) (x : M.Node), potWalk M A x W →
      ∃ W', potWalk M A x W' ∧ (W'.map Arc.src).Nodup ∧ (W'.map w).sum ≤ (W.map w).sum := by
  intro W
  induction W with
  | nil => intro x _; exact ⟨[], trivial, List.nodup_nil, le_rfl⟩
  | cons a W ih =>
    intro x h
    simp only [potWalk] at h
    obtain ⟨rfl, ha, hW⟩ := h
    obtain ⟨W₁, h₁, hnd, hle⟩ := ih a.tgt hW
    by_cases hmem : a.src ∈ W₁.map Arc.src
    · obtain ⟨b, hb, hba⟩ := List.mem_map.1 hmem
      obtain ⟨U, V, rfl⟩ := List.append_of_mem hb
      obtain ⟨hchain, hU, hbV⟩ := potWalk_split b V U a.tgt h₁
      have hnd' : (U.map Arc.src ++ b.src :: V.map Arc.src).Nodup := by
        simpa only [List.map_append, List.map_cons] using hnd
      have hbU : b.src ∉ U.map Arc.src := by
        intro hin
        have h2 := (List.nodup_cons.1 (List.nodup_middle.1 hnd')).1
        exact h2 (List.mem_append_left _ hin)
      have hrot : (a :: U).rotate 1 = U ++ [a] := by
        simp
      have hsimple : M.IsSimpleClosedWalk A (a :: U) :=
        { ne_nil := List.cons_ne_nil _ _
          arc := by
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact ha
            · exact hU c hc
          chain := by
            rw [hrot, List.map_append]
            show a.tgt :: U.map Arc.tgt = U.map Arc.src ++ [a.src]
            rw [← hba, hchain]
          nodup := by
            rw [List.map_cons]
            refine List.nodup_cons.2 ⟨?_, hnd'.sublist (List.sublist_append_left _ _)⟩
            rw [← hba]
            exact hbU }
      have h0 := hw _ hsimple
      refine ⟨b :: V, ?_, ?_, ?_⟩
      · rw [← hba]
        exact hbV
      · rw [List.map_cons]
        exact hnd'.sublist (List.sublist_append_right _ _)
      · simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at h0 hle ⊢
        linarith
    · refine ⟨a :: W₁, ⟨rfl, ha, h₁⟩, ?_, ?_⟩
      · rw [List.map_cons]
        exact List.nodup_cons.2 ⟨hmem, hnd⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
omit [Fintype D] [DecidableEq D] in
private lemma potWalk_sum_ge (w : M.Arc → ℤ) (B : ℤ) (hB : ∀ a, -B ≤ w a) :
    ∀ W : List M.Arc, -((W.length : ℤ) * B) ≤ (W.map w).sum
  | [] => by simp
  | a :: W => by
      have h1 := potWalk_sum_ge w B hB W
      have h2 := hB a
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      linarith
private noncomputable abbrev potArcFintype (M : CMap D) : Fintype M.Arc :=
  Fintype.ofEquiv (M.Node × Option D × M.Node)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun a => (a.src, a.lab, a.tgt)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
private def potWalkSet (M : CMap D) (A : Finset D) (w : M.Arc → ℤ) (x : M.Node) : Set ℤ :=
  {s | ∃ W, potWalk M A x W ∧ (W.map w).sum = s}
theorem exists_arcPotential_pf {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∃ P : M.Node → ℤ, ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + w a := by
  classical
  let _inst : Fintype M.Arc := potArcFintype M
  obtain ⟨B, hB, hB0⟩ : ∃ B : ℤ, (∀ a, -B ≤ w a) ∧ 0 ≤ B := by
    refine ⟨∑ a : M.Arc, |w a|, fun a => ?_, Finset.sum_nonneg (fun a _ => abs_nonneg (w a))⟩
    have h1 : |w a| ≤ ∑ a : M.Arc, |w a| :=
      Finset.single_le_sum (f := fun a => |w a|) (fun a _ => abs_nonneg (w a))
        (Finset.mem_univ a)
    have h2 := neg_abs_le (w a)
    linarith
  have hne : ∀ x, (potWalkSet M A w x).Nonempty := fun x => ⟨0, [], trivial, rfl⟩
  have hbdd : ∀ x, BddBelow (potWalkSet M A w x) := by
    intro x
    refine ⟨-((Fintype.card M.Node : ℤ) * B), ?_⟩
    rintro s ⟨W, hW, rfl⟩
    obtain ⟨W', -, hnd, hle⟩ := potWalk_reduce w hw W x hW
    have hlen : W'.length ≤ Fintype.card M.Node := by
      simpa using hnd.length_le_card
    have h1 := potWalk_sum_ge w B hB W'
    have h2 : (W'.length : ℤ) * B ≤ (Fintype.card M.Node : ℤ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hB0
    linarith
  refine ⟨fun x => sInf (potWalkSet M A w x), fun a ha => ?_⟩
  have hm := Int.csInf_mem (hne a.tgt) (hbdd a.tgt)
  obtain ⟨W, hW, hWs⟩ := hm
  have hmem : w a + (W.map w).sum ∈ potWalkSet M A w a.src :=
    ⟨a :: W, ⟨rfl, ha, hW⟩, by simp⟩
  have h := csInf_le (hbdd a.src) hmem
  show sInf (potWalkSet M A w a.src) ≤ sInf (potWalkSet M A w a.tgt) + w a
  linarith
end GNW.CMap
end

-- === MOD 182: GNW.TorusPotential ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
theorem exists_arcPotential {A : Finset D} (w : M.Arc → ℤ)
    (hw : ∀ W : List M.Arc, M.IsSimpleClosedWalk A W → 0 ≤ (W.map w).sum) :
    ∃ P : M.Node → ℤ, ∀ a : M.Arc, M.IsArc A a → P a.src ≤ P a.tgt + w a :=
  exists_arcPotential_pf w hw
end GNW.CMap
end

-- === MOD 183: GNW.TorusTight ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
private lemma tight_cover_face_eq (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {e e' : D} {w w' : ℤ × ℤ} (hf : M.face e = M.face e')
    (hw : w - G e = w' - G e') : τ.cover.face (e, w) = τ.cover.face (e', w') := by
  rw [M.face_eq_iff] at hf
  obtain ⟨k, hk⟩ := hf.exists_nat_pow_eq
  have key : ∀ j : ℕ, (τ.cover.φ ^ j) (e, w) = ((M.φ ^ j) e, w + (G ((M.φ ^ j) e) - G e)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply, pow_succ', Perm.mul_apply, hG]
      refine Prod.ext rfl ?_
      simp only
      abel
  apply (τ.cover.face_eq_iff _ _).2
  refine ⟨k, ?_⟩
  rw [zpow_natCast, key, hk]
  refine Prod.ext rfl ?_
  have : w' = w - G e + G e' := by rw [← sub_add_cancel w' (G e'), ← hw]
  simp only [this]
  abel
private lemma tight_det_list_sum (l : List (ℤ × ℤ)) (Y : ℤ × ℤ) :
    det l.sum Y = (l.map fun x => det x Y).sum := by
  induction l with
  | nil => simp [det_zero_left]
  | cons x l ih => simp [det_add_left, ih]
private lemma tight_cls_sup {A : Finset D} (hA : M.IsFamily A) {s : Finset (Finset D)}
    (hs : s ⊆ M.famCycles A) : τ.cls (s.sup id) = ∑ C ∈ s, τ.cls C := by
  classical
  have hdisj : (s : Set (Finset D)).PairwiseDisjoint id := by
    intro C hC C' hC' hne
    exact hA.famCycles_disjoint (hs hC) (hs hC') hne
  unfold cls
  rw [Finset.sup_eq_biUnion, Finset.sum_biUnion hdisj]
  rfl
theorem exists_tightCurve (hτ : τ.IsGood) (hM : M.IsTorus) {Y : ℤ × ℤ}
    (hY : Lattice.Primitive Y) {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    (hAmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Y ≤ det (τ.cls A) Y)
    (hBY : det (τ.cls B) Y = det (τ.cls A) Y) (hne : τ.cls B ≠ τ.cls A)
    (hpos : 0 < det (τ.cls A) Y) :
    ∃ n, ∃ S : M.VFCurve n, S.IsSimple ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls A) Y ∧
      τ.curveCls S = Y := by
  classical
  set N := det (τ.cls A) Y with hNdef
  set Smax : Finset (Finset D) :=
    Finset.univ.filter (fun A' => M.IsFamily A' ∧ det (τ.cls A') Y = N) with hSmax
  have hSne : Smax.Nonempty := ⟨A, by simp [hSmax, hA, hNdef]⟩
  obtain ⟨A₀, hA₀S, hmin⟩ := Smax.exists_min_image Finset.card hSne
  have hA₀ : M.IsFamily A₀ := (Finset.mem_filter.1 hA₀S).2.1
  have hA₀N : det (τ.cls A₀) Y = N := (Finset.mem_filter.1 hA₀S).2.2
  have hAmax₀ : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Y ≤ det (τ.cls A₀) Y := by
    intro A' hA'; rw [hA₀N]; exact hAmax A' hA'
  have hcycpos : ∀ C ∈ M.famCycles A₀, 0 < det (τ.cls C) Y := by
    intro C hC
    set s := (M.famCycles A₀).erase C with hs
    have hsub : s ⊆ M.famCycles A₀ := Finset.erase_subset _ _
    have hA₁ : M.IsFamily (s.sup id) := hA₀.sup_subset s hsub
    have hcls : τ.cls A₀ = τ.cls C + τ.cls (s.sup id) := by
      rw [tight_cls_sup hA₀ hsub, Finset.add_sum_erase _ _ hC]
      exact cls_eq_sum_famCycles hA₀
    have hlt : (s.sup id).card < A₀.card := by
      apply Finset.card_lt_card
      refine ⟨?_, ?_⟩
      · refine Finset.sup_le fun C' hC' => ?_
        exact (hA₀.mem_famCycles (hsub hC')).2
      · intro hsup
        obtain ⟨d, hd⟩ := (hA₀.mem_famCycles hC).1.2.1
        have hdA : d ∈ A₀ := (hA₀.mem_famCycles hC).2 hd
        have := hsup hdA
        rw [Finset.mem_sup] at this
        obtain ⟨C', hC's, hdC'⟩ := this
        have hne' : C' ≠ C := Finset.ne_of_mem_erase hC's
        exact Finset.disjoint_left.1 (hA₀.famCycles_disjoint (hsub hC's) hC hne') hdC' hd
    have hle := hAmax (s.sup id) hA₁
    have hneN : det (τ.cls (s.sup id)) Y ≠ N := by
      intro heq
      have hmem : s.sup id ∈ Smax := by simp [hSmax, hA₁, heq]
      exact absurd (hmin _ hmem) (not_le.2 hlt)
    have h2 : det (τ.cls A₀) Y = det (τ.cls C) Y + det (τ.cls (s.sup id)) Y := by
      rw [hcls, det_add_left]
    have h3 : det (τ.cls (s.sup id)) Y < N := lt_of_le_of_ne hle hneN
    linarith
  have hA₀ne : A₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : τ.cls (∅ : Finset D) = 0 := by simp [cls]
    rw [this, det_zero_left] at hA₀N
    omega
  obtain ⟨d₀, hd₀⟩ := hA₀ne
  set C₀ := M.famCycle A₀ d₀ with hC₀def
  have hC₀ : C₀ ∈ M.famCycles A₀ := Finset.mem_image_of_mem _ hd₀
  set p := τ.cls C₀ with hpdef
  have hprim : ∀ C ∈ M.famCycles A₀, Lattice.Primitive (τ.cls C) := by
    intro C hC
    rcases cls_cyc_primitive hτ (hA₀.mem_famCycles hC).1 with h0 | h1
    · have := hcycpos C hC
      rw [h0, det_zero_left] at this
      exact absurd this (lt_irrefl 0)
    · exact h1
  have hp : Lattice.Primitive p := hprim C₀ hC₀
  have hpY : 0 < det p Y := hcycpos C₀ hC₀
  have hall : ∀ C ∈ M.famCycles A₀, τ.cls C = p := by
    intro C hC
    by_cases hCC : C = C₀
    · rw [hCC]
    have hpar : det (τ.cls C) p = 0 :=
      det_cls_eq_zero_of_disjoint hτ (hA₀.mem_famCycles hC).1.1 (hA₀.mem_famCycles hC₀).1.1
        (hA₀.famCycles_vertex_disjoint hC hC₀ hCC)
    obtain ⟨t, ht⟩ := Lattice.eq_smul_of_det_eq_zero hp hpar
    have htpos : 0 < t := by
      have h1 := hcycpos C hC
      rw [ht] at h1
      have h2 : det (t • p) Y = t * det p Y := by
        simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [h2] at h1
      exact pos_of_mul_pos_left h1 hpY.le
    have hg := Lattice.gcd_smul_primitive htpos.le hp
    have hpC := hprim C hC
    rw [ht] at hpC
    unfold Lattice.Primitive at hpC
    rw [hpC] at hg
    rw [ht, ← hg]
    simp
  have hcyc : ∀ d ∈ A₀, ∑ e ∈ M.orb A₀ d, τ.ω e = p := by
    intro d hd
    have hmem : M.famCycle A₀ d ∈ M.famCycles A₀ := Finset.mem_image_of_mem _ hd
    have := hall _ hmem
    exact this
  have h7 : ∀ W : List M.Arc, M.IsSimpleClosedWalk A₀ W →
      0 ≤ (W.map fun a => det (M.arcCls τ.ω a) Y).sum := by
    intro W hW
    have hfam := hW.rewire_isFamily hA₀
    have hsum := hW.rewire_sum τ.ω τ.ω_α hA₀
    have hle := hAmax₀ _ hfam
    have hc : τ.cls (M.rewire A₀ W) = τ.cls A₀ - M.walkCls τ.ω W := hsum
    rw [hc, tdet_sub_left] at hle
    have : det (M.walkCls τ.ω W) Y = (W.map fun a => det (M.arcCls τ.ω a) Y).sum := by
      unfold walkCls
      rw [tight_det_list_sum, List.map_map]
      rfl
    linarith
  obtain ⟨P, hP⟩ := exists_arcPotential (M := M) (A := A₀) (fun a => det (M.arcCls τ.ω a) Y) h7
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  obtain ⟨h, hσ, hsh⟩ := exists_height hτ A₀ hA₀.balanced
  let T : τ.TightSetup :=
    { A := A₀
      hA := hA₀
      Y := Y
      p := p
      hp := hp
      hpY := hpY
      hcyc := hcyc
      hN := by rw [hA₀N]; exact hpos
      G := G
      hG := hG
      P := P
      hP := hP
      H := fun q => h (τ.cover.cornerFace q)
      H_σ := fun d z => hσ (d, z)
      H_face := fun d z d' z' hf hw => by
        show h (τ.cover.face (M.σ d, z)) = h (τ.cover.face (M.σ d', z'))
        rw [tight_cover_face_eq τ hG hf hw]
      H_shift := fun d z w => by
        show h (τ.cover.face (M.σ d, z + w)) = h (τ.cover.face (M.σ d, z)) + _
        rw [← hsh]
        rfl
      hsurj := hτ.2.1 Y (Lattice.Primitive.ne_zero hY) }
  obtain ⟨n₁, S₁, hS₁, hn₁⟩ := T.exists_curve
  have hn₁' : ((n₁ + 1 : ℕ) : ℤ) = N := by rw [hn₁]; exact hA₀N
  have hex : ∃ n, ∃ S : M.VFCurve n, τ.curveCls S = Y := ⟨n₁, S₁, hS₁⟩
  obtain ⟨S₀, hS₀⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ n₁ := Nat.find_min' hex ⟨S₁, hS₁⟩
  have hwd := det_cls_curveCls_le hτ hA S₀
  rw [hS₀] at hwd
  have hn₀ : ((Nat.find hex + 1 : ℕ) : ℤ) = N := by
    have : (Nat.find hex : ℤ) ≤ n₁ := by exact_mod_cast hle
    push_cast at hn₁' ⊢
    omega
  refine ⟨Nat.find hex, S₀, ?_, hn₀, hS₀⟩
  exact isSimple_of_min τ hY (fun m S => det_cls_curveCls_le hτ hA S)
    (fun m S => det_cls_curveCls_le hτ hB S) hBY hne S₀ hS₀ hn₀
    (fun m S' hS' => Nat.find_min' hex ⟨S', hS'⟩)
theorem TightSetup.exists_tightCurve_X (T : τ.TightSetup) (hτ : τ.IsGood)
    (hY : Lattice.Primitive T.Y) {B : Finset D} (hB : M.IsFamily B)
    (hBY : det (τ.cls B) T.Y = det (τ.cls T.A) T.Y) (hne : τ.cls B ≠ τ.cls T.A) :
    ∃ n, ∃ S : M.VFCurve n, S.IsSimple ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls T.A) T.Y ∧
      τ.curveCls S = T.Y ∧
      (∀ i, ∃ o z, T.IsX o z ∧ S.vertex i = M.vert o) ∧
      (∀ o z, T.IsX o z → ∃ i, S.vertex i = M.vert o) := by
  obtain ⟨n, S, hS, hn, h1, h2⟩ := T.exists_curve_X
  exact ⟨n, S, isSimple_of_card τ hY (fun m S => det_cls_curveCls_le hτ T.hA S)
    (fun m S => det_cls_curveCls_le hτ hB S) hBY hne S hS hn, hn, hS, h1, h2⟩
end GNW.CMap.TorusCoords
end

-- === MOD 184: GNW.TorusFiveRowsCore ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
section Setup
variable {τ : M.TorusCoords}
private lemma fr_det_zsmul (t : ℤ) (x y : ℤ × ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
private lemma fr_det_list_sum (l : List (ℤ × ℤ)) (Y : ℤ × ℤ) :
    det l.sum Y = (l.map fun x => det x Y).sum := by
  induction l with
  | nil => simp [det_zero_left]
  | cons x l ih => simp [det_add_left, ih]
private lemma fr_cover_face_eq (τ : M.TorusCoords) {G : D → ℤ × ℤ}
    (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {e e' : D} {w w' : ℤ × ℤ} (hf : M.face e = M.face e')
    (hw : w - G e = w' - G e') : τ.cover.face (e, w) = τ.cover.face (e', w') := by
  rw [M.face_eq_iff] at hf
  obtain ⟨k, hk⟩ := hf.exists_nat_pow_eq
  have key : ∀ j : ℕ, (τ.cover.φ ^ j) (e, w) = ((M.φ ^ j) e, w + (G ((M.φ ^ j) e) - G e)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply, pow_succ', Perm.mul_apply, hG]
      refine Prod.ext rfl ?_
      simp only
      abel
  apply (τ.cover.face_eq_iff _ _).2
  refine ⟨k, ?_⟩
  rw [zpow_natCast, key, hk]
  refine Prod.ext rfl ?_
  have : w' = w - G e + G e' := by rw [← sub_add_cancel w' (G e'), ← hw]
  simp only [this]
  abel
theorem cls_eq_card_smul {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a) :
    τ.cls A = ((M.famCycles A).card : ℤ) • a := by
  rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcA, Finset.sum_const, natCast_zsmul]
lemma fr_hpY {A : Finset D} (hA : M.IsFamily A) {a Γ : ℤ × ℤ}
    (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a) (hN : 0 < det (τ.cls A) Γ) : 0 < det a Γ := by
  rw [cls_eq_card_smul hA hcA, fr_det_zsmul] at hN
  exact pos_of_mul_pos_right hN (Int.natCast_nonneg _)
theorem exists_potential_of_max {A : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ) :
    ∃ P : M.Node → ℤ, ∀ x : M.Arc, M.IsArc A x → P x.src ≤ P x.tgt + det (M.arcCls τ.ω x) Γ := by
  refine exists_arcPotential (fun x => det (M.arcCls τ.ω x) Γ) fun W hW => ?_
  have hfam := hW.rewire_isFamily hA
  have hc : τ.cls (M.rewire A W) = τ.cls A - M.walkCls τ.ω W := hW.rewire_sum τ.ω τ.ω_α hA
  have hle := hmax _ hfam
  rw [hc, tdet_sub_left] at hle
  have : det (M.walkCls τ.ω W) Γ = (W.map fun x => det (M.arcCls τ.ω x) Γ).sum := by
    unfold walkCls
    rw [fr_det_list_sum, List.map_map]
    rfl
  linarith
public noncomputable def frG (τ : M.TorusCoords) : D → ℤ × ℤ := Classical.choose τ.exists_facePotential
lemma frG_spec (τ : M.TorusCoords) (d : D) : frG τ (M.φ d) = frG τ d + τ.ω d :=
  Classical.choose_spec τ.exists_facePotential d
public noncomputable def frH (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) : τ.cover.Face → ℤ :=
  Classical.choose (exists_height hτ A hA.balanced)
lemma frH_σ (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (p : D × ℤ × ℤ) :
    frH hτ hA (τ.cover.cornerFace (M.σ p.1, p.2)) =
      frH hτ hA (τ.cover.cornerFace p) + M.flow A (M.σ p.1) :=
  (Classical.choose_spec (exists_height hτ A hA.balanced)).1 p
lemma frH_shift (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (F : τ.cover.Face)
    (w : ℤ × ℤ) : frH hτ hA (τ.shiftFace w F) = frH hτ hA F + det (τ.cls A) w :=
  (Classical.choose_spec (exists_height hτ A hA.balanced)).2 F w
public noncomputable def rowSetup (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a Γ : ℤ × ℤ}
    (ha : Lattice.Primitive a) (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hN : 0 < det (τ.cls A) Γ)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ) :
    τ.TightSetup where
  A := A
  hA := hA
  Y := Γ
  p := a
  hp := ha
  hpY := fr_hpY hA hcA hN
  hcyc := fun d hd => hcA _ (Finset.mem_image_of_mem _ hd)
  hN := hN
  G := frG τ
  hG := frG_spec τ
  P := Classical.choose (exists_potential_of_max hA hmax)
  hP := Classical.choose_spec (exists_potential_of_max hA hmax)
  H := fun q => frH hτ hA (τ.cover.cornerFace q)
  H_σ := fun d z => frH_σ hτ hA (d, z)
  H_face := fun d z d' z' hf hw => by
    show frH hτ hA (τ.cover.face (M.σ d, z)) = frH hτ hA (τ.cover.face (M.σ d', z'))
    rw [fr_cover_face_eq τ (frG_spec τ) hf hw]
  H_shift := fun d z w => by
    show frH hτ hA (τ.cover.face (M.σ d, z + w)) = frH hτ hA (τ.cover.face (M.σ d, z)) + _
    rw [← frH_shift]
    rfl
  hsurj := hτ.2.1 Γ (by rintro rfl; rw [det_zero_right] at hN; exact lt_irrefl 0 hN)
theorem kℓ_le_N {k ℓ : ℕ} {a b Γ T XA XB : ℤ × ℤ} (hXA : XA = (k : ℤ) • a)
    (hXB : XB = (ℓ : ℤ) • b) (hd : XA - XB = Γ) (hTΓ : det T Γ = 1)
    (hSB : det XB Γ = det XA Γ) (hN : 0 < det XA Γ) : (k : ℤ) * ℓ ≤ det XA Γ := by
  have hXB' : XB = XA - Γ := by rw [← hd]; abel
  obtain ⟨x, hx⟩ : (k : ℤ) ∣ det XA T := ⟨det a T, by rw [hXA, fr_det_zsmul]⟩
  obtain ⟨y, hy⟩ : (ℓ : ℤ) ∣ det XA T + 1 := ⟨det b T, by
    have h1 : det XB T = det XA T + 1 := by
      rw [hXB', tdet_sub_left]
      have : det Γ T = -det T Γ := by simp only [det]; ring
      rw [this, hTΓ]; ring
    rw [← h1, hXB, fr_det_zsmul]⟩
  have hcop : IsCoprime (k : ℤ) ℓ := ⟨-x, y, by linear_combination hx - hy⟩
  have h1 : (k : ℤ) ∣ det XA Γ := ⟨det a Γ, by rw [hXA, fr_det_zsmul]⟩
  have h2 : (ℓ : ℤ) ∣ det XA Γ := ⟨det b Γ, by rw [← hSB, hXB, fr_det_zsmul]⟩
  exact Int.le_of_dvd hN (hcop.mul_dvd h1 h2)
end Setup
namespace TightSetup
variable {τ : M.TorusCoords} (St : τ.TightSetup)
public abbrev Gap : Type _ := {q : D × ℤ × ℤ // q.1 ∈ St.A}
public def gAdd (g : St.Gap) (w : ℤ × ℤ) : St.Gap := ⟨(g.1.1, g.1.2 + w), g.2⟩
public noncomputable def gNext : Perm St.Gap where
  toFun g := ⟨(M.rowNext St.A g.1.1, g.1.2 + τ.ω g.1.1), St.hA.rowNext_mem g.2⟩
  invFun g := ⟨(M.rowPrev St.A g.1.1, g.1.2 - τ.ω (M.rowPrev St.A g.1.1)), St.hA.rowPrev_mem g.2⟩
  left_inv g := by
    obtain ⟨⟨o, z⟩, ho⟩ := g
    refine Subtype.ext (Prod.ext (St.hA.rowPrev_rowNext ho) ?_)
    show z + τ.ω o - τ.ω (M.rowPrev St.A (M.rowNext St.A o)) = z
    rw [St.hA.rowPrev_rowNext ho, add_sub_cancel_right]
  right_inv g := by
    obtain ⟨⟨o, z⟩, ho⟩ := g
    refine Subtype.ext (Prod.ext (St.hA.rowNext_rowPrev ho) ?_)
    show z - τ.ω (M.rowPrev St.A o) + τ.ω (M.rowPrev St.A o) = z
    exact sub_add_cancel _ _
public def gRow (g : St.Gap) : ℤ := St.lev g.1.1 g.1.2
public def gArc (g h : St.Gap) : Prop :=
  ∃ x : M.Arc, M.IsArc St.A x ∧ x.src = Sum.inl g.1.1 ∧ x.tgt = Sum.inl h.1.1 ∧
    h.1.2 = g.1.2 + M.arcCls τ.ω x
@[simp] lemma gAdd_val (g : St.Gap) (w : ℤ × ℤ) : (St.gAdd g w).1 = (g.1.1, g.1.2 + w) := rfl
@[simp] lemma gNext_val (g : St.Gap) :
    (St.gNext g).1 = (M.rowNext St.A g.1.1, g.1.2 + τ.ω g.1.1) := rfl
lemma gAdd_zero (g : St.Gap) : St.gAdd g 0 = g := Subtype.ext (Prod.ext rfl (add_zero _))
lemma gAdd_add (g : St.Gap) (v w : ℤ × ℤ) : St.gAdd (St.gAdd g v) w = St.gAdd g (v + w) :=
  Subtype.ext (Prod.ext rfl (add_assoc _ _ _))
lemma gAdd_inj (g : St.Gap) (v w : ℤ × ℤ) (h : St.gAdd g v = St.gAdd g w) : v = w :=
  add_left_cancel (congrArg (fun x : St.Gap => x.1.2) h)
lemma gRow_add (g : St.Gap) (w : ℤ × ℤ) :
    St.gRow (St.gAdd g w) = St.gRow g + det (τ.cls St.A) w :=
  St.lev_shift _ _ _
lemma gRow_next (g : St.Gap) : St.gRow (St.gNext g) = St.gRow g :=
  St.lev_rowNext g.2 g.1.2
lemma gNext_add (g : St.Gap) (w : ℤ × ℤ) : St.gNext (St.gAdd g w) = St.gAdd (St.gNext g) w :=
  Subtype.ext (Prod.ext rfl (add_right_comm _ _ _))
lemma gNext_pow_val (n : ℕ) (g : St.Gap) : ((St.gNext ^ n) g).1 = St.rowsPf_nx^[n] g.1 := by
  induction n with
  | zero => rw [pow_zero, Perm.one_apply]; rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl
lemma gNext_zpow_sub (m n : ℕ) (x : St.Gap) :
    (St.gNext ^ ((m : ℤ) - n)) ((St.gNext ^ n) x) = (St.gNext ^ m) x := by
  rw [zpow_sub, Perm.mul_apply, zpow_natCast, zpow_natCast, Perm.inv_def, Equiv.symm_apply_apply]
theorem gSame_row (g h : St.Gap) (hr : St.gRow g = St.gRow h) :
    ∃ k : ℤ, (St.gNext ^ k) g = h := by
  obtain ⟨⟨o₁, z₁⟩, h₁⟩ := g
  obtain ⟨⟨o₂, z₂⟩, h₂⟩ := h
  have hl : St.lev o₁ z₁ = St.lev o₂ z₂ := hr
  obtain ⟨j, hj⟩ := St.rowsPf_same_orb h₁ h₂ hl
  have hiter : St.rowsPf_nx^[j] (o₁, z₁) = (o₂, z₁ + St.rowsPf_S o₁ j) := by
    rw [St.rowsPf_nx_iter, hj]
  have hlev : St.lev o₂ (z₁ + St.rowsPf_S o₁ j) = St.lev o₁ z₁ := by
    have h := St.rowsPf_lev_iter (q := (o₁, z₁)) h₁ j
    rw [hiter] at h
    exact h
  have hw : det St.p (z₂ - (z₁ + St.rowsPf_S o₁ j)) = 0 := by
    have h := St.lev_shift o₂ (z₁ + St.rowsPf_S o₁ j) (z₂ - (z₁ + St.rowsPf_S o₁ j))
    rw [add_sub_cancel, rowsPf_det_cls, hlev, hl] at h
    have hk := St.rowsPf_k_pos
    have h0 : (St.rowsPf_k : ℤ) * det St.p (z₂ - (z₁ + St.rowsPf_S o₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · exact h'
  obtain ⟨s, hs⟩ := Lattice.eq_smul_of_det_eq_zero St.hp (V := z₂ - (z₁ + St.rowsPf_S o₁ j)) (by
    simp only [det] at hw
    simp only [Lattice.det]
    linarith)
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, s = a - b :=
    ⟨s.toNat, (-s).toNat, (Int.toNat_sub_toNat_neg s).symm⟩
  let g₀ : St.Gap := ⟨(o₁, z₁ - (b : ℤ) • St.p), h₁⟩
  have e1 : (St.gNext ^ (b * minimalPeriod (M.rowNext St.A) o₁)) g₀ = ⟨(o₁, z₁), h₁⟩ := by
    apply Subtype.ext
    rw [gNext_pow_val]
    show St.rowsPf_nx^[b * minimalPeriod (M.rowNext St.A) o₁] (o₁, z₁ - (b : ℤ) • St.p) = (o₁, z₁)
    rw [St.rowsPf_nx_period_mul h₁, sub_add_cancel]
  have e2 : (St.gNext ^ (j + a * minimalPeriod (M.rowNext St.A) o₁)) g₀ = ⟨(o₂, z₂), h₂⟩ := by
    apply Subtype.ext
    rw [gNext_pow_val]
    show St.rowsPf_nx^[j + a * minimalPeriod (M.rowNext St.A) o₁] (o₁, z₁ - (b : ℤ) • St.p) =
      (o₂, z₂)
    rw [Function.iterate_add_apply, St.rowsPf_nx_period_mul h₁, St.rowsPf_nx_iter]
    simp only
    rw [hj]
    congr 1
    have hz : z₂ = (z₂ - (z₁ + St.rowsPf_S o₁ j)) + (z₁ + St.rowsPf_S o₁ j) := by abel
    rw [hz, hs, hab, sub_smul]
    abel
  refine ⟨((j + a * minimalPeriod (M.rowNext St.A) o₁ : ℕ) : ℤ) -
    ((b * minimalPeriod (M.rowNext St.A) o₁ : ℕ) : ℤ), ?_⟩
  rw [← e1, St.gNext_zpow_sub, e2]
theorem gNext_pow_ne (g : St.Gap) (k : ℤ) (hk : k ≠ 0) : (St.gNext ^ k) g ≠ g := by
  have hnat : ∀ n : ℕ, 0 < n → (St.gNext ^ n) g ≠ g := by
    intro n hn h
    obtain ⟨⟨o, z⟩, ho⟩ := g
    have hfix : IsPeriodicPt St.rowsPf_nx n (o, z) := by
      have := congrArg Subtype.val h
      rw [gNext_pow_val] at this
      exact this
    have h2 : St.rowsPf_nx^[n * minimalPeriod (M.rowNext St.A) o] (o, z) = (o, z) :=
      hfix.mul_const _
    rw [St.rowsPf_nx_period_mul ho] at h2
    have h3 : (n : ℤ) • St.p = 0 :=
      add_left_cancel ((congrArg Prod.snd h2).trans (add_zero z).symm)
    have h4 := Lattice.eq_zero_of_smul_eq_zero St.hp.ne_zero h3
    omega
  rcases lt_or_gt_of_ne hk with hk | hk
  · intro h
    apply hnat k.natAbs (by omega)
    have e : ((k.natAbs : ℕ) : ℤ) = -k := by omega
    calc (St.gNext ^ k.natAbs) g = (St.gNext ^ ((k.natAbs : ℕ) : ℤ)) g := by rw [zpow_natCast]
      _ = (St.gNext ^ (-k)) g := by rw [e]
      _ = (St.gNext ^ (-k)) ((St.gNext ^ k) g) := by rw [h]
      _ = g := by rw [zpow_neg, Perm.inv_def, Equiv.symm_apply_apply]
  · have e : k = ((k.natAbs : ℕ) : ℤ) := by omega
    rw [e, zpow_natCast]
    exact hnat _ (by omega)
lemma H_bound {o : D} (ho : o ∈ St.A) {c : D} (hc : M.vert c = M.vert o) (z : ℤ × ℤ) :
    St.lev o z ≤ St.H (c, z) ∧ St.H (c, z) ≤ St.lev o z + 1 := by
  obtain ⟨m, L, -, -, -, -, -, hcov, hH⟩ := St.vertex_struct ho
  obtain ⟨j, hj, rfl⟩ := hcov c hc
  rw [hH j hj z]
  split_ifs <;> omega
theorem gArc_next (g : St.Gap) : St.gArc g (St.gNext g) := by
  obtain ⟨⟨o, z⟩, ho⟩ := g
  refine ⟨⟨M.vIn St.A (M.head o), none, M.vOut St.A (M.head o)⟩, Or.inl ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · exact St.hA.vIn_head ho
  · show M.vOut St.A (M.head o) = Sum.inl (M.rowNext St.A o)
    rw [← St.hA.vert_rowNext ho]
    exact St.hA.vOut_vert (St.hA.rowNext_mem ho)
  · show z + τ.ω o = z + M.arcCls τ.ω ⟨M.vIn St.A (M.head o), none, M.vOut St.A (M.head o)⟩
    simp only [arcCls, St.hA.vIn_head ho, nodeVolt, labVolt, add_zero]
theorem gArc_row {g h : St.Gap} (hgh : St.gArc g h) :
    St.gRow h ≤ St.gRow g + 1 ∧ St.gRow g ≤ St.gRow h + 1 := by
  obtain ⟨⟨d1, z⟩, hd1'⟩ := g
  obtain ⟨⟨d2, z2⟩, hd2'⟩ := h
  have hd1 : d1 ∈ St.A := hd1'
  have hd2 : d2 ∈ St.A := hd2'
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  show St.lev d2 z2 ≤ St.lev d1 z + 1 ∧ St.lev d1 z ≤ St.lev d2 z2 + 1
  have hsrc' : x.src = Sum.inl d1 := hsrc
  have htgt' : x.tgt = Sum.inl d2 := htgt
  have hpos' : z2 = z + M.arcCls τ.ω x := hpos
  clear hsrc htgt hpos
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · dsimp only at hsrc' htgt' hpos'
    obtain ⟨-, h1⟩ := vIn_spec hsrc'
    obtain ⟨-, h2⟩ := vOut_spec htgt'
    have he : d2 = M.rowNext St.A d1 := St.hA.eq_rowNext hd1 hd2 (h2.trans h1.symm)
    subst he
    have hz : z2 = z + τ.ω d1 := by
      rw [hpos']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_zero]
    subst hz
    have := St.lev_rowNext hd1 z
    omega
  · dsimp only at hsrc' htgt' hpos'
    obtain ⟨-, h1⟩ := vIn_spec hsrc'
    obtain ⟨-, h2⟩ := vOut_spec htgt'
    have ho1 := St.hA.rowNext_mem hd1
    have hvo1 : M.vert (M.rowNext St.A d1) = M.vert e := (St.hA.vert_rowNext hd1).trans h1
    have hz : z2 = z + τ.ω d1 + τ.ω e := by
      rw [hpos']
      simp only [arcCls, hsrc', nodeVolt, labVolt, add_assoc]
    subst hz
    have hr1 := St.lev_rowNext hd1 z
    have hc1 : M.vert (M.σ.symm e) = M.vert (M.rowNext St.A d1) := by
      rw [hvo1, ← M.vert_σ (M.σ.symm e), Equiv.apply_symm_apply]
    have hc2 : M.vert (M.α e) = M.vert d2 := h2.symm
    have B1 := St.H_bound ho1 hc1 (z + τ.ω d1)
    have B2 := St.H_bound hd2 hc2 (z + τ.ω d1 + τ.ω e)
    have heq : St.H (M.σ.symm e, z + τ.ω d1) = St.H (M.α e, z + τ.ω d1 + τ.ω e) := by
      apply St.H_face
      · rw [Equiv.apply_symm_apply, M.face_eq_iff]
        exact ⟨1, by rw [zpow_one]; rfl⟩
      · rw [Equiv.apply_symm_apply]
        have e' : St.G (M.σ (M.α e)) = St.G e + τ.ω e := St.hG e
        rw [e']
        abel
    omega
theorem gArc_add (g h : St.Gap) (w : ℤ × ℤ) (hgh : St.gArc g h) :
    St.gArc (St.gAdd g w) (St.gAdd h w) := by
  obtain ⟨x, hx, hs, ht, hp⟩ := hgh
  refine ⟨x, hx, hs, ht, ?_⟩
  show h.1.2 + w = g.1.2 + w + M.arcCls τ.ω x
  rw [hp, add_right_comm]
lemma isArc_src (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) {x : M.Arc}
    (hx : M.IsArc St.A x) : ∃ d ∈ St.A, x.src = Sum.inl d := by
  have : ∃ v, x.src = M.vIn St.A v := by
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨d, hd, rfl⟩ := hspan v
  exact ⟨_, St.hA.rowPrev_mem hd, hv.trans (St.hA.vIn_vert hd)⟩
lemma isArc_tgt (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) {x : M.Arc}
    (hx : M.IsArc St.A x) : ∃ d ∈ St.A, x.tgt = Sum.inl d := by
  have : ∃ v, x.tgt = M.vOut St.A v := by
    rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  obtain ⟨d, hd, rfl⟩ := hspan v
  exact ⟨d, hd, hv.trans (St.hA.vOut_vert hd)⟩
theorem reach_walk {g h : St.Gap} (hr : Relation.ReflTransGen St.gArc g h) :
    ∃ W : List M.Arc, (∀ x ∈ W, M.IsArc St.A x) ∧
      (Sum.inl g.1.1 :: W.map Arc.tgt) = W.map Arc.src ++ [Sum.inl h.1.1] ∧
      h.1.2 = g.1.2 + M.walkCls τ.ω W := by
  induction hr with
  | refl => exact ⟨[], fun x hx => by simp at hx, rfl, by simp [walkCls]⟩
  | tail _ hbc ih =>
    obtain ⟨W, hW, hch, hpos⟩ := ih
    obtain ⟨x, hx, hsrc, htgt, hp⟩ := hbc
    refine ⟨W ++ [x], fun y hy => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hW y hy
      · rw [List.mem_singleton.1 hy]; exact hx
    · rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        ← List.cons_append, hch, hsrc, htgt]
    · rw [hp, hpos, walkCls_append, add_assoc]
      simp [walkCls]
theorem walk_reach (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) :
    ∀ (W : List M.Arc) (g : St.Gap) (y : M.Node), (∀ x ∈ W, M.IsArc St.A x) →
      (Sum.inl g.1.1 :: W.map Arc.tgt) = W.map Arc.src ++ [y] →
      ∃ h : St.Gap, Sum.inl h.1.1 = y ∧ h.1.2 = g.1.2 + M.walkCls τ.ω W ∧
        Relation.ReflTransGen St.gArc g h
  | [], g, y, _, hch => ⟨g, by simpa using hch, by simp [walkCls], .refl⟩
  | x :: W, g, y, hW, hch => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hch
    obtain ⟨h1, h2⟩ := hch
    obtain ⟨d, hd, hdt⟩ := St.isArc_tgt hspan (hW x (by simp))
    obtain ⟨h, hy, hpos, hr⟩ := walk_reach hspan W ⟨(d, g.1.2 + M.arcCls τ.ω x), hd⟩ y
      (fun x' hx' => hW x' (List.mem_cons_of_mem _ hx'))
      (by show Sum.inl d :: _ = _; rw [← hdt]; exact h2)
    refine ⟨h, hy, ?_, Relation.ReflTransGen.head ⟨x, hW x (by simp), h1.symm, hdt, rfl⟩ hr⟩
    rw [hpos]
    simp only [walkCls, List.map_cons, List.sum_cons]
    abel
private lemma fr_rotate_one (x : M.Arc) (W : List M.Arc) : (x :: W).rotate 1 = W ++ [x] :=
  (List.rotate_cons_succ W x 0).trans (List.rotate_zero _)
theorem gSeven (hseven : ∀ W : List M.Arc, M.IsClosedWalk St.A W →
      0 ≤ det (M.walkCls τ.ω W) St.Y ∧
        (det (M.walkCls τ.ω W) St.Y = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • St.Y))
    (g : St.Gap) (w : ℤ × ℤ) (hr : Relation.ReflTransGen St.gArc g (St.gAdd g w)) :
    0 ≤ det w St.Y ∧ (det w St.Y = 0 → ∃ j : ℕ, w = (j : ℤ) • St.Y) := by
  obtain ⟨W, hW, hch, hpos⟩ := St.reach_walk hr
  have hw : w = M.walkCls τ.ω W := add_left_cancel hpos
  subst hw
  cases W with
  | nil => exact ⟨by simp [walkCls, det_zero_left], fun _ => ⟨0, by simp [walkCls]⟩⟩
  | cons x W =>
    refine hseven _ ⟨List.cons_ne_nil _ _, hW, ?_⟩
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hch
    obtain ⟨h1, h2⟩ := hch
    rw [fr_rotate_one, List.map_append, List.map_singleton, List.map_cons, ← h1]
    exact h2
theorem gCyc (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (hcyc : ∃ W : List M.Arc, M.IsClosedWalk St.A W ∧ M.walkCls τ.ω W = St.Y) :
    ∃ g : St.Gap, Relation.ReflTransGen St.gArc g (St.gAdd g St.Y) := by
  obtain ⟨W, hW, hcls⟩ := hcyc
  obtain ⟨x, W', rfl⟩ := List.exists_cons_of_ne_nil hW.ne_nil
  obtain ⟨d, hd, hsrc⟩ := St.isArc_src hspan (hW.arc x (by simp))
  have hchain : (x :: W').map Arc.tgt = W'.map Arc.src ++ [x.src] := by
    have := hW.chain
    rw [fr_rotate_one, List.map_append, List.map_singleton] at this
    exact this
  have hch : (Sum.inl d :: (x :: W').map Arc.tgt) = (x :: W').map Arc.src ++ [x.src] := by
    rw [hchain, List.map_cons, List.cons_append, hsrc]
  obtain ⟨h, hy, hpos, hr⟩ := St.walk_reach hspan (x :: W') ⟨(d, 0), hd⟩ x.src hW.arc hch
  refine ⟨⟨(d, 0), hd⟩, ?_⟩
  have e : h = St.gAdd ⟨(d, 0), hd⟩ St.Y := by
    apply Subtype.ext
    apply Prod.ext
    · rw [hsrc] at hy
      exact Sum.inl.inj hy
    · show h.1.2 = 0 + St.Y
      rw [hpos, hcls]
  rw [← e]
  exact hr
public noncomputable def coverRowGraph (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (T : ℤ × ℤ) (hTΓ : det T St.Y = 1) (k ℓ : ℕ) (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ)
    (hσk : (k : ℤ) ≤ det (τ.cls St.A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ det (τ.cls St.A) St.Y - det (τ.cls St.A) T)
    (hNkℓ : (k : ℤ) * ℓ ≤ det (τ.cls St.A) St.Y)
    (hseven : ∀ W : List M.Arc, M.IsClosedWalk St.A W →
      0 ≤ det (M.walkCls τ.ω W) St.Y ∧
        (det (M.walkCls τ.ω W) St.Y = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • St.Y))
    (hcyc : ∃ W : List M.Arc, M.IsClosedWalk St.A W ∧ M.walkCls τ.ω W = St.Y) :
    GNW.Five.RowGraph where
  X := St.Gap
  add := St.gAdd
  add_zero := St.gAdd_zero
  add_add := St.gAdd_add
  add_inj := St.gAdd_inj
  row := St.gRow
  Acls := τ.cls St.A
  row_add := St.gRow_add
  next := St.gNext
  row_next := St.gRow_next
  next_add := St.gNext_add
  same_row := St.gSame_row
  next_pow_ne := St.gNext_pow_ne
  arc := St.gArc
  arc_next := St.gArc_next
  arc_row := fun _ _ h => St.gArc_row h
  arc_add := St.gArc_add
  Γ := St.Y
  T := T
  hTΓ := hTΓ
  k := k
  ℓ := ℓ
  hk2 := hk2
  hℓ2 := hℓ2
  hσk := hσk
  hβ := hβ
  hNkℓ := hNkℓ
  seven := St.gSeven hseven
  cycΓ := St.gCyc hspan hcyc
end TightSetup
end GNW.CMap.TorusCoords
end

-- === MOD 185: GNW.TorusFiveSeven ===
section
namespace GNW.CMap.TorusCoords
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords)
private lemma det_sub_left_aux (x y z : ℤ × ℤ) : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
lemma ne_zero_of_det_eq_one {T Γ : ℤ × ℤ} (h : det T Γ = 1) : Γ ≠ 0 := by
  rintro rfl
  rw [GNW.det_zero_right] at h
  exact zero_ne_one h
theorem walkCls_seven_simple {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ)
    {W : List M.Arc} (hW : M.IsSimpleClosedWalk A W) :
    0 ≤ det (M.walkCls τ.ω W) Γ ∧
      (det (M.walkCls τ.ω W) Γ = 0 → M.walkCls τ.ω W = 0 ∨ M.walkCls τ.ω W = Γ) := by
  have hF : M.IsFamily (M.rewire A W) := hW.rewire_isFamily hA
  have hc : τ.cls (M.rewire A W) = τ.cls A - M.walkCls τ.ω W :=
    hW.rewire_sum τ.ω τ.ω_α hA
  have h1 := hmax _ hF
  rw [hc, det_sub_left_aux] at h1
  refine ⟨by linarith, fun h0 => ?_⟩
  have heq : det (τ.cls (M.rewire A W)) Γ = det (τ.cls A) Γ := by
    rw [hc, det_sub_left_aux, h0, sub_zero]
  rcases hedge _ hF heq with h | h
  · rw [hc] at h
    exact Or.inl (sub_eq_self.1 h)
  · rw [hc] at h
    right
    rw [← hd, ← h]
    abel
private lemma list_seven {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∀ Ws : List (List M.Arc), (∀ W ∈ Ws, M.IsSimpleClosedWalk A W) →
      0 ≤ det (Ws.map (M.walkCls τ.ω)).sum Γ ∧
      (det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 →
        ∀ W ∈ Ws, M.walkCls τ.ω W = 0 ∨ M.walkCls τ.ω W = Γ)
  | [], _ => by
    refine ⟨?_, fun _ W hW => by simp at hW⟩
    simp only [List.map_nil, List.sum_nil, GNW.det_zero_left, le_refl]
  | W :: Ws, hWs => by
    have h1 := walkCls_seven_simple τ hA hmax hedge hd (hWs W (by simp))
    have h2 := list_seven hA hmax hedge hd Ws (fun W' h => hWs W' (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, GNW.det_add_left]
    refine ⟨by linarith [h1.1, h2.1], fun h0 W' hW' => ?_⟩
    have e1 : det (M.walkCls τ.ω W) Γ = 0 := by linarith [h1.1, h2.1]
    have e2 : det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 := by linarith [h1.1, h2.1]
    rcases List.mem_cons.1 hW' with rfl | hW'
    · exact h1.2 e1
    · exact h2.2 e2 W' hW'
private lemma sum_eq_nsmul_of_zero_or (Γ : ℤ × ℤ) :
    ∀ L : List (ℤ × ℤ), (∀ x ∈ L, x = 0 ∨ x = Γ) → ∃ j : ℕ, L.sum = (j : ℤ) • Γ
  | [], _ => ⟨0, by simp⟩
  | x :: L, hL => by
    obtain ⟨j, hj⟩ := sum_eq_nsmul_of_zero_or Γ L (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons, hj]
    rcases hL x (by simp) with rfl | rfl
    · exact ⟨j, zero_add _⟩
    · refine ⟨j + 1, ?_⟩
      rw [Nat.cast_succ, add_smul, one_smul]
      abel
theorem walkCls_seven {A B : Finset D} (hA : M.IsFamily A) {Γ : ℤ × ℤ}
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ)
    {W : List M.Arc} (hW : M.IsClosedWalk A W) :
    0 ≤ det (M.walkCls τ.ω W) Γ ∧
      (det (M.walkCls τ.ω W) Γ = 0 → ∃ j : ℕ, M.walkCls τ.ω W = (j : ℤ) • Γ) := by
  obtain ⟨Ws, hWs, -, hsum⟩ := hW.exists_simpleDecomp τ.ω
  rw [← hsum]
  have h := list_seven τ hA hmax hedge hd Ws hWs
  refine ⟨h.1, fun h0 => sum_eq_nsmul_of_zero_or Γ _ fun x hx => ?_⟩
  obtain ⟨W', hW', rfl⟩ := List.mem_map.1 hx
  exact h.2 h0 W' hW'
theorem exists_simple_walkCls_eq {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∃ W : List M.Arc, M.IsSimpleClosedWalk A W ∧ M.walkCls τ.ω W = Γ := by
  obtain ⟨Ws, hWs, -, hsum⟩ := CMap.arcsAB_decomp τ.ω τ.ω_α hA hB
  have hsum' : (Ws.map (M.walkCls τ.ω)).sum = Γ := hsum.trans hd
  have h := list_seven τ hA hmax hedge hd Ws hWs
  have h0 : det (Ws.map (M.walkCls τ.ω)).sum Γ = 0 := by rw [hsum', GNW.det_self]
  by_contra hne
  apply hΓ
  rw [← hsum']
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨W', hW', rfl⟩ := List.mem_map.1 hx
  exact (h.2 h0 W' hW').resolve_right fun h' => hne ⟨W', hWs W' hW', h'⟩
theorem exists_simple_walkCls_eq_of_det {A B : Finset D} (hA : M.IsFamily A) (hB : M.IsFamily B)
    {Γ T : ℤ × ℤ} (hTΓ : det T Γ = 1)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    (hd : τ.cls A - τ.cls B = Γ) :
    ∃ W : List M.Arc, M.IsSimpleClosedWalk A W ∧ M.walkCls τ.ω W = Γ :=
  exists_simple_walkCls_eq τ hA hB (ne_zero_of_det_eq_one hTΓ) hmax hedge hd
end GNW.CMap.TorusCoords
end

-- === MOD 186: GNW.TorusFiveData ===
section
namespace GNW.CMap.TorusCoords
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
public structure FiveData (ρ : G.RotationSystem) (τ : ρ.toCMap.TorusCoords) where
  h4 : G.IsKVertexConnected 4
  hnp : ¬ G.IsPlanar
  hT : ρ.toCMap.IsTorus
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  A : Finset G.Dart
  B : Finset G.Dart
  hA : ρ.toCMap.IsFamily A
  hB : ρ.toCMap.IsFamily B
  hAspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v
  a : ℤ × ℤ
  b : ℤ × ℤ
  ha : Lattice.Primitive a
  hb : Lattice.Primitive b
  hcA : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a
  hcB : ∀ C ∈ ρ.toCMap.famCycles B, τ.cls C = b
  k : ℕ
  ℓ : ℕ
  hk : (ρ.toCMap.famCycles A).card = k
  hℓ : (ρ.toCMap.famCycles B).card = ℓ
  hk2 : 2 ≤ k
  hℓ2 : 2 ≤ ℓ
  n : ℕ
  S : ρ.toCMap.VFCurve n
  hS : S.IsSimple
  hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)
  hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S)
  hd : τ.cls A - τ.cls B = τ.curveCls S
  hmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
    det (τ.cls A') (τ.curveCls S) ≤ det (τ.cls A) (τ.curveCls S)
  hedge : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
    det (τ.cls A') (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) →
    τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B
  T : ℤ × ℤ
  hTΓ : det T (τ.curveCls S) = 1
  hσk : (k : ℤ) ≤ det (τ.cls A) T
  hβ : (k : ℤ) + ℓ - 1 ≤ (n + 1 : ℤ) - det (τ.cls A) T
  n' : ℕ
  S' : ρ.toCMap.VFCurve n'
  hS' : S'.IsSimple
  hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S')
  hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0
  hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
    a₀ ≤ n + 1 - k
end GNW.CMap.TorusCoords
end

-- === MOD 187: GNW.TorusFiveRows ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords
section General
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
public noncomputable def fiveRowGraph (hτ : τ.IsGood) {A B : Finset D} (hA : M.IsFamily A)
    (hB : M.IsFamily B) (hspan : ∀ v : M.Vertex, ∃ d ∈ A, M.vert d = v) {a b : ℤ × ℤ}
    (ha : Lattice.Primitive a) (hcA : ∀ C ∈ M.famCycles A, τ.cls C = a)
    (hcB : ∀ C ∈ M.famCycles B, τ.cls C = b) {k ℓ : ℕ} (hk : (M.famCycles A).card = k)
    (hℓ : (M.famCycles B).card = ℓ) (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ) {Γ : ℤ × ℤ}
    (hN : 0 < det (τ.cls A) Γ) (hSB : det (τ.cls B) Γ = det (τ.cls A) Γ)
    (hd : τ.cls A - τ.cls B = Γ)
    (hmax : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ ≤ det (τ.cls A) Γ)
    (hedge : ∀ A' : Finset D, M.IsFamily A' → det (τ.cls A') Γ = det (τ.cls A) Γ →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    {T : ℤ × ℤ} (hTΓ : det T Γ = 1) (hσk : (k : ℤ) ≤ det (τ.cls A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ det (τ.cls A) Γ - det (τ.cls A) T) : GNW.Five.RowGraph :=
  (rowSetup hτ hA ha hcA hN hmax).coverRowGraph hspan T hTΓ k ℓ hk2 hℓ2 hσk hβ
    (kℓ_le_N (XA := τ.cls A) (XB := τ.cls B) (a := a) (b := b)
      (by rw [cls_eq_card_smul hA hcA, hk]) (by rw [cls_eq_card_smul hB hcB, hℓ]) hd hTΓ hSB hN)
    (fun _ hW => walkCls_seven τ hA hmax hedge hd hW)
    ((exists_simple_walkCls_eq_of_det τ hA hB hTΓ hmax hedge hd).imp
      fun _ hW => ⟨hW.1.toIsClosedWalk, hW.2⟩)
end General
namespace FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
lemma N_pos : 0 < det (τ.cls F.A) (τ.curveCls F.S) := by
  rw [← F.hSA]; omega
lemma hβ' : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.A) (τ.curveCls F.S) - det (τ.cls F.A) F.T := by
  have h := F.hSA
  push_cast at h
  rw [← h]
  exact F.hβ
public noncomputable def setup : τ.TightSetup := rowSetup F.hτ F.hA F.ha F.hcA F.N_pos F.hmax
public noncomputable def coverRowGraph : GNW.Five.RowGraph :=
  fiveRowGraph F.hτ F.hA F.hB F.hAspan F.ha F.hcA F.hcB F.hk F.hℓ F.hk2 F.hℓ2 F.N_pos F.hSB F.hd
    F.hmax F.hedge F.hTΓ F.hσk F.hβ'
lemma setup_A : F.setup.A = F.A := rfl
lemma setup_Y : F.setup.Y = τ.curveCls F.S := rfl
lemma setup_p : F.setup.p = F.a := rfl
lemma setup_H (q : G.Dart × ℤ × ℤ) : F.setup.H q = frH F.hτ F.hA (τ.cover.cornerFace q) := rfl
lemma setup_lev (o : G.Dart) (z : ℤ × ℤ) : F.setup.lev o z = F.setup.H (ρ.toCMap.σ.symm o, z) :=
  rfl
lemma coverRowGraph_X : F.coverRowGraph.X = {q : G.Dart × ℤ × ℤ // q.1 ∈ F.A} := rfl
lemma coverRowGraph_X' : F.coverRowGraph.X = F.setup.Gap := rfl
lemma coverRowGraph_add : F.coverRowGraph.add = F.setup.gAdd := rfl
lemma coverRowGraph_next : F.coverRowGraph.next = F.setup.gNext := rfl
lemma coverRowGraph_row : F.coverRowGraph.row = F.setup.gRow := rfl
lemma coverRowGraph_arc : F.coverRowGraph.arc = F.setup.gArc := rfl
lemma coverRowGraph_Acls : F.coverRowGraph.Acls = τ.cls F.A := rfl
lemma coverRowGraph_Γ : F.coverRowGraph.Γ = τ.curveCls F.S := rfl
lemma coverRowGraph_T : F.coverRowGraph.T = F.T := rfl
lemma coverRowGraph_k : F.coverRowGraph.k = F.k := rfl
lemma coverRowGraph_ℓ : F.coverRowGraph.ℓ = F.ℓ := rfl
lemma add_val (g : F.setup.Gap) (w : ℤ × ℤ) :
    (F.coverRowGraph.add g w : F.setup.Gap).1 = (g.1.1, g.1.2 + w) := rfl
lemma next_val (g : F.setup.Gap) :
    (F.coverRowGraph.next g : F.setup.Gap).1 =
      (ρ.toCMap.rowNext F.A g.1.1, g.1.2 + τ.ω g.1.1) := rfl
lemma row_val (g : F.setup.Gap) : F.coverRowGraph.row g = F.setup.lev g.1.1 g.1.2 := rfl
lemma arc_iff (g h : F.setup.Gap) :
    F.coverRowGraph.arc g h ↔ ∃ x : ρ.toCMap.Arc, ρ.toCMap.IsArc F.A x ∧
      x.src = Sum.inl g.1.1 ∧ x.tgt = Sum.inl h.1.1 ∧ h.1.2 = g.1.2 + ρ.toCMap.arcCls τ.ω x :=
  Iff.rfl
end FiveData
end GNW.CMap.TorusCoords
end

-- === MOD 188: GNW.TorusFiveMain ===
section
namespace GNW.CMap.TorusCoords.FiveData
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)
theorem hamiltonian_of_parts (hShort : ¬ G.IsHamiltonian → F.coverRowGraph.ShortArc)
    (hDisc : ∀ {Pm Qm : F.coverRowGraph.X}, F.coverRowGraph.RewiringPoints Pm Qm →
      G.IsHamiltonian) :
    G.IsHamiltonian := by
  by_contra hH
  obtain ⟨Pm, Qm, hPQ⟩ := F.coverRowGraph.exists_rewiring_points (hShort hH)
  exact hH (hDisc hPQ)
end GNW.CMap.TorusCoords.FiveData
end

-- === MOD 189: GNW.TorusFiveShortCross ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def fsWch (L : List D) (x : D) : ℤ := (L.map fun d => if x = d then (1 : ℤ) else 0).sum
lemma fsWch_cons (d : D) (L : List D) (x : D) :
    fsWch (d :: L) x = (if x = d then 1 else 0) + fsWch L x := by
  simp only [fsWch, List.map_cons, List.sum_cons]
lemma fs_ite_α_eq (x d : D) :
    (if M.α x = d then (1 : ℤ) else 0) = if x = M.α d then 1 else 0 := by
  by_cases h : x = M.α d
  · subst h; simp [M.α_α]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [← h', M.α_α]
lemma fs_ite_eq_comm {β : Type*} [DecidableEq β] (a b : β) :
    (if a = b then (1 : ℤ) else 0) = if b = a then 1 else 0 := by
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
lemma fsSum_rev_α {β : Type*} [AddCommGroup β] (L : List D) (g : D → β)
    (hg : ∀ d, g (M.α d) = -g d) : ((L.reverse.map M.α).map g).sum = -(L.map g).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, hg, ih]
    abel
lemma fsFlowN_wch_cons (d : D) (L : List D) (x : D) :
    M.flowN (fsWch (d :: L)) x =
      ((if x = d then 1 else 0) - (if x = M.α d then 1 else 0)) + M.flowN (fsWch L) x := by
  simp only [flowN, fsWch_cons, fs_ite_α_eq]
  ring
lemma fsWch_bd : ∀ {u w : M.Vertex} {L : List D}, M.IsVWalk u L w → ∀ v : M.Vertex,
    ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), M.flowN (fsWch L) d =
      (if v = u then 1 else 0) - (if v = w then 1 else 0)
  | u, w, [], h, v => by
    simp only [isVWalk_nil] at h
    subst h
    simp [flowN, fsWch]
  | u, w, d :: L, h, v => by
    simp only [isVWalk_cons] at h
    have ih := fsWch_bd h.2 v
    rw [Finset.sum_congr rfl fun x _ => fsFlowN_wch_cons d L x, Finset.sum_add_distrib, ih,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e : M.vert (M.α d) = M.head d := rfl
    rw [e, h.1, fs_ite_eq_comm u v, fs_ite_eq_comm (M.head d) v]
    ring
lemma fsPairN_wch (τ : M.TorusCoords) : ∀ L : List D, τ.pairN (fsWch L) = (L.map τ.ω).sum
  | [] => by simp [TorusCoords.pairN, fsWch]
  | d :: L => by
    have ih := fsPairN_wch τ L
    unfold TorusCoords.pairN at ih ⊢
    simp only [fsWch_cons, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ih, List.map_cons, List.sum_cons]
lemma fsLsum_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) :
    ∀ m, ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, fsLsum_range f m, Finset.sum_range_succ]
    simp
lemma fsIsVWalk_phi (d : D) : ∀ m : ℕ,
    M.IsVWalk (M.vert d) ((List.range m).map fun t => (M.φ ^ t) d) (M.vert ((M.φ ^ m) d))
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append]
    refine (fsIsVWalk_phi d m).append ?_
    show M.IsVWalk _ [(M.φ ^ m) d] _
    refine ⟨rfl, ?_⟩
    show M.head ((M.φ ^ m) d) = M.vert ((M.φ ^ (m + 1)) d)
    rw [pow_succ', Perm.mul_apply, φ_apply, vert_σ]
    rfl
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
public def fsMu (d : D) : ℤ := ∑ i, if d ∈ S.sector i then 1 else 0
public def fsCpt (d : D) : ℤ := S.fsMu d - S.fsMu (M.α d)
public def fsCr (L : List D) : ℤ := (L.map S.fsCpt).sum
lemma fsMu_nonneg (d : D) : 0 ≤ S.fsMu d :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
lemma fsCpt_α (d : D) : S.fsCpt (M.α d) = -S.fsCpt d := by
  simp only [fsCpt, M.α_α]; ring
@[simp] lemma fsCr_nil : S.fsCr [] = 0 := rfl
lemma fsCr_cons (d : D) (L : List D) : S.fsCr (d :: L) = S.fsCpt d + S.fsCr L := by
  simp [fsCr]
lemma fsCr_append (L L' : List D) : S.fsCr (L ++ L') = S.fsCr L + S.fsCr L' := by
  simp [fsCr, List.map_append, List.sum_append]
lemma fsCr_reverse (L : List D) : S.fsCr (L.reverse.map M.α) = -S.fsCr L := by
  unfold fsCr
  exact sum_reverse_map_α L S.fsCpt S.fsCpt_α
lemma fsCrossingN_eq (f : D → ℤ) : S.crossingN f = ∑ d, S.fsMu d * f d := by
  unfold crossingN fsMu
  simp only [Finset.sum_mul, boole_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]
lemma fsCrossingN_wch : ∀ L : List D, S.crossingN (M.flowN (fsWch L)) = S.fsCr L
  | [] => by
    rw [fsCrossingN_eq]
    simp [flowN, fsWch, fsCr]
  | d :: L => by
    have ih := fsCrossingN_wch L
    rw [fsCrossingN_eq] at ih ⊢
    rw [fsCr_cons, ← ih]
    simp only [fsFlowN_wch_cons, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_boole, Finset.sum_ite_eq', Finset.mem_univ, if_true, fsCpt]
theorem fsCr_eq_of_walks (τ : M.TorusCoords)
    (hcross : ∀ m : D → ℤ, M.BalancedN m → τ.pairN m = 0 → S.crossingN (M.flowN m) = 0)
    {u w : M.Vertex} {L₁ L₂ : List D} (h₁ : M.IsVWalk u L₁ w) (h₂ : M.IsVWalk u L₂ w)
    (hc : (L₁.map τ.ω).sum = (L₂.map τ.ω).sum) : S.fsCr L₁ = S.fsCr L₂ := by
  have hlin : ∀ x, M.flowN (fsWch L₁ - fsWch L₂) x = M.flowN (fsWch L₁) x - M.flowN (fsWch L₂) x := by
    intro x; simp only [flowN, Pi.sub_apply]; ring
  have hbal : M.BalancedN (fsWch L₁ - fsWch L₂) := by
    intro v
    rw [Finset.sum_congr rfl fun x _ => hlin x, Finset.sum_sub_distrib, fsWch_bd h₁, fsWch_bd h₂,
      sub_self]
  have hp : τ.pairN (fsWch L₁ - fsWch L₂) = 0 := by
    have : τ.pairN (fsWch L₁ - fsWch L₂) = τ.pairN (fsWch L₁) - τ.pairN (fsWch L₂) := by
      unfold TorusCoords.pairN
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [this, fsPairN_wch, fsPairN_wch, hc, sub_self]
  have h0 := hcross _ hbal hp
  have e : S.crossingN (M.flowN (fsWch L₁ - fsWch L₂)) =
      S.crossingN (M.flowN (fsWch L₁)) - S.crossingN (M.flowN (fsWch L₂)) := by
    rw [fsCrossingN_eq, fsCrossingN_eq, fsCrossingN_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hlin]; ring
  rw [e, fsCrossingN_wch, fsCrossingN_wch] at h0
  linarith
lemma fsMem_sector_iff (i : Fin (n + 1)) (d : D) :
    d ∈ S.sector i ↔ ∃ s, 1 ≤ s ∧ s ≤ S.sectorLen i ∧ (M.σ ^ s) (S.inC i) = d := by
  unfold sector
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨s, h1, h2, rfl⟩
    exact ⟨s - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
lemma fsVert_of_mem_sector {i : Fin (n + 1)} {d : D} (h : d ∈ S.sector i) :
    M.vert d = S.vertex i := by
  obtain ⟨s, -, -, rfl⟩ := (S.fsMem_sector_iff i d).1 h
  show M.vert _ = M.vert (S.inC i)
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
lemma fsVert_outC (i : Fin (n + 1)) : M.vert (S.outC i) = S.vertex i :=
  ((M.vert_eq_iff _ _).2 (S.same_vertex i)).symm
lemma fsInC_not_mem (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
  have hL := S.pow_sectorLen i
  have e : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - s)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - s) + s by omega, pow_add,
      Perm.mul_apply, hs]
  rw [hL] at e
  by_cases h0 : S.sectorLen i - s = 0
  · rw [h0, pow_zero, Perm.one_apply] at e
    exact S.ne i e.symm
  · exact S.sectorLen_min i (m := S.sectorLen i - s) (by omega) (Nat.pos_of_ne_zero h0) e.symm
lemma fsσ_outC_not_mem (i : Fin (n + 1)) : M.σ (S.outC i) ∉ S.sector i := by
  intro h
  obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
  have e : (M.σ ^ (s - 1)) (S.inC i) = S.outC i := by
    apply M.σ.injective
    rw [← hs, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs1]
  by_cases h0 : s - 1 = 0
  · rw [h0, pow_zero, Perm.one_apply] at e
    exact S.ne i e
  · exact S.sectorLen_min i (m := s - 1) (by omega) (Nat.pos_of_ne_zero h0) e
lemma fsMem_sector_σ_iff {i : Fin (n + 1)} {c : D} (h1 : c ≠ S.inC i) (h2 : c ≠ S.outC i) :
    M.σ c ∈ S.sector i ↔ c ∈ S.sector i := by
  constructor
  · intro h
    obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
    have e : (M.σ ^ (s - 1)) (S.inC i) = c := by
      apply M.σ.injective
      rw [← hs, ← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hs1]
    have hs0 : s - 1 ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Perm.one_apply] at e
      exact h1 e.symm
    exact (S.fsMem_sector_iff i _).2 ⟨s - 1, by omega, by omega, e⟩
  · intro h
    obtain ⟨s, hs1, hsL, hs⟩ := (S.fsMem_sector_iff i _).1 h
    have hsL' : s ≠ S.sectorLen i := by
      intro hh
      apply h2
      rw [← hs, hh, S.pow_sectorLen]
    refine (S.fsMem_sector_iff i _).2 ⟨s + 1, by omega, by omega, ?_⟩
    rw [pow_succ', Perm.mul_apply, hs]
lemma fsMu_of_vert (hS : S.IsSimple) {i : Fin (n + 1)} {d : D} (hd : M.vert d = S.vertex i) :
    S.fsMu d = if d ∈ S.sector i then 1 else 0 := by
  unfold fsMu
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
  rw [if_neg]
  intro hj
  exact hji (hS.1 ((S.fsVert_of_mem_sector hj).symm.trans hd))
lemma fsMu_eq_zero_of_not_mem (hS : S.IsSimple) {i : Fin (n + 1)} {d : D}
    (hd : M.vert d = S.vertex i) (hn : d ∉ S.sector i) : S.fsMu d = 0 := by
  rw [S.fsMu_of_vert hS hd, if_neg hn]
public def fsFwalk (k : Fin (n + 1)) : List D :=
  (List.range (S.segLen k)).map fun t => (M.φ ^ t) (M.σ (S.outC k))
lemma fsFwalk_isVWalk (k : Fin (n + 1)) :
    M.IsVWalk (S.vertex k) (S.fsFwalk k) (S.vertex (k + 1)) := by
  have h := fsIsVWalk_phi (M := M) (M.σ (S.outC k)) (S.segLen k)
  rw [S.pow_segLen k, vert_σ, vert_σ, S.fsVert_outC] at h
  exact h
lemma fsFwalk_cls (τ : M.TorusCoords) (k : Fin (n + 1)) :
    ((S.fsFwalk k).map τ.ω).sum = τ.segDisp S k := by
  unfold fsFwalk TorusCoords.segDisp
  rw [List.map_map, fsLsum_range]
  rfl
lemma fsFace_phi_pow (d : D) : ∀ t : ℕ, M.face ((M.φ ^ t) d) = M.face d
  | 0 => rfl
  | t + 1 => by rw [pow_succ', Perm.mul_apply, face_φ, fsFace_phi_pow d t]
lemma fsFace_sub_one (i : Fin (n + 1)) : M.cornerFace (S.inC i) = S.face (i - 1) := by
  have h := S.same_face (i - 1)
  rw [sub_add_cancel] at h
  exact h.symm
theorem fsCr_fwalk (hS : S.IsSimple) (k : Fin (n + 1)) : S.fsCr (S.fsFwalk k) = 0 := by
  set L := S.segLen k with hLdef
  set e : ℕ → D := fun t => (M.φ ^ t) (M.σ (S.outC k)) with hedef
  have heL : e L = M.σ (S.inC (k + 1)) := S.pow_segLen k
  have he0 : e 0 = M.σ (S.outC k) := by simp [hedef]
  have hsucc : ∀ t, e (t + 1) = M.σ (M.α (e t)) := by
    intro t
    show (M.φ ^ (t + 1)) (M.σ (S.outC k)) = M.σ (M.α ((M.φ ^ t) (M.σ (S.outC k))))
    rw [pow_succ', Perm.mul_apply, φ_apply]
  have hmin0 : ∀ t, t < L → e t ≠ M.σ (S.inC (k + 1)) := by
    intro t ht h
    exact Nat.find_min (S.exists_segLen k) ht h
  have hnoret : ∀ t, 0 < t → t < L → e t ≠ e 0 := by
    intro t ht0 htL h
    have h' : (M.φ ^ t) (M.σ (S.outC k)) = M.σ (S.outC k) := by
      have := h; rw [he0] at this; exact this
    have : e (L - t) = M.σ (S.inC (k + 1)) := by
      rw [← heL]
      show (M.φ ^ (L - t)) (M.σ (S.outC k)) = (M.φ ^ L) (M.σ (S.outC k))
      conv_rhs => rw [show L = (L - t) + t by omega, pow_add, Perm.mul_apply, h']
    exact hmin0 (L - t) (by omega) this
  have hface : ∀ t, M.face (e t) = S.face k := by
    intro t
    show M.face ((M.φ ^ t) (M.σ (S.outC k))) = M.cornerFace (S.outC k)
    rw [fsFace_phi_pow]
    rfl
  have hmid : ∀ t, t + 1 < L → S.fsMu (M.σ (M.α (e t))) = S.fsMu (M.α (e t)) := by
    intro t ht
    unfold fsMu
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc1 : M.α (e t) ≠ S.inC i := by
      intro hc
      have hf : S.face (i - 1) = S.face k := by
        rw [← S.fsFace_sub_one i, ← hc]
        show M.face (M.σ (M.α (e t))) = S.face k
        rw [← hsucc, hface]
      have hi : i = k + 1 := by
        have := hS.2 hf
        rw [← this, sub_add_cancel]
      apply hmin0 (t + 1) ht
      rw [hsucc, hc, hi]
    have hc2 : M.α (e t) ≠ S.outC i := by
      intro hc
      have hf : S.face i = S.face k := by
        show M.cornerFace (S.outC i) = S.face k
        rw [← hc]
        show M.face (M.σ (M.α (e t))) = S.face k
        rw [← hsucc, hface]
      have hi : i = k := hS.2 hf
      apply hnoret (t + 1) (by omega) ht
      rw [hsucc, hc, hi, he0]
    by_cases hm : M.α (e t) ∈ S.sector i
    · rw [if_pos hm, if_pos ((S.fsMem_sector_σ_iff hc1 hc2).2 hm)]
    · rw [if_neg hm, if_neg (fun h' => hm ((S.fsMem_sector_σ_iff hc1 hc2).1 h'))]
  have hstart : S.fsMu (e 0) = 0 := by
    rw [he0]
    exact S.fsMu_eq_zero_of_not_mem hS (by rw [vert_σ, S.fsVert_outC]) (S.fsσ_outC_not_mem k)
  have hend : S.fsMu (S.inC (k + 1)) = 0 :=
    S.fsMu_eq_zero_of_not_mem hS rfl (S.fsInC_not_mem (k + 1))
  have htel : ∑ t ∈ Finset.range L, (S.fsMu (e t) - S.fsMu (e (t + 1))) =
      S.fsMu (e 0) - S.fsMu (e L) :=
    Finset.sum_range_sub' (fun t => S.fsMu (e t)) L
  have hsplit : S.fsCr (S.fsFwalk k) = (S.fsMu (e 0) - S.fsMu (e L)) +
      ∑ t ∈ Finset.range L, (S.fsMu (M.σ (M.α (e t))) - S.fsMu (M.α (e t))) := by
    rw [← htel, ← Finset.sum_add_distrib]
    unfold fsCr fsFwalk
    rw [List.map_map, fsLsum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    show S.fsMu (e t) - S.fsMu (M.α (e t)) = _
    rw [hsucc t]
    ring
  rw [hsplit]
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · rw [hL0]; simp
  · obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hz : ∑ t ∈ Finset.range L', (S.fsMu (M.σ (M.α (e t))) - S.fsMu (M.α (e t))) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        rw [Finset.mem_range] at ht
        rw [hmid t (by omega), sub_self]
    have hlast : M.α (e L') = S.inC (k + 1) := by
      apply M.σ.injective
      rw [← hsucc, ← hL', heL]
    rw [hL', Finset.sum_range_succ, hz, hlast, hstart, ← hL', heL, hend]
    ring
end VFCurve
namespace TorusCoords.TightSetup
variable {τ : M.TorusCoords} (St : τ.TightSetup)
lemma fsNext_pow_succ_val (g : St.Gap) (j : ℕ) :
    ((St.gNext ^ (j + 1)) g).1 =
      (M.rowNext St.A ((St.gNext ^ j) g).1.1, ((St.gNext ^ j) g).1.2 + τ.ω ((St.gNext ^ j) g).1.1) := by
  rw [pow_succ', Perm.mul_apply]
  rfl
public noncomputable def fsRowL (g : St.Gap) (m : ℕ) : List D :=
  ((List.range m).reverse).map fun j => M.α ((St.gNext ^ j) g).1.1
lemma fsRowL_succ (g : St.Gap) (m : ℕ) :
    St.fsRowL g (m + 1) = M.α ((St.gNext ^ m) g).1.1 :: St.fsRowL g m := by
  simp [fsRowL, List.range_succ]
lemma fsRowL_isVWalk (g : St.Gap) : ∀ m : ℕ,
    M.IsVWalk (M.vert ((St.gNext ^ m) g).1.1) (St.fsRowL g m) (M.vert g.1.1)
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ]
    simp only [isVWalk_cons]
    refine ⟨?_, ?_⟩
    · rw [St.fsNext_pow_succ_val g m]
      exact (St.hA.vert_rowNext ((St.gNext ^ m) g).2).symm
    · have e : M.head (M.α ((St.gNext ^ m) g).1.1) = M.vert ((St.gNext ^ m) g).1.1 := by
        simp [head, M.α_α]
      rw [e]
      exact fsRowL_isVWalk g m
lemma fsRowL_cls (g : St.Gap) : ∀ m : ℕ,
    ((St.fsRowL g m).map τ.ω).sum = g.1.2 - ((St.gNext ^ m) g).1.2
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ, List.map_cons, List.sum_cons, fsRowL_cls g m, τ.ω_α, St.fsNext_pow_succ_val g m]
    dsimp only
    abel
lemma fsRowL_cr {n : ℕ} (S : M.VFCurve n) (g : St.Gap) : ∀ m : ℕ,
    S.fsCr (St.fsRowL g m) = -∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1
  | 0 => by simp [fsRowL]
  | m + 1 => by
    rw [fsRowL_succ, VFCurve.fsCr_cons, fsRowL_cr S g m, S.fsCpt_α, Finset.sum_range_succ]
    ring
section Lift
variable {n : ℕ} (S : M.VFCurve n)
public def FsTransverse : Prop :=
  ∀ i, (∀ d ∈ St.A, M.vert d = S.vertex i → d ∈ S.sector i) ∧
    (∀ e ∈ St.A, M.head e = S.vertex i → M.α e ∉ S.sector i)
variable {St S}
lemma FsTransverse.mu_α (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : S.fsMu (M.α o) = 0 := by
  unfold VFCurve.fsMu
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  intro h
  exact (htr i).2 o ho ((S.fsVert_of_mem_sector h)) h
lemma FsTransverse.cpt_eq (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : S.fsCpt o = S.fsMu o := by
  rw [VFCurve.fsCpt, htr.mu_α ho, sub_zero]
lemma FsTransverse.cpt_nonneg (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) : 0 ≤ S.fsCpt o := by
  rw [htr.cpt_eq ho]; exact S.fsMu_nonneg o
lemma FsTransverse.one_le_cpt (htr : St.FsTransverse S) {o : D} (ho : o ∈ St.A) {i : Fin (n + 1)}
    (hv : M.vert o = S.vertex i) : 1 ≤ S.fsCpt o := by
  rw [htr.cpt_eq ho]
  unfold VFCurve.fsMu
  have h1 : (if o ∈ S.sector i then (1 : ℤ) else 0) = 1 := if_pos ((htr i).1 o ho hv)
  calc (1 : ℤ) = if o ∈ S.sector i then 1 else 0 := h1.symm
    _ ≤ ∑ j, if o ∈ S.sector j then (1 : ℤ) else 0 :=
      Finset.single_le_sum (f := fun j => if o ∈ S.sector j then (1 : ℤ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
lemma FsTransverse.mu_le (htr : St.FsTransverse S) {o d : D} (ho : o ∈ St.A)
    (hd : M.vert d = M.vert o) : S.fsMu d ≤ S.fsMu o := by
  unfold VFCurve.fsMu
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : d ∈ S.sector i
  · have h' := (htr i).1 o ho ((hd.symm.trans (S.fsVert_of_mem_sector h)))
    simp [h, h']
  · rw [if_neg h]; split_ifs <;> norm_num
lemma FsTransverse.sum_cpt_nonneg (htr : St.FsTransverse S) (g : St.Gap) (m : ℕ) :
    0 ≤ ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 :=
  Finset.sum_nonneg fun j _ => htr.cpt_nonneg ((St.gNext ^ j) g).2
lemma FsTransverse.cpt_le_sum (htr : St.FsTransverse S) (g : St.Gap) {m : ℕ} (hm : 1 ≤ m) :
    S.fsCpt g.1.1 ≤ ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) g).1.1 := by
  have := Finset.single_le_sum (f := fun j => S.fsCpt ((St.gNext ^ j) g).1.1)
    (fun j _ => htr.cpt_nonneg ((St.gNext ^ j) g).2) (Finset.mem_range.2 (show 0 < m by omega))
  simpa using this
variable (St S)
public structure FsLift where
  idx : ℤ → Fin (n + 1)
  pos : ℤ → ℤ × ℤ
  o : ℤ → D
  o_mem : ∀ r, o r ∈ St.A
  o_vert : ∀ r, M.vert (o r) = S.vertex (idx r)
  idx_succ : ∀ r, idx (r + 1) = idx r + 1
  pos_succ : ∀ r, pos (r + 1) = pos r + τ.segDisp S (idx r)
  row : ∀ r, St.lev (o r) (pos r) = r
variable {St S}
namespace FsLift
variable (Λ : St.FsLift S)
public def sep (r : ℤ) : St.Gap := ⟨(Λ.o r, Λ.pos r), Λ.o_mem r⟩
lemma sep_row (r : ℤ) : St.gRow (Λ.sep r) = r := Λ.row r
public def Right (g : St.Gap) : Prop := ∃ m : ℕ, (St.gNext ^ m) (Λ.sep (St.gRow g)) = g
lemma exists_link (hS : S.IsSimple) {r r' : ℤ} (h1 : r' ≤ r + 1) (h2 : r ≤ r' + 1) :
    ∃ Lw : List D, M.IsVWalk (S.vertex (Λ.idx r)) Lw (S.vertex (Λ.idx r')) ∧
      (Lw.map τ.ω).sum = Λ.pos r' - Λ.pos r ∧ S.fsCr Lw = 0 := by
  rcases (show r' = r + 1 ∨ r' = r ∨ r' = r - 1 by omega) with h | h | h
  · subst h
    refine ⟨S.fsFwalk (Λ.idx r), ?_, ?_, S.fsCr_fwalk hS _⟩
    · rw [Λ.idx_succ]; exact S.fsFwalk_isVWalk _
    · rw [S.fsFwalk_cls τ, Λ.pos_succ]; abel
  · subst h
    exact ⟨[], by simp, by simp, rfl⟩
  · subst h
    have hi : Λ.idx r = Λ.idx (r - 1) + 1 := by
      have := Λ.idx_succ (r - 1); rwa [sub_add_cancel] at this
    have hp : Λ.pos r = Λ.pos (r - 1) + τ.segDisp S (Λ.idx (r - 1)) := by
      have := Λ.pos_succ (r - 1); rwa [sub_add_cancel] at this
    refine ⟨(S.fsFwalk (Λ.idx (r - 1))).reverse.map M.α, ?_, ?_, ?_⟩
    · rw [hi]; exact (S.fsFwalk_isVWalk _).reverse
    · rw [fsSum_rev_α _ τ.ω τ.ω_α, S.fsFwalk_cls τ, hp]; abel
    · rw [S.fsCr_reverse, S.fsCr_fwalk hS]; simp
theorem right_closed (hS : S.IsSimple) (htr : St.FsTransverse S)
    (hcross : ∀ m : D → ℤ, M.BalancedN m → τ.pairN m = 0 → S.crossingN (M.flowN m) = 0)
    {g h : St.Gap} (hg : Λ.Right g) (hgh : St.gArc g h) : Λ.Right h := by
  obtain ⟨m, hm⟩ := hg
  set r := St.gRow g with hr
  have hrows := St.gArc_row hgh
  obtain ⟨x, hx, hsrc, htgt, hpos⟩ := hgh
  rcases hx with ⟨v, rfl⟩ | ⟨e, rfl⟩
  ·
    dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have he : h.1.1 = M.rowNext St.A g.1.1 := St.hA.eq_rowNext hgA hhA (h2.trans h1.symm)
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_zero]
    have hh : h = St.gNext g := Subtype.ext (Prod.ext he hz)
    refine ⟨m + 1, ?_⟩
    rw [hh, St.gRow_next, ← hr, pow_succ', Perm.mul_apply, hm]
  · dsimp only at hsrc htgt hpos
    obtain ⟨hgA, h1⟩ := vIn_spec hsrc
    obtain ⟨hhA, h2⟩ := vOut_spec htgt
    have hz : h.1.2 = g.1.2 + τ.ω g.1.1 + τ.ω e := by
      rw [hpos]; simp only [arcCls, hsrc, nodeVolt, labVolt, add_assoc]
    by_contra hcon
    set r' := St.gRow h with hr'
    obtain ⟨k, hk⟩ := St.gSame_row (Λ.sep r') h (by rw [Λ.sep_row])
    have hkneg : k < 0 := by
      by_contra hk0
      apply hcon
      refine ⟨k.toNat, ?_⟩
      show (St.gNext ^ k.toNat) (Λ.sep r') = h
      rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ k by omega)]
    set m' := (-k).toNat with hm'def
    have hm'1 : 1 ≤ m' := by omega
    have hm' : (St.gNext ^ m') h = Λ.sep r' := by
      rw [← hk, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, hm'def,
        Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k by omega), neg_add_cancel, zpow_zero, Perm.one_apply]
    have hP : M.IsVWalk (M.vert g.1.1) [g.1.1, e] (M.vert h.1.1) := ⟨rfl, h1.symm, h2.symm⟩
    obtain ⟨Lw, hLw, hLwc, hLwcr⟩ := Λ.exists_link hS hrows.1 hrows.2
    have hA1 := St.fsRowL_isVWalk (Λ.sep r) m
    rw [hm] at hA1
    have hA2 := St.fsRowL_isVWalk h m'
    rw [hm'] at hA2
    have hv1 : M.vert (Λ.sep r).1.1 = S.vertex (Λ.idx r) := Λ.o_vert r
    have hv2 : M.vert (Λ.sep r').1.1 = S.vertex (Λ.idx r') := Λ.o_vert r'
    rw [hv1] at hA1
    rw [hv2] at hA2
    have hP' : M.IsVWalk (M.vert g.1.1) (St.fsRowL (Λ.sep r) m ++ Lw ++ St.fsRowL h m')
        (M.vert h.1.1) := (hA1.append hLw).append hA2
    have hcls : ([g.1.1, e].map τ.ω).sum =
        ((St.fsRowL (Λ.sep r) m ++ Lw ++ St.fsRowL h m').map τ.ω).sum := by
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, St.fsRowL_cls,
        St.fsRowL_cls, hm, hm', hLwc]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hs1 : (Λ.sep r).1.2 = Λ.pos r := rfl
      have hs2 : (Λ.sep r').1.2 = Λ.pos r' := rfl
      rw [hs1, hs2, hz]
      abel
    have heq := S.fsCr_eq_of_walks τ hcross hP hP' hcls
    rw [VFCurve.fsCr_cons, VFCurve.fsCr_cons, VFCurve.fsCr_nil, VFCurve.fsCr_append,
      VFCurve.fsCr_append, St.fsRowL_cr, St.fsRowL_cr, hLwcr] at heq
    have hge : 1 ≤ S.fsCpt g.1.1 +
        ∑ j ∈ Finset.range m, S.fsCpt ((St.gNext ^ j) (Λ.sep r)).1.1 := by
      have h4 : 1 ≤ S.fsCpt (Λ.sep r).1.1 := htr.one_le_cpt (Λ.o_mem r) (Λ.o_vert r)
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        have hg0 : g = Λ.sep r := by rw [← hm, pow_zero, Perm.one_apply]
        rw [hg0]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact h4
      · have h3 := htr.cpt_le_sum (Λ.sep r) (m := m) h0
        have h5 := htr.cpt_nonneg hgA
        linarith
    have he1 : -S.fsCpt h.1.1 ≤ S.fsCpt e := by
      rw [htr.cpt_eq hhA, VFCurve.fsCpt]
      have h6 := htr.mu_le hhA (d := M.α e) (by rw [h2]; rfl)
      have h7 := S.fsMu_nonneg e
      linarith
    have he2 := htr.cpt_le_sum h (m := m') hm'1
    linarith
end FsLift
end Lift
end TorusCoords.TightSetup
end GNW.CMap
end

-- === MOD 190: GNW.TorusStrip ===
section
open Equiv Function
namespace GNW.CMap
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}
public def sIdx (n : ℕ) (k : ℤ) : Fin (n + 1) :=
  ⟨(k % ((n : ℤ) + 1)).toNat, by
    have h0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ (by omega)
    have h1 : k % ((n : ℤ) + 1) < (n : ℤ) + 1 := Int.emod_lt_of_pos _ (by omega)
    omega⟩
lemma sIdx_val (n : ℕ) (k : ℤ) : ((sIdx n k : ℕ) : ℤ) = k % ((n : ℤ) + 1) := by
  have h0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ (by omega)
  simp [sIdx, Int.toNat_of_nonneg h0]
namespace VFCurve
variable {n : ℕ} (S : M.VFCurve n)
public def InSec (d : D) : Prop := ∃ i, d ∈ S.sector i
public instance : DecidablePred S.InSec := fun _ => Fintype.decidableExistsFintype
public def secInd (d : D) : ℤ := if S.InSec d then 1 else 0
end VFCurve
namespace TorusCoords
variable (τ : M.TorusCoords) {n : ℕ} (S : M.VFCurve n)
public def CylStep (p q : D × ℤ × ℤ) : Prop := q = (S.cut.σ p.1, p.2) ∨ q = τ.cover.α p
public def CylReach : D × ℤ × ℤ → D × ℤ × ℤ → Prop := Relation.ReflTransGen (τ.CylStep S)
public def SameSV (p q : D × ℤ × ℤ) : Prop := p.2 = q.2 ∧ S.cut.σ.SameCycle p.1 q.1
public abbrev SFace := τ.cover.Face × S.cut.Face
public def sface (p : D × ℤ × ℤ) : τ.SFace S := (τ.cover.face p, S.cut.face p.1)
public def SAt (X : τ.SFace S) (p : D × ℤ × ℤ) : Prop := X = τ.sface S p ∨ X = τ.sface S (τ.cover.α p)
public def SAdj (X Y : τ.SFace S) : Prop :=
  X ≠ Y ∧ ∃ p q, SameSV S p q ∧ τ.SAt S X p ∧ τ.SAt S Y q
lemma SameSV.symm {p q : D × ℤ × ℤ} (h : SameSV S p q) : SameSV S q p := ⟨h.1.symm, h.2.symm⟩
public def stripGraph : SimpleGraph (τ.SFace S) where
  Adj := τ.SAdj S
  symm := ⟨fun _ _ ⟨hne, p, q, hpq, hX, hY⟩ => ⟨hne.symm, q, p, hpq.symm, hY, hX⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
public noncomputable def sdist (X Y : τ.SFace S) : ℕ := (τ.stripGraph S).dist X Y
public noncomputable def sPos (k : ℤ) : ℤ × ℤ :=
  (k / ((n : ℤ) + 1)) • τ.curveCls S +
    ∑ i ∈ Finset.range (k % ((n : ℤ) + 1)).toNat, τ.segDisp S (sIdx n i)
public noncomputable def lGap (k : ℤ) : τ.SFace S := τ.sface S (τ.cover.α (S.outC (sIdx n k), τ.sPos S k))
public noncomputable def rGap (T : ℤ × ℤ) (k : ℤ) : τ.SFace S := τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + T)
public def SLip (ψ : τ.cover.Face → ℤ) : Prop := ∀ X Y, (τ.stripGraph S).Adj X Y → |ψ X.1 - ψ Y.1| ≤ 1
public def SLip' (ψ : τ.SFace S → ℤ) : Prop := ∀ X Y, (τ.stripGraph S).Adj X Y → |ψ X - ψ Y| ≤ 1
end TorusCoords
end GNW.CMap
end

-- === MOD 191: GNW.TorusFiveShortSep ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
lemma fs_sIdx_succ (n : ℕ) (r : ℤ) : sIdx n (r + 1) = sIdx n r + 1 := by
  apply Fin.ext
  have h0 := sIdx_val n r
  have h1 := sIdx_val n (r + 1)
  rw [Fin.val_add_one]
  split_ifs with h
  · have hv : ((sIdx n r : ℕ) : ℤ) = n := by rw [h, Fin.val_last]
    have e : (r + 1) % ((n : ℤ) + 1) = 0 := by
      rw [← Int.emod_add_emod, ← h0, hv]
      exact Int.emod_self
    omega
  · have hlt : (sIdx n r : ℕ) < n := by
      have h2 := (sIdx n r).isLt
      have h3 : (sIdx n r : ℕ) ≠ n := fun h' => h (Fin.ext (by rw [h', Fin.val_last]))
      omega
    have e : (r + 1) % ((n : ℤ) + 1) = r % ((n : ℤ) + 1) + 1 := by
      rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
lemma fs_sIdx_decomp (n : ℕ) (r : ℤ) :
    r = ((sIdx n r : ℕ) : ℤ) + (r / ((n : ℤ) + 1)) * ((n : ℤ) + 1) := by
  rw [sIdx_val]
  have := Int.emod_add_mul_ediv r ((n : ℤ) + 1)
  linarith [mul_comm ((n : ℤ) + 1) (r / ((n : ℤ) + 1))]
private lemma fs_det_smul_left (x y : ℤ × ℤ) (t : ℤ) : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
private lemma fs_det_smul_right (x y : ℤ × ℤ) (t : ℤ) : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem fs_exists_curve_lift (U : τ.TightSetup) :
    ∃ n, ∃ S : M.VFCurve n, ∃ Λ : U.FsLift S, τ.curveCls S = U.Y ∧
      ((n + 1 : ℕ) : ℤ) = det (τ.cls U.A) U.Y ∧ (∀ r, U.IsX (Λ.o r) (Λ.pos r)) ∧
      (∀ r, Λ.idx r = sIdx n r) ∧ (∀ r, U.H (S.outC (Λ.idx r), Λ.pos r) = r + 1) := by
  have hX : ∀ v : ℤ, ∃ q : D × ℤ × ℤ, U.IsX q.1 q.2 ∧ U.lev q.1 q.2 = v :=
    fun v => (U.existsUnique_X v).exists
  choose q hqX hqL using hX
  set N : ℤ := det (τ.cls U.A) U.Y with hNdef
  have hper : ∀ s t : ℤ, q (s + t * N) = ((q s).1, (q s).2 + t • U.Y) := by
    intro s t
    refine (U.existsUnique_X (s + t * N)).unique ⟨hqX _, hqL _⟩ ⟨?_, ?_⟩
    · obtain ⟨hoA, hlo, hhi⟩ := hqX s
      refine ⟨hoA, ?_, ?_⟩
      · show U.lo ((q s).1, (q s).2 + t • U.Y) ≤ 0
        rw [U.lo_shift, fs_det_smul_left, det_self, mul_zero, add_zero]; exact hlo
      · show 0 < U.hi ((q s).1, (q s).2 + t • U.Y)
        rw [U.hi_shift, fs_det_smul_left, det_self, mul_zero, add_zero]; exact hhi
    · show U.lev (q s).1 ((q s).2 + t • U.Y) = s + t * N
      rw [U.lev_shift, fs_det_smul_right, hqL s, hNdef]
  choose c c' hcv hcH hc'v hc'H hface hcG using
    fun s : ℤ => U.exists_strip (hqX s) (hqL s) (hqX (s + 1)) (hqL (s + 1))
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le U.hN.le
  have hm1 : 1 ≤ m := by have := U.hN; omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hNn : N = (n : ℤ) + 1 := by rw [hNdef, hm]; push_cast; ring
  have hqN : q ((n : ℤ) + 1) = ((q 0).1, (q 0).2 + U.Y) := by
    have e := hper 0 1
    rw [one_mul, zero_add, one_smul, hNn] at e
    exact e
  have hin : ∀ i : Fin (n + 1),
      M.vert (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)) = M.vert (q ((i : ℕ) : ℤ)).1 ∧
      U.H (c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ), (q ((i : ℕ) : ℤ)).2) = ((i : ℕ) : ℤ) := by
    intro i
    rw [Fin.coe_sub_one]
    split_ifs with h0
    · subst h0
      have h3 := hc'v (n : ℤ)
      have h4 := hc'H (n : ℤ)
      rw [hqN] at h3 h4
      dsimp only at h3 h4
      rw [U.H_shift] at h4
      simp only [Fin.val_zero, Nat.cast_zero]
      refine ⟨h3, ?_⟩
      rw [← hNdef, hNn] at h4
      omega
    · have hi : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have e : (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) := by omega
      have h3 := hc'v (((i : ℕ) - 1 : ℕ) : ℤ)
      have h4 := hc'H (((i : ℕ) - 1 : ℕ) : ℤ)
      rw [e] at h3 h4
      exact ⟨h3, h4⟩
  have hterm : ∀ s : ℤ, U.G (M.σ (c' s)) - U.G (M.σ (c s)) = (q (s + 1)).2 - (q s).2 := by
    intro s
    have e := hcG s
    calc U.G (M.σ (c' s)) - U.G (M.σ (c s))
        = ((q s).2 - U.G (M.σ (c s))) - ((q s).2 - U.G (M.σ (c' s))) := by abel
      _ = ((q (s + 1)).2 - U.G (M.σ (c' s))) - ((q s).2 - U.G (M.σ (c' s))) := by rw [e]
      _ = (q (s + 1)).2 - (q s).2 := by abel
  let S : M.VFCurve n :=
    { inC := fun i => c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ)
      outC := fun i => c ((i : ℕ) : ℤ)
      same_vertex := fun i => (M.vert_eq_iff _ _).1 ((hin i).1.trans (hcv _).symm)
      ne := fun i h => by
        have h' : c' (((i - 1 : Fin (n + 1)) : ℕ) : ℤ) = c ((i : ℕ) : ℤ) := h
        have h1 := (hin i).2
        have h2 := hcH ((i : ℕ) : ℤ)
        rw [h'] at h1
        omega
      same_face := fun i => by
        show M.face (M.σ (c ((i : ℕ) : ℤ))) =
          M.face (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ)))
        rw [add_sub_cancel_right]
        exact hface _ }
  have hseg : ∀ i : Fin (n + 1),
      τ.segDisp S i = (q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2 := by
    intro i
    have e1 : τ.segDisp S i = U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)) := by
      unfold TorusCoords.segDisp
      rw [← S.pow_segLen i, potential_pow U.hG]
      abel
    rw [e1]
    show U.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - U.G (M.σ (c ((i : ℕ) : ℤ))) = _
    rw [add_sub_cancel_right]
    exact hterm _
  have hsum : ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) =
      (q ((n : ℤ) + 1)).2 - (q 0).2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (q ((k : ℤ) + 1)).2 - (q (k : ℤ)).2) (n + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => (q (k : ℤ)).2) (n + 1)
    push_cast at h2
    exact h2
  have hdec : ∀ r : ℤ, q r = ((q ((sIdx n r : ℕ) : ℤ)).1,
      (q ((sIdx n r : ℕ) : ℤ)).2 + (r / ((n : ℤ) + 1)) • U.Y) := by
    intro r
    have e := hper ((sIdx n r : ℕ) : ℤ) (r / ((n : ℤ) + 1))
    rw [hNn, ← fs_sIdx_decomp] at e
    exact e
  have hdec1 : ∀ r : ℤ, q (r + 1) = ((q (((sIdx n r : ℕ) : ℤ) + 1)).1,
      (q (((sIdx n r : ℕ) : ℤ) + 1)).2 + (r / ((n : ℤ) + 1)) • U.Y) := by
    intro r
    have e := hper (((sIdx n r : ℕ) : ℤ) + 1) (r / ((n : ℤ) + 1))
    have e2 : ((sIdx n r : ℕ) : ℤ) + 1 + r / ((n : ℤ) + 1) * N = r + 1 := by
      rw [hNn]; have := fs_sIdx_decomp n r; linarith
    rw [e2] at e
    exact e
  let Λ : U.FsLift S :=
    { idx := sIdx n
      pos := fun r => (q r).2
      o := fun r => (q r).1
      o_mem := fun r => (hqX r).1
      o_vert := fun r => by
        show M.vert (q r).1 = M.vert (c' (((sIdx n r - 1 : Fin (n + 1)) : ℕ) : ℤ))
        rw [(hin (sIdx n r)).1, hdec r]
      idx_succ := fs_sIdx_succ n
      pos_succ := fun r => by
        show (q (r + 1)).2 = (q r).2 + τ.segDisp S (sIdx n r)
        rw [hseg, hdec1 r, hdec r]
        dsimp only
        abel
      row := hqL }
  refine ⟨n, S, Λ, ?_, hm.symm, fun r => hqX r, fun r => rfl, fun r => ?_⟩
  swap
  · show U.H (c (((sIdx n r : ℕ) : ℤ)), (q r).2) = r + 1
    rw [hdec r, U.H_shift, hcH, fs_det_smul_right, ← hNdef, hNn]
    have := fs_sIdx_decomp n r
    linarith
  rw [τ.curveCls_eq_sumG S U.hG]
  calc ∑ i : Fin (n + 1), (U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)))
      = ∑ i : Fin (n + 1), ((q (((i : ℕ) : ℤ) + 1)).2 - (q ((i : ℕ) : ℤ)).2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show U.G (M.σ (c' (((i + 1 - 1 : Fin (n + 1)) : ℕ) : ℤ))) - U.G (M.σ (c ((i : ℕ) : ℤ))) = _
        rw [add_sub_cancel_right]
        exact hterm _
    _ = (q ((n : ℤ) + 1)).2 - (q 0).2 := hsum
    _ = U.Y := by rw [hqN]; exact add_sub_cancel_left _ _
public structure FsSep (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) : Prop where
  closed : ∀ g h, g ∈ R → St.gArc g h → h ∈ R
  periodic : ∀ g, g ∈ R ↔ St.gAdd g St.Y ∈ R
  shiftT : ∀ g, g ∈ R → St.gAdd g T ∈ R
  strictT : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∈ R ∧ St.gAdd ((St.gNext ^ k) g) (-T) ∉ R
  row_in : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∈ R
  row_out : ∀ g, ∃ k : ℤ, (St.gNext ^ k) g ∉ R
lemma fs_basis {T Y : ℤ × ℤ} (hT : det T Y = 1) (w : ℤ × ℤ) :
    w = det w Y • T + det T w • Y := by
  simp only [det] at hT ⊢
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-w.1) * hT
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-w.2) * hT
lemma fs_primitive {T Y : ℤ × ℤ} (hT : det T Y = 1) : Lattice.Primitive Y := by
  unfold Lattice.Primitive
  rw [← Int.isCoprime_iff_gcd_eq_one]
  refine ⟨-T.2, T.1, ?_⟩
  simp only [det] at hT
  linear_combination hT
variable {St : τ.TightSetup} {T : ℤ × ℤ} {R : Set St.Gap}
public def fsJ (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) (g : St.Gap) : Set ℤ :=
  {j | St.gAdd g (-(j • T)) ∈ R}
public noncomputable def fsF (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) (g : St.Gap) : ℤ :=
  sSup (fsJ St T R g) + 1
lemma fs_next_period (g : St.Gap) (c : ℕ) :
    (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)) g = St.gAdd g ((c : ℤ) • St.p) := by
  apply Subtype.ext
  rw [St.gNext_pow_val]
  exact St.rowsPf_nx_period_mul g.2 c g.1.2
lemma fs_add_neg_period (g : St.Gap) (c : ℕ) :
    St.gAdd g (-((c : ℤ) • St.p)) =
      (St.gNext ^ (-((c * minimalPeriod (M.rowNext St.A) g.1.1 : ℕ) : ℤ))) g := by
  set x := St.gAdd g (-((c : ℤ) • St.p)) with hx
  have h : (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)) x = g := by
    have h1 := fs_next_period x c
    have e : x.1.1 = g.1.1 := rfl
    rw [e] at h1
    rw [h1, hx, St.gAdd_add, neg_add_cancel, St.gAdd_zero]
  apply (St.gNext ^ (c * minimalPeriod (M.rowNext St.A) g.1.1)).injective
  rw [h, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
namespace FsSep
variable (hR : St.FsSep T R)
include hR
lemma next_mem {g : St.Gap} (hg : g ∈ R) : St.gNext g ∈ R := hR.closed _ _ hg (St.gArc_next g)
lemma pow_mem {g : St.Gap} (hg : g ∈ R) : ∀ n : ℕ, (St.gNext ^ n) g ∈ R
  | 0 => by rw [pow_zero, Perm.one_apply]; exact hg
  | n + 1 => by rw [pow_succ', Perm.mul_apply]; exact hR.next_mem (pow_mem hg n)
lemma zpow_mono {g : St.Gap} {k k' : ℤ} (hk : (St.gNext ^ k) g ∈ R) (hkk : k ≤ k') :
    (St.gNext ^ k') g ∈ R := by
  have e : (St.gNext ^ k') g = (St.gNext ^ (k' - k).toNat) ((St.gNext ^ k) g) := by
    rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (show (0 : ℤ) ≤ k' - k by omega), sub_add_cancel]
  rw [e]
  exact hR.pow_mem hk _
lemma mem_add_Y (g : St.Gap) (c : ℤ) : St.gAdd g (c • St.Y) ∈ R ↔ g ∈ R := by
  induction c using Int.induction_on with
  | zero => rw [zero_smul, St.gAdd_zero]
  | succ c ih =>
    rw [add_smul, one_smul, ← St.gAdd_add, ← hR.periodic]
    exact ih
  | pred c ih =>
    rw [hR.periodic, St.gAdd_add,
      show (-(c : ℤ) - 1) • St.Y + St.Y = -(c : ℤ) • St.Y by rw [sub_smul, one_smul, sub_add_cancel]]
    exact ih
lemma mem_add_T {g : St.Gap} (hg : g ∈ R) : ∀ n : ℕ, St.gAdd g ((n : ℤ) • T) ∈ R
  | 0 => by rw [Nat.cast_zero, zero_smul, St.gAdd_zero]; exact hg
  | n + 1 => by
    rw [Nat.cast_succ, add_smul, one_smul, ← St.gAdd_add]
    exact hR.shiftT _ (mem_add_T hg n)
lemma J_down {g : St.Gap} {i j : ℤ} (hj : j ∈ fsJ St T R g) (hij : i ≤ j) : i ∈ fsJ St T R g := by
  have h := hR.mem_add_T hj (j - i).toNat
  rw [St.gAdd_add, Int.toNat_of_nonneg (show (0 : ℤ) ≤ j - i by omega)] at h
  show St.gAdd g (-(i • T)) ∈ R
  have e : -(j • T) + (j - i) • T = -(i • T) := by rw [sub_smul]; abel
  rw [← e]
  exact h
lemma NT_eq (hT : det T St.Y = 1) :
    det (τ.cls St.A) St.Y • T = (St.rowsPf_k : ℤ) • St.p + det (τ.cls St.A) T • St.Y := by
  have h := fs_basis hT (τ.cls St.A)
  have hk : τ.cls St.A = (St.rowsPf_k : ℤ) • St.p := by rw [St.rowsPf_cls, natCast_zsmul]
  have e : det T (τ.cls St.A) = -det (τ.cls St.A) T := by simp only [det]; ring
  rw [e, neg_smul] at h
  rw [← hk]
  nth_rewrite 2 [h]
  abel
lemma mem_add_cN (hT : det T St.Y = 1) (g : St.Gap) (c : ℤ) :
    St.gAdd g ((c * det (τ.cls St.A) St.Y) • T) ∈ R ↔
      St.gAdd g ((c * St.rowsPf_k) • St.p) ∈ R := by
  have e : (c * det (τ.cls St.A) St.Y) • T =
      (c * St.rowsPf_k) • St.p + (c * det (τ.cls St.A) T) • St.Y := by
    rw [mul_smul, hR.NT_eq hT, smul_add, mul_smul, mul_smul]
  rw [e, ← St.gAdd_add, hR.mem_add_Y]
lemma J_nonempty (hT : det T St.Y = 1) (g : St.Gap) : (fsJ St T R g).Nonempty := by
  obtain ⟨k₀, hk₀⟩ := hR.row_in g
  set L := minimalPeriod (M.rowNext St.A) g.1.1 with hL
  have hLpos : 0 < L := St.rowsPf_L_pos g.2
  have hkpos := St.rowsPf_k_pos
  set c : ℕ := k₀.toNat with hc
  have h1 : (St.gNext ^ (((c * St.rowsPf_k) * L : ℕ) : ℤ)) g ∈ R := by
    refine hR.zpow_mono hk₀ ?_
    have : (k₀ : ℤ) ≤ c := by omega
    have h2 : (c : ℤ) ≤ ((c * St.rowsPf_k * L : ℕ) : ℤ) := by
      push_cast
      have : (1 : ℤ) ≤ St.rowsPf_k * L := by
        have : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
        nlinarith
      nlinarith
    omega
  rw [zpow_natCast, fs_next_period] at h1
  refine ⟨-((c : ℤ) * det (τ.cls St.A) St.Y), ?_⟩
  show St.gAdd g (-(-((c : ℤ) * det (τ.cls St.A) St.Y) • T)) ∈ R
  rw [neg_smul, neg_neg, hR.mem_add_cN hT]
  push_cast at h1
  exact h1
lemma J_bdd (hT : det T St.Y = 1) (g : St.Gap) : BddAbove (fsJ St T R g) := by
  obtain ⟨k₁, hk₁⟩ := hR.row_out g
  set L := minimalPeriod (M.rowNext St.A) g.1.1 with hL
  have hLpos : 0 < L := St.rowsPf_L_pos g.2
  have hkpos := St.rowsPf_k_pos
  set c : ℕ := (-k₁).toNat with hc
  refine ⟨(c : ℤ) * det (τ.cls St.A) St.Y, fun j hj => ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 := hR.J_down hj hlt.le
  have h2 : St.gAdd g (-(((c * St.rowsPf_k : ℕ) : ℤ) • St.p)) ∈ R := by
    have h3 : St.gAdd g ((-(c : ℤ) * det (τ.cls St.A) St.Y) • T) ∈ R := by
      have : (-(c : ℤ) * det (τ.cls St.A) St.Y) • T =
          -(((c : ℤ) * det (τ.cls St.A) St.Y) • T) := by rw [neg_mul, neg_smul]
      rw [this]; exact h1
    rw [hR.mem_add_cN hT] at h3
    have : (-(c : ℤ) * St.rowsPf_k) • St.p = -(((c * St.rowsPf_k : ℕ) : ℤ) • St.p) := by
      push_cast; rw [neg_mul, neg_smul]
    rw [this] at h3
    exact h3
  rw [fs_add_neg_period] at h2
  apply hk₁
  refine hR.zpow_mono h2 ?_
  have : (-k₁ : ℤ) ≤ c := by omega
  have h4 : (c : ℤ) ≤ ((c * St.rowsPf_k * L : ℕ) : ℤ) := by
    push_cast
    have : (1 : ℤ) ≤ St.rowsPf_k * L := by
      have : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
      nlinarith
    nlinarith
  rw [← hL]
  omega
lemma sSup_mem (hT : det T St.Y = 1) (g : St.Gap) : sSup (fsJ St T R g) ∈ fsJ St T R g :=
  Int.csSup_mem (hR.J_nonempty hT g) (hR.J_bdd hT g)
lemma le_sSup (hT : det T St.Y = 1) {g : St.Gap} {j : ℤ} (hj : j ∈ fsJ St T R g) :
    j ≤ sSup (fsJ St T R g) :=
  le_csSup (hR.J_bdd hT g) hj
lemma fsF_pos_iff (hT : det T St.Y = 1) (g : St.Gap) : 0 < fsF St T R g ↔ g ∈ R := by
  unfold fsF
  constructor
  · intro h
    have h0 := hR.J_down (hR.sSup_mem hT g) (show (0 : ℤ) ≤ sSup (fsJ St T R g) by omega)
    simpa [fsJ, St.gAdd_zero] using h0
  · intro hg
    have h0 : (0 : ℤ) ∈ fsJ St T R g := by simpa [fsJ, St.gAdd_zero] using hg
    have := hR.le_sSup hT h0
    omega
lemma J_add (hT : det T St.Y = 1) (g : St.Gap) (w : ℤ × ℤ) (j : ℤ) :
    j ∈ fsJ St T R (St.gAdd g w) ↔ j - det w St.Y ∈ fsJ St T R g := by
  show St.gAdd (St.gAdd g w) (-(j • T)) ∈ R ↔ St.gAdd g (-((j - det w St.Y) • T)) ∈ R
  have e : w + -(j • T) = -((j - det w St.Y) • T) + det T w • St.Y := by
    conv_lhs => rw [fs_basis hT w]
    rw [sub_smul]
    abel
  rw [St.gAdd_add, e, ← St.gAdd_add, hR.mem_add_Y]
lemma fsF_add (hT : det T St.Y = 1) (g : St.Gap) (w : ℤ × ℤ) :
    fsF St T R (St.gAdd g w) = fsF St T R g + det w St.Y := by
  unfold fsF
  have h1 := hR.sSup_mem hT (St.gAdd g w)
  have h2 := hR.sSup_mem hT g
  have a := hR.le_sSup hT ((hR.J_add hT g w _).1 h1)
  have b := hR.le_sSup hT (g := St.gAdd g w) (j := sSup (fsJ St T R g) + det w St.Y)
    ((hR.J_add hT g w _).2 (by rw [add_sub_cancel_right]; exact h2))
  omega
lemma fsF_mono (hT : det T St.Y = 1) {g h : St.Gap} (hgh : St.gArc g h) :
    fsF St T R g ≤ fsF St T R h := by
  unfold fsF
  have : fsJ St T R g ⊆ fsJ St T R h := fun j hj =>
    hR.closed _ _ hj (St.gArc_add g h _ hgh)
  have := csSup_le_csSup (hR.J_bdd hT h) (hR.J_nonempty hT g) this
  omega
end FsSep
public noncomputable def fsP (St : τ.TightSetup) (T : ℤ × ℤ) (R : Set St.Gap) : M.Node → ℤ
  | Sum.inl o => if ho : o ∈ St.A then fsF St T R ⟨(o, 0), ho⟩ else 0
  | Sum.inr _ => 0
lemma fsP_inl {o : D} (ho : o ∈ St.A) : fsP St T R (Sum.inl o) = fsF St T R ⟨(o, 0), ho⟩ := by
  simp [fsP, ho]
lemma fsP_spec (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) (hR : St.FsSep T R)
    (hT : det T St.Y = 1) (x : M.Arc) (hx : M.IsArc St.A x) :
    fsP St T R x.src ≤ fsP St T R x.tgt + det (M.arcCls τ.ω x) St.Y := by
  obtain ⟨d, hd, hs⟩ := St.isArc_src hspan hx
  obtain ⟨d', hd', ht⟩ := St.isArc_tgt hspan hx
  rw [hs, ht, fsP_inl hd, fsP_inl hd']
  have harc : St.gArc ⟨(d, 0), hd⟩ ⟨(d', 0 + M.arcCls τ.ω x), hd'⟩ := ⟨x, hx, hs, ht, rfl⟩
  have h1 := hR.fsF_mono hT harc
  have h2 := hR.fsF_add hT ⟨(d', 0), hd'⟩ (M.arcCls τ.ω x)
  have e : St.gAdd ⟨(d', 0), hd'⟩ (M.arcCls τ.ω x) = ⟨(d', 0 + M.arcCls τ.ω x), hd'⟩ := rfl
  rw [e] at h2
  omega
public noncomputable def fsSepSetup (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (hR : St.FsSep T R) (hT : det T St.Y = 1) : τ.TightSetup :=
  { St with P := fsP St T R, hP := fsP_spec hspan hR hT }
section SepSetup
variable (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v) (hR : St.FsSep T R)
  (hT : det T St.Y = 1)
lemma fsSepSetup_hi {o : D} (ho : o ∈ St.A) (z : ℤ × ℤ) :
    (fsSepSetup hspan hR hT).hi (o, z) = fsF St T R ⟨(o, z), ho⟩ := by
  rw [(fsSepSetup hspan hR hT).hi_of_mem ho]
  show fsP St T R (Sum.inl o) + det z St.Y = _
  rw [fsP_inl ho, ← hR.fsF_add hT]
  show fsF St T R ⟨(o, 0 + z), ho⟩ = _
  rw [zero_add]
lemma fsSepSetup_lo {o : D} (ho : o ∈ St.A) (z : ℤ × ℤ) :
    (fsSepSetup hspan hR hT).lo (o, z) = fsF St T R (St.gNext.symm ⟨(o, z), ho⟩) := by
  rw [(fsSepSetup hspan hR hT).lo_of_mem ho]
  have hp : M.rowPrev St.A o ∈ St.A := St.hA.rowPrev_mem ho
  show fsP St T R (Sum.inl (M.rowPrev St.A o)) + det (z - τ.ω (M.rowPrev St.A o)) St.Y = _
  rw [fsP_inl hp, ← hR.fsF_add hT]
  show fsF St T R ⟨(M.rowPrev St.A o, 0 + (z - τ.ω (M.rowPrev St.A o))), hp⟩ = _
  rw [zero_add]
  rfl
lemma fsSepSetup_isX {o : D} {z : ℤ × ℤ} (hx : (fsSepSetup hspan hR hT).IsX o z) :
    ∃ ho : o ∈ St.A, (⟨(o, z), ho⟩ : St.Gap) ∈ R ∧ St.gNext.symm ⟨(o, z), ho⟩ ∉ R := by
  obtain ⟨ho, hlo, hhi⟩ := hx
  refine ⟨ho, ?_, ?_⟩
  · rw [← hR.fsF_pos_iff hT, ← fsSepSetup_hi hspan hR hT ho]; exact hhi
  · rw [← hR.fsF_pos_iff hT, ← fsSepSetup_lo hspan hR hT ho]; omega
end SepSetup
theorem FsSep.exists_curve (hτ : τ.IsGood) (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    {B : Finset D} (hB : M.IsFamily B) (hBY : det (τ.cls B) St.Y = det (τ.cls St.A) St.Y)
    (hne : τ.cls B ≠ τ.cls St.A) (hR : St.FsSep T R) (hT : det T St.Y = 1) :
    ∃ n, ∃ S : M.VFCurve n, ∃ Λ : St.FsLift S, S.IsSimple ∧ St.FsTransverse S ∧
      τ.curveCls S = St.Y ∧ ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y ∧
      (∀ g, Λ.Right g ↔ g ∈ R) ∧ (∀ r, Λ.idx r = sIdx n r) ∧
      (∀ r, St.H (S.outC (Λ.idx r), Λ.pos r) = r + 1) := by
  set U := fsSepSetup hspan hR hT with hU
  obtain ⟨n, S, Λ', hcls, hn, hX, hidx, hHo⟩ := fs_exists_curve_lift U
  have hcls' : τ.curveCls S = St.Y := hcls
  have hn' : ((n + 1 : ℕ) : ℤ) = det (τ.cls St.A) St.Y := hn
  let Λ : St.FsLift S :=
    { idx := Λ'.idx, pos := Λ'.pos, o := Λ'.o, o_mem := Λ'.o_mem, o_vert := Λ'.o_vert,
      idx_succ := Λ'.idx_succ, pos_succ := Λ'.pos_succ, row := Λ'.row }
  have hsepR : ∀ r, Λ.sep r ∈ R ∧ St.gNext.symm (Λ.sep r) ∉ R := by
    intro r
    obtain ⟨ho, h1, h2⟩ := fsSepSetup_isX hspan hR hT (hX r)
    exact ⟨h1, h2⟩
  refine ⟨n, S, Λ, ?_, fun i => ?_, hcls', hn', fun g => ⟨?_, ?_⟩, hidx, hHo⟩
  · refine isSimple_of_card τ (fs_primitive hT) (fun m S' => det_cls_curveCls_le hτ St.hA S')
      (fun m S' => det_cls_curveCls_le hτ hB S') hBY hne S hcls' hn'
  · have h := tight_local hτ St.hA S (by rw [hcls']; exact hn') i
    exact ⟨h.2.1, h.2.2⟩
  · rintro ⟨m, hm⟩
    rw [← hm]
    exact hR.pow_mem (hsepR _).1 m
  · intro hg
    set r := St.gRow g with hr
    obtain ⟨k, hk⟩ := St.gSame_row (Λ.sep r) g (Λ.sep_row _)
    by_cases hk0 : 0 ≤ k
    · refine ⟨k.toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
      exact hk
    · exfalso
      apply (hsepR r).2
      have e : St.gNext.symm (Λ.sep r) = (St.gNext ^ ((-k - 1).toNat : ℕ)) g := by
        rw [← hk, ← Perm.mul_apply, ← zpow_natCast,
          Int.toNat_of_nonneg (show (0 : ℤ) ≤ -k - 1 by omega), ← zpow_add]
        rw [show -k - 1 + k = -1 by ring, zpow_neg, zpow_one]
        rfl
      rw [e]
      exact hR.pow_mem hg _
end GNW.CMap.TorusCoords.TightSetup
end

-- === MOD 192: GNW.TorusFiveShortCurve ===
section
open Equiv Function
namespace GNW.CMap.TorusCoords.TightSetup
variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
public def FsHs (M : CMap D) (G : D → ℤ × ℤ) (c : D) (z : ℤ × ℤ) (c' : D) (z' : ℤ × ℤ) : Prop :=
  M.cornerFace c = M.cornerFace c' ∧ z - G (M.σ c) = z' - G (M.σ c')
lemma FsHs.shift {G : D → ℤ × ℤ} {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M G c z c' z')
    (w : ℤ × ℤ) : FsHs M G c (z + w) c' (z' + w) :=
  ⟨h.1, by rw [add_sub_right_comm, h.2, add_sub_right_comm]⟩
lemma fs_per_int {α : Type*} (f : ℤ → α) (p : ℤ) (hf : ∀ r, f (r + p) = f r) :
    ∀ q r, f (r + q * p) = f r := by
  intro q
  induction q using Int.induction_on with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [add_mul, one_mul, ← add_assoc, hf, ih]
  | pred q ih =>
    intro r
    have := hf (r + (-(q : ℤ) - 1) * p)
    rw [add_assoc, show (-(q : ℤ) - 1) * p + p = -(q : ℤ) * p by ring, ih] at this
    exact this.symm
lemma fs_per_int_add (f : ℤ → ℤ × ℤ) (p : ℤ) (Y : ℤ × ℤ) (hf : ∀ r, f (r + p) = f r + Y) :
    ∀ q r, f (r + q * p) = f r + q • Y := by
  intro q
  induction q using Int.induction_on with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    rw [add_mul, one_mul, ← add_assoc, hf, ih, add_smul, one_smul, add_assoc]
  | pred q ih =>
    intro r
    have := hf (r + (-(q : ℤ) - 1) * p)
    rw [add_assoc, show (-(q : ℤ) - 1) * p + p = -(q : ℤ) * p by ring, ih] at this
    rw [sub_smul, one_smul]
    have h2 : f (r + (-(q : ℤ) - 1) * p) = f r + -(q : ℤ) • Y - Y := by rw [this]; abel
    rw [h2]; abel
lemma fs_fin_succ_val {m : ℕ} (j : Fin (m + 1)) :
    (((j + 1 : Fin (m + 1)) : ℕ) : ℤ) = (j : ℤ) + 1 ∨
      ((((j + 1 : Fin (m + 1)) : ℕ) : ℤ) = 0 ∧ (j : ℤ) + 1 = (m : ℤ) + 1) := by
  rw [Fin.val_add_one]
  split_ifs with h
  · right
    refine ⟨rfl, ?_⟩
    rw [h, Fin.val_last]
  · left
    simp
theorem fs_curve_of_rows (U : τ.TightSetup) (m : ℕ) (Yc : ℤ × ℤ) (r₀ : ℤ)
    (o : ℤ → D) (z : ℤ → ℤ × ℤ) (ci co : ℤ → D)
    (hpo : ∀ r, o (r + ((m : ℤ) + 1)) = o r)
    (hpz : ∀ r, z (r + ((m : ℤ) + 1)) = z r + Yc)
    (hpi : ∀ r, ci (r + ((m : ℤ) + 1)) = ci r)
    (hpc : ∀ r, co (r + ((m : ℤ) + 1)) = co r)
    (hmem : ∀ r, o r ∈ U.A) (hrow : ∀ r, U.lev (o r) (z r) = r)
    (hvi : ∀ r, M.vert (ci r) = M.vert (o r)) (hvo : ∀ r, M.vert (co r) = M.vert (o r))
    (hne : ∀ r, ci r ≠ co r)
    (hhs : ∀ r, FsHs M U.G (co r) (z r) (ci (r + 1)) (z (r + 1))) :
    ∃ S : M.VFCurve m, ∃ Λ : U.FsLift S, τ.curveCls S = Yc ∧ (∀ r, Λ.o r = o r) ∧
      (∀ r, Λ.pos r = z r) ∧ (∀ r, S.inC (Λ.idx r) = ci r ∧ S.outC (Λ.idx r) = co r) := by
  have hpi' := fs_per_int ci _ hpi
  have hpc' := fs_per_int co _ hpc
  have hpo' := fs_per_int o _ hpo
  have hpz' := fs_per_int_add z _ Yc hpz
  have hnext : ∀ j : Fin (m + 1), ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)) =
      ci (r₀ + (j : ℤ) + 1) := by
    intro j
    rcases fs_fin_succ_val j with h | ⟨h1, h2⟩
    · rw [h, add_assoc]
    · rw [h1, add_zero, add_assoc, h2]
      have := hpi r₀
      exact this.symm
  let S : M.VFCurve m :=
    { inC := fun j => ci (r₀ + (j : ℤ))
      outC := fun j => co (r₀ + (j : ℤ))
      same_vertex := fun j => (M.vert_eq_iff _ _).1 ((hvi _).trans (hvo _).symm)
      ne := fun j => hne _
      same_face := fun j => by
        show M.cornerFace (co (r₀ + (j : ℤ))) = M.cornerFace (ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)))
        rw [hnext]
        exact (hhs _).1 }
  have hseg : ∀ j : Fin (m + 1), τ.segDisp S j = z (r₀ + (j : ℤ) + 1) - z (r₀ + (j : ℤ)) := by
    intro j
    have e1 : τ.segDisp S j = U.G (M.σ (S.inC (j + 1))) - U.G (M.σ (S.outC j)) := by
      unfold TorusCoords.segDisp
      rw [← S.pow_segLen j, potential_pow U.hG]
      abel
    rw [e1]
    show U.G (M.σ (ci (r₀ + (((j + 1 : Fin (m + 1)) : ℕ) : ℤ)))) - U.G (M.σ (co (r₀ + (j : ℤ)))) = _
    rw [hnext]
    have h := (hhs (r₀ + (j : ℤ))).2
    calc U.G (M.σ (ci (r₀ + (j : ℤ) + 1))) - U.G (M.σ (co (r₀ + (j : ℤ))))
        = (z (r₀ + (j : ℤ)) - U.G (M.σ (co (r₀ + (j : ℤ))))) -
            (z (r₀ + (j : ℤ)) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) := by abel
      _ = (z (r₀ + (j : ℤ) + 1) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) -
            (z (r₀ + (j : ℤ)) - U.G (M.σ (ci (r₀ + (j : ℤ) + 1)))) := by rw [h]
      _ = _ := by abel
  have hdec : ∀ r : ℤ, r = r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ) + ((r - r₀) / ((m : ℤ) + 1)) *
      ((m : ℤ) + 1) := by
    intro r
    have := fs_sIdx_decomp m (r - r₀)
    linarith
  let Λ : U.FsLift S :=
    { idx := fun r => sIdx m (r - r₀)
      pos := z
      o := o
      o_mem := hmem
      o_vert := fun r => by
        show M.vert (o r) = M.vert (ci (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)))
        rw [hvi]
        conv_lhs => rw [hdec r]
        rw [hpo']
      idx_succ := fun r => by
        show sIdx m (r + 1 - r₀) = sIdx m (r - r₀) + 1
        rw [show r + 1 - r₀ = (r - r₀) + 1 by ring, fs_sIdx_succ]
      pos_succ := fun r => by
        show z (r + 1) = z r + τ.segDisp S (sIdx m (r - r₀))
        rw [hseg]
        set q := (r - r₀) / ((m : ℤ) + 1)
        set j := ((sIdx m (r - r₀) : ℕ) : ℤ)
        have e1 : r = r₀ + j + q * ((m : ℤ) + 1) := hdec r
        have e2 : r + 1 = r₀ + j + 1 + q * ((m : ℤ) + 1) := by linarith
        rw [e2, hpz', e1, hpz']
        abel
      row := hrow }
  refine ⟨S, Λ, ?_, fun r => rfl, fun r => rfl, fun r => ⟨?_, ?_⟩⟩
  · rw [show τ.curveCls S = ∑ j, τ.segDisp S j from rfl, Finset.sum_congr rfl fun j _ => hseg j,
      Fin.sum_univ_eq_sum_range (fun k : ℕ => z (r₀ + (k : ℤ) + 1) - z (r₀ + (k : ℤ))) (m + 1)]
    have h2 := Finset.sum_range_sub (fun k : ℕ => z (r₀ + (k : ℤ))) (m + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h2
    rw [h2, add_assoc, hpz r₀]
    abel
  · show ci (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)) = ci r
    conv_rhs => rw [hdec r]
    rw [hpi']
  · show co (r₀ + ((sIdx m (r - r₀) : ℕ) : ℤ)) = co r
    conv_rhs => rw [hdec r]
    rw [hpc']
public def fsExt {α : Type*} (β : ℤ) (r₀ : ℤ) (f : ℤ → α) (r : ℤ) : α := f (r₀ + (r - r₀) % β)
public def fsExtZ (β : ℤ) (r₀ : ℤ) (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) (r : ℤ) : ℤ × ℤ :=
  f (r₀ + (r - r₀) % β) + ((r - r₀) / β) • Yc
lemma fsExt_per {α : Type*} {β : ℤ} (r₀ : ℤ) (f : ℤ → α) (r : ℤ) :
    fsExt β r₀ f (r + β) = fsExt β r₀ f r := by
  unfold fsExt
  rw [show r + β - r₀ = (r - r₀) + 1 * β by ring, Int.add_mul_emod_self_right]
lemma fsExtZ_per {β : ℤ} (hβ : 0 < β) (r₀ : ℤ) (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) (r : ℤ) :
    fsExtZ β r₀ Yc f (r + β) = fsExtZ β r₀ Yc f r + Yc := by
  unfold fsExtZ
  rw [show r + β - r₀ = (r - r₀) + 1 * β by ring, Int.add_mul_emod_self_right,
    Int.add_mul_ediv_right _ _ hβ.ne', add_smul, one_smul, add_assoc]
lemma fsExt_base {α : Type*} {β : ℤ} {r₀ : ℤ} (f : ℤ → α) {r : ℤ} (h1 : r₀ ≤ r) (h2 : r < r₀ + β) :
    fsExt β r₀ f r = f r := by
  unfold fsExt
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1
  ring
lemma fsExtZ_base {β : ℤ} {r₀ : ℤ} (Yc : ℤ × ℤ) (f : ℤ → ℤ × ℤ) {r : ℤ} (h1 : r₀ ≤ r)
    (h2 : r < r₀ + β) : fsExtZ β r₀ Yc f r = f r := by
  unfold fsExtZ
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_smul, add_zero]
  congr 1
  ring
lemma fsExt_hs {β : ℤ} (hβ : 0 < β) (r₀ : ℤ) (Yc : ℤ × ℤ) (G : D → ℤ × ℤ) (z : ℤ → ℤ × ℤ)
    (ci co : ℤ → D)
    (hbase : ∀ r, r₀ ≤ r → r + 1 < r₀ + β → FsHs M G (co r) (z r) (ci (r + 1)) (z (r + 1)))
    (hwrap : FsHs M G (co (r₀ + β - 1)) (z (r₀ + β - 1)) (ci r₀) (z r₀ + Yc)) (r : ℤ) :
    FsHs M G (fsExt β r₀ co r) (fsExtZ β r₀ Yc z r) (fsExt β r₀ ci (r + 1))
      (fsExtZ β r₀ Yc z (r + 1)) := by
  unfold fsExt fsExtZ
  set j := (r - r₀) % β with hj
  set q := (r - r₀) / β with hq
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hβ.ne'
  have hjβ : j < β := Int.emod_lt_of_pos _ hβ
  have hdec : r - r₀ = j + q * β := by
    have := Int.emod_add_mul_ediv (r - r₀) β
    rw [← hj, ← hq] at this
    linarith [mul_comm β q]
  by_cases hlast : j + 1 < β
  · have e1 : (r + 1 - r₀) % β = j + 1 := by
      rw [show r + 1 - r₀ = (j + 1) + q * β by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) hlast]
    have e2 : (r + 1 - r₀) / β = q := by
      rw [show r + 1 - r₀ = (j + 1) + q * β by linarith, Int.add_mul_ediv_right _ _ hβ.ne',
        Int.ediv_eq_zero_of_lt (by omega) hlast, zero_add]
    rw [e1, e2, show r₀ + (j + 1) = r₀ + j + 1 by ring]
    exact (hbase (r₀ + j) (by omega) (by omega)).shift _
  · have hjl : j = β - 1 := by omega
    have e1 : (r + 1 - r₀) % β = 0 := by
      rw [show r + 1 - r₀ = (q + 1) * β by rw [add_mul, one_mul]; linarith,
        Int.mul_emod_left]
    have e2 : (r + 1 - r₀) / β = q + 1 := by
      rw [show r + 1 - r₀ = (q + 1) * β by rw [add_mul, one_mul]; linarith,
        Int.mul_ediv_cancel _ hβ.ne']
    rw [e1, e2, add_zero, hjl, add_smul, one_smul, ← add_assoc,
      show r₀ + (β - 1) = r₀ + β - 1 by ring]
    have := hwrap.shift (q • Yc)
    rw [add_right_comm] at this
    exact this
lemma fs_segDisp_eq (U : τ.TightSetup) {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    τ.segDisp S i = U.G (M.σ (S.inC (i + 1))) - U.G (M.σ (S.outC i)) := by
  unfold TorusCoords.segDisp
  rw [← S.pow_segLen i, potential_pow U.hG]
  abel
lemma fs_ofNat_succ (n t : ℕ) : Fin.ofNat (n + 1) (t + 1) = Fin.ofNat (n + 1) t + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  exact Nat.add_mod t 1 (n + 1)
namespace FsLift
variable {U : τ.TightSetup} {n : ℕ} {S : M.VFCurve n} (Λ : U.FsLift S)
lemma hs (r : ℤ) :
    FsHs M U.G (S.outC (Λ.idx r)) (Λ.pos r) (S.inC (Λ.idx (r + 1))) (Λ.pos (r + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Λ.idx_succ]; exact S.same_face _
  · rw [Λ.pos_succ, fs_segDisp_eq U S, Λ.idx_succ]
    abel
lemma idx_add (r : ℤ) : ∀ t : ℕ, Λ.idx (r + t) = Λ.idx r + Fin.ofNat (n + 1) t
  | 0 => by
    have e : Fin.ofNat (n + 1) 0 = 0 := Fin.ext (by simp)
    simp [e]
  | t + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Λ.idx_succ, idx_add r t, fs_ofNat_succ, add_assoc]
lemma idx_period (r : ℤ) : Λ.idx (r + ((n : ℤ) + 1)) = Λ.idx r := by
  have h := Λ.idx_add r (n + 1)
  have e : Fin.ofNat (n + 1) (n + 1) = 0 := Fin.ext (by simp)
  rw [e, add_zero] at h
  have e2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, h]
lemma pos_add (r : ℤ) : ∀ t : ℕ, Λ.pos (r + t) =
    Λ.pos r + ∑ j ∈ Finset.range t, τ.segDisp S (Λ.idx (r + j))
  | 0 => by simp
  | t + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Λ.pos_succ, pos_add r t, Finset.sum_range_succ, add_assoc]
lemma pos_period (r : ℤ) : Λ.pos (r + ((n : ℤ) + 1)) = Λ.pos r + τ.curveCls S := by
  have h := Λ.pos_add r (n + 1)
  have e2 : r + ((n : ℤ) + 1) = r + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e2, h]
  congr 1
  show ∑ j ∈ Finset.range (n + 1), τ.segDisp S (Λ.idx (r + j)) = ∑ i, τ.segDisp S i
  rw [Finset.sum_range (fun j => τ.segDisp S (Λ.idx (r + j)))]
  have e : ∀ j : Fin (n + 1), Λ.idx (r + ((j : ℕ) : ℤ)) = Λ.idx r + j := fun j => by
    rw [Λ.idx_add r j]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.addLeft (Λ.idx r)) (fun i => τ.segDisp S i)
lemma o_period (r : ℤ) :
    Λ.o (r + ((n : ℤ) + 1)) = Λ.o r := by
  apply U.hA.out_unique (Λ.o_mem _) (Λ.o_mem _)
  rw [Λ.o_vert, Λ.o_vert, Λ.idx_period]
end FsLift
end GNW.CMap.TorusCoords.TightSetup
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := GNW.CMap.CylDisc._milestoneProp_6

def H2 : Prop := GNW.CMap.CylDisc._milestoneProp_6 → GNW.GrunbaumNashWilliams.{0}

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 (@h1)

end OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
