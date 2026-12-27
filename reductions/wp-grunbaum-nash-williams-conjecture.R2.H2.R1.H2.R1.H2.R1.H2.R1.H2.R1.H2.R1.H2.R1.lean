import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

-- === MOD 231: GNW.DiscSplitEnd ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*} {n : ℕ} (D : PDisc V n) (j : Fin n)
public def spoke (i : ℕ) : V := (D.Γ.rot (D.t j))^[i] D.ω
public def SplitOK (p : ℕ) : Prop := 1 ≤ p ∧ ∀ i, 1 ≤ i → i ≤ p + 1 → D.spoke j i ≠ D.ω
public def InA (p : ℕ) (x : V) : Prop := ∃ i, 1 ≤ i ∧ i ≤ p ∧ D.spoke j i = x
public def InB (p : ℕ) (x : V) : Prop := D.Γ.adj (D.t j) x ∧ x ≠ D.ω ∧ ¬ D.InA j p x
public def splitProj : Option V → V
  | none => D.t j
  | some v => v
public noncomputable def splitSide (p : ℕ) (z : V) : Option V :=
  if D.InB j p z then none else some (D.t j)
public def splitAdj (p : ℕ) (x y : Option V) : Prop :=
  D.Γ.adj (D.splitProj j x) (D.splitProj j y) ∧
    (D.splitProj j x = D.t j → D.splitProj j y ≠ D.ω → x = D.splitSide j p (D.splitProj j y)) ∧
    (D.splitProj j y = D.t j → D.splitProj j x ≠ D.ω → y = D.splitSide j p (D.splitProj j x))
public noncomputable def splitRot (p : ℕ) : Option V → Option V → Option V
  | none, y => if D.splitProj j y = D.ω then some (D.spoke j (p + 1))
      else some (D.Γ.rot (D.t j) (D.splitProj j y))
  | some w, y =>
    if w = D.ω then (if y = some (D.t j) then none else some (D.Γ.rot D.ω (D.splitProj j y)))
    else if w = D.t j then
      (if D.splitProj j y = D.spoke j p then some D.ω else some (D.Γ.rot (D.t j) (D.splitProj j y)))
    else if D.Γ.rot w (D.splitProj j y) = D.t j then D.splitSide j p w
    else some (D.Γ.rot w (D.splitProj j y))
public def splitIdx (i : Fin (n + 1)) : Fin n :=
  ⟨if i.val ≤ j.val then i.val else i.val - 1, by
    have := i.isLt; have := j.isLt; split_ifs <;> omega⟩
public noncomputable def splitT (i : Fin (n + 1)) : Option V :=
  if i.val = j.val + 1 then none else some (D.t (splitIdx j i))
public noncomputable def splitLift (p : ℕ) (w z : V) : Option V :=
  if z = D.t j then D.splitSide j p w else some z
public def splitE (p : ℕ) (E' : Option V → Option V → Prop) (u v : V) : Prop :=
  if (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j) then
    ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω))
  else E' (D.splitLift j p v u) (D.splitLift j p u v)
public noncomputable def splitS (p : ℕ) (s : V → V → Bool) (x y : Option V) : Bool :=
  if (x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none) then s (D.spoke j p) (D.t j)
  else s (D.splitProj j x) (D.splitProj j y)
section spokes
variable {D j}
lemma sp_t_ne_ω : D.t j ≠ D.ω := by
  intro h
  have := D.t_adj j
  rw [h] at this
  exact D.Γ.adj_irrefl _ this
lemma sp_tk_ne_ω (k : Fin n) : D.t k ≠ D.ω := by
  intro h
  have := D.t_adj k
  rw [h] at this
  exact D.Γ.adj_irrefl _ this
lemma sp_adj_tω : D.Γ.adj (D.t j) D.ω := D.Γ.adj_symm (D.t_adj j)
lemma sp_ne_t_of_adj {v : V} (h : D.Γ.adj (D.t j) v) : v ≠ D.t j := (D.Γ.adj_ne h).symm
lemma spoke_zero : D.spoke j 0 = D.ω := rfl
lemma spoke_succ (i : ℕ) : D.spoke j (i + 1) = D.Γ.rot (D.t j) (D.spoke j i) :=
  Function.iterate_succ_apply' _ _ _
lemma spoke_adj (i : ℕ) : D.Γ.adj (D.t j) (D.spoke j i) := D.Γ.rot_iterate_adj sp_adj_tω i
lemma spoke_ne_t (i : ℕ) : D.spoke j i ≠ D.t j := sp_ne_t_of_adj (spoke_adj i)
lemma spoke_add (i k : ℕ) : (D.Γ.rot (D.t j))^[k] (D.spoke j i) = D.spoke j (i + k) := by
  unfold spoke; rw [← Function.iterate_add_apply, Nat.add_comm k i]
lemma spoke_period_ex : ∃ d, 0 < d ∧ D.spoke j d = D.ω := D.Γ.rot_period sp_adj_tω
end spokes
public noncomputable def spokeN : ℕ := Nat.find (spoke_period_ex (D := D) (j := j))
section spokes2
variable {D j}
lemma spokeN_pos : 0 < D.spokeN j := (Nat.find_spec (spoke_period_ex (D := D) (j := j))).1
lemma spoke_spokeN : D.spoke j (D.spokeN j) = D.ω :=
  (Nat.find_spec (spoke_period_ex (D := D) (j := j))).2
lemma spoke_ne_ω {i : ℕ} (h0 : 0 < i) (hi : i < D.spokeN j) : D.spoke j i ≠ D.ω :=
  fun h => Nat.find_min (spoke_period_ex (D := D) (j := j)) hi ⟨h0, h⟩
lemma spoke_mul_add (q r : ℕ) : D.spoke j (D.spokeN j * q + r) = D.spoke j r := by
  have hN : (D.Γ.rot (D.t j))^[D.spokeN j] D.ω = D.ω := spoke_spokeN
  show (D.Γ.rot (D.t j))^[D.spokeN j * q + r] D.ω = (D.Γ.rot (D.t j))^[r] D.ω
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hN]
lemma spoke_mod (i : ℕ) : D.spoke j (i % D.spokeN j) = D.spoke j i := by
  conv_rhs => rw [← Nat.div_add_mod i (D.spokeN j)]
  rw [spoke_mul_add]
lemma spoke_inj_lt {i k : ℕ} (hi : i < D.spokeN j) (hk : k < D.spokeN j)
    (h : D.spoke j i = D.spoke j k) : i = k := by
  wlog hik : i ≤ k generalizing i k
  · exact (this hk hi h.symm (by omega)).symm
  have h2 : (D.Γ.rot (D.t j))^[i] D.ω = (D.Γ.rot (D.t j))^[i] (D.spoke j (k - i)) := by
    rw [spoke_add, Nat.sub_add_cancel hik]; exact h
  have h3 := D.Γ.rot_iterate_inj sp_adj_tω (spoke_adj (k - i)) i h2
  by_contra hne
  exact spoke_ne_ω (D := D) (j := j) (i := k - i) (by omega) (by omega) h3.symm
lemma exists_spoke_lt {x : V} (hx : D.Γ.adj (D.t j) x) :
    ∃ i, i < D.spokeN j ∧ D.spoke j i = x := by
  obtain ⟨m, hm⟩ := D.Γ.rot_orbit sp_adj_tω hx
  exact ⟨m % D.spokeN j, Nat.mod_lt _ spokeN_pos, by rw [spoke_mod]; exact hm⟩
end spokes2
lemma sp_orbit_cover {α : Type*} (f : α → α) (o : α) {N : ℕ} (hN0 : 0 < N) (hN : f^[N] o = o)
    {u w : α} (hu : ∃ i, f^[i] o = u) (hw : ∃ i, f^[i] o = w) : ∃ k, f^[k] u = w := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨i', rfl⟩ := hw
  have hfix : f^[N * i] o = o := by rw [Function.iterate_mul, Function.iterate_fixed hN]
  have hle : i ≤ N * i := Nat.le_mul_of_pos_left i hN0
  refine ⟨N * i - i + i', ?_⟩
  rw [← Function.iterate_add_apply]
  generalize N * i = M at hfix hle ⊢
  rw [show M - i + i' + i = i' + M by omega, Function.iterate_add_apply, hfix]
section sectors
variable {D j} {p : ℕ}
lemma inA_adj {x : V} (h : D.InA j p x) : D.Γ.adj (D.t j) x := by
  obtain ⟨i, -, -, rfl⟩ := h; exact spoke_adj i
lemma SplitOK.lt_N (hp : D.SplitOK j p) : p + 1 < D.spokeN j := by
  by_contra hc
  exact hp.2 (D.spokeN j) spokeN_pos (by omega) spoke_spokeN
lemma inA_ne_ω (hp : D.SplitOK j p) {x : V} (h : D.InA j p x) : x ≠ D.ω := by
  obtain ⟨i, hi1, hip, rfl⟩ := h; exact hp.2 i hi1 (by omega)
lemma spoke_inA {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ p) : D.InA j p (D.spoke j i) := ⟨i, h1, hi, rfl⟩
lemma not_inA_spoke (hp : D.SplitOK j p) {i : ℕ} (hi : p < i) (hiN : i < D.spokeN j) :
    ¬ D.InA j p (D.spoke j i) := by
  rintro ⟨k, hk1, hkp, hk⟩
  have := spoke_inj_lt (D := D) (j := j) (by have := hp.lt_N; omega) hiN hk
  omega
lemma spoke_inB (hp : D.SplitOK j p) {i : ℕ} (hi : p < i) (hiN : i < D.spokeN j) :
    D.InB j p (D.spoke j i) :=
  ⟨spoke_adj i, spoke_ne_ω (by omega) hiN, not_inA_spoke hp hi hiN⟩
lemma spoke_succ_inB (hp : D.SplitOK j p) : D.InB j p (D.spoke j (p + 1)) :=
  spoke_inB hp (by omega) hp.lt_N
lemma inB_spoke (hp : D.SplitOK j p) {x : V} (h : D.InB j p x) :
    ∃ i, p < i ∧ i < D.spokeN j ∧ D.spoke j i = x := by
  obtain ⟨hadj, hω, hA⟩ := h
  obtain ⟨i, hiN, rfl⟩ := exists_spoke_lt hadj
  refine ⟨i, ?_, hiN, rfl⟩
  by_contra hle
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact hω (by rw [h0]; rfl)
  · exact hA ⟨i, h0, by omega, rfl⟩
lemma inA_or_inB {x : V} (hx : D.Γ.adj (D.t j) x) (hxω : x ≠ D.ω) :
    D.InA j p x ∨ D.InB j p x := by
  by_cases h : D.InA j p x
  · exact Or.inl h
  · exact Or.inr ⟨hx, hxω, h⟩
lemma not_inB_of_inA {x : V} (h : D.InA j p x) : ¬ D.InB j p x := fun hB => hB.2.2 h
lemma rot_t_ne_ω_of_A (hp : D.SplitOK j p) {v : V} (hv : v = D.ω ∨ D.InA j p v)
    (hvp : v ≠ D.spoke j p) : D.Γ.rot (D.t j) v ≠ D.ω := by
  intro hr
  rcases hv with rfl | ⟨i, hi1, hip, rfl⟩
  · exact hp.2 1 le_rfl (by omega) hr
  · have hip' : i < p := lt_of_le_of_ne hip (fun e => hvp (by rw [e]))
    rw [← spoke_succ] at hr
    exact hp.2 (i + 1) (by omega) (by omega) hr
theorem exists_splitOK {a b : V} (ha : D.Γ.adj (D.t j) a) (hb : D.Γ.adj (D.t j) b)
    (haω : a ≠ D.ω) (hbω : b ≠ D.ω) (hab : a ≠ b) :
    ∃ p, D.SplitOK j p ∧ ((D.InA j p a ∧ D.InB j p b) ∨ (D.InA j p b ∧ D.InB j p a)) := by
  obtain ⟨ia, hia, rfl⟩ := exists_spoke_lt ha
  obtain ⟨ib, hib, rfl⟩ := exists_spoke_lt hb
  have hia0 : 0 < ia := Nat.pos_of_ne_zero (fun h => haω (by rw [h]; rfl))
  have hib0 : 0 < ib := Nat.pos_of_ne_zero (fun h => hbω (by rw [h]; rfl))
  have hne : ia ≠ ib := fun h => hab (by rw [h])
  have key : ∀ x y, 0 < x → x < y → y < D.spokeN j →
      D.SplitOK j x ∧ D.InA j x (D.spoke j x) ∧ D.InB j x (D.spoke j y) := by
    intro x y hx hxy hy
    have hok : D.SplitOK j x := ⟨hx, fun i hi1 hi2 => spoke_ne_ω (by omega) (by omega)⟩
    exact ⟨hok, ⟨x, hx, le_rfl, rfl⟩, spoke_inB hok hxy hy⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨h1, h2, h3⟩ := key ia ib hia0 h hib
    exact ⟨ia, h1, Or.inl ⟨h2, h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := key ib ia hib0 h hia
    exact ⟨ib, h1, Or.inr ⟨h2, h3⟩⟩
end sectors
section adj
variable {D j} {p : ℕ}
@[simp] lemma splitProj_none : D.splitProj j none = D.t j := rfl
@[simp] lemma splitProj_some (v : V) : D.splitProj j (some v) = v := rfl
lemma splitProj_eq_t_iff {x : Option V} :
    D.splitProj j x = D.t j ↔ x = none ∨ x = some (D.t j) := by
  cases x with
  | none => simp
  | some v => simp
lemma splitProj_eq_some {x : Option V} {v : V} (h : D.splitProj j x = v) (hv : v ≠ D.t j) :
    x = some v := by
  cases x with
  | none => exact absurd h.symm hv
  | some w => exact congrArg some h
lemma splitProj_eq_ω {x : Option V} (h : D.splitProj j x = D.ω) : x = some D.ω :=
  splitProj_eq_some h sp_t_ne_ω.symm
lemma splitProj_side (z : V) : D.splitProj j (D.splitSide j p z) = D.t j := by
  unfold splitSide; split_ifs <;> rfl
lemma splitSide_of_inB {z : V} (h : D.InB j p z) : D.splitSide j p z = none := if_pos h
lemma splitSide_of_not_inB {z : V} (h : ¬ D.InB j p z) : D.splitSide j p z = some (D.t j) :=
  if_neg h
lemma splitProj_lift (w z : V) : D.splitProj j (D.splitLift j p w z) = z := by
  unfold splitLift; split_ifs with h
  · rw [splitProj_side, h]
  · rfl
lemma splitLift_of_ne {w z : V} (h : z ≠ D.t j) : D.splitLift j p w z = some z := if_neg h
lemma splitLift_t (w : V) : D.splitLift j p w (D.t j) = D.splitSide j p w := if_pos rfl
lemma splitAdj_symm {x y : Option V} (h : D.splitAdj j p x y) : D.splitAdj j p y x :=
  ⟨D.Γ.adj_symm h.1, h.2.2, h.2.1⟩
lemma splitAdj_proj {x y : Option V} (h : D.splitAdj j p x y) :
    D.Γ.adj (D.splitProj j x) (D.splitProj j y) := h.1
lemma splitAdj_irrefl (x : Option V) : ¬ D.splitAdj j p x x := fun h => D.Γ.adj_irrefl _ h.1
lemma splitAdj_some_some {u v : V} (hu : u ≠ D.t j) (hv : v ≠ D.t j) :
    D.splitAdj j p (some u) (some v) ↔ D.Γ.adj u v :=
  ⟨fun h => h.1, fun h => ⟨h, fun e => absurd e hu, fun e => absurd e hv⟩⟩
lemma splitAdj_A_iff (hp : D.SplitOK j p) (v : V) :
    D.splitAdj j p (some (D.t j)) (some v) ↔ v = D.ω ∨ D.InA j p v := by
  constructor
  · rintro ⟨h1, h2, -⟩
    by_cases hv : v = D.ω
    · exact Or.inl hv
    · right
      have h2' : some (D.t j) = D.splitSide j p v := h2 rfl hv
      by_contra hA
      have hB : D.InB j p v := ⟨h1, hv, hA⟩
      rw [splitSide_of_inB hB] at h2'
      cases h2'
  · rintro (rfl | hA)
    · exact ⟨sp_adj_tω, fun _ h => absurd rfl h, fun e => absurd e.symm sp_t_ne_ω⟩
    · exact ⟨inA_adj hA, fun _ _ => (splitSide_of_not_inB (not_inB_of_inA hA)).symm,
        fun e => absurd e (sp_ne_t_of_adj (inA_adj hA))⟩
lemma splitAdj_B_iff (v : V) :
    D.splitAdj j p none (some v) ↔ v = D.ω ∨ D.InB j p v := by
  constructor
  · rintro ⟨h1, h2, -⟩
    by_cases hv : v = D.ω
    · exact Or.inl hv
    · right
      have h2' : none = D.splitSide j p v := h2 rfl hv
      by_contra hB
      rw [splitSide_of_not_inB hB] at h2'
      cases h2'
  · rintro (rfl | hB)
    · exact ⟨sp_adj_tω, fun _ h => absurd rfl h, fun e => absurd e.symm sp_t_ne_ω⟩
    · exact ⟨hB.1, fun _ _ => (splitSide_of_inB hB).symm,
        fun e => absurd e (sp_ne_t_of_adj hB.1)⟩
lemma splitAdj_A_none : ¬ D.splitAdj j p (some (D.t j)) none := fun h => D.Γ.adj_irrefl _ h.1
lemma splitAdj_none_A : ¬ D.splitAdj j p none (some (D.t j)) := fun h => D.Γ.adj_irrefl _ h.1
lemma splitAdj_none_none : ¬ D.splitAdj j p none none := fun h => D.Γ.adj_irrefl _ h.1
lemma splitAdj_ω_iff (y : Option V) :
    D.splitAdj j p (some D.ω) y ↔ D.Γ.adj D.ω (D.splitProj j y) :=
  ⟨fun h => h.1, fun h => ⟨h, fun e => absurd e.symm sp_t_ne_ω, fun _ h' => absurd rfl h'⟩⟩
lemma splitAdj_gen_iff {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (y : Option V) :
    D.splitAdj j p (some w) y ↔
      D.Γ.adj w (D.splitProj j y) ∧ y = D.splitLift j p w (D.splitProj j y) := by
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, ?_⟩
    unfold splitLift
    split_ifs with hy
    · exact h3 hy hw
    · exact splitProj_eq_some rfl hy
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e => absurd e hwt, fun e _ => h2.trans ?_⟩
    unfold splitLift
    rw [if_pos e]
    rfl
lemma splitLift_proj {x y : Option V} (h : D.splitAdj j p x y)
    (hω : D.splitProj j x = D.t j → D.splitProj j y ≠ D.ω) :
    D.splitLift j p (D.splitProj j y) (D.splitProj j x) = x := by
  unfold splitLift
  split_ifs with hx
  · exact (h.2.1 hx (hω hx)).symm
  · exact (splitProj_eq_some rfl hx).symm
end adj
section rot
variable {D j} {p : ℕ}
lemma splitRot_none (y : Option V) : D.splitRot j p none y =
    if D.splitProj j y = D.ω then some (D.spoke j (p + 1))
    else some (D.Γ.rot (D.t j) (D.splitProj j y)) := rfl
lemma splitRot_ω (y : Option V) : D.splitRot j p (some D.ω) y =
    if y = some (D.t j) then none else some (D.Γ.rot D.ω (D.splitProj j y)) := by
  show (if D.ω = D.ω then _ else _) = _
  rw [if_pos rfl]
lemma splitRot_A (y : Option V) : D.splitRot j p (some (D.t j)) y =
    if D.splitProj j y = D.spoke j p then some D.ω
    else some (D.Γ.rot (D.t j) (D.splitProj j y)) := by
  show (if D.t j = D.ω then _ else if D.t j = D.t j then _ else _) = _
  rw [if_neg sp_t_ne_ω, if_pos rfl]
lemma splitRot_gen {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (y : Option V) :
    D.splitRot j p (some w) y = D.splitLift j p w (D.Γ.rot w (D.splitProj j y)) := by
  show (if w = D.ω then _ else if w = D.t j then _ else _) = _
  rw [if_neg hw, if_neg hwt]
  rfl
lemma splitRot_gen_iter {w : V} (hw : w ≠ D.ω) (hwt : w ≠ D.t j) (z : V) (k : ℕ) :
    (D.splitRot j p (some w))^[k] (D.splitLift j p w z) =
      D.splitLift j p w ((D.Γ.rot w)^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, splitRot_gen hw hwt, splitProj_lift,
      Function.iterate_succ_apply']
lemma splitRot_A_eq_ω (hp : D.SplitOK j p) {x : Option V}
    (h : D.splitAdj j p (some (D.t j)) x)
    (e : D.splitRot j p (some (D.t j)) x = some D.ω) : D.splitProj j x = D.spoke j p := by
  rw [splitRot_A] at e
  split_ifs at e with hx
  · exact hx
  · exfalso
    rcases x with _ | v
    · exact splitAdj_A_none h
    · exact rot_t_ne_ω_of_A hp ((splitAdj_A_iff hp v).1 h) hx (Option.some_injective _ e)
lemma splitRot_ω_eq_none {x : Option V} (e : D.splitRot j p (some D.ω) x = none) :
    x = some (D.t j) := by
  rw [splitRot_ω] at e
  split_ifs at e with hx
  exact hx
lemma splitRot_adj (hp : D.SplitOK j p) {x y : Option V} (h : D.splitAdj j p x y) :
    D.splitAdj j p x (D.splitRot j p x y) := by
  rcases x with _ | w
  · rcases y with _ | v
    · exact absurd h splitAdj_none_none
    · rw [splitAdj_B_iff] at h
      rw [splitRot_none, splitProj_some]
      split_ifs with hv
      · exact (splitAdj_B_iff _).2 (Or.inr (spoke_succ_inB hp))
      · rcases h with h | hB
        · exact absurd h hv
        · obtain ⟨i, hpi, hiN, rfl⟩ := inB_spoke hp hB
          rw [← spoke_succ, splitAdj_B_iff]
          by_cases hN : i + 1 = D.spokeN j
          · left; rw [hN]; exact spoke_spokeN
          · right; exact spoke_inB hp (by omega) (by omega)
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitAdj_ω_iff] at h ⊢
      rw [splitRot_ω]
      split_ifs with hy
      · exact D.t_adj j
      · exact D.Γ.rot_adj h
    · by_cases hwt : w = D.t j
      · subst hwt
        rcases y with _ | v
        · exact absurd h splitAdj_A_none
        · rw [splitAdj_A_iff hp] at h
          rw [splitRot_A, splitProj_some]
          split_ifs with hvp
          · exact (splitAdj_A_iff hp _).2 (Or.inl rfl)
          · rw [splitAdj_A_iff hp]
            right
            rcases h with rfl | ⟨i, hi1, hip, rfl⟩
            · exact ⟨1, le_rfl, hp.1, rfl⟩
            · have hip' : i < p := lt_of_le_of_ne hip (fun e => hvp (by rw [e]))
              exact ⟨i + 1, by omega, by omega, spoke_succ i⟩
      · rw [splitAdj_gen_iff hw hwt] at h ⊢
        rw [splitRot_gen hw hwt, splitProj_lift]
        exact ⟨D.Γ.rot_adj h.1, rfl⟩
lemma splitRot_inj (hp : D.SplitOK j p) {x y y' : Option V} (h : D.splitAdj j p x y)
    (h' : D.splitAdj j p x y') (e : D.splitRot j p x y = D.splitRot j p x y') : y = y' := by
  rcases x with _ | w
  · rcases y with _ | v
    · exact absurd h splitAdj_none_none
    rcases y' with _ | v'
    · exact absurd h' splitAdj_none_none
    rw [splitAdj_B_iff] at h h'
    rw [splitRot_none, splitRot_none, splitProj_some, splitProj_some] at e
    have key : ∀ {v' : V}, D.InB j p v' →
        some (D.spoke j (p + 1)) = some (D.Γ.rot (D.t j) v') → False := by
      intro v' hB' e
      have e' := Option.some_injective _ e
      rw [spoke_succ] at e'
      have := D.Γ.rot_inj (spoke_adj p) hB'.1 e'
      exact not_inB_of_inA (spoke_inA hp.1 le_rfl) (by rw [this]; exact hB')
    by_cases hv : v = D.ω <;> by_cases hv' : v' = D.ω
    · rw [hv, hv']
    · rw [if_pos hv, if_neg hv'] at e
      exact (key (h'.resolve_left hv') e).elim
    · rw [if_neg hv, if_pos hv'] at e
      exact (key (h.resolve_left hv) e.symm).elim
    · rw [if_neg hv, if_neg hv'] at e
      rw [D.Γ.rot_inj (h.resolve_left hv).1 (h'.resolve_left hv').1 (Option.some_injective _ e)]
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitAdj_ω_iff] at h h'
      rw [splitRot_ω, splitRot_ω] at e
      by_cases hy : y = some (D.t j) <;> by_cases hy' : y' = some (D.t j)
      · rw [hy, hy']
      · rw [if_pos hy, if_neg hy'] at e; cases e
      · rw [if_neg hy, if_pos hy'] at e; cases e
      · rw [if_neg hy, if_neg hy'] at e
        have h2 := D.Γ.rot_inj h h' (Option.some_injective _ e)
        rcases y with _ | v <;> rcases y' with _ | v'
        · rfl
        · simp only [splitProj_none, splitProj_some] at h2
          subst h2
          exact absurd rfl hy'
        · simp only [splitProj_none, splitProj_some] at h2
          subst h2
          exact absurd rfl hy
        · simp only [splitProj_some] at h2
          rw [h2]
    · by_cases hwt : w = D.t j
      · subst hwt
        rcases y with _ | v
        · exact absurd h splitAdj_A_none
        rcases y' with _ | v'
        · exact absurd h' splitAdj_A_none
        have ha : D.Γ.adj (D.t j) v := h.1
        have ha' : D.Γ.adj (D.t j) v' := h'.1
        rw [splitAdj_A_iff hp] at h h'
        rw [splitRot_A, splitRot_A, splitProj_some, splitProj_some] at e
        by_cases hv : v = D.spoke j p <;> by_cases hv' : v' = D.spoke j p
        · rw [hv, hv']
        · rw [if_pos hv, if_neg hv'] at e
          exact (rot_t_ne_ω_of_A hp h' hv' (Option.some_injective _ e).symm).elim
        · rw [if_neg hv, if_pos hv'] at e
          exact (rot_t_ne_ω_of_A hp h hv (Option.some_injective _ e)).elim
        · rw [if_neg hv, if_neg hv'] at e
          rw [D.Γ.rot_inj ha ha' (Option.some_injective _ e)]
      · rw [splitAdj_gen_iff hw hwt] at h h'
        rw [splitRot_gen hw hwt, splitRot_gen hw hwt] at e
        have e2 := congrArg (D.splitProj j) e
        rw [splitProj_lift, splitProj_lift] at e2
        have e3 := D.Γ.rot_inj h.1 h'.1 e2
        rw [h.2, h'.2, e3]
lemma splitRot_proj {x y : Option V}
    (h1 : ¬ (y = some (D.t j) ∧ D.splitProj j x = D.spoke j p))
    (h2 : ¬ (y = some D.ω ∧ x = some (D.t j))) (h3 : ¬ (y = none ∧ x = some D.ω)) :
    D.splitProj j (D.splitRot j p y x) = D.Γ.rot (D.splitProj j y) (D.splitProj j x) := by
  rcases y with _ | w
  · rw [splitRot_none]
    split_ifs with hx
    · exact absurd ⟨rfl, splitProj_eq_ω hx⟩ h3
    · rfl
  · by_cases hw : w = D.ω
    · subst hw
      rw [splitRot_ω]
      split_ifs with hx
      · exact absurd ⟨rfl, hx⟩ h2
      · rfl
    · by_cases hwt : w = D.t j
      · subst hwt
        rw [splitRot_A]
        split_ifs with hx
        · exact absurd ⟨rfl, hx⟩ h1
        · rfl
      · rw [splitRot_gen hw hwt, splitProj_lift]
        rfl
end rot
section ends
variable {D j} {p : ℕ}
lemma sp_val_finRotate {m : ℕ} (x : Fin m) :
    (finRotate m x).val = if x.val + 1 = m then 0 else x.val + 1 := by
  rcases m with _ | m
  · exact x.elim0
  · rw [coe_finRotate]
    by_cases h : x = Fin.last m
    · subst h; simp
    · have h1 : x.val ≠ m := fun e => h (Fin.ext (by simpa using e))
      rw [if_neg h, if_neg (by omega)]
lemma splitIdx_val (i : Fin (n + 1)) :
    (splitIdx j i).val = if i.val ≤ j.val then i.val else i.val - 1 := rfl
lemma splitIdx_castSucc : splitIdx j (Fin.castSucc j) = j := Fin.ext (by simp [splitIdx_val])
lemma splitIdx_succ : splitIdx j j.succ = j := Fin.ext (by simp [splitIdx_val])
lemma castSucc_ne_succ_sp : Fin.castSucc j ≠ j.succ := fun e => by
  have := congrArg Fin.val e
  simp at this
lemma splitT_succ : D.splitT j j.succ = none := if_pos (Fin.val_succ j)
lemma splitT_of_ne {i : Fin (n + 1)} (h : i ≠ j.succ) :
    D.splitT j i = some (D.t (splitIdx j i)) :=
  if_neg (fun e => h (Fin.ext (by rw [Fin.val_succ]; exact e)))
lemma splitT_castSucc : D.splitT j (Fin.castSucc j) = some (D.t j) := by
  rw [splitT_of_ne castSucc_ne_succ_sp, splitIdx_castSucc]
lemma splitT_proj (i : Fin (n + 1)) : D.splitProj j (D.splitT j i) = D.t (splitIdx j i) := by
  by_cases h : i = j.succ
  · subst h; rw [splitT_succ, splitIdx_succ]; rfl
  · rw [splitT_of_ne h]; rfl
lemma splitT_ne_ω (i : Fin (n + 1)) : D.splitT j i ≠ some D.ω := fun e =>
  sp_tk_ne_ω (splitIdx j i) (by rw [← splitT_proj, e]; rfl)
lemma splitT_inj : Function.Injective (D.splitT j) := by
  intro i k h
  by_cases hi : i = j.succ <;> by_cases hk : k = j.succ
  · rw [hi, hk]
  · rw [hi, splitT_succ, splitT_of_ne hk] at h; cases h
  · rw [hk, splitT_succ, splitT_of_ne hi] at h; cases h
  · rw [splitT_of_ne hi, splitT_of_ne hk] at h
    have h2 := congrArg Fin.val (D.t_inj (Option.some_injective _ h))
    rw [splitIdx_val, splitIdx_val] at h2
    have hi' : i.val ≠ j.val + 1 := fun e => hi (Fin.ext (by rw [Fin.val_succ]; exact e))
    have hk' : k.val ≠ j.val + 1 := fun e => hk (Fin.ext (by rw [Fin.val_succ]; exact e))
    apply Fin.ext
    split_ifs at h2 <;> omega
lemma splitRot_ω_splitT (i : Fin (n + 1)) :
    D.splitRot j p (some D.ω) (D.splitT j i) = D.splitT j (finRotate (n + 1) i) := by
  rw [splitRot_ω]
  by_cases hi : i = Fin.castSucc j
  · subst hi
    rw [if_pos splitT_castSucc]
    have : finRotate (n + 1) (Fin.castSucc j) = j.succ := by
      apply Fin.ext
      rw [sp_val_finRotate, Fin.coe_castSucc, Fin.val_succ, if_neg (by have := j.isLt; omega)]
    rw [this, splitT_succ]
  · rw [if_neg (fun e => hi (splitT_inj (e.trans splitT_castSucc.symm)))]
    rw [splitT_proj, D.t_rot]
    have hi' : i.val ≠ j.val := fun e => hi (Fin.ext e)
    have := i.isLt
    have := j.isLt
    have hne : finRotate (n + 1) i ≠ j.succ := by
      intro e
      have := congrArg Fin.val e
      rw [sp_val_finRotate, Fin.val_succ] at this
      split_ifs at this <;> omega
    rw [splitT_of_ne hne]
    have hidx : splitIdx j (finRotate (n + 1) i) = finRotate n (splitIdx j i) := by
      apply Fin.ext
      have e1 := sp_val_finRotate i
      have e3 := sp_val_finRotate (splitIdx j i)
      have e2 := splitIdx_val (j := j) i
      have e4 := splitIdx_val (j := j) (finRotate (n + 1) i)
      rw [e4, e3]
      split_ifs at e1 e2 <;> split_ifs <;> omega
    rw [hidx]
lemma splitT_all {y : Option V} (h : D.Γ.adj D.ω (D.splitProj j y)) :
    ∃ i, D.splitT j i = y := by
  rcases y with _ | v
  · exact ⟨j.succ, splitT_succ⟩
  · obtain ⟨k, hk⟩ := D.t_all v h
    by_cases hkj : k = j
    · subst hkj; exact ⟨Fin.castSucc k, by rw [splitT_castSucc, hk]⟩
    · have hk' : k.val ≠ j.val := fun e => hkj (Fin.ext e)
      have := k.isLt
      by_cases hlt : k.val < j.val
      · have hne : (⟨k.val, by omega⟩ : Fin (n + 1)) ≠ j.succ := fun e => by
          have := congrArg Fin.val e; rw [Fin.val_succ] at this; simp at this; omega
        have hidx : splitIdx j ⟨k.val, by omega⟩ = k := by
          apply Fin.ext
          show (if k.val ≤ j.val then k.val else k.val - 1) = k.val
          rw [if_pos (by omega)]
        exact ⟨⟨k.val, by omega⟩, by rw [splitT_of_ne hne, hidx, hk]⟩
      · have hne : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ j.succ := fun e => by
          have := congrArg Fin.val e; rw [Fin.val_succ] at this; simp at this; omega
        have hidx : splitIdx j ⟨k.val + 1, by omega⟩ = k := by
          apply Fin.ext
          show (if k.val + 1 ≤ j.val then k.val + 1 else k.val + 1 - 1) = k.val
          rw [if_neg (by omega)]
          omega
        exact ⟨⟨k.val + 1, by omega⟩, by rw [splitT_of_ne hne, hidx, hk]⟩
lemma splitT_adj (i : Fin (n + 1)) : D.splitAdj j p (some D.ω) (D.splitT j i) := by
  rw [splitAdj_ω_iff, splitT_proj]; exact D.t_adj _
end ends
section orbit
variable {D j} {p : ℕ}
lemma splitRot_ω_iter (k : ℕ) (hk : k < n + 1) :
    (D.splitRot j p (some D.ω))^[k] (D.splitT j ⟨0, by omega⟩) = D.splitT j ⟨k, hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_ω_splitT]
    congr 1
    apply Fin.ext
    rw [sp_val_finRotate, if_neg (by simp; omega)]
lemma splitRot_A_iter (hp : D.SplitOK j p) (i : ℕ) (hi : i ≤ p) :
    (D.splitRot j p (some (D.t j)))^[i] (some D.ω) = some (D.spoke j i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_A, splitProj_some,
      if_neg (fun e => by
        have := spoke_inj_lt (D := D) (j := j) (by have := hp.lt_N; omega)
          (by have := hp.lt_N; omega) e
        omega), spoke_succ]
lemma splitRot_B_iter (hp : D.SplitOK j p) (k : ℕ) (hk : p + k + 1 ≤ D.spokeN j) :
    (D.splitRot j p none)^[k + 1] (some D.ω) = some (D.spoke j (p + k + 1)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    show D.splitRot j p none (some D.ω) = _
    rw [splitRot_none, splitProj_some, if_pos rfl]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), splitRot_none, splitProj_some,
      if_neg (spoke_ne_ω (by omega) (by omega)), ← spoke_succ,
      show p + (k + 1) + 1 = p + k + 1 + 1 by omega]
lemma splitRot_orbit (hp : D.SplitOK j p) {x y y' : Option V} (h : D.splitAdj j p x y)
    (h' : D.splitAdj j p x y') : ∃ k, (D.splitRot j p x)^[k] y = y' := by
  have hN := hp.lt_N
  rcases x with _ | w
  ·
    have hper : (D.splitRot j p none)^[D.spokeN j - p] (some D.ω) = some D.ω := by
      have := splitRot_B_iter (D := D) (j := j) hp (D.spokeN j - p - 1) (by omega)
      rw [show D.spokeN j - p - 1 + 1 = D.spokeN j - p by omega,
        show p + (D.spokeN j - p - 1) + 1 = D.spokeN j by omega, spoke_spokeN] at this
      exact this
    have cover : ∀ {y}, D.splitAdj j p none y →
        ∃ i, (D.splitRot j p none)^[i] (some D.ω) = y := by
      intro y hy
      rcases y with _ | v
      · exact absurd hy splitAdj_none_none
      rcases (splitAdj_B_iff v).1 hy with rfl | hB
      · exact ⟨0, rfl⟩
      · obtain ⟨i, hpi, hiN, rfl⟩ := inB_spoke hp hB
        refine ⟨i - p - 1 + 1, ?_⟩
        rw [splitRot_B_iter hp _ (by omega), show p + (i - p - 1) + 1 = i by omega]
    exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
  · by_cases hw : w = D.ω
    · subst hw
      have hper : (D.splitRot j p (some D.ω))^[n + 1] (D.splitT j ⟨0, by omega⟩) =
          D.splitT j ⟨0, by omega⟩ := by
        rw [Function.iterate_succ_apply', splitRot_ω_iter n (by omega), splitRot_ω_splitT]
        congr 1
        apply Fin.ext
        rw [sp_val_finRotate, if_pos rfl]
      have cover : ∀ {y}, D.splitAdj j p (some D.ω) y →
          ∃ i, (D.splitRot j p (some D.ω))^[i] (D.splitT j ⟨0, by omega⟩) = y := by
        intro y hy
        obtain ⟨i, rfl⟩ := splitT_all ((splitAdj_ω_iff y).1 hy)
        exact ⟨i.val, by rw [splitRot_ω_iter i.val i.isLt]⟩
      exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
    · by_cases hwt : w = D.t j
      · subst hwt
        have hper : (D.splitRot j p (some (D.t j)))^[p + 1] (some D.ω) = some D.ω := by
          rw [Function.iterate_succ_apply', splitRot_A_iter hp p le_rfl, splitRot_A,
            splitProj_some, if_pos rfl]
        have cover : ∀ {y}, D.splitAdj j p (some (D.t j)) y →
            ∃ i, (D.splitRot j p (some (D.t j)))^[i] (some D.ω) = y := by
          intro y hy
          rcases y with _ | v
          · exact absurd hy splitAdj_A_none
          rcases (splitAdj_A_iff hp v).1 hy with rfl | ⟨i, hi1, hip, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨i, splitRot_A_iter hp i hip⟩
        exact sp_orbit_cover _ _ (by omega) hper (cover h) (cover h')
      · rw [splitAdj_gen_iff hw hwt] at h h'
        obtain ⟨k, hk⟩ := D.Γ.rot_orbit h.1 h'.1
        refine ⟨k, ?_⟩
        rw [h.2, splitRot_gen_iter hw hwt, hk, ← h'.2]
end orbit
lemma sp_sum_corr {α : Type*} (s : Finset α) (c : α) (hc : c ∈ s) (f g : α → ℕ) (k l : ℕ)
    (hcfg : f c + k = g c + l) (h : ∀ x ∈ s, x ≠ c → f x = g x) :
    (∑ x ∈ s, f x) + k = (∑ x ∈ s, g x) + l := by
  have hs : ∑ x ∈ s.erase c, f x = ∑ x ∈ s.erase c, g x :=
    Finset.sum_congr rfl
      (fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
  rw [← Finset.add_sum_erase s f hc, ← Finset.add_sum_erase s g hc, hs]
  omega
lemma sp_card_insertNone {W : Type*} (s : Finset W) (F : Option W → Prop) :
    ((Finset.insertNone s).filter F).card =
      (if F none then 1 else 0) + ∑ v ∈ s, (if F (some v) then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insertNone]
lemma sp_ite_iff {P Q : Prop} {iP : Decidable P} [iQ : Decidable Q] (h : P ↔ Q) :
    (@ite ℕ P iP 1 0) = (@ite ℕ Q iQ 1 0) := by
  by_cases hQ : Q
  · rw [if_pos (h.2 hQ), if_pos hQ]
  · rw [if_neg (fun hP => hQ (h.1 hP)), if_neg hQ]
lemma sp_bool_aux {x y z : Bool} {a b : Prop} (h1 : x ≠ y ↔ ¬ (a ↔ b)) (h2 : z ≠ y ↔ a) :
    x ≠ z ↔ b := by
  revert h1 h2
  cases x <;> cases y <;> cases z <;> simp <;> tauto
lemma sp_bool_flip {x y z : Bool} (h : x ≠ y) : (x = z ↔ ¬ (y = z)) := by
  revert h
  cases x <;> cases y <;> cases z <;> simp
section jordan
variable {D j} {p : ℕ}
lemma splitE_tω (E' : Option V → Option V → Prop) :
    D.splitE j p E' (D.t j) D.ω ↔ ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω)) := by
  unfold splitE; rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
lemma splitE_ωt (E' : Option V → Option V → Prop) :
    D.splitE j p E' D.ω (D.t j) ↔ ¬ (E' (some (D.t j)) (some D.ω) ↔ E' none (some D.ω)) := by
  unfold splitE; rw [if_pos (Or.inr ⟨rfl, rfl⟩)]
lemma splitE_of (E' : Option V → Option V → Prop) {u v : V}
    (h : ¬ ((u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j))) :
    D.splitE j p E' u v ↔ E' (D.splitLift j p v u) (D.splitLift j p u v) := by
  unfold splitE; rw [if_neg h]
lemma splitE_symm (E' : Option V → Option V → Prop) (hEs : ∀ {u v}, E' u v → E' v u) {u v : V}
    (h : D.splitE j p E' u v) : D.splitE j p E' v u := by
  by_cases hc : (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (splitE_ωt E').2 ((splitE_tω E').1 h)
    · exact (splitE_tω E').2 ((splitE_ωt E').1 h)
  · have hc' : ¬ ((v = D.t j ∧ u = D.ω) ∨ (v = D.ω ∧ u = D.t j)) := by tauto
    exact (splitE_of E' hc').2 (hEs ((splitE_of E' hc).1 h))
lemma splitE_adj (E' : Option V → Option V → Prop)
    (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v) {u v : V} (h : D.splitE j p E' u v) :
    D.Γ.adj u v := by
  by_cases hc : (u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sp_adj_tω
    · exact D.t_adj j
  · have := (hEa ((splitE_of E' hc).1 h)).1
    rwa [splitProj_lift, splitProj_lift] at this
lemma splitE_proj (E' : Option V → Option V → Prop) {x y : Option V} (hxy : D.splitAdj j p x y)
    (hn : ¬ ((D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
      (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j))) :
    D.splitE j p E' (D.splitProj j x) (D.splitProj j y) ↔ E' x y := by
  rw [splitE_of E' hn, splitLift_proj hxy (fun hx hy => hn (Or.inl ⟨hx, hy⟩)),
    splitLift_proj (splitAdj_symm hxy) (fun hy hx => hn (Or.inr ⟨hx, hy⟩))]
lemma splitE_even (hp : D.SplitOK j p) (E' : Option V → Option V → Prop)
    (hEs : ∀ {u v}, E' u v → E' v u) (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v)
    (hEv : ∀ v, Even ((Finset.insertNone D.Γ.verts).filter (fun u => E' v u)).card) (u : V) :
    Even (D.Γ.verts.filter (fun v => D.splitE j p E' u v)).card := by
  have htmem : D.t j ∈ D.Γ.verts := D.Γ.adj_mem sp_adj_tω
  rw [Finset.card_filter]
  by_cases hut : u = D.t j
  · subst hut
    have hA := hEv (some (D.t j))
    have hB := hEv none
    rw [sp_card_insertNone] at hA hB
    beta_reduce at hA hB
    rw [if_neg (fun h => splitAdj_A_none (hEa h)), zero_add] at hA
    rw [if_neg (fun h => splitAdj_none_none (hEa h)), zero_add] at hB
    have key := sp_sum_corr D.Γ.verts D.ω D.ω_mem
      (fun v => if D.splitE j p E' (D.t j) v then 1 else 0)
      (fun v => (if E' (some (D.t j)) (some v) then 1 else 0) + (if E' none (some v) then 1 else 0))
      (2 * (if E' (some (D.t j)) (some D.ω) ∧ E' none (some D.ω) then 1 else 0)) 0 ?_ ?_
    · beta_reduce at key
      rw [Finset.sum_add_distrib] at key
      rw [Nat.even_iff] at hA hB ⊢
      omega
    · beta_reduce
      rw [sp_ite_iff (splitE_tω E')]
      by_cases ha : E' (some (D.t j)) (some D.ω) <;> by_cases hb : E' none (some D.ω) <;>
        simp [ha, hb]
    · intro v _ hvω
      beta_reduce
      by_cases hvt : v = D.t j
      · subst hvt
        rw [sp_ite_iff (splitE_of E' (by
            rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact sp_t_ne_ω h
            · exact sp_t_ne_ω h))]
        rw [if_neg (fun h => splitAdj_irrefl _ (hEa h)), if_neg (fun h => splitAdj_irrefl _ (hEa h)),
          if_neg (fun h => splitAdj_none_A (hEa h))]
      · have hc : ¬ ((D.t j = D.t j ∧ v = D.ω) ∨ (D.t j = D.ω ∧ v = D.t j)) := by
          rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact hvω h
          · exact sp_t_ne_ω h
        by_cases hB : D.InB j p v
        · have hnA : ¬ E' (some (D.t j)) (some v) := fun h => by
            rcases (splitAdj_A_iff hp v).1 (hEa h) with h' | h'
            · exact hvω h'
            · exact not_inB_of_inA h' hB
          rw [sp_ite_iff (Q := E' none (some v)) (by
            rw [splitE_of E' hc, splitLift_t, splitLift_of_ne hvt, splitSide_of_inB hB]),
            if_neg hnA, zero_add]
        · have hnB : ¬ E' none (some v) := fun h => by
            rcases (splitAdj_B_iff v).1 (hEa h) with h' | h'
            · exact hvω h'
            · exact hB h'
          rw [sp_ite_iff (Q := E' (some (D.t j)) (some v)) (by
            rw [splitE_of E' hc, splitLift_t, splitLift_of_ne hvt, splitSide_of_not_inB hB]),
            if_neg hnB, add_zero]
  · by_cases huω : u = D.ω
    · subst huω
      have hΩ := hEv (some D.ω)
      rw [sp_card_insertNone] at hΩ
      beta_reduce at hΩ
      have key := sp_sum_corr D.Γ.verts (D.t j) htmem
        (fun v => if D.splitE j p E' D.ω v then 1 else 0)
        (fun v => if E' (some D.ω) (some v) then 1 else 0)
        (2 * (if E' (some (D.t j)) (some D.ω) ∧ E' none (some D.ω) then 1 else 0))
        (if E' (some D.ω) none then 1 else 0) ?_ ?_
      · beta_reduce at key
        rw [Nat.even_iff] at hΩ ⊢
        omega
      · beta_reduce
        rw [sp_ite_iff (splitE_ωt E'),
          sp_ite_iff (P := E' (some D.ω) (some (D.t j))) (Q := E' (some (D.t j)) (some D.ω))
            ⟨hEs, hEs⟩,
          sp_ite_iff (P := E' (some D.ω) none) (Q := E' none (some D.ω)) ⟨hEs, hEs⟩]
        by_cases ha : E' (some (D.t j)) (some D.ω) <;> by_cases hb : E' none (some D.ω) <;>
          simp [ha, hb]
      · intro v _ hvt
        beta_reduce
        have hc : ¬ ((D.ω = D.t j ∧ v = D.ω) ∨ (D.ω = D.ω ∧ v = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact sp_t_ne_ω h.symm
          · exact hvt h
        rw [sp_ite_iff (Q := E' (some D.ω) (some v)) (by
          rw [splitE_of E' hc, splitLift_of_ne (sp_t_ne_ω (D := D) (j := j)).symm,
            splitLift_of_ne hvt])]
    · have hU := hEv (some u)
      rw [sp_card_insertNone] at hU
      beta_reduce at hU
      have key := sp_sum_corr D.Γ.verts (D.t j) htmem
        (fun v => if D.splitE j p E' u v then 1 else 0)
        (fun v => if E' (some u) (some v) then 1 else 0) 0
        (if E' (some u) none then 1 else 0) ?_ ?_
      · beta_reduce at key
        rw [Nat.even_iff] at hU ⊢
        omega
      · beta_reduce
        have hc : ¬ ((u = D.t j ∧ D.t j = D.ω) ∨ (u = D.ω ∧ D.t j = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact hut h
          · exact huω h
        by_cases hB : D.InB j p u
        · have hnA : ¬ E' (some u) (some (D.t j)) := fun h => by
            rcases (splitAdj_A_iff hp u).1 (hEa (hEs h)) with h' | h'
            · exact huω h'
            · exact not_inB_of_inA h' hB
          rw [sp_ite_iff (Q := E' (some u) none) (by
            rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_t, splitSide_of_inB hB]),
            add_zero, if_neg hnA, zero_add]
        · have hnB : ¬ E' (some u) none := fun h => by
            rcases (splitAdj_B_iff u).1 (hEa (hEs h)) with h' | h'
            · exact huω h'
            · exact hB h'
          rw [sp_ite_iff (Q := E' (some u) (some (D.t j))) (by
            rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_t, splitSide_of_not_inB hB]),
            add_zero, if_neg hnB, add_zero]
      · intro v _ hvt
        beta_reduce
        have hc : ¬ ((u = D.t j ∧ v = D.ω) ∨ (u = D.ω ∧ v = D.t j)) := by
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact hut h
          · exact huω h
        rw [sp_ite_iff (Q := E' (some u) (some v)) (by
          rw [splitE_of E' hc, splitLift_of_ne hut, splitLift_of_ne hvt])]
lemma splitS_A (s : V → V → Bool) :
    D.splitS j p s (some (D.t j)) (some D.ω) = s (D.spoke j p) (D.t j) :=
  if_pos (Or.inl ⟨rfl, rfl⟩)
lemma splitS_ωB (s : V → V → Bool) :
    D.splitS j p s (some D.ω) none = s (D.spoke j p) (D.t j) :=
  if_pos (Or.inr ⟨rfl, rfl⟩)
lemma splitS_of (s : V → V → Bool) {x y : Option V}
    (h : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none))) :
    D.splitS j p s x y = s (D.splitProj j x) (D.splitProj j y) := if_neg h
theorem split_jordan (hp : D.SplitOK j p) (E' : Option V → Option V → Prop)
    (hEs : ∀ {u v}, E' u v → E' v u) (hEa : ∀ {u v}, E' u v → D.splitAdj j p u v)
    (hEv : ∀ v, Even ((Finset.insertNone D.Γ.verts).filter (fun u => E' v u)).card) :
    ∃ s : Option V → Option V → Bool,
      (∀ {u v}, D.splitAdj j p u v → s v (D.splitRot j p v u) = s u v) ∧
      (∀ {u v}, D.splitAdj j p u v → (s u v ≠ s v u ↔ E' u v)) := by
  obtain ⟨s, hface, hflip⟩ := D.Γ.jordan (D.splitE j p E') (fun h => splitE_symm E' hEs h)
    (fun h => splitE_adj E' hEa h) (splitE_even hp E' hEs hEa hEv)
  have hstep : ∀ m, m ≤ p → ((s (D.spoke j m) (D.t j) = s D.ω (D.t j)) ↔
      Even ((Finset.range (m + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).card) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (Finset.range (0 + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k))) = ∅ :=
        Finset.filter_eq_empty_iff.2 (fun k hk h => by
          rw [Finset.mem_range] at hk
          have := h.1
          omega)
      rw [h0, Finset.card_empty]
      exact iff_of_true rfl ⟨0, rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hsub : m + 1 ∉ (Finset.range (m + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k))) := by
        rw [Finset.mem_filter, Finset.mem_range]
        intro h
        exact absurd h.1 (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]
      beta_reduce
      have hA : D.InA j p (D.spoke j (m + 1)) := spoke_inA (by omega) hm
      have hflipm : s (D.spoke j (m + 1)) (D.t j) ≠ s (D.t j) (D.spoke j (m + 1)) ↔
          E' (some (D.t j)) (some (D.spoke j (m + 1))) := by
        rw [hflip (D.Γ.adj_symm (spoke_adj (m + 1))), splitE_of E' (by
            rintro (⟨h, -⟩ | ⟨h, -⟩)
            · exact spoke_ne_t _ h
            · exact hp.2 (m + 1) (by omega) (by omega) h), splitLift_t,
          splitSide_of_not_inB (not_inB_of_inA hA), splitLift_of_ne (spoke_ne_t _)]
        exact ⟨hEs, hEs⟩
      have hface' : s (D.t j) (D.spoke j (m + 1)) = s (D.spoke j m) (D.t j) := by
        rw [spoke_succ]; exact hface (D.Γ.adj_symm (spoke_adj m))
      by_cases he : E' (some (D.t j)) (some (D.spoke j (m + 1)))
      · rw [if_pos (show 1 ≤ m + 1 ∧ E' (some (D.t j)) (some (D.spoke j (m + 1))) from
            ⟨by omega, he⟩), Finset.card_insert_of_notMem hsub, Nat.even_add_one, ← ih']
        have hne := hflipm.2 he
        rw [hface'] at hne
        exact sp_bool_flip hne
      · rw [if_neg (fun h => he h.2), ← ih']
        have heq : s (D.spoke j (m + 1)) (D.t j) = s (D.t j) (D.spoke j (m + 1)) := by
          by_contra hne; exact he (hflipm.1 hne)
        rw [heq, hface']
  have hcnt : ((Finset.range (p + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).card +
        (if E' (some (D.t j)) (some D.ω) then 1 else 0) =
      ((Finset.insertNone D.Γ.verts).filter (fun u => E' (some (D.t j)) u)).card := by
    rw [sp_card_insertNone]
    beta_reduce
    rw [if_neg (fun h => splitAdj_A_none (hEa h)), zero_add]
    have himg : D.Γ.verts.filter (fun v => v ≠ D.ω ∧ E' (some (D.t j)) (some v)) =
        ((Finset.range (p + 1)).filter
          (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))).image (D.spoke j) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨-, hvω, he⟩
        rcases (splitAdj_A_iff hp v).1 (hEa he) with h | ⟨i, hi1, hip, rfl⟩
        · exact absurd h hvω
        · exact ⟨i, ⟨by omega, hi1, he⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hi1, he⟩, rfl⟩
        exact ⟨D.Γ.adj_mem' (spoke_adj i), hp.2 i hi1 (by omega), he⟩
    have hinj : Set.InjOn (D.spoke j) ↑((Finset.range (p + 1)).filter
        (fun k => 1 ≤ k ∧ E' (some (D.t j)) (some (D.spoke j k)))) := by
      intro i hi k hk e
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hk
      have := hp.lt_N
      exact spoke_inj_lt (by omega) (by omega) e
    have hT := Finset.card_filter (fun v => v ≠ D.ω ∧ E' (some (D.t j)) (some v)) D.Γ.verts
    rw [himg, Finset.card_image_of_injOn hinj] at hT
    have key := sp_sum_corr D.Γ.verts D.ω D.ω_mem
      (fun v => if v ≠ D.ω ∧ E' (some (D.t j)) (some v) then 1 else 0)
      (fun v => if E' (some (D.t j)) (some v) then 1 else 0)
      (if E' (some (D.t j)) (some D.ω) then 1 else 0) 0 ?_ ?_
    · beta_reduce at key
      omega
    · beta_reduce
      rw [if_neg (fun h => h.1 rfl)]
      simp
    · intro v _ hvω
      beta_reduce
      exact sp_ite_iff (P := v ≠ D.ω ∧ E' (some (D.t j)) (some v))
        (Q := E' (some (D.t j)) (some v)) ⟨fun h => h.2, fun h => ⟨hvω, h⟩⟩
  have hpar : s (D.spoke j p) (D.t j) ≠ s D.ω (D.t j) ↔ E' (some (D.t j)) (some D.ω) := by
    have hEA := hEv (some (D.t j))
    rw [← hcnt, Nat.even_iff] at hEA
    have hs := hstep p le_rfl
    rw [Nat.even_iff] at hs
    by_cases ha : E' (some (D.t j)) (some D.ω)
    · rw [if_pos ha] at hEA
      exact ⟨fun _ => ha, fun _ heq => by have := hs.1 heq; omega⟩
    · rw [if_neg ha] at hEA
      exact ⟨fun hne => absurd (hs.2 (by omega)) hne, fun h => absurd h ha⟩
  have hparB : s (D.t j) D.ω ≠ s (D.spoke j p) (D.t j) ↔ E' none (some D.ω) := by
    have h1 := hflip (sp_adj_tω (D := D) (j := j))
    rw [splitE_tω] at h1
    exact sp_bool_aux h1 hpar
  refine ⟨D.splitS j p s, ?_, ?_⟩
  · intro x y hxy
    by_cases e1 : y = some (D.t j) ∧ D.splitProj j x = D.spoke j p
    · obtain ⟨rfl, hx⟩ := e1
      have hx' : x = some (D.spoke j p) := splitProj_eq_some hx (spoke_ne_t p)
      subst hx'
      rw [splitRot_A, splitProj_some, if_pos rfl, splitS_A,
        splitS_of s (by simp [spoke_ne_t, sp_t_ne_ω]), splitProj_some, splitProj_some]
    by_cases e2 : y = some D.ω ∧ x = some (D.t j)
    · obtain ⟨rfl, rfl⟩ := e2
      rw [splitRot_ω, if_pos rfl, splitS_ωB, splitS_A]
    by_cases e3 : y = none ∧ x = some D.ω
    · obtain ⟨rfl, rfl⟩ := e3
      rw [splitRot_none, splitProj_some, if_pos rfl, splitS_ωB, splitS_of s (by simp),
        splitProj_none, splitProj_some, spoke_succ]
      exact hface (D.Γ.adj_symm (spoke_adj p))
    have hrot := splitRot_proj (p := p) e1 e2 e3
    have hn1 : ¬ ((y = some (D.t j) ∧ D.splitRot j p y x = some D.ω) ∨
        (y = some D.ω ∧ D.splitRot j p y x = none)) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact e1 ⟨rfl, splitRot_A_eq_ω hp (splitAdj_symm hxy) h⟩
      · exact e2 ⟨rfl, splitRot_ω_eq_none h⟩
    have hn2 : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact e2 ⟨h2, h1⟩
      · exact e3 ⟨h2, h1⟩
    rw [splitS_of s hn1, splitS_of s hn2, hrot]
    exact hface hxy.1
  · have gen : ∀ {x y : Option V}, D.splitAdj j p x y →
        ¬ ((D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
          (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j)) →
        (D.splitS j p s x y ≠ D.splitS j p s y x ↔ E' x y) := by
      intro x y hxy hn
      have c1 : ¬ ((x = some (D.t j) ∧ y = some D.ω) ∨ (x = some D.ω ∧ y = none)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hn (Or.inl ⟨rfl, rfl⟩)
        · exact hn (Or.inr ⟨rfl, rfl⟩)
      have c2 : ¬ ((y = some (D.t j) ∧ x = some D.ω) ∨ (y = some D.ω ∧ x = none)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hn (Or.inr ⟨rfl, rfl⟩)
        · exact hn (Or.inl ⟨rfl, rfl⟩)
      rw [splitS_of s c1, splitS_of s c2, ← splitE_proj E' hxy hn]
      exact hflip hxy.1
    intro x y hxy
    by_cases hn : (D.splitProj j x = D.t j ∧ D.splitProj j y = D.ω) ∨
        (D.splitProj j x = D.ω ∧ D.splitProj j y = D.t j)
    · rcases hn with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hy' := splitProj_eq_ω hy
        subst hy'
        rcases splitProj_eq_t_iff.1 hx with rfl | rfl
        · rw [splitS_of s (by simp), splitS_ωB]; exact hparB
        · rw [splitS_A, splitS_of s (by simp [sp_t_ne_ω, sp_t_ne_ω.symm])]; exact hpar
      · have hx' := splitProj_eq_ω hx
        subst hx'
        rcases splitProj_eq_t_iff.1 hy with rfl | rfl
        · rw [splitS_ωB, splitS_of s (by simp)]
          exact ne_comm.trans (hparB.trans ⟨hEs, hEs⟩)
        · rw [splitS_of s (by simp [sp_t_ne_ω, sp_t_ne_ω.symm]), splitS_A]
          exact ne_comm.trans (hpar.trans ⟨hEs, hEs⟩)
    · exact gen hxy hn
end jordan
public noncomputable def splitΓ (p : ℕ) (hp : D.SplitOK j p) : PGraph (Option V) where
  verts := Finset.insertNone D.Γ.verts
  adj := D.splitAdj j p
  adj_symm := fun h => splitAdj_symm h
  adj_irrefl := splitAdj_irrefl
  adj_mem := fun {x y} h => by
    rcases x with _ | v
    · exact Finset.none_mem_insertNone
    · exact Finset.some_mem_insertNone.2 (D.Γ.adj_mem h.1)
  rot := D.splitRot j p
  rot_adj := fun h => splitRot_adj hp h
  rot_inj := fun hu hw h => splitRot_inj hp hu hw h
  rot_orbit := fun hu hw => splitRot_orbit hp hu hw
  jordan := fun E hEs hEa hEv => split_jordan hp E hEs hEa hEv
public noncomputable def splitEnd (p : ℕ) (hp : D.SplitOK j p) : PDisc (Option V) (n + 1) where
  Γ := D.splitΓ j p hp
  ω := some D.ω
  t := D.splitT j
  ω_mem := Finset.some_mem_insertNone.2 D.ω_mem
  t_adj i := splitT_adj i
  t_all v h := splitT_all ((splitAdj_ω_iff v).1 h)
  t_inj := splitT_inj
  t_rot i := splitRot_ω_splitT i
section splitEnd
variable {D j} {p : ℕ} (hp : D.SplitOK j p)
@[simp] lemma splitEnd_verts : (D.splitEnd j p hp).Γ.verts = Finset.insertNone D.Γ.verts := rfl
@[simp] lemma splitEnd_adj : (D.splitEnd j p hp).Γ.adj = D.splitAdj j p := rfl
@[simp] lemma splitEnd_rot : (D.splitEnd j p hp).Γ.rot = D.splitRot j p := rfl
@[simp] lemma splitEnd_ω : (D.splitEnd j p hp).ω = some D.ω := rfl
@[simp] lemma splitEnd_t : (D.splitEnd j p hp).t = D.splitT j := rfl
end splitEnd
public def splitP2 (d : Option V × Option V) : V × V := (D.splitProj j d.1, D.splitProj j d.2)
public def SplitReg (p : ℕ) (d : Option V × Option V) : Prop :=
  D.splitAdj j p d.1 d.2 ∧ d ≠ (some (D.t j), some D.ω) ∧ d ≠ (some D.ω, none)
section faces
variable {D j} {p : ℕ} (hp : D.SplitOK j p)
lemma splitFace_exc1 : (D.splitΓ j p hp).faceStep (some (D.spoke j p), some (D.t j)) =
    (some (D.t j), some D.ω) := by
  change (some (D.t j), D.splitRot j p (some (D.t j)) (some (D.spoke j p))) = _
  rw [splitRot_A, splitProj_some, if_pos rfl]
lemma splitFace_exc2 : (D.splitΓ j p hp).faceStep (some (D.t j), some D.ω) =
    (some D.ω, none) := by
  change (some D.ω, D.splitRot j p (some D.ω) (some (D.t j))) = _
  rw [splitRot_ω, if_pos rfl]
lemma splitFace_exc3 : (D.splitΓ j p hp).faceStep (some D.ω, none) =
    (none, some (D.spoke j (p + 1))) := by
  change (none, D.splitRot j p none (some D.ω)) = _
  rw [splitRot_none, splitProj_some, if_pos rfl]
include hp in
lemma splitReg_exc3 : D.SplitReg j p (none, some (D.spoke j (p + 1))) :=
  ⟨(splitAdj_B_iff _).2 (Or.inr (spoke_succ_inB hp)), by simp, by simp⟩
lemma sp_faceStep_spoke : D.Γ.faceStep (D.spoke j p, D.t j) = (D.t j, D.spoke j (p + 1)) := by
  change (D.t j, D.Γ.rot (D.t j) (D.spoke j p)) = _
  rw [spoke_succ]
lemma splitFace_step {d : Option V × Option V} (hd : D.SplitReg j p d)
    (hne : d ≠ (some (D.spoke j p), some (D.t j))) :
    D.SplitReg j p ((D.splitΓ j p hp).faceStep d) ∧
      D.splitP2 j ((D.splitΓ j p hp).faceStep d) = D.Γ.faceStep (D.splitP2 j d) := by
  obtain ⟨x, y⟩ := d
  obtain ⟨hxy, h1, h2⟩ := hd
  have e1 : ¬ (y = some (D.t j) ∧ D.splitProj j x = D.spoke j p) := by
    rintro ⟨rfl, hx⟩
    exact hne (by rw [splitProj_eq_some hx (spoke_ne_t p)])
  have e2 : ¬ (y = some D.ω ∧ x = some (D.t j)) := by
    rintro ⟨rfl, rfl⟩; exact h1 rfl
  have e3 : ¬ (y = none ∧ x = some D.ω) := by
    rintro ⟨rfl, rfl⟩; exact h2 rfl
  refine ⟨⟨splitRot_adj hp (splitAdj_symm hxy), ?_, ?_⟩, ?_⟩
  · intro e
    change (y, D.splitRot j p y x) = (some (D.t j), some D.ω) at e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact e1 ⟨rfl, splitRot_A_eq_ω hp (splitAdj_symm hxy) e'⟩
  · intro e
    change (y, D.splitRot j p y x) = (some D.ω, none) at e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact e2 ⟨rfl, splitRot_ω_eq_none e'⟩
  · change (D.splitProj j y, D.splitProj j (D.splitRot j p y x)) =
      (D.splitProj j y, D.Γ.rot (D.splitProj j y) (D.splitProj j x))
    rw [splitRot_proj e1 e2 e3]
lemma splitFace_three : (D.splitΓ j p hp).faceStep^[3] (some (D.spoke j p), some (D.t j)) =
    (none, some (D.spoke j (p + 1))) := by
  change (D.splitΓ j p hp).faceStep ((D.splitΓ j p hp).faceStep
    ((D.splitΓ j p hp).faceStep (some (D.spoke j p), some (D.t j)))) = _
  rw [splitFace_exc1, splitFace_exc2, splitFace_exc3]
lemma splitFace_bwd {d : Option V × Option V} (hd : D.SplitReg j p d) (m : ℕ) :
    ∃ m', D.SplitReg j p ((D.splitΓ j p hp).faceStep^[m'] d) ∧
      D.splitP2 j ((D.splitΓ j p hp).faceStep^[m'] d) = D.Γ.faceStep^[m] (D.splitP2 j d) := by
  induction m with
  | zero => exact ⟨0, hd, rfl⟩
  | succ m ih =>
    obtain ⟨m', hr, he⟩ := ih
    by_cases hx : (D.splitΓ j p hp).faceStep^[m'] d = (some (D.spoke j p), some (D.t j))
    · refine ⟨3 + m', ?_, ?_⟩
      · rw [Function.iterate_add_apply, hx, splitFace_three]; exact splitReg_exc3 hp
      · rw [Function.iterate_add_apply, hx, splitFace_three, Function.iterate_succ_apply', ← he, hx]
        exact sp_faceStep_spoke.symm
    · obtain ⟨hr', he'⟩ := splitFace_step hp hr hx
      refine ⟨m' + 1, ?_, ?_⟩
      · rw [Function.iterate_succ_apply']; exact hr'
      · rw [Function.iterate_succ_apply', he', he, Function.iterate_succ_apply']
lemma splitFace_fwd {d : Option V × Option V} (hd : D.SplitReg j p d) (m : ℕ) :
    (D.SplitReg j p ((D.splitΓ j p hp).faceStep^[m] d) ∧
        ∃ m'', D.splitP2 j ((D.splitΓ j p hp).faceStep^[m] d) = D.Γ.faceStep^[m''] (D.splitP2 j d)) ∨
      (((D.splitΓ j p hp).faceStep^[m] d = (some (D.t j), some D.ω) ∨
          (D.splitΓ j p hp).faceStep^[m] d = (some D.ω, none)) ∧
        ∃ m'', D.Γ.faceStep^[m''] (D.splitP2 j d) = (D.spoke j p, D.t j)) := by
  induction m with
  | zero => exact Or.inl ⟨hd, 0, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨hr, m'', he⟩ | ⟨hx | hx, m'', he⟩
    · by_cases hx : (D.splitΓ j p hp).faceStep^[m] d = (some (D.spoke j p), some (D.t j))
      · right
        rw [hx, splitFace_exc1]
        exact ⟨Or.inl rfl, m'', by rw [← he, hx]; rfl⟩
      · left
        obtain ⟨hr', he'⟩ := splitFace_step hp hr hx
        exact ⟨hr', m'' + 1, by rw [he', he, Function.iterate_succ_apply']⟩
    · right
      rw [hx, splitFace_exc2]
      exact ⟨Or.inr rfl, m'', he⟩
    · left
      rw [hx, splitFace_exc3]
      exact ⟨splitReg_exc3 hp, m'' + 1, by
        rw [Function.iterate_succ_apply', he, sp_faceStep_spoke]; rfl⟩
lemma splitOnFace_fwd {u v : Option V} (hd : D.SplitReg j p (u, v)) {x : Option V}
    (hx : (D.splitΓ j p hp).OnFace u v x) (hxω : x ≠ some D.ω) :
    D.Γ.OnFace (D.splitProj j u) (D.splitProj j v) (D.splitProj j x) := by
  obtain ⟨m, rfl⟩ := hx
  have hP : (D.splitProj j u, D.splitProj j v) = D.splitP2 j (u, v) := rfl
  rcases splitFace_fwd hp hd m with ⟨-, m'', he⟩ | ⟨hx | hx, m'', he⟩
  · refine ⟨m'', ?_⟩
    show (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) m'').1 =
      D.splitProj j ((D.splitΓ j p hp).dartSeq u v m).1
    rw [PGraph.dartSeq_eq_iterate, PGraph.dartSeq_eq_iterate, hP, ← he]
    rfl
  · refine ⟨m'' + 1, ?_⟩
    show (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) (m'' + 1)).1 =
      D.splitProj j ((D.splitΓ j p hp).dartSeq u v m).1
    rw [PGraph.dartSeq_eq_iterate, PGraph.dartSeq_eq_iterate, hP, hx,
      Function.iterate_succ_apply', he, sp_faceStep_spoke]
    rfl
  · exfalso
    apply hxω
    show ((D.splitΓ j p hp).dartSeq u v m).1 = some D.ω
    rw [PGraph.dartSeq_eq_iterate, hx]
lemma splitOnFace_bwd {u v : Option V} (hd : D.SplitReg j p (u, v)) {x : V}
    (hx : D.Γ.OnFace (D.splitProj j u) (D.splitProj j v) x) (hxt : x ≠ D.t j) :
    (D.splitΓ j p hp).OnFace u v (some x) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨m', -, he⟩ := splitFace_bwd hp hd m
  refine ⟨m', ?_⟩
  show ((D.splitΓ j p hp).dartSeq u v m').1 = some x
  rw [PGraph.dartSeq_eq_iterate]
  refine splitProj_eq_some ?_ hxt
  have h1 := congrArg Prod.fst he
  rw [← hm]
  show _ = (D.Γ.dartSeq (D.splitProj j u) (D.splitProj j v) m).1
  rw [PGraph.dartSeq_eq_iterate]
  exact h1
lemma splitReg_t {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) :
    D.SplitReg j p (D.splitT j i, some D.ω) :=
  ⟨splitAdj_symm (splitT_adj i),
    fun e => hi (splitT_inj ((Prod.mk.inj e).1.trans splitT_castSucc.symm)),
    fun e => splitT_ne_ω i (Prod.mk.inj e).1⟩
theorem splitEnd_seg_proj {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) {x : Option V}
    (hx : x ∈ (D.splitEnd j p hp).seg i) : D.splitProj j x ∈ D.seg (splitIdx j i) := by
  obtain ⟨hxω, hxf⟩ := hx
  refine ⟨fun e => hxω (splitProj_eq_ω e), ?_⟩
  have := splitOnFace_fwd hp (splitReg_t (p := p) hi) hxf hxω
  rw [splitT_proj] at this
  exact this
theorem splitEnd_seg_lift {i : Fin (n + 1)} (hi : i ≠ Fin.castSucc j) {x : V}
    (hx : x ∈ D.seg (splitIdx j i)) (hxt : x ≠ D.t j) : some x ∈ (D.splitEnd j p hp).seg i := by
  obtain ⟨hxω, hxf⟩ := hx
  refine ⟨fun e => hxω (Option.some_injective _ e), ?_⟩
  have hf : D.Γ.OnFace (D.splitProj j (D.splitT j i)) (D.splitProj j (some D.ω)) x := by
    rw [splitT_proj]; exact hxf
  exact splitOnFace_bwd hp (splitReg_t hi) hf hxt
lemma splitDart_two : (D.splitΓ j p hp).dartSeq (some (D.t j)) (some D.ω) 2 =
    (none, some (D.spoke j (p + 1))) := by
  rw [PGraph.dartSeq_eq_iterate]
  change (D.splitΓ j p hp).faceStep ((D.splitΓ j p hp).faceStep (some (D.t j), some D.ω)) = _
  rw [splitFace_exc2, splitFace_exc3]
theorem splitEnd_segMid_proj {x : Option V} (hx : x ∈ (D.splitEnd j p hp).seg (Fin.castSucc j)) :
    D.splitProj j x ≠ D.ω ∧ D.Γ.OnFace (D.t j) (D.spoke j (p + 1)) (D.splitProj j x) := by
  obtain ⟨hxω, hxf⟩ := hx
  have hxω' : x ≠ some D.ω := hxω
  have hxf' : (D.splitΓ j p hp).OnFace (some (D.t j)) (some D.ω) x := by
    have := hxf
    rw [splitEnd_t, splitT_castSucc] at this
    exact this
  refine ⟨fun e => hxω' (splitProj_eq_ω e), ?_⟩
  obtain ⟨m, rfl⟩ := hxf'
  rcases m with _ | _ | k
  · exact ⟨0, rfl⟩
  · exact (hxω' rfl).elim
  · have hk : (D.splitΓ j p hp).faceSeq (some (D.t j)) (some D.ω) (k + 2) =
        (D.splitΓ j p hp).faceSeq none (some (D.spoke j (p + 1))) k := by
      show ((D.splitΓ j p hp).dartSeq (some (D.t j)) (some D.ω) (k + 2)).1 =
        ((D.splitΓ j p hp).dartSeq none (some (D.spoke j (p + 1))) k).1
      rw [show k + 2 = 2 + k by omega, PGraph.dartSeq_shift, splitDart_two hp]
    rw [hk] at hxω' ⊢
    exact splitOnFace_fwd hp (splitReg_exc3 hp) ⟨k, rfl⟩ hxω'
theorem splitEnd_segMid_lift {x : V} (hxω : x ≠ D.ω) (hxt : x ≠ D.t j)
    (hx : D.Γ.OnFace (D.t j) (D.spoke j (p + 1)) x) :
    some x ∈ (D.splitEnd j p hp).seg (Fin.castSucc j) := by
  refine ⟨fun e => hxω (Option.some_injective _ e), ?_⟩
  obtain ⟨k, hk⟩ := splitOnFace_bwd hp (splitReg_exc3 hp) hx hxt
  refine ⟨2 + k, ?_⟩
  show ((D.splitΓ j p hp).dartSeq (D.splitT j (Fin.castSucc j)) (some D.ω) (2 + k)).1 = some x
  rw [splitT_castSucc, PGraph.dartSeq_shift, splitDart_two hp]
  exact hk
end faces
section tutte
noncomputable local instance (priority := 2000) : ∀ p, Decidable p := Classical.propDecidable
variable {D j} {p : ℕ} (hp : D.SplitOK j p) {S' : Finset (Option V)}
lemma splitS_mem_image {v : V} (hv : v ≠ D.t j) :
    v ∈ S'.image (D.splitProj j) ↔ some v ∈ S' := by
  constructor
  · intro h
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 h
    rw [← splitProj_eq_some hxv hv]; exact hx
  · intro h; exact Finset.mem_image.2 ⟨some v, h, rfl⟩
lemma splitT_mem_image (hA : some (D.t j) ∈ S') : D.t j ∈ S'.image (D.splitProj j) :=
  Finset.mem_image.2 ⟨_, hA, rfl⟩
lemma split_reach_fwd (hA : some (D.t j) ∈ S') {u w : V}
    (h : D.Γ.ReachIn ↑(D.Γ.verts \ S'.image (D.splitProj j)) u w) :
    (D.splitΓ j p hp).ReachIn ↑((D.splitΓ j p hp).verts \ S') (some u) (some w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨hab, hb, hc⟩ := hbc
    rw [Finset.mem_coe, Finset.mem_sdiff] at hb hc
    have hbt : b ≠ D.t j := fun e => hb.2 (by rw [e]; exact splitT_mem_image hA)
    have hct : c ≠ D.t j := fun e => hc.2 (by rw [e]; exact splitT_mem_image hA)
    refine Relation.ReflTransGen.tail ih ⟨(splitAdj_some_some hbt hct).2 hab, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.2 hb.1, fun h => hb.2 ((splitS_mem_image hbt).2 h)⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.2 hc.1, fun h => hc.2 ((splitS_mem_image hct).2 h)⟩
lemma split_reach_bwd (hA : some (D.t j) ∈ S') (hB : none ∈ S') {u : V} {y : Option V}
    (h : (D.splitΓ j p hp).ReachIn ↑((D.splitΓ j p hp).verts \ S') (some u) y) :
    ∃ w, y = some w ∧ D.Γ.ReachIn ↑(D.Γ.verts \ S'.image (D.splitProj j)) u w := by
  induction h with
  | refl => exact ⟨u, rfl, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨hbc', hb, hc⟩ := hbc
    rw [Finset.mem_coe, Finset.mem_sdiff] at hb hc
    have hwt : w ≠ D.t j := fun e => hb.2 (by rw [e]; exact hA)
    rcases c with _ | c
    · exact absurd hB hc.2
    have hct : c ≠ D.t j := fun e => hc.2 (by rw [e]; exact hA)
    refine ⟨c, rfl, Relation.ReflTransGen.tail hw ⟨(splitAdj_some_some hwt hct).1 hbc', ?_, ?_⟩⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.1 hb.1, fun h => hb.2 ((splitS_mem_image hwt).1 h)⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.some_mem_insertNone.1 hc.1, fun h => hc.2 ((splitS_mem_image hct).1 h)⟩
theorem splitEnd_mem_comp (hA : some (D.t j) ∈ S') (hB : none ∈ S') {u w : V} :
    w ∈ D.Γ.comp (S'.image (D.splitProj j)) u ↔
      some w ∈ (D.splitEnd j p hp).Γ.comp S' (some u) := by
  rw [PGraph.mem_comp, PGraph.mem_comp]
  constructor
  · rintro ⟨hw, hr⟩
    rw [Finset.mem_sdiff] at hw
    have hwt : w ≠ D.t j := fun e => hw.2 (by rw [e]; exact splitT_mem_image hA)
    exact ⟨Finset.mem_sdiff.2 ⟨Finset.some_mem_insertNone.2 hw.1,
      fun h => hw.2 ((splitS_mem_image hwt).2 h)⟩, split_reach_fwd hp hA hr⟩
  · rintro ⟨hw, hr⟩
    obtain ⟨w', e, hr'⟩ := split_reach_bwd hp hA hB hr
    obtain rfl := Option.some_injective _ e
    rw [Finset.mem_sdiff] at hw
    have hwt : w ≠ D.t j := fun e => hw.2 (by rw [e]; exact hA)
    exact ⟨Finset.mem_sdiff.2 ⟨Finset.some_mem_insertNone.1 hw.1,
      fun h => hw.2 ((splitS_mem_image hwt).1 h)⟩, hr'⟩
lemma splitEnd_comp_some (hB : none ∈ S') {u : V} {y : Option V}
    (hy : y ∈ (D.splitEnd j p hp).Γ.comp S' (some u)) : ∃ w, y = some w := by
  rcases y with _ | w
  · exact absurd hB (Finset.mem_sdiff.1 (((D.splitEnd j p hp).Γ.mem_comp).1 hy).1).2
  · exact ⟨w, rfl⟩
theorem splitEnd_att (hA : some (D.t j) ∈ S') (hB : none ∈ S') (u : V) :
    D.Γ.att (S'.image (D.splitProj j)) u =
      ((D.splitEnd j p hp).Γ.att S' (some u)).image (D.splitProj j) := by
  ext q
  constructor
  · intro hq'
    obtain ⟨hq, w, hw, hwq⟩ := (D.Γ.mem_att).1 hq'
    rw [Finset.mem_image]
    have hwc := (splitEnd_mem_comp hp hA hB).1 hw
    have hwS : w ∉ S'.image (D.splitProj j) := (Finset.mem_sdiff.1 ((D.Γ.mem_comp).1 hw).1).2
    have hwt : w ≠ D.t j := fun e => hwS (by rw [e]; exact splitT_mem_image hA)
    by_cases hqt : q = D.t j
    · subst hqt
      by_cases hwω : w = D.ω
      · subst hwω
        exact ⟨some (D.t j), ((D.splitEnd j p hp).Γ.mem_att).2 ⟨hA, some D.ω, hwc,
          (splitAdj_ω_iff (p := p) _).2 (D.t_adj j)⟩, rfl⟩
      · refine ⟨D.splitSide j p w, ((D.splitEnd j p hp).Γ.mem_att).2 ⟨?_, some w, hwc, ?_⟩,
          splitProj_side w⟩
        · unfold splitSide
          split_ifs
          · exact hB
          · exact hA
        · rw [← splitLift_t]
          exact (splitAdj_gen_iff hwω hwt _).2
            ⟨by rw [splitProj_lift]; exact hwq, by rw [splitProj_lift]⟩
    · exact ⟨some q, ((D.splitEnd j p hp).Γ.mem_att).2 ⟨(splitS_mem_image hqt).1 hq, some w, hwc,
        (splitAdj_some_some hwt hqt).2 hwq⟩, rfl⟩
  · intro hq'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq'
    obtain ⟨hxS, y, hy, hyx⟩ := ((D.splitEnd j p hp).Γ.mem_att).1 hx
    obtain ⟨w, rfl⟩ := splitEnd_comp_some hp hB hy
    exact (D.Γ.mem_att).2 ⟨Finset.mem_image.2 ⟨x, hxS, rfl⟩, w, (splitEnd_mem_comp hp hA hB).2 hy,
      splitAdj_proj hyx⟩
lemma split_mem_verts_sdiff (hA : some (D.t j) ∈ S') {u : V}
    (hu : u ∈ D.Γ.verts \ S'.image (D.splitProj j)) :
    some u ∈ (D.splitEnd j p hp).Γ.verts \ S' := by
  rw [Finset.mem_sdiff] at hu ⊢
  have hut : u ≠ D.t j := fun e => hu.2 (by rw [e]; exact splitT_mem_image hA)
  exact ⟨Finset.some_mem_insertNone.2 hu.1, fun h => hu.2 ((splitS_mem_image hut).2 h)⟩
theorem splitEnd_isTutte (hA : some (D.t j) ∈ S') (hB : none ∈ S')
    (h : (D.splitEnd j p hp).Γ.IsTutte S') : D.Γ.IsTutte (S'.image (D.splitProj j)) := by
  intro u hu
  rw [splitEnd_att hp hA hB]
  exact Finset.card_image_le.trans (h _ (split_mem_verts_sdiff hp hA hu))
theorem splitEnd_controls (hA : some (D.t j) ∈ S') (hB : none ∈ S') {X' : Set (Option V)}
    {X : Set V} (hX : ∀ x ∈ X, x ≠ D.t j → some x ∈ X')
    (h : (D.splitEnd j p hp).Γ.Controls S' X') : D.Γ.Controls (S'.image (D.splitProj j)) X := by
  rintro u hu ⟨w, hw, hwX⟩
  rw [splitEnd_att hp hA hB]
  have hwS : w ∉ S'.image (D.splitProj j) := (Finset.mem_sdiff.1 ((D.Γ.mem_comp).1 hw).1).2
  have hwt : w ≠ D.t j := fun e => hwS (by rw [e]; exact splitT_mem_image hA)
  exact Finset.card_image_le.trans (h _ (split_mem_verts_sdiff hp hA hu)
    ⟨some w, (splitEnd_mem_comp hp hA hB).1 hw, hX w hwX hwt⟩)
lemma sp_t_mem_S {W : Type*} {m : ℕ} {E : PDisc W m} {P : Pairing m} (L : E.Linkage P)
    (i : Fin m) : E.t i ∈ L.S :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.2
    ⟨i, Finset.mem_univ _, List.mem_toFinset.2 (List.mem_of_mem_head? (L.isPath i).2.1)⟩)
lemma splitEnd_A_mem_S {P' : Pairing (n + 1)} (L : (D.splitEnd j p hp).Linkage P') :
    some (D.t j) ∈ L.S := by
  have := sp_t_mem_S L (Fin.castSucc j)
  rwa [splitEnd_t, splitT_castSucc] at this
lemma splitEnd_B_mem_S {P' : Pairing (n + 1)} (L : (D.splitEnd j p hp).Linkage P') :
    none ∈ L.S := by
  have := sp_t_mem_S L j.succ
  rwa [splitEnd_t, splitT_succ] at this
end tutte
section paths
variable {D j} {p : ℕ} (hp : D.SplitOK j p)
theorem splitEnd_isPath_proj {l : List (Option V)} (hl : (D.splitEnd j p hp).Γ.IsPath l)
    (hAB : ¬ (some (D.t j) ∈ l ∧ none ∈ l)) : D.Γ.IsPath (l.map (D.splitProj j)) := by
  obtain ⟨hne, hch, hnd, hv⟩ := hl
  refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), ?_, ?_, ?_⟩
  · exact List.isChain_map_of_isChain _ (fun a b h => splitAdj_proj h) hch
  · refine hnd.map_on (fun x hx y hy e => ?_)
    by_cases hxt : D.splitProj j x = D.t j
    · have hyt : D.splitProj j y = D.t j := e.symm.trans hxt
      rcases splitProj_eq_t_iff.1 hxt with rfl | rfl <;>
        rcases splitProj_eq_t_iff.1 hyt with rfl | rfl
      · rfl
      · exact absurd ⟨hy, hx⟩ hAB
      · exact absurd ⟨hx, hy⟩ hAB
      · rfl
    · rw [splitProj_eq_some rfl hxt, splitProj_eq_some e.symm hxt]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have := hv x hx
    rcases x with _ | v
    · exact D.Γ.adj_mem sp_adj_tω
    · exact Finset.some_mem_insertNone.1 this
theorem splitEnd_isPathFT_proj {l : List (Option V)} {x y : Option V}
    (hl : (D.splitEnd j p hp).Γ.IsPathFT l x y) (hAB : ¬ (some (D.t j) ∈ l ∧ none ∈ l)) :
    D.Γ.IsPathFT (l.map (D.splitProj j)) (D.splitProj j x) (D.splitProj j y) :=
  ⟨splitEnd_isPath_proj hp hl.1 hAB, by rw [List.head?_map, hl.2.1]; rfl,
    by rw [List.getLast?_map, hl.2.2]; rfl⟩
theorem splitEnd_isPath_some {l : List V} (hl : D.Γ.IsPath l) (ht : D.t j ∉ l) :
    (D.splitEnd j p hp).Γ.IsPath (l.map some) := by
  obtain ⟨hne, hch, hnd, hv⟩ := hl
  refine ⟨fun h => hne (List.map_eq_nil_iff.1 h), ?_, hnd.map (Option.some_injective _), ?_⟩
  · rw [List.isChain_map]
    refine (List.isChain_isInfix l).imp fun a b h => ?_
    have ha : a ∈ l := h.subset (by simp)
    have hb : b ∈ l := h.subset (by simp)
    exact (splitAdj_some_some (fun e => ht (e ▸ ha)) (fun e => ht (e ▸ hb))).2
      (List.isChain_pair.1 (hch.subseg h))
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact Finset.some_mem_insertNone.2 (hv x hx)
theorem splitEnd_isPathFT_some {l : List V} {x y : V} (hl : D.Γ.IsPathFT l x y)
    (ht : D.t j ∉ l) : (D.splitEnd j p hp).Γ.IsPathFT (l.map some) (some x) (some y) :=
  ⟨splitEnd_isPath_some hp hl.1 ht, by rw [List.head?_map, hl.2.1]; rfl,
    by rw [List.getLast?_map, hl.2.2]; rfl⟩
theorem splitEnd_isPathFT_cons {l : List V} {a y : V} {c : Option V}
    (hl : D.Γ.IsPathFT (D.t j :: l) (D.t j) y) (ha : l.head? = some a)
    (hc : (D.splitEnd j p hp).Γ.adj c (some a)) (hct : D.splitProj j c = D.t j) :
    (D.splitEnd j p hp).Γ.IsPathFT (c :: l.map some) c (some y) := by
  obtain ⟨⟨-, hch, hnd, hv⟩, -, hlast⟩ := hl
  have hlne : l ≠ [] := fun h => by rw [h] at ha; cases ha
  have ht : D.t j ∉ l := (List.nodup_cons.1 hnd).1
  have hl' : D.Γ.IsPath l :=
    ⟨hlne, (List.isChain_cons.1 hch).2, (List.nodup_cons.1 hnd).2,
      fun z hz => hv z (List.mem_cons_of_mem _ hz)⟩
  obtain ⟨hne', hch', hnd', hv'⟩ := splitEnd_isPath_some hp hl' ht
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hlne
  simp only [List.head?_cons, Option.some.injEq] at ha
  subst ha
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, rfl, ?_⟩
  · rw [List.map_cons, List.isChain_cons_cons]
    rw [List.map_cons] at hch'
    exact ⟨hc, hch'⟩
  · refine List.nodup_cons.2 ⟨fun hcm => ?_, hnd'⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hcm
    exact ht (by rw [← hct]; exact hz)
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (D.splitEnd j p hp).Γ.adj_mem hc
    · exact hv' z hz
  · rw [List.getLast?_cons_cons] at hlast
    rw [List.map_cons, List.getLast?_cons_cons, ← List.map_cons, List.getLast?_map, hlast]
    rfl
end paths
end PDisc
end GNW
end

-- === MOD 232: GNW.TorusFiveDiscWSplit ===
section
open Classical
namespace GNW
namespace PDisc
variable {V : Type*} {n : ℕ} (D : PDisc V n) (j : Fin n)
public def splitR (p : ℕ) (R : V → V → Prop) (x y : Option V) : Prop :=
  D.splitAdj j p x y ∧ R (D.splitProj j x) (D.splitProj j y)
variable {D j}
lemma ws_t_of_old (i : Fin n) : ∃ i' : Fin (n + 1), D.splitT j i' = some (D.t i) := by
  by_cases hi : i.val ≤ j.val
  · refine ⟨Fin.castSucc i, ?_⟩
    have hne : Fin.castSucc i ≠ j.succ := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    rw [splitT_of_ne hne]
    congr 2
    apply Fin.ext
    rw [splitIdx_val, if_pos (by simpa using hi)]
    simp
  · refine ⟨i.succ, ?_⟩
    have hne : i.succ ≠ j.succ := fun e => hi (by rw [Fin.succ_inj] at e; rw [e])
    rw [splitT_of_ne hne]
    congr 2
    apply Fin.ext
    rw [splitIdx_val, if_neg (by simp; omega)]
    simp
theorem exists_linkage_split (R : V → V → Prop)
    (hadj : ∀ u v, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ u v w, u ≠ D.t j → R u v → R u w → v = w)
    (hin : ∀ u v w, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w)
    {a b : V} (ha : R (D.t j) a) (hb : R (D.t j) b) (hab : a ≠ b)
    (hj : ∀ w, R (D.t j) w → w = a ∨ w = b) :
    ∃ p, ∃ hp : D.SplitOK j p, ∃ (Q : Pairing (n + 1)) (L : (D.splitEnd j p hp).Linkage Q),
      (∀ i, (∃ w, R (D.t (splitIdx j i)) w) →
        ((L.path i).map (D.splitProj j)).IsChain R ∧ ∃ u, R u (D.t (splitIdx j (Q.π i)))) ∧
      (∀ i, (∃ u, R u (D.t (splitIdx j i))) →
        ((L.path i).map (D.splitProj j)).reverse.IsChain R ∧
          ∃ w, R (D.t (splitIdx j (Q.π i))) w) ∧
      (∀ i, (∀ w, ¬ R (D.t (splitIdx j i)) w) → (∀ u, ¬ R u (D.t (splitIdx j i))) → Q.π i = i) := by
  have hjin : ∀ x, ¬ R x (D.t j) := fun x hx => hend j ⟨x, hx⟩ a ha
  have haω : a ≠ D.ω := fun e => hω _ (e ▸ ha)
  have hbω : b ≠ D.ω := fun e => hω _ (e ▸ hb)
  obtain ⟨p, hp, hAB⟩ := exists_splitOK (hadj _ _ ha) (hadj _ _ hb) haω hbω hab
  have hA1 : ∀ w, R (D.t j) w → D.InA j p w → ∀ w', R (D.t j) w' → D.InA j p w' → w = w' := by
    intro w hw hwA w' hw' hw'A
    rcases hAB with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hw'A hbB.2.2
      · exact absurd hwA hbB.2.2
      · rfl
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hwA haB.2.2
      · exact absurd hw'A haB.2.2
      · rfl
  have hB1 : ∀ w, R (D.t j) w → D.InB j p w → ∀ w', R (D.t j) w' → D.InB j p w' → w = w' := by
    intro w hw hwB w' hw' hw'B
    rcases hAB with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd haA hwB.2.2
      · exact absurd haA hw'B.2.2
      · rfl
    · rcases hj w hw with rfl | rfl <;> rcases hj w' hw' with rfl | rfl
      · rfl
      · exact absurd hbA hw'B.2.2
      · exact absurd hbA hwB.2.2
      · rfl
  set R' := D.splitR j p R with hR'
  have hsome : ∀ {y : Option V}, D.splitProj j y ≠ D.t j → y = some (D.splitProj j y) :=
    fun h => splitProj_eq_some rfl h
  have hR'adj : ∀ {x y}, R' x y → (D.splitEnd j p hp).Γ.adj x y := fun h => h.1
  have hR'ω : ∀ x, ¬ R' x (D.splitEnd j p hp).ω := fun x h => hω _ h.2
  have hR'out : ∀ {x y z}, R' x y → R' x z → y = z := by
    intro x y z hy hz
    have hy' : D.splitProj j y ≠ D.t j := fun e => hjin _ (e ▸ hy.2)
    have hz' : D.splitProj j z ≠ D.t j := fun e => hjin _ (e ▸ hz.2)
    rw [hsome hy', hsome hz']
    by_cases hx : D.splitProj j x = D.t j
    · rcases splitProj_eq_t_iff.1 hx with rfl | rfl
      ·
        have h1 := (splitAdj_B_iff _).1 (show D.splitAdj j p none (some (D.splitProj j y)) from
          hsome hy' ▸ hy.1)
        have h2 := (splitAdj_B_iff _).1 (show D.splitAdj j p none (some (D.splitProj j z)) from
          hsome hz' ▸ hz.1)
        have hyω : D.splitProj j y ≠ D.ω := fun e => hω _ (e ▸ hy.2)
        have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hz.2)
        rw [hB1 _ hy.2 (h1.resolve_left hyω) _ hz.2 (h2.resolve_left hzω)]
      · have h1 := (splitAdj_A_iff hp _).1 (show D.splitAdj j p (some (D.t j))
          (some (D.splitProj j y)) from hsome hy' ▸ hy.1)
        have h2 := (splitAdj_A_iff hp _).1 (show D.splitAdj j p (some (D.t j))
          (some (D.splitProj j z)) from hsome hz' ▸ hz.1)
        have hyω : D.splitProj j y ≠ D.ω := fun e => hω _ (e ▸ hy.2)
        have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hz.2)
        rw [hA1 _ hy.2 (h1.resolve_left hyω) _ hz.2 (h2.resolve_left hzω)]
    · rw [hout _ _ _ hx hy.2 hz.2]
  have hR'in : ∀ {x y z}, R' x z → R' y z → x = y := by
    intro x y z hx hy
    have hz' : D.splitProj j z ≠ D.t j := fun e => hjin _ (e ▸ hx.2)
    have hzω : D.splitProj j z ≠ D.ω := fun e => hω _ (e ▸ hx.2)
    have hxy := hin _ _ _ hx.2 hy.2
    by_cases hxt : D.splitProj j x = D.t j
    · have hyt : D.splitProj j y = D.t j := hxy ▸ hxt
      have hzs := hsome hz'
      have cls : ∀ {w : Option V}, D.splitProj j w = D.t j → D.splitAdj j p w z →
          (w = none ∧ D.InB j p (D.splitProj j z)) ∨
            (w = some (D.t j) ∧ D.InA j p (D.splitProj j z)) := by
        intro w hw hwz
        rcases splitProj_eq_t_iff.1 hw with rfl | rfl
        · exact Or.inl ⟨rfl, ((splitAdj_B_iff _).1 (hzs ▸ hwz)).resolve_left hzω⟩
        · exact Or.inr ⟨rfl, ((splitAdj_A_iff hp _).1 (hzs ▸ hwz)).resolve_left hzω⟩
      rcases cls hxt hx.1 with ⟨rfl, hB⟩ | ⟨rfl, hA⟩ <;>
        rcases cls hyt hy.1 with ⟨rfl, hB'⟩ | ⟨rfl, hA'⟩
      · rfl
      · exact absurd hA' hB.2.2
      · exact absurd hA hB'.2.2
      · rfl
    · have hyt : D.splitProj j y ≠ D.t j := hxy ▸ hxt
      rw [hsome hxt, hsome hyt, hxy]
  have hR'bal : ∀ v', (∀ i, (D.splitEnd j p hp).t i ≠ v') →
      ((∃ u', R' u' v') ↔ ∃ w', R' v' w') := by
    intro v' hv'
    cases v' with
    | none => exact absurd splitT_succ (hv' j.succ)
    | some v =>
      have hvt : ∀ i, D.t i ≠ v := by
        intro i e
        obtain ⟨i', hi'⟩ := ws_t_of_old (D := D) (j := j) i
        exact hv' i' (by rw [splitEnd_t, hi', e])
      have hvj : v ≠ D.t j := fun e => hvt j e.symm
      by_cases hvω : v = D.ω
      · subst hvω
        constructor
        · rintro ⟨u', hu'⟩
          exact absurd hu'.2 (hω _)
        · rintro ⟨w', hw'⟩
          obtain ⟨u, hu⟩ := (hbal _ hvt).2 ⟨_, hw'.2⟩
          exact absurd hu (hω _)
      · have hlift : ∀ z, D.Γ.adj v z → D.splitAdj j p (some v) (D.splitLift j p v z) := by
          intro z hz
          refine (splitAdj_gen_iff hvω hvj _).2 ⟨by rw [splitProj_lift]; exact hz, ?_⟩
          rw [splitProj_lift]
        constructor
        · rintro ⟨u', hu'⟩
          obtain ⟨w, hw⟩ := (hbal _ hvt).1 ⟨_, hu'.2⟩
          exact ⟨D.splitLift j p v w, hlift w (hadj _ _ hw), by rw [splitProj_lift]; exact hw⟩
        · rintro ⟨w', hw'⟩
          obtain ⟨u, hu⟩ := (hbal _ hvt).2 ⟨_, hw'.2⟩
          exact ⟨D.splitLift j p v u, splitAdj_symm (hlift u (D.Γ.adj_symm (hadj _ _ hu))),
            by rw [splitProj_lift]; exact hu⟩
  have hR'end : ∀ i, (∃ u', R' u' ((D.splitEnd j p hp).t i)) →
      ∀ w', ¬ R' ((D.splitEnd j p hp).t i) w' := by
    intro i ⟨u', hu'⟩ w' hw'
    rw [splitEnd_t] at hu' hw'
    have h1 := hu'.2
    have h2 := hw'.2
    rw [splitT_proj] at h1 h2
    exact hend _ ⟨_, h1⟩ _ h2
  obtain ⟨Q, L, h1, h2, h3⟩ := exists_linkage_of_digraph (D.splitEnd j p hp) R' hR'adj hR'ω
    hR'out hR'in hR'bal hR'end
  have hto : ∀ i, (∃ w, R (D.t (splitIdx j i)) w) → ∃ w', R' (D.splitT j i) w' := by
    intro i ⟨w, hw⟩
    by_cases hij : splitIdx j i = j
    ·
      have hi : i = Fin.castSucc j ∨ i = j.succ := by
        have := congrArg Fin.val hij
        rw [splitIdx_val] at this
        split_ifs at this with hle
        · left; exact Fin.ext (by simpa using this)
        · right; exact Fin.ext (by simp; omega)
      rcases hi with rfl | rfl
      · rw [splitT_castSucc]
        rcases hAB with ⟨haA, -⟩ | ⟨hbA, -⟩
        · exact ⟨some a, (splitAdj_A_iff hp _).2 (Or.inr haA), ha⟩
        · exact ⟨some b, (splitAdj_A_iff hp _).2 (Or.inr hbA), hb⟩
      · rw [splitT_succ]
        rcases hAB with ⟨-, hbB⟩ | ⟨-, haB⟩
        · exact ⟨some b, (splitAdj_B_iff _).2 (Or.inr hbB), hb⟩
        · exact ⟨some a, (splitAdj_B_iff _).2 (Or.inr haB), ha⟩
    · have hne : i ≠ j.succ := fun e => hij (by rw [e, splitIdx_succ])
      rw [splitT_of_ne hne]
      have hwω : w ≠ D.ω := fun e => hω _ (e ▸ hw)
      have hti : D.t (splitIdx j i) ≠ D.t j := fun e => hij (D.t_inj e)
      have hti' : D.t (splitIdx j i) ≠ D.ω := sp_tk_ne_ω _
      exact ⟨D.splitLift j p (D.t (splitIdx j i)) w, (splitAdj_gen_iff hti' hti _).2
        ⟨by rw [splitProj_lift]; exact hadj _ _ hw, by rw [splitProj_lift]⟩,
        by rw [splitProj_lift]; exact hw⟩
  have hti_in : ∀ i, (∃ u, R u (D.t (splitIdx j i))) → ∃ u', R' u' (D.splitT j i) := by
    intro i ⟨u, hu⟩
    have hij : splitIdx j i ≠ j := fun e => hjin u (e ▸ hu)
    have hne : i ≠ j.succ := fun e => hij (by rw [e, splitIdx_succ])
    rw [splitT_of_ne hne]
    have hti : D.t (splitIdx j i) ≠ D.t j := fun e => hij (D.t_inj e)
    have hti' : D.t (splitIdx j i) ≠ D.ω := sp_tk_ne_ω _
    exact ⟨D.splitLift j p (D.t (splitIdx j i)) u, splitAdj_symm ((splitAdj_gen_iff hti' hti _).2
      ⟨by rw [splitProj_lift]; exact D.Γ.adj_symm (hadj _ _ hu), by rw [splitProj_lift]⟩),
      by rw [splitProj_lift]; exact hu⟩
  have hchain : ∀ l : List (Option V), l.IsChain R' → (l.map (D.splitProj j)).IsChain R := by
    intro l hl
    rw [List.isChain_map]
    exact hl.imp fun _ _ h => h.2
  refine ⟨p, hp, Q, L, fun i hi => ?_, fun i hi => ?_, fun i hno hni => ?_⟩
  · obtain ⟨hc, u', hu'⟩ := h1 i (hto i hi)
    refine ⟨hchain _ hc, D.splitProj j u', ?_⟩
    have := hu'.2
    rwa [splitEnd_t, splitT_proj] at this
  · obtain ⟨hc, w', hw'⟩ := h2 i (hti_in i hi)
    refine ⟨?_, D.splitProj j w', ?_⟩
    · rw [← List.map_reverse]; exact hchain _ hc
    · have := hw'.2
      rwa [splitEnd_t, splitT_proj] at this
  · refine h3 i (fun w' hw' => ?_) (fun u' hu' => ?_)
    · have := hw'.2
      rw [splitEnd_t, splitT_proj] at this
      exact hno _ this
    · have := hu'.2
      rw [splitEnd_t, splitT_proj] at this
      exact hni _ this
end PDisc
end GNW
end

-- === MOD 233: GNW.TorusFiveDiscWPair ===
section
namespace GNW.FiveW
lemma ws_rev {n : ℕ} (Q : Pairing n) (hnc : Q.NonCrossing) {i i' : Fin n} (hii : i < i')
    (h1 : i' < Q.π i) : Q.π i' < Q.π i := by
  rcases lt_trichotomy (Q.π i') (Q.π i) with h | h | h
  · exact h
  · exfalso
    have := congrArg Q.π h
    rw [Q.invol, Q.invol] at this
    exact absurd this (ne_of_gt hii)
  · exact absurd h (fun h' => hnc i i' hii h1 h')
lemma ws_dec_eq (f : ℕ → ℕ) (l w h : ℕ)
    (hdec : ∀ i i', l ≤ i → i < i' → i' < l + h → f i' < f i)
    (hrange : ∀ i, l ≤ i → i < l + h → w ≤ f i ∧ f i < w + h) :
    ∀ i, l ≤ i → i < l + h → f i = l + w + h - 1 - i := by
  have hup : ∀ d, d < h → f (l + d) + d ≤ w + h - 1 := by
    intro d hd
    induction d with
    | zero => have := (hrange l le_rfl (by omega)).2; simp only [Nat.add_zero]; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hdec (l + d) (l + (d + 1)) (by omega) (by omega) (by omega)
      omega
  have hlo : ∀ d, d < h → w + d ≤ f (l + h - 1 - d) := by
    intro d hd
    induction d with
    | zero => have := (hrange (l + h - 1 - 0) (by omega) (by omega)).1; omega
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hdec (l + h - 1 - (d + 1)) (l + h - 1 - d) (by omega) (by omega) (by omega)
      omega
  intro i hi1 hi2
  have a := hup (i - l) (by omega)
  have b := hlo (l + h - 1 - i) (by omega)
  rw [show l + (i - l) = i by omega] at a
  rw [show l + h - 1 - (l + h - 1 - i) = i by omega] at b
  omega
public def _milestoneProp_8 : Prop := ∀ {n : ℕ} (Q : Pairing n) (hnc : Q.NonCrossing) (l w h : ℕ) (hlw : l + h ≤ w)
    (hlo : ∀ i : Fin n, l ≤ i.val → i.val < l + h → w ≤ (Q.π i).val ∧ (Q.π i).val < w + h)
    (hhi : ∀ i : Fin n, w ≤ i.val → i.val < w + h → l ≤ (Q.π i).val ∧ (Q.π i).val < l + h), ∀ i : Fin n, ((l ≤ i.val ∧ i.val < l + h) ∨ (w ≤ i.val ∧ i.val < w + h)) →
      (Q.π i).val = l + w + h - 1 - i.val
theorem ws_pair_gen {N : ℕ} (Q : Pairing N) (hnc : Q.NonCrossing) (h : ℕ) (σ τ : ℕ → ℕ)
    (hσ : ∀ k k', k < k' → k' < h → σ k < σ k') (hτ : ∀ k k', k < k' → k' < h → τ k < τ k')
    (hστ : ∀ k k', k < h → k' < h → σ k < τ k') (hσN : ∀ k, k < h → σ k < N)
    (hmap : ∀ k (hk : k < h), ∃ k', k' < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ k') :
    ∀ k (hk : k < h), (Q.π ⟨σ k, hσN k hk⟩).val = τ (h - 1 - k) := by
  choose! g hg using hmap
  have hτr : ∀ k k', k < h → k' < h → τ k < τ k' → k < k' := by
    intro k k' hk hk' hlt
    by_contra hc
    rcases Nat.lt_or_ge k' k with h1 | h1
    · exact absurd (hτ k' k h1 hk) (by omega)
    · have : k = k' := by omega
      subst this; omega
  have hdec : ∀ i i', 0 ≤ i → i < i' → i' < 0 + h → g i' < g i := by
    intro i i' _ hii hi'
    have hi : i < h := by omega
    have h1 := (hg i hi).2
    have h2 := (hg i' (by omega)).2
    have hrev := ws_rev Q hnc (i := ⟨σ i, hσN i hi⟩) (i' := ⟨σ i', hσN i' (by omega)⟩)
      (by simp [Fin.lt_def]; exact hσ i i' hii (by omega))
      (by simp [Fin.lt_def]; rw [h1]; exact hστ i' (g i) (by omega) (hg i hi).1)
    simp only [Fin.lt_def] at hrev
    rw [h1, h2] at hrev
    exact hτr _ _ (hg i' (by omega)).1 (hg i hi).1 hrev
  have key := ws_dec_eq g 0 0 h hdec (fun i _ hi => ⟨Nat.zero_le _, by simpa using (hg i (by omega)).1⟩)
  intro k hk
  rw [(hg k hk).2, key k (Nat.zero_le _) (by omega)]
  congr 1
  omega
end GNW.FiveW
end

-- === MOD 234: GNW.DiscLinkNonCross ===
section
namespace GNW
namespace PDisc
variable {V : Type*} {n : ℕ} {D : PDisc V n}
theorem Linkage.nonCrossing {P : Pairing n} (L : D.Linkage P) : P.NonCrossing := by
  intro i j hij hjπ hπ
  exact D.crossing hij hjπ hπ (L.isPath i) (L.isPath j) (L.avoid i) (L.avoid j)
    (L.disj i j (ne_of_gt hij) (ne_of_lt hjπ))
end PDisc
end GNW
end

-- === MOD 235: GNW.TorusFiveDiscWMain ===
section
open Classical
namespace GNW.FiveW
open PDisc FiveFlip
variable {V : Type*}
theorem flip_core {n : ℕ} (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hendE : ∀ i, (∃ x, E x (D.t i)) → ∀ w, ¬ E (D.t i) w)
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    {i₀ j : Fin n} (hu0 : u 0 = D.t i₀) (hut : u t = D.t j)
    (hy : ∀ x, ¬ E x (u t)) :
    ∃ p, ∃ hp : D.SplitOK j p, ∃ (Q : Pairing (n + 1)) (L : (D.splitEnd j p hp).Linkage Q),
      (∀ i, (∃ w, flipR E u v t (D.t (splitIdx j i)) w) →
        ((L.path i).map (D.splitProj j)).IsChain (flipR E u v t) ∧
          ∃ a, flipR E u v t a (D.t (splitIdx j (Q.π i)))) ∧
      (∀ i, (∃ a, flipR E u v t a (D.t (splitIdx j i))) →
        ((L.path i).map (D.splitProj j)).reverse.IsChain (flipR E u v t) ∧
          ∃ w, flipR E u v t (D.t (splitIdx j (Q.π i))) w) ∧
      (∀ i, (∀ w, ¬ flipR E u v t (D.t (splitIdx j i)) w) →
        (∀ a, ¬ flipR E u v t a (D.t (splitIdx j i))) → Q.π i = i) := by
  obtain ⟨-, h1, h2, hne, hj⟩ := flip_ut houtE hinE hE hu ht hy
  rw [hut] at h1 h2 hj
  refine PDisc.exists_linkage_split (R := flipR E u v t) ?_ ?_ ?_ ?_ ?_ ?_ h1 h2 hne hj
  · rintro a b (⟨hab, -⟩ | ⟨k, hk, rfl, rfl, hne'⟩)
    · exact hadjE _ _ hab
    · exact hins k hk hne'
  · rintro a (⟨hab, -⟩ | ⟨k, hk, -, he, -⟩)
    · exact hωE _ hab
    · exact hωE _ (he ▸ hE k hk.le)
  · intro a b c ha hb hc
    rcases flip_out_unique houtE hE hu hb hc with h | ⟨h, -⟩
    · exact h
    · exact absurd (h.trans hut) ha
  · intro a b c ha hb
    exact flip_in_unique houtE hinE hE hu ha hb
  · intro a ha
    exact flip_bal houtE hinE hE hu ht (fun e => ha i₀ (by rw [← hu0, e]))
      (fun e => ha j (by rw [← hut, e])) (hbalE a ha)
  · intro i hi w
    exact flip_end houtE hinE hE hu ht (hendE i) hi w
lemma wm_idx {n : ℕ} (j : Fin n) (i : Fin (n + 1)) :
    (splitIdx j i).val = if i.val ≤ j.val then i.val else i.val - 1 := splitIdx_val (j := j) i
lemma wm_leaves {N : ℕ} (Q : Pairing N) (a b c : Fin N)
    (h : ∀ i, i ≠ a → i ≠ b → i ≠ c → Q.π i ≠ i ∧ (Q.π i).val ≠ (i.val + 1) % N) :
    Q.leaves.card ≤ 3 := by
  have hsub : Q.leaves ⊆ {a, b, c} := by
    intro i hi
    simp only [Pairing.leaves, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := h i hc.1 hc.2.1 hc.2.2
    rcases hi with hi | hi
    · exact h1 hi
    · exact h2 hi
  exact (Finset.card_le_card hsub).trans Finset.card_le_three
theorem flip_witness_pos {n h e1 e2 a b : ℕ} (hab : a < b) (hbh : b < h) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (hn : n = 2 * h + e1 + e2) (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hsrc : ∀ i : Fin n, e1 ≤ i.val → i.val < e1 + h →
      (∃ w, E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    (hsnk : ∀ i : Fin n, e1 + h + e2 ≤ i.val →
      (∃ x, E x (D.t i)) ∧ ∀ w, ¬ E (D.t i) w)
    (hskip : ∀ i : Fin n, (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)) →
      (∀ w, ¬ E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    (hu0 : u 0 = D.t ⟨e1 + a, by omega⟩) (hut : u t = D.t ⟨e1 + b, by omega⟩) :
    ∃ p, ∃ hp : D.SplitOK ⟨e1 + b, by omega⟩ p, ∃ (Q : Pairing (n + 1))
      (L : (D.splitEnd ⟨e1 + b, by omega⟩ p hp).Linkage Q),
      (∀ k (hk : k < h), (Q.π ⟨if k < a then e1 + k else e1 + k + 1,
          by split_ifs <;> omega⟩).val = e1 + h + e2 + 1 + (h - 1 - k)) ∧
      (∀ i : Fin (n + 1), (i.val < e1 ∨ i.val = e1 + a ∨
          (e1 + h + 1 ≤ i.val ∧ i.val < e1 + h + 1 + e2)) → Q.π i = i) ∧
      Q.NonCrossing ∧ Q.leaves.card ≤ 3 ∧
      (∀ k (hk : k < h), ((L.path ⟨if k < a then e1 + k else e1 + k + 1,
          by split_ifs <;> omega⟩).map (D.splitProj ⟨e1 + b, by omega⟩)).IsChain
          (flipR E u v t)) ∧
      (∀ k (hk : k < h), ((L.path ⟨e1 + h + e2 + 1 + k, by omega⟩).map
          (D.splitProj ⟨e1 + b, by omega⟩)).reverse.IsChain (flipR E u v t)) := by
  subst hn
  set j : Fin (2 * h + e1 + e2) := ⟨e1 + b, by omega⟩ with hjdef
  set R := flipR E u v t with hR
  have hendE : ∀ i, (∃ x, E x (D.t i)) → ∀ w, ¬ E (D.t i) w := by
    intro i ⟨x, hx⟩ w hw
    by_cases h1 : i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)
    · exact (hskip i h1).2 x hx
    by_cases h2 : e1 ≤ i.val ∧ i.val < e1 + h
    · exact (hsrc i h2.1 h2.2).2 x hx
    · exact (hsnk i (by omega)).2 w hw
  have hy : ∀ x, ¬ E x (u t) := fun x hx =>
    (hsrc j (by simp [hjdef]) (by simp [hjdef]; omega)).2 x (hut ▸ hx)
  obtain ⟨p, hp, Q, L, h1, h2, h3⟩ :=
    flip_core D E hadjE hωE houtE hinE hbalE hendE ht hE hu hins hu0 hut hy
  have hRout_E : ∀ a w, R a w → ∃ w', E a w' := fun a w h =>
    ((flip_out_iff hE hu ht a).1 ⟨w, h⟩).1
  have hRin_E : ∀ a c, R a c → ∃ x, E x c := fun a c h =>
    ((flip_in_iff houtE hinE hE hu c).1 ⟨a, h⟩).1
  have hnone : ∀ k : Fin (2 * h + e1 + e2),
      (k.val < e1 ∨ k.val = e1 + a ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)) →
      (∀ w, ¬ R (D.t k) w) ∧ ∀ a, ¬ R a (D.t k) := by
    intro k hk
    by_cases hkx : k.val = e1 + a
    · have hk1 : k = ⟨e1 + a, by omega⟩ := Fin.ext hkx
      rw [hk1, ← hu0]
      exact flip_u0 houtE hinE hE hu ht (fun x hx =>
        (hsrc ⟨e1 + a, by omega⟩ (by simp) (by simp; omega)).2 x (hu0 ▸ hx))
    · have hsk : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) := by omega
      exact ⟨fun w hw => by
        obtain ⟨w', hw'⟩ := hRout_E _ _ hw
        exact (hskip k hsk).1 w' hw', fun a ha => by
        obtain ⟨x, hx⟩ := hRin_E _ _ ha
        exact (hskip k hsk).2 x hx⟩
  have hsrcR : ∀ k : Fin (2 * h + e1 + e2), e1 ≤ k.val → k.val < e1 + h → k.val ≠ e1 + a →
      ∃ w, R (D.t k) w := by
    intro k hk1 hk2 hka
    by_cases hkh : k.val = e1 + b
    · have hkj : k = j := Fin.ext hkh
      rw [hkj, ← hut]
      exact ⟨_, (flip_ut houtE hinE hE hu ht hy).2.1⟩
    · refine (flip_out_iff hE hu ht _).2 ⟨(hsrc k hk1 hk2).1, fun e => ?_, ?_⟩
      · have := congrArg Fin.val (D.t_inj (e.trans hu0))
        simp at this; omega
      · rintro ⟨i, hi, he, hl⟩
        have hE' := hE i (by omega)
        rw [← hl, ← he] at hE'
        exact (hsrc k hk1 hk2).2 (u i) hE'
  have hsnkR : ∀ k : Fin (2 * h + e1 + e2), e1 + h + e2 ≤ k.val → ∃ a, R a (D.t k) := by
    intro k hk
    refine (flip_in_iff houtE hinE hE hu _).2 ⟨(hsnk k hk).1, ?_⟩
    rintro ⟨i, hi, he, hl⟩
    exact (hsnk k hk).2 (v (i + 1)) (by rw [he, ← hl]; exact hE (i + 1) (by omega))
  have hRin_k : ∀ k : Fin (2 * h + e1 + e2), (∃ a, R a (D.t k)) → e1 + h + e2 ≤ k.val := by
    intro k ⟨a, ha⟩
    obtain ⟨x, hx⟩ := hRin_E _ _ ha
    by_contra hc
    by_cases h1 : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)
    · exact (hskip k h1).2 x hx
    · exact (hsrc k (by omega) (by omega)).2 x hx
  have hidx : ∀ i : Fin (2 * h + e1 + e2 + 1),
      (splitIdx j i).val = if i.val ≤ e1 + b then i.val else i.val - 1 := fun i => wm_idx j i
  set σ : ℕ → ℕ := fun k => if k < a then e1 + k else e1 + k + 1 with hσdef
  set τ : ℕ → ℕ := fun k => e1 + h + e2 + 1 + k with hτdef
  have hσN : ∀ k, k < h → σ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hσdef]; split_ifs <;> omega
  have hτN : ∀ k, k < h → τ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hτdef]; omega
  have hσold : ∀ k (hk : k < h), e1 ≤ (splitIdx j ⟨σ k, hσN k hk⟩).val ∧
      (splitIdx j ⟨σ k, hσN k hk⟩).val < e1 + h ∧ (splitIdx j ⟨σ k, hσN k hk⟩).val ≠ e1 + a := by
    intro k hk
    rw [hidx]
    simp only [hσdef]
    split_ifs <;> omega
  have hτold : ∀ k (hk : k < h), e1 + h + e2 ≤ (splitIdx j ⟨τ k, hτN k hk⟩).val := by
    intro k hk
    rw [hidx]
    simp only [hτdef]
    split_ifs <;> omega
  have hmap : ∀ k (hk : k < h), ∃ k', k' < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ k' := by
    intro k hk
    obtain ⟨o1, o2, o3⟩ := hσold k hk
    obtain ⟨-, a', ha'⟩ := h1 _ (hsrcR _ o1 o2 o3)
    have h4 := hRin_k _ ⟨a', ha'⟩
    have h5 := hidx (Q.π ⟨σ k, hσN k hk⟩)
    have := (Q.π ⟨σ k, hσN k hk⟩).isLt
    refine ⟨(Q.π ⟨σ k, hσN k hk⟩).val - (e1 + h + e2 + 1), ?_, ?_⟩
    · split_ifs at h5 <;> omega
    · simp only [hτdef]; split_ifs at h5 <;> omega
  have hnc := L.nonCrossing
  have hpair := ws_pair_gen Q hnc h σ τ
    (fun k k' hkk hk' => by simp only [hσdef]; split_ifs <;> omega)
    (fun k k' hkk hk' => by simp only [hτdef]; omega)
    (fun k k' hk hk' => by simp only [hσdef, hτdef]; split_ifs <;> omega) hσN hmap
  have hfix : ∀ i : Fin (2 * h + e1 + e2 + 1), (i.val < e1 ∨ i.val = e1 + a ∨
      (e1 + h + 1 ≤ i.val ∧ i.val < e1 + h + 1 + e2)) → Q.π i = i := by
    intro i hi
    have hk := hidx i
    have hk3 : (splitIdx j i).val < e1 ∨ (splitIdx j i).val = e1 + a ∨
        (e1 + h ≤ (splitIdx j i).val ∧ (splitIdx j i).val < e1 + h + e2) := by
      split_ifs at hk <;> omega
    exact h3 i (hnone _ hk3).1 (hnone _ hk3).2
  have hsink : ∀ k (hk : k < h), (Q.π ⟨τ k, hτN k hk⟩).val = σ (h - 1 - k) := by
    intro k hk
    have e := hpair (h - 1 - k) (by omega)
    rw [show h - 1 - (h - 1 - k) = k by omega] at e
    have e2' : Q.π ⟨σ (h - 1 - k), hσN _ (by omega)⟩ = ⟨τ k, hτN k hk⟩ := Fin.ext e
    rw [← e2', Q.invol]
  refine ⟨p, hp, Q, L, fun k hk => hpair k hk, hfix, hnc, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · refine wm_leaves Q ⟨if e1 = 1 then 0 else 2 * h + e1 + e2, by split_ifs <;> omega⟩
      ⟨e1 + a, by omega⟩ ⟨if e2 = 1 then e1 + h + 1 else e1 + h, by split_ifs <;> omega⟩
      fun i hc1 hc2 hc3 => ?_
    have hc1' : i.val ≠ (if e1 = 1 then 0 else 2 * h + e1 + e2) := fun e => hc1 (Fin.ext e)
    have hc2' : i.val ≠ e1 + a := fun e => hc2 (Fin.ext e)
    have hc3' : i.val ≠ (if e2 = 1 then e1 + h + 1 else e1 + h) := fun e => hc3 (Fin.ext e)
    have hiN := i.isLt
    by_cases hlo : i.val ≤ e1 + h
    ·
      have he1i : e1 ≤ i.val := by split_ifs at hc1' <;> omega
      set k := if i.val < e1 + a then i.val - e1 else i.val - e1 - 1 with hkdef
      have hk : k < h := by simp only [hkdef]; split_ifs <;> split_ifs at hc3' <;> omega
      have hσk : σ k = i.val := by simp only [hσdef, hkdef]; split_ifs <;> omega
      have e := hpair k hk
      simp only [hτdef] at e
      have hi' : i = ⟨σ k, hσN k hk⟩ := Fin.ext hσk.symm
      rw [← hi'] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'; omega
      · rw [e] at h'
        rw [Nat.mod_eq_of_lt (by omega)] at h'
        simp only [hkdef] at h'
        split_ifs at h' <;> split_ifs at hc3' <;> omega
    ·
      have hsk : e1 + h + e2 + 1 ≤ i.val := by split_ifs at hc3' <;> omega
      set k := i.val - (e1 + h + e2 + 1) with hkdef
      have hk : k < h := by omega
      have hi' : i = ⟨τ k, hτN k hk⟩ := Fin.ext (by simp only [hτdef, hkdef]; omega)
      have e := hsink k hk
      rw [← hi'] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'
        simp only [hσdef] at e; split_ifs at e <;> omega
      · rw [e] at h'
        by_cases hl : i.val + 1 < 2 * h + e1 + e2 + 1
        · rw [Nat.mod_eq_of_lt hl] at h'
          simp only [hσdef] at h'; split_ifs at h' <;> omega
        · have : i.val + 1 = 2 * h + e1 + e2 + 1 := by omega
          rw [this, Nat.mod_self] at h'
          simp only [hσdef] at h'
          split_ifs at h' with hh1 <;> split_ifs at hc1' <;> omega
  · obtain ⟨o1, o2, o3⟩ := hσold k hk
    exact (h1 _ (hsrcR _ o1 o2 o3)).1
  · exact (h2 _ (hsnkR _ (hτold k hk))).1
theorem flip_witness_neg {n h e1 e2 a b : ℕ} (hab : a < b) (hbh : b < h) (he1 : e1 ≤ 1)
    (he2 : e2 ≤ 1) (hn : n = 2 * h + e1 + e2) (D : PDisc V n) (E : V → V → Prop)
    (hadjE : ∀ a b, E a b → D.Γ.adj a b) (hωE : ∀ a, ¬ E a D.ω)
    (houtE : ∀ a b c, E a b → E a c → b = c) (hinE : ∀ a b c, E a c → E b c → a = b)
    (hbalE : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E x a) ↔ ∃ w, E a w))
    (hsrc : ∀ i : Fin n, e1 ≤ i.val → i.val < e1 + h →
      (∃ w, E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    (hsnk : ∀ i : Fin n, e1 + h + e2 ≤ i.val →
      (∃ x, E x (D.t i)) ∧ ∀ w, ¬ E (D.t i) w)
    (hskip : ∀ i : Fin n, (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)) →
      (∀ w, ¬ E (D.t i) w) ∧ ∀ x, ¬ E x (D.t i))
    {u v : ℕ → V} {t : ℕ} (ht : 1 ≤ t) (hE : ∀ j ≤ t, E (u j) (v j))
    (hu : ∀ i ≤ t, ∀ j ≤ t, u i = u j → i = j)
    (hins : ∀ j < t, u (j + 1) ≠ v j → D.Γ.adj (u (j + 1)) (v j))
    (hv0 : v 0 = D.t ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)
    (hvt : v t = D.t ⟨e1 + h + e2 + (h - 1 - b), by omega⟩) :
    ∃ p, ∃ hp : D.SplitOK ⟨e1 + h + e2 + (h - 1 - a), by omega⟩ p, ∃ (Q : Pairing (n + 1))
      (L : (D.splitEnd ⟨e1 + h + e2 + (h - 1 - a), by omega⟩ p hp).Linkage Q),
      (∀ k (hk : k < h), (Q.π ⟨e1 + k, by omega⟩).val =
        if h - 1 - k < h - 1 - b then e1 + h + e2 + (h - 1 - k)
        else e1 + h + e2 + (h - 1 - k) + 1) ∧
      (∀ i : Fin (n + 1), (i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2) ∨
          i.val = e1 + h + e2 + (h - 1 - b)) → Q.π i = i) ∧
      Q.NonCrossing ∧ Q.leaves.card ≤ 3 ∧
      (∀ m (hm : m < h), ((L.path ⟨if m < h - 1 - b then e1 + h + e2 + m
          else e1 + h + e2 + m + 1, by split_ifs <;> omega⟩).map
          (D.splitProj ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)).IsChain
          (flipR (fun a b => E b a) (fun j => v (t - j)) (fun j => u (t - j)) t)) ∧
      (∀ k (hk : k < h), ((L.path ⟨e1 + k, by omega⟩).map
          (D.splitProj ⟨e1 + h + e2 + (h - 1 - a), by omega⟩)).reverse.IsChain
          (flipR (fun a b => E b a) (fun j => v (t - j)) (fun j => u (t - j)) t)) := by
  subst hn
  set w₀ := e1 + h + e2 with hw₀
  set j : Fin (2 * h + e1 + e2) := ⟨w₀ + (h - 1 - a), by omega⟩ with hjdef
  set py := w₀ + (h - 1 - b) with hpy
  set E' : V → V → Prop := fun a b => E b a with hE'def
  set u' : ℕ → V := fun j => v (t - j) with hu'def
  set v' : ℕ → V := fun j => u (t - j) with hv'def
  set R := flipR E' u' v' t with hR
  have hvinj : ∀ i ≤ t, ∀ k ≤ t, v i = v k → i = k := fun i hi k hk e =>
    v_inj hinE hE hu hi hk e
  have hadjE' : ∀ a b, E' a b → D.Γ.adj a b := fun a b hab => D.Γ.adj_symm (hadjE _ _ hab)
  have htω : ∀ i, D.t i ≠ D.ω := fun i e => D.Γ.adj_irrefl _ (e ▸ D.t_adj i)
  have hωE' : ∀ a, ¬ E' a D.ω := by
    intro a ha
    obtain ⟨x, hx⟩ := (hbalE D.ω fun i e => htω i e).2 ⟨a, ha⟩
    exact hωE x hx
  have houtE' : ∀ a b c, E' a b → E' a c → b = c := fun a b c h1 h2 => hinE b c a h1 h2
  have hinE' : ∀ a b c, E' a c → E' b c → a = b := fun a b c h1 h2 => houtE c a b h1 h2
  have hbalE' : ∀ a, (∀ i, D.t i ≠ a) → ((∃ x, E' x a) ↔ ∃ w, E' a w) :=
    fun a ha => (hbalE a ha).symm
  have hendE' : ∀ i, (∃ x, E' x (D.t i)) → ∀ w, ¬ E' (D.t i) w := by
    intro i ⟨x, hx⟩ w hw
    by_cases h1 : i.val < e1 ∨ (e1 + h ≤ i.val ∧ i.val < e1 + h + e2)
    · exact (hskip i h1).1 x hx
    by_cases h2 : e1 ≤ i.val ∧ i.val < e1 + h
    · exact (hsrc i h2.1 h2.2).2 w hw
    · exact (hsnk i (by omega)).2 x hx
  have hE' : ∀ k ≤ t, E' (u' k) (v' k) := fun k hk => hE (t - k) (by omega)
  have hu' : ∀ i ≤ t, ∀ k ≤ t, u' i = u' k → i = k := fun i hi k hk e => by
    have := hvinj (t - i) (by omega) (t - k) (by omega) e
    omega
  have hins' : ∀ k < t, u' (k + 1) ≠ v' k → D.Γ.adj (u' (k + 1)) (v' k) := by
    intro k hk hne
    have e : t - k = t - (k + 1) + 1 := by omega
    simp only [hu'def, hv'def] at hne ⊢
    rw [e] at hne ⊢
    exact D.Γ.adj_symm (hins _ (by omega) (Ne.symm hne))
  have hu0 : u' 0 = D.t ⟨py, by omega⟩ := by simp only [hu'def, Nat.sub_zero]; exact hvt
  have hut : u' t = D.t j := by simp only [hu'def, Nat.sub_self]; exact hv0
  have hy : ∀ x, ¬ E' x (u' t) := fun x hx =>
    (hsnk j (by simp [hjdef])).2 x (by rw [← hut]; exact hx)
  obtain ⟨p, hp, Q, L, h1, h2, h3⟩ :=
    flip_core D E' hadjE' hωE' houtE' hinE' hbalE' hendE' ht hE' hu' hins' hu0 hut hy
  have hRout_E : ∀ a w, R a w → ∃ w', E' a w' := fun a w h =>
    ((flip_out_iff hE' hu' ht a).1 ⟨w, h⟩).1
  have hRin_E : ∀ a c, R a c → ∃ x, E' x c := fun a c h =>
    ((flip_in_iff houtE' hinE' hE' hu' c).1 ⟨a, h⟩).1
  have hnone : ∀ k : Fin (2 * h + e1 + e2),
      (k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) ∨ k.val = py) →
      (∀ w, ¬ R (D.t k) w) ∧ ∀ a, ¬ R a (D.t k) := by
    intro k hk
    by_cases hky : k.val = py
    · have hk1 : k = ⟨py, by omega⟩ := Fin.ext hky
      rw [hk1, ← hu0]
      exact flip_u0 houtE' hinE' hE' hu' ht (fun x hx =>
        (hsnk ⟨py, by omega⟩ (by simp [hpy])).2 x (by rw [← hu0]; exact hx))
    · have hsk : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2) := by omega
      exact ⟨fun w hw => by
        obtain ⟨w', hw'⟩ := hRout_E _ _ hw
        exact (hskip k hsk).2 w' hw', fun a ha => by
        obtain ⟨x, hx⟩ := hRin_E _ _ ha
        exact (hskip k hsk).1 x hx⟩
  have hsrcR : ∀ k : Fin (2 * h + e1 + e2), w₀ ≤ k.val → k.val ≠ py → ∃ w, R (D.t k) w := by
    intro k hk1 hky
    have hk2 := k.isLt
    by_cases hkh : k.val = w₀ + (h - 1 - a)
    · have hkj : k = j := Fin.ext hkh
      rw [hkj, ← hut]
      exact ⟨_, (flip_ut houtE' hinE' hE' hu' ht hy).2.1⟩
    · refine (flip_out_iff hE' hu' ht _).2 ⟨(hsnk k (by omega)).1, fun e => ?_, ?_⟩
      · have := congrArg Fin.val (D.t_inj (e.trans hu0))
        simp at this; omega
      · rintro ⟨i, hi, he, hl⟩
        have hE'' := hE' i (by omega)
        rw [← hl, ← he] at hE''
        exact (hsnk k (by omega)).2 (u' i) hE''
  have hsnkR : ∀ k : Fin (2 * h + e1 + e2), e1 ≤ k.val → k.val < e1 + h →
      ∃ a, R a (D.t k) := by
    intro k hk1 hk2
    refine (flip_in_iff houtE' hinE' hE' hu' _).2 ⟨(hsrc k hk1 hk2).1, ?_⟩
    rintro ⟨i, hi, he, hl⟩
    have hE'' := hE' (i + 1) (by omega)
    rw [hl, ← he] at hE''
    exact (hsrc k hk1 hk2).2 (v' (i + 1)) hE''
  have hRout_k : ∀ k : Fin (2 * h + e1 + e2), (∃ w, R (D.t k) w) →
      w₀ ≤ k.val ∧ k.val ≠ py := by
    intro k ⟨w, hw⟩
    obtain ⟨⟨w', hw'⟩, hne0, -⟩ := (flip_out_iff hE' hu' ht _).1 ⟨w, hw⟩
    have hk1 : k.val ≠ py := fun e => hne0 (by rw [hu0]; congr 1; exact Fin.ext e)
    refine ⟨?_, hk1⟩
    by_contra hc
    by_cases h1 : k.val < e1 ∨ (e1 + h ≤ k.val ∧ k.val < e1 + h + e2)
    · exact (hskip k h1).2 w' hw'
    · exact (hsrc k (by omega) (by omega)).2 w' hw'
  have hidx : ∀ i : Fin (2 * h + e1 + e2 + 1),
      (splitIdx j i).val = if i.val ≤ w₀ + (h - 1 - a) then i.val else i.val - 1 :=
    fun i => wm_idx j i
  set σ : ℕ → ℕ := fun k => e1 + k with hσdef
  set τ : ℕ → ℕ := fun m => if m < h - 1 - b then w₀ + m else w₀ + m + 1 with hτdef
  have hσN : ∀ k, k < h → σ k < 2 * h + e1 + e2 + 1 := fun k hk => by
    simp only [hσdef]; omega
  have hτN : ∀ m, m < h → τ m < 2 * h + e1 + e2 + 1 := fun m hm => by
    simp only [hτdef]; split_ifs <;> omega
  have hτold : ∀ m (hm : m < h), w₀ ≤ (splitIdx j ⟨τ m, hτN m hm⟩).val ∧
      (splitIdx j ⟨τ m, hτN m hm⟩).val ≠ py := by
    intro m hm
    rw [hidx]
    simp only [hτdef]
    split_ifs <;> omega
  have hmap : ∀ k (hk : k < h), ∃ m, m < h ∧ (Q.π ⟨σ k, hσN k hk⟩).val = τ m := by
    intro k hk
    have hold : (splitIdx j ⟨σ k, hσN k hk⟩).val = e1 + k := by
      rw [hidx]; simp only [hσdef]; split_ifs <;> omega
    obtain ⟨-, w', hw'⟩ := h2 ⟨σ k, hσN k hk⟩ (hsnkR _ (by rw [hold]; omega) (by rw [hold]; omega))
    have h4 := hRout_k _ ⟨w', hw'⟩
    have h5 := hidx (Q.π ⟨σ k, hσN k hk⟩)
    have := (Q.π ⟨σ k, hσN k hk⟩).isLt
    set np := (Q.π ⟨σ k, hσN k hk⟩).val with hnp
    refine ⟨if np < py then np - w₀ else np - w₀ - 1, ?_, ?_⟩
    · split_ifs at h5 <;> (repeat' split_ifs) <;> omega
    · simp only [hτdef]
      split_ifs at h5 <;> (repeat' split_ifs) <;> omega
  have hnc := L.nonCrossing
  have hpair := ws_pair_gen Q hnc h σ τ
    (fun k k' hkk hk' => by simp only [hσdef]; omega)
    (fun k k' hkk hk' => by simp only [hτdef]; split_ifs <;> omega)
    (fun k k' hk hk' => by simp only [hσdef, hτdef]; split_ifs <;> omega) hσN hmap
  have hfix : ∀ i : Fin (2 * h + e1 + e2 + 1), (i.val < e1 ∨
      (e1 + h ≤ i.val ∧ i.val < e1 + h + e2) ∨ i.val = py) → Q.π i = i := by
    intro i hi
    have hk := hidx i
    have hk3 : (splitIdx j i).val < e1 ∨ (e1 + h ≤ (splitIdx j i).val ∧
        (splitIdx j i).val < e1 + h + e2) ∨ (splitIdx j i).val = py := by
      split_ifs at hk <;> omega
    exact h3 i (hnone _ hk3).1 (hnone _ hk3).2
  have hupper : ∀ m (hm : m < h), (Q.π ⟨τ m, hτN m hm⟩).val = σ (h - 1 - m) := by
    intro m hm
    have e := hpair (h - 1 - m) (by omega)
    rw [show h - 1 - (h - 1 - m) = m by omega] at e
    have e2' : Q.π ⟨σ (h - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2', Q.invol]
  refine ⟨p, hp, Q, L, fun k hk => ?_, hfix, hnc, ?_, fun m hm => ?_, fun k hk => ?_⟩
  · have e := hpair k hk
    simp only [hτdef] at e
    exact e
  · refine wm_leaves Q ⟨if e1 = 1 then 0 else 2 * h + e1 + e2, by split_ifs <;> omega⟩
      ⟨py, by omega⟩ ⟨if e2 = 1 then e1 + h else e1 + h - 1, by split_ifs <;> omega⟩
      fun i hc1 hc2 hc3 => ?_
    have hc1' : i.val ≠ (if e1 = 1 then 0 else 2 * h + e1 + e2) := fun e => hc1 (Fin.ext e)
    have hc2' : i.val ≠ py := fun e => hc2 (Fin.ext e)
    have hc3' : i.val ≠ (if e2 = 1 then e1 + h else e1 + h - 1) := fun e => hc3 (Fin.ext e)
    have hiN := i.isLt
    by_cases hlo : i.val < e1 + h
    ·
      have he1i : e1 ≤ i.val := by split_ifs at hc1' <;> omega
      have hk : i.val - e1 < h := by omega
      have hi' : i = ⟨σ (i.val - e1), hσN _ hk⟩ := Fin.ext (by simp only [hσdef]; omega)
      have e := hpair (i.val - e1) hk
      rw [← hi'] at e
      simp only [hτdef] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'
        split_ifs at e <;> omega
      · rw [e] at h'
        rw [Nat.mod_eq_of_lt (by omega)] at h'
        split_ifs at h' <;> split_ifs at hc3' <;> omega
    ·
      have hsk : w₀ ≤ i.val := by split_ifs at hc3' <;> omega
      set m := if i.val < py then i.val - w₀ else i.val - w₀ - 1 with hmdef
      have hm : m < h := by simp only [hmdef]; split_ifs <;> omega
      have hi' : i = ⟨τ m, hτN m hm⟩ := Fin.ext (by
        simp only [hτdef, hmdef]; (repeat' split_ifs) <;> omega)
      have e := hupper m hm
      rw [← hi'] at e
      simp only [hσdef] at e
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have := congrArg Fin.val h'; omega
      · rw [e] at h'
        by_cases hl : i.val + 1 < 2 * h + e1 + e2 + 1
        · rw [Nat.mod_eq_of_lt hl] at h'; omega
        · have : i.val + 1 = 2 * h + e1 + e2 + 1 := by omega
          rw [this, Nat.mod_self] at h'
          simp only [hmdef] at h'
          split_ifs at h' <;> split_ifs at hc1' <;> omega
  · obtain ⟨o1, o2⟩ := hτold m hm
    have := (h1 _ (hsrcR _ o1 o2)).1
    simpa only [hτdef] using this
  · have hold : (splitIdx j ⟨e1 + k, by omega⟩).val = e1 + k := by
      rw [hidx]; simp only [Fin.val_mk]; split_ifs <;> omega
    exact (h2 ⟨e1 + k, by omega⟩ (hsnkR _ (by rw [hold]; omega) (by rw [hold]; omega))).1
end GNW.FiveW
end

-- === MOD 236: GNW.TorusFiveDiscFrame ===
section
open Classical
namespace GNW.Five
open GNW
universe u
namespace RowGraph
variable {Rg : RowGraph.{u}}
public def prv (Rg : RowGraph.{u}) (g : Rg.X) : Rg.X := Rg.next.symm g
@[simp] lemma next_prv (g : Rg.X) : Rg.next (Rg.prv g) = g := Equiv.apply_symm_apply _ _
@[simp] lemma prv_next (g : Rg.X) : Rg.prv (Rg.next g) = g := Equiv.symm_apply_apply _ _
lemma row_prv (g : Rg.X) : Rg.row (Rg.prv g) = Rg.row g := by
  rw [← Rg.row_next (Rg.prv g), next_prv]
lemma prv_eq_zpow (g : Rg.X) : Rg.prv g = (Rg.next ^ (-1 : ℤ)) g := by
  rw [zpow_neg, zpow_one]; rfl
lemma next_eq_zpow (g : Rg.X) : Rg.next g = (Rg.next ^ (1 : ℤ)) g := by
  rw [zpow_one]
lemma zpow_add_apply (a b : ℤ) (g : Rg.X) :
    (Rg.next ^ (a + b)) g = (Rg.next ^ a) ((Rg.next ^ b) g) := by
  rw [zpow_add, Equiv.Perm.mul_apply]
lemma row_zpow' (j : ℤ) (g : Rg.X) : Rg.row ((Rg.next ^ j) g) = Rg.row g := GNW.Five.Rew.row_zpow j g
lemma zpow_inj {g : Rg.X} {a b : ℤ} (h : (Rg.next ^ a) g = (Rg.next ^ b) g) : a = b := by
  by_contra hne
  apply Rg.next_pow_ne g (-b + a) (by omega)
  rw [zpow_add_apply, h, ← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
lemma zpow_add_shift (k : ℤ) (g : Rg.X) (w : ℤ × ℤ) :
    (Rg.next ^ k) (Rg.add g w) = Rg.add ((Rg.next ^ k) g) w := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact GNW.Five.Rew.pow_shift n g w
  · set x := (Rg.next ^ (-(n : ℤ))) g with hx
    have h1 : (Rg.next ^ (n : ℤ)) x = g := by
      rw [hx, ← zpow_add_apply, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    have h2 : (Rg.next ^ (n : ℤ)) (Rg.add x w) = Rg.add g w := by
      rw [zpow_natCast, GNW.Five.Rew.pow_shift, ← zpow_natCast, h1]
    rw [← h2, ← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
public noncomputable def dist (g h : Rg.X) : ℤ :=
  if hh : ∃ k : ℤ, (Rg.next ^ k) g = h then Classical.choose hh else 0
lemma dist_spec {g h : Rg.X} (hr : Rg.row g = Rg.row h) : (Rg.next ^ Rg.dist g h) g = h := by
  have hh := Rg.same_row g h hr
  unfold dist
  rw [dif_pos hh]
  exact Classical.choose_spec hh
lemma dist_eq {g h : Rg.X} {k : ℤ} (hk : (Rg.next ^ k) g = h) : Rg.dist g h = k := by
  have hr : Rg.row g = Rg.row h := by rw [← hk, row_zpow']
  exact zpow_inj ((dist_spec hr).trans hk.symm)
lemma dist_self (g : Rg.X) : Rg.dist g g = 0 := dist_eq (by simp)
lemma dist_zpow (g : Rg.X) (k : ℤ) : Rg.dist g ((Rg.next ^ k) g) = k := dist_eq rfl
lemma dist_next (g : Rg.X) : Rg.dist g (Rg.next g) = 1 := dist_eq (by rw [zpow_one])
lemma dist_prv (g : Rg.X) : Rg.dist g (Rg.prv g) = -1 := dist_eq (by rw [prv_eq_zpow])
lemma dist_add {g h h' : Rg.X} (h1 : Rg.row g = Rg.row h) (h2 : Rg.row h = Rg.row h') :
    Rg.dist g h' = Rg.dist g h + Rg.dist h h' := by
  apply dist_eq
  rw [add_comm, zpow_add_apply, dist_spec h1, dist_spec h2]
lemma dist_antisymm {g h : Rg.X} (hr : Rg.row g = Rg.row h) : Rg.dist h g = -Rg.dist g h := by
  have := dist_add hr hr.symm
  rw [dist_self] at this
  omega
lemma eq_of_dist {g h : Rg.X} (hr : Rg.row g = Rg.row h) (hd : Rg.dist g h = 0) : g = h := by
  rw [← dist_spec hr, hd, zpow_zero, Equiv.Perm.one_apply]
lemma reach_of_dist {g h : Rg.X} (hr : Rg.row g = Rg.row h) (hd : 0 ≤ Rg.dist g h) :
    Rg.Reach g h := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hd
  apply GNW.Five.Rew.reach_of_pow (n := n)
  rw [← zpow_natCast, ← hn, dist_spec hr]
lemma dist_shift {g h : Rg.X} (w : ℤ × ℤ) (hr : Rg.row g = Rg.row h) :
    Rg.dist (Rg.add g w) (Rg.add h w) = Rg.dist g h := by
  apply dist_eq
  rw [zpow_add_shift, dist_spec hr]
end RowGraph
public structure CoverFrame (Rg : RowGraph.{u}) {V0 : Type*} (G : SimpleGraph V0) where
  adj : Rg.X → Rg.X → Prop
  adj_iff : ∀ u w, adj u w ↔ u ≠ w ∧ Rg.arc (Rg.prv u) w
  adj_symm : ∀ u w, adj u w → adj w u
  adj_next : ∀ u, adj u (Rg.next u)
  planar : ∀ (S : Finset Rg.X) (E : Rg.X → Rg.X → Prop), (∀ u w, E u w → adj u w) →
    (∀ u w, E u w → E w u) → (∀ u w, E u w → u ∈ S) →
    (∀ u ∈ S, ∀ w ∈ S, Relation.ReflTransGen E u w) → (∃ u w, E u w) →
    ∃ Q : PGraph Rg.X, Q.verts = S ∧ ∀ u w, Q.adj u w ↔ E u w
  w₀ : ℤ × ℤ
  shift : ∀ g, ∃ L : ℕ, 0 < L ∧ (Rg.next ^ L) g = Rg.add g w₀
  proj : Rg.X → V0
  proj_add : ∀ g w, proj (Rg.add g w) = proj g
  proj_eq : ∀ g h, proj g = proj h → ∃ w, h = Rg.add g w
  proj_adj : ∀ u w, adj u w → G.Adj (proj u) (proj w)
  lift_adj : ∀ u y, G.Adj (proj u) y → ∃ w, adj u w ∧ proj w = y
  lift_inj : ∀ u w w', adj u w → adj u w' → proj w = proj w' → w = w'
  proj_surj : ∀ y, ∃ u, proj u = y
  Acls_dvd : ∀ w, (Rg.k : ℤ) ∣ det Rg.Acls w
  shiftk : ∃ w, det Rg.Acls w = Rg.k
end GNW.Five
end

-- === MOD 237: GNW.DiscSpansPDisc ===
section
open Classical
namespace GNW
lemma dspans_reach_closed {V0 : Type*} (G : SimpleGraph V0) (N : Set V0) (Q : V0 → Prop)
    (hstep : ∀ x y, x ∉ N → y ∉ N → G.Adj x y → Q x → Q y)
    {a b : ↥Nᶜ} (h : (G.induce Nᶜ).Reachable a b) (ha : Q a.1) : Q b.1 := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ha
  | @tail b c _ hbc ih => exact hstep b.1 c.1 b.2 c.2 hbc ih
theorem dspans_fourConn_core {V0 : Type*} (G : SimpleGraph V0) (hG : G.IsKVertexConnected 4)
    (Z N : Set V0) (hN : N.encard ≤ 3) (hZN : ∀ z ∈ Z, ∀ u, G.Adj z u → u ∈ Z ∨ u ∈ N)
    {z0 : V0} (hz0 : z0 ∈ Z) (T : Finset V0) (hT4 : 4 ≤ T.card) (hTZ : ∀ u ∈ T, u ∉ Z) :
    False := by
  have hN' : (N \ Z).encard ≤ 3 := (Set.encard_le_encard Set.sdiff_subset).trans hN
  have h34 : (3 : ℕ∞) < ((4 : ℕ) : ℕ∞) := by
    exact_mod_cast (show (3 : ℕ) < 4 by norm_num)
  have hconn := hG.2 (N \ Z) (lt_of_le_of_lt hN' h34)
  obtain ⟨u0, hu0T, hu0N⟩ : ∃ u0 ∈ T, u0 ∉ N \ Z := by
    by_contra hcon
    push_neg at hcon
    have hsub : (↑T : Set V0) ⊆ N \ Z := fun u hu => hcon u (Finset.mem_coe.1 hu)
    have h1 : (T.card : ℕ∞) ≤ 3 := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hsub).trans hN'
    have h3 : T.card ≤ 3 := by exact_mod_cast h1
    omega
  have hz0N : z0 ∉ N \ Z := fun h => h.2 hz0
  have hreach := hconn.preconnected (⟨z0, hz0N⟩ : ↥(N \ Z)ᶜ) ⟨u0, hu0N⟩
  refine hTZ u0 hu0T (dspans_reach_closed G (N \ Z) (· ∈ Z) ?_ hreach hz0)
  intro x y _ hy hxy hx
  rcases hZN x hx y hxy with h | h
  · exact h
  · by_contra hyZ
    exact hy ⟨h, hyZ⟩
namespace PGraph
variable {V : Type*} (Γ : PGraph V)
lemma dspans_mem_comp_self {S : Finset V} {v : V} (hv : v ∈ Γ.verts) (hvS : v ∉ S) :
    v ∈ Γ.comp S v :=
  Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hv, hvS⟩, Relation.ReflTransGen.refl⟩
lemma dspans_comp_verts {S : Finset V} {v w : V} (hw : w ∈ Γ.comp S v) :
    w ∈ Γ.verts ∧ w ∉ S :=
  Finset.mem_sdiff.1 (Finset.mem_filter.1 hw).1
lemma dspans_comp_step {S : Finset V} {v w x : V} (hw : w ∈ Γ.comp S v) (hx : x ∈ Γ.verts)
    (hxS : x ∉ S) (hadj : Γ.adj w x) : x ∈ Γ.comp S v := by
  have hx' : x ∈ Γ.verts \ S := Finset.mem_sdiff.2 ⟨hx, hxS⟩
  obtain ⟨hw', hreach⟩ := Finset.mem_filter.1 hw
  exact Finset.mem_filter.2 ⟨hx', Relation.ReflTransGen.tail hreach
    ⟨hadj, Finset.mem_coe.2 hw', Finset.mem_coe.2 hx'⟩⟩
theorem dspans_cover {V0 : Type*} (G : SimpleGraph V0) (hG : G.IsKVertexConnected 4)
    (S : Finset V) (hT : Γ.IsTutte S) (p : V → V0)
    (hlift : ∀ v ∈ Γ.verts, v ∉ S → ∀ u, G.Adj (p v) u → ∃ w, Γ.adj v w ∧ p w = u)
    (hbig : ∀ v ∈ Γ.verts, v ∉ S →
      ∃ T : Finset V0, 4 ≤ T.card ∧ ∀ u ∈ T, ∀ w ∈ Γ.comp S v, p w ≠ u) :
    ∀ v ∈ Γ.verts, v ∈ S := by
  intro v hv
  by_contra hvS
  obtain ⟨T, hT4, hTZ⟩ := hbig v hv hvS
  have hA : (Γ.att S v).card ≤ 3 := hT v (Finset.mem_sdiff.2 ⟨hv, hvS⟩)
  refine dspans_fourConn_core G hG (p '' ↑(Γ.comp S v)) (p '' ↑(Γ.att S v)) ?_ ?_
    ⟨v, Finset.mem_coe.2 (Γ.dspans_mem_comp_self hv hvS), rfl⟩ T hT4 ?_
  · calc (p '' ↑(Γ.att S v)).encard ≤ (↑(Γ.att S v) : Set V).encard := Set.encard_image_le p _
      _ = ((Γ.att S v).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ 3 := by exact_mod_cast hA
  · rintro z ⟨w, hwC, rfl⟩ u hadj
    have hwC' : w ∈ Γ.comp S v := Finset.mem_coe.1 hwC
    obtain ⟨hwv, hwS⟩ := Γ.dspans_comp_verts hwC'
    obtain ⟨x, hwx, rfl⟩ := hlift w hwv hwS u hadj
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨x, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hxS, w, hwC', hwx⟩), rfl⟩
    · exact Or.inl ⟨x, Finset.mem_coe.2 (Γ.dspans_comp_step hwC' (Γ.adj_mem' hwx) hxS hwx), rfl⟩
  · rintro u hu ⟨w, hwC, hpw⟩
    exact hTZ u hu w (Finset.mem_coe.1 hwC) hpw
end PGraph
namespace PDisc
variable {V : Type*} {n : ℕ} {D : PDisc V n}
theorem Linkage.spans_of_fourConn {P : Pairing n} (L : D.Linkage P) (hT : L.IsTutte)
    {V0 : Type*} (G : SimpleGraph V0) (hG : G.IsKVertexConnected 4) (p : V → V0)
    (hlift : ∀ v ∈ D.Γ.verts, v ∉ L.S → ∀ u, G.Adj (p v) u → ∃ w, D.Γ.adj v w ∧ p w = u)
    (hbig : ∀ v ∈ D.Γ.verts, v ∉ L.S →
      ∃ T : Finset V0, 4 ≤ T.card ∧ ∀ u ∈ T, ∀ w ∈ D.Γ.comp L.S v, p w ≠ u) :
    ∀ v ∈ D.Γ.verts, v ∈ L.S :=
  D.Γ.dspans_cover G hG L.S hT p hlift hbig
theorem Linkage.spans_of_fourConn' {P : Pairing n} (L : D.Linkage P) (hT : L.IsTutte)
    {V0 : Type*} (G : SimpleGraph V0) (hG : G.IsKVertexConnected 4) (p : V → V0)
    (hlift : ∀ v ∈ D.Γ.verts, v ∉ L.S → ∀ u, G.Adj (p v) u → ∃ w, D.Γ.adj v w ∧ p w = u)
    (T : Finset V0) (hT4 : 4 ≤ T.card) (hTout : ∀ w ∈ D.Γ.verts, w ∉ L.S → p w ∉ T) :
    ∀ v ∈ D.Γ.verts, v ∈ L.S :=
  L.spans_of_fourConn hT G hG p hlift fun _ _ _ => ⟨T, hT4, fun u hu w hw h => by
    obtain ⟨hwv, hwS⟩ := D.Γ.dspans_comp_verts hw
    exact hTout w hwv hwS (h ▸ hu)⟩
theorem Linkage.mem_path_of_spans {P : Pairing n} (L : D.Linkage P)
    (h : ∀ v ∈ D.Γ.verts, v ∈ L.S) : ∀ v ∈ D.Γ.verts, v ≠ D.ω → ∃ i, v ∈ L.path i := by
  intro v hv hvω
  have hS := h v hv
  unfold Linkage.S at hS
  rcases Finset.mem_insert.1 hS with h1 | h1
  · exact absurd h1 hvω
  · unfold Linkage.sel at h1
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h1
    exact ⟨i, List.mem_toFinset.1 hi⟩
end PDisc
end GNW
end

-- === MOD 238: GNW.TorusFiveDiscCovers ===
section
open Classical
namespace GNW.Five
open GNW
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
namespace RowGraph
lemma prv_add (g : Rg.X) (w : ℤ × ℤ) : Rg.prv (Rg.add g w) = Rg.add (Rg.prv g) w := by
  have h := Rg.next_add (Rg.prv g) w
  rw [next_prv] at h
  rw [← h, prv_next]
variable (Rg)
public def JP (Pm Qm g : Rg.X) : Prop := Rg.Reach (Rg.next Pm) g ∧ Rg.Reach g (Rg.next Qm)
public def JM (Pm Qm g : Rg.X) : Prop := Rg.Reach Pm g ∧ Rg.Reach g Qm
public def Inner (Pm Qm u : Rg.X) : Prop :=
  (Rg.JP Pm Qm u ∧ Rg.JP Pm Qm (Rg.prv u)) ∨ (Rg.JM Pm Qm u ∧ Rg.JM Pm Qm (Rg.prv u))
variable {Rg}
section Rewiring
variable {Pm Qm : Rg.X} (h : Rg.RewiringPoints Pm Qm)
include h
lemma rw_not_reach : ¬ Rg.Reach (Rg.next Pm) Qm := by
  obtain ⟨-, -, -, h3, -⟩ := h
  exact h3
lemma rw_reach_PQ : Rg.Reach (Rg.next Pm) (Rg.next Qm) := by
  obtain ⟨-, -, h2, -⟩ := h
  exact h2
lemma rw_reach_PmQm : Rg.Reach Pm Qm := by
  obtain ⟨-, h1, -⟩ := h
  exact h1
lemma rw_row : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := by
  obtain ⟨h0, -⟩ := h
  exact h0
lemma jp_jm_disj {g : Rg.X} (h1 : Rg.JP Pm Qm g) (h2 : Rg.JM Pm Qm g) : False :=
  rw_not_reach h (Relation.ReflTransGen.trans h1.1 h2.2)
lemma no_shift {w : ℤ × ℤ} (hw : w ≠ 0) {g : Rg.X} (hg : Rg.JP Pm Qm g ∨ Rg.JM Pm Qm g)
    (hgw : Rg.JP Pm Qm (Rg.add g w) ∨ Rg.JM Pm Qm (Rg.add g w)) : False := by
  obtain ⟨-, -, -, -, -, -, h54, -⟩ := h
  exact h54 w hw g hg hgw
lemma inner_mem {u : Rg.X} (hu : Rg.Inner Pm Qm u) : Rg.JP Pm Qm u ∨ Rg.JM Pm Qm u := by
  rcases hu with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr h1
lemma inner_mem_prv {u : Rg.X} (hu : Rg.Inner Pm Qm u) :
    Rg.JP Pm Qm (Rg.prv u) ∨ Rg.JM Pm Qm (Rg.prv u) := by
  rcases hu with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact Or.inl h1
  · exact Or.inr h1
end Rewiring
end RowGraph
open RowGraph
namespace CoverFrame
variable (Fr : CoverFrame Rg G)
lemma dvd_row_of_proj {g g' : Rg.X} (hp : Fr.proj g = Fr.proj g') :
    (Rg.k : ℤ) ∣ Rg.row g' - Rg.row g := by
  obtain ⟨w, hw⟩ := Fr.proj_eq g g' hp
  rw [hw, Rg.row_add, add_sub_cancel_left]
  exact Fr.Acls_dvd w
lemma proj_ne_of_row {g g' : Rg.X} (hr : Rg.row g' = Rg.row g + ((Rg.k : ℤ) - 1)) :
    Fr.proj g ≠ Fr.proj g' := by
  intro hp
  have hd := Fr.dvd_row_of_proj hp
  rw [hr, add_sub_cancel_left] at hd
  have hk : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
  have := Int.le_of_dvd (by omega) hd
  omega
lemma w₀_ne_zero : Fr.w₀ ≠ 0 := by
  intro h0
  obtain ⟨g, -⟩ := Rg.cycΓ
  obtain ⟨L, hL0, hL⟩ := Fr.shift g
  rw [h0, Rg.add_zero] at hL
  exact Rg.next_pow_ne g L (by exact_mod_cast hL0.ne') (by rw [zpow_natCast]; exact hL)
variable {Pm Qm : Rg.X} (h : Rg.RewiringPoints Pm Qm)
include h
lemma proj_ne_inner {e : Rg.X}
    (he : (Rg.JP Pm Qm e ∨ Rg.JM Pm Qm e) ∨ (Rg.JP Pm Qm (Rg.prv e) ∨ Rg.JM Pm Qm (Rg.prv e)))
    (hne : ¬ Rg.Inner Pm Qm e) {u : Rg.X} (hu : Rg.Inner Pm Qm u) : Fr.proj u ≠ Fr.proj e := by
  intro hp
  obtain ⟨w, hw⟩ := Fr.proj_eq e u hp.symm
  by_cases hw0 : w = 0
  · rw [hw0, Rg.add_zero] at hw
    subst hw
    exact hne hu
  · rcases he with he | he
    · have hu' := inner_mem h hu
      rw [hw] at hu'
      exact no_shift h hw0 he hu'
    · have hu' := inner_mem_prv h hu
      rw [hw, prv_add] at hu'
      exact no_shift h hw0 he hu'
theorem inner_proj_inj {u u' : Rg.X} (hu : Rg.Inner Pm Qm u) (hu' : Rg.Inner Pm Qm u')
    (hp : Fr.proj u = Fr.proj u') : u = u' := by
  obtain ⟨w, hw⟩ := Fr.proj_eq u u' hp
  by_cases hw0 : w = 0
  · rw [hw0, Rg.add_zero] at hw
    exact hw.symm
  · have h1 := inner_mem h hu
    have h2 := inner_mem h hu'
    rw [hw] at h2
    exact (no_shift h hw0 h1 h2).elim
include Fr in
lemma exists_right_end {g : Rg.X} (hg : Rg.JP Pm Qm g) :
    ∃ a, Rg.row a = Rg.row g ∧ Rg.JP Pm Qm (Rg.prv a) ∧ ¬ Rg.JP Pm Qm a := by
  obtain ⟨L, -, hL⟩ := Fr.shift g
  have hex : ∃ j : ℕ, ¬ Rg.JP Pm Qm ((Rg.next ^ j) g) :=
    ⟨L, fun hJ => no_shift h Fr.w₀_ne_zero (Or.inl hg) (Or.inl (by rw [← hL]; exact hJ))⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j, ¬ Rg.JP Pm Qm ((Rg.next ^ j) g) ∧
      ∀ i < j, Rg.JP Pm Qm ((Rg.next ^ i) g) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact absurd (by simpa using hg) hj
    · exact ⟨j - 1, by omega⟩
  refine ⟨(Rg.next ^ (j' + 1)) g, Rew.row_pow _ g, ?_, hj⟩
  rw [pow_succ', Equiv.Perm.mul_apply, prv_next]
  exact hmin j' (by omega)
theorem covers_T : ∃ T : Finset V0, 4 ≤ T.card ∧ ∀ u, Rg.Inner Pm Qm u → Fr.proj u ∉ T := by
  have hnr := rw_not_reach h
  have hPQ := rw_reach_PQ h
  have hPmQm := rw_reach_PmQm h
  have hrow := rw_row h
  set P := Rg.next Pm with hPdef
  set Q := Rg.next Qm with hQdef
  have hJP_P : Rg.JP Pm Qm P := ⟨Relation.ReflTransGen.refl, hPQ⟩
  have hJP_Q : Rg.JP Pm Qm Q := ⟨hPQ, Relation.ReflTransGen.refl⟩
  have hJM_Pm : Rg.JM Pm Qm Pm := ⟨Relation.ReflTransGen.refl, hPmQm⟩
  have hJM_Qm : Rg.JM Pm Qm Qm := ⟨hPmQm, Relation.ReflTransGen.refl⟩
  have hprvP : Rg.prv P = Pm := prv_next Pm
  have hprvQ : Rg.prv Q = Qm := prv_next Qm
  obtain ⟨a, harow, haJ, hanJ⟩ := Fr.exists_right_end h hJP_P
  obtain ⟨b, hbrow, hbJ, hbnJ⟩ := Fr.exists_right_end h hJP_Q
  have nP : ¬ Rg.Inner Pm Qm P := by
    rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · rw [hprvP] at h2
      exact hnr (h2.1.trans hPmQm)
    · exact hnr h1.2
  have nQ : ¬ Rg.Inner Pm Qm Q := by
    rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · rw [hprvQ] at h2
      exact hnr h2.1
    · exact hnr (hPQ.trans h1.2)
  have na : ¬ Rg.Inner Pm Qm a := by
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hanJ h1
    · exact jp_jm_disj h haJ h2
  have nb : ¬ Rg.Inner Pm Qm b := by
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hbnJ h1
    · exact jp_jm_disj h hbJ h2
  have hrP : Rg.row P = Rg.row Pm := Rg.row_next Pm
  have hrQ : Rg.row Q = Rg.row P + ((Rg.k : ℤ) - 1) := by
    rw [Rg.row_next, hrP, hrow]
  have same_row : ∀ {x xm c : Rg.X}, x = Rg.next xm → Rg.JP Pm Qm x → Rg.JM Pm Qm xm →
      Rg.JP Pm Qm (Rg.prv c) → ¬ Rg.JP Pm Qm c → Fr.proj x ≠ Fr.proj c := by
    intro x xm c hx hxJ hxmJ hcJ hcnJ hp
    obtain ⟨w, hw⟩ := Fr.proj_eq x c hp
    by_cases hw0 : w = 0
    · rw [hw0, Rg.add_zero] at hw
      exact hcnJ (hw ▸ hxJ)
    · rw [hw, prv_add, hx, prv_next] at hcJ
      exact no_shift h hw0 (Or.inr hxmJ) (Or.inl hcJ)
  have dPa : Fr.proj P ≠ Fr.proj a := same_row hPdef hJP_P hJM_Pm haJ hanJ
  have dQb : Fr.proj Q ≠ Fr.proj b := same_row hQdef hJP_Q hJM_Qm hbJ hbnJ
  have dPQ : Fr.proj P ≠ Fr.proj Q := Fr.proj_ne_of_row hrQ
  have dPb : Fr.proj P ≠ Fr.proj b := Fr.proj_ne_of_row (by rw [hbrow, hrQ])
  have daQ : Fr.proj a ≠ Fr.proj Q := Fr.proj_ne_of_row (by rw [harow, hrQ])
  have dab : Fr.proj a ≠ Fr.proj b := Fr.proj_ne_of_row (by rw [hbrow, harow, hrQ])
  refine ⟨{Fr.proj P, Fr.proj Q, Fr.proj a, Fr.proj b}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair dab]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨daQ.symm, dQb⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨dPQ, dPa, dPb⟩
  · intro u hu hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hm | hm | hm | hm
    · exact Fr.proj_ne_inner h (Or.inl (Or.inl hJP_P)) nP hu hm
    · exact Fr.proj_ne_inner h (Or.inl (Or.inl hJP_Q)) nQ hu hm
    · exact Fr.proj_ne_inner h (Or.inr (Or.inl haJ)) na hu hm
    · exact Fr.proj_ne_inner h (Or.inr (Or.inl hbJ)) nb hu hm
omit h in
theorem inner_nbr_P {u w : Rg.X} (hu : Rg.JP Pm Qm u) (hu' : Rg.JP Pm Qm (Rg.prv u))
    (huw : Fr.adj u w) : Rg.Reach (Rg.next Pm) w ∧ Rg.Reach (Rg.prv w) (Rg.next Qm) := by
  have h1 := (Fr.adj_iff u w).1 huw
  have h2 := (Fr.adj_iff w u).1 (Fr.adj_symm u w huw)
  exact ⟨hu'.1.tail h1.2, (Relation.ReflTransGen.single h2.2).trans hu.2⟩
omit h in
theorem inner_nbr_M {u w : Rg.X} (hu : Rg.JM Pm Qm u) (hu' : Rg.JM Pm Qm (Rg.prv u))
    (huw : Fr.adj u w) : Rg.Reach Pm w ∧ Rg.Reach (Rg.prv w) Qm := by
  have h1 := (Fr.adj_iff u w).1 huw
  have h2 := (Fr.adj_iff w u).1 (Fr.adj_symm u w huw)
  exact ⟨hu'.1.tail h1.2, (Relation.ReflTransGen.single h2.2).trans hu.2⟩
include h in
theorem covers_spans (hG : G.IsKVertexConnected 4) {n : ℕ} {D : PDisc Rg.X n} {π : Pairing n}
    (L : D.Linkage π) (hT : L.IsTutte)
    (hin : ∀ v ∈ D.Γ.verts, v ∉ L.S → Rg.Inner Pm Qm v)
    (hadj : ∀ v ∈ D.Γ.verts, v ∉ L.S → ∀ w, Fr.adj v w → D.Γ.adj v w) :
    ∀ v ∈ D.Γ.verts, v ∈ L.S := by
  obtain ⟨T, hT4, hTout⟩ := Fr.covers_T h
  refine L.spans_of_fourConn' hT G hG Fr.proj (fun v hv hvS y hy => ?_) T hT4
    (fun w hw hwS => hTout w (hin w hw hwS))
  obtain ⟨w, hvw, hpw⟩ := Fr.lift_adj v y hy
  exact ⟨w, hadj v hv hvS w hvw, hpw⟩
end CoverFrame
end GNW.Five
end

-- === MOD 239: GNW.TorusFiveDiscRowPath ===
section
open Classical
namespace GNW.Five
open GNW
universe u
namespace RowGraph
variable {Rg : RowGraph.{u}}
public noncomputable def rp (a b : Rg.X) (o : ℕ) : Rg.X := (Rg.next ^ ((Rg.dist a b).sign * (o : ℤ))) a
public noncomputable def rlen (a b : Rg.X) : ℕ := (Rg.dist a b).natAbs
lemma rp_zero (a b : Rg.X) : Rg.rp a b 0 = a := by simp [rp]
lemma row_rp (a b : Rg.X) (o : ℕ) : Rg.row (Rg.rp a b o) = Rg.row a := row_zpow' _ _
lemma dist_rp (a b : Rg.X) (o : ℕ) : Rg.dist a (Rg.rp a b o) = (Rg.dist a b).sign * o :=
  dist_zpow _ _
lemma rp_rlen {a b : Rg.X} (hr : Rg.row a = Rg.row b) : Rg.rp a b (Rg.rlen a b) = b := by
  unfold rp rlen
  rw [Int.sign_mul_natAbs, dist_spec hr]
lemma rp_succ (a b : Rg.X) (o : ℕ) :
    Rg.rp a b (o + 1) = (Rg.next ^ (Rg.dist a b).sign) (Rg.rp a b o) := by
  unfold rp
  rw [← zpow_add_apply]
  congr 2
  push_cast
  ring
lemma rp_inj {a b : Rg.X} (hd : Rg.dist a b ≠ 0) {o o' : ℕ} (h : Rg.rp a b o = Rg.rp a b o') :
    o = o' := by
  have := zpow_inj h
  have hs : (Rg.dist a b).sign ≠ 0 := by rwa [Ne, Int.sign_eq_zero_iff_zero]
  have : (o : ℤ) = o' := mul_left_cancel₀ hs this
  exact_mod_cast this
lemma rp_eq_zero_dist {a b : Rg.X} (hd : Rg.dist a b = 0) (o : ℕ) : Rg.rp a b o = a := by
  simp [rp, hd]
lemma mem_rp_iff {a b : Rg.X} (hr : Rg.row a = Rg.row b) (x : Rg.X) :
    (∃ o ≤ Rg.rlen a b, Rg.rp a b o = x) ↔
      Rg.row x = Rg.row a ∧ ((0 ≤ Rg.dist a x ∧ Rg.dist a x ≤ Rg.dist a b) ∨
        (Rg.dist a b ≤ Rg.dist a x ∧ Rg.dist a x ≤ 0)) := by
  constructor
  · rintro ⟨o, ho, rfl⟩
    refine ⟨row_rp _ _ _, ?_⟩
    rw [dist_rp]
    unfold rlen at ho
    rcases lt_trichotomy (Rg.dist a b) 0 with h | h | h
    · right; rw [Int.sign_eq_neg_one_of_neg h]; omega
    · left; rw [h]; simp
    · left; rw [Int.sign_eq_one_of_pos h]; omega
  · rintro ⟨hx, hd⟩
    have hd' : Rg.row a = Rg.row x := hx.symm
    rcases lt_trichotomy (Rg.dist a b) 0 with h | h | h
    · refine ⟨(Rg.dist a x).natAbs, by unfold rlen; omega, ?_⟩
      unfold rp
      rw [Int.sign_eq_neg_one_of_neg h, show (-1 : ℤ) * ((Rg.dist a x).natAbs : ℤ) = Rg.dist a x by
        omega, dist_spec hd']
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [rp_zero]
      exact eq_of_dist hd' (by omega)
    · refine ⟨(Rg.dist a x).natAbs, by unfold rlen; omega, ?_⟩
      unfold rp
      rw [Int.sign_eq_one_of_pos h, show (1 : ℤ) * ((Rg.dist a x).natAbs : ℤ) = Rg.dist a x by
        omega, dist_spec hd']
public noncomputable def rpList (a b : Rg.X) : List Rg.X := (List.range (Rg.rlen a b + 1)).map (Rg.rp a b)
lemma rpList_length (a b : Rg.X) : (Rg.rpList a b).length = Rg.rlen a b + 1 := by
  simp [rpList]
lemma rpList_getElem (a b : Rg.X) (o : ℕ) (h : o < (Rg.rpList a b).length) :
    (Rg.rpList a b)[o] = Rg.rp a b o := by
  simp [rpList]
lemma rpList_ne_nil (a b : Rg.X) : Rg.rpList a b ≠ [] := by
  rw [← List.length_pos_iff, rpList_length]; omega
lemma mem_rpList (a b x : Rg.X) : x ∈ Rg.rpList a b ↔ ∃ o ≤ Rg.rlen a b, Rg.rp a b o = x := by
  simp only [rpList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨o, ho, rfl⟩; exact ⟨o, by omega, rfl⟩
  · rintro ⟨o, ho, rfl⟩; exact ⟨o, by omega, rfl⟩
lemma rpList_head (a b : Rg.X) : (Rg.rpList a b).head (rpList_ne_nil a b) = a := by
  rw [List.head_eq_getElem, rpList_getElem, rp_zero]
lemma rpList_getLast {a b : Rg.X} (hr : Rg.row a = Rg.row b) :
    (Rg.rpList a b).getLast (rpList_ne_nil a b) = b := by
  rw [List.getLast_eq_getElem, rpList_getElem]
  simp only [rpList_length, Nat.add_sub_cancel]
  exact rp_rlen hr
lemma rpList_nodup (a b : Rg.X) : (Rg.rpList a b).Nodup := by
  unfold rpList
  by_cases hd : Rg.dist a b = 0
  · have : Rg.rlen a b = 0 := by unfold rlen; rw [hd]; rfl
    rw [this]; simp
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro x _ y _ h
    exact rp_inj hd h
end RowGraph
section Cat
variable {α : Type*}
public def catUpTo (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | K + 1 => catUpTo f K ++ f K
variable (f : ℕ → List α)
@[simp] lemma catUpTo_zero : catUpTo f 0 = [] := rfl
lemma catUpTo_succ (K : ℕ) : catUpTo f (K + 1) = catUpTo f K ++ f K := rfl
lemma catUpTo_length (K : ℕ) :
    (catUpTo f K).length = ∑ k ∈ Finset.range K, (f k).length := by
  induction K with
  | zero => simp
  | succ K ih => rw [catUpTo_succ, List.length_append, ih, Finset.sum_range_succ]
lemma catUpTo_prefix {k K : ℕ} (h : k ≤ K) : catUpTo f k <+: catUpTo f K := by
  induction K with
  | zero => rw [Nat.le_zero.1 h]
  | succ K ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _
lemma getElem_catUpTo {k K o : ℕ} (hk : k < K) (ho : o < (f k).length) :
    (catUpTo f K)[(catUpTo f k).length + o]'(by
      have := (catUpTo_prefix f (Nat.succ_le_of_lt hk)).length_le
      rw [catUpTo_succ, List.length_append] at this
      omega) = (f k)[o] := by
  have hp := catUpTo_prefix f (Nat.succ_le_of_lt hk)
  have hlt : (catUpTo f k).length + o < (catUpTo f (k + 1)).length := by
    rw [catUpTo_succ, List.length_append]; omega
  rw [← List.IsPrefix.getElem hp hlt]
  simp only [catUpTo_succ]
  rw [List.getElem_append_right (by omega)]
  simp
lemma mem_catUpTo {x : α} {K : ℕ} : x ∈ catUpTo f K ↔ ∃ k < K, x ∈ f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [catUpTo_succ, List.mem_append, ih]
    constructor
    · rintro (⟨k, hk, hx⟩ | hx)
      · exact ⟨k, by omega, hx⟩
      · exact ⟨K, by omega, hx⟩
    · rintro ⟨k, hk, hx⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · exact Or.inl ⟨k, h, hx⟩
      · exact Or.inr hx
lemma catUpTo_getLast? (hne : ∀ k, f k ≠ []) (K : ℕ) :
    (catUpTo f (K + 1)).getLast? = (f K).getLast? := by
  rw [catUpTo_succ, List.getLast?_append]
  cases h : (f K).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) (hne K)
  | some x => simp
lemma isChain_catUpTo {R : α → α → Prop} (hne : ∀ k, f k ≠ []) {K : ℕ}
    (hch : ∀ k < K, (f k).IsChain R)
    (hlink : ∀ k, k + 1 < K → ∀ x ∈ (f k).getLast?, ∀ y ∈ (f (k + 1)).head?, R x y) :
    (catUpTo f K).IsChain R := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [catUpTo_succ, List.isChain_append]
    refine ⟨ih (fun k hk => hch k (by omega)) (fun k hk => hlink k (by omega)),
      hch K (by omega), ?_⟩
    intro x hx y hy
    cases K with
    | zero => simp at hx
    | succ K =>
      rw [catUpTo_getLast? f hne] at hx
      exact hlink K (by omega) x hx y hy
lemma nodup_catUpTo {K : ℕ} (hnd : ∀ k < K, (f k).Nodup)
    (hdisj : ∀ k k', k < k' → k' < K → List.Disjoint (f k) (f k')) : (catUpTo f K).Nodup := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [catUpTo_succ, List.nodup_append]
    refine ⟨ih (fun k hk => hnd k (by omega)) (fun k k' h h' => hdisj k k' h (by omega)),
      hnd K (by omega), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨k, hk, hxk⟩ := (mem_catUpTo f).1 hx
    exact hdisj k K hk (by omega) hxk hy
lemma catUpTo_head? (hne : ∀ k, f k ≠ []) {K : ℕ} (hK : 0 < K) :
    (catUpTo f K).head? = (f 0).head? := by
  induction K with
  | zero => omega
  | succ K ih =>
    rw [catUpTo_succ, List.head?_append]
    cases K with
    | zero => simp
    | succ K => rw [ih (by omega)]; cases h : (f 0).head? <;> simp_all
end Cat
end GNW.Five
end

-- === MOD 240: GNW.TorusFiveDiscFar ===
section
open Classical
namespace GNW.Five
open GNW
universe u
namespace CoverFrame
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)
lemma prv_add (g : Rg.X) (v : ℤ × ℤ) : Rg.prv (Rg.add g v) = Rg.add (Rg.prv g) v := by
  apply Rg.next.injective
  rw [RowGraph.next_prv, Rg.next_add, RowGraph.next_prv]
lemma add_injective (v : ℤ × ℤ) : Function.Injective (fun g : Rg.X => Rg.add g v) := by
  intro a b h
  have := congrArg (fun x => Rg.add x (-v)) h
  simpa only [Rew.shift_cancel] using this
lemma adj_add {u w : Rg.X} (h : Fr.adj u w) (v : ℤ × ℤ) : Fr.adj (Rg.add u v) (Rg.add w v) := by
  rw [Fr.adj_iff] at h ⊢
  refine ⟨fun e => h.1 (add_injective v e), ?_⟩
  rw [prv_add]
  exact Rg.arc_add _ _ _ h.2
lemma adj_ne {u w : Rg.X} (h : Fr.adj u w) : u ≠ w := ((Fr.adj_iff u w).1 h).1
lemma adj_row {u w : Rg.X} (h : Fr.adj u w) :
    Rg.row w ≤ Rg.row u + 1 ∧ Rg.row u ≤ Rg.row w + 1 := by
  have := Rg.arc_row _ _ ((Fr.adj_iff u w).1 h).2
  rw [RowGraph.row_prv] at this
  exact this
lemma adj_prv (u : Rg.X) : Fr.adj u (Rg.prv u) := by
  have := Fr.adj_next (Rg.prv u)
  rw [RowGraph.next_prv] at this
  exact Fr.adj_symm _ _ this
lemma ivt {g g' : Rg.X} (hr : Rg.Reach g g') {r : ℤ} (h1 : Rg.row g ≤ r) (h2 : r < Rg.row g') :
    ∃ x y, Rg.arc x y ∧ Rg.row x = r ∧ Rg.row y = r + 1 := by
  induction hr with
  | refl => omega
  | tail _ hbc ih =>
    rename_i b c _
    by_cases hb : r < Rg.row b
    · exact ih hb
    · have := Rg.arc_row _ _ hbc
      exact ⟨b, c, hbc, by omega, by omega⟩
omit Fr in
lemma row_add_smul (g : Rg.X) (a : ℤ) (v : ℤ × ℤ) :
    Rg.row (Rg.add g (a • v)) = Rg.row g + a * det Rg.Acls v := by
  rw [Rg.row_add, Rew.det_zsmul_r]
lemma exists_up (i : ℤ) : ∃ a b, Rg.row a = i ∧ Rg.row b = i + 1 ∧ Fr.adj a b := by
  obtain ⟨g, hg⟩ := Rg.cycΓ
  have hN := Rew.N_pos Rg
  set N := det Rg.Acls Rg.Γ with hNdef
  set q := (i - Rg.row g) / N with hq
  have hrq := row_add_smul g q Rg.Γ
  have h2 := row_add_smul g (q + 1) Rg.Γ
  have hreach : Rg.Reach (Rg.add g (q • Rg.Γ)) (Rg.add g ((q + 1) • Rg.Γ)) := by
    have := Rew.reach_shift hg (q • Rg.Γ)
    refine Rew.reach_congr this rfl ?_
    rw [Rg.add_add, add_smul, one_smul, add_comm]
  have hlo : q * N ≤ i - Rg.row g := by
    rw [hq]; exact Int.ediv_mul_le _ (by omega)
  have hhi : i - Rg.row g < (q + 1) * N := by
    rw [hq]; exact Int.lt_ediv_add_one_mul_self _ hN
  obtain ⟨x, y, hxy, hx, hy⟩ := ivt hreach (r := i) (by rw [hrq]; linarith)
    (by rw [h2]; linarith)
  refine ⟨Rg.next x, y, by rw [Rg.row_next, hx], hy, ?_⟩
  rw [Fr.adj_iff, RowGraph.prv_next]
  refine ⟨fun e => ?_, hxy⟩
  have := congrArg Rg.row e
  rw [Rg.row_next] at this
  omega
public noncomputable def Lw (g : Rg.X) : ℕ := Classical.choose (Fr.shift g)
lemma Lw_pos (g : Rg.X) : 0 < Fr.Lw g := (Classical.choose_spec (Fr.shift g)).1
lemma add_w₀ (g : Rg.X) : Rg.add g Fr.w₀ = (Rg.next ^ (Fr.Lw g : ℤ)) g := by
  rw [zpow_natCast]; exact (Classical.choose_spec (Fr.shift g)).2.symm
lemma Lw_add (g : Rg.X) (v : ℤ × ℤ) : Fr.Lw (Rg.add g v) = Fr.Lw g := by
  have h1 := Fr.add_w₀ (Rg.add g v)
  have h2 : (Rg.next ^ (Fr.Lw g : ℤ)) (Rg.add g v) = Rg.add (Rg.add g v) Fr.w₀ := by
    rw [RowGraph.zpow_add_shift, ← Fr.add_w₀, Rew.shift_comm]
  have := RowGraph.zpow_inj (h1.symm.trans h2.symm)
  exact_mod_cast this
lemma det_w₀ : det Rg.Acls Fr.w₀ = 0 := by
  obtain ⟨g, -⟩ := Rg.cycΓ
  have h := Rg.row_add g Fr.w₀
  rw [Fr.add_w₀, RowGraph.row_zpow'] at h
  omega
lemma add_smul_w₀ (g : Rg.X) (m : ℤ) : Rg.add g (m • Fr.w₀) = (Rg.next ^ (m * Fr.Lw g)) g := by
  induction m using Int.induction_on with
  | zero => simp [Rg.add_zero]
  | succ i ih =>
    rw [add_smul, one_smul, ← Rg.add_add, Fr.add_w₀ (Rg.add g ((i : ℤ) • Fr.w₀)), Fr.Lw_add, ih,
      ← RowGraph.zpow_add_apply]
    congr 2
    ring
  | pred i ih =>
    set y := Rg.add g ((-(i : ℤ) - 1) • Fr.w₀) with hy
    have h1 : Rg.add y Fr.w₀ = Rg.add g ((-(i : ℤ)) • Fr.w₀) := by
      rw [hy, Rg.add_add, sub_smul, one_smul, sub_add_cancel]
    have h2 := Fr.add_w₀ y
    rw [hy, Fr.Lw_add, ← hy, h1, ih] at h2
    have h3 : y = (Rg.next ^ (-(Fr.Lw g : ℤ))) ((Rg.next ^ (Fr.Lw g : ℤ)) y) := by
      rw [← RowGraph.zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    rw [h3, ← h2, ← RowGraph.zpow_add_apply]
    congr 2
    ring
lemma dist_add_smul_w₀ {a A : Rg.X} (hr : Rg.row a = Rg.row A) (m : ℤ) :
    Rg.dist (Rg.add a (m • Fr.w₀)) A = Rg.dist a A - m * Fr.Lw a := by
  rw [Fr.add_smul_w₀]
  have h0 := RowGraph.dist_add (g := (Rg.next ^ (m * Fr.Lw a)) a) (h := a) (h' := A)
    (by rw [RowGraph.row_zpow']) hr
  have h1 : Rg.dist ((Rg.next ^ (m * Fr.Lw a)) a) a = -(m * Fr.Lw a) := by
    rw [RowGraph.dist_antisymm (g := a) (by rw [RowGraph.row_zpow']), RowGraph.dist_zpow]
  rw [h1] at h0
  linarith
lemma row_add_smul_w₀ (a : Rg.X) (m : ℤ) : Rg.row (Rg.add a (m • Fr.w₀)) = Rg.row a := by
  rw [Fr.add_smul_w₀, RowGraph.row_zpow']
lemma exists_far_left (i : ℤ) (A B : Rg.X) :
    ∃ ab : Rg.X × Rg.X, Rg.row ab.1 = i ∧ Rg.row ab.2 = i + 1 ∧ Fr.adj ab.1 ab.2 ∧
      (Rg.row A = i → 0 ≤ Rg.dist ab.1 A) ∧ (Rg.row B = i + 1 → 0 < Rg.dist ab.2 B) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Fr.exists_up i
  set m : ℤ := -(|Rg.dist a A| + |Rg.dist b B| + 1) with hm
  refine ⟨(Rg.add a (m • Fr.w₀), Rg.add b (m • Fr.w₀)), by rw [Fr.row_add_smul_w₀, ha],
    by rw [Fr.row_add_smul_w₀, hb], Fr.adj_add hab _, fun hA => ?_, fun hB => ?_⟩
  · rw [Fr.dist_add_smul_w₀ (ha.trans hA.symm)]
    have h1 := Fr.Lw_pos a
    have h2 : m * (Fr.Lw a : ℤ) ≤ m := by
      have : (1 : ℤ) ≤ Fr.Lw a := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := neg_abs_le (Rg.dist a A)
    linarith [abs_nonneg (Rg.dist b B)]
  · rw [Fr.dist_add_smul_w₀ (hb.trans hB.symm)]
    have h1 := Fr.Lw_pos b
    have h2 : m * (Fr.Lw b : ℤ) ≤ m := by
      have : (1 : ℤ) ≤ Fr.Lw b := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := neg_abs_le (Rg.dist b B)
    linarith [abs_nonneg (Rg.dist a A)]
lemma exists_far_right (i : ℤ) (A B : Rg.X) :
    ∃ ab : Rg.X × Rg.X, Rg.row ab.1 = i ∧ Rg.row ab.2 = i + 1 ∧ Fr.adj ab.1 ab.2 ∧
      (Rg.row A = i → 0 ≤ Rg.dist A ab.1) ∧ (Rg.row B = i + 1 → 0 < Rg.dist B ab.2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := Fr.exists_up i
  set m : ℤ := |Rg.dist a A| + |Rg.dist b B| + 1 with hm
  refine ⟨(Rg.add a (m • Fr.w₀), Rg.add b (m • Fr.w₀)), by rw [Fr.row_add_smul_w₀, ha],
    by rw [Fr.row_add_smul_w₀, hb], Fr.adj_add hab _, fun hA => ?_, fun hB => ?_⟩
  · have hr : Rg.row (Rg.add a (m • Fr.w₀)) = Rg.row A := by rw [Fr.row_add_smul_w₀, ha, hA]
    rw [RowGraph.dist_antisymm hr, Fr.dist_add_smul_w₀ (ha.trans hA.symm)]
    have h1 := Fr.Lw_pos a
    have h2 : m ≤ m * (Fr.Lw a : ℤ) := by
      have : (1 : ℤ) ≤ Fr.Lw a := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := le_abs_self (Rg.dist a A)
    linarith [abs_nonneg (Rg.dist b B)]
  · have hr : Rg.row (Rg.add b (m • Fr.w₀)) = Rg.row B := by rw [Fr.row_add_smul_w₀, hb, hB]
    rw [RowGraph.dist_antisymm hr, Fr.dist_add_smul_w₀ (hb.trans hB.symm)]
    have h1 := Fr.Lw_pos b
    have h2 : m ≤ m * (Fr.Lw b : ℤ) := by
      have : (1 : ℤ) ≤ Fr.Lw b := by exact_mod_cast h1
      nlinarith [abs_nonneg (Rg.dist a A), abs_nonneg (Rg.dist b B)]
    have := le_abs_self (Rg.dist b B)
    linarith [abs_nonneg (Rg.dist a A)]
end CoverFrame
end GNW.Five
end

-- === MOD 241: GNW.TorusFiveDiscOmega ===
section
open Classical
namespace GNW
namespace FiveDisc
variable {V : Type*}
public noncomputable def dlt (a v : V) : ZMod 2 := if v = a then 1 else 0
public noncomputable def edI (b c u v : V) : ZMod 2 :=
  (if u = b ∧ v = c then 1 else 0) + (if u = c ∧ v = b then 1 else 0)
lemma sum_edI {s : Finset V} {b c : V} (hb : b ∈ s) (hc : c ∈ s) (v : V) :
    ∑ u ∈ s, edI b c v u = dlt b v + dlt c v := by
  unfold edI dlt
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hv : v = b
    · simp [hv, hc]
    · simp [hv]
  · by_cases hv : v = c
    · simp [hv, hb]
    · simp [hv]
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · left; rfl
  · right; rfl
lemma z2_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x
lemma card_filter_eq_one_cast (s : Finset V) (f : V → ZMod 2) :
    ((s.filter fun u => f u = 1).card : ZMod 2) = ∑ u ∈ s, f u := by
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases zmod2_eq_zero_or_one (f u) with h | h <;> simp [h]
lemma even_of_cast_zero {m : ℕ} (h : (m : ZMod 2) = 0) : Even m := by
  rw [ZMod.natCast_eq_zero_iff_even] at h; exact h
lemma cast_zero_of_even {m : ℕ} (h : Even m) : (m : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff_even]; exact h
section TJoin
variable (Q : PGraph V)
lemma tjoin {A : Set V} {a b : V} (h : Q.ReachIn A a b) :
    ∃ y : V → V → ZMod 2, (∀ u v, y u v = y v u) ∧
      (∀ u v, y u v ≠ 0 → Q.adj u v ∧ u ∈ A ∧ v ∈ A) ∧
      ∀ v, ∑ u ∈ Q.verts, y v u = dlt a v + dlt b v := by
  induction h with
  | refl =>
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun _ _ h => absurd rfl h, fun v => ?_⟩
    simp only [Finset.sum_const_zero]
    exact (z2_add_self _).symm
  | @tail b c _ hbc ih =>
    obtain ⟨y, hys, hysupp, hysum⟩ := ih
    have hbc' : Q.adj b c := hbc.1
    refine ⟨fun u v => y u v + edI b c u v, fun u v => ?_, fun u v huv => ?_, fun v => ?_⟩
    · show y u v + edI b c u v = y v u + edI b c v u
      rw [hys u v]; unfold edI; congr 1; rw [add_comm]; congr 1 <;> simp [and_comm]
    · change y u v + edI b c u v ≠ 0 at huv
      by_cases hy : y u v = 0
      · rw [hy, zero_add] at huv
        unfold edI at huv
        by_cases h1 : u = b ∧ v = c
        · rw [h1.1, h1.2]; exact ⟨hbc', hbc.2.1, hbc.2.2⟩
        by_cases h2 : u = c ∧ v = b
        · rw [h2.1, h2.2]; exact ⟨Q.adj_symm hbc', hbc.2.2, hbc.2.1⟩
        simp [h1, h2] at huv
      · exact hysupp u v hy
    · rw [Finset.sum_add_distrib, hysum, sum_edI (Q.adj_mem hbc') (Q.adj_mem' hbc')]
      have : dlt b v + dlt b v = 0 := z2_add_self _
      calc dlt a v + dlt b v + (dlt b v + dlt c v) = dlt a v + (dlt b v + dlt b v) + dlt c v := by
            ring
        _ = dlt a v + dlt c v := by rw [this, add_zero]
end TJoin
lemma side_dartOnFace (Q : PGraph V) {s : V → V → Bool}
    (hs : ∀ {u v}, Q.adj u v → s v (Q.rot v u) = s u v) {a b c d : V} (hab : Q.adj a b)
    (h : Q.DartOnFace a b c d) : s c d = s a b := by
  obtain ⟨m, hm⟩ := h
  have key : ∀ m, s (Q.dartSeq a b m).1 (Q.dartSeq a b m).2 = s a b := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show s (Q.dartSeq a b m).2 (Q.rot (Q.dartSeq a b m).2 (Q.dartSeq a b m).1) = s a b
      rw [hs (Q.dartSeq_adj hab m), ih]
  have := key m
  rw [hm] at this
  exact this
section Omega
variable (Q : PGraph V) (R Z : Finset V) {n : ℕ} [NeZero n] (t o : Fin n → V) (ω : V)
public noncomputable def tIdx (v : V) : Fin n := if h : ∃ j, t j = v then Classical.choose h else 0
lemma tIdx_t (ht : Function.Injective t) (j : Fin n) : tIdx t (t j) = j := by
  have h : ∃ i, t i = t j := ⟨j, rfl⟩
  unfold tIdx; rw [dif_pos h]; exact ht (Classical.choose_spec h)
public def adjΩ (u v : V) : Prop :=
  (u ∈ R ∧ v ∈ R ∧ Q.adj u v) ∨ (u = ω ∧ ∃ j, t j = v) ∨ (v = ω ∧ ∃ j, t j = u)
public noncomputable def rotΩ (v u : V) : V :=
  if v = ω then (if h : ∃ j, t j = u then t (finRotate n (Classical.choose h)) else u)
  else if Q.rot v (if u = ω then o (tIdx t v) else u) ∈ Z then ω
  else Q.rot v (if u = ω then o (tIdx t v) else u)
public structure OmegaHyp : Prop where
  verts : Q.verts = R ∪ Z
  disj : Disjoint R Z
  ωR : ω ∉ R
  t_inj : Function.Injective t
  tR : ∀ j, t j ∈ R
  oZ : ∀ j, o j ∈ Z
  t_o : ∀ j, Q.adj (t j) (o j)
  RZ : ∀ v ∈ R, ∀ u ∈ Z, Q.adj v u → ∃ j, t j = v ∧ o j = u
  face : ∀ j, Q.DartOnFace (t j) (o j) (o (finRotate n j)) (t (finRotate n j))
  reach : ∀ j, Q.ReachIn ↑Z (o j) (o (finRotate n j))
variable {Q R Z t o ω}
section Lemmas
variable (H : OmegaHyp Q R Z t o ω)
include H
lemma OmegaHyp.ωZ_ne {v : V} (hv : v ∈ R) : v ≠ ω := fun h => H.ωR (h ▸ hv)
lemma OmegaHyp.not_mem_Z {v : V} (hv : v ∈ R) : v ∉ Z :=
  fun h => Finset.disjoint_left.1 H.disj hv h
lemma OmegaHyp.mem_RZ {v u : V} (h : Q.adj v u) : u ∈ R ∨ u ∈ Z := by
  have := Q.adj_mem' h
  rw [H.verts, Finset.mem_union] at this
  exact this
public noncomputable def OmegaHyp.toNew (_H : OmegaHyp Q R Z t o ω) (r : V) : V := if r ∈ Z then ω else r
public noncomputable def OmegaHyp.toOld (_H : OmegaHyp Q R Z t o ω) (v u : V) : V :=
  if u = ω then o (tIdx t v) else u
lemma OmegaHyp.rotΩ_R {v : V} (hv : v ∈ R) (u : V) :
    rotΩ Q Z t o ω v u = H.toNew (Q.rot v (H.toOld v u)) := by
  unfold rotΩ OmegaHyp.toNew OmegaHyp.toOld
  rw [if_neg (H.ωZ_ne hv)]
lemma OmegaHyp.rotΩ_ω (j : Fin n) : rotΩ Q Z t o ω ω (t j) = t (finRotate n j) := by
  have h : ∃ i, t i = t j := ⟨j, rfl⟩
  unfold rotΩ
  rw [if_pos rfl, dif_pos h]
  congr 2
  exact H.t_inj (Classical.choose_spec h)
lemma OmegaHyp.adjΩ_R {u v : V} (hu : u ∈ R) (hv : v ∈ R) :
    adjΩ Q R t ω u v ↔ Q.adj u v := by
  unfold adjΩ
  constructor
  · rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (H.ωZ_ne hu)
    · exact absurd h (H.ωZ_ne hv)
  · intro h; exact Or.inl ⟨hu, hv, h⟩
lemma OmegaHyp.adjΩ_ω_iff {u : V} : adjΩ Q R t ω ω u ↔ ∃ j, t j = u := by
  unfold adjΩ
  constructor
  · rintro (⟨h1, -, -⟩ | ⟨-, h⟩ | ⟨-, j, hj⟩)
    · exact absurd h1 H.ωR
    · exact h
    · exact absurd hj (H.ωZ_ne (H.tR j))
  · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
lemma OmegaHyp.mem_R_of_adjΩ {v u : V} (hv : v ≠ ω) (h : adjΩ Q R t ω v u) : v ∈ R := by
  rcases h with ⟨h1, -, -⟩ | ⟨h1, -⟩ | ⟨-, j, rfl⟩
  · exact h1
  · exact absurd h1 hv
  · exact H.tR j
lemma OmegaHyp.Z_nbr {v u : V} (hv : v ∈ R) (hu : u ∈ Z) (h : Q.adj v u) :
    v = t (tIdx t v) ∧ u = o (tIdx t v) := by
  obtain ⟨j, rfl, rfl⟩ := H.RZ v hv u hu h
  rw [tIdx_t t H.t_inj]
  exact ⟨rfl, rfl⟩
lemma OmegaHyp.adj_toOld {v u : V} (hv : v ∈ R) (h : adjΩ Q R t ω v u) :
    Q.adj v (H.toOld v u) := by
  unfold OmegaHyp.toOld
  rcases h with ⟨-, hu, h⟩ | ⟨h1, -⟩ | ⟨h1, j, rfl⟩
  · rw [if_neg (H.ωZ_ne hu)]; exact h
  · exact absurd h1 (H.ωZ_ne hv)
  · rw [if_pos h1, tIdx_t t H.t_inj]; exact H.t_o j
lemma OmegaHyp.adj_toNew {v r : V} (hv : v ∈ R) (h : Q.adj v r) :
    adjΩ Q R t ω v (H.toNew r) := by
  unfold OmegaHyp.toNew
  by_cases hr : r ∈ Z
  · rw [if_pos hr]
    obtain ⟨hv', -⟩ := H.Z_nbr hv hr h
    exact Or.inr (Or.inr ⟨rfl, _, hv'.symm⟩)
  · rw [if_neg hr]
    have hrR : r ∈ R := (H.mem_RZ h).resolve_right hr
    exact Or.inl ⟨hv, hrR, h⟩
lemma OmegaHyp.toOld_toNew {v r : V} (hv : v ∈ R) (h : Q.adj v r) :
    H.toOld v (H.toNew r) = r := by
  unfold OmegaHyp.toNew OmegaHyp.toOld
  by_cases hr : r ∈ Z
  · rw [if_pos hr, if_pos rfl]; exact (H.Z_nbr hv hr h).2.symm
  · rw [if_neg hr]
    have hrR : r ∈ R := (H.mem_RZ h).resolve_right hr
    rw [if_neg (H.ωZ_ne hrR)]
lemma OmegaHyp.toNew_toOld {v u : V} (hv : v ∈ R) (h : adjΩ Q R t ω v u) :
    H.toNew (H.toOld v u) = u := by
  unfold OmegaHyp.toNew OmegaHyp.toOld
  rcases h with ⟨-, hu, -⟩ | ⟨h1, -⟩ | ⟨h1, j, rfl⟩
  · rw [if_neg (H.ωZ_ne hu), if_neg (H.not_mem_Z hu)]
  · exact absurd h1 (H.ωZ_ne hv)
  · rw [if_pos h1, tIdx_t t H.t_inj, if_pos (H.oZ j), h1]
lemma OmegaHyp.rotΩ_iterate {v u : V} (hv : v ∈ R) (h : adjΩ Q R t ω v u) (k : ℕ) :
    (rotΩ Q Z t o ω v)^[k] u = H.toNew ((Q.rot v)^[k] (H.toOld v u)) := by
  induction k with
  | zero => simp [H.toNew_toOld hv h]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, H.rotΩ_R hv, Function.iterate_succ_apply',
      H.toOld_toNew hv (Q.rot_iterate_adj (H.adj_toOld hv h) k)]
end Lemmas
section JordanPart
lemma z2_ite_eq_one (p : Prop) [Decidable p] : ((if p then (1 : ZMod 2) else 0) = 1) ↔ p := by
  by_cases h : p
  · simp [h]
  · simp only [h, if_false, iff_false]; exact zero_ne_one
public noncomputable def prefixPar {n : ℕ} (f : Fin n → ZMod 2) (j : Fin n) : ZMod 2 :=
  ∑ i, if i.val ≤ j.val then f i else 0
lemma prefixPar_pred {n : ℕ} [NeZero n] (f : Fin n → ZMod 2) (hf : ∑ i, f i = 0) (j : Fin n) :
    prefixPar f ((finRotate n).symm j) + prefixPar f j = f j := by
  have hn : 0 < n := Fin.pos j
  have hpv := Pairing.val_pred_cases j
  have hsplit : ∀ m : ℕ, m < n → (∑ i : Fin n, if i.val ≤ m + 1 then f i else 0) =
      (∑ i : Fin n, if i.val ≤ m then f i else 0) +
        ∑ i : Fin n, if i.val = m + 1 then f i else 0 := by
    intro m _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i.val ≤ m
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : i.val = m + 1
      · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
  have hsingle : ∀ k : Fin n, (∑ i : Fin n, if i.val = k.val then f i else 0) = f k := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; rw [if_neg (fun h => hik (Fin.ext h))]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hpvdef : Pairing.pred j = (finRotate n).symm j := rfl
  rw [hpvdef] at hpv
  unfold prefixPar
  rcases hpv with hpv | ⟨hpv1, hj0⟩
  · set m := ((finRotate n).symm j).val with hm
    rw [← hpv, hsplit m (by omega)]
    have : (∑ i : Fin n, if i.val = m + 1 then f i else 0) = f j := by
      rw [hpv]; exact hsingle j
    rw [this, ← add_assoc, z2_add_self, zero_add]
  · have hall : (∑ i : Fin n, if i.val ≤ ((finRotate n).symm j).val then f i else 0) = 0 := by
      rw [← hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos (by have := i.isLt; omega)]
    rw [hall, zero_add]
    have : (∑ i : Fin n, if i.val ≤ j.val then f i else 0) =
        ∑ i : Fin n, if i.val = j.val then f i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val = j.val
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [this, hsingle]
variable (H : OmegaHyp Q R Z t o ω)
include H
theorem OmegaHyp.jordanΩ (E : V → V → Prop) (hEs : ∀ {u v}, E u v → E v u)
    (hEadj : ∀ {u v}, E u v → adjΩ Q R t ω u v)
    (hEv : ∀ v, Even ((insert ω R).filter (fun u => E v u)).card) :
    ∃ s : V → V → Bool, (∀ {u v}, adjΩ Q R t ω u v → s v (rotΩ Q Z t o ω v u) = s u v) ∧
      (∀ {u v}, adjΩ Q R t ω u v → (s u v ≠ s v u ↔ E u v)) := by
  set iI : Fin n → ZMod 2 := fun j => if E (t j) ω then 1 else 0 with hiI
  have hEω : ∀ {v}, E v ω → v ∈ R ∧ t (tIdx t v) = v := by
    intro v h
    rcases hEadj h with ⟨-, h1, -⟩ | ⟨rfl, j, hj⟩ | ⟨-, j, rfl⟩
    · exact absurd h1 H.ωR
    · exact absurd hj (H.ωZ_ne (H.tR j))
    · exact ⟨H.tR j, by rw [tIdx_t t H.t_inj]⟩
  have hωω : ¬ E ω ω := fun h => H.ωR (hEω h).1
  have hsumE : ∀ v, ∑ u ∈ insert ω R, (if E v u then (1 : ZMod 2) else 0) = 0 := by
    intro v
    rw [← card_filter_eq_one_cast]
    have : (insert ω R).filter (fun u => (if E v u then (1 : ZMod 2) else 0) = 1) =
        (insert ω R).filter (fun u => E v u) :=
      Finset.filter_congr (fun u _ => z2_ite_eq_one _)
    rw [this]
    exact cast_zero_of_even (hEv v)
  have hIeven : ∑ j, iI j = 0 := by
    have h1 := hsumE ω
    rw [Finset.sum_insert H.ωR, if_neg hωω, zero_add] at h1
    rw [← h1]
    have : ∑ u ∈ R, (if E ω u then (1 : ZMod 2) else 0) =
        ∑ u ∈ Finset.univ.image t, (if E ω u then (1 : ZMod 2) else 0) := by
      symm
      apply Finset.sum_subset
      · intro u hu
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact H.tR j
      · intro u _ hu
        rw [if_neg]
        intro he
        obtain ⟨-, h2⟩ := hEω (hEs he)
        exact hu (h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [this, Finset.sum_image (fun i _ j _ h => H.t_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hiI]
    by_cases h : E (t j) ω
    · rw [if_pos h, if_pos (hEs h)]
    · rw [if_neg h, if_neg (fun h' => h (hEs h'))]
  choose y hys hysupp hysum using fun j => tjoin Q (H.reach j)
  set pJ : Fin n → ZMod 2 := prefixPar iI with hpJ
  set e : V → V → ZMod 2 := fun u v =>
    (if E u v ∧ u ∈ R ∧ v ∈ R then 1 else 0) + (∑ j, iI j * edI (t j) (o j) u v) +
      ∑ j, pJ j * y j u v with he
  have hesymm : ∀ u v, e u v = e v u := by
    intro u v
    simp only [he]
    congr 1
    · congr 1
      · by_cases h : E u v ∧ u ∈ R ∧ v ∈ R
        · rw [if_pos h, if_pos ⟨hEs h.1, h.2.2, h.2.1⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨hEs h'.1, h'.2.2, h'.2.1⟩)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        unfold edI; congr 1; rw [add_comm]; congr 1 <;> simp [and_comm]
    · refine Finset.sum_congr rfl fun j _ => by rw [hys j u v]
  set E' : V → V → Prop := fun u v => e u v = 1 with hE'
  have hE'adj : ∀ {u v}, E' u v → Q.adj u v := by
    intro u v h
    by_contra hna
    have h1 : (if E u v ∧ u ∈ R ∧ v ∈ R then (1 : ZMod 2) else 0) = 0 := by
      rw [if_neg]
      rintro ⟨hE, hu, hv⟩
      exact hna ((H.adjΩ_R hu hv).1 (hEadj hE))
    have h2 : ∀ j, edI (t j) (o j) u v = 0 := by
      intro j
      unfold edI
      rw [if_neg, if_neg, add_zero]
      · rintro ⟨rfl, rfl⟩; exact hna (Q.adj_symm (H.t_o j))
      · rintro ⟨rfl, rfl⟩; exact hna (H.t_o j)
    have h3 : ∀ j, y j u v = 0 := by
      intro j
      by_contra h
      exact hna (hysupp j u v h).1
    have : e u v = 0 := by
      simp only [he, h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hE'] at h
    rw [this] at h
    exact zero_ne_one h
  have hdeg : ∀ v, ∑ u ∈ Q.verts, e v u =
      (if v ∈ R then (if E v ω then 1 else 0) else 0) +
        (∑ j, iI j * (dlt (t j) v + dlt (o j) v)) +
        ∑ j, pJ j * (dlt (o j) v + dlt (o ((finRotate n) j)) v) := by
    intro v
    simp only [he]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Q.verts)]
    congr 1
    congr 1
    ·
      by_cases hv : v ∈ R
      · rw [if_pos hv]
        have h1 := hsumE v
        rw [Finset.sum_insert H.ωR] at h1
        have h2 : ∑ u ∈ Q.verts, (if E v u ∧ v ∈ R ∧ u ∈ R then (1 : ZMod 2) else 0) =
            ∑ u ∈ R, (if E v u then (1 : ZMod 2) else 0) := by
          rw [H.verts, Finset.sum_union H.disj]
          have hz : ∑ u ∈ Z, (if E v u ∧ v ∈ R ∧ u ∈ R then (1 : ZMod 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            rw [if_neg]; rintro ⟨-, -, huR⟩; exact H.not_mem_Z huR hu
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun u hu => ?_
          by_cases h : E v u
          · rw [if_pos ⟨h, hv, hu⟩, if_pos h]
          · rw [if_neg (fun h' => h h'.1), if_neg h]
        rw [h2]
        calc ∑ u ∈ R, (if E v u then (1 : ZMod 2) else 0)
            = ((if E v ω then 1 else 0) + ∑ u ∈ R, (if E v u then (1 : ZMod 2) else 0)) +
              (if E v ω then 1 else 0) := by rw [add_comm (if E v ω then (1 : ZMod 2) else 0),
                add_assoc, z2_add_self, add_zero]
          _ = if E v ω then 1 else 0 := by rw [h1, zero_add]
      · rw [if_neg hv]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [if_neg]; rintro ⟨-, h, -⟩; exact hv h
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, sum_edI (by rw [H.verts]; exact Finset.mem_union_left _ (H.tR j))
        (by rw [H.verts]; exact Finset.mem_union_right _ (H.oZ j))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hysum j]
  have heven : ∀ v, Even ((Q.verts.filter fun u => E' v u).card) := by
    intro v
    apply even_of_cast_zero
    rw [card_filter_eq_one_cast, hdeg]
    have hre : ∑ j, pJ j * dlt (o ((finRotate n) j)) v =
        ∑ j, pJ ((finRotate n).symm j) * dlt (o j) v :=
      Fintype.sum_equiv (finRotate n) _ _ (fun j => by rw [Equiv.symm_apply_apply])
    simp only [mul_add, Finset.sum_add_distrib, hre]
    have hpair : ∑ j, pJ j * dlt (o j) v + ∑ j, pJ ((finRotate n).symm j) * dlt (o j) v =
        ∑ j, iI j * dlt (o j) v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul, add_comm (pJ j), hpJ, prefixPar_pred iI hIeven j]
    have hterm : (if v ∈ R then (if E v ω then (1 : ZMod 2) else 0) else 0) =
        ∑ j, iI j * dlt (t j) v := by
      by_cases hvt : ∃ j, t j = v
      · obtain ⟨j, rfl⟩ := hvt
        rw [if_pos (H.tR j), Finset.sum_eq_single j]
        · simp [dlt, hiI]
        · intro i _ hij
          simp only [dlt]
          rw [if_neg (fun h => hij (H.t_inj h.symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      · push_neg at hvt
        have h0 : ∑ j, iI j * dlt (t j) v = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [dlt, (hvt j).symm]
        rw [h0]
        split_ifs with h1 h2
        · exact absurd (hEω h2).2 (hvt _)
        · rfl
        · rfl
    rw [hterm]
    calc ∑ j, iI j * dlt (t j) v + (∑ j, iI j * dlt (t j) v + ∑ j, iI j * dlt (o j) v) +
          (∑ j, pJ j * dlt (o j) v + ∑ j, pJ ((finRotate n).symm j) * dlt (o j) v)
        = (∑ j, iI j * dlt (t j) v + ∑ j, iI j * dlt (t j) v) +
          (∑ j, iI j * dlt (o j) v + ∑ j, iI j * dlt (o j) v) := by rw [hpair]; ring
      _ = 0 := by rw [z2_add_self, z2_add_self, add_zero]
  have hE's : ∀ {u v}, E' u v → E' v u := by
    intro u v h; simp only [hE'] at h ⊢; rw [hesymm]; exact h
  obtain ⟨s, hsface, hsflip⟩ := Q.jordan E' hE's hE'adj (fun v => by convert heven v)
  have he_RR : ∀ {u v}, u ∈ R → v ∈ R → e u v = if E u v then 1 else 0 := by
    intro u v hu hv
    have h2 : ∀ j, edI (t j) (o j) u v = 0 := by
      intro j; unfold edI
      have c1 : ¬ (u = t j ∧ v = o j) := fun h => H.not_mem_Z hv (by rw [h.2]; exact H.oZ j)
      have c2 : ¬ (u = o j ∧ v = t j) := fun h => H.not_mem_Z hu (by rw [h.1]; exact H.oZ j)
      rw [if_neg c1, if_neg c2, add_zero]
    have h3 : ∀ j, y j u v = 0 := by
      intro j; by_contra h; exact H.not_mem_Z hu (hysupp j u v h).2.1
    simp only [he, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases h : E u v
    · rw [if_pos ⟨h, hu, hv⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h]
  have he_to : ∀ j, e (t j) (o j) = iI j := by
    intro j
    have h1 : ¬ (E (t j) (o j) ∧ t j ∈ R ∧ o j ∈ R) := fun h => H.not_mem_Z h.2.2 (H.oZ j)
    have h2 : ∑ i, iI i * edI (t i) (o i) (t j) (o j) = iI j := by
      rw [Finset.sum_eq_single j]
      · unfold edI
        have c2 : ¬ (t j = o j ∧ o j = t j) :=
          fun h => H.not_mem_Z (H.tR j) (by rw [h.1]; exact H.oZ j)
        rw [if_pos ⟨rfl, rfl⟩, if_neg c2, add_zero, mul_one]
      · intro i _ hij
        unfold edI
        have c1 : ¬ (t j = t i ∧ o j = o i) := fun h => hij (H.t_inj h.1).symm
        have c2 : ¬ (t j = o i ∧ o j = t i) :=
          fun h => H.not_mem_Z (H.tR j) (by rw [h.1]; exact H.oZ i)
        rw [if_neg c1, if_neg c2, add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h3 : ∀ i, y i (t j) (o j) = 0 := by
      intro i; by_contra h; exact H.not_mem_Z (H.tR j) (hysupp i _ _ h).2.1
    simp only [he, if_neg h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hE'_to : ∀ j, E' (t j) (o j) ↔ E (t j) ω := by
    intro j
    simp only [hE', he_to, hiI]
    exact z2_ite_eq_one _
  refine ⟨fun u v => if u = ω then s (o (tIdx t v)) v else if v = ω then s u (o (tIdx t u))
    else s u v, ?_, ?_⟩
  ·
    intro u v huv
    by_cases hvω : v = ω
    · subst hvω
      obtain ⟨j, rfl⟩ : ∃ j, t j = u := by
        rcases huv with ⟨-, h1, -⟩ | ⟨rfl, j, hj⟩ | ⟨-, h⟩
        · exact absurd h1 H.ωR
        · exact absurd hj (H.ωZ_ne (H.tR j))
        · exact h
      have hfc := side_dartOnFace Q hsface (H.t_o j) (H.face j)
      simp only [H.rotΩ_ω, if_pos rfl, tIdx_t t H.t_inj, if_neg (H.ωZ_ne (H.tR j))]
      exact hfc
    · have huv' : adjΩ Q R t ω v u := by
        rcases huv with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1, Q.adj_symm h3⟩
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
      have hvR := H.mem_R_of_adjΩ hvω huv'
      have hu' := H.adj_toOld hvR huv'
      have hface := hsface (Q.adj_symm hu')
      rw [H.rotΩ_R hvR]
      simp only [if_neg hvω]
      have hL : (if H.toNew (Q.rot v (H.toOld v u)) = ω then s v (o (tIdx t v))
          else s v (H.toNew (Q.rot v (H.toOld v u)))) = s v (Q.rot v (H.toOld v u)) := by
        unfold OmegaHyp.toNew
        by_cases hr : Q.rot v (H.toOld v u) ∈ Z
        · rw [if_pos hr, if_pos rfl, ← (H.Z_nbr hvR hr (Q.rot_adj hu')).2]
        · rw [if_neg hr]
          have hrR : Q.rot v (H.toOld v u) ∈ R := (H.mem_RZ (Q.rot_adj hu')).resolve_right hr
          rw [if_neg (H.ωZ_ne hrR)]
      rw [hL, hface]
      unfold OmegaHyp.toOld
      by_cases huω : u = ω
      · rw [if_pos huω, if_pos huω]
      · rw [if_neg huω, if_neg huω]
  ·
    intro u v huv
    rcases huv with ⟨hu, hv, hQ⟩ | ⟨hu, j, rfl⟩ | ⟨hv, j, rfl⟩
    · simp only [if_neg (H.ωZ_ne hu), if_neg (H.ωZ_ne hv)]
      rw [hsflip hQ]
      show e u v = 1 ↔ E u v
      rw [he_RR hu hv]; exact z2_ite_eq_one _
    · rw [hu]
      simp only [if_pos rfl, ↓reduceIte, if_neg (H.ωZ_ne (H.tR j)), tIdx_t t H.t_inj]
      rw [hsflip (Q.adj_symm (H.t_o j))]
      have : E' (o j) (t j) ↔ E' (t j) (o j) := ⟨hE's, hE's⟩
      rw [this, hE'_to]
      exact ⟨hEs, hEs⟩
    · rw [hv]
      simp only [if_pos rfl, ↓reduceIte, if_neg (H.ωZ_ne (H.tR j)), tIdx_t t H.t_inj]
      rw [hsflip (H.t_o j), hE'_to]
end JordanPart
public noncomputable def OmegaHyp.toPDisc (H : OmegaHyp Q R Z t o ω) : PDisc V n where
  Γ :=
    { verts := insert ω R
      adj := adjΩ Q R t ω
      adj_symm := fun h => by
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1, Q.adj_symm h3⟩
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
      adj_irrefl := fun v h => by
        rcases h with ⟨-, -, h⟩ | ⟨h1, j, rfl⟩ | ⟨h1, j, rfl⟩
        · exact Q.adj_irrefl v h
        · exact H.ωZ_ne (H.tR j) h1
        · exact H.ωZ_ne (H.tR j) h1
      adj_mem := fun h => by
        rcases h with ⟨h1, -, -⟩ | ⟨rfl, -⟩ | ⟨-, j, rfl⟩
        · exact Finset.mem_insert_of_mem h1
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (H.tR j)
      rot := rotΩ Q Z t o ω
      rot_adj := fun {v u} h => by
        by_cases hv : v = ω
        · rw [hv] at h ⊢
          obtain ⟨j, rfl⟩ := H.adjΩ_ω_iff.1 h
          rw [H.rotΩ_ω]; exact H.adjΩ_ω_iff.2 ⟨_, rfl⟩
        · have hvR := H.mem_R_of_adjΩ hv h
          rw [H.rotΩ_R hvR]
          exact H.adj_toNew hvR (Q.rot_adj (H.adj_toOld hvR h))
      rot_inj := fun {v u w} hu hw h => by
        by_cases hv : v = ω
        · rw [hv] at hu hw h
          obtain ⟨j, rfl⟩ := H.adjΩ_ω_iff.1 hu
          obtain ⟨j', rfl⟩ := H.adjΩ_ω_iff.1 hw
          rw [H.rotΩ_ω, H.rotΩ_ω] at h
          exact congrArg t ((finRotate n).injective (H.t_inj h))
        · have hvR := H.mem_R_of_adjΩ hv hu
          rw [H.rotΩ_R hvR, H.rotΩ_R hvR] at h
          have h1 := congrArg (H.toOld v) h
          rw [H.toOld_toNew hvR (Q.rot_adj (H.adj_toOld hvR hu)),
            H.toOld_toNew hvR (Q.rot_adj (H.adj_toOld hvR hw))] at h1
          have h2 := Q.rot_inj (H.adj_toOld hvR hu) (H.adj_toOld hvR hw) h1
          rw [← H.toNew_toOld hvR hu, ← H.toNew_toOld hvR hw, h2]
      rot_orbit := fun {v u w} hu hw => by
        by_cases hv : v = ω
        · rw [hv] at hu hw ⊢
          obtain ⟨j, rfl⟩ := H.adjΩ_ω_iff.1 hu
          obtain ⟨j', rfl⟩ := H.adjΩ_ω_iff.1 hw
          have key : ∀ k : ℕ, (rotΩ Q Z t o ω ω)^[k] (t j) = t ((finRotate n)^[k] j) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply', ih, H.rotΩ_ω,
                Function.iterate_succ_apply']
          obtain ⟨k, hk⟩ : ∃ k : ℕ, (finRotate n ^ k) j = j' := by
            have hn : 0 < n := Fin.pos j
            refine ⟨(j'.val + (n - j.val)) % n, ?_⟩
            apply Fin.ext
            rw [Pairing.val_rot]
            rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm j.val j'.val, Nat.add_assoc,
              Nat.add_sub_cancel' j.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j'.isLt]
          refine ⟨k, ?_⟩
          rw [key, Equiv.Perm.iterate_eq_pow, hk]
        · have hvR := H.mem_R_of_adjΩ hv hu
          obtain ⟨k, hk⟩ := Q.rot_orbit (H.adj_toOld hvR hu) (H.adj_toOld hvR hw)
          refine ⟨k, ?_⟩
          rw [H.rotΩ_iterate hvR hu, hk, H.toNew_toOld hvR hw]
      jordan := fun E hEs hEadj hEv => H.jordanΩ E hEs hEadj hEv }
  ω := ω
  t := t
  ω_mem := Finset.mem_insert_self _ _
  t_adj i := Or.inr (Or.inl ⟨rfl, i, rfl⟩)
  t_all v h := H.adjΩ_ω_iff.1 h
  t_inj := H.t_inj
  t_rot i := H.rotΩ_ω i
end Omega
section OmegaApi
variable {Q : PGraph V} {R Z : Finset V} {n : ℕ} [NeZero n] {t o : Fin n → V} {ω : V}
  (H : OmegaHyp Q R Z t o ω)
@[simp] lemma OmegaHyp.toPDisc_verts : H.toPDisc.Γ.verts = insert ω R := rfl
@[simp] lemma OmegaHyp.toPDisc_ω : H.toPDisc.ω = ω := rfl
@[simp] lemma OmegaHyp.toPDisc_t : H.toPDisc.t = t := rfl
lemma OmegaHyp.toPDisc_adj : H.toPDisc.Γ.adj = adjΩ Q R t ω := rfl
lemma OmegaHyp.toPDisc_adj_R {u v : V} (hu : u ∈ R) (hv : v ∈ R) :
    H.toPDisc.Γ.adj u v ↔ Q.adj u v := H.adjΩ_R hu hv
end OmegaApi
end FiveDisc
end GNW
end

-- === MOD 242: GNW.TorusFiveDiscRing ===
section
open Classical
namespace GNW
namespace FiveDisc
variable {V : Type*}
section Deg
variable (Q : PGraph V)
lemma rot_ne_self {v a b : V} (ha : Q.adj v a) (hb : Q.adj v b) (hab : a ≠ b) :
    Q.rot v a ≠ a := by
  intro h
  obtain ⟨m, hm⟩ := Q.rot_orbit ha hb
  have : ∀ k, (Q.rot v)^[k] a = a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h]
  exact hab ((this m).symm.trans hm)
lemma rot_deg2 {v a b : V} (ha : Q.adj v a) (hb : Q.adj v b) (hab : a ≠ b)
    (hnb : ∀ u, Q.adj v u → u = a ∨ u = b) : Q.rot v a = b := by
  rcases hnb _ (Q.rot_adj ha) with h | h
  · exact absurd h (rot_ne_self Q ha hb hab)
  · exact h
lemma rot_deg3 {v a b c : V} (ha : Q.adj v a) (hb : Q.adj v b) (hc : Q.adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnb : ∀ u, Q.adj v u → u = a ∨ u = b ∨ u = c) :
    (Q.rot v a = b ∧ Q.rot v b = c ∧ Q.rot v c = a) ∨
      (Q.rot v a = c ∧ Q.rot v c = b ∧ Q.rot v b = a) := by
  have hra : Q.rot v a ≠ a := rot_ne_self Q ha hb hab
  have hrb : Q.rot v b ≠ b := rot_ne_self Q hb ha hab.symm
  have hrc : Q.rot v c ≠ c := rot_ne_self Q hc ha hac.symm
  have hno : ∀ {x y z : V}, Q.adj v x → Q.adj v z → x ≠ z → y ≠ z → Q.rot v x = y →
      Q.rot v y = x → False := by
    intro x y z hx hz hxz hyz h1 h2
    obtain ⟨m, hm⟩ := Q.rot_orbit hx hz
    have : ∀ k, (Q.rot v)^[k] x = x ∨ (Q.rot v)^[k] x = y := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h <;> rw [h]
        · exact Or.inr h1
        · exact Or.inl h2
    rcases this m with h | h
    · exact hxz (h.symm.trans hm)
    · exact hyz (h.symm.trans hm)
  rcases hnb _ (Q.rot_adj ha) with h1 | h1 | h1
  · exact absurd h1 hra
  · left
    refine ⟨h1, ?_, ?_⟩
    · rcases hnb _ (Q.rot_adj hb) with h2 | h2 | h2
      · exact absurd (hno ha hc hac hbc h1 h2) id
      · exact absurd h2 hrb
      · exact h2
    · have h2 : Q.rot v b = c := by
        rcases hnb _ (Q.rot_adj hb) with h2 | h2 | h2
        · exact absurd (hno ha hc hac hbc h1 h2) id
        · exact absurd h2 hrb
        · exact h2
      rcases hnb _ (Q.rot_adj hc) with h3 | h3 | h3
      · exact h3
      · exact (hno hb ha hab.symm hac.symm h2 h3).elim
      · exact absurd h3 hrc
  · right
    refine ⟨h1, ?_, ?_⟩
    · rcases hnb _ (Q.rot_adj hc) with h2 | h2 | h2
      · exact absurd (hno ha hb hab hbc.symm h1 h2) id
      · exact h2
      · exact absurd h2 hrc
    · have h2 : Q.rot v c = b := by
        rcases hnb _ (Q.rot_adj hc) with h2 | h2 | h2
        · exact absurd (hno ha hb hab hbc.symm h1 h2) id
        · exact h2
        · exact absurd h2 hrc
      rcases hnb _ (Q.rot_adj hb) with h3 | h3 | h3
      · exact h3
      · exact absurd h3 hrb
      · exact (hno hc ha hac.symm hab.symm h2 h3).elim
lemma walk_deg2 (f : ℕ → V) : ∀ m, 1 ≤ m → (∀ i, i < m → Q.adj (f i) (f (i + 1))) →
    (∀ i, 0 < i → i < m → f (i - 1) ≠ f (i + 1) ∧
      ∀ u, Q.adj (f i) u → u = f (i - 1) ∨ u = f (i + 1)) →
    Q.DartOnFace (f 0) (f 1) (f (m - 1)) (f m) := by
  intro m hm hadj hint
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact Q.dartOnFace_refl _ _
    · have h1 := ih hpos (fun i hi => hadj i (by omega)) (fun i h0 hi => hint i h0 (by omega))
      refine Q.dartOnFace_trans h1 ?_
      obtain ⟨hne, hnb⟩ := hint m hpos (by omega)
      have hm1 : m - 1 + 1 = m := by omega
      have hr : Q.rot (f m) (f (m - 1)) = f (m + 1) := by
        refine rot_deg2 Q ?_ (hadj m (by omega)) hne hnb
        have := hadj (m - 1) (by omega)
        rw [hm1] at this
        exact Q.adj_symm this
      refine ⟨1, ?_⟩
      show (f m, Q.rot (f m) (f (m - 1))) = (f (m + 1 - 1), f (m + 1))
      rw [hr]
      simp
end Deg
public structure RingHyp (Q : PGraph V) {n : ℕ} (t : Fin n → V) where
  N : ℕ
  hN : 3 ≤ N
  r : ℕ → V
  r_per : ∀ i, r (i + N) = r i
  r_inj : ∀ i j, i < N → j < N → r i = r j → i = j
  r_adj : ∀ i, Q.adj (r i) (r (i + 1))
  π : Fin n → ℕ
  π_mono : StrictMono π
  π_lt : ∀ j, π j < N
  len : Fin n → ℕ
  len_pos : ∀ j, 1 ≤ len j
  sp : Fin n → ℕ → V
  sp_zero : ∀ j, sp j 0 = t j
  sp_len : ∀ j, sp j (len j) = r (π j)
  sp_adj : ∀ j i, i < len j → Q.adj (sp j i) (sp j (i + 1))
  sp_int : ∀ j i, 0 < i → i < len j → sp j (i - 1) ≠ sp j (i + 1) ∧
    ∀ u, Q.adj (sp j i) u → u = sp j (i - 1) ∨ u = sp j (i + 1)
  sp_off : ∀ j i, i < len j → ∀ k, sp j i ≠ r k
  r_nb : ∀ i u, Q.adj (r i) u → u = r (i + N - 1) ∨ u = r (i + 1) ∨
    ∃ j, i % N = π j ∧ u = sp j (len j - 1)
  conn : ∀ j, Q.ReachIn {v | ∀ k, v ≠ r k} (t ⟨0, by have := j.isLt; omega⟩) (t j)
lemma mod_add_ne {y a N : ℕ} (ha0 : 0 < a) (haN : a < N) : (y + a) % N ≠ y % N := by
  intro h
  have h' : Nat.ModEq N (y + a) (y + 0) := by simpa [Nat.ModEq] using h
  have := Nat.ModEq.add_left_cancel' y h'
  rw [Nat.ModEq, Nat.mod_eq_of_lt haN, Nat.zero_mod] at this
  omega
namespace RingHyp
variable {Q : PGraph V} {n : ℕ} [NeZero n] {t : Fin n → V} (Hr : RingHyp Q t)
public def c (j : Fin n) : V := Hr.r (Hr.π j)
public def w (j : Fin n) : V := Hr.sp j (Hr.len j - 1)
public def Pv (j : Fin n) : V := Hr.r (Hr.π j + Hr.N - 1)
public def Nx (j : Fin n) : V := Hr.r (Hr.π j + 1)
public def dd (j : Fin n) : ℕ :=
  if (j : ℕ) + 1 < n then Hr.π (finRotate n j) - Hr.π j else Hr.π (finRotate n j) + Hr.N - Hr.π j
lemma r_mod (i : ℕ) : Hr.r i = Hr.r (i % Hr.N) := by
  conv_lhs => rw [← Nat.mod_add_div i Hr.N]
  generalize i / Hr.N = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, Hr.r_per, ih]
lemma r_eq_iff {i i' : ℕ} : Hr.r i = Hr.r i' ↔ i % Hr.N = i' % Hr.N := by
  have hN : 0 < Hr.N := by have := Hr.hN; omega
  constructor
  · intro h
    rw [Hr.r_mod i, Hr.r_mod i'] at h
    exact Hr.r_inj _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) h
  · intro h; rw [Hr.r_mod i, Hr.r_mod i', h]
lemma π_inj : Function.Injective Hr.π := Hr.π_mono.injective
lemma c_nb (j : Fin n) (u : V) (h : Q.adj (Hr.c j) u) : u = Hr.Pv j ∨ u = Hr.Nx j ∨ u = Hr.w j := by
  rcases Hr.r_nb _ u h with h1 | h1 | ⟨j', hj', h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · rw [Nat.mod_eq_of_lt (Hr.π_lt j)] at hj'
    rw [← Hr.π_inj hj'] at h1
    exact Or.inr (Or.inr h1)
lemma adj_c_Nx (j : Fin n) : Q.adj (Hr.c j) (Hr.Nx j) := Hr.r_adj _
lemma adj_c_Pv (j : Fin n) : Q.adj (Hr.c j) (Hr.Pv j) := by
  have := Hr.r_adj (Hr.π j + Hr.N - 1)
  have e : Hr.π j + Hr.N - 1 + 1 = Hr.π j + Hr.N := by have := Hr.hN; omega
  rw [e, Hr.r_per] at this
  exact Q.adj_symm this
lemma adj_c_Pv' (i : ℕ) : Q.adj (Hr.r i) (Hr.r (i + Hr.N - 1)) := by
  have := Hr.r_adj (i + Hr.N - 1)
  have e : i + Hr.N - 1 + 1 = i + Hr.N := by have := Hr.hN; omega
  rw [e, Hr.r_per] at this
  exact Q.adj_symm this
lemma adj_w_c (j : Fin n) : Q.adj (Hr.w j) (Hr.c j) := by
  have := Hr.sp_adj j (Hr.len j - 1) (by have := Hr.len_pos j; omega)
  rw [Nat.sub_add_cancel (Hr.len_pos j), Hr.sp_len] at this
  exact this
lemma w_off (j : Fin n) (k : ℕ) : Hr.w j ≠ Hr.r k :=
  Hr.sp_off j _ (by have := Hr.len_pos j; omega) k
lemma Pv_ne_Nx (j : Fin n) : Hr.Pv j ≠ Hr.Nx j := by
  intro h
  rw [Pv, Nx, Hr.r_eq_iff] at h
  have hN := Hr.hN
  rw [show Hr.π j + Hr.N - 1 = (Hr.π j + 1) + (Hr.N - 2) by omega] at h
  exact mod_add_ne (y := Hr.π j + 1) (by omega) (by omega) h
lemma dd_pos (j : Fin n) : 1 ≤ Hr.dd j := by
  unfold dd
  have hv := Pairing.val_finRotate j
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h] at hv
    have : j < finRotate n j := by rw [Fin.lt_iff_val_lt_val, hv]; omega
    have := Hr.π_mono this
    omega
  · have := Hr.π_lt j; omega
lemma r_end (j : Fin n) : Hr.r (Hr.π j + Hr.dd j) = Hr.c (finRotate n j) := by
  unfold dd c
  have hv := Pairing.val_finRotate j
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h] at hv
    have : j < finRotate n j := by rw [Fin.lt_iff_val_lt_val, hv]; omega
    have := Hr.π_mono this
    congr 1; omega
  · have := Hr.π_lt j
    rw [show Hr.π j + (Hr.π (finRotate n j) + Hr.N - Hr.π j) = Hr.π (finRotate n j) + Hr.N by
      omega, Hr.r_per]
lemma r_end_pred (j : Fin n) : Hr.r (Hr.π j + Hr.dd j - 1) = Hr.Pv (finRotate n j) := by
  have h1 := Hr.dd_pos j
  unfold Pv
  rw [Hr.r_eq_iff]
  have e := Hr.r_end j
  unfold c at e
  rw [Hr.r_eq_iff] at e
  have hN := Hr.hN
  have : (Hr.π j + Hr.dd j - 1 + 1) % Hr.N = (Hr.π (finRotate n j) + Hr.N - 1 + 1) % Hr.N := by
    rw [show Hr.π j + Hr.dd j - 1 + 1 = Hr.π j + Hr.dd j by omega,
      show Hr.π (finRotate n j) + Hr.N - 1 + 1 = Hr.π (finRotate n j) + 1 * Hr.N by omega,
      Nat.add_mul_mod_self_right, e]
  rw [Nat.add_mod, Nat.add_mod (Hr.π (finRotate n j) + Hr.N - 1)] at this
  have hlt1 := Nat.mod_lt (Hr.π j + Hr.dd j - 1) (show 0 < Hr.N by omega)
  have hlt2 := Nat.mod_lt (Hr.π (finRotate n j) + Hr.N - 1) (show 0 < Hr.N by omega)
  have h1N : 1 % Hr.N = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1N] at this
  set a := (Hr.π j + Hr.dd j - 1) % Hr.N
  set b := (Hr.π (finRotate n j) + Hr.N - 1) % Hr.N
  by_cases ha : a + 1 < Hr.N <;> by_cases hb : b + 1 < Hr.N
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; omega
  · rw [Nat.mod_eq_of_lt ha, show b + 1 = Hr.N by omega, Nat.mod_self] at this; omega
  · rw [show a + 1 = Hr.N by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at this; omega
  · omega
lemma not_junction (j : Fin n) {k : ℕ} (hk0 : 0 < k) (hk : k < Hr.dd j) (j' : Fin n) :
    (Hr.π j + k) % Hr.N ≠ Hr.π j' := by
  intro h
  have hv := Pairing.val_finRotate j
  have hlt := Hr.π_lt j
  unfold dd at hk
  split_ifs at hk with hj
  · rw [Nat.mod_eq_of_lt hj] at hv
    have hjn : j < finRotate n j := by rw [Fin.lt_iff_val_lt_val, hv]; omega
    have hπn := Hr.π_lt (finRotate n j)
    rw [Nat.mod_eq_of_lt (by omega)] at h
    have h1 : j < j' := Hr.π_mono.lt_iff_lt.1 (by omega)
    have h2 : j' < finRotate n j := Hr.π_mono.lt_iff_lt.1 (by omega)
    rw [Fin.lt_iff_val_lt_val] at h1 h2
    omega
  · have hjl : (j : ℕ) = n - 1 := by have := j.isLt; omega
    have hv0 : ((finRotate n j : Fin n) : ℕ) = 0 := by
      rw [hv, hjl, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)), Nat.mod_self]
    by_cases hp : Hr.π j + k < Hr.N
    · rw [Nat.mod_eq_of_lt hp] at h
      have h1 : j < j' := Hr.π_mono.lt_iff_lt.1 (by omega)
      rw [Fin.lt_iff_val_lt_val] at h1
      have := j'.isLt; omega
    · have hπ0 := Hr.π_lt (finRotate n j)
      have e : (Hr.π j + k) % Hr.N = Hr.π j + k - Hr.N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e] at h
      have h1 : j' < finRotate n j := Hr.π_mono.lt_iff_lt.1 (by omega)
      rw [Fin.lt_iff_val_lt_val, hv0] at h1
      omega
lemma arc (j : Fin n) : Q.DartOnFace (Hr.c j) (Hr.Nx j) (Hr.Pv (finRotate n j)) (Hr.c (finRotate n j)) := by
  have hd := Hr.dd_pos j
  have hN := Hr.hN
  have hw := walk_deg2 Q (fun k => Hr.r (Hr.π j + k)) (Hr.dd j) hd
    (fun i _ => by
      show Q.adj (Hr.r (Hr.π j + i)) (Hr.r (Hr.π j + (i + 1)))
      rw [← Nat.add_assoc]; exact Hr.r_adj _)
    (fun i hi0 hi => by
      refine ⟨?_, fun u hu => ?_⟩
      · show Hr.r (Hr.π j + (i - 1)) ≠ Hr.r (Hr.π j + (i + 1))
        intro h
        rw [Hr.r_eq_iff, show Hr.π j + (i + 1) = (Hr.π j + (i - 1)) + 2 by omega] at h
        exact mod_add_ne (by omega) (by omega) h.symm
      · show u = Hr.r (Hr.π j + (i - 1)) ∨ u = Hr.r (Hr.π j + (i + 1))
        rcases Hr.r_nb _ u hu with h1 | h1 | ⟨j', hj', -⟩
        · left
          rw [h1, show Hr.π j + i + Hr.N - 1 = Hr.π j + (i - 1) + Hr.N by omega, Hr.r_per]
        · right; rw [h1, Nat.add_assoc]
        · exact absurd hj' (Hr.not_junction j hi0 hi j'))
  have e1 : Hr.r (Hr.π j + 0) = Hr.c j := by simp [c]
  have e2 : Hr.r (Hr.π j + 1) = Hr.Nx j := rfl
  have e3 : Hr.r (Hr.π j + (Hr.dd j - 1)) = Hr.Pv (finRotate n j) := by
    rw [← Hr.r_end_pred j]; congr 1; omega
  have e4 : Hr.r (Hr.π j + Hr.dd j) = Hr.c (finRotate n j) := Hr.r_end j
  rw [e1, e2, e3, e4] at hw
  exact hw
lemma spoke_fwd (j : Fin n) : Q.DartOnFace (t j) (Hr.sp j 1) (Hr.w j) (Hr.c j) := by
  have := walk_deg2 Q (Hr.sp j) (Hr.len j) (Hr.len_pos j) (fun i hi => Hr.sp_adj j i hi)
    (fun i hi0 hi => Hr.sp_int j i hi0 hi)
  rwa [Hr.sp_zero, Hr.sp_len] at this
lemma spoke_bwd (j : Fin n) : Q.DartOnFace (Hr.c j) (Hr.w j) (Hr.sp j 1) (t j) := by
  have hl := Hr.len_pos j
  have hw := walk_deg2 Q (fun k => Hr.sp j (Hr.len j - k)) (Hr.len j) hl
    (fun i hi => by
      show Q.adj (Hr.sp j (Hr.len j - i)) (Hr.sp j (Hr.len j - (i + 1)))
      have := Hr.sp_adj j (Hr.len j - (i + 1)) (by omega)
      rw [show Hr.len j - (i + 1) + 1 = Hr.len j - i by omega] at this
      exact Q.adj_symm this)
    (fun i hi0 hi => by
      obtain ⟨hne, hnb⟩ := Hr.sp_int j (Hr.len j - i) (by omega) (by omega)
      have e1 : Hr.len j - (i - 1) = Hr.len j - i + 1 := by omega
      have e2 : Hr.len j - (i + 1) = Hr.len j - i - 1 := by omega
      refine ⟨?_, fun u hu => ?_⟩
      · show Hr.sp j (Hr.len j - (i - 1)) ≠ Hr.sp j (Hr.len j - (i + 1))
        rw [e1, e2]; exact hne.symm
      · show u = Hr.sp j (Hr.len j - (i - 1)) ∨ u = Hr.sp j (Hr.len j - (i + 1))
        rw [e1, e2]
        rcases hnb u hu with h | h
        · exact Or.inr h
        · exact Or.inl h)
  have e1 : Hr.sp j (Hr.len j - 0) = Hr.c j := by rw [Nat.sub_zero, Hr.sp_len]; rfl
  have e2 : Hr.sp j (Hr.len j - 1) = Hr.w j := rfl
  have e3 : Hr.sp j (Hr.len j - (Hr.len j - 1)) = Hr.sp j 1 := by congr 1; omega
  have e4 : Hr.sp j (Hr.len j - Hr.len j) = t j := by rw [Nat.sub_self, Hr.sp_zero]
  rw [e1, e2, e3, e4] at hw
  exact hw
lemma rot_c_cases (j : Fin n) :
    (Q.rot (Hr.c j) (Hr.w j) = Hr.Nx j ∧ Q.rot (Hr.c j) (Hr.Nx j) = Hr.Pv j ∧
      Q.rot (Hr.c j) (Hr.Pv j) = Hr.w j) ∨
    (Q.rot (Hr.c j) (Hr.w j) = Hr.Pv j ∧ Q.rot (Hr.c j) (Hr.Pv j) = Hr.Nx j ∧
      Q.rot (Hr.c j) (Hr.Nx j) = Hr.w j) :=
  rot_deg3 Q (Q.adj_symm (Hr.adj_w_c j)) (Hr.adj_c_Nx j) (Hr.adj_c_Pv j)
    (Hr.w_off j _) (Hr.w_off j _) (Hr.Pv_ne_Nx j).symm
    (fun u hu => by
      rcases Hr.c_nb j u hu with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h)
theorem face_of_plus (hplus : ∀ j, Q.rot (Hr.c j) (Hr.w j) = Hr.Nx j) (j : Fin n) :
    Q.DartOnFace (t j) (Hr.sp j 1) (Hr.sp (finRotate n j) 1) (t (finRotate n j)) := by
  set jn := finRotate n j
  have h1 := Hr.spoke_fwd j
  have h2 : Q.DartOnFace (Hr.w j) (Hr.c j) (Hr.c j) (Hr.Nx j) := ⟨1, by
    show (Hr.c j, Q.rot (Hr.c j) (Hr.w j)) = _; rw [hplus j]⟩
  have h3 := Hr.arc j
  have hP : Q.rot (Hr.c jn) (Hr.Pv jn) = Hr.w jn := by
    rcases Hr.rot_c_cases jn with h | h
    · exact h.2.2
    · exact absurd (h.1.symm.trans (hplus jn)) (Hr.Pv_ne_Nx jn)
  have h4 : Q.DartOnFace (Hr.Pv jn) (Hr.c jn) (Hr.c jn) (Hr.w jn) := ⟨1, by
    show (Hr.c jn, Q.rot (Hr.c jn) (Hr.Pv jn)) = _; rw [hP]⟩
  have h5 := Hr.spoke_bwd jn
  exact Q.dartOnFace_trans h1 (Q.dartOnFace_trans h2 (Q.dartOnFace_trans h3
    (Q.dartOnFace_trans h4 h5)))
public def ringE (u v : V) : Prop :=
  ∃ i, i < Hr.N ∧ ((u = Hr.r i ∧ v = Hr.r (i + 1)) ∨ (u = Hr.r (i + 1) ∧ v = Hr.r i))
lemma ringE_symm {u v : V} (h : Hr.ringE u v) : Hr.ringE v u := by
  obtain ⟨i, hi, h | h⟩ := h
  · exact ⟨i, hi, Or.inr ⟨h.2, h.1⟩⟩
  · exact ⟨i, hi, Or.inl ⟨h.2, h.1⟩⟩
lemma ringE_adj {u v : V} (h : Hr.ringE u v) : Q.adj u v := by
  obtain ⟨i, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact Hr.r_adj i
  · exact Q.adj_symm (Hr.r_adj i)
lemma ringE_left {u v : V} (h : Hr.ringE u v) : ∃ k, u = Hr.r k := by
  obtain ⟨i, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · exact ⟨i, rfl⟩
  · exact ⟨i + 1, rfl⟩
lemma ringE_Pv_c (j : Fin n) : Hr.ringE (Hr.Pv j) (Hr.c j) := by
  have hN := Hr.hN
  refine ⟨(Hr.π j + Hr.N - 1) % Hr.N, Nat.mod_lt _ (by omega), Or.inl ⟨?_, ?_⟩⟩
  · rw [Pv, Hr.r_mod (Hr.π j + Hr.N - 1)]
  · rw [c, Hr.r_eq_iff]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show Hr.π j + Hr.N - 1 + 1 = Hr.π j + 1 * Hr.N by omega, Nat.add_mul_mod_self_right]
lemma ringE_even (v : V) : Even ((Q.verts.filter fun u => Hr.ringE v u).card) := by
  have hN := Hr.hN
  by_cases hv : ∃ i₀, i₀ < Hr.N ∧ v = Hr.r i₀
  · obtain ⟨i₀, hi₀, rfl⟩ := hv
    have hset : (Q.verts.filter fun u => Hr.ringE (Hr.r i₀) u) =
        {Hr.r (i₀ + Hr.N - 1), Hr.r (i₀ + 1)} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, i, hi, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · right
          rw [Hr.r_eq_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi₀] at h1
          rw [← h1]
        · left
          rw [Hr.r_eq_iff, Nat.mod_eq_of_lt hi₀] at h1
          rw [Hr.r_eq_iff, Nat.mod_eq_of_lt hi]
          by_cases hlt : i + 1 < Hr.N
          · rw [Nat.mod_eq_of_lt hlt] at h1
            rw [h1, show i + 1 + Hr.N - 1 = i + 1 * Hr.N by omega, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt hi]
          · rw [show i + 1 = Hr.N by omega, Nat.mod_self] at h1
            rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
      · rintro (rfl | rfl)
        · refine ⟨Q.adj_mem' (Hr.adj_c_Pv' i₀), ?_⟩
          exact Hr.ringE_symm ⟨(i₀ + Hr.N - 1) % Hr.N, Nat.mod_lt _ (by omega), Or.inl
            ⟨Hr.r_mod _, by rw [Hr.r_eq_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i₀ + Hr.N - 1 + 1 = i₀ + 1 * Hr.N by omega, Nat.add_mul_mod_self_right]⟩⟩
        · exact ⟨Q.adj_mem' (Hr.r_adj i₀), i₀, hi₀, Or.inl ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair]
    · exact even_two
    · intro h
      rw [Hr.r_eq_iff, show i₀ + Hr.N - 1 = (i₀ + 1) + (Hr.N - 2) by omega] at h
      exact mod_add_ne (y := i₀ + 1) (by omega) (by omega) h
  · push_neg at hv
    have : (Q.verts.filter fun u => Hr.ringE v u) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h
      obtain ⟨k, hk⟩ := Hr.ringE_left h
      rw [Hr.r_mod k] at hk
      exact hv _ (Nat.mod_lt _ (by omega)) hk
    rw [this]; exact ⟨0, rfl⟩
public def Plus (j : Fin n) : Prop := Q.rot (Hr.c j) (Hr.w j) = Hr.Nx j
lemma reach_spoke (j : Fin n) (i : ℕ) (hi : i < Hr.len j) :
    Q.ReachIn {v | ∀ k, v ≠ Hr.r k} (t j) (Hr.sp j i) := by
  induction i with
  | zero => rw [Hr.sp_zero]; exact Relation.ReflTransGen.refl
  | succ i ih =>
    refine (ih (by omega)).tail ⟨Hr.sp_adj j i (by omega), Hr.sp_off j i (by omega),
      Hr.sp_off j (i + 1) hi⟩
lemma iterate_reach (j j' : Fin n) : ∃ m : ℕ, (finRotate n ^ m) j = j' := by
  refine ⟨(j'.val + (n - j.val)) % n, ?_⟩
  apply Fin.ext
  rw [Pairing.val_rot]
  rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_comm j.val j'.val, Nat.add_assoc,
    Nat.add_sub_cancel' j.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt j'.isLt]
theorem plus_or_minus : (∀ j, Hr.Plus j) ∨ (∀ j, Q.rot (Hr.c j) (Hr.w j) = Hr.Pv j) := by
  obtain ⟨s, hface, hflip⟩ := Q.jordan Hr.ringE (fun h => Hr.ringE_symm h) (fun h => Hr.ringE_adj h)
    Hr.ringE_even
  have hnr : ∀ {v u}, (∀ k, v ≠ Hr.r k) → Q.adj v u → s v u = s u v := by
    intro v u hv h
    by_contra hne
    obtain ⟨k, hk⟩ := Hr.ringE_left ((hflip h).1 hne)
    exact hv k hk
  have hrot : ∀ {v u u'}, (∀ k, v ≠ Hr.r k) → Q.adj v u → Q.adj v u' → s v u = s v u' := by
    intro v u u' hv hu hu'
    obtain ⟨m, hm⟩ := Q.rot_orbit hu hu'
    rw [← hm]
    clear hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ih, Function.iterate_succ_apply']
      have hx := Q.rot_iterate_adj hu m
      rw [hface (Q.adj_symm hx), hnr hv hx]
  have hreach : ∀ {a b ua ub}, Q.ReachIn {v | ∀ k, v ≠ Hr.r k} a b → (∀ k, a ≠ Hr.r k) →
      Q.adj a ua → Q.adj b ub → s a ua = s b ub := by
    intro a b ua ub hab ha hua hub
    induction hab generalizing ub with
    | refl => exact hrot ha hua hub
    | @tail x y _ hxy ih =>
      rw [ih hxy.1, hnr hxy.2.1 hxy.1]
      exact hrot hxy.2.2 (Q.adj_symm hxy.1) hub
  set j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ with hj₀
  have ht0 : ∀ k, t j₀ ≠ Hr.r k := by
    intro k h
    have := Hr.sp_off j₀ 0 (by have := Hr.len_pos j₀; omega) k
    rw [Hr.sp_zero] at this; exact this h
  have hadj0 : Q.adj (t j₀) (Hr.sp j₀ 1) := by
    have := Hr.sp_adj j₀ 0 (by have := Hr.len_pos j₀; omega); rwa [Hr.sp_zero] at this
  have hκ : ∀ j, s (Hr.w j) (Hr.c j) = s (t j₀) (Hr.sp j₀ 1) := by
    intro j
    have h1 : Q.ReachIn {v | ∀ k, v ≠ Hr.r k} (t j₀) (Hr.w j) := by
      have := Hr.conn j
      refine this.trans (Hr.reach_spoke j _ (by have := Hr.len_pos j; omega))
    exact (hreach h1 ht0 hadj0 (Hr.adj_w_c j)).symm
  have hprop : ∀ j, Hr.Plus j → Hr.Plus (finRotate n j) := by
    intro j hj
    by_contra hn
    set jn := finRotate n j
    have h1 : s (Hr.c j) (Hr.Nx j) = s (t j₀) (Hr.sp j₀ 1) := by
      have := hface (Hr.adj_w_c j)
      unfold Plus at hj
      rw [hj] at this
      rw [this, hκ j]
    have h2 : s (Hr.Pv jn) (Hr.c jn) = s (t j₀) (Hr.sp j₀ 1) := by
      rw [side_dartOnFace Q hface (Hr.adj_c_Nx j) (Hr.arc j), h1]
    have h3 : s (Hr.c jn) (Hr.Pv jn) = s (t j₀) (Hr.sp j₀ 1) := by
      rcases Hr.rot_c_cases jn with h | h
      · exact absurd h.1 hn
      · have := hface (Hr.adj_w_c jn)
        rw [h.1] at this
        rw [this, hκ jn]
    have := (hflip (Q.adj_symm (Hr.adj_c_Pv jn))).2 (Hr.ringE_Pv_c jn)
    rw [h2, h3] at this
    exact this rfl
  have hall : ∀ j m, Hr.Plus j → Hr.Plus ((finRotate n ^ m) j) := by
    intro j m hj
    induction m with
    | zero => simpa using hj
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hprop _ ih
  by_cases hp : Hr.Plus j₀
  · left
    intro j
    obtain ⟨m, hm⟩ := iterate_reach j₀ j
    rw [← hm]; exact hall j₀ m hp
  · right
    intro j
    rcases Hr.rot_c_cases j with h | h
    · exfalso
      obtain ⟨m, hm⟩ := iterate_reach j j₀
      exact hp (hm ▸ hall j m h.1)
    · exact h.1
public def toMirror : RingHyp Q.mirror t := { Hr with }
theorem exists_face : ∃ Q' : PGraph V, Q'.verts = Q.verts ∧ Q'.adj = Q.adj ∧
    ∀ j, Q'.DartOnFace (t j) (Hr.sp j 1) (Hr.sp (finRotate n j) 1) (t (finRotate n j)) := by
  rcases Hr.plus_or_minus with h | h
  · exact ⟨Q, rfl, rfl, Hr.face_of_plus h⟩
  · refine ⟨Q.mirror, rfl, rfl, ?_⟩
    have hm : ∀ j, Q.mirror.rot (Hr.toMirror.c j) (Hr.toMirror.w j) = Hr.toMirror.Nx j := by
      intro j
      show Q.rotInv (Hr.c j) (Hr.w j) = Hr.Nx j
      rcases Hr.rot_c_cases j with h' | h'
      · exact absurd (h'.1.symm.trans (h j)) (Hr.Pv_ne_Nx j).symm
      · rw [← h'.2.2, Q.rotInv_rot (Hr.adj_c_Nx j)]
    exact Hr.toMirror.face_of_plus hm
end RingHyp
end FiveDisc
end GNW
end

-- === MOD 243: GNW.TorusFiveDiscShape ===
section
open Classical
namespace GNW.Five
open GNW GNW.FiveDisc
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
namespace CoverFrame
variable (Fr : CoverFrame Rg G)
public noncomputable def base (i : ℤ) : Rg.X := Classical.choose (Fr.exists_up i)
lemma row_base (i : ℤ) : Rg.row (Fr.base i) = i :=
  (Classical.choose_spec (Classical.choose_spec (Fr.exists_up i))).1
end CoverFrame
public structure Shape (Fr : CoverFrame Rg G) where
  r₁ : ℤ
  h : ℕ
  hh : 1 ≤ h
  p : ℤ → Rg.X
  q : ℤ → Rg.X
  eb : Rg.X
  et : Rg.X
  be : Bool
  te : Bool
  R : Finset Rg.X
  hp : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (p i) = i
  hq : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (q i) = i
  hpq : ∀ i, r₁ ≤ i → i < r₁ + h → 0 < Rg.dist (p i) (q i)
  heb : Rg.row eb = r₁ - 1
  het : Rg.row et = r₁ + h
  hR : ∀ u, u ∈ R ↔ (be = true ∧ u = eb) ∨ (te = true ∧ u = et) ∨ (r₁ ≤ Rg.row u ∧
    Rg.row u < r₁ + h ∧ 0 ≤ Rg.dist (p (Rg.row u)) u ∧ 0 ≤ Rg.dist u (q (Rg.row u)))
  conn : ∀ u ∈ R, ∀ w ∈ R, Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ Fr.adj a b) u w
namespace Shape
variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)
public def mid (e : ℕ) : ℤ := Sh.r₁ - 1 + e
public noncomputable def refL (i : ℤ) : Rg.X :=
  if Sh.r₁ ≤ i ∧ i < Sh.r₁ + Sh.h then Sh.p i else if i = Sh.r₁ - 1 then Sh.eb
  else if i = Sh.r₁ + Sh.h then Sh.et else Fr.base i
lemma row_refL (i : ℤ) : Rg.row (Sh.refL i) = i := by
  unfold refL
  split_ifs with h1 h2 h3
  · exact Sh.hp i h1.1 h1.2
  · rw [Sh.heb, h2]
  · rw [Sh.het, h3]
  · exact Fr.row_base i
public noncomputable def leftE : ℕ → Rg.X × Rg.X
  | 0 => Classical.choose (Fr.exists_far_left (Sh.r₁ - 2) (Fr.base (Sh.r₁ - 2))
      (Sh.refL (Sh.r₁ - 1)))
  | k + 1 => Classical.choose (Fr.exists_far_left (Sh.r₁ - 1 + k) (leftE k).2
      (Sh.refL (Sh.r₁ + k)))
lemma leftE_zero : Sh.leftE 0 = Classical.choose (Fr.exists_far_left (Sh.r₁ - 2)
    (Fr.base (Sh.r₁ - 2)) (Sh.refL (Sh.r₁ - 1))) := by rw [leftE]
lemma leftE_succ (k : ℕ) : Sh.leftE (k + 1) = Classical.choose (Fr.exists_far_left
    (Sh.r₁ - 1 + k) (Sh.leftE k).2 (Sh.refL (Sh.r₁ + k))) := by rw [leftE]
lemma leftE_spec (k : ℕ) : Rg.row (Sh.leftE k).1 = Sh.r₁ - 2 + k ∧
    Rg.row (Sh.leftE k).2 = Sh.r₁ - 1 + k ∧ Fr.adj (Sh.leftE k).1 (Sh.leftE k).2 ∧
    0 < Rg.dist (Sh.leftE k).2 (Sh.refL (Sh.r₁ - 1 + k)) := by
  induction k with
  | zero =>
    have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 2) (Fr.base (Sh.r₁ - 2))
      (Sh.refL (Sh.r₁ - 1)))
    rw [leftE_zero]
    refine ⟨by rw [this.1]; simp, by rw [this.2.1]; ring, this.2.2.1, ?_⟩
    have h := this.2.2.2.2 (by rw [row_refL]; ring)
    simpa using h
  | succ k ih =>
    have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 1 + k) (Sh.leftE k).2
      (Sh.refL (Sh.r₁ + k)))
    rw [leftE_succ]
    refine ⟨?_, ?_, this.2.2.1, ?_⟩
    · rw [this.1]; push_cast; ring
    · rw [this.2.1]; push_cast; ring
    · have h := this.2.2.2.2 (by rw [row_refL]; ring)
      convert h using 3
      push_cast; ring
lemma leftE_lo (k : ℕ) : 0 ≤ Rg.dist (Sh.leftE (k + 1)).1 (Sh.leftE k).2 := by
  have := Classical.choose_spec (Fr.exists_far_left (Sh.r₁ - 1 + k) (Sh.leftE k).2
    (Sh.refL (Sh.r₁ + k)))
  rw [leftE_succ]
  exact this.2.2.2.1 (Sh.leftE_spec k).2.1
public noncomputable def refR (i : ℤ) : Rg.X :=
  if Sh.r₁ ≤ i ∧ i < Sh.r₁ + Sh.h then Sh.q i else if i = Sh.r₁ - 1 then Sh.eb
  else if i = Sh.r₁ + Sh.h then Sh.et else if i = Sh.r₁ + Sh.h + 1 then (Sh.leftE (Sh.h + 2)).2
  else Fr.base i
lemma row_refR (i : ℤ) : Rg.row (Sh.refR i) = i := by
  unfold refR
  split_ifs with h1 h2 h3 h4
  · exact Sh.hq i h1.1 h1.2
  · rw [Sh.heb, h2]
  · rw [Sh.het, h3]
  · rw [(Sh.leftE_spec _).2.1, h4]; push_cast; ring
  · exact Fr.row_base i
public noncomputable def rightE : ℕ → Rg.X × Rg.X
  | 0 => Classical.choose (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1 (Sh.refR (Sh.r₁ - 1)))
  | k + 1 => Classical.choose (Fr.exists_far_right (Sh.r₁ - 1 + k) (rightE k).2
      (Sh.refR (Sh.r₁ + k)))
lemma rightE_zero : Sh.rightE 0 = Classical.choose (Fr.exists_far_right (Sh.r₁ - 2)
    (Sh.leftE 0).1 (Sh.refR (Sh.r₁ - 1))) := by rw [rightE]
lemma rightE_succ (k : ℕ) : Sh.rightE (k + 1) = Classical.choose (Fr.exists_far_right
    (Sh.r₁ - 1 + k) (Sh.rightE k).2 (Sh.refR (Sh.r₁ + k))) := by rw [rightE]
lemma rightE_spec (k : ℕ) : Rg.row (Sh.rightE k).1 = Sh.r₁ - 2 + k ∧
    Rg.row (Sh.rightE k).2 = Sh.r₁ - 1 + k ∧ Fr.adj (Sh.rightE k).1 (Sh.rightE k).2 ∧
    0 < Rg.dist (Sh.refR (Sh.r₁ - 1 + k)) (Sh.rightE k).2 := by
  induction k with
  | zero =>
    have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1
      (Sh.refR (Sh.r₁ - 1)))
    rw [rightE_zero]
    refine ⟨by rw [this.1]; simp, by rw [this.2.1]; ring, this.2.2.1, ?_⟩
    have h := this.2.2.2.2 (by rw [row_refR]; ring)
    simpa using h
  | succ k ih =>
    have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 1 + k) (Sh.rightE k).2
      (Sh.refR (Sh.r₁ + k)))
    rw [rightE_succ]
    refine ⟨?_, ?_, this.2.2.1, ?_⟩
    · rw [this.1]; push_cast; ring
    · rw [this.2.1]; push_cast; ring
    · have h := this.2.2.2.2 (by rw [row_refR]; ring)
      convert h using 3
      push_cast; ring
lemma rightE_lo0 : 0 ≤ Rg.dist (Sh.leftE 0).1 (Sh.rightE 0).1 := by
  have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 2) (Sh.leftE 0).1
    (Sh.refR (Sh.r₁ - 1)))
  rw [rightE_zero]
  exact this.2.2.2.1 (by rw [(Sh.leftE_spec 0).1]; simp)
lemma rightE_lo (k : ℕ) : 0 ≤ Rg.dist (Sh.rightE k).2 (Sh.rightE (k + 1)).1 := by
  have := Classical.choose_spec (Fr.exists_far_right (Sh.r₁ - 1 + k) (Sh.rightE k).2
    (Sh.refR (Sh.r₁ + k)))
  rw [rightE_succ]
  exact this.2.2.2.1 (Sh.rightE_spec k).2.1
lemma refL_eb : Sh.refL (Sh.r₁ - 1) = Sh.eb := by
  unfold refL; rw [if_neg (by omega), if_pos rfl]
lemma refR_eb : Sh.refR (Sh.r₁ - 1) = Sh.eb := by
  unfold refR; rw [if_neg (by omega), if_pos rfl]
lemma refL_et : Sh.refL (Sh.r₁ + Sh.h) = Sh.et := by
  unfold refL; rw [if_neg (by omega), if_neg (by have := Sh.hh; omega), if_pos rfl]
lemma refR_et : Sh.refR (Sh.r₁ + Sh.h) = Sh.et := by
  unfold refR; rw [if_neg (by omega), if_neg (by have := Sh.hh; omega), if_pos rfl]
lemma refL_p {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) : Sh.refL i = Sh.p i := by
  unfold refL; rw [if_pos ⟨h1, h2⟩]
lemma refR_q {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) : Sh.refR i = Sh.q i := by
  unfold refR; rw [if_pos ⟨h1, h2⟩]
lemma refL_refR (e : ℕ) (he : e ≤ Sh.h + 1) :
    0 ≤ Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  unfold mid
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [show Sh.r₁ - 1 + ((0 : ℕ) : ℤ) = Sh.r₁ - 1 by simp, refL_eb, refR_eb, RowGraph.dist_self]
  · by_cases hle : e ≤ Sh.h
    · rw [Sh.refL_p (by omega) (by omega), Sh.refR_q (by omega) (by omega)]
      exact (Sh.hpq _ (by omega) (by omega)).le
    · rw [show Sh.r₁ - 1 + (e : ℤ) = Sh.r₁ + Sh.h by omega, refL_et, refR_et, RowGraph.dist_self]
lemma mid_row_refL (e : ℕ) : Rg.row (Sh.refL (Sh.mid e)) = Sh.mid e := Sh.row_refL _
lemma hi_lt (e : ℕ) : 0 < Rg.dist (Sh.leftE e).2 (Sh.refL (Sh.mid e)) := (Sh.leftE_spec e).2.2.2
lemma refR_lt (e : ℕ) : 0 < Rg.dist (Sh.refR (Sh.mid e)) (Sh.rightE e).2 := (Sh.rightE_spec e).2.2.2
public noncomputable def piece (k : ℕ) : List Rg.X :=
  if k ≤ Sh.h + 1 then Rg.rpList (Sh.leftE k).2 (Sh.leftE (k + 1)).1
  else if k = Sh.h + 2 then Rg.rpList (Sh.leftE (Sh.h + 2)).2 (Sh.rightE (Sh.h + 2)).2
  else if k ≤ 2 * Sh.h + 4 then Rg.rpList (Sh.rightE (2 * Sh.h + 5 - k)).1
    (Sh.rightE (2 * Sh.h + 4 - k)).2
  else Rg.rpList (Sh.rightE 0).1 (Sh.leftE 0).1
public noncomputable def ringL : List Rg.X := catUpTo Sh.piece (2 * Sh.h + 6)
lemma piece_ne_nil (k : ℕ) : Sh.piece k ≠ [] := by
  unfold piece; split_ifs <;> exact RowGraph.rpList_ne_nil _ _
lemma mem_piece_left {k : ℕ} (hk : k ≤ Sh.h + 1) {x : Rg.X} (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.mid k ∧ 0 ≤ Rg.dist x (Sh.leftE k).2 := by
  unfold piece at hx
  rw [if_pos hk] at hx
  have hr : Rg.row (Sh.leftE k).2 = Rg.row (Sh.leftE (k + 1)).1 := by
    rw [(Sh.leftE_spec k).2.1, (Sh.leftE_spec (k + 1)).1]; push_cast; ring
  obtain ⟨hxr, hd⟩ := (RowGraph.mem_rp_iff hr x).1 ((RowGraph.mem_rpList _ _ x).1 hx)
  have hlo := Sh.leftE_lo k
  have hanti := RowGraph.dist_antisymm hr
  have hanti2 := RowGraph.dist_antisymm (g := (Sh.leftE k).2) (h := x) hxr.symm
  refine ⟨by rw [hxr, (Sh.leftE_spec k).2.1]; rfl, ?_⟩
  omega
lemma mem_piece_right {k : ℕ} (hk1 : Sh.h + 3 ≤ k) (hk2 : k ≤ 2 * Sh.h + 4) {x : Rg.X}
    (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.mid (2 * Sh.h + 4 - k) ∧ 0 ≤ Rg.dist (Sh.rightE (2 * Sh.h + 4 - k)).2 x := by
  unfold piece at hx
  rw [if_neg (by omega), if_neg (by omega), if_pos hk2] at hx
  have he : 2 * Sh.h + 5 - k = (2 * Sh.h + 4 - k) + 1 := by omega
  rw [he] at hx
  set e := 2 * Sh.h + 4 - k
  have hr : Rg.row (Sh.rightE (e + 1)).1 = Rg.row (Sh.rightE e).2 := by
    rw [(Sh.rightE_spec e).2.1, (Sh.rightE_spec (e + 1)).1]; push_cast; ring
  obtain ⟨hxr, hd⟩ := (RowGraph.mem_rp_iff hr x).1 ((RowGraph.mem_rpList _ _ x).1 hx)
  have hlo := Sh.rightE_lo e
  have hanti := RowGraph.dist_antisymm hr
  have hsum := RowGraph.dist_add (g := (Sh.rightE e).2) (h := (Sh.rightE (e + 1)).1) (h' := x)
    hr.symm hxr.symm
  refine ⟨by rw [hxr, (Sh.rightE_spec (e + 1)).1]; unfold mid; push_cast; ring, ?_⟩
  omega
lemma mem_piece_top {x : Rg.X} (hx : x ∈ Sh.piece (Sh.h + 2)) : Rg.row x = Sh.r₁ + Sh.h + 1 := by
  unfold piece at hx
  rw [if_neg (by omega), if_pos rfl] at hx
  obtain ⟨o, -, rfl⟩ := (RowGraph.mem_rpList _ _ x).1 hx
  rw [RowGraph.row_rp, (Sh.leftE_spec _).2.1]; push_cast; ring
lemma mem_piece_bot {x : Rg.X} (hx : x ∈ Sh.piece (2 * Sh.h + 5)) : Rg.row x = Sh.r₁ - 2 := by
  unfold piece at hx
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hx
  obtain ⟨o, -, rfl⟩ := (RowGraph.mem_rpList _ _ x).1 hx
  rw [RowGraph.row_rp, (Sh.rightE_spec 0).1]; simp
lemma mem_ringL_mid {x : Rg.X} (hx : x ∈ Sh.ringL) {e : ℕ} (he : e ≤ Sh.h + 1)
    (hr : Rg.row x = Sh.mid e) :
    0 ≤ Rg.dist x (Sh.leftE e).2 ∨ 0 ≤ Rg.dist (Sh.rightE e).2 x := by
  obtain ⟨k, hk, hxk⟩ := (mem_catUpTo Sh.piece).1 hx
  by_cases h1 : k ≤ Sh.h + 1
  · obtain ⟨hr', hd⟩ := Sh.mem_piece_left h1 hxk
    have : k = e := by unfold mid at hr hr'; omega
    subst this; exact Or.inl hd
  · by_cases h2 : k = Sh.h + 2
    · subst h2
      have := Sh.mem_piece_top hxk
      unfold mid at hr; omega
    · by_cases h3 : k ≤ 2 * Sh.h + 4
      · obtain ⟨hr', hd⟩ := Sh.mem_piece_right (by omega) h3 hxk
        have : 2 * Sh.h + 4 - k = e := by unfold mid at hr hr'; omega
        rw [this] at hd; exact Or.inr hd
      · have : k = 2 * Sh.h + 5 := by omega
        subst this
        have := Sh.mem_piece_bot hxk
        unfold mid at hr; omega
lemma mem_ringL_row {x : Rg.X} (hx : x ∈ Sh.ringL) :
    Sh.r₁ - 2 ≤ Rg.row x ∧ Rg.row x ≤ Sh.r₁ + Sh.h + 1 := by
  obtain ⟨k, hk, hxk⟩ := (mem_catUpTo Sh.piece).1 hx
  by_cases h1 : k ≤ Sh.h + 1
  · have := (Sh.mem_piece_left h1 hxk).1; unfold mid at this; omega
  · by_cases h2 : k = Sh.h + 2
    · subst h2; have := Sh.mem_piece_top hxk; omega
    · by_cases h3 : k ≤ 2 * Sh.h + 4
      · have := (Sh.mem_piece_right (by omega) h3 hxk).1; unfold mid at this; omega
      · have : k = 2 * Sh.h + 5 := by omega
        subst this; have := Sh.mem_piece_bot hxk; omega
lemma mem_R {u : Rg.X} (hu : u ∈ Sh.R) : ∃ e, e ≤ Sh.h + 1 ∧ Rg.row u = Sh.mid e ∧
    0 ≤ Rg.dist (Sh.refL (Sh.mid e)) u ∧ 0 ≤ Rg.dist u (Sh.refR (Sh.mid e)) := by
  have hh := Sh.hh
  rcases (Sh.hR u).1 hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨0, by omega, by rw [Sh.heb]; unfold mid; simp, ?_, ?_⟩
    · unfold refL mid
      rw [if_neg (by push_cast; omega), if_pos (by push_cast; ring), RowGraph.dist_self]
    · unfold refR mid
      rw [if_neg (by push_cast; omega), if_pos (by push_cast; ring), RowGraph.dist_self]
  · refine ⟨Sh.h + 1, le_refl _, by rw [Sh.het]; unfold mid; push_cast; ring, ?_, ?_⟩
    · unfold refL mid
      rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_pos (by push_cast; ring),
        RowGraph.dist_self]
    · unfold refR mid
      rw [if_neg (by push_cast; omega), if_neg (by push_cast; omega), if_pos (by push_cast; ring),
        RowGraph.dist_self]
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = Rg.row u - Sh.r₁ + 1 := ⟨(Rg.row u - Sh.r₁ + 1).toNat,
      Int.toNat_of_nonneg (by omega)⟩
    have hm : Sh.mid e = Rg.row u := by unfold mid; omega
    refine ⟨e, by omega, hm.symm, ?_, ?_⟩
    · unfold refL; rw [hm, if_pos ⟨h1, h2⟩]; exact h3
    · unfold refR; rw [hm, if_pos ⟨h1, h2⟩]; exact h4
lemma ringL_disj_R {x : Rg.X} (hx : x ∈ Sh.ringL) (hR : x ∈ Sh.R) : False := by
  obtain ⟨e, he, hr, h1, h2⟩ := Sh.mem_R hR
  have hrL := Sh.mid_row_refL e
  have hrR := Sh.row_refR (Sh.mid e)
  rcases Sh.mem_ringL_mid hx he hr with hd | hd
  ·
    have hHi := Sh.hi_lt e
    have hrHi : Rg.row (Sh.leftE e).2 = Sh.mid e := (Sh.leftE_spec e).2.1
    have := RowGraph.dist_add (g := x) (h := (Sh.leftE e).2) (h' := Sh.refL (Sh.mid e))
      (hr.trans hrHi.symm) (hrHi.trans hrL.symm)
    have := RowGraph.dist_antisymm (g := Sh.refL (Sh.mid e)) (h := x) (hrL.trans hr.symm)
    omega
  · have hHi := Sh.refR_lt e
    have hrHi : Rg.row (Sh.rightE e).2 = Sh.mid e := (Sh.rightE_spec e).2.1
    have := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2) (h' := x)
      (hrR.trans hrHi.symm) (hrHi.trans hr.symm)
    have := RowGraph.dist_antisymm (g := x) (h := Sh.refR (Sh.mid e)) (hr.trans hrR.symm)
    omega
end Shape
end GNW.Five
end

-- === MOD 244: GNW.TorusFiveDiscJ ===
section
open Classical
namespace GNW.Five
open GNW
universe u
namespace RowGraph
variable {Rg : RowGraph.{u}}
public def Jset (Rg : RowGraph.{u}) (gs ge : Rg.X) : Set Rg.X := {g | Rg.Reach gs g ∧ Rg.Reach g ge}
variable {gs ge : Rg.X}
lemma mem_Jset {g : Rg.X} : g ∈ Rg.Jset gs ge ↔ Rg.Reach gs g ∧ Rg.Reach g ge := Iff.rfl
lemma gs_mem_Jset (h : Rg.Reach gs ge) : gs ∈ Rg.Jset gs ge := ⟨Rew.reach_refl _, h⟩
lemma Jset_between {a b g : Rg.X} (ha : a ∈ Rg.Jset gs ge) (hb : b ∈ Rg.Jset gs ge)
    (hag : Rg.row a = Rg.row g) (hgb : Rg.row g = Rg.row b)
    (h1 : 0 ≤ Rg.dist a g) (h2 : 0 ≤ Rg.dist g b) : g ∈ Rg.Jset gs ge :=
  ⟨Rew.reach_trans ha.1 (reach_of_dist hag h1), Rew.reach_trans (reach_of_dist hgb h2) hb.2⟩
lemma Jset_of_reach {a b x : Rg.X} (ha : a ∈ Rg.Jset gs ge) (hb : b ∈ Rg.Jset gs ge)
    (hax : Rg.Reach a x) (hxb : Rg.Reach x b) : x ∈ Rg.Jset gs ge :=
  ⟨Rew.reach_trans ha.1 hax, Rew.reach_trans hxb hb.2⟩
lemma reach_cross_up {a b : Rg.X} (h : Rg.Reach a b) {i : ℤ} (h1 : Rg.row a ≤ i)
    (h2 : i < Rg.row b) :
    ∃ x y, Rg.Reach a x ∧ Rg.arc x y ∧ Rg.Reach y b ∧ Rg.row x = i ∧ Rg.row y = i + 1 := by
  unfold RowGraph.Reach at h
  induction h with
  | refl => omega
  | @tail c d hac hcd ih =>
    by_cases hc : i < Rg.row c
    · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := ih hc
      exact ⟨x, y, hx, hxy, Rew.reach_trans hy (Rew.reach_arc hcd), hrx, hry⟩
    · have := Rg.arc_row _ _ hcd
      exact ⟨c, d, hac, hcd, Rew.reach_refl _, by omega, by omega⟩
lemma reach_cross_down {a b : Rg.X} (h : Rg.Reach a b) {i : ℤ} (h1 : i < Rg.row a)
    (h2 : Rg.row b ≤ i) :
    ∃ x y, Rg.Reach a x ∧ Rg.arc x y ∧ Rg.Reach y b ∧ Rg.row x = i + 1 ∧ Rg.row y = i := by
  unfold RowGraph.Reach at h
  induction h with
  | refl => omega
  | @tail c d hac hcd ih =>
    by_cases hc : Rg.row c ≤ i
    · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := ih hc
      exact ⟨x, y, hx, hxy, Rew.reach_trans hy (Rew.reach_arc hcd), hrx, hry⟩
    · have := Rg.arc_row _ _ hcd
      exact ⟨c, d, hac, hcd, Rew.reach_refl _, by omega, by omega⟩
lemma Jset_rows {g g' : Rg.X} (hg : g ∈ Rg.Jset gs ge) (hg' : g' ∈ Rg.Jset gs ge) {r : ℤ}
    (h1 : Rg.row g ≤ r) (h2 : r ≤ Rg.row g') : ∃ x ∈ Rg.Jset gs ge, Rg.row x = r := by
  have hs : gs ∈ Rg.Jset gs ge := ⟨Rew.reach_refl _, Rew.reach_trans hg.1 hg.2⟩
  rcases le_total (Rg.row gs) r with h | h
  · obtain ⟨x, hx1, hx2, hx⟩ := Rew.reach_cross hg'.1 r h h2
    exact ⟨x, Jset_of_reach hs hg' hx1 hx2, hx⟩
  ·
    by_cases hr : Rg.row g = r
    · exact ⟨g, hg, hr⟩
    · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := reach_cross_down hg.1 (i := r - 1)
        (by omega) (by omega)
      exact ⟨x, Jset_of_reach hs hg hx (Rew.reach_trans (Rew.reach_arc hxy) hy), by omega⟩
lemma Jset_cross {g g' : Rg.X} (hg : g ∈ Rg.Jset gs ge) (hg' : g' ∈ Rg.Jset gs ge) {i : ℤ}
    (h1 : Rg.row g = i) (h2 : Rg.row g' = i + 1) :
    ∃ x y, x ∈ Rg.Jset gs ge ∧ y ∈ Rg.Jset gs ge ∧ Rg.arc x y ∧
      ((Rg.row x = i ∧ Rg.row y = i + 1) ∨ (Rg.row x = i + 1 ∧ Rg.row y = i)) := by
  have hs : gs ∈ Rg.Jset gs ge := ⟨Rew.reach_refl _, Rew.reach_trans hg.1 hg.2⟩
  rcases le_or_gt (Rg.row gs) i with h | h
  · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := reach_cross_up hg'.1 h (by omega)
    exact ⟨x, y, Jset_of_reach hs hg' hx (Rew.reach_trans (Rew.reach_arc hxy) hy),
      Jset_of_reach hs hg' (Rew.reach_trans hx (Rew.reach_arc hxy)) hy, hxy, Or.inl ⟨hrx, hry⟩⟩
  · obtain ⟨x, y, hx, hxy, hy, hrx, hry⟩ := reach_cross_down hg.1 (i := i) h (by omega)
    exact ⟨x, y, Jset_of_reach hs hg hx (Rew.reach_trans (Rew.reach_arc hxy) hy),
      Jset_of_reach hs hg (Rew.reach_trans hx (Rew.reach_arc hxy)) hy, hxy, Or.inr ⟨hrx, hry⟩⟩
public def JTouch (Rg : RowGraph.{u}) (gs ge w : Rg.X) : Prop := Rg.Reach gs w ∧ Rg.Reach (Rg.prv w) ge
lemma Jset_touch_row {w x : Rg.X} (hw : Rg.JTouch gs ge w) (hx : x ∈ Rg.Jset gs ge)
    (hr : Rg.row x = Rg.row w) : w ∈ Rg.Jset gs ge ∨ Rg.prv w ∈ Rg.Jset gs ge := by
  rcases le_or_gt 0 (Rg.dist w x) with h | h
  · exact Or.inl ⟨hw.1, Rew.reach_trans (reach_of_dist hr.symm h) hx.2⟩
  · right
    have hr' : Rg.row x = Rg.row (Rg.prv w) := by rw [row_prv]; exact hr
    have hd : Rg.dist x (Rg.prv w) = Rg.dist x w - 1 := by
      rw [dist_add hr (row_prv w).symm, dist_prv]; ring
    have hanti := dist_antisymm hr
    exact ⟨Rew.reach_trans hx.1 (reach_of_dist hr' (by omega)), hw.2⟩
lemma Jset_touch_unique {w w' : Rg.X} (hw : Rg.JTouch gs ge w) (hw' : Rg.JTouch gs ge w')
    (hr : Rg.row w = Rg.row w') (hno : ∀ x ∈ Rg.Jset gs ge, Rg.row x ≠ Rg.row w) : w = w' := by
  by_contra hne
  have hd : Rg.dist w w' ≠ 0 := fun h => hne (eq_of_dist hr h)
  rcases lt_or_gt_of_ne hd with h | h
  ·
    have hr' : Rg.row w' = Rg.row (Rg.prv w) := by rw [row_prv]; exact hr.symm
    have hd' : Rg.dist w' (Rg.prv w) = -Rg.dist w w' - 1 := by
      rw [dist_add hr.symm (row_prv w).symm, dist_prv, dist_antisymm hr]; ring
    exact hno w' ⟨hw'.1, Rew.reach_trans (reach_of_dist hr' (by omega)) hw.2⟩ hr.symm
  · have hr' : Rg.row w = Rg.row (Rg.prv w') := by rw [row_prv]; exact hr
    have hd' : Rg.dist w (Rg.prv w') = Rg.dist w w' - 1 := by
      rw [dist_add hr (row_prv w').symm, dist_prv]; ring
    exact hno w ⟨hw.1, Rew.reach_trans (reach_of_dist hr' (by omega)) hw'.2⟩ rfl
lemma Jset_exists_first (hfin : (Rg.Jset gs ge).Finite) {i : ℤ}
    (hi : ∃ x ∈ Rg.Jset gs ge, Rg.row x = i) :
    ∃ a ∈ Rg.Jset gs ge, Rg.row a = i ∧ ∀ g ∈ Rg.Jset gs ge, Rg.row g = i → 0 ≤ Rg.dist a g := by
  obtain ⟨x, hx, hxr⟩ := hi
  have hne : (hfin.toFinset.filter (fun g => Rg.row g = i)).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hx, hxr⟩⟩
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image _ (fun g => Rg.dist x g) hne
  obtain ⟨ha, har⟩ := Finset.mem_filter.1 haS
  refine ⟨a, hfin.mem_toFinset.1 ha, har, fun g hg hgr => ?_⟩
  have h1 := hmin g (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hg, hgr⟩)
  have h2 := dist_add (g := x) (h := a) (h' := g) (hxr.trans har.symm) (har.trans hgr.symm)
  omega
lemma Jset_exists_last (hfin : (Rg.Jset gs ge).Finite) {i : ℤ}
    (hi : ∃ x ∈ Rg.Jset gs ge, Rg.row x = i) :
    ∃ b ∈ Rg.Jset gs ge, Rg.row b = i ∧ ∀ g ∈ Rg.Jset gs ge, Rg.row g = i → 0 ≤ Rg.dist g b := by
  obtain ⟨x, hx, hxr⟩ := hi
  have hne : (hfin.toFinset.filter (fun g => Rg.row g = i)).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hx, hxr⟩⟩
  obtain ⟨b, hbS, hmax⟩ := Finset.exists_max_image _ (fun g => Rg.dist x g) hne
  obtain ⟨hb, hbr⟩ := Finset.mem_filter.1 hbS
  refine ⟨b, hfin.mem_toFinset.1 hb, hbr, fun g hg hgr => ?_⟩
  have h1 := hmax g (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hg, hgr⟩)
  have h2 := dist_add (g := x) (h := g) (h' := b) (hxr.trans hgr.symm) (hgr.trans hbr.symm)
  omega
public structure JRows (Rg : RowGraph.{u}) (gs ge : Rg.X) where
  r₁ : ℤ
  h : ℕ
  hh : 1 ≤ h
  p : ℤ → Rg.X
  q : ℤ → Rg.X
  hp : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (p i) = i
  hq : ∀ i, r₁ ≤ i → i < r₁ + h → Rg.row (q i) = i
  hpq : ∀ i, r₁ ≤ i → i < r₁ + h → 0 < Rg.dist (p i) (q i)
  mem : ∀ g, g ∈ Rg.Jset gs ge ↔ (r₁ ≤ Rg.row g ∧ Rg.row g < r₁ + h ∧
    0 ≤ Rg.dist (p (Rg.row g)) g ∧ 0 < Rg.dist g (q (Rg.row g)))
theorem exists_JRows (hse : Rg.Reach gs ge) (hfin : (Rg.Jset gs ge).Finite) :
    Nonempty (Rg.JRows gs ge) := by
  have hs := gs_mem_Jset hse
  have hne : hfin.toFinset.Nonempty := ⟨gs, hfin.mem_toFinset.2 hs⟩
  obtain ⟨lo, hlo, hlom⟩ := hfin.toFinset.exists_min_image Rg.row hne
  obtain ⟨hi, hhi, hhim⟩ := hfin.toFinset.exists_max_image Rg.row hne
  rw [Set.Finite.mem_toFinset] at hlo hhi
  have hrow : ∀ g ∈ Rg.Jset gs ge, Rg.row lo ≤ Rg.row g ∧ Rg.row g ≤ Rg.row hi := fun g hg =>
    ⟨hlom g (hfin.mem_toFinset.2 hg), hhim g (hfin.mem_toFinset.2 hg)⟩
  have hlohi := hrow lo hlo
  have hP : ∀ i, ∃ a, (∃ x ∈ Rg.Jset gs ge, Rg.row x = i) →
      a ∈ Rg.Jset gs ge ∧ Rg.row a = i ∧ ∀ g ∈ Rg.Jset gs ge, Rg.row g = i → 0 ≤ Rg.dist a g := by
    intro i
    by_cases hi' : ∃ x ∈ Rg.Jset gs ge, Rg.row x = i
    · obtain ⟨a, ha⟩ := Jset_exists_first hfin hi'
      exact ⟨a, fun _ => ha⟩
    · exact ⟨gs, fun h => absurd h hi'⟩
  have hL : ∀ i, ∃ b, (∃ x ∈ Rg.Jset gs ge, Rg.row x = i) →
      b ∈ Rg.Jset gs ge ∧ Rg.row b = i ∧ ∀ g ∈ Rg.Jset gs ge, Rg.row g = i → 0 ≤ Rg.dist g b := by
    intro i
    by_cases hi' : ∃ x ∈ Rg.Jset gs ge, Rg.row x = i
    · obtain ⟨b, hb⟩ := Jset_exists_last hfin hi'
      exact ⟨b, fun _ => hb⟩
    · exact ⟨gs, fun h => absurd h hi'⟩
  choose P hP using hP
  choose L hL using hL
  have hH : (((Rg.row hi - Rg.row lo + 1).toNat : ℕ) : ℤ) = Rg.row hi - Rg.row lo + 1 :=
    Int.toNat_of_nonneg (by omega)
  have hocc : ∀ i, Rg.row lo ≤ i → i < Rg.row lo + ((Rg.row hi - Rg.row lo + 1).toNat : ℕ) →
      ∃ x ∈ Rg.Jset gs ge, Rg.row x = i := fun i h1 h2 => Jset_rows hlo hhi h1 (by omega)
  have hPL : ∀ i, (∃ x ∈ Rg.Jset gs ge, Rg.row x = i) → 0 < Rg.dist (P i) (Rg.next (L i)) := by
    intro i hi'
    obtain ⟨hPm, hPr, hPf⟩ := hP i hi'
    obtain ⟨hLm, hLr, -⟩ := hL i hi'
    have h1 := hPf (L i) hLm hLr
    have h2 := dist_add (g := P i) (h := L i) (h' := Rg.next (L i)) (hPr.trans hLr.symm)
      (Rg.row_next _).symm
    rw [dist_next] at h2
    omega
  refine ⟨⟨Rg.row lo, (Rg.row hi - Rg.row lo + 1).toNat, (by omega), P, (fun i => Rg.next (L i)),
    (fun i h1 h2 => (hP i (hocc i h1 h2)).2.1),
    (fun i h1 h2 => by rw [Rg.row_next]; exact (hL i (hocc i h1 h2)).2.1),
    (fun i h1 h2 => hPL i (hocc i h1 h2)), (fun g => ?_)⟩⟩
  constructor
  · intro hg
    have hgo : ∃ x ∈ Rg.Jset gs ge, Rg.row x = Rg.row g := ⟨g, hg, rfl⟩
    obtain ⟨-, hPr, hPf⟩ := hP _ hgo
    obtain ⟨-, hLr, hLf⟩ := hL _ hgo
    have h1 := hPf g hg rfl
    have h2 := hLf g hg rfl
    have h3 := dist_add (g := g) (h := L (Rg.row g)) (h' := Rg.next (L (Rg.row g))) hLr.symm
      (Rg.row_next _).symm
    rw [dist_next] at h3
    have := hrow g hg
    exact ⟨this.1, by omega, h1, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hgo := hocc _ h1 h2
    obtain ⟨hPm, hPr, -⟩ := hP _ hgo
    obtain ⟨hLm, hLr, -⟩ := hL _ hgo
    have h5 := dist_add (g := g) (h := L (Rg.row g)) (h' := Rg.next (L (Rg.row g))) hLr.symm
      (Rg.row_next _).symm
    rw [dist_next] at h5
    exact Jset_between hPm hLm hPr hLr.symm h3 (by omega)
namespace JRows
variable (JR : Rg.JRows gs ge)
public def Seg (u : Rg.X) : Prop :=
  JR.r₁ ≤ Rg.row u ∧ Rg.row u < JR.r₁ + JR.h ∧
    0 ≤ Rg.dist (JR.p (Rg.row u)) u ∧ 0 ≤ Rg.dist u (JR.q (Rg.row u))
public def Inner (u : Rg.X) : Prop :=
  JR.r₁ ≤ Rg.row u ∧ Rg.row u < JR.r₁ + JR.h ∧
    0 < Rg.dist (JR.p (Rg.row u)) u ∧ 0 < Rg.dist u (JR.q (Rg.row u))
lemma p_mem {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) : JR.p i ∈ Rg.Jset gs ge := by
  rw [JR.mem, JR.hp i h1 h2, dist_self]
  exact ⟨h1, h2, le_rfl, JR.hpq i h1 h2⟩
lemma seg_p {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) : JR.Seg (JR.p i) := by
  have := JR.hpq i h1 h2
  refine ⟨by rw [JR.hp i h1 h2]; exact h1, by rw [JR.hp i h1 h2]; exact h2, ?_, ?_⟩ <;>
    rw [JR.hp i h1 h2]
  · rw [dist_self]
  · omega
lemma seg_q {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) : JR.Seg (JR.q i) := by
  have := JR.hpq i h1 h2
  refine ⟨by rw [JR.hq i h1 h2]; exact h1, by rw [JR.hq i h1 h2]; exact h2, ?_, ?_⟩ <;>
    rw [JR.hq i h1 h2]
  · omega
  · rw [dist_self]
lemma seg_of_mem {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) : JR.Seg g := by
  obtain ⟨h1, h2, h3, h4⟩ := (JR.mem g).1 hg
  exact ⟨h1, h2, h3, h4.le⟩
lemma seg_next_of_mem {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) : JR.Seg (Rg.next g) := by
  obtain ⟨h1, h2, h3, h4⟩ := (JR.mem g).1 hg
  have hr := JR.hp _ h1 h2
  have hq := JR.hq _ h1 h2
  have e1 := dist_add (g := JR.p (Rg.row g)) (h := g) (h' := Rg.next g) hr (Rg.row_next g).symm
  have e2 := dist_add (g := g) (h := Rg.next g) (h' := JR.q (Rg.row g)) (Rg.row_next g).symm
    ((Rg.row_next g).trans hq.symm)
  rw [dist_next] at e1 e2
  unfold Seg
  rw [Rg.row_next]
  exact ⟨h1, h2, by omega, by omega⟩
lemma inner_mem {z : Rg.X} (hz : JR.Inner z) :
    z ∈ Rg.Jset gs ge ∧ Rg.prv z ∈ Rg.Jset gs ge := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hr := JR.hp _ h1 h2
  refine ⟨(JR.mem z).2 ⟨h1, h2, h3.le, h4⟩, (JR.mem _).2 ?_⟩
  have hpr := row_prv z
  have hq := JR.hq _ h1 h2
  have e1 := dist_add (g := JR.p (Rg.row z)) (h := z) (h' := Rg.prv z) hr hpr.symm
  have e2 := dist_add (g := Rg.prv z) (h := z) (h' := JR.q (Rg.row z)) hpr hq.symm
  have e3 := dist_antisymm (g := z) (h := Rg.prv z) hpr.symm
  rw [dist_prv] at e1 e3
  rw [hpr]
  exact ⟨h1, h2, by omega, by omega⟩
lemma seg_of_touch {w : Rg.X} (hw : Rg.JTouch gs ge w) (h1 : JR.r₁ ≤ Rg.row w)
    (h2 : Rg.row w < JR.r₁ + JR.h) : JR.Seg w := by
  rcases Jset_touch_row hw (JR.p_mem h1 h2) (JR.hp _ h1 h2) with h | h
  · exact JR.seg_of_mem h
  · have := JR.seg_next_of_mem h
    rwa [next_prv] at this
lemma not_mem_out {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) :
    Rg.row g ≠ JR.r₁ - 1 ∧ Rg.row g ≠ JR.r₁ + JR.h := by
  obtain ⟨h1, h2, -, -⟩ := (JR.mem g).1 hg
  omega
lemma p_eq {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) (hno : ¬ Rg.Reach gs (Rg.prv g)) :
    JR.p (Rg.row g) = g := by
  obtain ⟨h1, h2, h3, h4⟩ := (JR.mem g).1 hg
  by_contra hne
  have hpr := JR.hp _ h1 h2
  have hd : Rg.dist (JR.p (Rg.row g)) g ≠ 0 := fun h => hne (eq_of_dist hpr h)
  apply hno
  have hgp := row_prv g
  have hq := JR.hq _ h1 h2
  have e1 := dist_add (g := JR.p (Rg.row g)) (h := g) (h' := Rg.prv g) hpr hgp.symm
  have e2 := dist_add (g := Rg.prv g) (h := g) (h' := JR.q (Rg.row g)) hgp hq.symm
  have e3 := dist_antisymm (g := g) (h := Rg.prv g) hgp.symm
  rw [dist_prv] at e1 e3
  have hm : Rg.prv g ∈ Rg.Jset gs ge := by
    rw [JR.mem, hgp]
    exact ⟨h1, h2, by omega, by omega⟩
  exact hm.1
lemma q_eq {g : Rg.X} (hg : Rg.prv g ∈ Rg.Jset gs ge) (hno : ¬ Rg.Reach g ge) :
    JR.q (Rg.row g) = g := by
  have hgp := row_prv g
  obtain ⟨h1, h2, h3, h4⟩ := (JR.mem _).1 hg
  rw [hgp] at h1 h2 h3 h4
  by_contra hne
  have hq := JR.hq _ h1 h2
  have hpr := JR.hp _ h1 h2
  have hd : Rg.dist g (JR.q (Rg.row g)) ≠ 0 := fun h => hne (eq_of_dist hq.symm h).symm
  apply hno
  have e1 := dist_add (g := Rg.prv g) (h := g) (h' := JR.q (Rg.row g)) hgp hq.symm
  have e2 := dist_add (g := JR.p (Rg.row g)) (h := Rg.prv g) (h' := g) (hpr.trans hgp.symm) hgp
  have e3 := dist_antisymm (g := g) (h := Rg.prv g) hgp.symm
  rw [dist_prv] at e3
  have hm : g ∈ Rg.Jset gs ge := (JR.mem g).2 ⟨h1, h2, by omega, by omega⟩
  exact hm.2
lemma row_mem {g : Rg.X} (hg : g ∈ Rg.Jset gs ge) :
    JR.r₁ ≤ Rg.row g ∧ Rg.row g < JR.r₁ + JR.h := by
  obtain ⟨h1, h2, -, -⟩ := (JR.mem g).1 hg
  exact ⟨h1, h2⟩
end JRows
end RowGraph
namespace CoverFrame
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)
variable {gs ge : Rg.X}
lemma Jset_touch {z w : Rg.X} (hz : z ∈ Rg.Jset gs ge) (hz' : Rg.prv z ∈ Rg.Jset gs ge)
    (h : Fr.adj z w) : Rg.JTouch gs ge w := by
  have h1 := ((Fr.adj_iff z w).1 h).2
  have h2 := ((Fr.adj_iff w z).1 (Fr.adj_symm _ _ h)).2
  exact ⟨Rew.reach_trans hz'.1 (Rew.reach_arc h1), Rew.reach_trans (Rew.reach_arc h2) hz.2⟩
include Fr in
lemma Jset_finite [Finite V0]
    (hdisj : ∀ w : ℤ × ℤ, w ≠ 0 → ∀ g ∈ Rg.Jset gs ge, Rg.add g w ∉ Rg.Jset gs ge) :
    (Rg.Jset gs ge).Finite := by
  refine Set.Finite.of_finite_image (f := Fr.proj) (Set.toFinite _) ?_
  intro g hg g' hg' h
  obtain ⟨w, rfl⟩ := Fr.proj_eq g g' h
  by_contra hne
  have hw : w ≠ 0 := by
    rintro rfl
    exact hne (Rg.add_zero g).symm
  exact hdisj w hw g hg hg'
end CoverFrame
namespace RowGraph.JRows
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)
  {gs ge : Rg.X} (JR : Rg.JRows gs ge)
lemma exists_cross {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i + 1 < JR.r₁ + JR.h) :
    ∃ a b, JR.Seg a ∧ JR.Seg b ∧ Rg.row a = i ∧ Rg.row b = i + 1 ∧ Fr.adj a b := by
  obtain ⟨x, y, hx, hy, hxy, hr⟩ := Jset_cross (JR.p_mem h1 (by omega))
    (JR.p_mem (i := i + 1) (by omega) h2) (JR.hp i h1 (by omega)) (JR.hp (i + 1) (by omega) h2)
  have hadj : Fr.adj (Rg.next x) y := by
    rw [Fr.adj_iff, prv_next]
    refine ⟨fun e => ?_, hxy⟩
    have := congrArg Rg.row e
    rw [Rg.row_next] at this
    omega
  rcases hr with ⟨hrx, hry⟩ | ⟨hrx, hry⟩
  · exact ⟨Rg.next x, y, JR.seg_next_of_mem hx, JR.seg_of_mem hy, by rw [Rg.row_next, hrx], hry,
      hadj⟩
  · exact ⟨y, Rg.next x, JR.seg_of_mem hy, JR.seg_next_of_mem hx, hry, by rw [Rg.row_next, hrx],
      Fr.adj_symm _ _ hadj⟩
public def SAdj (x y : Rg.X) : Prop :=
  JR.Seg x ∧ JR.Seg y ∧ Fr.adj x y
lemma sadj_symm {x y : Rg.X} (h : JR.SAdj Fr x y) : JR.SAdj Fr y x :=
  ⟨h.2.1, h.1, Fr.adj_symm _ _ h.2.2⟩
lemma rtg_symm {x y : Rg.X} (h : Relation.ReflTransGen (JR.SAdj Fr) x y) :
    Relation.ReflTransGen (JR.SAdj Fr) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (JR.sadj_symm Fr hbc) ih
lemma conn_p {a : Rg.X} (ha : JR.Seg a) :
    Relation.ReflTransGen (JR.SAdj Fr) (JR.p (Rg.row a)) a := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  set r := Rg.row a with hr
  have hpr := JR.hp r h1 h2
  have hqr := JR.hq r h1 h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h3
  have key : ∀ k : ℕ, k ≤ n → JR.Seg ((Rg.next ^ (k : ℤ)) (JR.p r)) ∧
      Relation.ReflTransGen (JR.SAdj Fr) (JR.p r) ((Rg.next ^ (k : ℤ)) (JR.p r)) := by
    intro k hk
    have hseg : ∀ k : ℕ, k ≤ n → JR.Seg ((Rg.next ^ (k : ℤ)) (JR.p r)) := by
      intro k hk
      have hrow : Rg.row ((Rg.next ^ (k : ℤ)) (JR.p r)) = r := by
        rw [row_zpow', hpr]
      have e1 := dist_zpow (JR.p r) (k : ℤ)
      have e2 := dist_add (g := JR.p r) (h := (Rg.next ^ (k : ℤ)) (JR.p r))
        (h' := JR.q r) (hpr.trans hrow.symm) (hrow.trans hqr.symm)
      have e3 := dist_add (g := JR.p r) (h := a) (h' := JR.q r) (hpr.trans hr) (hr.symm.trans hqr.symm)
      unfold Seg
      rw [hrow]
      exact ⟨h1, h2, by omega, by omega⟩
    refine ⟨hseg k hk, ?_⟩
    induction k with
    | zero => simp only [Nat.cast_zero, zpow_zero, Equiv.Perm.one_apply]; exact .refl
    | succ k ih =>
      refine (ih (by omega)).tail ⟨hseg k (by omega), hseg (k + 1) hk, ?_⟩
      have : (Rg.next ^ ((k + 1 : ℕ) : ℤ)) (JR.p r) = Rg.next ((Rg.next ^ (k : ℤ)) (JR.p r)) := by
        rw [show ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by push_cast; ring, zpow_add_apply,
          ← next_eq_zpow]
      rw [this]
      exact Fr.adj_next _
  have ha : (Rg.next ^ (n : ℤ)) (JR.p r) = a := by
    rw [← hn]; exact dist_spec (hpr.trans hr)
  rw [← ha]
  exact (key n le_rfl).2
lemma conn {a b : Rg.X} (ha : JR.Seg a) (hb : JR.Seg b) :
    Relation.ReflTransGen (JR.SAdj Fr) a b := by
  have hsymm := fun {x y : Rg.X} (h : Relation.ReflTransGen (JR.SAdj Fr) x y) => JR.rtg_symm Fr h
  have hrows : ∀ k : ℕ, (k : ℤ) < JR.h →
      Relation.ReflTransGen (JR.SAdj Fr) (JR.p JR.r₁) (JR.p (JR.r₁ + k)) := by
    intro k hk
    induction k with
    | zero =>
      rw [show JR.r₁ + ((0 : ℕ) : ℤ) = JR.r₁ by simp]
    | succ k ih =>
      obtain ⟨x, y, hx, hy, hxr, hyr, hxy⟩ := JR.exists_cross Fr (i := JR.r₁ + k)
        (by omega) (by push_cast at hk; omega)
      have h1 := JR.conn_p Fr hx
      have h2 := JR.conn_p Fr hy
      rw [hxr] at h1
      rw [hyr] at h2
      refine ((ih (by omega)).trans h1).trans (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨hx, hy, hxy⟩) ?_)
      have := hsymm h2
      convert this using 2
      push_cast; ring
  have hto : ∀ c, JR.Seg c → Relation.ReflTransGen (JR.SAdj Fr) (JR.p JR.r₁) c := by
    intro c hc
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ Rg.row c - JR.r₁ by have := hc.1; omega)
    have := hrows k (by have := hc.2.1; omega)
    rw [show JR.r₁ + (k : ℤ) = Rg.row c by omega] at this
    exact this.trans (JR.conn_p Fr hc)
  exact (hsymm (hto a ha)).trans (hto b hb)
lemma inner_adj {z w : Rg.X} (hz : JR.Inner z) (h : Fr.adj z w) :
    JR.Seg w ∨ (Rg.row w = JR.r₁ - 1 ∧ Rg.JTouch gs ge w) ∨
      (Rg.row w = JR.r₁ + JR.h ∧ Rg.JTouch gs ge w) := by
  obtain ⟨hz1, hz2⟩ := JR.inner_mem hz
  have ht := Fr.Jset_touch hz1 hz2 h
  have hr := Fr.adj_row h
  obtain ⟨h1, h2, -, -⟩ := hz
  by_cases hw1 : JR.r₁ ≤ Rg.row w
  · by_cases hw2 : Rg.row w < JR.r₁ + JR.h
    · exact Or.inl (JR.seg_of_touch ht hw1 hw2)
    · exact Or.inr (Or.inr ⟨by omega, ht⟩)
  · exact Or.inr (Or.inl ⟨by omega, ht⟩)
lemma touch_unique_bot {w w' : Rg.X} (hw : Rg.JTouch gs ge w)
    (hw' : Rg.JTouch gs ge w') (hr : Rg.row w = JR.r₁ - 1) (hr' : Rg.row w' = JR.r₁ - 1) :
    w = w' :=
  Jset_touch_unique hw hw' (hr.trans hr'.symm) fun x hx e =>
    (JR.not_mem_out hx).1 (e.trans hr)
lemma touch_unique_top {w w' : Rg.X} (hw : Rg.JTouch gs ge w)
    (hw' : Rg.JTouch gs ge w') (hr : Rg.row w = JR.r₁ + JR.h) (hr' : Rg.row w' = JR.r₁ + JR.h) :
    w = w' :=
  Jset_touch_unique hw hw' (hr.trans hr'.symm) fun x hx e =>
    (JR.not_mem_out hx).2 (e.trans hr)
end RowGraph.JRows
end GNW.Five
end

-- === MOD 245: GNW.TorusFiveDiscJShape ===
section
open Classical
namespace GNW.Five
open GNW
universe u
namespace RowGraph.JRows
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0} (Fr : CoverFrame Rg G)
  {gs ge : Rg.X} (JR : Rg.JRows gs ge)
lemma seg_mem_fin (hfin : (Rg.Jset gs ge).Finite) {u : Rg.X} (hu : JR.Seg u) :
    u ∈ hfin.toFinset ∪ hfin.toFinset.image Rg.next := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rw [Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
  rcases lt_or_eq_of_le h4 with h | h
  · exact Or.inl ((JR.mem u).2 ⟨h1, h2, h3, h⟩)
  · right
    refine ⟨Rg.prv u, ?_, next_prv u⟩
    rw [Set.Finite.mem_toFinset, JR.mem, row_prv]
    have hp := JR.hp _ h1 h2
    have hq := JR.hq _ h1 h2
    have hpq := JR.hpq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := Rg.prv u) hp (row_prv u).symm
    have e2 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := JR.q (Rg.row u)) hp hq.symm
    have e3 := dist_add (g := Rg.prv u) (h := u) (h' := JR.q (Rg.row u)) (row_prv u) hq.symm
    have e4 := dist_antisymm (g := u) (h := Rg.prv u) (row_prv u).symm
    rw [dist_prv] at e1 e4
    exact ⟨h1, h2, by omega, by omega⟩
lemma seg_mem_or {u : Rg.X} (hu : JR.Seg u) : u ∈ Rg.Jset gs ge ∨ Rg.prv u ∈ Rg.Jset gs ge := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rcases lt_or_eq_of_le h4 with h | h
  · exact Or.inl ((JR.mem u).2 ⟨h1, h2, h3, h⟩)
  · right
    rw [JR.mem, row_prv]
    have hp := JR.hp _ h1 h2
    have hq := JR.hq _ h1 h2
    have hpq := JR.hpq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := Rg.prv u) hp (row_prv u).symm
    have e2 := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := JR.q (Rg.row u)) hp hq.symm
    have e3 := dist_add (g := Rg.prv u) (h := u) (h' := JR.q (Rg.row u)) (row_prv u) hq.symm
    have e4 := dist_antisymm (g := u) (h := Rg.prv u) (row_prv u).symm
    rw [dist_prv] at e1 e4
    exact ⟨h1, h2, by omega, by omega⟩
public noncomputable def segR (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool) :
    Finset Rg.X :=
  (if be then {eb} else ∅) ∪ (if te then {et} else ∅) ∪
    ((hfin.toFinset ∪ hfin.toFinset.image Rg.next).filter JR.Seg)
lemma mem_segR (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool) (u : Rg.X) :
    u ∈ JR.segR hfin eb et be te ↔ (be = true ∧ u = eb) ∨ (te = true ∧ u = et) ∨ JR.Seg u := by
  unfold segR
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((h | h) | ⟨-, h⟩)
    · cases be
      · simp at h
      · exact Or.inl ⟨rfl, by simpa using h⟩
    · cases te
      · simp at h
      · exact Or.inr (Or.inl ⟨rfl, by simpa using h⟩)
    · exact Or.inr (Or.inr h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
    · exact Or.inl (Or.inl (by simp))
    · exact Or.inl (Or.inr (by simp))
    · exact Or.inr ⟨Finset.mem_union.1 (JR.seg_mem_fin hfin h), h⟩
lemma conn_segR (hfin : (Rg.Jset gs ge).Finite) {eb et : Rg.X} {be te : Bool}
    (heb : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s) (het : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s) :
    ∀ u ∈ JR.segR hfin eb et be te, ∀ w ∈ JR.segR hfin eb et be te,
      Relation.ReflTransGen (fun a b => a ∈ JR.segR hfin eb et be te ∧
        b ∈ JR.segR hfin eb et be te ∧ Fr.adj a b) u w := by
  set Rs := JR.segR hfin eb et be te with hRs
  have hseg : ∀ {a}, JR.Seg a → a ∈ Rs := fun h =>
    (JR.mem_segR hfin eb et be te _).2 (Or.inr (Or.inr h))
  have hmono : ∀ a b, Relation.ReflTransGen (JR.SAdj Fr) a b →
      Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) a b := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ⟨hseg hbc.1, hseg hbc.2.1, hbc.2.2⟩
  have hsymm : ∀ {a b}, Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b) b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, Fr.adj_symm _ _ hbc.2.2⟩ ih
  have hp0 : JR.Seg (JR.p JR.r₁) := JR.seg_p le_rfl (by have := JR.hh; omega)
  have hto : ∀ u ∈ Rs, Relation.ReflTransGen (fun a b => a ∈ Rs ∧ b ∈ Rs ∧ Fr.adj a b)
      (JR.p JR.r₁) u := by
    intro u hu
    rcases (JR.mem_segR hfin eb et be te u).1 hu with ⟨hb, rfl⟩ | ⟨ht, rfl⟩ | h
    · obtain ⟨s, hs, hadj⟩ := heb hb
      exact (hmono _ _ (JR.conn Fr hp0 hs)).tail ⟨hseg hs, hu, Fr.adj_symm _ _ hadj⟩
    · obtain ⟨s, hs, hadj⟩ := het ht
      exact (hmono _ _ (JR.conn Fr hp0 hs)).tail ⟨hseg hs, hu, Fr.adj_symm _ _ hadj⟩
    · exact hmono _ _ (JR.conn Fr hp0 h)
  intro u hu w hw
  exact (hsymm (hto u hu)).trans (hto w hw)
public noncomputable def toShape (hfin : (Rg.Jset gs ge).Finite) (eb et : Rg.X) (be te : Bool)
    (heb : Rg.row eb = JR.r₁ - 1) (het : Rg.row et = JR.r₁ + JR.h)
    (heb' : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s)
    (het' : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s) : Shape Fr where
  r₁ := JR.r₁
  h := JR.h
  hh := JR.hh
  p := JR.p
  q := JR.q
  eb := eb
  et := et
  be := be
  te := te
  R := JR.segR hfin eb et be te
  hp := JR.hp
  hq := JR.hq
  hpq := JR.hpq
  heb := heb
  het := het
  hR := fun u => JR.mem_segR hfin eb et be te u
  conn := JR.conn_segR Fr hfin heb' het'
lemma seg_of_inner {z : Rg.X} (hz : JR.Inner z) : JR.Seg z :=
  ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2.le⟩
lemma bot_cases :
    (∃ eb, Rg.row eb = JR.r₁ - 1 ∧ (∃ z, JR.Inner z ∧ Fr.adj z eb) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ - 1 → w = eb) ∨
    (∀ z w, JR.Inner z → Fr.adj z w → Rg.row w ≠ JR.r₁ - 1) := by
  by_cases hex : ∃ z w, JR.Inner z ∧ Fr.adj z w ∧ Rg.row w = JR.r₁ - 1
  · obtain ⟨z, w, hz, hzw, hw⟩ := hex
    left
    have ht := Fr.Jset_touch (JR.inner_mem hz).1 (JR.inner_mem hz).2 hzw
    refine ⟨w, hw, ⟨z, hz, hzw⟩, fun z' w' hz' hzw' hw' => ?_⟩
    have ht' := Fr.Jset_touch (JR.inner_mem hz').1 (JR.inner_mem hz').2 hzw'
    exact JR.touch_unique_bot ht' ht hw' hw
  · right
    intro z w hz hzw hw
    exact hex ⟨z, w, hz, hzw, hw⟩
lemma top_cases :
    (∃ et, Rg.row et = JR.r₁ + JR.h ∧ (∃ z, JR.Inner z ∧ Fr.adj z et) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ + JR.h → w = et) ∨
    (∀ z w, JR.Inner z → Fr.adj z w → Rg.row w ≠ JR.r₁ + JR.h) := by
  by_cases hex : ∃ z w, JR.Inner z ∧ Fr.adj z w ∧ Rg.row w = JR.r₁ + JR.h
  · obtain ⟨z, w, hz, hzw, hw⟩ := hex
    left
    have ht := Fr.Jset_touch (JR.inner_mem hz).1 (JR.inner_mem hz).2 hzw
    refine ⟨w, hw, ⟨z, hz, hzw⟩, fun z' w' hz' hzw' hw' => ?_⟩
    have ht' := Fr.Jset_touch (JR.inner_mem hz').1 (JR.inner_mem hz').2 hzw'
    exact JR.touch_unique_top ht' ht hw' hw
  · right
    intro z w hz hzw hw
    exact hex ⟨z, w, hz, hzw, hw⟩
theorem exists_shape (hfin : (Rg.Jset gs ge).Finite) :
    ∃ Sh : Shape Fr, Sh.r₁ = JR.r₁ ∧ Sh.h = JR.h ∧ Sh.p = JR.p ∧ Sh.q = JR.q ∧
      (∀ u, u ∈ Sh.R ↔ (Sh.be = true ∧ u = Sh.eb) ∨ (Sh.te = true ∧ u = Sh.et) ∨ JR.Seg u) ∧
      (Sh.be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.eb) ∧
      (Sh.te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.et) ∧
      (∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R) := by
  obtain ⟨eb, be, heb, hbe', hbw⟩ : ∃ (eb : Rg.X) (be : Bool), Rg.row eb = JR.r₁ - 1 ∧
      (be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z eb) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ - 1 → be = true ∧ w = eb := by
    rcases JR.bot_cases Fr with ⟨eb, hr, hs, hu⟩ | hno
    · exact ⟨eb, true, hr, ⟨fun _ => hs, fun _ => rfl⟩,
        fun z w hz hzw hw => ⟨rfl, hu z w hz hzw hw⟩⟩
    · refine ⟨Fr.base (JR.r₁ - 1), false, Fr.row_base _,
        ⟨fun h => absurd h (by simp), fun ⟨z, hz, hzw⟩ => absurd (Fr.row_base _) (hno z _ hz hzw)⟩,
        fun z w hz hzw hw => absurd hw (hno z w hz hzw)⟩
  obtain ⟨et, te, het, hte', htw⟩ : ∃ (et : Rg.X) (te : Bool), Rg.row et = JR.r₁ + JR.h ∧
      (te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z et) ∧
      ∀ z w, JR.Inner z → Fr.adj z w → Rg.row w = JR.r₁ + JR.h → te = true ∧ w = et := by
    rcases JR.top_cases Fr with ⟨et, hr, hs, hu⟩ | hno
    · exact ⟨et, true, hr, ⟨fun _ => hs, fun _ => rfl⟩,
        fun z w hz hzw hw => ⟨rfl, hu z w hz hzw hw⟩⟩
    · refine ⟨Fr.base (JR.r₁ + JR.h), false, Fr.row_base _,
        ⟨fun h => absurd h (by simp), fun ⟨z, hz, hzw⟩ => absurd (Fr.row_base _) (hno z _ hz hzw)⟩,
        fun z w hz hzw hw => absurd hw (hno z w hz hzw)⟩
  have hbe : be = true → ∃ s, JR.Seg s ∧ Fr.adj eb s := fun h => by
    obtain ⟨z, hz, hzw⟩ := hbe'.1 h
    exact ⟨z, JR.seg_of_inner hz, Fr.adj_symm _ _ hzw⟩
  have hte : te = true → ∃ s, JR.Seg s ∧ Fr.adj et s := fun h => by
    obtain ⟨z, hz, hzw⟩ := hte'.1 h
    exact ⟨z, JR.seg_of_inner hz, Fr.adj_symm _ _ hzw⟩
  refine ⟨JR.toShape Fr hfin eb et be te heb het hbe hte, rfl, rfl, rfl, rfl,
    JR.mem_segR hfin eb et be te, hbe', hte', fun z w hz hzw => ?_⟩
  show w ∈ JR.segR hfin eb et be te
  rw [JR.mem_segR]
  rcases JR.inner_adj Fr hz hzw with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inl (hbw z w hz hzw h)
  · exact Or.inr (Or.inl (htw z w hz hzw h))
end RowGraph.JRows
namespace RowGraph
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
theorem exists_JRows_rewiring [Finite V0] (Fr : CoverFrame Rg G) {Pm Qm : Rg.X}
    (hRP : Rg.RewiringPoints Pm Qm) :
    ∃ (hfp : (Rg.Jset (Rg.next Pm) (Rg.next Qm)).Finite) (hfm : (Rg.Jset Pm Qm).Finite)
      (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm),
      JRp.p (Rg.row Pm) = Rg.next Pm ∧ JRp.p (Rg.row Qm) = Rg.next Qm ∧
      JRm.q (Rg.row Pm) = Rg.next Pm ∧ JRm.q (Rg.row Qm) = Rg.next Qm ∧
      JRp.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRp.r₁ + JRp.h ∧
      JRm.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRm.r₁ + JRm.h := by
  obtain ⟨hrow, hPQm, hPQ, hPQm', -, -, hdisj, -⟩ := hRP
  set P := Rg.next Pm with hP
  set Q := Rg.next Qm with hQ
  have hfp : (Rg.Jset P Q).Finite := Fr.Jset_finite fun w hw g hg hg' =>
    hdisj w hw g (Or.inl hg) (Or.inl hg')
  have hfm : (Rg.Jset Pm Qm).Finite := Fr.Jset_finite fun w hw g hg hg' =>
    hdisj w hw g (Or.inr hg) (Or.inr hg')
  obtain ⟨JRp⟩ := exists_JRows hPQ hfp
  obtain ⟨JRm⟩ := exists_JRows hPQm hfm
  have hPmem : P ∈ Rg.Jset P Q := gs_mem_Jset hPQ
  have hQmem : Q ∈ Rg.Jset P Q := ⟨hPQ, Rew.reach_refl _⟩
  have hPmm : Pm ∈ Rg.Jset Pm Qm := gs_mem_Jset hPQm
  have hQmm : Qm ∈ Rg.Jset Pm Qm := ⟨hPQm, Rew.reach_refl _⟩
  have hrP : Rg.row P = Rg.row Pm := Rg.row_next _
  have hrQ : Rg.row Q = Rg.row Qm := Rg.row_next _
  refine ⟨hfp, hfm, JRp, JRm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hrP]
    refine JRp.p_eq hPmem fun h => hPQm' ?_
    rw [hP, prv_next] at h
    exact Rew.reach_trans h hPQm
  · rw [← hrQ]
    refine JRp.p_eq hQmem fun h => hPQm' ?_
    rwa [hQ, prv_next] at h
  · rw [← hrP]
    refine JRm.q_eq (by rw [hP, prv_next]; exact hPmm) fun h => hPQm' h
  · rw [← hrQ]
    refine JRm.q_eq (by rw [hQ, prv_next]; exact hQmm) fun h => hPQm' (Rew.reach_trans hPQ h)
  · rw [← hrP]; exact (JRp.row_mem hPmem).1
  · rw [← hrQ]; exact (JRp.row_mem hQmem).2
  · exact (JRm.row_mem hPmm).1
  · exact (JRm.row_mem hQmm).2
lemma Jset_pm_disj {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) {g : Rg.X}
    (hp : g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm)) (hm : g ∈ Rg.Jset Pm Qm) : False :=
  hRP.2.2.2.1 (Rew.reach_trans hp.1 hm.2)
theorem proj_inner_eq (Fr : CoverFrame Rg G) {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm)
    {z u : Rg.X}
    (hz : (z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∧ Rg.prv z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm)) ∨
      (z ∈ Rg.Jset Pm Qm ∧ Rg.prv z ∈ Rg.Jset Pm Qm))
    (hu : u ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ Rg.prv u ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨
      u ∈ Rg.Jset Pm Qm ∨ Rg.prv u ∈ Rg.Jset Pm Qm)
    (h : Fr.proj u = Fr.proj z) : u = z := by
  obtain ⟨w, rfl⟩ := Fr.proj_eq z u h.symm
  by_contra hne
  have hw : w ≠ 0 := by
    rintro rfl
    exact hne (Rg.add_zero z)
  have hdisj := hRP.2.2.2.2.2.2.1 w hw
  have hpa : Rg.prv (Rg.add z w) = Rg.add (Rg.prv z) w := CoverFrame.prv_add z w
  have hU : ∀ g, (g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ g ∈ Rg.Jset Pm Qm) →
      Rg.add g w ∉ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∧ Rg.add g w ∉ Rg.Jset Pm Qm := by
    intro g hg
    have := hdisj g (by rcases hg with hg | hg; exact Or.inl ⟨hg.1, hg.2⟩; exact Or.inr ⟨hg.1, hg.2⟩)
    exact ⟨fun h' => this (Or.inl ⟨h'.1, h'.2⟩), fun h' => this (Or.inr ⟨h'.1, h'.2⟩)⟩
  have hz1 : z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ z ∈ Rg.Jset Pm Qm := by
    rcases hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hz2 : Rg.prv z ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ Rg.prv z ∈ Rg.Jset Pm Qm := by
    rcases hz with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inl h1
    · exact Or.inr h1
  rw [hpa] at hu
  rcases hu with h' | h' | h' | h'
  · exact (hU z hz1).1 h'
  · exact (hU _ hz2).1 h'
  · exact (hU z hz1).2 h'
  · exact (hU _ hz2).2 h'
theorem proj_inner_seg (Fr : CoverFrame Rg G) {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm)
    (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm) {z u : Rg.X} :
    ((JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) → Fr.proj u = Fr.proj z → u = z) ∧
    (JRp.Inner z → JRm.Seg u → Fr.proj u ≠ Fr.proj z) ∧
    (JRm.Inner z → JRp.Seg u → Fr.proj u ≠ Fr.proj z) := by
  have key : (JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) → Fr.proj u = Fr.proj z →
      u = z := by
    intro hz hu h
    refine proj_inner_eq Fr hRP ?_ ?_ h
    · rcases hz with hz | hz
      · exact Or.inl (JRp.inner_mem hz)
      · exact Or.inr (JRm.inner_mem hz)
    · rcases hu with hu | hu
      · rcases JRp.seg_mem_or hu with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases JRm.seg_mem_or hu with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
  refine ⟨key, fun hz hu h => ?_, fun hz hu h => ?_⟩
  · obtain rfl := key (Or.inl hz) (Or.inr hu) h
    obtain ⟨h1, h2⟩ := JRp.inner_mem hz
    rcases JRm.seg_mem_or hu with h' | h'
    · exact Jset_pm_disj hRP h1 h'
    · exact Jset_pm_disj hRP h2 h'
  · obtain rfl := key (Or.inr hz) (Or.inl hu) h
    obtain ⟨h1, h2⟩ := JRm.inner_mem hz
    rcases JRp.seg_mem_or hu with h' | h'
    · exact Jset_pm_disj hRP h' h1
    · exact Jset_pm_disj hRP h' h2
end RowGraph
end GNW.Five
end

-- === MOD 246: GNW.TorusFiveDiscSpoke ===
section
open Classical
namespace GNW.Five
open GNW GNW.FiveDisc
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
namespace CoverFrame
variable (Fr : CoverFrame Rg G)
lemma rp_adj {a b : Rg.X} {o : ℕ} (ho : o < Rg.rlen a b) :
    Fr.adj (Rg.rp a b o) (Rg.rp a b (o + 1)) := by
  rw [RowGraph.rp_succ]
  have hd : Rg.dist a b ≠ 0 := by unfold RowGraph.rlen at ho; omega
  rcases lt_or_gt_of_ne hd with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, ← RowGraph.prv_eq_zpow]; exact Fr.adj_prv _
  · rw [Int.sign_eq_one_of_pos h, zpow_one]; exact Fr.adj_next _
lemma rpList_chain (a b : Rg.X) : (Rg.rpList a b).IsChain Fr.adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [RowGraph.rpList_getElem, RowGraph.rpList_getElem]
  rw [RowGraph.rpList_length] at hi
  exact Fr.rp_adj (by omega)
end CoverFrame
namespace Shape
variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)
public def bN : ℕ := if Sh.be then 1 else 0
public def tN : ℕ := if Sh.te then 1 else 0
lemma bN_le : Sh.bN ≤ 1 := by unfold bN; split_ifs <;> omega
lemma tN_le : Sh.tN ≤ 1 := by unfold tN; split_ifs <;> omega
public def nL : ℕ := Sh.bN + Sh.h + Sh.tN
public def nT : ℕ := Sh.nL + Sh.h
public def eIdx (j : ℕ) : ℕ := if j < Sh.nL then j + 1 - Sh.bN else Sh.nT - j
public noncomputable def term (j : ℕ) : Rg.X :=
  if j < Sh.nL then Sh.refL (Sh.mid (Sh.eIdx j)) else Sh.refR (Sh.mid (Sh.eIdx j))
public noncomputable def spEnd (j : ℕ) : Rg.X :=
  if j < Sh.nL then (Sh.leftE (Sh.eIdx j)).2 else (Sh.rightE (Sh.eIdx j)).2
public noncomputable def sp (j o : ℕ) : Rg.X := Rg.rp (Sh.term j) (Sh.spEnd j) o
public noncomputable def len (j : ℕ) : ℕ := Rg.rlen (Sh.term j) (Sh.spEnd j)
lemma eIdx_left {j : ℕ} (hj : j < Sh.nL) : Sh.eIdx j = j + 1 - Sh.bN ∧ Sh.eIdx j ≤ Sh.h + 1 := by
  have := Sh.bN_le; have := Sh.tN_le
  unfold eIdx; rw [if_pos hj]; unfold nL at hj; omega
lemma eIdx_right {j : ℕ} (hj1 : Sh.nL ≤ j) (hj2 : j < Sh.nT) :
    Sh.eIdx j = Sh.nT - j ∧ 1 ≤ Sh.eIdx j ∧ Sh.eIdx j ≤ Sh.h := by
  unfold eIdx; rw [if_neg (by omega)]; unfold nT at hj2 ⊢; omega
lemma row_term (j : ℕ) : Rg.row (Sh.term j) = Sh.mid (Sh.eIdx j) := by
  unfold term; split_ifs
  · exact Sh.row_refL _
  · exact Sh.row_refR _
lemma row_spEnd (j : ℕ) : Rg.row (Sh.spEnd j) = Sh.mid (Sh.eIdx j) := by
  unfold spEnd mid; split_ifs
  · exact (Sh.leftE_spec _).2.1
  · exact (Sh.rightE_spec _).2.1
lemma row_sp (j o : ℕ) : Rg.row (Sh.sp j o) = Sh.mid (Sh.eIdx j) := by
  unfold sp; rw [RowGraph.row_rp, row_term]
lemma sp_left {j : ℕ} (hj : j < Sh.nL) :
    Sh.term j = Sh.refL (Sh.mid (Sh.eIdx j)) ∧
    (Sh.len j : ℤ) = Rg.dist (Sh.leftE (Sh.eIdx j)).2 (Sh.refL (Sh.mid (Sh.eIdx j))) ∧
    ∀ o, Rg.dist (Sh.refL (Sh.mid (Sh.eIdx j))) (Sh.sp j o) = -o := by
  set e := Sh.eIdx j
  have ht : Sh.term j = Sh.refL (Sh.mid e) := by unfold term; rw [if_pos hj]
  have he : Sh.spEnd j = (Sh.leftE e).2 := by unfold spEnd; rw [if_pos hj]
  have hr : Rg.row (Sh.leftE e).2 = Rg.row (Sh.refL (Sh.mid e)) := by
    rw [(Sh.leftE_spec e).2.1, Sh.row_refL]; rfl
  have hpos := Sh.hi_lt e
  have hneg : Rg.dist (Sh.refL (Sh.mid e)) (Sh.leftE e).2 < 0 := by
    rw [RowGraph.dist_antisymm hr]; omega
  refine ⟨ht, ?_, fun o => ?_⟩
  · unfold len; rw [ht, he]; unfold RowGraph.rlen; rw [RowGraph.dist_antisymm hr]; omega
  · unfold sp; rw [ht, he, RowGraph.dist_rp, Int.sign_eq_neg_one_of_neg hneg]; ring
lemma sp_right {j : ℕ} (hj1 : Sh.nL ≤ j) :
    Sh.term j = Sh.refR (Sh.mid (Sh.eIdx j)) ∧
    (Sh.len j : ℤ) = Rg.dist (Sh.refR (Sh.mid (Sh.eIdx j))) (Sh.rightE (Sh.eIdx j)).2 ∧
    ∀ o, Rg.dist (Sh.refR (Sh.mid (Sh.eIdx j))) (Sh.sp j o) = o := by
  set e := Sh.eIdx j
  have ht : Sh.term j = Sh.refR (Sh.mid e) := by unfold term; rw [if_neg (by omega)]
  have he : Sh.spEnd j = (Sh.rightE e).2 := by unfold spEnd; rw [if_neg (by omega)]
  have hpos := Sh.refR_lt e
  refine ⟨ht, ?_, fun o => ?_⟩
  · unfold len; rw [ht, he]; unfold RowGraph.rlen; omega
  · unfold sp; rw [ht, he, RowGraph.dist_rp, Int.sign_eq_one_of_pos hpos]; ring
lemma len_pos (j : ℕ) : 1 ≤ Sh.len j := by
  by_cases hj : j < Sh.nL
  · have := (Sh.sp_left hj).2.1
    have := Sh.hi_lt (Sh.eIdx j)
    omega
  · have := (Sh.sp_right (j := j) (by omega)).2.1
    have := Sh.refR_lt (Sh.eIdx j)
    omega
lemma sp_zero (j : ℕ) : Sh.sp j 0 = Sh.term j := RowGraph.rp_zero _ _
lemma sp_len (j : ℕ) : Sh.sp j (Sh.len j) = Sh.spEnd j := by
  unfold sp len
  exact RowGraph.rp_rlen (by rw [row_term, row_spEnd])
lemma term_mem_R {j : ℕ} (hj : j < Sh.nT) : Sh.term j ∈ Sh.R := by
  have hh := Sh.hh
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  rw [Sh.hR]
  by_cases hl : j < Sh.nL
  · obtain ⟨he, hle⟩ := Sh.eIdx_left hl
    unfold term; rw [if_pos hl]
    unfold mid
    rcases Nat.eq_zero_or_pos (Sh.eIdx j) with h0 | h0
    · left
      rw [h0, show Sh.r₁ - 1 + ((0 : ℕ) : ℤ) = Sh.r₁ - 1 by simp, Sh.refL_eb]
      refine ⟨?_, rfl⟩
      unfold bN at he; split_ifs at he with hbe
      · exact hbe
      · omega
    · by_cases h2 : Sh.eIdx j ≤ Sh.h
      · right; right
        rw [Sh.refL_p (by omega) (by omega), Sh.hp _ (by omega) (by omega)]
        refine ⟨by omega, by omega, by rw [RowGraph.dist_self], ?_⟩
        exact (Sh.hpq _ (by omega) (by omega)).le
      · right; left
        rw [show Sh.r₁ - 1 + (Sh.eIdx j : ℤ) = Sh.r₁ + Sh.h by omega, Sh.refL_et]
        refine ⟨?_, rfl⟩
        have htN : 1 ≤ Sh.tN := by unfold nL at hl; omega
        unfold tN at htN
        split_ifs at htN with hte
        · exact hte
        · omega
  · obtain ⟨he, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    unfold term; rw [if_neg hl]
    right; right
    unfold mid
    rw [Sh.refR_q (by omega) (by omega), Sh.hq _ (by omega) (by omega)]
    exact ⟨by omega, by omega, (Sh.hpq _ (by omega) (by omega)).le, by rw [RowGraph.dist_self]⟩
lemma R_pos {u : Rg.X} (hu : u ∈ Sh.R) {e : ℕ} (hr : Rg.row u = Sh.mid e) :
    e ≤ Sh.h + 1 ∧ 0 ≤ Rg.dist (Sh.refL (Sh.mid e)) u ∧
      Rg.dist (Sh.refL (Sh.mid e)) u ≤ Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  obtain ⟨e', he', hr', h1, h2⟩ := Sh.mem_R hu
  have : e' = e := by unfold mid at hr hr'; omega
  subst this
  have := RowGraph.dist_add (g := Sh.refL (Sh.mid e')) (h := u) (h' := Sh.refR (Sh.mid e'))
    (by rw [Sh.row_refL, hr]) (by rw [hr, Sh.row_refR])
  exact ⟨he', h1, by omega⟩
lemma refL_lt_refR {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ Sh.h) :
    0 < Rg.dist (Sh.refL (Sh.mid e)) (Sh.refR (Sh.mid e)) := by
  unfold mid
  rw [Sh.refL_p (by omega) (by omega), Sh.refR_q (by omega) (by omega)]
  exact Sh.hpq _ (by omega) (by omega)
lemma sp_mem_R_iff {j o : ℕ} (hj : j < Sh.nT) : Sh.sp j o ∈ Sh.R ↔ o = 0 := by
  constructor
  · intro hR
    by_cases hl : j < Sh.nL
    · obtain ⟨-, -, hpos⟩ := Sh.sp_left hl
      have := (Sh.R_pos hR (row_sp _ _ _)).2.1
      rw [hpos] at this; omega
    · obtain ⟨-, -, hpos⟩ := Sh.sp_right (j := j) (by omega)
      have h3 := (Sh.R_pos hR (row_sp _ _ _)).2.2
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j)))
        (h := Sh.refR (Sh.mid (Sh.eIdx j))) (h' := Sh.sp j o)
        (by rw [Sh.row_refL, Sh.row_refR]) (by rw [Sh.row_refR, row_sp])
      rw [hpos] at this; omega
  · rintro rfl; rw [sp_zero]; exact Sh.term_mem_R hj
lemma spEnd_mem_ringL_aux {j : ℕ} (hj : j < Sh.nT) :
    ∃ k, k < 2 * Sh.h + 6 ∧ Sh.spEnd j ∈ Sh.piece k := by
  by_cases hl : j < Sh.nL
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    refine ⟨Sh.eIdx j, by omega, ?_⟩
    unfold spEnd piece; rw [if_pos hl, if_pos hle]
    rw [RowGraph.mem_rpList]; exact ⟨0, Nat.zero_le _, RowGraph.rp_zero _ _⟩
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    set e := Sh.eIdx j
    refine ⟨2 * Sh.h + 4 - e, by omega, ?_⟩
    unfold spEnd piece
    rw [if_neg hl, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [show 2 * Sh.h + 5 - (2 * Sh.h + 4 - e) = e + 1 by omega,
      show 2 * Sh.h + 4 - (2 * Sh.h + 4 - e) = e by omega, RowGraph.mem_rpList]
    refine ⟨_, le_refl _, RowGraph.rp_rlen ?_⟩
    rw [(Sh.rightE_spec _).1, (Sh.rightE_spec _).2.1]; push_cast; ring
lemma spEnd_mem_ringL {j : ℕ} (hj : j < Sh.nT) : Sh.spEnd j ∈ Sh.ringL := by
  obtain ⟨k, hk, hm⟩ := Sh.spEnd_mem_ringL_aux hj
  exact (mem_catUpTo Sh.piece).2 ⟨k, hk, hm⟩
lemma sp_mem_ringL_iff {j o : ℕ} (hj : j < Sh.nT) (ho : o ≤ Sh.len j) :
    Sh.sp j o ∈ Sh.ringL ↔ o = Sh.len j := by
  constructor
  · intro hx
    set e := Sh.eIdx j with hedef
    have hr : Rg.row (Sh.sp j o) = Sh.mid e := row_sp _ _ _
    by_cases hl : j < Sh.nL
    · obtain ⟨-, hlen, hpos⟩ := Sh.sp_left hl
      obtain ⟨-, hel⟩ := Sh.eIdx_left hl
      rw [← hedef] at hlen hpos hel
      have hrL := Sh.row_refL (Sh.mid e)
      rcases Sh.mem_ringL_mid hx hel hr with hd | hd
      · have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.sp j o)
          (h' := (Sh.leftE e).2) (by rw [hrL, hr]) (by rw [hr, (Sh.leftE_spec e).2.1]; rfl)
        have h2 := RowGraph.dist_antisymm (g := (Sh.leftE e).2) (h := Sh.refL (Sh.mid e))
          (by rw [(Sh.leftE_spec e).2.1, hrL]; rfl)
        rw [hpos] at this; omega
      · have h1 := Sh.refR_lt e
        have h2 := Sh.refL_refR e hel
        have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.refR (Sh.mid e))
          (h' := Sh.sp j o) (by rw [hrL, Sh.row_refR]) (by rw [Sh.row_refR, hr])
        have h3 := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2)
          (h' := Sh.sp j o) (by rw [Sh.row_refR, (Sh.rightE_spec e).2.1]; rfl)
          (by rw [(Sh.rightE_spec e).2.1, hr]; rfl)
        rw [hpos] at this; omega
    · obtain ⟨-, hlen, hpos⟩ := Sh.sp_right (j := j) (by omega)
      obtain ⟨-, he1, he2⟩ := Sh.eIdx_right (j := j) (by omega) hj
      rw [← hedef] at hlen hpos he1 he2
      have hel : e ≤ Sh.h + 1 := by omega
      have hrR := Sh.row_refR (Sh.mid e)
      rcases Sh.mem_ringL_mid hx hel hr with hd | hd
      · have h1 := Sh.hi_lt e
        have h2 := Sh.refL_refR e hel
        have := RowGraph.dist_add (g := Sh.refL (Sh.mid e)) (h := Sh.refR (Sh.mid e))
          (h' := Sh.sp j o) (by rw [Sh.row_refL, hrR]) (by rw [hrR, hr])
        have h3 := RowGraph.dist_add (g := (Sh.leftE e).2) (h := Sh.sp j o)
          (h' := Sh.refL (Sh.mid e)) (by rw [(Sh.leftE_spec e).2.1, hr]; rfl)
          (by rw [hr, Sh.row_refL])
        have h4 := RowGraph.dist_antisymm (g := (Sh.leftE e).2) (h := Sh.sp j o)
          (by rw [(Sh.leftE_spec e).2.1, hr]; rfl)
        have h5 := RowGraph.dist_antisymm (g := Sh.refL (Sh.mid e)) (h := Sh.sp j o)
          (by rw [Sh.row_refL, hr])
        rw [hpos] at this; omega
      · have := RowGraph.dist_add (g := Sh.refR (Sh.mid e)) (h := (Sh.rightE e).2)
          (h' := Sh.sp j o) (by rw [hrR, (Sh.rightE_spec e).2.1]; rfl)
          (by rw [(Sh.rightE_spec e).2.1, hr]; rfl)
        rw [hpos] at this; omega
  · rintro rfl; rw [sp_len]; exact Sh.spEnd_mem_ringL hj
lemma sp_inj {j j' o o' : ℕ} (hj : j < Sh.nT) (hj' : j' < Sh.nT) (ho : o ≤ Sh.len j)
    (ho' : o' ≤ Sh.len j') (h : Sh.sp j o = Sh.sp j' o') : j = j' ∧ o = o' := by
  have hrow := congrArg Rg.row h
  rw [row_sp, row_sp] at hrow
  have he : Sh.eIdx j = Sh.eIdx j' := by unfold mid at hrow; omega
  have hjj : j = j' := by
    by_cases hl : j < Sh.nL <;> by_cases hl' : j' < Sh.nL
    · have h1 := Sh.eIdx_left hl; have h2 := Sh.eIdx_left hl'; have := Sh.bN_le; omega
    · exfalso
      obtain ⟨-, -, hpos⟩ := Sh.sp_left hl
      obtain ⟨-, -, hpos'⟩ := Sh.sp_right (j := j') (by omega)
      obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j') (by omega) hj'
      have hlt := Sh.refL_lt_refR h1 h2
      rw [← he] at hpos' hlt
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j))) (h := Sh.refR (Sh.mid (Sh.eIdx j)))
        (h' := Sh.sp j' o') (by rw [Sh.row_refL, Sh.row_refR])
        (by rw [Sh.row_refR, row_sp, he])
      rw [hpos' o', ← h, hpos o] at this
      omega
    · exfalso
      obtain ⟨-, -, hpos⟩ := Sh.sp_left hl'
      obtain ⟨-, -, hpos'⟩ := Sh.sp_right (j := j) (by omega)
      obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
      have hlt := Sh.refL_lt_refR h1 h2
      rw [he] at hpos' hlt
      have := RowGraph.dist_add (g := Sh.refL (Sh.mid (Sh.eIdx j'))) (h := Sh.refR (Sh.mid (Sh.eIdx j')))
        (h' := Sh.sp j o) (by rw [Sh.row_refL, Sh.row_refR])
        (by rw [Sh.row_refR, row_sp, he])
      rw [hpos' o, h, hpos o'] at this
      omega
    · have h1 := Sh.eIdx_right (j := j) (by omega) hj
      have h2 := Sh.eIdx_right (j := j') (by omega) hj'
      omega
  subst hjj
  refine ⟨rfl, ?_⟩
  have hd : Rg.dist (Sh.term j) (Sh.spEnd j) ≠ 0 := by
    have := Sh.len_pos j; unfold len RowGraph.rlen at this; omega
  exact RowGraph.rp_inj hd h
lemma term_inj {j j' : ℕ} (hj : j < Sh.nT) (hj' : j' < Sh.nT) (h : Sh.term j = Sh.term j') :
    j = j' := by
  rw [← sp_zero, ← sp_zero] at h
  exact (Sh.sp_inj hj hj' (Nat.zero_le _) (Nat.zero_le _) h).1
public def pieceRow (k : ℕ) : ℤ :=
  if k ≤ Sh.h + 1 then Sh.mid k else if k = Sh.h + 2 then Sh.r₁ + Sh.h + 1
  else if k ≤ 2 * Sh.h + 4 then Sh.mid (2 * Sh.h + 4 - k) else Sh.r₁ - 2
lemma mem_piece_row {k : ℕ} (hk : k < 2 * Sh.h + 6) {x : Rg.X} (hx : x ∈ Sh.piece k) :
    Rg.row x = Sh.pieceRow k := by
  unfold pieceRow
  split_ifs with h1 h2 h3
  · exact (Sh.mem_piece_left h1 hx).1
  · subst h2; exact Sh.mem_piece_top hx
  · exact (Sh.mem_piece_right (by omega) h3 hx).1
  · have : k = 2 * Sh.h + 5 := by omega
    subst this; exact Sh.mem_piece_bot hx
lemma piece_nodup (k : ℕ) : (Sh.piece k).Nodup := by
  unfold piece; split_ifs <;> exact RowGraph.rpList_nodup _ _
lemma piece_disj {k k' : ℕ} (hkk : k < k') (hk' : k' < 2 * Sh.h + 6) :
    List.Disjoint (Sh.piece k) (Sh.piece k') := by
  intro x hx hx'
  have hr := (Sh.mem_piece_row (by omega) hx).symm.trans (Sh.mem_piece_row hk' hx')
  unfold pieceRow mid at hr
  by_cases h1 : k ≤ Sh.h + 1
  · rw [if_pos h1] at hr
    by_cases h1' : k' ≤ Sh.h + 1
    · rw [if_pos h1'] at hr; omega
    · rw [if_neg h1'] at hr
      by_cases h2' : k' = Sh.h + 2
      · rw [if_pos h2'] at hr; omega
      · rw [if_neg h2'] at hr
        by_cases h3' : k' ≤ 2 * Sh.h + 4
        · rw [if_pos h3'] at hr
          have hkk' : 2 * Sh.h + 4 - k' = k := by omega
          have hl := (Sh.mem_piece_left h1 hx)
          have hrt := (Sh.mem_piece_right (by omega) h3' hx')
          rw [hkk'] at hrt
          have hA := Sh.hi_lt k
          have hB := Sh.refR_lt k
          have hC := Sh.refL_refR k h1
          have hrx := hl.1
          have e1 := RowGraph.dist_add (g := x) (h := (Sh.leftE k).2) (h' := Sh.refL (Sh.mid k))
            (by rw [hrx, (Sh.leftE_spec k).2.1]; rfl) (by rw [(Sh.leftE_spec k).2.1, Sh.row_refL]; rfl)
          have e2 := RowGraph.dist_add (g := Sh.refL (Sh.mid k)) (h := Sh.refR (Sh.mid k))
            (h' := (Sh.rightE k).2) (by rw [Sh.row_refL, Sh.row_refR])
            (by rw [Sh.row_refR, (Sh.rightE_spec k).2.1]; rfl)
          have e3 := RowGraph.dist_add (g := x) (h := Sh.refL (Sh.mid k)) (h' := (Sh.rightE k).2)
            (by rw [hrx, Sh.row_refL]) (by rw [Sh.row_refL, (Sh.rightE_spec k).2.1]; rfl)
          have e4 := RowGraph.dist_antisymm (g := x) (h := (Sh.rightE k).2)
            (by rw [hrx, (Sh.rightE_spec k).2.1]; rfl)
          omega
        · rw [if_neg h3'] at hr; omega
  · rw [if_neg h1] at hr
    have hh := Sh.hh
    by_cases h2 : k = Sh.h + 2
    · rw [if_pos h2] at hr
      rw [if_neg (by omega), if_neg (by omega)] at hr
      split_ifs at hr <;> omega
    · rw [if_neg h2] at hr
      by_cases h3 : k ≤ 2 * Sh.h + 4
      · rw [if_pos h3] at hr
        rw [if_neg (by omega), if_neg (by omega)] at hr
        split_ifs at hr <;> omega
      · omega
lemma ringL_nodup : Sh.ringL.Nodup :=
  nodup_catUpTo Sh.piece (fun k _ => Sh.piece_nodup k) (fun _ _ h h' => Sh.piece_disj h h')
lemma piece_head (k : ℕ) : (Sh.piece k).head? = some (if k ≤ Sh.h + 1 then (Sh.leftE k).2
    else if k = Sh.h + 2 then (Sh.leftE (Sh.h + 2)).2
    else if k ≤ 2 * Sh.h + 4 then (Sh.rightE (2 * Sh.h + 5 - k)).1 else (Sh.rightE 0).1) := by
  unfold piece
  split_ifs <;> rw [List.head?_eq_some_head (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_head]
lemma piece_last (k : ℕ) : (Sh.piece k).getLast? = some (if k ≤ Sh.h + 1 then (Sh.leftE (k + 1)).1
    else if k = Sh.h + 2 then (Sh.rightE (Sh.h + 2)).2
    else if k ≤ 2 * Sh.h + 4 then (Sh.rightE (2 * Sh.h + 4 - k)).2 else (Sh.leftE 0).1) := by
  unfold piece
  split_ifs with h1 h2 h3
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).2.1, (Sh.leftE_spec _).1]; push_cast; ring
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).2.1, (Sh.rightE_spec _).2.1]
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.rightE_spec _).1, (Sh.rightE_spec _).2.1]
    have : 2 * Sh.h + 5 - k = (2 * Sh.h + 4 - k) + 1 := by omega
    rw [this]; push_cast; ring
  · rw [List.getLast?_eq_some_getLast (RowGraph.rpList_ne_nil _ _), RowGraph.rpList_getLast]
    rw [(Sh.leftE_spec _).1, (Sh.rightE_spec _).1]
lemma ringL_chain : Sh.ringL.IsChain Fr.adj := by
  apply isChain_catUpTo Sh.piece Sh.piece_ne_nil
  · intro k _
    unfold piece; split_ifs <;> exact Fr.rpList_chain _ _
  · intro k hk x hx y hy
    rw [Sh.piece_last] at hx
    rw [Sh.piece_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    by_cases h1 : k ≤ Sh.h
    · rw [if_pos (by omega), if_pos (by omega)]
      exact (Sh.leftE_spec (k + 1)).2.2.1
    · by_cases h2 : k = Sh.h + 1
      · subst h2
        rw [if_pos (le_refl _), if_neg (by omega), if_pos rfl]
        exact (Sh.leftE_spec _).2.2.1
      · by_cases h3 : k = Sh.h + 2
        · subst h3
          rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega),
            if_pos (by omega), show 2 * Sh.h + 5 - (Sh.h + 2 + 1) = Sh.h + 2 by omega]
          exact Fr.adj_symm _ _ (Sh.rightE_spec _).2.2.1
        · by_cases h4 : k ≤ 2 * Sh.h + 3
          · rw [if_neg (by omega), if_neg h3, if_pos (by omega), if_neg (by omega),
              if_neg (by omega), if_pos (by omega),
              show 2 * Sh.h + 5 - (k + 1) = 2 * Sh.h + 4 - k by omega]
            exact Fr.adj_symm _ _ (Sh.rightE_spec _).2.2.1
          · have : k = 2 * Sh.h + 4 := by omega
            subst this
            rw [if_neg (by omega), if_neg (by omega), if_pos (le_refl _), if_neg (by omega),
              if_neg (by omega), if_neg (by omega), Nat.sub_self]
            exact Fr.adj_symm _ _ (Sh.rightE_spec 0).2.2.1
lemma ringL_wrap : ∀ x ∈ Sh.ringL.getLast?, ∀ y ∈ Sh.ringL.head?, Fr.adj x y := by
  intro x hx y hy
  unfold ringL at hx hy
  rw [show 2 * Sh.h + 6 = (2 * Sh.h + 5) + 1 by ring, catUpTo_getLast? Sh.piece Sh.piece_ne_nil,
    Sh.piece_last] at hx
  rw [catUpTo_head? Sh.piece Sh.piece_ne_nil (by omega), Sh.piece_head] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hx
  rw [if_pos (by omega)] at hy
  subst hx hy
  exact (Sh.leftE_spec 0).2.2.1
lemma ringL_length : 2 * Sh.h + 6 ≤ Sh.ringL.length := by
  unfold ringL
  rw [catUpTo_length]
  calc 2 * Sh.h + 6 = ∑ _k ∈ Finset.range (2 * Sh.h + 6), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have := Sh.piece_ne_nil k
        rw [← List.length_pos_iff] at this; omega
end Shape
end GNW.Five
end

-- === MOD 247: GNW.TorusFiveDiscBuild ===
section
open Classical
namespace GNW.Five
open GNW GNW.FiveDisc
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
namespace Shape
variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)
lemma ringL_pos : 0 < Sh.ringL.length := by have := Sh.ringL_length; omega
public noncomputable def rr (i : ℕ) : Rg.X := Sh.ringL[i % Sh.ringL.length]'(Nat.mod_lt _ Sh.ringL_pos)
lemma rr_mem (i : ℕ) : Sh.rr i ∈ Sh.ringL := List.getElem_mem _
lemma rr_mod (i : ℕ) : Sh.rr i = Sh.rr (i % Sh.ringL.length) := by
  unfold rr; simp only [Nat.mod_mod]
lemma rr_per (i : ℕ) : Sh.rr (i + Sh.ringL.length) = Sh.rr i := by
  unfold rr; simp only [Nat.add_mod_right]
lemma rr_eq_iff {i i' : ℕ} : Sh.rr i = Sh.rr i' ↔ i % Sh.ringL.length = i' % Sh.ringL.length := by
  unfold rr
  constructor
  · intro h; exact (List.Nodup.getElem_inj_iff Sh.ringL_nodup).1 h
  · intro h; simp only [h]
lemma rr_of_lt {i : ℕ} (hi : i < Sh.ringL.length) : Sh.rr i = Sh.ringL[i] := by
  unfold rr; simp only [Nat.mod_eq_of_lt hi]
lemma mem_ringL_iff (x : Rg.X) : x ∈ Sh.ringL ↔ ∃ i, Sh.rr i = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, Sh.rr_of_lt hi⟩
  · rintro ⟨i, rfl⟩; exact Sh.rr_mem i
lemma rr_adj (i : ℕ) : Fr.adj (Sh.rr i) (Sh.rr (i + 1)) := by
  have hpos := Sh.ringL_pos
  rw [Sh.rr_mod i, Sh.rr_mod (i + 1)]
  have hm := Nat.mod_lt i hpos
  by_cases h : i % Sh.ringL.length + 1 < Sh.ringL.length
  · have : (i + 1) % Sh.ringL.length = i % Sh.ringL.length + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < Sh.ringL.length by have := Sh.ringL_length; omega),
        Nat.mod_eq_of_lt h]
    rw [this, Sh.rr_of_lt hm, Sh.rr_of_lt h]
    exact (List.isChain_iff_getElem.1 Sh.ringL_chain) _ h
  · have h1 : i % Sh.ringL.length = Sh.ringL.length - 1 := by omega
    have h2 : (i + 1) % Sh.ringL.length = 0 := by
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (show 1 < Sh.ringL.length by
        have := Sh.ringL_length; omega)]
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [h1, h2, Sh.rr_of_lt (by omega), Sh.rr_of_lt hpos]
    apply Sh.ringL_wrap
    · rw [List.getLast?_eq_getElem?]; simp
    · rw [List.head?_eq_getElem?]; simp
public noncomputable def πr (j : ℕ) : ℕ :=
  if j < Sh.nL then (catUpTo Sh.piece (Sh.eIdx j)).length
  else (catUpTo Sh.piece (2 * Sh.h + 5 - Sh.eIdx j)).length - 1
lemma piece_len_pos (k : ℕ) : 1 ≤ (Sh.piece k).length := by
  have := Sh.piece_ne_nil k; rw [← List.length_pos_iff] at this; omega
lemma cat_len_lt {k k' : ℕ} (h : k < k') :
    (catUpTo Sh.piece k).length < (catUpTo Sh.piece k').length := by
  have h1 := (catUpTo_prefix Sh.piece (show k + 1 ≤ k' from h)).length_le
  rw [catUpTo_succ, List.length_append] at h1
  have := Sh.piece_len_pos k
  omega
lemma cat_len_le {k k' : ℕ} (h : k ≤ k') :
    (catUpTo Sh.piece k).length ≤ (catUpTo Sh.piece k').length :=
  (catUpTo_prefix Sh.piece h).length_le
lemma πr_lt {j : ℕ} (hj : j < Sh.nT) : Sh.πr j < Sh.ringL.length := by
  unfold πr ringL
  split_ifs with hl
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    exact Sh.cat_len_lt (by omega)
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    have := Sh.cat_len_le (show 2 * Sh.h + 5 - Sh.eIdx j ≤ 2 * Sh.h + 6 by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j by omega)
    omega
lemma πr_mono {j j' : ℕ} (hjj : j < j') (hj' : j' < Sh.nT) : Sh.πr j < Sh.πr j' := by
  unfold πr
  split_ifs with h1 h2 h2
  · have e1 := Sh.eIdx_left h1; have e2 := Sh.eIdx_left h2; have := Sh.bN_le
    exact Sh.cat_len_lt (by omega)
  · have e1 := Sh.eIdx_left h1
    have e2 := Sh.eIdx_right (j := j') (by omega) hj'
    have := Sh.cat_len_lt (show Sh.eIdx j < 2 * Sh.h + 4 - Sh.eIdx j' by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j' < 2 * Sh.h + 5 - Sh.eIdx j' by omega)
    omega
  · omega
  · have e1 := Sh.eIdx_right (j := j) (by omega) (by omega)
    have e2 := Sh.eIdx_right (j := j') (by omega) hj'
    have := Sh.cat_len_lt (show 2 * Sh.h + 5 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j' by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j by omega)
    omega
lemma rr_πr {j : ℕ} (hj : j < Sh.nT) : Sh.rr (Sh.πr j) = Sh.spEnd j := by
  rw [Sh.rr_of_lt (Sh.πr_lt hj)]
  by_cases hl : j < Sh.nL
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    have hidx : Sh.πr j = (catUpTo Sh.piece (Sh.eIdx j)).length + 0 := by
      unfold πr; rw [if_pos hl]; rfl
    simp only [ringL, hidx]
    rw [getElem_catUpTo Sh.piece (show Sh.eIdx j < 2 * Sh.h + 6 by omega) (Sh.piece_len_pos _)]
    have hh := Sh.piece_head (Sh.eIdx j)
    rw [if_pos hle, List.head?_eq_getElem?] at hh
    have := (List.getElem?_eq_some_iff.1 hh).2
    rw [this]; unfold spEnd; rw [if_pos hl]
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    set k := 2 * Sh.h + 4 - Sh.eIdx j with hk
    have hlen := Sh.piece_len_pos k
    have hidx : Sh.πr j = (catUpTo Sh.piece k).length + ((Sh.piece k).length - 1) := by
      unfold πr; rw [if_neg hl, show 2 * Sh.h + 5 - Sh.eIdx j = k + 1 by omega, catUpTo_succ,
        List.length_append]
      omega
    simp only [ringL, hidx]
    rw [getElem_catUpTo Sh.piece (show k < 2 * Sh.h + 6 by omega) (by omega)]
    have hl' := Sh.piece_last k
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      List.getLast?_eq_getElem?] at hl'
    have := (List.getElem?_eq_some_iff.1 hl').2
    rw [this]; unfold spEnd
    rw [if_neg hl, show 2 * Sh.h + 4 - k = Sh.eIdx j by omega]
public def spE (u w : Rg.X) : Prop :=
  ∃ j, j < Sh.nT ∧ ∃ o, o < Sh.len j ∧
    ((u = Sh.sp j o ∧ w = Sh.sp j (o + 1)) ∨ (w = Sh.sp j o ∧ u = Sh.sp j (o + 1)))
public def rgE (u w : Rg.X) : Prop :=
  ∃ i, (u = Sh.rr i ∧ w = Sh.rr (i + 1)) ∨ (w = Sh.rr i ∧ u = Sh.rr (i + 1))
public def E (u w : Rg.X) : Prop := (u ∈ Sh.R ∧ w ∈ Sh.R ∧ Fr.adj u w) ∨ Sh.spE u w ∨ Sh.rgE u w
public noncomputable def spokeSet : Finset Rg.X :=
  (Finset.range Sh.nT).biUnion fun j => (Finset.range (Sh.len j + 1)).image (Sh.sp j)
public noncomputable def S : Finset Rg.X := Sh.R ∪ Sh.spokeSet ∪ Sh.ringL.toFinset
lemma sp_mem_S {j o : ℕ} (hj : j < Sh.nT) (ho : o ≤ Sh.len j) : Sh.sp j o ∈ Sh.S := by
  unfold S spokeSet
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact Or.inl (Or.inr ⟨j, hj, o, by omega, rfl⟩)
lemma rr_mem_S (i : ℕ) : Sh.rr i ∈ Sh.S := by
  unfold S; simp only [Finset.mem_union, List.mem_toFinset]; exact Or.inr (Sh.rr_mem i)
lemma R_sub_S {u : Rg.X} (hu : u ∈ Sh.R) : u ∈ Sh.S := by
  unfold S; simp only [Finset.mem_union]; exact Or.inl (Or.inl hu)
lemma E_symm {u w : Rg.X} (h : Sh.E u w) : Sh.E w u := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨j, hj, o, ho, h⟩ | ⟨i, h⟩
  · exact Or.inl ⟨h2, h1, Fr.adj_symm _ _ h3⟩
  · exact Or.inr (Or.inl ⟨j, hj, o, ho, h.symm⟩)
  · exact Or.inr (Or.inr ⟨i, h.symm⟩)
lemma E_adj {u w : Rg.X} (h : Sh.E u w) : Fr.adj u w := by
  rcases h with ⟨-, -, h3⟩ | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h3
  · exact Fr.rp_adj ho
  · exact Fr.adj_symm _ _ (Fr.rp_adj ho)
  · exact Sh.rr_adj i
  · exact Fr.adj_symm _ _ (Sh.rr_adj i)
lemma E_mem {u w : Rg.X} (h : Sh.E u w) : u ∈ Sh.S := by
  rcases h with ⟨h1, -, -⟩ | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Sh.R_sub_S h1
  · exact Sh.sp_mem_S hj ho.le
  · exact Sh.sp_mem_S hj ho
  · exact Sh.rr_mem_S i
  · exact Sh.rr_mem_S _
lemma E_R {u w : Rg.X} (hu : u ∈ Sh.R) (hw : w ∈ Sh.R) : Sh.E u w ↔ Fr.adj u w := by
  constructor
  · exact Sh.E_adj
  · intro h; exact Or.inl ⟨hu, hw, h⟩
lemma E_R_only {u w : Rg.X} (hu : u ∈ Sh.R) (hw : w ∈ Sh.R) (h : Sh.E u w) :
    u ∈ Sh.R ∧ w ∈ Sh.R ∧ Fr.adj u w := by
  rcases h with h | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h
  · exact absurd ((Sh.sp_mem_R_iff hj).1 hw) (by omega)
  · exact absurd ((Sh.sp_mem_R_iff hj).1 hu) (by omega)
  · exact (Sh.ringL_disj_R (Sh.rr_mem i) hu).elim
  · exact (Sh.ringL_disj_R (Sh.rr_mem i) hw).elim
lemma rtg_E_symm {a b : Rg.X} (h : Relation.ReflTransGen Sh.E a b) :
    Relation.ReflTransGen Sh.E b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (Sh.E_symm hbc) ih
lemma reach_term0 {u : Rg.X} (hu : u ∈ Sh.S) : Relation.ReflTransGen Sh.E u (Sh.term 0) := by
  have h0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
  have hR : ∀ v ∈ Sh.R, Relation.ReflTransGen Sh.E v (Sh.term 0) := by
    intro v hv
    have hmono : ∀ a b, Relation.ReflTransGen (fun a b => a ∈ Sh.R ∧ b ∈ Sh.R ∧ Fr.adj a b) a b →
        Relation.ReflTransGen Sh.E a b := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (Or.inl hab)
    exact hmono _ _ (Sh.conn v hv _ (Sh.term_mem_R h0))
  have hsp : ∀ j, j < Sh.nT → ∀ o, o ≤ Sh.len j → Relation.ReflTransGen Sh.E (Sh.sp j o) (Sh.term 0) := by
    intro j hj o ho
    induction o with
    | zero => rw [sp_zero]; exact hR _ (Sh.term_mem_R hj)
    | succ o ih =>
      exact Relation.ReflTransGen.head (Or.inr (Or.inl ⟨j, hj, o, by omega, Or.inr ⟨rfl, rfl⟩⟩))
        (ih (by omega))
  have hring : ∀ i, Relation.ReflTransGen Sh.E (Sh.rr 0) (Sh.rr i) := by
    intro i
    induction i with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih => exact ih.tail (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
  have hring0 : Relation.ReflTransGen Sh.E (Sh.rr 0) (Sh.term 0) := by
    have := hring (Sh.πr 0)
    rw [Sh.rr_πr h0, ← sp_len] at this
    exact this.trans (hsp 0 h0 _ le_rfl)
  unfold S spokeSet at hu
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    List.mem_toFinset] at hu
  rcases hu with (hu | ⟨j, hj, o, ho, rfl⟩) | hu
  · exact hR u hu
  · exact hsp j hj o (by omega)
  · obtain ⟨i, rfl⟩ := (Sh.mem_ringL_iff u).1 hu
    exact (Sh.rtg_E_symm (hring i)).trans hring0
lemma exists_Q : ∃ Q : PGraph Rg.X, Q.verts = Sh.S ∧ ∀ u w, Q.adj u w ↔ Sh.E u w := by
  have h0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
  refine Fr.planar Sh.S Sh.E (fun u w h => Sh.E_adj h) (fun u w h => Sh.E_symm h)
    (fun u w h => Sh.E_mem h) (fun u hu w hw => ?_) ⟨Sh.sp 0 0, Sh.sp 0 1,
      Or.inr (Or.inl ⟨0, h0, 0, by have := Sh.len_pos 0; omega, Or.inl ⟨rfl, rfl⟩⟩)⟩
  exact (Sh.reach_term0 hu).trans (Sh.rtg_E_symm (Sh.reach_term0 hw))
end Shape
end GNW.Five
end

-- === MOD 248: GNW.TorusFiveDiscPDisc ===
section
open Classical
namespace GNW.Five
open GNW GNW.FiveDisc
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
namespace Shape
variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)
public instance nT_neZero : NeZero Sh.nT := ⟨by have := Sh.hh; unfold nT; omega⟩
public noncomputable def ringHyp (Q : PGraph Rg.X) (hQ : ∀ u w, Q.adj u w ↔ Sh.E u w) :
    RingHyp Q (fun j : Fin Sh.nT => Sh.term j) where
  N := Sh.ringL.length
  hN := by have := Sh.ringL_length; omega
  r := Sh.rr
  r_per := Sh.rr_per
  r_inj := fun i j hi hj h => by
    rw [Sh.rr_eq_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h; exact h
  r_adj := fun i => (hQ _ _).2 (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
  π := fun j => Sh.πr j
  π_mono := fun a b hab => Sh.πr_mono hab b.isLt
  π_lt := fun j => Sh.πr_lt j.isLt
  len := fun j => Sh.len j
  len_pos := fun j => Sh.len_pos j
  sp := fun j o => Sh.sp j o
  sp_zero := fun j => Sh.sp_zero j
  sp_len := fun j => by rw [Sh.sp_len, Sh.rr_πr j.isLt]
  sp_adj := fun j i hi => (hQ _ _).2 (Or.inr (Or.inl ⟨j, j.isLt, i, hi, Or.inl ⟨rfl, rfl⟩⟩))
  sp_int := fun j i h0 hi => by
    refine ⟨fun h => ?_, fun u hu => ?_⟩
    · have := (Sh.sp_inj j.isLt j.isLt (by omega) (by omega) h).2; omega
    · rcases (hQ _ _).1 hu with ⟨h1, -, -⟩ | ⟨j', hj', o', ho', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i', h⟩
      · have := (Sh.sp_mem_R_iff j.isLt).1 h1; omega
      · obtain ⟨rfl, rfl⟩ := Sh.sp_inj j.isLt hj' hi.le ho'.le h1
        exact Or.inr h2
      · obtain ⟨rfl, rfl⟩ := Sh.sp_inj j.isLt hj' hi.le ho' h2
        exact Or.inl (by rw [h1]; rfl)
      · exfalso
        have hm : Sh.sp j i ∈ Sh.ringL := by
          rcases h with ⟨h1, -⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact Sh.rr_mem _
        have := (Sh.sp_mem_ringL_iff j.isLt hi.le).1 hm; omega
  sp_off := fun j i hi k h => by
    have hm : Sh.sp j i ∈ Sh.ringL := by rw [show Sh.sp j i = Sh.rr k from h]; exact Sh.rr_mem _
    have := (Sh.sp_mem_ringL_iff j.isLt hi.le).1 hm; omega
  r_nb := fun i u hu => by
    have hpos := Sh.ringL_pos
    rcases (hQ _ _).1 hu with ⟨h1, -, -⟩ | ⟨j, hj, o, ho, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i', h⟩
    · exact (Sh.ringL_disj_R (Sh.rr_mem i) h1).elim
    · exfalso
      have hm : Sh.sp j o ∈ Sh.ringL := by rw [← h1]; exact Sh.rr_mem _
      have := (Sh.sp_mem_ringL_iff hj ho.le).1 hm; omega
    · have hm : Sh.sp j (o + 1) ∈ Sh.ringL := by rw [← h2]; exact Sh.rr_mem _
      have ho1 := (Sh.sp_mem_ringL_iff hj ho).1 hm
      refine Or.inr (Or.inr ⟨⟨j, hj⟩, ?_, ?_⟩)
      · have : Sh.rr i = Sh.rr (Sh.πr j) := by
          rw [h2, show o + 1 = Sh.len j from ho1, Sh.sp_len, Sh.rr_πr hj]
        rw [Sh.rr_eq_iff, Nat.mod_eq_of_lt (Sh.πr_lt hj)] at this
        exact this
      · show u = Sh.sp j (Sh.len j - 1)
        rw [h1, show Sh.len j - 1 = o by omega]
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left
        rw [h2, Sh.rr_eq_iff]
        have := (Sh.rr_eq_iff).1 h1
        rw [Nat.add_mod, ← this, ← Nat.add_mod]
      · left
        rw [h1, Sh.rr_eq_iff]
        have := (Sh.rr_eq_iff).1 h2
        have h3 : Nat.ModEq Sh.ringL.length (i' + 1) (i + Sh.ringL.length - 1 + 1) := by
          unfold Nat.ModEq
          rw [← this, show i + Sh.ringL.length - 1 + 1 = i + Sh.ringL.length by omega,
            Nat.add_mod_right]
        exact Nat.ModEq.add_right_cancel' 1 h3
  conn := fun j => by
    have hj0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
    have hmono : ∀ a b, Relation.ReflTransGen (fun a b => a ∈ Sh.R ∧ b ∈ Sh.R ∧ Fr.adj a b) a b →
        Q.ReachIn {v | ∀ k, v ≠ Sh.rr k} a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        refine ih.tail ⟨(hQ _ _).2 (Or.inl hbc), fun k e => ?_, fun k e => ?_⟩
        · exact Sh.ringL_disj_R (e ▸ Sh.rr_mem k) hbc.1
        · exact Sh.ringL_disj_R (e ▸ Sh.rr_mem k) hbc.2.1
    exact hmono _ _ (Sh.conn _ (Sh.term_mem_R hj0) _ (Sh.term_mem_R j.isLt))
omit Sh in
lemma infinite_X : Infinite Rg.X := by
  obtain ⟨g, -⟩ := Rg.cycΓ
  refine Infinite.of_injective (fun n : ℕ => (Rg.next ^ (n : ℤ)) g) fun a b h => ?_
  have := RowGraph.zpow_inj h
  exact_mod_cast this
theorem exists_pdisc : ∃ D : PDisc Rg.X Sh.nT, D.Γ.verts = insert D.ω Sh.R ∧ D.ω ∉ Sh.R ∧
    (∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w)) ∧
    ∀ j : Fin Sh.nT, D.t j = Sh.term j := by
  obtain ⟨Q, hQv, hQ⟩ := Sh.exists_Q
  obtain ⟨Q', hv', ha', hface⟩ := (Sh.ringHyp Q hQ).exists_face
  have hQ' : ∀ u w, Q'.adj u w ↔ Sh.E u w := by intro u w; rw [ha']; exact hQ u w
  haveI : Infinite Rg.X := infinite_X
  obtain ⟨ω, hω⟩ := Infinite.exists_notMem_finset Sh.S
  have hωR : ω ∉ Sh.R := fun h => hω (Sh.R_sub_S h)
  set Z : Finset Rg.X := Sh.S \ Sh.R with hZ
  have hspZ : ∀ j, j < Sh.nT → ∀ o, 1 ≤ o → o ≤ Sh.len j → Sh.sp j o ∈ Z := by
    intro j hj o h1 h2
    rw [hZ, Finset.mem_sdiff]
    refine ⟨Sh.sp_mem_S hj h2, fun h => ?_⟩
    have := (Sh.sp_mem_R_iff hj).1 h; omega
  have hrZ : ∀ i, Sh.rr i ∈ Z := by
    intro i
    rw [hZ, Finset.mem_sdiff]
    exact ⟨Sh.rr_mem_S i, fun h => Sh.ringL_disj_R (Sh.rr_mem i) h⟩
  have hsp_reach : ∀ j, j < Sh.nT → ∀ o, 1 ≤ o → o ≤ Sh.len j →
      Q'.ReachIn ↑Z (Sh.sp j 1) (Sh.sp j o) := by
    intro j hj o h1 h2
    induction o with
    | zero => omega
    | succ o ih =>
      rcases Nat.eq_zero_or_pos o with rfl | ho
      · exact Relation.ReflTransGen.refl
      · refine (ih ho (by omega)).tail ⟨(hQ' _ _).2 (Or.inr (Or.inl ⟨j, hj, o, by omega,
          Or.inl ⟨rfl, rfl⟩⟩)), hspZ j hj o ho (by omega), hspZ j hj (o + 1) (by omega) h2⟩
  have hring_reach : ∀ a d, Q'.ReachIn ↑Z (Sh.rr a) (Sh.rr (a + d)) := by
    intro a d
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih =>
      exact ih.tail ⟨(hQ' _ _).2 (Or.inr (Or.inr ⟨a + d, Or.inl ⟨rfl, rfl⟩⟩)), hrZ _, hrZ _⟩
  have H : OmegaHyp Q' Sh.R Z (fun j => Sh.term j) (fun j => Sh.sp j 1) ω :=
    { verts := by
        rw [hv', hQv, hZ]
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hx; by_cases h : x ∈ Sh.R
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        · rintro (h | ⟨h, -⟩)
          · exact Sh.R_sub_S h
          · exact h
      disj := by rw [hZ]; exact Finset.disjoint_sdiff
      ωR := hωR
      t_inj := fun a b h => Fin.ext (Sh.term_inj a.isLt b.isLt h)
      tR := fun j => Sh.term_mem_R j.isLt
      oZ := fun j => hspZ j j.isLt 1 le_rfl (Sh.len_pos j)
      t_o := fun j => (hQ' _ _).2 (Or.inr (Or.inl ⟨j, j.isLt, 0, Sh.len_pos j,
        Or.inl ⟨(Sh.sp_zero j).symm, rfl⟩⟩))
      RZ := fun v hv u hu huv => by
        have huR : u ∉ Sh.R := (Finset.mem_sdiff.1 hu).2
        rcases (hQ' _ _).1 huv with ⟨-, h2, -⟩ | ⟨j, hj, o, ho, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, h⟩
        · exact absurd h2 huR
        · have h0 : o = 0 := (Sh.sp_mem_R_iff hj).1 (h1 ▸ hv)
          subst h0
          exact ⟨⟨j, hj⟩, by rw [h1, Sh.sp_zero], h2.symm⟩
        · have := (Sh.sp_mem_R_iff hj).1 (h2 ▸ hv); omega
        · exfalso
          rcases h with ⟨h1, -⟩ | ⟨-, h1⟩ <;>
            exact Sh.ringL_disj_R (h1 ▸ Sh.rr_mem _) hv
      face := fun j => hface j
      reach := fun j => by
        set j' := finRotate Sh.nT j with hj'
        have h1 := hsp_reach j j.isLt (Sh.len j) (Sh.len_pos j) le_rfl
        have h3 := Q'.reachIn_symm (hsp_reach j' j'.isLt (Sh.len j') (Sh.len_pos j') le_rfl)
        have hj1 : Sh.sp j (Sh.len j) = Sh.rr (Sh.πr j) := by rw [Sh.sp_len, Sh.rr_πr j.isLt]
        have hj2 : Sh.sp j' (Sh.len j') = Sh.rr (Sh.πr j') := by rw [Sh.sp_len, Sh.rr_πr j'.isLt]
        rw [hj1] at h1
        rw [hj2] at h3
        refine Q'.reachIn_trans h1 (Q'.reachIn_trans ?_ h3)
        have hv := Pairing.val_finRotate j
        rw [← hj'] at hv
        by_cases hlt : (j : ℕ) + 1 < Sh.nT
        · rw [Nat.mod_eq_of_lt hlt] at hv
          have hmono := Sh.πr_mono (show (j : ℕ) < j' by omega) j'.isLt
          have := hring_reach (Sh.πr j) (Sh.πr j' - Sh.πr j)
          rwa [Nat.add_sub_cancel' hmono.le] at this
        · have hjv : (j : ℕ) + 1 = Sh.nT := by have := j.isLt; omega
          rw [hjv, Nat.mod_self] at hv
          have hlt' := Sh.πr_lt j.isLt
          have := hring_reach (Sh.πr j) (Sh.πr j' + Sh.ringL.length - Sh.πr j)
          rw [Nat.add_sub_cancel' (by omega), Sh.rr_per] at this
          exact this }
  refine ⟨H.toPDisc, by rw [H.toPDisc_verts, H.toPDisc_ω], by rw [H.toPDisc_ω]; exact hωR,
    fun u w hu hw => ?_, fun j => by rw [H.toPDisc_t]⟩
  rw [H.toPDisc_adj_R hu hw, hQ']
  exact Sh.E_R hu hw
end Shape
end GNW.Five
end

-- === MOD 249: GNW.TorusFiveDiscJDisc ===
section
open Classical
namespace GNW.Five
open GNW GNW.FiveDisc
universe u
namespace RowGraph
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
public structure JDisc (Fr : CoverFrame Rg G) {gs ge : Rg.X} (JR : Rg.JRows gs ge) where
  Sh : Shape Fr
  r₁_eq : Sh.r₁ = JR.r₁
  h_eq : Sh.h = JR.h
  p_eq : Sh.p = JR.p
  q_eq : Sh.q = JR.q
  mem_R : ∀ u, u ∈ Sh.R ↔ (Sh.be = true ∧ u = Sh.eb) ∨ (Sh.te = true ∧ u = Sh.et) ∨ JR.Seg u
  be_iff : Sh.be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.eb
  te_iff : Sh.te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.et
  inner_adj : ∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R
  D : PDisc Rg.X Sh.nT
  verts : D.Γ.verts = insert D.ω Sh.R
  ω_not : D.ω ∉ Sh.R
  adj : ∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w)
  t_eq : ∀ j : Fin Sh.nT, D.t j = Sh.term j
theorem JRows.exists_jdisc (Fr : CoverFrame Rg G) {gs ge : Rg.X} (JR : Rg.JRows gs ge)
    (hfin : (Rg.Jset gs ge).Finite) : Nonempty (JDisc Fr JR) := by
  obtain ⟨Sh, h1, h2, h3, h4, h5, h6, h7, h8⟩ := JR.exists_shape Fr hfin
  obtain ⟨D, hv, hω, hadj, ht⟩ := Sh.exists_pdisc
  exact ⟨⟨Sh, h1, h2, h3, h4, h5, h6, h7, h8, D, hv, hω, hadj, ht⟩⟩
theorem exists_discs_of_rewiring [Finite V0] (Fr : CoverFrame Rg G) {Pm Qm : Rg.X}
    (hRP : Rg.RewiringPoints Pm Qm) :
    ∃ (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)
      (_ : JDisc Fr JRp) (_ : JDisc Fr JRm),
      JRp.p (Rg.row Pm) = Rg.next Pm ∧ JRp.p (Rg.row Qm) = Rg.next Qm ∧
      JRm.q (Rg.row Pm) = Rg.next Pm ∧ JRm.q (Rg.row Qm) = Rg.next Qm ∧
      JRp.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRp.r₁ + JRp.h ∧
      JRm.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRm.r₁ + JRm.h ∧
      (∀ z u, (JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) →
        Fr.proj u = Fr.proj z → u = z) ∧
      (∀ z u, JRp.Inner z → JRm.Seg u → Fr.proj u ≠ Fr.proj z) ∧
      (∀ z u, JRm.Inner z → JRp.Seg u → Fr.proj u ≠ Fr.proj z) := by
  obtain ⟨hfp, hfm, JRp, JRm, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_JRows_rewiring Fr hRP
  obtain ⟨Dp⟩ := JRp.exists_jdisc Fr hfp
  obtain ⟨Dm⟩ := JRm.exists_jdisc Fr hfm
  exact ⟨JRp, JRm, Dp, Dm, h1, h2, h3, h4, h5, h6, h7, h8,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).1,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).2.1,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).2.2⟩
end RowGraph
end GNW.Five
end

-- === MOD 250: GNW.TorusFiveDiscCoversShape ===
section
open Classical
namespace GNW.Five
open GNW
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
namespace Shape
variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)
lemma term_p {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) :
    ∃ j < Sh.nT, Sh.term j = Sh.p i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i - Sh.r₁ := ⟨(i - Sh.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hj : d + Sh.bN < Sh.nL := by unfold nL; omega
  refine ⟨d + Sh.bN, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show d + Sh.bN + 1 - Sh.bN = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = i by push_cast; omega]
  exact Sh.refL_p h1 h2
lemma term_q {i : ℤ} (h1 : Sh.r₁ ≤ i) (h2 : i < Sh.r₁ + Sh.h) :
    ∃ j < Sh.nT, Sh.term j = Sh.q i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i - Sh.r₁ := ⟨(i - Sh.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hdh : d < Sh.h := by omega
  have hnT : Sh.nT = Sh.nL + Sh.h := rfl
  have hj1 : Sh.nL ≤ Sh.nT - (d + 1) := by unfold nT; omega
  have hj2 : Sh.nT - (d + 1) < Sh.nT := by unfold nT; have := Sh.hh; omega
  refine ⟨Sh.nT - (d + 1), hj2, ?_⟩
  have he := (Sh.eIdx_right hj1 hj2).1
  unfold term
  rw [if_neg (by omega), he, show Sh.nT - (Sh.nT - (d + 1)) = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = i by push_cast; omega]
  exact Sh.refR_q h1 h2
lemma term_eb (hbe : Sh.be = true) : ∃ j < Sh.nT, Sh.term j = Sh.eb := by
  have hb : Sh.bN = 1 := by unfold bN; rw [hbe]; rfl
  have hj : 0 < Sh.nL := by unfold nL; omega
  refine ⟨0, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, hb]
  unfold mid
  rw [show Sh.r₁ - 1 + ((0 + 1 - 1 : ℕ) : ℤ) = Sh.r₁ - 1 by simp]
  exact Sh.refL_eb
lemma term_et (hte : Sh.te = true) : ∃ j < Sh.nT, Sh.term j = Sh.et := by
  have ht : Sh.tN = 1 := by unfold tN; rw [hte]; rfl
  have hb := Sh.bN_le
  have hj : Sh.bN + Sh.h < Sh.nL := by unfold nL; omega
  refine ⟨Sh.bN + Sh.h, by unfold nT; omega, ?_⟩
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + Sh.h + 1 - Sh.bN = Sh.h + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((Sh.h + 1 : ℕ) : ℤ) = Sh.r₁ + Sh.h by push_cast; ring]
  exact Sh.refL_et
end Shape
lemma linkage_t_mem_S {V : Type*} {n : ℕ} {D : PDisc V n} {π : Pairing n} (L : D.Linkage π)
    (j : Fin n) : D.t j ∈ L.S := by
  have hh := (L.isPath j).2.1
  have hm : D.t j ∈ L.path j := List.mem_of_mem_head? hh
  unfold PDisc.Linkage.S PDisc.Linkage.sel
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, List.mem_toFinset.2 hm⟩)
namespace CoverFrame
variable (Fr : CoverFrame Rg G)
theorem shape_spans {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {gs ge : Rg.X} (hgs : (gs = Rg.next Pm ∧ ge = Rg.next Qm) ∨ (gs = Pm ∧ ge = Qm))
    (JR : Rg.JRows gs ge) (Sh : Shape Fr) (hr₁ : Sh.r₁ = JR.r₁) (hh : Sh.h = JR.h)
    (hp : Sh.p = JR.p) (hq : Sh.q = JR.q) (hall : ∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R)
    (D : PDisc Rg.X Sh.nT) (hDv : D.Γ.verts = insert D.ω Sh.R)
    (hDadj : ∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w))
    (hDt : ∀ j : Fin Sh.nT, D.t j = Sh.term j) {π : Pairing Sh.nT} (L : D.Linkage π)
    (hT : L.IsTutte) : ∀ v ∈ D.Γ.verts, v ∈ L.S := by
  have hterm : ∀ x, (∃ j < Sh.nT, Sh.term j = x) → x ∈ L.S := by
    rintro x ⟨j, hj, rfl⟩
    have := linkage_t_mem_S L ⟨j, hj⟩
    rwa [hDt] at this
  have hR : ∀ v ∈ D.Γ.verts, v ∉ L.S → v ∈ Sh.R := by
    intro v hv hvS
    rw [hDv, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact absurd (Finset.mem_insert_self _ _) hvS
    · exact hv
  have hinner : ∀ v ∈ D.Γ.verts, v ∉ L.S → JR.Inner v := by
    intro v hv hvS
    rcases (Sh.hR v).1 (hR v hv hvS) with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · exact absurd (hterm _ (Sh.term_eb hbe)) hvS
    · exact absurd (hterm _ (Sh.term_et hte)) hvS
    · have hpr := Sh.hp _ h1 h2
      have hqr := Sh.hq _ h1 h2
      have e3 : Rg.dist (Sh.p (Rg.row v)) v ≠ 0 := by
        intro h0
        have := RowGraph.eq_of_dist hpr h0
        exact hvS (hterm _ ⟨_, (Sh.term_p h1 h2).choose_spec.1,
          (Sh.term_p h1 h2).choose_spec.2.trans this⟩)
      have e4 : Rg.dist v (Sh.q (Rg.row v)) ≠ 0 := by
        intro h0
        have := RowGraph.eq_of_dist hqr.symm h0
        exact hvS (hterm _ ⟨_, (Sh.term_q h1 h2).choose_spec.1,
          (Sh.term_q h1 h2).choose_spec.2.trans this.symm⟩)
      rw [hr₁] at h1
      rw [hr₁, hh] at h2
      rw [hp] at h3 e3
      rw [hq] at h4 e4
      exact ⟨h1, h2, by omega, by omega⟩
  have hin : ∀ v ∈ D.Γ.verts, v ∉ L.S → Rg.Inner Pm Qm v := by
    intro v hv hvS
    obtain ⟨h1, h2⟩ := JR.inner_mem (hinner v hv hvS)
    rcases hgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  refine Fr.covers_spans hRP hG L hT hin (fun v hv hvS w hvw => ?_)
  exact (hDadj v w (hR v hv hvS) (hall v w (hinner v hv hvS) hvw)).2 hvw
end CoverFrame
namespace RowGraph.JDisc
variable {Fr : CoverFrame Rg G} {Pm Qm : Rg.X}
theorem spans_plus (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR) {π : Pairing JD.Sh.nT}
    (L : JD.D.Linkage π) (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S :=
  Fr.shape_spans hRP hG (Or.inl ⟨rfl, rfl⟩) JR JD.Sh JD.r₁_eq JD.h_eq JD.p_eq JD.q_eq
    JD.inner_adj JD.D JD.verts JD.adj JD.t_eq L hT
theorem spans_minus (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR) {π : Pairing JD.Sh.nT}
    (L : JD.D.Linkage π) (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S :=
  Fr.shape_spans hRP hG (Or.inr ⟨rfl, rfl⟩) JR JD.Sh JD.r₁_eq JD.h_eq JD.p_eq JD.q_eq
    JD.inner_adj JD.D JD.verts JD.adj JD.t_eq L hT
end RowGraph.JDisc
end GNW.Five
end

-- === MOD 251: GNW.TorusFiveDiscWConcrete ===
section
open Classical
namespace GNW.Five
open GNW FiveW FiveFlip
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
lemma wc_path {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ (t : ℕ) (g : ℕ → α), g 0 = a ∧ g t = b ∧ (∀ j < t, r (g j) (g (j + 1))) ∧
      (∀ i ≤ t, ∀ j ≤ t, g i = g j → i = j) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun j hj => absurd hj (by omega),
      fun i hi j hj _ => by omega⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t, g, h0, ht, hs, hi⟩ := ih
    by_cases hc : ∃ i ≤ t, g i = c
    · obtain ⟨i, hit, rfl⟩ := hc
      exact ⟨i, g, h0, rfl, fun j hj => hs j (by omega),
        fun i1 h1 j1 h2 e => hi i1 (by omega) j1 (by omega) e⟩
    · push_neg at hc
      refine ⟨t + 1, fun j => if j ≤ t then g j else c, by simp [h0], by simp, ?_, ?_⟩
      · intro j hj
        by_cases hj1 : j + 1 ≤ t
        · simp only [if_pos hj1, if_pos (show j ≤ t by omega)]
          exact hs j (by omega)
        · have : j = t := by omega
          subst this
          simp only [le_refl, if_true, if_neg hj1]
          rw [ht]; exact hbc
      · intro i hi' j hj e
        simp only at e
        split_ifs at e with h1 h2 h2
        · exact hi i h1 j h2 e
        · exact absurd e (hc i h1)
        · exact absurd e.symm (hc j h2)
        · omega
namespace Shape
variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)
lemma wc_term_p {d : ℕ} (hd : d < Sh.h) : Sh.term (Sh.bN + d) = Sh.p (Sh.r₁ + d) := by
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hj : Sh.bN + d < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + d + 1 - Sh.bN = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = Sh.r₁ + d by push_cast; ring]
  exact Sh.refL_p (by omega) (by omega)
lemma wc_term_q {d : ℕ} (hd : d < Sh.h) : Sh.term (Sh.nT - 1 - d) = Sh.q (Sh.r₁ + d) := by
  have hb := Sh.bN_le
  have ht := Sh.tN_le
  have hnT : Sh.nT = Sh.nL + Sh.h := rfl
  have hnL : Sh.nL = Sh.bN + Sh.h + Sh.tN := rfl
  have hj1 : Sh.nL ≤ Sh.nT - 1 - d := by omega
  have hj2 : Sh.nT - 1 - d < Sh.nT := by have := Sh.hh; omega
  have he := (Sh.eIdx_right hj1 hj2).1
  unfold term
  rw [if_neg (by omega), he, show Sh.nT - (Sh.nT - 1 - d) = d + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((d + 1 : ℕ) : ℤ) = Sh.r₁ + d by push_cast; ring]
  exact Sh.refR_q (by omega) (by omega)
lemma wc_term_eb (hb : Sh.bN = 1) : Sh.term 0 = Sh.eb := by
  have hj : 0 < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, hb]
  unfold mid
  rw [show Sh.r₁ - 1 + ((0 + 1 - 1 : ℕ) : ℤ) = Sh.r₁ - 1 by simp]
  exact Sh.refL_eb
lemma wc_term_et (ht : Sh.tN = 1) : Sh.term (Sh.bN + Sh.h) = Sh.et := by
  have hb := Sh.bN_le
  have hj : Sh.bN + Sh.h < Sh.nL := by unfold nL; omega
  have he := (Sh.eIdx_left hj).1
  unfold term
  rw [if_pos hj, he, show Sh.bN + Sh.h + 1 - Sh.bN = Sh.h + 1 by omega]
  unfold mid
  rw [show Sh.r₁ - 1 + ((Sh.h + 1 : ℕ) : ℤ) = Sh.r₁ + Sh.h by push_cast; ring]
  exact Sh.refL_et
lemma wc_nT : Sh.nT = 2 * Sh.h + Sh.bN + Sh.tN := by
  unfold nT nL; ring
end Shape
namespace RowGraph
namespace JDisc
variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)
public def jE (a c : Rg.X) : Prop := a ∈ Rg.Jset gs ge ∧ c = Rg.next a
lemma wc_t_p {d : ℕ} (hd : d < JD.Sh.h) :
    JD.D.t ⟨JD.Sh.bN + d, by rw [JD.Sh.wc_nT]; have := JD.Sh.tN_le; omega⟩ =
      JR.p (JR.r₁ + d) := by
  rw [JD.t_eq, JD.Sh.wc_term_p hd, JD.p_eq, JD.r₁_eq]
lemma wc_t_q {d : ℕ} (hd : d < JD.Sh.h) :
    JD.D.t ⟨JD.Sh.nT - 1 - d, by have := JD.Sh.hh; rw [JD.Sh.wc_nT]; omega⟩ =
      JR.q (JR.r₁ + d) := by
  rw [JD.t_eq, JD.Sh.wc_term_q hd, JD.q_eq, JD.r₁_eq]
lemma wc_seg_R {x : Rg.X} (hx : JR.Seg x) : x ∈ JD.Sh.R := (JD.mem_R x).2 (Or.inr (Or.inr hx))
lemma wc_mem_R {x : Rg.X} (hx : x ∈ Rg.Jset gs ge) : x ∈ JD.Sh.R := JD.wc_seg_R (JR.seg_of_mem hx)
lemma wc_next_R {x : Rg.X} (hx : x ∈ Rg.Jset gs ge) : Rg.next x ∈ JD.Sh.R :=
  JD.wc_seg_R (JR.seg_next_of_mem hx)
lemma wc_p_noin {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) (x : Rg.X) :
    ¬ jE (gs := gs) (ge := ge) x (JR.p i) := by
  rintro ⟨hx, he⟩
  have hx' := (JR.mem x).1 hx
  have hr : Rg.row x = i := by rw [← Rg.row_next x, ← he]; exact JR.hp i h1 h2
  rw [hr] at hx'
  have e1 : x = Rg.prv (JR.p i) := by rw [he, prv_next]
  have e2 := dist_prv (JR.p i)
  rw [← e1] at e2
  omega
lemma wc_q_notmem {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) :
    JR.q i ∉ Rg.Jset gs ge := by
  intro hm
  have := (JR.mem _).1 hm
  rw [JR.hq i h1 h2, dist_self] at this
  omega
lemma wc_q_prv {i : ℤ} (h1 : JR.r₁ ≤ i) (h2 : i < JR.r₁ + JR.h) :
    Rg.prv (JR.q i) ∈ Rg.Jset gs ge := by
  have hpr := JR.hp i h1 h2
  have hqr := JR.hq i h1 h2
  have hpq := JR.hpq i h1 h2
  refine (JR.mem _).2 ?_
  rw [row_prv, hqr]
  have e1 := dist_add (g := JR.p i) (h := JR.q i) (h' := Rg.prv (JR.q i)) (hpr.trans hqr.symm)
    (row_prv _).symm
  have e2 := dist_antisymm (g := JR.q i) (h := Rg.prv (JR.q i)) (row_prv _).symm
  rw [dist_prv] at e1 e2
  exact ⟨h1, h2, by omega, by omega⟩
theorem wc_cover {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    (hJ : ∀ z, JR.Inner z → Rg.Inner Pm Qm z) {j : Fin JD.Sh.nT} {p : ℕ}
    (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)} (L : (JD.D.splitEnd j p hp).Linkage Q)
    (hT : L.IsTutte) : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j) := by
  set S := L.S.image (JD.D.splitProj j) with hSdef
  have hA := PDisc.splitEnd_A_mem_S hp L
  have hB := PDisc.splitEnd_B_mem_S hp L
  have hTS : JD.D.Γ.IsTutte S := PDisc.splitEnd_isTutte hp hA hB hT
  have hωL : (JD.D.splitEnd j p hp).ω ∈ L.S := by
    unfold PDisc.Linkage.S
    exact @Finset.mem_insert_self _ (fun a b => Classical.propDecidable (a = b)) _ _
  have hωS : JD.D.ω ∈ S := Finset.mem_image.2 ⟨some JD.D.ω, hωL, rfl⟩
  have htS : ∀ i, JD.D.t i ∈ S := by
    intro i
    obtain ⟨i', hi'⟩ := PDisc.ws_t_of_old (D := JD.D) (j := j) i
    have := linkage_t_mem_S L i'
    rw [PDisc.splitEnd_t, hi'] at this
    exact Finset.mem_image.2 ⟨_, this, rfl⟩
  have htermS : ∀ x, (∃ k < JD.Sh.nT, JD.Sh.term k = x) → x ∈ S := by
    rintro x ⟨k, hk, rfl⟩
    have := htS ⟨k, hk⟩
    rwa [JD.t_eq] at this
  have hR : ∀ v ∈ JD.D.Γ.verts, v ∉ S → v ∈ JD.Sh.R := by
    intro v hv hvS
    rw [JD.verts, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact absurd hωS hvS
    · exact hv
  have hinner : ∀ v ∈ JD.D.Γ.verts, v ∉ S → JR.Inner v := by
    intro v hv hvS
    rcases (JD.mem_R v).1 (hR v hv hvS) with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
    · exact absurd (htermS _ (JD.Sh.term_eb hbe)) hvS
    · exact absurd (htermS _ (JD.Sh.term_et hte)) hvS
    · have hpr := JR.hp _ h1 h2
      have hqr := JR.hq _ h1 h2
      have h1' : JD.Sh.r₁ ≤ Rg.row v := by rw [JD.r₁_eq]; exact h1
      have h2' : Rg.row v < JD.Sh.r₁ + JD.Sh.h := by rw [JD.r₁_eq, JD.h_eq]; exact h2
      have e3 : Rg.dist (JR.p (Rg.row v)) v ≠ 0 := by
        intro h0
        have := eq_of_dist hpr h0
        obtain ⟨k, hk, hkt⟩ := JD.Sh.term_p h1' h2'
        rw [JD.p_eq] at hkt
        exact hvS (htermS _ ⟨k, hk, hkt.trans this⟩)
      have e4 : Rg.dist v (JR.q (Rg.row v)) ≠ 0 := by
        intro h0
        have := eq_of_dist hqr.symm h0
        obtain ⟨k, hk, hkt⟩ := JD.Sh.term_q h1' h2'
        rw [JD.q_eq] at hkt
        exact hvS (htermS _ ⟨k, hk, hkt.trans this.symm⟩)
      exact ⟨h1, h2, by omega, by omega⟩
  obtain ⟨T, hT4, hTout⟩ := Fr.covers_T hRP
  refine JD.D.Γ.dspans_cover G hG S hTS Fr.proj (fun v hv hvS y hy => ?_) (fun v hv hvS => ?_)
  · obtain ⟨w, hvw, hpw⟩ := Fr.lift_adj v y hy
    have hin := hinner v hv hvS
    exact ⟨w, (JD.adj v w (hR v hv hvS) (JD.inner_adj v w hin hvw)).2 hvw, hpw⟩
  · refine ⟨T, hT4, fun u hu w hw h => ?_⟩
    obtain ⟨hwv, hwS⟩ := JD.D.Γ.dspans_comp_verts hw
    exact hTout w (hJ w (hinner w hwv hwS)) (h ▸ hu)
section E
variable {JD}
lemma wc_hadjE (a c : Rg.X) (h : jE (gs := gs) (ge := ge) a c) : JD.D.Γ.adj a c := by
  obtain ⟨ha, rfl⟩ := h
  exact (JD.adj _ _ (JD.wc_mem_R ha) (JD.wc_next_R ha)).2 (Fr.adj_next a)
lemma wc_hωE (a : Rg.X) : ¬ jE (gs := gs) (ge := ge) a JD.D.ω := by
  rintro ⟨ha, he⟩
  exact JD.ω_not (he ▸ JD.wc_next_R ha)
lemma wc_in_iff (c : Rg.X) : (∃ x, jE (gs := gs) (ge := ge) x c) ↔ Rg.prv c ∈ Rg.Jset gs ge := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [prv_next]
  · intro h; exact ⟨_, h, (next_prv c).symm⟩
lemma wc_out_iff (a : Rg.X) : (∃ w, jE (gs := gs) (ge := ge) a w) ↔ a ∈ Rg.Jset gs ge :=
  ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
lemma wc_hbalE (a : Rg.X) (ha : ∀ i, JD.D.t i ≠ a) :
    (∃ x, jE (gs := gs) (ge := ge) x a) ↔ ∃ w, jE (gs := gs) (ge := ge) a w := by
  rw [wc_in_iff, wc_out_iff]
  have hh := JD.h_eq
  have hnot : ∀ d : ℕ, d < JR.h → a ≠ JR.p (JR.r₁ + d) ∧ a ≠ JR.q (JR.r₁ + d) := by
    intro d hd
    refine ⟨fun e => ha _ ((JD.wc_t_p (d := d) (by omega)).trans e.symm),
      fun e => ha _ ((JD.wc_t_q (d := d) (by omega)).trans e.symm)⟩
  constructor
  · intro hm
    obtain ⟨h1, h2, h3, h4⟩ := (JR.mem _).1 hm
    rw [row_prv] at h1 h2 h3 h4
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = Rg.row a - JR.r₁ :=
      ⟨(Rg.row a - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hq := (hnot d (by omega)).2
    rw [show JR.r₁ + (d : ℤ) = Rg.row a by omega] at hq
    have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row a)) (h := Rg.prv a) (h' := a)
      (hpr.trans (row_prv a).symm) (row_prv a)
    have e2 := dist_add (g := Rg.prv a) (h := a) (h' := JR.q (Rg.row a)) (row_prv a) hqr.symm
    have e3 := dist_antisymm (g := a) (h := Rg.prv a) (row_prv a).symm
    rw [dist_prv] at e3
    have e4 : Rg.dist a (JR.q (Rg.row a)) ≠ 0 := fun h0 => hq (eq_of_dist hqr.symm h0)
    exact (JR.mem _).2 ⟨h1, h2, by omega, by omega⟩
  · intro hm
    obtain ⟨h1, h2, h3, h4⟩ := (JR.mem _).1 hm
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = Rg.row a - JR.r₁ :=
      ⟨(Rg.row a - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hp' := (hnot d (by omega)).1
    rw [show JR.r₁ + (d : ℤ) = Rg.row a by omega] at hp'
    have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have e1 := dist_add (g := JR.p (Rg.row a)) (h := a) (h' := Rg.prv a) hpr (row_prv a).symm
    have e2 := dist_add (g := Rg.prv a) (h := a) (h' := JR.q (Rg.row a)) (row_prv a) hqr.symm
    have e3 := dist_antisymm (g := a) (h := Rg.prv a) (row_prv a).symm
    rw [dist_prv] at e1 e3
    have e4 : Rg.dist (JR.p (Rg.row a)) a ≠ 0 := fun h0 => hp' (eq_of_dist hpr h0).symm
    refine (JR.mem _).2 ⟨by rw [row_prv]; exact h1, by rw [row_prv]; exact h2, ?_, ?_⟩
    · rw [row_prv]; omega
    · rw [row_prv]; omega
lemma wc_classify (i : Fin JD.Sh.nT) :
    (JD.Sh.bN ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h →
      (∃ w, jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧ ∀ x, ¬ jE (gs := gs) (ge := ge) x (JD.D.t i)) ∧
    (JD.Sh.bN + JD.Sh.h + JD.Sh.tN ≤ i.val →
      (∃ x, jE (gs := gs) (ge := ge) x (JD.D.t i)) ∧ ∀ w, ¬ jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧
    ((i.val < JD.Sh.bN ∨ (JD.Sh.bN + JD.Sh.h ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + JD.Sh.tN)) →
      (∀ w, ¬ jE (gs := gs) (ge := ge) (JD.D.t i) w) ∧
        ∀ x, ¬ jE (gs := gs) (ge := ge) x (JD.D.t i)) := by
  have hb := JD.Sh.bN_le
  have ht := JD.Sh.tN_le
  have hnT := JD.Sh.wc_nT
  have hh := JD.h_eq
  have hiN := i.isLt
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · set d := i.val - JD.Sh.bN with hd
    have hi : i = ⟨JD.Sh.bN + d, by omega⟩ := Fin.ext (show i.val = JD.Sh.bN + d by omega)
    rw [hi, JD.wc_t_p (by omega)]
    refine ⟨⟨_, JR.p_mem (by omega) (by omega), rfl⟩, fun x => ?_⟩
    exact wc_p_noin (by omega) (by omega) x
  · set d := JD.Sh.nT - 1 - i.val with hd
    have hi : i = ⟨JD.Sh.nT - 1 - d, by omega⟩ :=
      Fin.ext (show i.val = JD.Sh.nT - 1 - d by omega)
    rw [hi, JD.wc_t_q (by omega)]
    refine ⟨⟨_, wc_q_prv (by omega) (by omega), (next_prv _).symm⟩, fun w ⟨hw, _⟩ => ?_⟩
    exact wc_q_notmem (by omega) (by omega) hw
  · have hrow : Rg.row (JD.D.t i) = JR.r₁ - 1 ∨ Rg.row (JD.D.t i) = JR.r₁ + JR.h := by
      rcases h1 with h1 | ⟨h1, h2⟩
      · have hb1 : JD.Sh.bN = 1 := by omega
        have hi : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi, JD.t_eq, JD.Sh.wc_term_eb hb1, JD.Sh.heb, JD.r₁_eq]
        left; rfl
      · have ht1 : JD.Sh.tN = 1 := by omega
        have hi : i = ⟨JD.Sh.bN + JD.Sh.h, by omega⟩ :=
          Fin.ext (show i.val = JD.Sh.bN + JD.Sh.h by omega)
        rw [hi, JD.t_eq, JD.Sh.wc_term_et ht1, JD.Sh.het, JD.r₁_eq, JD.h_eq]
        right; rfl
    refine ⟨fun w ⟨hw, _⟩ => ?_, fun x ⟨hx, he⟩ => ?_⟩
    · have := (JR.mem _).1 hw
      omega
    · have := (JR.mem _).1 hx
      have hr : Rg.row x = Rg.row (JD.D.t i) := by rw [he, Rg.row_next]
      omega
end E
lemma wc_path_J {gs ge : Rg.X} (h : Rg.Reach gs ge) :
    ∃ (t : ℕ) (g : ℕ → Rg.X), g 0 = gs ∧ g t = ge ∧ (∀ j < t, Rg.arc (g j) (g (j + 1))) ∧
      (∀ i ≤ t, ∀ j ≤ t, g i = g j → i = j) ∧ ∀ j ≤ t, g j ∈ Rg.Jset gs ge := by
  obtain ⟨t, g, h0, ht, hs, hi⟩ := wc_path h
  refine ⟨t, g, h0, ht, hs, hi, fun j hj => ⟨?_, ?_⟩⟩
  · have key : ∀ j, j ≤ t → Rg.Reach gs (g j) := by
      intro j
      induction j with
      | zero => intro _; rw [h0]; exact Relation.ReflTransGen.refl
      | succ j ih => intro hj1; exact (ih (by omega)).tail (hs j (by omega))
    exact key j hj
  · have key : ∀ m, ∀ j, j + m = t → Rg.Reach (g j) ge := by
      intro m
      induction m with
      | zero => intro j hj; rw [show j = t by omega, ht]; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro j hj
        exact Relation.ReflTransGen.head (hs j (by omega)) (ih (j + 1) (by omega))
    exact key (t - j) j (by omega)
theorem witness_plus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR)
    (hp0 : JR.p (Rg.row Pm) = Rg.next Pm) (hpt : JR.p (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (a b : ℕ) (hab : a < b) (hbh : b < JD.Sh.h),
      (a : ℤ) = Rg.row Pm - JR.r₁ ∧ (b : ℤ) = Rg.row Qm - JR.r₁ ∧
      ∃ p, ∃ hp : JD.D.SplitOK ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ p,
      ∃ (Q : Pairing (JD.Sh.nT + 1)) (L : (JD.D.splitEnd ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ p hp).Linkage Q),
        L.IsTutte ∧
        (∀ k (hk : k < JD.Sh.h), (Q.π ⟨if k < a then JD.Sh.bN + k else JD.Sh.bN + k + 1, by
            have := JD.Sh.wc_nT; split_ifs <;> omega⟩).val =
          JD.Sh.bN + JD.Sh.h + JD.Sh.tN + 1 + (JD.Sh.h - 1 - k)) ∧
        (∀ i : Fin (JD.Sh.nT + 1), (i.val < JD.Sh.bN ∨ i.val = JD.Sh.bN + a ∨
          (JD.Sh.bN + JD.Sh.h + 1 ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + 1 + JD.Sh.tN)) →
          Q.π i = i) ∧
        ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj ⟨JD.Sh.bN + b, by
          have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩) := by
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
  have hreach : Rg.Reach (Rg.next Pm) (Rg.next Qm) := hRP.2.2.1
  have hh := JD.h_eq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = Rg.row Pm - JR.r₁ :=
    ⟨(Rg.row Pm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = Rg.row Qm - JR.r₁ :=
    ⟨(Rg.row Qm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hab : a < b := by omega
  have hbh : b < JD.Sh.h := by omega
  obtain ⟨t, g, h0, ht, hs, hi, hJ⟩ := wc_path_J hreach
  have ht1 : 1 ≤ t := by
    by_contra h'
    have : t = 0 := by omega
    subst this
    have := congrArg Rg.row (h0.symm.trans ht)
    rw [Rg.row_next, Rg.row_next] at this
    omega
  have hcl := fun i => wc_classify (gs := Rg.next Pm) (ge := Rg.next Qm) (JD := JD) i
  have hu0 : g 0 = JD.D.t ⟨JD.Sh.bN + a, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := by
    rw [h0, JD.wc_t_p (d := a) (by omega), show JR.r₁ + (a : ℤ) = Rg.row Pm by omega, hp0]
  have hut : g t = JD.D.t ⟨JD.Sh.bN + b, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := by
    rw [ht, JD.wc_t_p (d := b) (by omega), show JR.r₁ + (b : ℤ) = Rg.row Qm by omega, hpt]
  obtain ⟨p, hp, Q, L, hπ, hfix, hnc, hleaves, -, -⟩ :=
    flip_witness_pos (V := Rg.X) (u := g) (v := fun j => Rg.next (g j)) hab hbh JD.Sh.bN_le
      JD.Sh.tN_le JD.Sh.wc_nT JD.D (jE (gs := Rg.next Pm) (ge := Rg.next Qm))
      wc_hadjE wc_hωE (fun a b c h1 h2 => h1.2.trans h2.2.symm)
      (fun a b c h1 h2 => Rg.next.injective (h1.2.symm.trans h2.2)) wc_hbalE
      (fun i h1 h2 => (hcl i).1 ⟨h1, h2⟩) (fun i h1 => (hcl i).2.1 h1)
      (fun i h1 => (hcl i).2.2 h1) ht1 (fun j hj => ⟨hJ j hj, rfl⟩) hi
      (fun j hj hne => (JD.adj _ _ (JD.wc_mem_R (hJ (j + 1) (by omega)))
        (JD.wc_next_R (hJ j (by omega)))).2 (Fr.adj_symm _ _ ((Fr.adj_iff _ _).2
          ⟨Ne.symm hne, by rw [prv_next]; exact hs j hj⟩))) hu0 hut
  obtain ⟨L', hT', -⟩ := PDisc.lemma1 _ Q hnc hleaves L
  exact ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L', hT', hπ, hfix,
    JD.wc_cover hRP hG (fun z hz => Or.inl (JR.inner_mem hz)) hp L' hT'⟩
theorem witness_minus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR)
    (hq0 : JR.q (Rg.row Pm) = Rg.next Pm) (hqt : JR.q (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (a b : ℕ) (hab : a < b) (hbh : b < JD.Sh.h),
      (a : ℤ) = Rg.row Pm - JR.r₁ ∧ (b : ℤ) = Rg.row Qm - JR.r₁ ∧
      ∃ p, ∃ hp : JD.D.SplitOK ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by
          have := JD.Sh.wc_nT; omega⟩ p,
      ∃ (Q : Pairing (JD.Sh.nT + 1)) (L : (JD.D.splitEnd ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN +
          (JD.Sh.h - 1 - a), by have := JD.Sh.wc_nT; omega⟩ p hp).Linkage Q),
        L.IsTutte ∧
        (∀ k (hk : k < JD.Sh.h), (Q.π ⟨JD.Sh.bN + k, by have := JD.Sh.wc_nT; omega⟩).val =
          if JD.Sh.h - 1 - k < JD.Sh.h - 1 - b then
            JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - k)
          else JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - k) + 1) ∧
        (∀ i : Fin (JD.Sh.nT + 1), (i.val < JD.Sh.bN ∨
          (JD.Sh.bN + JD.Sh.h ≤ i.val ∧ i.val < JD.Sh.bN + JD.Sh.h + JD.Sh.tN) ∨
          i.val = JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b)) → Q.π i = i) ∧
        ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN +
          (JD.Sh.h - 1 - a), by have := JD.Sh.wc_nT; omega⟩) := by
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : (2 : ℤ) ≤ Rg.k := by exact_mod_cast Rg.hk2
  have hreach : Rg.Reach Pm Qm := hRP.2.1
  have hh := JD.h_eq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = Rg.row Pm - JR.r₁ :=
    ⟨(Rg.row Pm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = Rg.row Qm - JR.r₁ :=
    ⟨(Rg.row Qm - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hab : a < b := by omega
  have hbh : b < JD.Sh.h := by omega
  obtain ⟨t, g, h0, ht, hs, hi, hJ⟩ := wc_path_J hreach
  have ht1 : 1 ≤ t := by
    by_contra h'
    have : t = 0 := by omega
    subst this
    have := congrArg Rg.row (h0.symm.trans ht)
    omega
  have hcl := fun i => wc_classify (gs := Pm) (ge := Qm) (JD := JD) i
  have hnT := JD.Sh.wc_nT
  have hv0 : Rg.next (g 0) = JD.D.t ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by
      omega⟩ := by
    have e : (⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - a), by omega⟩ : Fin JD.Sh.nT) =
        ⟨JD.Sh.nT - 1 - a, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, h0, JD.wc_t_q (d := a) (by omega), show JR.r₁ + (a : ℤ) = Rg.row Pm by omega, hq0]
  have hvt : Rg.next (g t) = JD.D.t ⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b), by
      omega⟩ := by
    have e : (⟨JD.Sh.bN + JD.Sh.h + JD.Sh.tN + (JD.Sh.h - 1 - b), by omega⟩ : Fin JD.Sh.nT) =
        ⟨JD.Sh.nT - 1 - b, by omega⟩ := Fin.ext (by simp; omega)
    rw [e, ht, JD.wc_t_q (d := b) (by omega), show JR.r₁ + (b : ℤ) = Rg.row Qm by omega, hqt]
  obtain ⟨p, hp, Q, L, hπ, hfix, hnc, hleaves, -, -⟩ :=
    flip_witness_neg (V := Rg.X) (u := g) (v := fun j => Rg.next (g j)) hab hbh JD.Sh.bN_le
      JD.Sh.tN_le JD.Sh.wc_nT JD.D (jE (gs := Pm) (ge := Qm))
      wc_hadjE wc_hωE (fun a b c h1 h2 => h1.2.trans h2.2.symm)
      (fun a b c h1 h2 => Rg.next.injective (h1.2.symm.trans h2.2)) wc_hbalE
      (fun i h1 h2 => (hcl i).1 ⟨h1, h2⟩) (fun i h1 => (hcl i).2.1 h1)
      (fun i h1 => (hcl i).2.2 h1) ht1 (fun j hj => ⟨hJ j hj, rfl⟩) hi
      (fun j hj hne => (JD.adj _ _ (JD.wc_mem_R (hJ (j + 1) (by omega)))
        (JD.wc_next_R (hJ j (by omega)))).2 (Fr.adj_symm _ _ ((Fr.adj_iff _ _).2
          ⟨Ne.symm hne, by rw [prv_next]; exact hs j hj⟩))) hv0 hvt
  obtain ⟨L', hT', -⟩ := PDisc.lemma1 _ Q hnc hleaves L
  exact ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L', hT', hπ, hfix,
    JD.wc_cover hRP hG (fun z hz => Or.inr (JR.inner_mem hz)) hp L' hT'⟩
end JDisc
end RowGraph
end GNW.Five
end

-- === MOD 252: GNW.TorusFiveDiscWPaths ===
section
open Classical
namespace GNW.Five
open GNW
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}
lemma wp_term_mem {V : Type*} {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P)
    (i k : Fin n) (h : D.t k ∈ L.path i) : k = i ∨ k = P.π i := by
  by_contra hc
  push_neg at hc
  have hd := L.disj i k hc.1 hc.2
  have hk : D.t k ∈ L.path k := List.mem_of_mem_head? (L.isPath k).2.1
  exact hd h hk
lemma wp_mem_S {V : Type*} {n : ℕ} {D : PDisc V n} {P : Pairing n} (L : D.Linkage P) {x : V}
    (hx : x ∈ L.S) : x = D.ω ∨ ∃ i, x ∈ L.path i := by
  unfold PDisc.Linkage.S at hx
  rcases Finset.mem_insert.1 hx with h | h
  · exact Or.inl h
  · unfold PDisc.Linkage.sel at h
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Or.inr ⟨i, List.mem_toFinset.1 hi⟩
lemma wl_single {V : Type*} {l : List V} {x : V} (hn : l.Nodup) (hh : l.head? = some x)
    (hl : l.getLast? = some x) : l = [x] := by
  cases l with
  | nil => simp at hh
  | cons y rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil => rfl
    | cons z rest' =>
      exfalso
      rw [List.getLast?_cons_cons] at hl
      exact (List.nodup_cons.1 hn).1 (List.mem_of_mem_getLast? hl)
namespace RowGraph.JDisc
variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)
lemma wp_inner_of {v : Rg.X} (hv : v ∈ JD.D.Γ.verts) (hω : v ≠ JD.D.ω)
    (hterm : ∀ k, JD.D.t k ≠ v) : JR.Inner v := by
  have hterm' : ∀ x, (∃ j < JD.Sh.nT, JD.Sh.term j = x) → x ≠ v := by
    rintro x ⟨j, hj, rfl⟩ e
    exact hterm ⟨j, hj⟩ (by rw [JD.t_eq]; exact e)
  have hvR : v ∈ JD.Sh.R := by
    rw [JD.verts, Finset.mem_insert] at hv
    rcases hv with h | h
    · exact absurd h hω
    · exact h
  rcases (JD.mem_R v).1 hvR with ⟨hbe, rfl⟩ | ⟨hte, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · exact absurd rfl (hterm' _ (JD.Sh.term_eb hbe))
  · exact absurd rfl (hterm' _ (JD.Sh.term_et hte))
  · have hpr := JR.hp _ h1 h2
    have hqr := JR.hq _ h1 h2
    have h1' : JD.Sh.r₁ ≤ Rg.row v := by rw [JD.r₁_eq]; exact h1
    have h2' : Rg.row v < JD.Sh.r₁ + JD.Sh.h := by rw [JD.r₁_eq, JD.h_eq]; exact h2
    have e3 : Rg.dist (JR.p (Rg.row v)) v ≠ 0 := by
      intro h0
      have := eq_of_dist hpr h0
      obtain ⟨k, hk, hkt⟩ := JD.Sh.term_p h1' h2'
      rw [JD.p_eq] at hkt
      exact hterm' _ ⟨k, hk, hkt⟩ this
    have e4 : Rg.dist v (JR.q (Rg.row v)) ≠ 0 := by
      intro h0
      have := eq_of_dist hqr.symm h0
      obtain ⟨k, hk, hkt⟩ := JD.Sh.term_q h1' h2'
      rw [JD.q_eq] at hkt
      exact hterm' _ ⟨k, hk, hkt⟩ this.symm
    exact ⟨h1, h2, by omega, by omega⟩
lemma wl_inner_not_term {u : Rg.X} (hu : JR.Inner u) (k : Fin JD.Sh.nT) : JD.D.t k ≠ u := by
  intro e
  have hb := JD.Sh.bN_le
  have ht := JD.Sh.tN_le
  have hnT := JD.Sh.wc_nT
  have hh := JD.h_eq
  have hkN := k.isLt
  obtain ⟨h1, h2, h3, h4⟩ := hu
  by_cases hk1 : JD.Sh.bN ≤ k.val ∧ k.val < JD.Sh.bN + JD.Sh.h
  · set d := k.val - JD.Sh.bN with hd
    have hk : k = ⟨JD.Sh.bN + d, by omega⟩ := Fin.ext (show k.val = JD.Sh.bN + d by omega)
    rw [hk, JD.wc_t_p (by omega)] at e
    have hr : Rg.row u = JR.r₁ + d := by rw [← e]; exact JR.hp _ (by omega) (by omega)
    rw [hr, ← e, dist_self] at h3
    omega
  · by_cases hk2 : JD.Sh.bN + JD.Sh.h + JD.Sh.tN ≤ k.val
    · set d := JD.Sh.nT - 1 - k.val with hd
      have hk : k = ⟨JD.Sh.nT - 1 - d, by omega⟩ :=
        Fin.ext (show k.val = JD.Sh.nT - 1 - d by omega)
      rw [hk, JD.wc_t_q (by omega)] at e
      have hr : Rg.row u = JR.r₁ + d := by rw [← e]; exact JR.hq _ (by omega) (by omega)
      rw [hr, ← e, dist_self] at h4
      omega
    · rcases (show k.val < JD.Sh.bN ∨ k.val = JD.Sh.bN + JD.Sh.h by omega) with hk3 | hk3
      · have hb1 : JD.Sh.bN = 1 := by omega
        have hk : k = ⟨0, by omega⟩ := Fin.ext (show k.val = 0 by omega)
        rw [hk, JD.t_eq, JD.Sh.wc_term_eb hb1] at e
        have := JD.Sh.heb
        rw [e, JD.r₁_eq] at this
        omega
      · have ht1 : JD.Sh.tN = 1 := by omega
        have hk : k = ⟨JD.Sh.bN + JD.Sh.h, by omega⟩ := Fin.ext hk3
        rw [hk, JD.t_eq, JD.Sh.wc_term_et ht1] at e
        have := JD.Sh.het
        rw [e, JD.r₁_eq, JD.h_eq] at this
        omega
variable {j : Fin JD.Sh.nT} {p : ℕ} (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)}
  (L : (JD.D.splitEnd j p hp).Linkage Q)
lemma wp_not_both (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ¬ (some (JD.D.t j) ∈ L.path i ∧ none ∈ L.path i) := by
  rintro ⟨hA, hB⟩
  have hA' : (JD.D.splitEnd j p hp).t (Fin.castSucc j) ∈ L.path i := by
    rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]; exact hA
  have hB' : (JD.D.splitEnd j p hp).t j.succ ∈ L.path i := by
    rw [PDisc.splitEnd_t, PDisc.splitT_succ]; exact hB
  have hne := PDisc.castSucc_ne_succ_sp (j := j)
  rcases wp_term_mem L i _ hA' with h1 | h1 <;> rcases wp_term_mem L i _ hB' with h2 | h2
  · exact hne (h1.trans h2.symm)
  · exact hQ (by rw [h1, h2])
  · exact hQ (by rw [h2, h1, Q.invol])
  · exact hne (h1.trans h2.symm)
theorem wp_isPathFT (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    JD.D.Γ.IsPathFT ((L.path i).map (JD.D.splitProj j)) (JD.D.t (PDisc.splitIdx j i))
      (JD.D.t (PDisc.splitIdx j (Q.π i))) := by
  have h := PDisc.splitEnd_isPathFT_proj hp (L.isPath i) (JD.wp_not_both hp L hQ i)
  rwa [PDisc.splitEnd_t, PDisc.splitT_proj, PDisc.splitT_proj] at h
lemma wp_ne_ω (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ≠ JD.D.ω := by
  intro x hx e
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := PDisc.splitProj_eq_ω e
  subst this
  exact L.avoid i hy
lemma wp_mem_R' (i : Fin (JD.Sh.nT + 1)) :
    ∀ y ∈ L.path i, JD.D.splitProj j y ∈ JD.Sh.R := by
  intro y hy
  have hv : y ∈ (JD.D.splitEnd j p hp).Γ.verts := (L.isPath i).1.2.2.2 y hy
  rw [PDisc.splitEnd_verts, Finset.mem_insertNone] at hv
  have hD : JD.D.splitProj j y ∈ JD.D.Γ.verts := by
    cases y with
    | none => exact JD.D.Γ.adj_mem' (JD.D.t_adj j)
    | some v => exact hv v rfl
  have hne : JD.D.splitProj j y ≠ JD.D.ω := fun e => by
    have := PDisc.splitProj_eq_ω e
    subst this
    exact L.avoid i hy
  rw [JD.verts, Finset.mem_insert] at hD
  rcases hD with h | h
  · exact absurd h hne
  · exact h
lemma wp_mem_R (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ∈ JD.Sh.R := by
  intro x hx
  have hv := (JD.wp_isPathFT hp L hQ i).1.2.2.2 x hx
  rw [JD.verts, Finset.mem_insert] at hv
  rcases hv with h | h
  · exact absurd h (JD.wp_ne_ω hp L i x hx)
  · exact h
lemma wp_term (i : Fin (JD.Sh.nT + 1)) (k : Fin JD.Sh.nT)
    (hk : JD.D.t k ∈ (L.path i).map (JD.D.splitProj j)) :
    JD.D.t k = JD.D.t (PDisc.splitIdx j i) ∨ JD.D.t k = JD.D.t (PDisc.splitIdx j (Q.π i)) := by
  obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hk
  obtain ⟨k', hk'⟩ : ∃ k', (JD.D.splitEnd j p hp).t k' = y := by
    by_cases hkj : k = j
    · subst hkj
      rcases PDisc.splitProj_eq_t_iff.1 hyk with rfl | rfl
      · exact ⟨k.succ, by rw [PDisc.splitEnd_t, PDisc.splitT_succ]⟩
      · exact ⟨Fin.castSucc k, by rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]⟩
    · have hne : JD.D.t k ≠ JD.D.t j := fun e => hkj (JD.D.t_inj e)
      have hy' := PDisc.splitProj_eq_some hyk hne
      obtain ⟨k', hk'⟩ := PDisc.ws_t_of_old (D := JD.D) (j := j) k
      exact ⟨k', by rw [PDisc.splitEnd_t, hk', hy']⟩
  rw [← hk'] at hy
  rcases wp_term_mem L i k' hy with rfl | rfl
  · left
    rw [← hyk, ← hk', PDisc.splitEnd_t, PDisc.splitT_proj]
  · right
    rw [← hyk, ← hk', PDisc.splitEnd_t, PDisc.splitT_proj]
theorem wp_inner (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    ∀ x ∈ (L.path i).map (JD.D.splitProj j), x ≠ JD.D.t (PDisc.splitIdx j i) →
      x ≠ JD.D.t (PDisc.splitIdx j (Q.π i)) → JR.Inner x := by
  intro x hx h1 h2
  have hv := (JD.wp_isPathFT hp L hQ i).1.2.2.2 x hx
  refine JD.wp_inner_of hv (JD.wp_ne_ω hp L i x hx) fun k e => ?_
  rcases JD.wp_term hp L i k (e ▸ hx) with h | h
  · exact h1 (e ▸ h)
  · exact h2 (e ▸ h)
theorem wp_chainG (hQ : Q.π (Fin.castSucc j) ≠ j.succ) (i : Fin (JD.Sh.nT + 1)) :
    (((L.path i).map (JD.D.splitProj j)).map Fr.proj).IsChain G.Adj := by
  set l := (L.path i).map (JD.D.splitProj j) with hl
  have hP := (JD.wp_isPathFT hp L hQ i).1
  have hR := JD.wp_mem_R hp L hQ i
  rw [List.isChain_iff_getElem]
  intro k hk
  rw [List.length_map] at hk
  simp only [List.getElem_map]
  have hc := (List.isChain_iff_getElem.1 hP.2.1) k hk
  have ha := hR (l[k]'(by omega)) (List.getElem_mem _)
  have hb := hR (l[k + 1]'hk) (List.getElem_mem _)
  exact Fr.proj_adj _ _ ((JD.adj _ _ ha hb).1 hc)
theorem wp_cover (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j)) :
    ∀ v ∈ JD.D.Γ.verts, v ≠ JD.D.ω → ∃ i, v ∈ (L.path i).map (JD.D.splitProj j) := by
  intro v hv hω
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hcov v hv)
  rcases wp_mem_S L hx with h | ⟨i, hi⟩
  · exact absurd (by rw [h]; rfl) hω
  · exact ⟨i, List.mem_map.2 ⟨x, hi, rfl⟩⟩
theorem wp_cover_inner (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j)) {z : Rg.X}
    (hz : JR.Inner z) : ∃ i, z ∈ (L.path i).map (JD.D.splitProj j) := by
  have hR : z ∈ JD.Sh.R := JD.wc_seg_R ⟨hz.1, hz.2.1, hz.2.2.1.le, hz.2.2.2.le⟩
  have hv : z ∈ JD.D.Γ.verts := by rw [JD.verts]; exact Finset.mem_insert_of_mem hR
  exact JD.wp_cover hp L hcov z hv fun e => JD.ω_not (e ▸ hR)
end RowGraph.JDisc
end GNW.Five
end

-- === MOD 253: GNW.TorusFiveGlue ===
section
namespace GNW
open SimpleGraph
section ListAdj
variable {α : Type*}
public def fgAdjIn (l : List α) (a b : α) : Prop :=
  ∃ i, ∃ h : i + 1 < l.length, l[i] = a ∧ l[i + 1] = b
lemma fg_head_idx {l : List α} {x : α} (hh : l.head? = some x) :
    ∃ h : 0 < l.length, l[0] = x := by
  rw [List.head?_eq_getElem?] at hh
  exact List.getElem?_eq_some_iff.1 hh
lemma fg_last_idx {l : List α} {y : α} (hl : l.getLast? = some y) :
    ∃ h : l.length - 1 < l.length, l[l.length - 1] = y := by
  rw [List.getLast?_eq_getElem?] at hl
  exact List.getElem?_eq_some_iff.1 hl
lemma fg_head_mem {l : List α} {x : α} (hh : l.head? = some x) : x ∈ l := by
  obtain ⟨h, hx⟩ := fg_head_idx hh
  rw [← hx]
  exact List.getElem_mem h
lemma fg_last_mem {l : List α} {y : α} (hl : l.getLast? = some y) : y ∈ l := by
  obtain ⟨h, hy⟩ := fg_last_idx hl
  rw [← hy]
  exact List.getElem_mem h
lemma fg_mem_of_adjIn {l : List α} {a b : α} (h : fgAdjIn l a b) : a ∈ l ∧ b ∈ l := by
  obtain ⟨i, hi, ha, hb⟩ := h
  rw [← ha, ← hb]
  exact ⟨List.getElem_mem _, List.getElem_mem _⟩
lemma fg_ne_of_adjIn {l : List α} (hnd : l.Nodup) {a b : α} (h : fgAdjIn l a b) : a ≠ b := by
  obtain ⟨i, hi, ha, hb⟩ := h
  intro hab
  have := (hnd.getElem_inj_iff).1 (ha.trans (hab.trans hb.symm))
  omega
lemma fg_pred_unique {l : List α} (hnd : l.Nodup) {a a' v : α} (h : fgAdjIn l a v)
    (h' : fgAdjIn l a' v) : a' = a := by
  obtain ⟨i, hi, ha, hv⟩ := h
  obtain ⟨j, hj, ha', hv'⟩ := h'
  have hij : j + 1 = i + 1 := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  obtain rfl : j = i := by omega
  exact ha'.symm.trans ha
lemma fg_succ_unique {l : List α} (hnd : l.Nodup) {v b b' : α} (h : fgAdjIn l v b)
    (h' : fgAdjIn l v b') : b' = b := by
  obtain ⟨i, hi, hv, hb⟩ := h
  obtain ⟨j, hj, hv', hb'⟩ := h'
  obtain rfl : j = i := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  exact hb'.symm.trans hb
lemma fg_pred_ne_succ {l : List α} (hnd : l.Nodup) {a v b : α} (h : fgAdjIn l a v)
    (h' : fgAdjIn l v b) : a ≠ b := by
  obtain ⟨i, hi, ha, hv⟩ := h
  obtain ⟨j, hj, hv', hb⟩ := h'
  have hij : j = i + 1 := (hnd.getElem_inj_iff).1 (hv'.trans hv.symm)
  intro hab
  have := (hnd.getElem_inj_iff).1 (ha.trans (hab.trans hb.symm))
  omega
lemma fg_not_adjIn_head {l : List α} (hnd : l.Nodup) {a v : α} (hh : l.head? = some v) :
    ¬ fgAdjIn l a v := by
  rintro ⟨i, hi, -, hv⟩
  obtain ⟨h0, h0v⟩ := fg_head_idx hh
  have := (hnd.getElem_inj_iff).1 (hv.trans h0v.symm)
  omega
lemma fg_not_adjIn_last {l : List α} (hnd : l.Nodup) {v b : α} (hl : l.getLast? = some v) :
    ¬ fgAdjIn l v b := by
  rintro ⟨i, hi, hv, -⟩
  obtain ⟨h1, h1v⟩ := fg_last_idx hl
  have := (hnd.getElem_inj_iff).1 (hv.trans h1v.symm)
  omega
lemma fg_exists_pred {l : List α} {v x : α} (hv : v ∈ l) (hh : l.head? = some x) (hne : v ≠ x) :
    ∃ a, fgAdjIn l a v := by
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨h0, h0x⟩ := fg_head_idx hh
  cases k with
  | zero => exact absurd (hkv.symm.trans h0x) hne
  | succ j => exact ⟨l[j], j, hk, rfl, hkv⟩
lemma fg_exists_succ {l : List α} {v y : α} (hv : v ∈ l) (hl : l.getLast? = some y) (hne : v ≠ y) :
    ∃ b, fgAdjIn l v b := by
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hv
  obtain ⟨h1, h1y⟩ := fg_last_idx hl
  have hk1 : k + 1 < l.length := by
    by_contra hc
    obtain rfl : k = l.length - 1 := by omega
    exact hne (hkv.symm.trans h1y)
  exact ⟨l[k + 1], k, hk1, hkv, rfl⟩
lemma fg_sub_core {l : List α} (hnd : l.Nodup) {x y a b : α} (hh : l.head? = some x)
    (hl : l.getLast? = some y) (hadj : fgAdjIn l a b) (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) :
    ∀ z ∈ l, z = a ∨ z = b := by
  obtain ⟨i, hi, hia, hib⟩ := hadj
  obtain ⟨h0, h0x⟩ := fg_head_idx hh
  obtain ⟨h1, h1y⟩ := fg_last_idx hl
  have hi1 : i + 1 = l.length - 1 := by
    rcases hb with hb | hb
    · rw [hb] at hib
      have := (hnd.getElem_inj_iff).1 (hib.trans h0x.symm)
      omega
    · rw [hb] at hib
      exact (hnd.getElem_inj_iff).1 (hib.trans h1y.symm)
  have hi0 : i = 0 := by
    rcases ha with ha | ha
    · rw [ha] at hia
      exact (hnd.getElem_inj_iff).1 (hia.trans h0x.symm)
    · rw [ha] at hia
      have := (hnd.getElem_inj_iff).1 (hia.trans h1y.symm)
      omega
  intro z hz
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hz
  rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl
  · exact Or.inl (hkz.symm.trans hia)
  · exact Or.inr (hkz.symm.trans hib)
lemma fg_sub_of_adj_ends {l : List α} (hnd : l.Nodup) {x y a b : α} (hh : l.head? = some x)
    (hl : l.getLast? = some y) (hadj : fgAdjIn l a b ∨ fgAdjIn l b a) (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) : ∀ z ∈ l, z = a ∨ z = b := by
  rcases hadj with h | h
  · exact fg_sub_core hnd hh hl h ha hb
  · intro z hz
    exact (fg_sub_core hnd hh hl h hb ha z hz).symm
lemma fg_rtg_symm {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih
end ListAdj
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem fg_two_lt_card {G : SimpleGraph V} (h4 : G.IsKVertexConnected 4) :
    2 < Fintype.card V := by
  have h := h4.1
  rw [ENat.card_eq_coe_fintype_card] at h
  have : 4 < Fintype.card V := by exact_mod_cast h
  omega
lemma fg_ncard_two {H : SimpleGraph V} {v a b : V} (hab : a ≠ b) (ha : H.Adj v a)
    (hb : H.Adj v b) (hall : ∀ u, H.Adj v u → u = a ∨ u = b) : (H.neighborSet v).ncard = 2 := by
  have : H.neighborSet v = {a, b} := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact hall u
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  rw [this, Set.ncard_pair hab]
theorem fg_isHamiltonian_of_pieces (G : SimpleGraph V) (hV : 2 < Fintype.card V)
    {ι : Type*} (pc : ι → List V) (st en : ι → V)
    (hpc : ∀ c, (pc c).IsChain G.Adj ∧ (pc c).Nodup ∧ (pc c).head? = some (st c) ∧
      (pc c).getLast? = some (en c) ∧ st c ≠ en c)
    (hinner : ∀ c c' v, c' ≠ c → v ∈ pc c → v ∈ pc c' → v = st c ∨ v = en c)
    (hend : ∀ c v, (v = st c ∨ v = en c) → ∃ c', c' ≠ c ∧ (v = st c' ∨ v = en c') ∧
      ∀ c'', (v = st c'' ∨ v = en c'') → c'' = c ∨ c'' = c')
    (x₀ : V) (hconn : ∀ v, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) x₀ v) :
    G.IsHamiltonian := by
  classical
  have hSPsymm : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → ∃ c, b ∈ pc c ∧ a ∈ pc c :=
    fun a b ⟨c, ha, hb⟩ => ⟨c, hb, ha⟩
  obtain ⟨H, hHadj⟩ : ∃ H : SimpleGraph V, ∀ a b, H.Adj a b ↔ a ≠ b ∧
      ((∃ c, fgAdjIn (pc c) a b) ∨ ∃ c, fgAdjIn (pc c) b a) :=
    ⟨SimpleGraph.fromRel (fun a b => ∃ c, fgAdjIn (pc c) a b),
      fun a b => SimpleGraph.fromRel_adj _ a b⟩
  have hHG : H ≤ G := by
    intro a b hab
    rcases ((hHadj a b).1 hab).2 with ⟨c, i, hi, ha, hb⟩ | ⟨c, i, hi, ha, hb⟩
    · rw [← ha, ← hb]
      exact (hpc c).1.getElem i hi
    · rw [← ha, ← hb]
      exact ((hpc c).1.getElem i hi).symm
  have hstepH : ∀ c i (hi : i + 1 < (pc c).length), H.Adj (pc c)[i] (pc c)[i + 1] := by
    intro c i hi
    exact (hHadj _ _).2 ⟨fg_ne_of_adjIn (hpc c).2.1 ⟨i, hi, rfl, rfl⟩,
      Or.inl ⟨c, i, hi, rfl, rfl⟩⟩
  have hreach0 : ∀ c i (hi : i < (pc c).length),
      H.Reachable ((pc c)[0]'(by omega)) ((pc c)[i]) := by
    intro c i
    induction i with
    | zero => intro hi; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (hstepH c i hi).reachable
  have hreachSP : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → H.Reachable a b := by
    rintro a b ⟨c, ha, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    exact (hreach0 c i hi).symm.trans (hreach0 c j hj)
  have hconnH : H.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable H).2 ⟨x₀, fun v => ?_⟩
    have hv := hconn v
    induction hv with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hab ih => exact ih.trans (hreachSP _ _ hab)
  have hmem₀ : ∃ c, x₀ ∈ pc c := by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x₀
    rcases Relation.ReflTransGen.cases_head (hconn w) with h | ⟨y, ⟨c, hc, -⟩, -⟩
    · exact absurd h.symm hw
    · exact ⟨c, hc⟩
  have hcover : ∀ v, ∃ c, v ∈ pc c := by
    intro v
    rcases Relation.ReflTransGen.cases_tail (hconn v) with h | ⟨y, -, c, -, hc⟩
    · rw [h]; exact hmem₀
    · exact ⟨c, hc⟩
  have h2 : ∀ v, (H.neighborSet v).ncard = 2 := by
    intro v
    by_cases hin : ∃ c, v ∈ pc c ∧ v ≠ st c ∧ v ≠ en c
    ·
      obtain ⟨c, hv, hvs, hve⟩ := hin
      obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
      obtain ⟨a, ha⟩ := fg_exists_pred hv hh hvs
      obtain ⟨b, hb⟩ := fg_exists_succ hv hl hve
      have honly : ∀ c', v ∈ pc c' → c' = c := by
        intro c' hv'
        by_contra hne
        rcases hinner c c' v hne hv hv' with h | h
        · exact hvs h
        · exact hve h
      refine fg_ncard_two (fg_pred_ne_succ hnd ha hb) ?_ ?_ ?_
      · exact (hHadj _ _).2 ⟨(fg_ne_of_adjIn hnd ha).symm, Or.inr ⟨c, ha⟩⟩
      · exact (hHadj _ _).2 ⟨fg_ne_of_adjIn hnd hb, Or.inl ⟨c, hb⟩⟩
      · intro u hu
        rcases ((hHadj _ _).1 hu).2 with ⟨c', h'⟩ | ⟨c', h'⟩
        · obtain rfl := honly c' (fg_mem_of_adjIn h').1
          exact Or.inr (fg_succ_unique hnd hb h')
        · obtain rfl := honly c' (fg_mem_of_adjIn h').2
          exact Or.inl (fg_pred_unique hnd ha h')
    ·
      have hE : ∀ c, v ∈ pc c → v = st c ∨ v = en c := by
        intro c hv
        by_contra h
        exact hin ⟨c, hv, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      obtain ⟨c₁, hv₁⟩ := hcover v
      have he₁ := hE c₁ hv₁
      obtain ⟨c₂, hc₂, he₂, huniq⟩ := hend c₁ v he₁
      have hnb : ∀ c, (v = st c ∨ v = en c) → ∃ u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) ∧
          ∀ u', (fgAdjIn (pc c) v u' ∨ fgAdjIn (pc c) u' v) → u' = u := by
        intro c hc
        obtain ⟨-, hnd, hh, hl, hse⟩ := hpc c
        rcases hc with hc | hc
        · have hh' : (pc c).head? = some v := by rw [hc]; exact hh
          have hve : v ≠ en c := by rw [hc]; exact hse
          obtain ⟨u, hu⟩ := fg_exists_succ (fg_head_mem hh') hl hve
          refine ⟨u, Or.inl hu, ?_⟩
          rintro u' (h' | h')
          · exact fg_succ_unique hnd hu h'
          · exact absurd h' (fg_not_adjIn_head hnd hh')
        · have hl' : (pc c).getLast? = some v := by rw [hc]; exact hl
          have hvs : v ≠ st c := by rw [hc]; exact hse.symm
          obtain ⟨u, hu⟩ := fg_exists_pred (fg_last_mem hl') hh hvs
          refine ⟨u, Or.inr hu, ?_⟩
          rintro u' (h' | h')
          · exact absurd h' (fg_not_adjIn_last hnd hl')
          · exact fg_pred_unique hnd hu h'
      obtain ⟨u₁, hu₁, hU₁⟩ := hnb c₁ he₁
      obtain ⟨u₂, hu₂, hU₂⟩ := hnb c₂ he₂
      have hpcs : ∀ c, v ∈ pc c → c = c₁ ∨ c = c₂ := fun c hv => huniq c (hE c hv)
      have hadjv : ∀ c u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) → H.Adj v u := by
        intro c u h
        rcases h with h | h
        · exact (hHadj _ _).2 ⟨fg_ne_of_adjIn (hpc c).2.1 h, Or.inl ⟨c, h⟩⟩
        · exact (hHadj _ _).2 ⟨(fg_ne_of_adjIn (hpc c).2.1 h).symm, Or.inr ⟨c, h⟩⟩
      have hmemu : ∀ c u, (fgAdjIn (pc c) v u ∨ fgAdjIn (pc c) u v) → u ∈ pc c := by
        intro c u h
        rcases h with h | h
        · exact (fg_mem_of_adjIn h).2
        · exact (fg_mem_of_adjIn h).1
      have hne12 : u₁ ≠ u₂ := by
        intro h12
        rw [← h12] at hu₂
        have hw₁ : u₁ ∈ pc c₁ := hmemu c₁ u₁ hu₁
        have hw₂ : u₁ ∈ pc c₂ := hmemu c₂ u₁ hu₂
        have hwe₁ : u₁ = st c₁ ∨ u₁ = en c₁ := hinner c₁ c₂ u₁ hc₂ hw₁ hw₂
        have hwe₂ : u₁ = st c₂ ∨ u₁ = en c₂ := hinner c₂ c₁ u₁ (Ne.symm hc₂) hw₂ hw₁
        have hsub : ∀ c, (c = c₁ ∨ c = c₂) → ∀ y ∈ pc c, y = v ∨ y = u₁ := by
          rintro c (rfl | rfl) y hy
          · obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
            exact fg_sub_of_adj_ends hnd hh hl hu₁ he₁ hwe₁ y hy
          · obtain ⟨-, hnd, hh, hl, -⟩ := hpc c
            exact fg_sub_of_adj_ends hnd hh hl hu₂ he₂ hwe₂ y hy
        have hcl : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → (a = v ∨ a = u₁) → (b = v ∨ b = u₁) := by
          rintro a b ⟨c, ha, hb⟩ hav
          have hc : c = c₁ ∨ c = c₂ := by
            rcases hav with hav | hav
            · rw [hav] at ha
              exact hpcs c ha
            · rw [hav] at ha
              by_cases hcc : c = c₁
              · exact Or.inl hcc
              · have hwc : u₁ = st c ∨ u₁ = en c := hinner c c₁ u₁ (Ne.symm hcc) ha hw₁
                obtain ⟨c', -, -, hu'⟩ := hend c₁ u₁ hwe₁
                rcases hu' c₂ hwe₂ with h | h
                · exact absurd h hc₂
                · rcases hu' c hwc with h' | h'
                  · exact absurd h' hcc
                  · exact Or.inr (h'.trans h.symm)
          exact hsub c hc b hb
        have hall : ∀ y, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v y →
            y = v ∨ y = u₁ := by
          intro y hy
          induction hy with
          | refl => exact Or.inl rfl
          | tail _ hab ih => exact hcl _ _ hab ih
        have hvx : Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v x₀ :=
          fg_rtg_symm (R := fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) hSPsymm (hconn v)
        have hsubV : (Finset.univ : Finset V) ⊆ {v, u₁} := by
          intro y _
          rcases hall y (hvx.trans (hconn y)) with h | h
          · rw [h]; exact Finset.mem_insert_self _ _
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hle := Finset.card_le_card hsubV
        rw [Finset.card_univ] at hle
        have h2' : ({v, u₁} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      refine fg_ncard_two hne12 (hadjv c₁ u₁ hu₁) (hadjv c₂ u₂ hu₂) ?_
      intro u hu
      rcases ((hHadj _ _).1 hu).2 with ⟨c, h⟩ | ⟨c, h⟩
      · rcases hpcs c (fg_mem_of_adjIn h).1 with rfl | rfl
        · exact Or.inl (hU₁ u (Or.inl h))
        · exact Or.inr (hU₂ u (Or.inl h))
      · rcases hpcs c (fg_mem_of_adjIn h).2 with rfl | rfl
        · exact Or.inl (hU₁ u (Or.inr h))
        · exact Or.inr (hU₂ u (Or.inr h))
  exact isHamiltonian_of_twoRegular G H hHG h2 hconnH
theorem fg_chain {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {m : ℕ}
    (pp qp pm qm : ℕ → α)
    (harcA : ∀ i ≤ m, Relation.ReflTransGen R (qp i) (pm i))
    (harcB : ∀ i ≤ m, Relation.ReflTransGen R (qm i) (pp i))
    (hplus : ∀ i < m, Relation.ReflTransGen R (pp (i + 1)) (qp i))
    (hminus : ∀ i < m, Relation.ReflTransGen R (pm (i + 1)) (qm i))
    (hzero : Relation.ReflTransGen R (pm 0) (qm 0)) :
    ∀ i ≤ m, Relation.ReflTransGen R (pp 0) (pp i) ∧ Relation.ReflTransGen R (pp 0) (qp i) ∧
      Relation.ReflTransGen R (pp 0) (pm i) ∧ Relation.ReflTransGen R (pp 0) (qm i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h1 : Relation.ReflTransGen R (pp 0) (qm 0) := fg_rtg_symm hR (harcB 0 (Nat.zero_le _))
    have h2 : Relation.ReflTransGen R (pp 0) (pm 0) := h1.trans (fg_rtg_symm hR hzero)
    have h3 : Relation.ReflTransGen R (pp 0) (qp 0) :=
      h2.trans (fg_rtg_symm hR (harcA 0 (Nat.zero_le _)))
    exact ⟨Relation.ReflTransGen.refl, h3, h2, h1⟩
  | succ i ih =>
    intro hi
    obtain ⟨-, hqp, -, hqm⟩ := ih (by omega)
    have h1 : Relation.ReflTransGen R (pp 0) (pp (i + 1)) :=
      hqp.trans (fg_rtg_symm hR (hplus i (by omega)))
    have h2 : Relation.ReflTransGen R (pp 0) (pm (i + 1)) :=
      hqm.trans (fg_rtg_symm hR (hminus i (by omega)))
    have h3 : Relation.ReflTransGen R (pp 0) (qm (i + 1)) :=
      h1.trans (fg_rtg_symm hR (harcB (i + 1) hi))
    have h4 : Relation.ReflTransGen R (pp 0) (qp (i + 1)) :=
      h2.trans (fg_rtg_symm hR (harcA (i + 1) hi))
    exact ⟨h1, h4, h2, h3⟩
theorem fg_walk {α : Type*} {R : α → α → Prop} (f : ℕ → α) (Node : ℕ → Prop) {b : ℕ}
    (hstep : ∀ s, Node s → s < b →
      ∃ s', s < s' ∧ s' ≤ b ∧ Node s' ∧ Relation.ReflTransGen R (f s) (f s')) :
    ∀ s, Node s → s ≤ b → Relation.ReflTransGen R (f s) (f b) := by
  have key : ∀ n, ∀ s, b - s ≤ n → Node s → s ≤ b → Relation.ReflTransGen R (f s) (f b) := by
    intro n
    induction n with
    | zero =>
      intro s hn _ hsb
      obtain rfl : s = b := by omega
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro s hn hs hsb
      rcases Nat.lt_or_ge s b with hlt | hge
      · obtain ⟨s', hss', hs'b, hN, hR⟩ := hstep s hs hlt
        exact hR.trans (ih s' (by omega) hN hs'b)
      · obtain rfl : s = b := by omega
        exact Relation.ReflTransGen.refl
  intro s hs hsb
  exact key _ s le_rfl hs hsb
theorem fg_isHamiltonian_of_rows (G : SimpleGraph V) (hV : 2 < Fintype.card V)
    {ι : Type*} (pc : ι → List V) (st en : ι → V)
    (hpc : ∀ c, (pc c).IsChain G.Adj ∧ (pc c).Nodup ∧ (pc c).head? = some (st c) ∧
      (pc c).getLast? = some (en c) ∧ st c ≠ en c)
    (hinner : ∀ c c' v, c' ≠ c → v ∈ pc c → v ∈ pc c' → v = st c ∨ v = en c)
    (hend : ∀ c v, (v = st c ∨ v = en c) → ∃ c', c' ≠ c ∧ (v = st c' ∨ v = en c') ∧
      ∀ c'', (v = st c'' ∨ v = en c'') → c'' = c ∨ c'' = c')
    {m : ℕ} (pp qp pm qm : ℕ → V)
    (harcA : ∀ i ≤ m, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (qp i) (pm i))
    (harcB : ∀ i ≤ m, Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (qm i) (pp i))
    (hplus : ∀ i < m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pp (i + 1)) (qp i))
    (hminus : ∀ i < m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pm (i + 1)) (qm i))
    (hzero : Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) (pm 0) (qm 0))
    (hall : ∀ v, ∃ i ≤ m,
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (pp i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (qp i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (pm i) ∨
      Relation.ReflTransGen (fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) v (qm i)) :
    G.IsHamiltonian := by
  have hsymm : ∀ a b, (∃ c, a ∈ pc c ∧ b ∈ pc c) → ∃ c, b ∈ pc c ∧ a ∈ pc c :=
    fun a b ⟨c, ha, hb⟩ => ⟨c, hb, ha⟩
  have hch := fg_chain (R := fun a b => ∃ c, a ∈ pc c ∧ b ∈ pc c) hsymm pp qp pm qm harcA harcB
    hplus hminus hzero
  refine fg_isHamiltonian_of_pieces G hV pc st en hpc hinner hend (pp 0) fun v => ?_
  obtain ⟨i, hi, h | h | h | h⟩ := hall v
  · exact (hch i hi).1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.2.1.trans (fg_rtg_symm hsymm h)
  · exact (hch i hi).2.2.2.trans (fg_rtg_symm hsymm h)
end GNW
end

-- === MOD 254: GNW.TorusFiveDiscGlueRows ===
section
open Classical
namespace GNW.FiveGlue
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
public def EndsAt {π : Type} (dst den : π → V) (c : π) (a b : V) : Prop :=
  (dst c = a ∧ den c = b) ∨ (dst c = b ∧ den c = a)
lemma hcount_of_bij {π σ : Type} [Fintype π] [Fintype σ] (A : Equiv.Perm V) (sst : σ → V)
    (slen : σ → ℕ) (dst den : π → V) (hne : ∀ c, dst c ≠ den c) (f : π × Bool → σ × Bool)
    (hf : Function.Bijective f)
    (hcomp : ∀ cb : π × Bool, (if cb.2 then den cb.1 else dst cb.1) =
      (if (f cb).2 then (A ^ slen (f cb).1) (sst (f cb).1) else sst (f cb).1)) (v : V) :
    (Finset.univ.filter fun c => v = dst c ∨ v = den c).card =
      (Finset.univ.filter fun s => sst s = v).card +
        (Finset.univ.filter fun s => (A ^ slen s) (sst s) = v).card := by
  classical
  simp only [Finset.card_filter]
  have h1 : ∀ c, (if v = dst c ∨ v = den c then 1 else 0 : ℕ) =
      (if (if false then den c else dst c) = v then 1 else 0) +
        (if (if true then den c else dst c) = v then 1 else 0) := by
    intro c
    simp only [Bool.false_eq_true, if_false, if_true]
    by_cases ha : dst c = v <;> by_cases hb : den c = v
    · exact absurd (ha.trans hb.symm) (hne c)
    · rw [if_pos (Or.inl ha.symm), if_pos ha, if_neg hb]
    · rw [if_pos (Or.inr hb.symm), if_neg ha, if_pos hb]
    · rw [if_neg (by rintro (h | h) <;> [exact ha h.symm; exact hb h.symm]), if_neg ha, if_neg hb]
  have h2 := Fintype.sum_bijective f hf
    (fun cb : π × Bool => (if (if cb.2 then den cb.1 else dst cb.1) = v then 1 else 0 : ℕ))
    (fun sb : σ × Bool => (if (if sb.2 then (A ^ slen sb.1) (sst sb.1) else sst sb.1) = v
      then 1 else 0 : ℕ)) (fun cb => by rw [hcomp cb])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton] at h2
  rw [Finset.sum_congr rfl (fun c _ => h1 c), ← Finset.sum_add_distrib]
  simp only [Bool.false_eq_true, if_false, if_true] at h2 ⊢
  rw [show (∑ x, ((if den x = v then 1 else 0) + (if dst x = v then 1 else 0)) : ℕ) =
      ∑ x, ((if dst x = v then 1 else 0) + (if den x = v then 1 else 0)) from
      Finset.sum_congr rfl (fun x _ => add_comm _ _)] at h2
  rw [h2]
  first
    | exact Finset.sum_congr rfl (fun x _ => add_comm _ _)
    | (rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => add_comm _ _))
public structure GlueData (G : SimpleGraph V) where
  A : Equiv.Perm V
  hA : ∀ v, G.Adj v (A v)
  σ : Type
  [fσ : Fintype σ]
  sst : σ → V
  slen : σ → ℕ
  slen_pos : ∀ s, 0 < slen s
  edge_inj : ∀ s s' j j', j < slen s → j' < slen s' → (A ^ j) (sst s) = (A ^ j') (sst s') →
    s = s' ∧ j = j'
  π : Type
  [fπ : Fintype π]
  dp : π → List V
  dst : π → V
  den : π → V
  hdp : ∀ c, (dp c).IsChain G.Adj ∧ (dp c).Nodup ∧ (dp c).head? = some (dst c) ∧
    (dp c).getLast? = some (den c) ∧ dst c ≠ den c
  hint : ∀ c v, v ∈ dp c → v ≠ dst c → v ≠ den c →
    ∃ s j, 0 < j ∧ j < slen s ∧ (A ^ j) (sst s) = v
  hexcl : ∀ c c' v, c ≠ c' → v ∈ dp c → v ∈ dp c' → v = dst c ∨ v = den c
  hcov : ∀ s j, 0 < j → j < slen s → ∃ c, (A ^ j) (sst s) ∈ dp c
  hcount : ∀ v, (Finset.univ.filter fun c => v = dst c ∨ v = den c).card =
    (Finset.univ.filter fun s => sst s = v).card +
      (Finset.univ.filter fun s => (A ^ slen s) (sst s) = v).card
  m : ℕ
  Dp : ℕ → σ
  Dm : ℕ → σ
  hDne : ∀ i ≤ m, Dp i ≠ Dm i
  horb : ∀ i ≤ m, ∃ n : ℕ, (A ^ n) (sst (Dp i)) = sst (Dm i)
  hsep : ∀ i ≤ m, ∀ i' ≤ m, i ≠ i' → ∀ n : ℕ,
    (A ^ n) (sst (Dp i)) ≠ sst (Dp i') ∧ (A ^ n) (sst (Dp i)) ≠ sst (Dm i')
  hall : ∀ v, ∃ i ≤ m, ∃ n : ℕ, (A ^ n) v = sst (Dp i)
  hplus : ∀ i < m, ∃ c, EndsAt dst den c (sst (Dp (i + 1))) ((A ^ slen (Dp i)) (sst (Dp i)))
  hminus : ∀ i < m, ∃ c, EndsAt dst den c (sst (Dm (i + 1))) ((A ^ slen (Dm i)) (sst (Dm i)))
  hzero : ∃ c, EndsAt dst den c (sst (Dm 0)) ((A ^ slen (Dm 0)) (sst (Dm 0)))
  hextra : ∀ s, (∀ i ≤ m, s ≠ Dp i ∧ s ≠ Dm i) →
    ∃ c, EndsAt dst den c (sst s) ((A ^ slen s) (sst s))
namespace GlueData
public instance instFintypeGlueDataSigma {G : SimpleGraph V} {D : GlueData G} : Fintype D.σ := D.fσ
public instance instFintypeGlueDataPi {G : SimpleGraph V} {D : GlueData G} : Fintype D.π := D.fπ
variable {G : SimpleGraph V} (D : GlueData G)
public def send (s : D.σ) : V := (D.A ^ D.slen s) (D.sst s)
public def Ret (v : V) : Prop := ∀ s j, j < D.slen s → (D.A ^ j) (D.sst s) ≠ v
public def Int (v : V) : Prop := ∃ s j, 0 < j ∧ j < D.slen s ∧ (D.A ^ j) (D.sst s) = v
lemma pow_succ_apply (j : ℕ) (v : V) : (D.A ^ (j + 1)) v = D.A ((D.A ^ j) v) := by
  rw [pow_succ', Equiv.Perm.mul_apply]
lemma pow_add_apply (a b : ℕ) (v : V) : (D.A ^ (a + b)) v = (D.A ^ a) ((D.A ^ b) v) := by
  rw [pow_add, Equiv.Perm.mul_apply]
lemma A_ne (v : V) : D.A v ≠ v := (G.ne_of_adj (D.hA v)).symm
lemma symm_ne (v : V) : D.A.symm v ≠ v := by
  intro h
  have := D.A.apply_symm_apply v
  rw [h] at this
  exact D.A_ne v this
lemma send_eq (s : D.σ) : D.send s = D.A ((D.A ^ (D.slen s - 1)) (D.sst s)) := by
  unfold send
  rw [← pow_succ_apply, Nat.sub_add_cancel (D.slen_pos s)]
lemma sst_inj {s s' : D.σ} (h : D.sst s = D.sst s') : s = s' :=
  (D.edge_inj s s' 0 0 (D.slen_pos s) (D.slen_pos s') (by simpa using h)).1
lemma send_inj {s s' : D.σ} (h : D.send s = D.send s') : s = s' := by
  rw [send_eq, send_eq] at h
  exact (D.edge_inj s s' _ _ (by have := D.slen_pos s; omega) (by have := D.slen_pos s'; omega)
    (D.A.injective h)).1
lemma int_ne_sst {v : V} (hv : D.Int v) (s : D.σ) : D.sst s ≠ v := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  have := D.edge_inj s S 0 j (D.slen_pos s) hj (by rw [pow_zero, Equiv.Perm.one_apply]; exact h)
  omega
lemma int_ne_send {v : V} (hv : D.Int v) (s : D.σ) : D.send s ≠ v := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  have h2 : (D.A ^ j) (D.sst S) = D.A ((D.A ^ (j - 1)) (D.sst S)) := by
    rw [← pow_succ_apply, Nat.sub_add_cancel hj0]
  rw [send_eq, h2] at h
  obtain ⟨rfl, h3⟩ := D.edge_inj s S _ _ (by have := D.slen_pos s; omega) (by omega)
    (D.A.injective h)
  omega
lemma int_not_ret {v : V} (hv : D.Int v) : ¬ D.Ret v := by
  obtain ⟨S, j, -, hj, rfl⟩ := hv
  exact fun h => h S j hj rfl
lemma int_not_ret_symm {v : V} (hv : D.Int v) : ¬ D.Ret (D.A.symm v) := by
  obtain ⟨S, j, hj0, hj, rfl⟩ := hv
  intro h
  apply h S (j - 1) (by omega)
  rw [show (D.A ^ j) (D.sst S) = D.A ((D.A ^ (j - 1)) (D.sst S)) by
    rw [← pow_succ_apply, Nat.sub_add_cancel hj0], Equiv.symm_apply_apply]
lemma not_ret_iff {v : V} (hv : ¬ D.Int v) : ¬ D.Ret v ↔ ∃ s, D.sst s = v := by
  constructor
  · intro h
    unfold Ret at h
    push_neg at h
    obtain ⟨s, j, hj, hjv⟩ := h
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨s, by simpa using hjv⟩
    · exact absurd ⟨s, j, hj0, hj, hjv⟩ hv
  · rintro ⟨s, rfl⟩ h
    exact h s 0 (D.slen_pos s) (by simp)
lemma not_ret_symm_iff {v : V} (hv : ¬ D.Int v) : ¬ D.Ret (D.A.symm v) ↔ ∃ s, D.send s = v := by
  constructor
  · intro h
    unfold Ret at h
    push_neg at h
    obtain ⟨s, j, hj, hjv⟩ := h
    have hv' : (D.A ^ (j + 1)) (D.sst s) = v := by
      rw [pow_succ_apply, hjv, Equiv.apply_symm_apply]
    by_cases hjs : j + 1 < D.slen s
    · exact absurd ⟨s, j + 1, by omega, hjs, hv'⟩ hv
    · exact ⟨s, by unfold send; rw [show D.slen s = j + 1 by omega]; exact hv'⟩
  · rintro ⟨s, rfl⟩ h
    apply h s (D.slen s - 1) (by have := D.slen_pos s; omega)
    rw [send_eq, Equiv.symm_apply_apply]
public abbrev ι := D.π ⊕ {u : V // D.Ret u}
public def pc : D.ι → List V
  | .inl c => D.dp c
  | .inr u => [u.1, D.A u.1]
public def st : D.ι → V
  | .inl c => D.dst c
  | .inr u => u.1
public def en : D.ι → V
  | .inl c => D.den c
  | .inr u => D.A u.1
lemma hpc (c : D.ι) : (D.pc c).IsChain G.Adj ∧ (D.pc c).Nodup ∧ (D.pc c).head? = some (D.st c) ∧
    (D.pc c).getLast? = some (D.en c) ∧ D.st c ≠ D.en c := by
  rcases c with c | u
  · exact D.hdp c
  · refine ⟨?_, ?_, rfl, rfl, (D.A_ne u.1).symm⟩
    · simp only [pc, List.isChain_pair]
      exact D.hA u.1
    · simp only [pc, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact (D.A_ne u.1).symm
lemma dst_mem (c : D.π) : D.dst c ∈ D.dp c := List.mem_of_mem_head? (D.hdp c).2.2.1
lemma den_mem (c : D.π) : D.den c ∈ D.dp c := List.mem_of_mem_getLast? (D.hdp c).2.2.2.1
lemma end_not_int {c : D.π} {v : V} (hv : v = D.dst c ∨ v = D.den c) : ¬ D.Int v := by
  intro hint
  have hpos : 0 < (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card :=
    Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  rw [D.hcount] at hpos
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun s => D.sst s = v).card with h0 | h0
  · rw [h0, zero_add] at hpos
    obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
    exact D.int_ne_send hint s (Finset.mem_filter.1 hs).2
  · obtain ⟨s, hs⟩ := Finset.card_pos.1 h0
    exact D.int_ne_sst hint s (Finset.mem_filter.1 hs).2
lemma blockEnd_not_int {c : D.ι} {v : V} (hv : v = D.st c ∨ v = D.en c) : ¬ D.Int v := by
  rcases c with c | u
  · exact D.end_not_int hv
  · intro hint
    rcases hv with h | h
    · rw [h] at hint
      exact D.int_not_ret hint u.2
    · rw [h] at hint
      apply D.int_not_ret_symm hint
      show D.Ret (D.A.symm (D.A u.1))
      rw [Equiv.symm_apply_apply]
      exact u.2
lemma card_sst_le (v : V) : (Finset.univ.filter fun s => D.sst s = v).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb =>
    D.sst_inj ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
lemma card_send_le (v : V) : (Finset.univ.filter fun s => D.send s = v).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb =>
    D.send_inj ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
lemma card_sst_eq (v : V) :
    (Finset.univ.filter fun s => D.sst s = v).card = if ∃ s, D.sst s = v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    have := D.card_sst_le v
    have : 0 < (Finset.univ.filter fun s => D.sst s = v).card :=
      Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact h ⟨s, hs⟩
lemma card_send_eq (v : V) :
    (Finset.univ.filter fun s => D.send s = v).card = if ∃ s, D.send s = v then 1 else 0 := by
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    have := D.card_send_le v
    have : 0 < (Finset.univ.filter fun s => D.send s = v).card :=
      Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩⟩
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    exact h ⟨s, hs⟩
lemma card_dp (v : V) : (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card =
    (if ∃ s, D.sst s = v then 1 else 0) + (if ∃ s, D.send s = v then 1 else 0) := by
  rw [D.hcount, ← D.card_sst_eq, ← D.card_send_eq]
  rfl
lemma inr_end_iff {v : V} (u : {u : V // D.Ret u}) :
    (v = D.st (.inr u) ∨ v = D.en (.inr u)) ↔ (u.1 = v ∨ u.1 = D.A.symm v) := by
  show (v = u.1 ∨ v = D.A u.1) ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, Equiv.symm_apply_apply]
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; rw [h, Equiv.apply_symm_apply]
lemma ends_pair {v : V} (hv : ¬ D.Int v) :
    ∃ e₁ e₂ : D.ι, e₁ ≠ e₂ ∧ ∀ c, (v = D.st c ∨ v = D.en c) ↔ c = e₁ ∨ c = e₂ := by
  have hcard := D.card_dp v
  have hS := D.not_ret_iff hv
  have hE := D.not_ret_symm_iff hv
  have hne : v ≠ D.A.symm v := (D.symm_ne v).symm
  by_cases h1 : ∃ s, D.sst s = v <;> by_cases h2 : ∃ s, D.send s = v
  ·
    rw [if_pos h1, if_pos h2] at hcard
    obtain ⟨c₁, c₂, hc, hset⟩ := Finset.card_eq_two.1 hcard
    have hR1 : ¬ D.Ret v := hS.2 h1
    have hR2 : ¬ D.Ret (D.A.symm v) := hE.2 h2
    refine ⟨.inl c₁, .inl c₂, fun e => hc (Sum.inl_injective e), fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · exact absurd (h ▸ u.2) hR1
        · exact absurd (h ▸ u.2) hR2
      · rintro (h | h) <;> cases h
  ·
    rw [if_pos h1, if_neg h2] at hcard
    obtain ⟨c₁, hset⟩ := Finset.card_eq_one.1 hcard
    have hR1 : ¬ D.Ret v := hS.2 h1
    have hR2 : D.Ret (D.A.symm v) := by by_contra h; exact h2 (hE.1 h)
    refine ⟨.inl c₁, .inr ⟨D.A.symm v, hR2⟩, Sum.inl_ne_inr, fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · exact absurd (h ▸ u.2) hR1
        · right; exact congrArg Sum.inr (Subtype.ext h)
      · rintro (h | h)
        · cases h
        · right; cases h; rfl
  ·
    rw [if_neg h1, if_pos h2] at hcard
    obtain ⟨c₁, hset⟩ := Finset.card_eq_one.1 hcard
    have hR1 : D.Ret v := by by_contra h; exact h1 (hS.1 h)
    have hR2 : ¬ D.Ret (D.A.symm v) := hE.2 h2
    refine ⟨.inl c₁, .inr ⟨v, hR1⟩, Sum.inl_ne_inr, fun c => ?_⟩
    rcases c with c | u
    · have := congrArg (fun F => c ∈ F) hset
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at this
      show (v = D.dst c ∨ v = D.den c) ↔ _
      rw [this]
      simp
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · right; exact congrArg Sum.inr (Subtype.ext h)
        · exact absurd (h ▸ u.2) hR2
      · rintro (h | h)
        · cases h
        · left; cases h; rfl
  ·
    rw [if_neg h1, if_neg h2] at hcard
    have hR1 : D.Ret v := by by_contra h; exact h1 (hS.1 h)
    have hR2 : D.Ret (D.A.symm v) := by by_contra h; exact h2 (hE.1 h)
    refine ⟨.inr ⟨v, hR1⟩, .inr ⟨D.A.symm v, hR2⟩,
      fun e => hne (congrArg Subtype.val (Sum.inr_injective e)), fun c => ?_⟩
    rcases c with c | u
    · have hnot : ¬ (v = D.dst c ∨ v = D.den c) := by
        intro h
        have : 0 < (Finset.univ.filter fun c => v = D.dst c ∨ v = D.den c).card :=
          Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
        omega
      constructor
      · intro h; exact absurd h hnot
      · rintro (h | h) <;> cases h
    · rw [D.inr_end_iff]
      constructor
      · rintro (h | h)
        · left; exact congrArg Sum.inr (Subtype.ext h)
        · right; exact congrArg Sum.inr (Subtype.ext h)
      · rintro (h | h)
        · left; cases h; rfl
        · right; cases h; rfl
lemma hend (c : D.ι) (v : V) (hv : v = D.st c ∨ v = D.en c) :
    ∃ c', c' ≠ c ∧ (v = D.st c' ∨ v = D.en c') ∧
      ∀ c'', (v = D.st c'' ∨ v = D.en c'') → c'' = c ∨ c'' = c' := by
  obtain ⟨e₁, e₂, hne, hiff⟩ := D.ends_pair (D.blockEnd_not_int hv)
  rcases (hiff c).1 hv with rfl | rfl
  · refine ⟨e₂, hne.symm, (hiff e₂).2 (Or.inr rfl), fun c'' h => (hiff c'').1 h⟩
  · refine ⟨e₁, hne, (hiff e₁).2 (Or.inl rfl), fun c'' h => ?_⟩
    rcases (hiff c'').1 h with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'
lemma hinner (c c' : D.ι) (v : V) (hcc : c' ≠ c) (hv : v ∈ D.pc c) (hv' : v ∈ D.pc c') :
    v = D.st c ∨ v = D.en c := by
  rcases c with d | u
  · by_cases hd : v = D.dst d ∨ v = D.den d
    · exact hd
    push_neg at hd
    have hint : D.Int v := by
      obtain ⟨s, j, h0, hj, hjv⟩ := D.hint d v hv hd.1 hd.2
      exact ⟨s, j, h0, hj, hjv⟩
    rcases c' with d' | u'
    · exact D.hexcl d d' v (fun e => hcc (congrArg Sum.inl e.symm)) hv hv'
    · exfalso
      simp only [pc, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · exact D.int_not_ret hint u'.2
      · apply D.int_not_ret_symm hint
        rw [Equiv.symm_apply_apply]
        exact u'.2
  · simp only [pc, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    exact hv
public def SameP (a b : V) : Prop := ∃ c, a ∈ D.pc c ∧ b ∈ D.pc c
public def DS (v : V) : Prop := ∃ i ≤ D.m, v = D.sst (D.Dp i) ∨ v = D.sst (D.Dm i)
lemma ds_not_int {v : V} (h : D.DS v) : ¬ D.Int v := by
  obtain ⟨i, -, rfl | rfl⟩ := h
  · intro hi; exact D.int_ne_sst hi _ rfl
  · intro hi; exact D.int_ne_sst hi _ rfl
lemma sameP_of_ends {c : D.π} {a b : V} (h : EndsAt D.dst D.den c a b) : D.SameP a b := by
  refine ⟨.inl c, ?_, ?_⟩ <;> simp only [pc] <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.dst_mem c
  · exact D.den_mem c
  · exact D.den_mem c
  · exact D.dst_mem c
lemma walk (v₀ : V) (n : ℕ) (h0 : ¬ D.Int v₀) (hn : ¬ D.Int ((D.A ^ n) v₀))
    (hpre : ∀ s < n, ¬ D.DS ((D.A ^ s) v₀)) :
    Relation.ReflTransGen D.SameP v₀ ((D.A ^ n) v₀) := by
  have key := fg_walk (R := D.SameP) (fun s => (D.A ^ s) v₀) (fun s => ¬ D.Int ((D.A ^ s) v₀))
    (b := n) (fun s hs hsb => ?_) 0 (by simpa using h0) (Nat.zero_le _)
  · simpa using key
  set u := (D.A ^ s) v₀ with hu
  by_cases hr : D.Ret u
  · refine ⟨s + 1, by omega, by omega, ?_, ?_⟩
    · show ¬ D.Int ((D.A ^ (s + 1)) v₀)
      rw [pow_succ_apply, ← hu]
      intro hi
      apply D.int_not_ret_symm hi
      rw [Equiv.symm_apply_apply]
      exact hr
    · show Relation.ReflTransGen D.SameP ((D.A ^ s) v₀) ((D.A ^ (s + 1)) v₀)
      rw [pow_succ_apply, ← hu]
      refine Relation.ReflTransGen.single ⟨.inr ⟨u, hr⟩, ?_, ?_⟩ <;> simp [pc]
  · obtain ⟨S, hS⟩ := (D.not_ret_iff hs).1 hr
    have hnd : ∀ i ≤ D.m, S ≠ D.Dp i ∧ S ≠ D.Dm i := by
      intro i hi
      refine ⟨fun e => hpre s hsb ⟨i, hi, Or.inl ?_⟩, fun e => hpre s hsb ⟨i, hi, Or.inr ?_⟩⟩
      · rw [← hu, ← hS, e]
      · rw [← hu, ← hS, e]
    obtain ⟨c, hc⟩ := D.hextra S hnd
    have hle : s + D.slen S ≤ n := by
      by_contra hlt
      push_neg at hlt
      apply hn
      refine ⟨S, n - s, by omega, by omega, ?_⟩
      rw [hS, hu, ← pow_add_apply, Nat.sub_add_cancel hsb.le]
    have hend : (D.A ^ (s + D.slen S)) v₀ = D.send S := by
      rw [add_comm, pow_add_apply, ← hu, ← hS]; rfl
    refine ⟨s + D.slen S, by have := D.slen_pos S; omega, hle, ?_, ?_⟩
    · show ¬ D.Int ((D.A ^ (s + D.slen S)) v₀)
      rw [hend]
      intro hi; exact D.int_ne_send hi S rfl
    · show Relation.ReflTransGen D.SameP ((D.A ^ s) v₀) ((D.A ^ (s + D.slen S)) v₀)
      rw [hend, ← hu, ← hS]
      exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
lemma exists_period (v : V) : ∃ N, 0 < N ∧ (D.A ^ N) v = v :=
  ⟨orderOf D.A, orderOf_pos D.A, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
lemma orbit_symm {a b : V} {n : ℕ} (h : (D.A ^ n) a = b) : ∃ n' : ℕ, (D.A ^ n') b = a := by
  refine ⟨orderOf D.A * n - n, ?_⟩
  have hO := orderOf_pos D.A
  rw [← h, ← pow_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hO), pow_mul,
    pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
lemma first_hit {D₁ D₂ : D.σ} (hne : D₁ ≠ D₂) (horb : ∃ n : ℕ, (D.A ^ n) (D.sst D₁) = D.sst D₂)
    (honly : ∀ n : ℕ, D.DS ((D.A ^ n) (D.sst D₁)) →
      (D.A ^ n) (D.sst D₁) = D.sst D₁ ∨ (D.A ^ n) (D.sst D₁) = D.sst D₂) :
    Relation.ReflTransGen D.SameP (D.send D₁) (D.sst D₂) := by
  set a := D.sst D₁ with ha
  set ℓ := D.slen D₁ with hℓ
  have hper : ∃ N, 0 < N ∧ (D.A ^ N) a = a := D.exists_period a
  set N := Nat.find hper with hN
  obtain ⟨hN0, hNa⟩ := Nat.find_spec hper
  set β := Nat.find horb with hβ
  have hβb : (D.A ^ β) a = D.sst D₂ := Nat.find_spec horb
  have hℓβ : ℓ ≤ β := by
    by_contra hlt
    push_neg at hlt
    have := D.edge_inj D₁ D₂ β 0 hlt (D.slen_pos D₂) (by rw [hβb]; simp)
    exact hne this.1
  have hβN : β < N := by
    by_contra hge
    push_neg at hge
    have e : (D.A ^ β) a = (D.A ^ (β - N)) a := by
      conv_lhs => rw [show β = (β - N) + N by omega]
      rw [pow_add_apply, hNa]
    have h' : (D.A ^ (β - N)) a = D.sst D₂ := e ▸ hβb
    have := Nat.find_min horb (show β - N < β by omega)
    exact this h'
  have hsend : D.send D₁ = (D.A ^ ℓ) a := rfl
  have htgt : (D.A ^ (β - ℓ)) (D.send D₁) = D.sst D₂ := by
    rw [hsend, ← pow_add_apply, Nat.sub_add_cancel hℓβ, hβb]
  have := D.walk (D.send D₁) (β - ℓ) (fun hi => D.int_ne_send hi D₁ rfl)
    (by rw [htgt]; intro hi; exact D.int_ne_sst hi D₂ rfl) (fun s hs hds => ?_)
  · rwa [htgt] at this
  have e : (D.A ^ s) (D.send D₁) = (D.A ^ (s + ℓ)) a := by rw [hsend, pow_add_apply]
  rw [e] at hds
  rcases honly _ hds with h | h
  ·
    have := Nat.find_min hper (show s + ℓ < N by omega)
    exact this ⟨by have := D.slen_pos D₁; omega, h⟩
  · have := Nat.find_min horb (show s + ℓ < β by omega)
    exact this h
lemma only_i {i : ℕ} (hi : i ≤ D.m) (n : ℕ) (h : D.DS ((D.A ^ n) (D.sst (D.Dp i)))) :
    (D.A ^ n) (D.sst (D.Dp i)) = D.sst (D.Dp i) ∨ (D.A ^ n) (D.sst (D.Dp i)) = D.sst (D.Dm i) := by
  obtain ⟨i', hi', h'⟩ := h
  by_cases hii : i = i'
  · subst hii; exact h'
  · obtain ⟨h1, h2⟩ := D.hsep i hi i' hi' hii n
    rcases h' with h' | h'
    · exact absurd h' h1
    · exact absurd h' h2
lemma harcA (i : ℕ) (hi : i ≤ D.m) :
    Relation.ReflTransGen D.SameP (D.send (D.Dp i)) (D.sst (D.Dm i)) :=
  D.first_hit (D.hDne i hi) (D.horb i hi) (D.only_i hi)
lemma harcB (i : ℕ) (hi : i ≤ D.m) :
    Relation.ReflTransGen D.SameP (D.send (D.Dm i)) (D.sst (D.Dp i)) := by
  obtain ⟨β, hβ⟩ := D.horb i hi
  refine D.first_hit (D.hDne i hi).symm (D.orbit_symm hβ) (fun n h => ?_)
  have e : (D.A ^ n) (D.sst (D.Dm i)) = (D.A ^ (n + β)) (D.sst (D.Dp i)) := by
    rw [pow_add_apply, hβ]
  rw [e] at h ⊢
  rcases D.only_i hi _ h with h' | h'
  · exact Or.inr h'
  · exact Or.inl h'
lemma reach_ds (v : V) : ∃ i ≤ D.m, Relation.ReflTransGen D.SameP v (D.sst (D.Dp i)) ∨
    Relation.ReflTransGen D.SameP v (D.sst (D.Dm i)) := by
  obtain ⟨u, hvu, hu⟩ : ∃ u, Relation.ReflTransGen D.SameP v u ∧ ¬ D.Int u := by
    by_cases hv : D.Int v
    · obtain ⟨s, j, hj0, hj, rfl⟩ := hv
      obtain ⟨c, hc⟩ := D.hcov s j hj0 hj
      exact ⟨D.dst c, Relation.ReflTransGen.single ⟨.inl c, hc, D.dst_mem c⟩,
        D.end_not_int (Or.inl rfl)⟩
    · exact ⟨v, .refl, hv⟩
  obtain ⟨i, hi, n, hn⟩ := D.hall u
  have hex : ∃ n, D.DS ((D.A ^ n) u) := ⟨n, i, hi, Or.inl hn⟩
  set n₀ := Nat.find hex
  obtain ⟨i', hi', h'⟩ := Nat.find_spec hex
  have hw := D.walk u n₀ hu (D.ds_not_int (Nat.find_spec hex)) (fun s hs => Nat.find_min hex hs)
  refine ⟨i', hi', ?_⟩
  rcases h' with h' | h'
  · exact Or.inl (hvu.trans (h' ▸ hw))
  · exact Or.inr (hvu.trans (h' ▸ hw))
include D in
theorem isHamiltonian (hV : 2 < Fintype.card V) : G.IsHamiltonian := by
  refine fg_isHamiltonian_of_rows G hV D.pc D.st D.en D.hpc (fun c c' v h h1 h2 => D.hinner c c' v h h1 h2)
    D.hend (m := D.m) (fun i => D.sst (D.Dp i)) (fun i => D.send (D.Dp i))
    (fun i => D.sst (D.Dm i)) (fun i => D.send (D.Dm i))
    (fun i hi => D.harcA i hi) (fun i hi => D.harcB i hi) (fun i hi => ?_) (fun i hi => ?_) ?_
    (fun v => ?_)
  · obtain ⟨c, hc⟩ := D.hplus i hi
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨c, hc⟩ := D.hminus i hi
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨c, hc⟩ := D.hzero
    exact Relation.ReflTransGen.single (D.sameP_of_ends hc)
  · obtain ⟨i, hi, h | h⟩ := D.reach_ds v
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, Or.inr (Or.inr (Or.inl h))⟩
end GlueData
end GNW.FiveGlue
end

-- === MOD 255: GNW.TorusFiveDiscGlueCover ===
section
open Classical
namespace GNW.Five
open GNW GNW.FiveGlue
universe u
lemma perm_orbit_symm {V : Type*} [Fintype V] [DecidableEq V] (A : Equiv.Perm V) {a b : V} {n : ℕ}
    (h : (A ^ n) a = b) : ∃ n' : ℕ, (A ^ n') b = a := by
  refine ⟨orderOf A * n - n, ?_⟩
  have hO := orderOf_pos A
  rw [← h, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hO),
    pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
namespace CoverFrame
variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}
  (Fr : CoverFrame Rg G)
public noncomputable def lift (v : V0) : Rg.X := Classical.choose (Fr.proj_surj v)
lemma proj_lift (v : V0) : Fr.proj (Fr.lift v) = v := Classical.choose_spec (Fr.proj_surj v)
public noncomputable def succA (v : V0) : V0 := Fr.proj (Rg.next (Fr.lift v))
public noncomputable def predA (v : V0) : V0 := Fr.proj (Rg.prv (Fr.lift v))
lemma proj_next (z : Rg.X) : Fr.proj (Rg.next z) = Fr.succA (Fr.proj z) := by
  unfold succA
  obtain ⟨w, hw⟩ := Fr.proj_eq z (Fr.lift (Fr.proj z)) (Fr.proj_lift _).symm
  rw [hw, Rg.next_add, Fr.proj_add]
lemma proj_prv' (z : Rg.X) : Fr.proj (Rg.prv z) = Fr.predA (Fr.proj z) := by
  unfold predA
  obtain ⟨w, hw⟩ := Fr.proj_eq z (Fr.lift (Fr.proj z)) (Fr.proj_lift _).symm
  rw [hw, prv_add, Fr.proj_add]
public noncomputable def permA : Equiv.Perm V0 where
  toFun := Fr.succA
  invFun := Fr.predA
  left_inv v := by
    show Fr.predA (Fr.succA v) = v
    rw [succA, ← Fr.proj_prv', RowGraph.prv_next, Fr.proj_lift]
  right_inv v := by
    show Fr.succA (Fr.predA v) = v
    rw [predA, ← Fr.proj_next, RowGraph.next_prv, Fr.proj_lift]
lemma permA_apply (v : V0) : Fr.permA v = Fr.succA v := rfl
lemma permA_adj (v : V0) : G.Adj v (Fr.permA v) := by
  rw [permA_apply]
  conv_lhs => rw [← Fr.proj_lift v]
  exact Fr.proj_adj _ _ (Fr.adj_next _)
lemma permA_pow_proj (n : ℕ) (z : Rg.X) :
    (Fr.permA ^ n) (Fr.proj z) = Fr.proj ((Rg.next ^ (n : ℤ)) z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, permA_apply, ← Fr.proj_next,
      show ((n + 1 : ℕ) : ℤ) = 1 + n by push_cast; ring, RowGraph.zpow_add_apply, zpow_one]
lemma orbit_of_row {a b : Rg.X} (h : Rg.row a = Rg.row b) :
    ∃ n : ℕ, (Fr.permA ^ n) (Fr.proj a) = Fr.proj b := by
  obtain ⟨j, hj⟩ := Rg.same_row a b h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact ⟨n, by rw [Fr.permA_pow_proj, hj]⟩
  · have : (Rg.next ^ (n : ℤ)) b = a := by
      rw [← hj, ← RowGraph.zpow_add_apply, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    exact perm_orbit_symm Fr.permA (show (Fr.permA ^ n) (Fr.proj b) = Fr.proj a by
      rw [Fr.permA_pow_proj, this])
lemma gc_dvd_row_of_proj {a b : Rg.X} (h : Fr.proj a = Fr.proj b) :
    (Rg.k : ℤ) ∣ Rg.row b - Rg.row a := by
  obtain ⟨w, rfl⟩ := Fr.proj_eq a b h
  rw [Rg.row_add, add_sub_cancel_left]
  exact Fr.Acls_dvd w
include Fr in
lemma exists_shift_row (g : Rg.X) {r : ℤ} (h : (Rg.k : ℤ) ∣ r - Rg.row g) :
    ∃ w, Rg.row (Rg.add g w) = r := by
  obtain ⟨w₁, hw₁⟩ := Fr.shiftk
  obtain ⟨c, hc⟩ := h
  refine ⟨c • w₁, ?_⟩
  rw [Rg.row_add, Rew.det_zsmul_r, hw₁]
  linarith
end CoverFrame
namespace RowGraph
variable {Rg : RowGraph.{u}}
lemma next_mul_shift {p : Rg.X} {D : ℤ} {w : ℤ × ℤ} (h : (Rg.next ^ D) p = Rg.add p w) (a : ℤ) :
    (Rg.next ^ (D * a)) p = Rg.add p (a • w) := by
  have hneg : (Rg.next ^ (-D)) p = Rg.add p (-w) := by
    have h1 : (Rg.next ^ D) (Rg.add p (-w)) = p := by
      rw [zpow_add_shift, h, Rg.add_add, add_neg_cancel, Rg.add_zero]
    calc (Rg.next ^ (-D)) p = (Rg.next ^ (-D)) ((Rg.next ^ D) (Rg.add p (-w))) := by rw [h1]
      _ = Rg.add p (-w) := by
        rw [← zpow_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  induction a using Int.induction_on with
  | zero => simp [Rg.add_zero]
  | succ i ih =>
    rw [mul_add, mul_one, add_comm, zpow_add_apply, ih, zpow_add_shift, h, Rg.add_add, add_smul,
      one_smul, add_comm w]
  | pred i ih =>
    rw [show D * (-(i : ℤ) - 1) = -D + D * (-(i : ℤ)) by ring, zpow_add_apply, ih, zpow_add_shift,
      hneg, Rg.add_add, sub_smul, one_smul]
    congr 1
    abel
namespace JRows
variable {gs ge : Rg.X} (JR : Rg.JRows gs ge)
lemma row_fin (i : Fin JR.h) : JR.r₁ ≤ JR.r₁ + i ∧ JR.r₁ + i < JR.r₁ + JR.h := by
  have := i.isLt; constructor <;> omega
lemma gap_mem {r : ℤ} (h1 : JR.r₁ ≤ r) (h2 : r < JR.r₁ + JR.h) {j : ℤ} (hj0 : 0 ≤ j)
    (hj : j < Rg.dist (JR.p r) (JR.q r)) : (Rg.next ^ j) (JR.p r) ∈ Rg.Jset gs ge := by
  have hp := JR.hp r h1 h2
  have hq := JR.hq r h1 h2
  have hrow : Rg.row ((Rg.next ^ j) (JR.p r)) = r := by rw [row_zpow', hp]
  rw [JR.mem, hrow]
  have e1 := dist_zpow (JR.p r) j
  have e2 := dist_add (g := JR.p r) (h := (Rg.next ^ j) (JR.p r)) (h' := JR.q r)
    (hp.trans hrow.symm) (hrow.trans hq.symm)
  exact ⟨h1, h2, by omega, by omega⟩
lemma inner_eq {u : Rg.X} (hu : JR.Inner u) :
    ∃ j : ℤ, 0 < j ∧ j < Rg.dist (JR.p (Rg.row u)) (JR.q (Rg.row u)) ∧
      (Rg.next ^ j) (JR.p (Rg.row u)) = u := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hp := JR.hp _ h1 h2
  have hq := JR.hq _ h1 h2
  have e := dist_add (g := JR.p (Rg.row u)) (h := u) (h' := JR.q (Rg.row u)) hp hq.symm
  exact ⟨_, h3, by omega, dist_spec hp⟩
end JRows
end RowGraph
namespace CoverFrame
variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}
  (Fr : CoverFrame Rg G)
lemma no_wrap {gsA geA gsB geB : Rg.X} (JRA : Rg.JRows gsA geA) {r : ℤ} (h1 : JRA.r₁ ≤ r)
    (h2 : r < JRA.r₁ + JRA.h) {g' : Rg.X} (hg' : g' ∈ Rg.Jset gsB geB)
    (hrow : (Rg.k : ℤ) ∣ Rg.row g' - r)
    (hU : ∀ w : ℤ × ℤ, w ≠ 0 → ∀ g ∈ Rg.Jset gsA geA, Rg.add g w ∉ Rg.Jset gsB geB)
    (hdisj : ∀ g ∈ Rg.Jset gsA geA, g ∉ Rg.Jset gsB geB) :
    Fr.proj (JRA.p r) ≠ Fr.proj (JRA.q r) := by
  intro heq
  have hp := JRA.hp r h1 h2
  have hq := JRA.hq r h1 h2
  have hD := JRA.hpq r h1 h2
  set D := Rg.dist (JRA.p r) (JRA.q r) with hDdef
  obtain ⟨w, hw⟩ := Fr.proj_eq _ _ heq
  have hper : (Rg.next ^ D) (JRA.p r) = Rg.add (JRA.p r) w := by
    rw [← hw]; exact RowGraph.dist_spec (hp.trans hq.symm)
  obtain ⟨w', hw'⟩ := exists_shift_row Fr g' (r := r) (by
    have := dvd_neg.2 hrow; rwa [neg_sub] at this)
  obtain ⟨t, ht⟩ := Rg.same_row (JRA.p r) (Rg.add g' w') (by rw [hp, hw'])
  set a := t / D
  set b := t % D
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by omega)
  have hbD : b < D := Int.emod_lt_of_pos _ hD
  have htab : t = b + D * a := by linarith [Int.emod_add_mul_ediv t D]
  have hg0 : (Rg.next ^ b) (JRA.p r) ∈ Rg.Jset gsA geA := JRA.gap_mem h1 h2 hb0 hbD
  have key : Rg.add g' w' = Rg.add ((Rg.next ^ b) (JRA.p r)) (a • w) := by
    rw [← ht, htab, RowGraph.zpow_add_apply, RowGraph.next_mul_shift hper,
      RowGraph.zpow_add_shift]
  have hg'eq : g' = Rg.add ((Rg.next ^ b) (JRA.p r)) (a • w - w') := by
    have := congrArg (fun x => Rg.add x (-w')) key
    simp only [Rg.add_add] at this
    rw [add_neg_cancel, Rg.add_zero] at this
    rw [this, sub_eq_add_neg]
  by_cases hw0 : a • w - w' = 0
  · rw [hw0, Rg.add_zero] at hg'eq
    exact hdisj _ hg0 (hg'eq ▸ hg')
  · exact hU _ hw0 _ hg0 (hg'eq ▸ hg')
end CoverFrame
namespace GlueCover
variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}
public def CEnds {ι : Type} (st en : ι → Rg.X) (c : ι) (a b : Rg.X) : Prop :=
  (st c = a ∧ en c = b) ∨ (st c = b ∧ en c = a)
public def slotV {gs ge : Rg.X} (JR : Rg.JRows gs ge) (xv : Rg.X) : Option (Fin JR.h × Bool) → Rg.X
  | none => xv
  | some (i, b) => if b then JR.q (JR.r₁ + i) else JR.p (JR.r₁ + i)
public structure DLinks (Fr : CoverFrame Rg G) {gs ge : Rg.X} (JR : Rg.JRows gs ge)
    (a : Fin JR.h × Bool) (xv : Rg.X) where
  ι : Type
  [fι : Fintype ι]
  path : ι → List Rg.X
  st : ι → Rg.X
  en : ι → Rg.X
  chain : ∀ c, (path c).IsChain Fr.adj
  nodup : ∀ c, (path c).Nodup
  head : ∀ c, (path c).head? = some (st c)
  last : ∀ c, (path c).getLast? = some (en c)
  seg : ∀ c u, u ∈ path c → JR.Seg u
  inner : ∀ c u, u ∈ path c → u ≠ st c → u ≠ en c → JR.Inner u
  disj : ∀ c c' u, c ≠ c' → u ∈ path c → u ∈ path c' → u = st c ∨ u = en c
  cover : ∀ u, JR.Inner u → ∃ c, u ∈ path c
  slot : ι × Bool → Option (Fin JR.h × Bool)
  slot_vert : ∀ cb, (if cb.2 then en cb.1 else st cb.1) = slotV JR xv (slot cb)
  slot_inj : Function.Injective slot
  slot_range : ∀ o, (∃ cb, slot cb = o) ↔ o ≠ some a
  ends : ∀ c, ∃ i i' : Fin JR.h, CEnds st en c (JR.p (JR.r₁ + i)) (JR.q (JR.r₁ + i')) ∧
    (i' = i ∨ i'.val + 1 = i.val)
public instance instFintypeDLinksIota {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge}
    {a : Fin JR.h × Bool} {xv : Rg.X} {L : DLinks Fr JR a xv} : Fintype L.ι := L.fι
section Seg
variable {Pm Qm : Rg.X} (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)
public abbrev Sg := Fin JRp.h ⊕ Fin JRm.h
public def pOf : Sg JRp JRm → Rg.X
  | .inl i => JRp.p (JRp.r₁ + i)
  | .inr i => JRm.p (JRm.r₁ + i)
public def qOf : Sg JRp JRm → Rg.X
  | .inl i => JRp.q (JRp.r₁ + i)
  | .inr i => JRm.q (JRm.r₁ + i)
public def rowOf : Sg JRp JRm → ℤ
  | .inl i => JRp.r₁ + i
  | .inr i => JRm.r₁ + i
public def JOf : Sg JRp JRm → Set Rg.X
  | .inl _ => Rg.Jset (Rg.next Pm) (Rg.next Qm)
  | .inr _ => Rg.Jset Pm Qm
public noncomputable def lenOf (s : Sg JRp JRm) : ℕ := (Rg.dist (pOf JRp JRm s) (qOf JRp JRm s)).toNat
lemma row_pOf (s : Sg JRp JRm) : Rg.row (pOf JRp JRm s) = rowOf JRp JRm s := by
  rcases s with i | i
  · exact JRp.hp _ (JRp.row_fin i).1 (JRp.row_fin i).2
  · exact JRm.hp _ (JRm.row_fin i).1 (JRm.row_fin i).2
lemma row_qOf (s : Sg JRp JRm) : Rg.row (qOf JRp JRm s) = rowOf JRp JRm s := by
  rcases s with i | i
  · exact JRp.hq _ (JRp.row_fin i).1 (JRp.row_fin i).2
  · exact JRm.hq _ (JRm.row_fin i).1 (JRm.row_fin i).2
lemma dist_pos (s : Sg JRp JRm) : 0 < Rg.dist (pOf JRp JRm s) (qOf JRp JRm s) := by
  rcases s with i | i
  · exact JRp.hpq _ (JRp.row_fin i).1 (JRp.row_fin i).2
  · exact JRm.hpq _ (JRm.row_fin i).1 (JRm.row_fin i).2
lemma lenOf_eq (s : Sg JRp JRm) : (lenOf JRp JRm s : ℤ) = Rg.dist (pOf JRp JRm s) (qOf JRp JRm s) :=
  Int.toNat_of_nonneg (dist_pos JRp JRm s).le
lemma lenOf_pos (s : Sg JRp JRm) : 0 < lenOf JRp JRm s := by
  have := lenOf_eq JRp JRm s; have := dist_pos JRp JRm s; omega
lemma next_len (s : Sg JRp JRm) : (Rg.next ^ (lenOf JRp JRm s : ℤ)) (pOf JRp JRm s) = qOf JRp JRm s := by
  rw [lenOf_eq]
  exact RowGraph.dist_spec ((row_pOf JRp JRm s).trans (row_qOf JRp JRm s).symm)
lemma gap_in (s : Sg JRp JRm) {j : ℤ} (hj0 : 0 ≤ j) (hj : j < lenOf JRp JRm s) :
    (Rg.next ^ j) (pOf JRp JRm s) ∈ JOf JRp JRm s := by
  rw [lenOf_eq] at hj
  rcases s with i | i
  · exact JRp.gap_mem (JRp.row_fin i).1 (JRp.row_fin i).2 hj0 hj
  · exact JRm.gap_mem (JRm.row_fin i).1 (JRm.row_fin i).2 hj0 hj
lemma row_gap (s : Sg JRp JRm) (j : ℤ) : Rg.row ((Rg.next ^ j) (pOf JRp JRm s)) = rowOf JRp JRm s := by
  rw [RowGraph.row_zpow', row_pOf]
end Seg
section Build
variable (Fr : CoverFrame Rg G) {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm)
  (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)
lemma JOf_U {s : Sg JRp JRm} {g : Rg.X} (h : g ∈ JOf JRp JRm s) :
    g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ g ∈ Rg.Jset Pm Qm := by
  rcases s with i | i
  · exact Or.inl h
  · exact Or.inr h
include hRP in
lemma U_disj {w : ℤ × ℤ} (hw : w ≠ 0) {g : Rg.X}
    (hg : g ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ g ∈ Rg.Jset Pm Qm)
    (hg' : Rg.add g w ∈ Rg.Jset (Rg.next Pm) (Rg.next Qm) ∨ Rg.add g w ∈ Rg.Jset Pm Qm) : False :=
  hRP.2.2.2.2.2.2.1 w hw g hg hg'
include hRP in
lemma edge_inj (s s' : Sg JRp JRm) (j j' : ℕ) (hj : j < lenOf JRp JRm s)
    (hj' : j' < lenOf JRp JRm s')
    (h : (Fr.permA ^ j) (Fr.proj (pOf JRp JRm s)) = (Fr.permA ^ j') (Fr.proj (pOf JRp JRm s'))) :
    s = s' ∧ j = j' := by
  rw [Fr.permA_pow_proj, Fr.permA_pow_proj] at h
  have hg := gap_in JRp JRm s (j := j) (by positivity) (by exact_mod_cast hj)
  have hg' := gap_in JRp JRm s' (j := j') (by positivity) (by exact_mod_cast hj')
  obtain ⟨w, hw⟩ := Fr.proj_eq _ _ h
  by_cases hw0 : w = 0
  · rw [hw0, Rg.add_zero] at hw
    have hrow := congrArg Rg.row hw
    rw [row_gap, row_gap] at hrow
    rcases s with i | i <;> rcases s' with i' | i'
    · have hii : ((i' : ℕ) : ℤ) = (i : ℕ) := by simp only [rowOf] at hrow; omega
      obtain rfl : i' = i := Fin.ext (by exact_mod_cast hii)
      refine ⟨rfl, ?_⟩
      have := RowGraph.zpow_inj hw
      exact_mod_cast this.symm
    · exact (RowGraph.Jset_pm_disj hRP hg (hw ▸ hg')).elim
    · exact (RowGraph.Jset_pm_disj hRP (hw ▸ hg') hg).elim
    · have hii : ((i' : ℕ) : ℤ) = (i : ℕ) := by simp only [rowOf] at hrow; omega
      obtain rfl : i' = i := Fin.ext (by exact_mod_cast hii)
      refine ⟨rfl, ?_⟩
      have := RowGraph.zpow_inj hw
      exact_mod_cast this.symm
  · exact (U_disj hRP hw0 (JOf_U JRp JRm hg) (hw ▸ JOf_U JRp JRm hg')).elim
lemma send_proj (s : Sg JRp JRm) :
    (Fr.permA ^ lenOf JRp JRm s) (Fr.proj (pOf JRp JRm s)) = Fr.proj (qOf JRp JRm s) := by
  rw [Fr.permA_pow_proj, next_len]
public def idxOf {gs ge : Rg.X} (JR : Rg.JRows gs ge) (r : ℤ) : Fin JR.h :=
  ⟨(r - JR.r₁).toNat % JR.h, Nat.mod_lt _ (by have := JR.hh; omega)⟩
lemma idxOf_eq {gs ge : Rg.X} (JR : Rg.JRows gs ge) {r : ℤ} (h1 : JR.r₁ ≤ r) (h2 : r < JR.r₁ + JR.h) :
    JR.r₁ + ((idxOf JR r : ℕ) : ℤ) = r := by
  unfold idxOf
  simp only
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (by omega)]
  ring
lemma idxOf_self {gs ge : Rg.X} (JR : Rg.JRows gs ge) (x : Fin JR.h) :
    idxOf JR (JR.r₁ + x) = x := by
  apply Fin.ext
  unfold idxOf
  simp only [add_sub_cancel_left, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt x.isLt
end Build
section OneDisc
variable (Fr : CoverFrame Rg G) {gs ge : Rg.X} {JR : Rg.JRows gs ge} {a : Fin JR.h × Bool}
  {xv : Rg.X} (L : DLinks Fr JR a xv)
lemma _root_.GNW.Five.RowGraph.JRows.inner_of_gap (JR : Rg.JRows gs ge) {r : ℤ} (h1 : JR.r₁ ≤ r)
    (h2 : r < JR.r₁ + JR.h) {j : ℤ} (hj0 : 0 < j) (hj : j < Rg.dist (JR.p r) (JR.q r)) :
    JR.Inner ((Rg.next ^ j) (JR.p r)) := by
  have hp := JR.hp r h1 h2
  have hq := JR.hq r h1 h2
  have hrow : Rg.row ((Rg.next ^ j) (JR.p r)) = r := by rw [RowGraph.row_zpow', hp]
  have e1 := RowGraph.dist_zpow (JR.p r) j
  have e2 := RowGraph.dist_add (g := JR.p r) (h := (Rg.next ^ j) (JR.p r)) (h' := JR.q r)
    (hp.trans hrow.symm) (hrow.trans hq.symm)
  unfold RowGraph.JRows.Inner
  rw [hrow]
  exact ⟨h1, h2, by omega, by omega⟩
lemma stne (hnw : ∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → Fr.proj (JR.p r) ≠ Fr.proj (JR.q r))
    (c : L.ι) : Fr.proj (L.st c) ≠ Fr.proj (L.en c) := by
  obtain ⟨i, i', hce, hii⟩ := L.ends c
  have hf := JR.row_fin i
  have hf' := JR.row_fin i'
  have key : Fr.proj (JR.p (JR.r₁ + i)) ≠ Fr.proj (JR.q (JR.r₁ + i')) := by
    rcases hii with rfl | hii
    · exact hnw _ hf.1 hf.2
    · intro h
      have hd := Fr.gc_dvd_row_of_proj h
      rw [JR.hp _ hf.1 hf.2, JR.hq _ hf'.1 hf'.2] at hd
      have e : JR.r₁ + ((i' : ℕ) : ℤ) - (JR.r₁ + ((i : ℕ) : ℤ)) = -1 := by omega
      rw [e] at hd
      have h1 : (Rg.k : ℤ) ∣ 1 := dvd_neg.1 hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      have := Rg.hk2
      omega
  rcases hce with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact key
  · rw [h1, h2]; exact fun h => key h.symm
lemma inj (hnw : ∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → Fr.proj (JR.p r) ≠ Fr.proj (JR.q r))
    (hPS : ∀ z u, JR.Inner z → JR.Seg u → Fr.proj u = Fr.proj z → u = z) (c : L.ι)
    {x y : Rg.X} (hx : x ∈ L.path c) (hy : y ∈ L.path c) (h : Fr.proj x = Fr.proj y) : x = y := by
  by_cases hxe : x = L.st c ∨ x = L.en c
  · by_cases hye : y = L.st c ∨ y = L.en c
    · rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
      · rfl
      · exact absurd h (stne Fr L hnw c)
      · exact absurd h.symm (stne Fr L hnw c)
      · rfl
    · push_neg at hye
      exact hPS y x (L.inner c y hy hye.1 hye.2) (L.seg c x hx) h
  · push_neg at hxe
    exact (hPS x y (L.inner c x hx hxe.1 hxe.2) (L.seg c y hy) h.symm).symm
lemma hdp (hnw : ∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → Fr.proj (JR.p r) ≠ Fr.proj (JR.q r))
    (hPS : ∀ z u, JR.Inner z → JR.Seg u → Fr.proj u = Fr.proj z → u = z) (c : L.ι) :
    ((L.path c).map Fr.proj).IsChain G.Adj ∧ ((L.path c).map Fr.proj).Nodup ∧
      ((L.path c).map Fr.proj).head? = some (Fr.proj (L.st c)) ∧
      ((L.path c).map Fr.proj).getLast? = some (Fr.proj (L.en c)) ∧
      Fr.proj (L.st c) ≠ Fr.proj (L.en c) := by
  refine ⟨?_, ?_, ?_, ?_, stne Fr L hnw c⟩
  · exact (List.isChain_map Fr.proj).2 ((L.chain c).imp fun a b h => Fr.proj_adj a b h)
  · exact List.Nodup.map_on (fun x hx y hy h => inj Fr L hnw hPS c hx hy h) (L.nodup c)
  · rw [List.head?_map, L.head c]; rfl
  · rw [List.getLast?_map, L.last c]; rfl
lemma int_of {c : L.ι} {v : V0} (hv : v ∈ (L.path c).map Fr.proj) (h1 : v ≠ Fr.proj (L.st c))
    (h2 : v ≠ Fr.proj (L.en c)) :
    ∃ r j, JR.r₁ ≤ r ∧ r < JR.r₁ + JR.h ∧ 0 < j ∧ j < Rg.dist (JR.p r) (JR.q r) ∧
      Fr.proj ((Rg.next ^ j) (JR.p r)) = v := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  have hin := L.inner c u hu (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
  obtain ⟨j, hj0, hj, hju⟩ := JR.inner_eq hin
  exact ⟨_, j, hin.1, hin.2.1, hj0, hj, by rw [hju]⟩
end OneDisc
section Glue
variable {Pm Qm : Rg.X} (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)
public def fP (aM : Fin JRm.h × Bool) : Option (Fin JRp.h × Bool) → Sg JRp JRm × Bool
  | some x => (.inl x.1, x.2)
  | none => (.inr aM.1, aM.2)
public def fM (aP : Fin JRp.h × Bool) : Option (Fin JRm.h × Bool) → Sg JRp JRm × Bool
  | some x => (.inr x.1, x.2)
  | none => (.inl aP.1, aP.2)
lemma fP_inj (aM : Fin JRm.h × Bool) {o₁ o₂ : Option (Fin JRp.h × Bool)}
    (h : fP JRp JRm aM o₁ = fP JRp JRm aM o₂) : o₁ = o₂ := by
  rcases o₁ with _ | ⟨i₁, b₁⟩ <;> rcases o₂ with _ | ⟨i₂, b₂⟩ <;> simp_all [fP]
lemma fM_inj (aP : Fin JRp.h × Bool) {o₁ o₂ : Option (Fin JRm.h × Bool)}
    (h : fM JRp JRm aP o₁ = fM JRp JRm aP o₂) : o₁ = o₂ := by
  rcases o₁ with _ | ⟨i₁, b₁⟩ <;> rcases o₂ with _ | ⟨i₂, b₂⟩ <;> simp_all [fM]
lemma fP_fM (aP : Fin JRp.h × Bool) (aM : Fin JRm.h × Bool) {o₁ : Option (Fin JRp.h × Bool)}
    {o₂ : Option (Fin JRm.h × Bool)} (h : fP JRp JRm aM o₁ = fM JRp JRm aP o₂) :
    o₁ = some aP ∨ o₂ = some aM := by
  rcases o₁ with _ | ⟨i₁, b₁⟩ <;> rcases o₂ with _ | ⟨i₂, b₂⟩
  · simp [fP, fM] at h
  · right
    simp only [fP, fM, Prod.mk.injEq, Sum.inr.injEq] at h
    exact congrArg some (Prod.ext h.1.symm h.2.symm)
  · left
    simp only [fP, fM, Prod.mk.injEq, Sum.inl.injEq] at h
    exact congrArg some (Prod.ext h.1 h.2)
  · simp [fP, fM] at h
variable (Fr : CoverFrame Rg G) (hRP : Rg.RewiringPoints Pm Qm)
  (hrp : JRp.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRp.r₁ + JRp.h)
  (hrm : JRm.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRm.r₁ + JRm.h)
  {aP : Fin JRp.h × Bool} {aM : Fin JRm.h × Bool} {xvP xvM : Rg.X}
  (Lp : DLinks Fr JRp aP xvP) (Lm : DLinks Fr JRm aM xvM)
include hRP in
lemma exists_cong {gs ge : Rg.X} (JR : Rg.JRows gs ge)
    (hr : JR.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JR.r₁ + JR.h) (r : ℤ) :
    ∃ g ∈ Rg.Jset gs ge, (Rg.k : ℤ) ∣ Rg.row g - r := by
  have hQ := hRP.1
  have hk : (0 : ℤ) < Rg.k := by have := Rg.hk2; omega
  set e := (r - Rg.row Pm) % (Rg.k : ℤ) with he
  have he0 : 0 ≤ e := Int.emod_nonneg _ (by omega)
  have hek : e < Rg.k := Int.emod_lt_of_pos _ hk
  have h1 : JR.r₁ ≤ Rg.row Pm + e := by omega
  have h2 : Rg.row Pm + e < JR.r₁ + JR.h := by omega
  refine ⟨JR.p (Rg.row Pm + e), JR.p_mem h1 h2, ?_⟩
  rw [JR.hp _ h1 h2]
  refine ⟨-((r - Rg.row Pm) / Rg.k), ?_⟩
  have := Int.emod_add_mul_ediv (r - Rg.row Pm) (Rg.k : ℤ)
  rw [← he] at this
  linarith
include hRP hrm in
lemma nowrapP {r : ℤ} (h1 : JRp.r₁ ≤ r) (h2 : r < JRp.r₁ + JRp.h) :
    Fr.proj (JRp.p r) ≠ Fr.proj (JRp.q r) := by
  obtain ⟨g', hg', hdvd⟩ := exists_cong hRP JRm hrm r
  exact Fr.no_wrap JRp h1 h2 hg' hdvd (fun w hw g hg hg2 => U_disj hRP hw (Or.inl hg) (Or.inr hg2))
    (fun g hg hg2 => RowGraph.Jset_pm_disj hRP hg hg2)
include hRP hrp in
lemma nowrapM {r : ℤ} (h1 : JRm.r₁ ≤ r) (h2 : r < JRm.r₁ + JRm.h) :
    Fr.proj (JRm.p r) ≠ Fr.proj (JRm.q r) := by
  obtain ⟨g', hg', hdvd⟩ := exists_cong hRP JRp hrp r
  exact Fr.no_wrap JRm h1 h2 hg' hdvd (fun w hw g hg hg2 => U_disj hRP hw (Or.inr hg) (Or.inl hg2))
    (fun g hg hg2 => RowGraph.Jset_pm_disj hRP hg2 hg)
public def dpOf : Lp.ι ⊕ Lm.ι → List V0
  | .inl c => (Lp.path c).map Fr.proj
  | .inr c => (Lm.path c).map Fr.proj
public def dstOf : Lp.ι ⊕ Lm.ι → V0
  | .inl c => Fr.proj (Lp.st c)
  | .inr c => Fr.proj (Lm.st c)
public def denOf : Lp.ι ⊕ Lm.ι → V0
  | .inl c => Fr.proj (Lp.en c)
  | .inr c => Fr.proj (Lm.en c)
include hRP hrp hrm in
lemma hdpG (c : Lp.ι ⊕ Lm.ι) :
    (dpOf JRp JRm Fr Lp Lm c).IsChain G.Adj ∧ (dpOf JRp JRm Fr Lp Lm c).Nodup ∧
      (dpOf JRp JRm Fr Lp Lm c).head? = some (dstOf JRp JRm Fr Lp Lm c) ∧
      (dpOf JRp JRm Fr Lp Lm c).getLast? = some (denOf JRp JRm Fr Lp Lm c) ∧
      dstOf JRp JRm Fr Lp Lm c ≠ denOf JRp JRm Fr Lp Lm c := by
  rcases c with c | c
  · exact hdp Fr Lp (fun r h1 h2 => nowrapP JRp JRm Fr hRP hrm h1 h2)
      (fun z u hz hu h => (RowGraph.proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).1
        (Or.inl hz) (Or.inl hu) h) c
  · exact hdp Fr Lm (fun r h1 h2 => nowrapM JRp JRm Fr hRP hrp h1 h2)
      (fun z u hz hu h => (RowGraph.proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).1
        (Or.inr hz) (Or.inr hu) h) c
lemma hintG (c : Lp.ι ⊕ Lm.ι) (v : V0) (hv : v ∈ dpOf JRp JRm Fr Lp Lm c)
    (h1 : v ≠ dstOf JRp JRm Fr Lp Lm c) (h2 : v ≠ denOf JRp JRm Fr Lp Lm c) :
    ∃ s j, 0 < j ∧ j < lenOf JRp JRm s ∧ (Fr.permA ^ j) (Fr.proj (pOf JRp JRm s)) = v := by
  rcases c with c | c
  · obtain ⟨r, j, hr1, hr2, hj0, hj, hjv⟩ := int_of Fr Lp hv h1 h2
    have he := idxOf_eq JRp hr1 hr2
    refine ⟨.inl (idxOf JRp r), j.toNat, by omega, ?_, ?_⟩
    · have := lenOf_eq JRp JRm (.inl (idxOf JRp r))
      simp only [pOf, qOf, he] at this
      omega
    · rw [Fr.permA_pow_proj, Int.toNat_of_nonneg hj0.le]
      simp only [pOf, he]
      exact hjv
  · obtain ⟨r, j, hr1, hr2, hj0, hj, hjv⟩ := int_of Fr Lm hv h1 h2
    have he := idxOf_eq JRm hr1 hr2
    refine ⟨.inr (idxOf JRm r), j.toNat, by omega, ?_, ?_⟩
    · have := lenOf_eq JRp JRm (.inr (idxOf JRm r))
      simp only [pOf, qOf, he] at this
      omega
    · rw [Fr.permA_pow_proj, Int.toNat_of_nonneg hj0.le]
      simp only [pOf, he]
      exact hjv
include hRP in
lemma hexclG (c c' : Lp.ι ⊕ Lm.ι) (v : V0) (hcc : c ≠ c') (hv : v ∈ dpOf JRp JRm Fr Lp Lm c)
    (hv' : v ∈ dpOf JRp JRm Fr Lp Lm c') :
    v = dstOf JRp JRm Fr Lp Lm c ∨ v = denOf JRp JRm Fr Lp Lm c := by
  have PS := fun z u => RowGraph.proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)
  rcases c with c | c <;> rcases c' with c' | c' <;>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv <;> obtain ⟨u', hu', hu'u⟩ := List.mem_map.1 hv'
  · by_cases hue : u = Lp.st c ∨ u = Lp.en c
    · rcases hue with h | h
      · exact Or.inl (by simp only [dstOf, h])
      · exact Or.inr (by simp only [denOf, h])
    push_neg at hue
    have hin := Lp.inner c u hu hue.1 hue.2
    have e := (PS u u').1 (Or.inl hin) (Or.inl (Lp.seg c' u' hu')) hu'u
    subst e
    rcases Lp.disj c c' u' (fun h => hcc (congrArg Sum.inl h)) hu hu' with h | h
    · exact Or.inl (by simp only [dstOf, h])
    · exact Or.inr (by simp only [denOf, h])
  · by_cases hue : u = Lp.st c ∨ u = Lp.en c
    · rcases hue with h | h
      · exact Or.inl (by simp only [dstOf, h])
      · exact Or.inr (by simp only [denOf, h])
    push_neg at hue
    have hin := Lp.inner c u hu hue.1 hue.2
    exact ((PS u u').2.1 hin (Lm.seg c' u' hu') hu'u).elim
  · by_cases hue : u = Lm.st c ∨ u = Lm.en c
    · rcases hue with h | h
      · exact Or.inl (by simp only [dstOf, h])
      · exact Or.inr (by simp only [denOf, h])
    push_neg at hue
    have hin := Lm.inner c u hu hue.1 hue.2
    exact ((PS u u').2.2 hin (Lp.seg c' u' hu') hu'u).elim
  · by_cases hue : u = Lm.st c ∨ u = Lm.en c
    · rcases hue with h | h
      · exact Or.inl (by simp only [dstOf, h])
      · exact Or.inr (by simp only [denOf, h])
    push_neg at hue
    have hin := Lm.inner c u hu hue.1 hue.2
    have e := (PS u u').1 (Or.inr hin) (Or.inr (Lm.seg c' u' hu')) hu'u
    subst e
    rcases Lm.disj c c' u' (fun h => hcc (congrArg Sum.inr h)) hu hu' with h | h
    · exact Or.inl (by simp only [dstOf, h])
    · exact Or.inr (by simp only [denOf, h])
lemma hcovG (s : Sg JRp JRm) (j : ℕ) (hj0 : 0 < j) (hj : j < lenOf JRp JRm s) :
    ∃ c, (Fr.permA ^ j) (Fr.proj (pOf JRp JRm s)) ∈ dpOf JRp JRm Fr Lp Lm c := by
  have hl := lenOf_eq JRp JRm s
  rw [Fr.permA_pow_proj]
  rcases s with i | i
  · have hf := JRp.row_fin i
    have hin := JRp.inner_of_gap hf.1 hf.2 (j := j) (by exact_mod_cast hj0)
      (by simp only [pOf, qOf] at hl; omega)
    obtain ⟨c, hc⟩ := Lp.cover _ hin
    exact ⟨.inl c, List.mem_map.2 ⟨_, hc, rfl⟩⟩
  · have hf := JRm.row_fin i
    have hin := JRm.inner_of_gap hf.1 hf.2 (j := j) (by exact_mod_cast hj0)
      (by simp only [pOf, qOf] at hl; omega)
    obtain ⟨c, hc⟩ := Lm.cover _ hin
    exact ⟨.inr c, List.mem_map.2 ⟨_, hc, rfl⟩⟩
public def fB : (Lp.ι ⊕ Lm.ι) × Bool → Sg JRp JRm × Bool
  | (.inl c, b) => fP JRp JRm aM (Lp.slot (c, b))
  | (.inr c, b) => fM JRp JRm aP (Lm.slot (c, b))
lemma fB_bij : Function.Bijective (fB JRp JRm Fr Lp Lm) := by
  constructor
  · rintro ⟨c₁ | c₁, b₁⟩ ⟨c₂ | c₂, b₂⟩ h <;> simp only [fB] at h
    · have := Lp.slot_inj (fP_inj JRp JRm aM h)
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exfalso
      rcases fP_fM JRp JRm aP aM h with h' | h'
      · exact (Lp.slot_range _).1 ⟨_, h'⟩ rfl
      · exact (Lm.slot_range _).1 ⟨_, h'⟩ rfl
    · exfalso
      rcases fP_fM JRp JRm aP aM h.symm with h' | h'
      · exact (Lp.slot_range _).1 ⟨_, h'⟩ rfl
      · exact (Lm.slot_range _).1 ⟨_, h'⟩ rfl
    · have := Lm.slot_inj (fM_inj JRp JRm aP h)
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
  · rintro ⟨i | i, b⟩
    · by_cases hab : (i, b) = aP
      · obtain ⟨cb, hcb⟩ := (Lm.slot_range none).2 (by simp)
        refine ⟨(.inr cb.1, cb.2), ?_⟩
        simp only [fB, Prod.mk.eta, hcb, fM]
        rw [← hab]
      · obtain ⟨cb, hcb⟩ := (Lp.slot_range (some (i, b))).2 (by simpa using hab)
        refine ⟨(.inl cb.1, cb.2), ?_⟩
        simp only [fB, Prod.mk.eta, hcb, fP]
    · by_cases hab : (i, b) = aM
      · obtain ⟨cb, hcb⟩ := (Lp.slot_range none).2 (by simp)
        refine ⟨(.inl cb.1, cb.2), ?_⟩
        simp only [fB, Prod.mk.eta, hcb, fP]
        rw [← hab]
      · obtain ⟨cb, hcb⟩ := (Lm.slot_range (some (i, b))).2 (by simpa using hab)
        refine ⟨(.inr cb.1, cb.2), ?_⟩
        simp only [fB, Prod.mk.eta, hcb, fM]
lemma G_vert (s : Sg JRp JRm) (b : Bool) :
    (if b then (Fr.permA ^ lenOf JRp JRm s) (Fr.proj (pOf JRp JRm s)) else Fr.proj (pOf JRp JRm s)) =
      Fr.proj (if b then qOf JRp JRm s else pOf JRp JRm s) := by
  cases b
  · simp
  · simp only [if_true]; exact send_proj Fr JRp JRm s
lemma slotP_eq (hxP : slotV JRm xvM (some aM) = xvP) (o : Option (Fin JRp.h × Bool)) :
    Fr.proj (slotV JRp xvP o) = Fr.proj (if (fP JRp JRm aM o).2 then qOf JRp JRm (fP JRp JRm aM o).1
      else pOf JRp JRm (fP JRp JRm aM o).1) := by
  rcases o with _ | ⟨i, b'⟩
  · simp only [fP]
    rw [← hxP]
    rcases aM with ⟨i, b'⟩
    cases b' <;> rfl
  · simp only [fP]
    cases b' <;> rfl
lemma slotM_eq (hxM : slotV JRp xvP (some aP) = xvM) (o : Option (Fin JRm.h × Bool)) :
    Fr.proj (slotV JRm xvM o) = Fr.proj (if (fM JRp JRm aP o).2 then qOf JRp JRm (fM JRp JRm aP o).1
      else pOf JRp JRm (fM JRp JRm aP o).1) := by
  rcases o with _ | ⟨i, b'⟩
  · simp only [fM]
    rw [← hxM]
    rcases aP with ⟨i, b'⟩
    cases b' <;> rfl
  · simp only [fM]
    cases b' <;> rfl
lemma hcompG (hxP : slotV JRm xvM (some aM) = xvP) (hxM : slotV JRp xvP (some aP) = xvM)
    (cb : (Lp.ι ⊕ Lm.ι) × Bool) :
    (if cb.2 then denOf JRp JRm Fr Lp Lm cb.1 else dstOf JRp JRm Fr Lp Lm cb.1) =
      (if (fB JRp JRm Fr Lp Lm cb).2 then
        (Fr.permA ^ lenOf JRp JRm (fB JRp JRm Fr Lp Lm cb).1)
          (Fr.proj (pOf JRp JRm (fB JRp JRm Fr Lp Lm cb).1))
      else Fr.proj (pOf JRp JRm (fB JRp JRm Fr Lp Lm cb).1)) := by
  rw [G_vert]
  obtain ⟨c | c, b⟩ := cb
  · have hL : (if b then denOf JRp JRm Fr Lp Lm (.inl c) else dstOf JRp JRm Fr Lp Lm (.inl c)) =
        Fr.proj (slotV JRp xvP (Lp.slot (c, b))) := by
      rw [← Lp.slot_vert (c, b)]; cases b <;> rfl
    dsimp only
    rw [hL]
    exact slotP_eq JRp JRm Fr hxP _
  · have hL : (if b then denOf JRp JRm Fr Lp Lm (.inr c) else dstOf JRp JRm Fr Lp Lm (.inr c)) =
        Fr.proj (slotV JRm xvM (Lm.slot (c, b))) := by
      rw [← Lm.slot_vert (c, b)]; cases b <;> rfl
    dsimp only
    rw [hL]
    exact slotM_eq JRp JRm Fr hxM _
public def DpOf (i : ℕ) : Sg JRp JRm := .inl (idxOf JRp (Rg.row Pm + i))
public def DmOf (i : ℕ) : Sg JRp JRm := .inr (idxOf JRm (Rg.row Pm + i))
include hRP hrp in
lemma rangeP {i : ℕ} (hi : i ≤ Rg.k - 1) :
    JRp.r₁ ≤ Rg.row Pm + i ∧ Rg.row Pm + i < JRp.r₁ + JRp.h := by
  have := hRP.1; have := Rg.hk2; constructor <;> omega
include hRP hrm in
lemma rangeM {i : ℕ} (hi : i ≤ Rg.k - 1) :
    JRm.r₁ ≤ Rg.row Pm + i ∧ Rg.row Pm + i < JRm.r₁ + JRm.h := by
  have := hRP.1; have := Rg.hk2; constructor <;> omega
include hRP hrp in
lemma pOf_Dp {i : ℕ} (hi : i ≤ Rg.k - 1) : pOf JRp JRm (DpOf JRp JRm i) = JRp.p (Rg.row Pm + i) := by
  have h := rangeP JRp hRP hrp hi
  show JRp.p (JRp.r₁ + _) = _
  rw [idxOf_eq JRp h.1 h.2]
include hRP hrp in
lemma qOf_Dp {i : ℕ} (hi : i ≤ Rg.k - 1) : qOf JRp JRm (DpOf JRp JRm i) = JRp.q (Rg.row Pm + i) := by
  have h := rangeP JRp hRP hrp hi
  show JRp.q (JRp.r₁ + _) = _
  rw [idxOf_eq JRp h.1 h.2]
include hRP hrm in
lemma pOf_Dm {i : ℕ} (hi : i ≤ Rg.k - 1) : pOf JRp JRm (DmOf JRp JRm i) = JRm.p (Rg.row Pm + i) := by
  have h := rangeM JRm hRP hrm hi
  show JRm.p (JRm.r₁ + _) = _
  rw [idxOf_eq JRm h.1 h.2]
include hRP hrm in
lemma qOf_Dm {i : ℕ} (hi : i ≤ Rg.k - 1) : qOf JRp JRm (DmOf JRp JRm i) = JRm.q (Rg.row Pm + i) := by
  have h := rangeM JRm hRP hrm hi
  show JRm.q (JRm.r₁ + _) = _
  rw [idxOf_eq JRm h.1 h.2]
include hRP hrp hrm in
lemma horbG (i : ℕ) (hi : i ≤ Rg.k - 1) :
    ∃ n : ℕ, (Fr.permA ^ n) (Fr.proj (pOf JRp JRm (DpOf JRp JRm i))) =
      Fr.proj (pOf JRp JRm (DmOf JRp JRm i)) := by
  rw [pOf_Dp JRp JRm hRP hrp hi, pOf_Dm JRp JRm hRP hrm hi]
  have h1 := rangeP JRp hRP hrp hi
  have h2 := rangeM JRm hRP hrm hi
  exact Fr.orbit_of_row (by rw [JRp.hp _ h1.1 h1.2, JRm.hp _ h2.1 h2.2])
lemma eq_of_dvd_lt {i i' : ℕ} (hi : i ≤ Rg.k - 1) (hi' : i' ≤ Rg.k - 1)
    (h : (Rg.k : ℤ) ∣ (Rg.row Pm + i') - (Rg.row Pm + i)) : i = i' := by
  have h' : (Rg.k : ℤ) ∣ ((i' : ℤ) - i) := by
    have e : (Rg.row Pm + (i' : ℤ)) - (Rg.row Pm + i) = (i' : ℤ) - i := by ring
    rwa [e] at h
  have := Rg.hk2
  have habs : |((i' : ℤ) - i)| < Rg.k := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h' habs
  omega
include hRP hrp hrm in
lemma hsepG (i : ℕ) (hi : i ≤ Rg.k - 1) (i' : ℕ) (hi' : i' ≤ Rg.k - 1) (hne : i ≠ i') (n : ℕ) :
    (Fr.permA ^ n) (Fr.proj (pOf JRp JRm (DpOf JRp JRm i))) ≠ Fr.proj (pOf JRp JRm (DpOf JRp JRm i')) ∧
    (Fr.permA ^ n) (Fr.proj (pOf JRp JRm (DpOf JRp JRm i))) ≠
      Fr.proj (pOf JRp JRm (DmOf JRp JRm i')) := by
  have h1 := rangeP JRp hRP hrp hi
  have h1' := rangeP JRp hRP hrp hi'
  have h2' := rangeM JRm hRP hrm hi'
  rw [Fr.permA_pow_proj, pOf_Dp JRp JRm hRP hrp hi, pOf_Dp JRp JRm hRP hrp hi',
    pOf_Dm JRp JRm hRP hrm hi']
  constructor
  · intro h
    have hd := Fr.gc_dvd_row_of_proj h
    rw [RowGraph.row_zpow', JRp.hp _ h1.1 h1.2, JRp.hp _ h1'.1 h1'.2] at hd
    exact hne (eq_of_dvd_lt hi hi' hd)
  · intro h
    have hd := Fr.gc_dvd_row_of_proj h
    rw [RowGraph.row_zpow', JRp.hp _ h1.1 h1.2, JRm.hp _ h2'.1 h2'.2] at hd
    exact hne (eq_of_dvd_lt hi hi' hd)
include hRP hrp in
lemma hallG (v : V0) : ∃ i ≤ Rg.k - 1, ∃ n : ℕ,
    (Fr.permA ^ n) v = Fr.proj (pOf JRp JRm (DpOf JRp JRm i)) := by
  set z := Fr.lift v
  have hk : (0 : ℤ) < Rg.k := by have := Rg.hk2; omega
  set e := (Rg.row z - Rg.row Pm) % (Rg.k : ℤ) with he
  have he0 : 0 ≤ e := Int.emod_nonneg _ (by omega)
  have hek : e < Rg.k := Int.emod_lt_of_pos _ hk
  have hi : e.toNat ≤ Rg.k - 1 := by omega
  obtain ⟨w, hw⟩ := Fr.exists_shift_row z (r := Rg.row Pm + e) (by
    refine ⟨-((Rg.row z - Rg.row Pm) / Rg.k), ?_⟩
    have := Int.emod_add_mul_ediv (Rg.row z - Rg.row Pm) (Rg.k : ℤ)
    rw [← he] at this
    linarith)
  have h1 := rangeP JRp hRP hrp hi
  have hrow : Rg.row (Rg.add z w) = Rg.row (JRp.p (Rg.row Pm + (e.toNat : ℕ))) := by
    rw [hw, JRp.hp _ h1.1 h1.2, Int.toNat_of_nonneg he0]
  obtain ⟨n, hn⟩ := Fr.orbit_of_row hrow
  refine ⟨e.toNat, hi, n, ?_⟩
  rw [pOf_Dp JRp JRm hRP hrp hi, ← hn, Fr.proj_add, Fr.proj_lift]
lemma ends_of_cends {c : Lp.ι} {a b : Rg.X} (h : CEnds Lp.st Lp.en c a b) :
    EndsAt (dstOf JRp JRm Fr Lp Lm) (denOf JRp JRm Fr Lp Lm) (.inl c) (Fr.proj a) (Fr.proj b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp only [dstOf, h1], by simp only [denOf, h2]⟩
  · exact Or.inr ⟨by simp only [dstOf, h1], by simp only [denOf, h2]⟩
lemma ends_of_cendsM {c : Lm.ι} {a b : Rg.X} (h : CEnds Lm.st Lm.en c a b) :
    EndsAt (dstOf JRp JRm Fr Lp Lm) (denOf JRp JRm Fr Lp Lm) (.inr c) (Fr.proj a) (Fr.proj b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp only [dstOf, h1], by simp only [denOf, h2]⟩
  · exact Or.inr ⟨by simp only [dstOf, h1], by simp only [denOf, h2]⟩
include hRP hrp hrm in
theorem isHamiltonian_of_links (hV : 2 < Fintype.card V0)
    (hxP : slotV JRm xvM (some aM) = xvP) (hxM : slotV JRp xvP (some aP) = xvM)
    (hplusP : ∀ i < Rg.k - 1, ∃ c, CEnds Lp.st Lp.en c (JRp.p (Rg.row Pm + i + 1))
      (JRp.q (Rg.row Pm + i)))
    (hminusM : ∀ i < Rg.k - 1, ∃ c, CEnds Lm.st Lm.en c (JRm.p (Rg.row Pm + i + 1))
      (JRm.q (Rg.row Pm + i)))
    (hzeroM : ∃ c, CEnds Lm.st Lm.en c (JRm.p (Rg.row Pm)) (JRm.q (Rg.row Pm)))
    (hstrP : ∀ r, JRp.r₁ ≤ r → r < JRp.r₁ + JRp.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
      ∃ c, CEnds Lp.st Lp.en c (JRp.p r) (JRp.q r))
    (hstrM : ∀ r, JRm.r₁ ≤ r → r < JRm.r₁ + JRm.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
      ∃ c, CEnds Lm.st Lm.en c (JRm.p r) (JRm.q r)) :
    G.IsHamiltonian := by
  have hQ := hRP.1
  have hcast : ∀ i : ℕ, Rg.row Pm + ((i + 1 : ℕ) : ℤ) = Rg.row Pm + i + 1 := fun i => by
    push_cast; ring
  let D : GlueData G :=
    { A := Fr.permA
      hA := Fr.permA_adj
      σ := Sg JRp JRm
      sst := fun s => Fr.proj (pOf JRp JRm s)
      slen := lenOf JRp JRm
      slen_pos := lenOf_pos JRp JRm
      edge_inj := edge_inj Fr hRP JRp JRm
      π := Lp.ι ⊕ Lm.ι
      dp := dpOf JRp JRm Fr Lp Lm
      dst := dstOf JRp JRm Fr Lp Lm
      den := denOf JRp JRm Fr Lp Lm
      hdp := hdpG JRp JRm Fr hRP hrp hrm Lp Lm
      hint := hintG JRp JRm Fr Lp Lm
      hexcl := fun c c' v h => hexclG JRp JRm Fr hRP Lp Lm c c' v h
      hcov := hcovG JRp JRm Fr Lp Lm
      hcount := hcount_of_bij Fr.permA _ _ _ _ (fun c => (hdpG JRp JRm Fr hRP hrp hrm Lp Lm c).2.2.2.2)
        (fB JRp JRm Fr Lp Lm) (fB_bij JRp JRm Fr Lp Lm) (hcompG JRp JRm Fr Lp Lm hxP hxM)
      m := Rg.k - 1
      Dp := DpOf JRp JRm
      Dm := DmOf JRp JRm
      hDne := fun _ _ => Sum.inl_ne_inr
      horb := horbG JRp JRm Fr hRP hrp hrm
      hsep := hsepG JRp JRm Fr hRP hrp hrm
      hall := hallG JRp JRm Fr hRP hrp
      hplus := fun i hi => by
        obtain ⟨c, hc⟩ := hplusP i hi
        refine ⟨.inl c, ?_⟩
        show EndsAt _ _ _ (Fr.proj (pOf JRp JRm (DpOf JRp JRm (i + 1))))
          ((Fr.permA ^ lenOf JRp JRm (DpOf JRp JRm i)) (Fr.proj (pOf JRp JRm (DpOf JRp JRm i))))
        rw [send_proj, pOf_Dp JRp JRm hRP hrp (by omega), qOf_Dp JRp JRm hRP hrp (by omega), hcast]
        exact ends_of_cends JRp JRm Fr Lp Lm hc
      hminus := fun i hi => by
        obtain ⟨c, hc⟩ := hminusM i hi
        refine ⟨.inr c, ?_⟩
        show EndsAt _ _ _ (Fr.proj (pOf JRp JRm (DmOf JRp JRm (i + 1))))
          ((Fr.permA ^ lenOf JRp JRm (DmOf JRp JRm i)) (Fr.proj (pOf JRp JRm (DmOf JRp JRm i))))
        rw [send_proj, pOf_Dm JRp JRm hRP hrm (by omega), qOf_Dm JRp JRm hRP hrm (by omega), hcast]
        exact ends_of_cendsM JRp JRm Fr Lp Lm hc
      hzero := by
        obtain ⟨c, hc⟩ := hzeroM
        refine ⟨.inr c, ?_⟩
        show EndsAt _ _ _ (Fr.proj (pOf JRp JRm (DmOf JRp JRm 0)))
          ((Fr.permA ^ lenOf JRp JRm (DmOf JRp JRm 0)) (Fr.proj (pOf JRp JRm (DmOf JRp JRm 0))))
        rw [send_proj, pOf_Dm JRp JRm hRP hrm (by omega), qOf_Dm JRp JRm hRP hrm (by omega)]
        simpa using ends_of_cendsM JRp JRm Fr Lp Lm hc
      hextra := fun s hs => by
        show ∃ c, EndsAt _ _ c (Fr.proj (pOf JRp JRm s))
          ((Fr.permA ^ lenOf JRp JRm s) (Fr.proj (pOf JRp JRm s)))
        rw [send_proj]
        rcases s with x | x
        · have hf := JRp.row_fin x
          have hout : JRp.r₁ + (x : ℕ) < Rg.row Pm ∨ Rg.row Qm < JRp.r₁ + (x : ℕ) := by
            by_contra hin
            push_neg at hin
            have hi : (JRp.r₁ + (x : ℕ) - Rg.row Pm).toNat ≤ Rg.k - 1 := by omega
            apply (hs _ hi).1
            show Sum.inl x = Sum.inl (idxOf JRp (Rg.row Pm + _))
            rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, idxOf_self]
          obtain ⟨c, hc⟩ := hstrP _ hf.1 hf.2 hout
          exact ⟨.inl c, ends_of_cends JRp JRm Fr Lp Lm hc⟩
        · have hf := JRm.row_fin x
          have hout : JRm.r₁ + (x : ℕ) < Rg.row Pm ∨ Rg.row Qm < JRm.r₁ + (x : ℕ) := by
            by_contra hin
            push_neg at hin
            have hi : (JRm.r₁ + (x : ℕ) - Rg.row Pm).toNat ≤ Rg.k - 1 := by omega
            apply (hs _ hi).2
            show Sum.inr x = Sum.inr (idxOf JRm (Rg.row Pm + _))
            rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, idxOf_self]
          obtain ⟨c, hc⟩ := hstrM _ hf.1 hf.2 hout
          exact ⟨.inr c, ends_of_cendsM JRp JRm Fr Lp Lm hc⟩ }
  exact D.isHamiltonian hV
end Glue
end GlueCover
end GNW.Five
end

-- === MOD 256: GNW.TorusFiveDiscWLinks ===
section
open Classical
namespace GNW.Five
open GNW GlueCover
universe u
variable {Rg : RowGraph.{u}} {V0 : Type*} [Fintype V0] [DecidableEq V0] {G : SimpleGraph V0}
namespace RowGraph.JDisc
variable {Fr : CoverFrame Rg G} {gs ge : Rg.X} {JR : Rg.JRows gs ge} (JD : JDisc Fr JR)
variable {j : Fin JD.Sh.nT} {p : ℕ} (hp : JD.D.SplitOK j p) {Q : Pairing (JD.Sh.nT + 1)}
  (L : (JD.D.splitEnd j p hp).Linkage Q)
public abbrev WI (Q : Pairing (JD.Sh.nT + 1)) : Type := {i : Fin (JD.Sh.nT + 1) // i < Q.π i}
public noncomputable def mkLinks {xv : Rg.X} {a : Fin JR.h × Bool}
    (hQ : Q.π (Fin.castSucc j) ≠ j.succ)
    (hcov : ∀ v ∈ JD.D.Γ.verts, v ∈ L.S.image (JD.D.splitProj j))
    (sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool))
    (hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR xv (sl i))
    (hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)))
    (hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i')
    (hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some a)
    (hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val)) :
    DLinks Fr JR a xv where
  ι := WI JD Q
  path c := (L.path c.1).map (JD.D.splitProj j)
  st c := JD.D.t (PDisc.splitIdx j c.1)
  en c := JD.D.t (PDisc.splitIdx j (Q.π c.1))
  chain c := by
    set l := (L.path c.1).map (JD.D.splitProj j) with hl
    have hP := (JD.wp_isPathFT hp L hQ c.1).1
    have hR := JD.wp_mem_R hp L hQ c.1
    rw [List.isChain_iff_getElem]
    intro k hk
    have hc := (List.isChain_iff_getElem.1 hP.2.1) k hk
    have ha := hR (l[k]'(by omega)) (List.getElem_mem _)
    have hb := hR (l[k + 1]'hk) (List.getElem_mem _)
    exact (JD.adj _ _ ha hb).1 hc
  nodup c := (JD.wp_isPathFT hp L hQ c.1).1.2.2.1
  head c := (JD.wp_isPathFT hp L hQ c.1).2.1
  last c := (JD.wp_isPathFT hp L hQ c.1).2.2
  seg c u hu := by
    by_cases he : u = JD.D.t (PDisc.splitIdx j c.1) ∨ u = JD.D.t (PDisc.splitIdx j (Q.π c.1))
    · rcases he with rfl | rfl
      · exact hseg _ (ne_of_gt c.2)
      · exact hseg _ (by rw [Q.invol]; exact ne_of_lt c.2)
    · push_neg at he
      have := JD.wp_inner hp L hQ c.1 u hu he.1 he.2
      exact ⟨this.1, this.2.1, this.2.2.1.le, this.2.2.2.le⟩
  inner c u hu h1 h2 := JD.wp_inner hp L hQ c.1 u hu h1 h2
  disj c c' u hcc hu hu' := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
    obtain ⟨y', hy', hyy⟩ := List.mem_map.1 hu'
    have hc1 : c'.1 ≠ c.1 := fun e => hcc (Subtype.ext e.symm)
    have hc2 : c'.1 ≠ Q.π c.1 := by
      intro e
      have h1 := c.2
      have h2 := c'.2
      rw [e, Q.invol] at h2
      exact lt_asymm h1 h2
    have hd := L.disj c.1 c'.1 hc1 hc2
    have hne : y ≠ y' := fun e => hd hy (e ▸ hy')
    have hyt : JD.D.splitProj j y = JD.D.t j := by
      by_contra hn
      have e1 : y = some (JD.D.splitProj j y) := PDisc.splitProj_eq_some rfl hn
      have hn' : JD.D.splitProj j y' ≠ JD.D.t j := by rw [hyy]; exact hn
      have e2 : y' = some (JD.D.splitProj j y') := PDisc.splitProj_eq_some rfl hn'
      exact hne (by rw [e1, e2, hyy])
    have hyterm : ∃ k, (JD.D.splitEnd j p hp).t k = y := by
      rcases PDisc.splitProj_eq_t_iff.1 hyt with rfl | rfl
      · exact ⟨j.succ, by rw [PDisc.splitEnd_t, PDisc.splitT_succ]⟩
      · exact ⟨Fin.castSucc j, by rw [PDisc.splitEnd_t, PDisc.splitT_castSucc]⟩
    obtain ⟨k, rfl⟩ := hyterm
    rcases wp_term_mem L c.1 k hy with rfl | rfl
    · left; show _ = _; rw [PDisc.splitEnd_t, PDisc.splitT_proj]
    · right; show _ = _; rw [PDisc.splitEnd_t, PDisc.splitT_proj]
  cover u hu := by
    obtain ⟨i, hi⟩ := JD.wp_cover_inner hp L hcov hu
    have hnf : Q.π i ≠ i := by
      intro hfix
      have hP := L.isPath i
      rw [hfix] at hP
      have hs := wl_single hP.1.2.2.1 hP.2.1 hP.2.2
      rw [hs] at hi
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hi
      rw [PDisc.splitEnd_t, PDisc.splitT_proj] at hi
      exact JD.wl_inner_not_term hu _ hi.symm
    rcases lt_or_gt_of_ne hnf with h | h
    · refine ⟨⟨Q.π i, ?_⟩, ?_⟩
      · rw [Q.invol]; exact h
      · show u ∈ (L.path (Q.π i)).map _
        rw [L.symm, List.map_reverse, List.mem_reverse]; exact hi
    · exact ⟨⟨i, h⟩, hi⟩
  slot cb := if cb.2 then sl (Q.π cb.1.1) else sl cb.1.1
  slot_vert cb := by
    rcases cb with ⟨c, b⟩
    cases b
    · exact hsv _ (ne_of_gt c.2)
    · exact hsv _ (by rw [Q.invol]; exact ne_of_lt c.2)
  slot_inj := by
    rintro ⟨c, b⟩ ⟨c', b'⟩ h
    have hc := c.2
    have hc' := c'.2
    have nf1 : Q.π c.1 ≠ c.1 := ne_of_gt hc
    have nf2 : Q.π c'.1 ≠ c'.1 := ne_of_gt hc'
    have nf3 : Q.π (Q.π c.1) ≠ Q.π c.1 := by rw [Q.invol]; exact ne_of_lt hc
    have nf4 : Q.π (Q.π c'.1) ≠ Q.π c'.1 := by rw [Q.invol]; exact ne_of_lt hc'
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h
    · rw [Subtype.ext (hinj _ _ nf1 nf2 h)]
    · have e := hinj _ _ nf1 nf4 h
      rw [e, Q.invol] at hc
      exact absurd (lt_trans hc hc') (lt_irrefl _)
    · have e := hinj _ _ nf3 nf2 h
      rw [← e, Q.invol] at hc'
      exact absurd (lt_trans hc hc') (lt_irrefl _)
    · have e := hinj _ _ nf3 nf4 h
      have e' : c.1 = c'.1 := by rw [← Q.invol c.1, e, Q.invol]
      rw [Subtype.ext e']
  slot_range o := by
    constructor
    · rintro ⟨⟨c, b⟩, h⟩
      refine (hrange o).1 ?_
      cases b
      · exact ⟨c.1, ne_of_gt c.2, h⟩
      · exact ⟨Q.π c.1, by rw [Q.invol]; exact ne_of_lt c.2, h⟩
    · intro ho
      obtain ⟨i, hnf, hio⟩ := (hrange o).2 ho
      rcases lt_or_gt_of_ne hnf with h | h
      · refine ⟨(⟨Q.π i, by rw [Q.invol]; exact h⟩, true), ?_⟩
        show sl (Q.π (Q.π i)) = o
        rw [Q.invol]; exact hio
      · exact ⟨(⟨i, h⟩, false), hio⟩
  ends c := hends c.1 c.2
omit [Fintype V0] [DecidableEq V0] in
lemma wl_t_p {k : Fin JD.Sh.nT} {d : ℕ} (hd : d < JD.Sh.h) (hk : k.val = JD.Sh.bN + d) :
    JD.D.t k = JR.p (JR.r₁ + d) := by
  have e : k = ⟨JD.Sh.bN + d, by have := JD.Sh.wc_nT; have := JD.Sh.tN_le; omega⟩ := Fin.ext hk
  rw [e]; exact JD.wc_t_p hd
omit [Fintype V0] [DecidableEq V0] in
lemma wl_t_q {k : Fin JD.Sh.nT} {d : ℕ} (hd : d < JD.Sh.h) (hk : k.val = JD.Sh.nT - 1 - d) :
    JD.D.t k = JR.q (JR.r₁ + d) := by
  have e : k = ⟨JD.Sh.nT - 1 - d, by have := JD.Sh.hh; have := JD.Sh.wc_nT; omega⟩ := Fin.ext hk
  rw [e]; exact JD.wc_t_q hd
end RowGraph.JDisc
namespace RowGraph.JDisc
variable {Fr : CoverFrame Rg G}
theorem dlinks_plus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows (Rg.next Pm) (Rg.next Qm)} (JD : JDisc Fr JR)
    (hp0 : JR.p (Rg.row Pm) = Rg.next Pm) (hpt : JR.p (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (aP : Fin JR.h) (Lp : DLinks Fr JR (aP, false) (Rg.next Qm)),
      JR.r₁ + (aP : ℤ) = Rg.row Pm ∧
      (∀ i < Rg.k - 1, ∃ c, CEnds Lp.st Lp.en c (JR.p (Rg.row Pm + i + 1))
        (JR.q (Rg.row Pm + i))) ∧
      (∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
        ∃ c, CEnds Lp.st Lp.en c (JR.p r) (JR.q r)) := by
  obtain ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L, -, hπ, hfix, hcov⟩ :=
    JD.witness_plus hRP hG hp0 hpt hr1 hr2
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : 2 ≤ Rg.k := Rg.hk2
  have hbak : b - a = Rg.k - 1 := by omega
  have hh := JD.h_eq
  have hnT := JD.Sh.wc_nT
  have hbN := JD.Sh.bN_le
  have htN := JD.Sh.tN_le
  set bN := JD.Sh.bN with hbNdef
  set tN := JD.Sh.tN with htNdef
  set H := JD.Sh.h with hHdef
  set j : Fin JD.Sh.nT := ⟨bN + b, by omega⟩ with hjdef
  set σ : ℕ → ℕ := fun k => if k < a then bN + k else bN + k + 1 with hσdef
  set τ : ℕ → ℕ := fun m => bN + H + tN + 1 + m with hτdef
  have hσN : ∀ k, k < H → σ k < JD.Sh.nT + 1 := fun k hk => by
    simp only [hσdef]; split_ifs <;> omega
  have hτN : ∀ m, m < H → τ m < JD.Sh.nT + 1 := fun m hm => by simp only [hτdef]; omega
  have hπσ : ∀ k (hk : k < H), (Q.π ⟨σ k, hσN k hk⟩).val = τ (H - 1 - k) := by
    intro k hk
    have := hπ k hk
    simp only [hσdef, hτdef] at this ⊢
    exact this
  have hπτ : ∀ m (hm : m < H), (Q.π ⟨τ m, hτN m hm⟩).val = σ (H - 1 - m) := by
    intro m hm
    have e := hπσ (H - 1 - m) (by omega)
    rw [show H - 1 - (H - 1 - m) = m by omega] at e
    have e2 : Q.π ⟨σ (H - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2, Q.invol]
  have hidx : ∀ i : Fin (JD.Sh.nT + 1), (PDisc.splitIdx j i).val =
      if i.val ≤ bN + b then i.val else i.val - 1 := fun i => FiveW.wm_idx j i
  have hst_src : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (if k < a then k else if k < b then k + 1 else k : ℕ)) := by
    intro k hk
    have hi := hidx ⟨σ k, hσN k hk⟩
    simp only [hσdef] at hi
    by_cases h1 : k < a
    · rw [if_pos h1]
      exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_pos h1]; split_ifs <;> omega)
    · rw [if_neg h1]
      by_cases h2 : k < b
      · rw [if_pos h2]
        exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_neg h1]; split_ifs <;> omega)
      · rw [if_neg h2]
        exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef, if_neg h1]; split_ifs <;> omega)
  have hst_snk : ∀ m (hm : m < H), JD.D.t (PDisc.splitIdx j ⟨τ m, hτN m hm⟩) =
      JR.q (JR.r₁ + (H - 1 - m : ℕ)) := by
    intro m hm
    have hi := hidx ⟨τ m, hτN m hm⟩
    exact JD.wl_t_q (by omega) (by rw [hi]; simp only [hτdef]; split_ifs <;> omega)
  set ρ : ℕ → ℕ := fun k => if k < a then k else if k < b then k + 1 else k with hρdef
  have hρH : ∀ k, k < H → ρ k < JR.h := fun k hk => by simp only [hρdef]; split_ifs <;> omega
  have hst_src' : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (ρ k : ℕ)) := fun k hk => hst_src k hk
  have hσlt : ∀ k m, k < H → m < H → σ k < τ m := fun k m hk hm => by
    simp only [hσdef, hτdef]; split_ifs <;> omega
  have hnfσ : ∀ k (hk : k < H), Q.π ⟨σ k, hσN k hk⟩ ≠ ⟨σ k, hσN k hk⟩ := by
    intro k hk e
    have h1 := hπσ k hk
    rw [e] at h1
    simp only at h1
    have := hσlt k (H - 1 - k) hk (by omega)
    omega
  have hnfτ : ∀ m (hm : m < H), Q.π ⟨τ m, hτN m hm⟩ ≠ ⟨τ m, hτN m hm⟩ := by
    intro m hm e
    have h1 := hπτ m hm
    rw [e] at h1
    simp only at h1
    have := hσlt (H - 1 - m) m (by omega) hm
    omega
  have hregion : ∀ i : Fin (JD.Sh.nT + 1), Q.π i ≠ i →
      (∃ k, ∃ hk : k < H, i = ⟨σ k, hσN k hk⟩) ∨ (∃ m, ∃ hm : m < H, i = ⟨τ m, hτN m hm⟩) := by
    intro i hnf
    have hiN := i.isLt
    have hnot : ¬ (i.val < bN ∨ i.val = bN + a ∨
        (bN + H + 1 ≤ i.val ∧ i.val < bN + H + 1 + tN)) := fun h => hnf (hfix i h)
    by_cases hlo : i.val ≤ bN + H
    · left
      refine ⟨if i.val < bN + a then i.val - bN else i.val - bN - 1, ?_, Fin.ext ?_⟩
      · split_ifs <;> omega
      · simp only [hσdef]; split_ifs <;> omega
    · right
      refine ⟨i.val - (bN + H + tN + 1), by omega, Fin.ext ?_⟩
      simp only [hτdef]; omega
  have hJh : 0 < JR.h := by have := JR.hh; omega
  let fh : ℕ → Fin JR.h := fun d => ⟨d % JR.h, Nat.mod_lt _ hJh⟩
  have hfh : ∀ d, d < JR.h → (fh d).val = d := fun d hd => Nat.mod_eq_of_lt hd
  let slN : ℕ → Option (ℕ × Bool) := fun i =>
    if bN ≤ i ∧ i ≤ bN + b then some (i - bN, false)
    else if i = bN + b + 1 then none
    else if bN + b + 2 ≤ i ∧ i ≤ bN + H then some (i - bN - 1, false)
    else if bN + H + tN + 1 ≤ i then some (JD.Sh.nT - i, true)
    else none
  let sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool) := fun i =>
    (slN i.val).map fun x => (fh x.1, x.2)
  have hslNσ : ∀ k, k < H → slN (σ k) = if k = b then none else some (ρ k, false) := by
    intro k hk
    simp only [slN, hσdef, hρdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslNτ : ∀ m, m < H → slN (τ m) = some (H - 1 - m, true) := by
    intro m hm
    simp only [slN, hτdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslσ : ∀ k (hk : k < H), sl ⟨σ k, hσN k hk⟩ =
      if k = b then none else some (fh (ρ k), false) := by
    intro k hk
    show (slN (σ k)).map _ = _
    rw [hslNσ k hk]
    split_ifs <;> rfl
  have hslτ : ∀ m (hm : m < H), sl ⟨τ m, hτN m hm⟩ = some (fh (H - 1 - m), true) := by
    intro m hm
    show (slN (τ m)).map _ = _
    rw [hslNτ m hm]; rfl
  have hQ : Q.π (Fin.castSucc j) ≠ j.succ := by
    have e : Fin.castSucc j = ⟨σ (b - 1), hσN _ (by omega)⟩ := Fin.ext (by
      simp only [hσdef, Fin.coe_castSucc, hjdef]; split_ifs <;> omega)
    intro h'
    have := congrArg Fin.val h'
    rw [e, hπσ _ (by omega)] at this
    simp only [hτdef, Fin.val_succ, hjdef] at this
    omega
  have hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR (Rg.next Qm) (sl i) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src' k hk, hslσ k hk]
      split_ifs with hkb
      · show _ = Rg.next Qm
        rw [show JR.r₁ + ((ρ k : ℕ) : ℤ) = Rg.row Qm by simp only [hρdef]; split_ifs <;> omega]
        exact hpt
      · show _ = JR.p (JR.r₁ + ((fh (ρ k)).val : ℤ))
        rw [hfh _ (hρH k hk)]
    · rw [hst_snk m hm, hslτ m hm]
      show _ = JR.q (JR.r₁ + ((fh (H - 1 - m)).val : ℤ))
      rw [hfh _ (by omega)]
  have hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src' k hk]
      have := hρH k hk
      exact JR.seg_p (by omega) (by omega)
    · rw [hst_snk m hm]
      exact JR.seg_q (by omega) (by omega)
  have hρinj : ∀ k k', k < H → k' < H → k ≠ b → k' ≠ b → ρ k = ρ k' → k = k' := by
    intro k k' hk hk' hkb hkb' e
    simp only [hρdef] at e
    split_ifs at e <;> omega
  have hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i' := by
    intro i i' hnf hnf' e
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩ <;>
      rcases hregion i' hnf' with ⟨k', hk', rfl⟩ | ⟨m', hm', rfl⟩
    · rw [hslσ k hk, hslσ k' hk'] at e
      have hkk : k = k' := by
        by_cases h1 : k = b <;> by_cases h2 : k' = b
        · rw [h1, h2]
        · rw [if_pos h1, if_neg h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_pos h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_neg h2] at e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH k hk), hfh _ (hρH k' hk')] at e'
          exact hρinj k k' hk hk' h1 h2 e'
      subst hkk; rfl
    · rw [hslσ k hk, hslτ m' hm'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslσ k' hk'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslτ m' hm'] at e
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
      have e' := congrArg Fin.val e
      rw [hfh _ (by omega), hfh _ (by omega)] at e'
      have : m = m' := by omega
      subst this; rfl
  have haH : a < JR.h := by omega
  have hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some (⟨a, haH⟩, false) := by
    intro o
    constructor
    · rintro ⟨i, hnf, rfl⟩
      rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
      · rw [hslσ k hk]
        split_ifs with hkb
        · simp
        · intro e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH k hk)] at e'
          simp only [hρdef] at e'
          split_ifs at e' <;> omega
      · rw [hslτ m hm]; simp
    · intro ho
      rcases o with _ | ⟨⟨d, hd⟩, bb⟩
      · exact ⟨_, hnfσ b (by omega), by rw [hslσ b (by omega), if_pos rfl]⟩
      · cases bb
        · have hda : d ≠ a := fun e => ho (by subst e; rfl)
          set k := if d < a then d else if d ≤ b then d - 1 else d with hkdef
          have hk : k < H := by simp only [hkdef]; split_ifs <;> omega
          refine ⟨_, hnfσ k hk, ?_⟩
          rw [hslσ k hk]
          have hkb : k ≠ b := by simp only [hkdef]; split_ifs <;> omega
          rw [if_neg hkb]
          congr 2
          apply Fin.ext
          rw [hfh _ (hρH k hk)]
          simp only [hρdef, hkdef]
          split_ifs <;> omega
        · refine ⟨_, hnfτ (H - 1 - d) (by omega), ?_⟩
          rw [hslτ _ (by omega)]
          congr 2
          apply Fin.ext
          rw [hfh _ (by omega)]
          simp only
          omega
  have hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val) := by
    intro i hlt
    rcases hregion i (ne_of_gt hlt) with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · refine ⟨⟨ρ k, hρH k hk⟩, ⟨k, by omega⟩, Or.inl ⟨hst_src' k hk, ?_⟩, ?_⟩
      · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
        have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
        rw [e, hst_snk _ (by omega)]
        congr 2
        push_cast
        omega
      · simp only [Fin.mk.injEq, hρdef]
        split_ifs <;> omega
    · exfalso
      have := congrArg Fin.val (show Q.π ⟨τ m, hτN m hm⟩ = Q.π ⟨τ m, hτN m hm⟩ from rfl)
      have h1 := hπτ m hm
      have h2 := hσlt (H - 1 - m) m (by omega) hm
      simp only [Fin.lt_def] at hlt
      omega
  set Lp := JD.mkLinks hp L hQ hcov sl hsv hseg hinj hrange hends with hLp
  refine ⟨⟨a, haH⟩, Lp, by simp only; omega, fun i hi => ?_, fun r hr1' hr2' hro => ?_⟩
  · have hk : a + i < H := by omega
    refine ⟨⟨⟨σ (a + i), hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ (a + i), hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ (a + i), hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · show JD.D.t (PDisc.splitIdx j ⟨σ (a + i), hσN _ hk⟩) = _
      rw [hst_src' _ hk]
      congr 1
      simp only [hρdef]
      split_ifs <;> push_cast <;> omega
    · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ (a + i), hσN _ hk⟩)) = _
      have e : Q.π ⟨σ (a + i), hσN _ hk⟩ = ⟨τ (H - 1 - (a + i)), hτN _ (by omega)⟩ :=
        Fin.ext (hπσ _ hk)
      rw [e, hst_snk _ (by omega)]
      congr 1
      push_cast
      omega
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = r - JR.r₁ := ⟨(r - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hdk : d < H := by omega
    have hdab : d < a ∨ b < d := by omega
    refine ⟨⟨⟨σ d, hσN _ hdk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ d, hσN _ hdk⟩ : Fin _).val < (Q.π ⟨σ d, hσN _ hdk⟩).val
      rw [hπσ _ hdk]; exact hσlt _ _ hdk (by omega)
    · show JD.D.t (PDisc.splitIdx j ⟨σ d, hσN _ hdk⟩) = _
      rw [hst_src' _ hdk]
      congr 1
      simp only [hρdef]
      split_ifs <;> omega
    · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ d, hσN _ hdk⟩)) = _
      have e : Q.π ⟨σ d, hσN _ hdk⟩ = ⟨τ (H - 1 - d), hτN _ (by omega)⟩ := Fin.ext (hπσ _ hdk)
      rw [e, hst_snk _ (by omega)]
      congr 1
      push_cast
      omega
theorem dlinks_minus {Pm Qm : Rg.X} (hRP : Rg.RewiringPoints Pm Qm) (hG : G.IsKVertexConnected 4)
    {JR : Rg.JRows Pm Qm} (JD : JDisc Fr JR)
    (hq0 : JR.q (Rg.row Pm) = Rg.next Pm) (hqt : JR.q (Rg.row Qm) = Rg.next Qm)
    (hr1 : JR.r₁ ≤ Rg.row Pm) (hr2 : Rg.row Qm < JR.r₁ + JR.h) :
    ∃ (bM : Fin JR.h) (Lm : DLinks Fr JR (bM, true) (Rg.next Pm)),
      JR.r₁ + (bM : ℤ) = Rg.row Qm ∧
      (∀ i < Rg.k - 1, ∃ c, CEnds Lm.st Lm.en c (JR.p (Rg.row Pm + i + 1))
        (JR.q (Rg.row Pm + i))) ∧
      (∃ c, CEnds Lm.st Lm.en c (JR.p (Rg.row Pm)) (JR.q (Rg.row Pm))) ∧
      (∀ r, JR.r₁ ≤ r → r < JR.r₁ + JR.h → (r < Rg.row Pm ∨ Rg.row Qm < r) →
        ∃ c, CEnds Lm.st Lm.en c (JR.p r) (JR.q r)) := by
  obtain ⟨a, b, hab, hbh, ha, hb, p, hp, Q, L, -, hπ, hfix, hcov⟩ :=
    JD.witness_minus hRP hG hq0 hqt hr1 hr2
  have hrow : Rg.row Qm = Rg.row Pm + ((Rg.k : ℤ) - 1) := hRP.1
  have hk2 : 2 ≤ Rg.k := Rg.hk2
  have hbak : b - a = Rg.k - 1 := by omega
  have hh := JD.h_eq
  have hnT := JD.Sh.wc_nT
  have hbN := JD.Sh.bN_le
  have htN := JD.Sh.tN_le
  set bN := JD.Sh.bN with hbNdef
  set tN := JD.Sh.tN with htNdef
  set H := JD.Sh.h with hHdef
  set w₀ := bN + H + tN with hw₀
  set j : Fin JD.Sh.nT := ⟨w₀ + (H - 1 - a), by omega⟩ with hjdef
  set σ : ℕ → ℕ := fun k => bN + k with hσdef
  set τ : ℕ → ℕ := fun m => if m < H - 1 - b then w₀ + m else w₀ + m + 1 with hτdef
  have hσN : ∀ k, k < H → σ k < JD.Sh.nT + 1 := fun k hk => by simp only [hσdef]; omega
  have hτN : ∀ m, m < H → τ m < JD.Sh.nT + 1 := fun m hm => by
    simp only [hτdef]; split_ifs <;> omega
  have hπσ : ∀ k (hk : k < H), (Q.π ⟨σ k, hσN k hk⟩).val = τ (H - 1 - k) := by
    intro k hk
    have := hπ k hk
    simp only [hσdef, hτdef] at this ⊢
    exact this
  have hπτ : ∀ m (hm : m < H), (Q.π ⟨τ m, hτN m hm⟩).val = σ (H - 1 - m) := by
    intro m hm
    have e := hπσ (H - 1 - m) (by omega)
    rw [show H - 1 - (H - 1 - m) = m by omega] at e
    have e2 : Q.π ⟨σ (H - 1 - m), hσN _ (by omega)⟩ = ⟨τ m, hτN m hm⟩ := Fin.ext e
    rw [← e2, Q.invol]
  have hidx : ∀ i : Fin (JD.Sh.nT + 1), (PDisc.splitIdx j i).val =
      if i.val ≤ w₀ + (H - 1 - a) then i.val else i.val - 1 := fun i => FiveW.wm_idx j i
  set ρ : ℕ → ℕ := fun m => if m < H - 1 - b then H - 1 - m
    else if m + 1 ≤ H - 1 - a then H - 2 - m else if m = H - 1 - a then a else H - 1 - m
    with hρdef
  have hρH : ∀ m, m < H → ρ m < JR.h := fun m hm => by simp only [hρdef]; split_ifs <;> omega
  have hst_src : ∀ k (hk : k < H), JD.D.t (PDisc.splitIdx j ⟨σ k, hσN k hk⟩) =
      JR.p (JR.r₁ + (k : ℕ)) := by
    intro k hk
    have hi := hidx ⟨σ k, hσN k hk⟩
    exact JD.wl_t_p (by omega) (by rw [hi]; simp only [hσdef]; split_ifs <;> omega)
  have hst_snk : ∀ m (hm : m < H), JD.D.t (PDisc.splitIdx j ⟨τ m, hτN m hm⟩) =
      JR.q (JR.r₁ + (ρ m : ℕ)) := by
    intro m hm
    have hi := hidx ⟨τ m, hτN m hm⟩
    exact JD.wl_t_q (by have := hρH m hm; omega)
      (by rw [hi]; simp only [hτdef, hρdef]; split_ifs <;> omega)
  have hσlt : ∀ k m, k < H → m < H → σ k < τ m := fun k m hk hm => by
    simp only [hσdef, hτdef]; split_ifs <;> omega
  have hnfσ : ∀ k (hk : k < H), Q.π ⟨σ k, hσN k hk⟩ ≠ ⟨σ k, hσN k hk⟩ := by
    intro k hk e
    have h1 := hπσ k hk
    rw [e] at h1
    simp only at h1
    have := hσlt k (H - 1 - k) hk (by omega)
    omega
  have hnfτ : ∀ m (hm : m < H), Q.π ⟨τ m, hτN m hm⟩ ≠ ⟨τ m, hτN m hm⟩ := by
    intro m hm e
    have h1 := hπτ m hm
    rw [e] at h1
    simp only at h1
    have := hσlt (H - 1 - m) m (by omega) hm
    omega
  have hregion : ∀ i : Fin (JD.Sh.nT + 1), Q.π i ≠ i →
      (∃ k, ∃ hk : k < H, i = ⟨σ k, hσN k hk⟩) ∨ (∃ m, ∃ hm : m < H, i = ⟨τ m, hτN m hm⟩) := by
    intro i hnf
    have hiN := i.isLt
    have hnot : ¬ (i.val < bN ∨ (bN + H ≤ i.val ∧ i.val < bN + H + tN) ∨
        i.val = w₀ + (H - 1 - b)) := fun h => hnf (hfix i h)
    by_cases hlo : i.val < bN + H
    · left
      exact ⟨i.val - bN, by omega, Fin.ext (by simp only [hσdef]; omega)⟩
    · right
      refine ⟨if i.val < w₀ + (H - 1 - b) then i.val - w₀ else i.val - w₀ - 1, ?_, Fin.ext ?_⟩
      · split_ifs <;> omega
      · simp only [hτdef]; split_ifs <;> omega
  have hJh : 0 < JR.h := by have := JR.hh; omega
  let fh : ℕ → Fin JR.h := fun d => ⟨d % JR.h, Nat.mod_lt _ hJh⟩
  have hfh : ∀ d, d < JR.h → (fh d).val = d := fun d hd => Nat.mod_eq_of_lt hd
  let slN : ℕ → Option (ℕ × Bool) := fun i =>
    if bN ≤ i ∧ i < bN + H then some (i - bN, false)
    else if w₀ ≤ i ∧ i < w₀ + (H - 1 - b) then some (H - 1 - (i - w₀), true)
    else if w₀ + (H - 1 - b) < i ∧ i ≤ w₀ + (H - 1 - a) then some (H - 1 - (i - w₀), true)
    else if i = w₀ + (H - 1 - a) + 1 then none
    else if w₀ + (H - 1 - a) + 1 < i then some (H - (i - w₀), true)
    else none
  let sl : Fin (JD.Sh.nT + 1) → Option (Fin JR.h × Bool) := fun i =>
    (slN i.val).map fun x => (fh x.1, x.2)
  have hslNσ : ∀ k, k < H → slN (σ k) = some (k, false) := by
    intro k hk
    simp only [slN, hσdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslNτ : ∀ m, m < H → slN (τ m) = if m = H - 1 - a then none else some (ρ m, true) := by
    intro m hm
    simp only [slN, hτdef, hρdef]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have hslσ : ∀ k (hk : k < H), sl ⟨σ k, hσN k hk⟩ = some (fh k, false) := by
    intro k hk
    show (slN (σ k)).map _ = _
    rw [hslNσ k hk]; rfl
  have hslτ : ∀ m (hm : m < H), sl ⟨τ m, hτN m hm⟩ =
      if m = H - 1 - a then none else some (fh (ρ m), true) := by
    intro m hm
    show (slN (τ m)).map _ = _
    rw [hslNτ m hm]
    split_ifs <;> rfl
  have hQ : Q.π (Fin.castSucc j) ≠ j.succ := by
    have e : Fin.castSucc j = ⟨τ (H - 2 - a), hτN _ (by omega)⟩ := Fin.ext (by
      simp only [hτdef, Fin.coe_castSucc, hjdef]; split_ifs <;> omega)
    intro h'
    have := congrArg Fin.val h'
    rw [e, hπτ _ (by omega)] at this
    simp only [hσdef, Fin.val_succ, hjdef] at this
    omega
  have hsv : ∀ i, Q.π i ≠ i → JD.D.t (PDisc.splitIdx j i) = slotV JR (Rg.next Pm) (sl i) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src k hk, hslσ k hk]
      show _ = JR.p (JR.r₁ + ((fh k).val : ℤ))
      rw [hfh _ (by omega)]
    · rw [hst_snk m hm, hslτ m hm]
      split_ifs with hma
      · show _ = Rg.next Pm
        rw [show JR.r₁ + ((ρ m : ℕ) : ℤ) = Rg.row Pm by simp only [hρdef]; split_ifs <;> omega]
        exact hq0
      · show _ = JR.q (JR.r₁ + ((fh (ρ m)).val : ℤ))
        rw [hfh _ (hρH m hm)]
  have hseg : ∀ i, Q.π i ≠ i → JR.Seg (JD.D.t (PDisc.splitIdx j i)) := by
    intro i hnf
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · rw [hst_src k hk]
      exact JR.seg_p (by omega) (by omega)
    · rw [hst_snk m hm]
      have := hρH m hm
      exact JR.seg_q (by omega) (by omega)
  have hρinj : ∀ m m', m < H → m' < H → m ≠ H - 1 - a → m' ≠ H - 1 - a → ρ m = ρ m' →
      m = m' := by
    intro m m' hm hm' h1 h2 e
    simp only [hρdef] at e
    split_ifs at e <;> omega
  have hinj : ∀ i i', Q.π i ≠ i → Q.π i' ≠ i' → sl i = sl i' → i = i' := by
    intro i i' hnf hnf' e
    rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩ <;>
      rcases hregion i' hnf' with ⟨k', hk', rfl⟩ | ⟨m', hm', rfl⟩
    · rw [hslσ k hk, hslσ k' hk'] at e
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
      have e' := congrArg Fin.val e
      rw [hfh _ (by omega), hfh _ (by omega)] at e'
      subst e'; rfl
    · rw [hslσ k hk, hslτ m' hm'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslσ k' hk'] at e
      split_ifs at e <;> simp at e
    · rw [hslτ m hm, hslτ m' hm'] at e
      have hmm : m = m' := by
        by_cases h1 : m = H - 1 - a <;> by_cases h2 : m' = H - 1 - a
        · rw [h1, h2]
        · rw [if_pos h1, if_neg h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_pos h2] at e; exact absurd e (by simp)
        · rw [if_neg h1, if_neg h2] at e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH m hm), hfh _ (hρH m' hm')] at e'
          exact hρinj m m' hm hm' h1 h2 e'
      subst hmm; rfl
  have hbH : b < JR.h := by omega
  have hrange : ∀ o, (∃ i, Q.π i ≠ i ∧ sl i = o) ↔ o ≠ some (⟨b, hbH⟩, true) := by
    intro o
    constructor
    · rintro ⟨i, hnf, rfl⟩
      rcases hregion i hnf with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
      · rw [hslσ k hk]; simp
      · rw [hslτ m hm]
        split_ifs with hma
        · simp
        · intro e
          simp only [Option.some.injEq, Prod.mk.injEq, and_true] at e
          have e' := congrArg Fin.val e
          rw [hfh _ (hρH m hm)] at e'
          simp only [hρdef] at e'
          split_ifs at e' <;> omega
    · intro ho
      rcases o with _ | ⟨⟨d, hd⟩, bb⟩
      · exact ⟨_, hnfτ (H - 1 - a) (by omega), by rw [hslτ _ (by omega), if_pos rfl]⟩
      · cases bb
        · refine ⟨_, hnfσ d (by omega), ?_⟩
          rw [hslσ d (by omega)]
          congr 2
          apply Fin.ext
          rw [hfh _ (by omega)]
        · have hdb : d ≠ b := fun e => ho (by subst e; rfl)
          set m := if b < d then H - 1 - d else if a ≤ d then H - 2 - d else H - 1 - d with hmdef
          have hm : m < H := by simp only [hmdef]; split_ifs <;> omega
          have hma : m ≠ H - 1 - a := by simp only [hmdef]; split_ifs <;> omega
          refine ⟨_, hnfτ m hm, ?_⟩
          rw [hslτ m hm, if_neg hma]
          congr 2
          apply Fin.ext
          rw [hfh _ (hρH m hm)]
          simp only [hρdef, hmdef]
          split_ifs <;> omega
  have hends : ∀ i, i < Q.π i → ∃ r r' : Fin JR.h,
      CEnds (fun i : Fin (JD.Sh.nT + 1) => JD.D.t (PDisc.splitIdx j i))
        (fun i => JD.D.t (PDisc.splitIdx j (Q.π i))) i
        (JR.p (JR.r₁ + r)) (JR.q (JR.r₁ + r')) ∧ (r' = r ∨ r'.val + 1 = r.val) := by
    intro i hlt
    rcases hregion i (ne_of_gt hlt) with ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩
    · refine ⟨⟨k, by omega⟩, ⟨ρ (H - 1 - k), hρH _ (by omega)⟩,
        Or.inl ⟨hst_src k hk, ?_⟩, ?_⟩
      · show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
        have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
        rw [e, hst_snk _ (by omega)]
      · simp only [Fin.mk.injEq, hρdef]
        split_ifs <;> omega
    · exfalso
      have h1 := hπτ m hm
      have h2 := hσlt (H - 1 - m) m (by omega) hm
      simp only [Fin.lt_def] at hlt
      omega
  set Lm := JD.mkLinks hp L hQ hcov sl hsv hseg hinj hrange hends with hLm
  have hpair : ∀ k (hk : k < H), Lm.en ⟨⟨σ k, hσN k hk⟩, by
      show (⟨σ k, hσN k hk⟩ : Fin _).val < (Q.π ⟨σ k, hσN k hk⟩).val
      rw [hπσ k hk]; exact hσlt _ _ hk (by omega)⟩ = JR.q (JR.r₁ + (ρ (H - 1 - k) : ℕ)) := by
    intro k hk
    show JD.D.t (PDisc.splitIdx j (Q.π ⟨σ k, hσN k hk⟩)) = _
    have e : Q.π ⟨σ k, hσN k hk⟩ = ⟨τ (H - 1 - k), hτN _ (by omega)⟩ := Fin.ext (hπσ k hk)
    rw [e, hst_snk _ (by omega)]
  have hpst : ∀ k (hk : k < H) h', Lm.st ⟨⟨σ k, hσN k hk⟩, h'⟩ = JR.p (JR.r₁ + (k : ℕ)) :=
    fun k hk _ => hst_src k hk
  refine ⟨⟨b, hbH⟩, Lm, by simp only; omega, fun i hi => ?_, ?_, fun r hr1' hr2' hro => ?_⟩
  · have hk : a + i + 1 < H := by omega
    refine ⟨⟨⟨σ (a + i + 1), hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ (a + i + 1), hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ (a + i + 1), hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · rw [hpst _ hk]; congr 1; push_cast; omega
    · rw [hpair _ hk]; congr 1; simp only [hρdef]; split_ifs <;> push_cast <;> omega
  · have hk : a < H := by omega
    refine ⟨⟨⟨σ a, hσN _ hk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ a, hσN _ hk⟩ : Fin _).val < (Q.π ⟨σ a, hσN _ hk⟩).val
      rw [hπσ _ hk]; exact hσlt _ _ hk (by omega)
    · rw [hpst _ hk]; congr 1; omega
    · rw [hpair _ hk]; congr 1; simp only [hρdef]; split_ifs <;> omega
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = r - JR.r₁ :=
      ⟨(r - JR.r₁).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hdk : d < H := by omega
    have hdab : d < a ∨ b < d := by omega
    refine ⟨⟨⟨σ d, hσN _ hdk⟩, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
    · show (⟨σ d, hσN _ hdk⟩ : Fin _).val < (Q.π ⟨σ d, hσN _ hdk⟩).val
      rw [hπσ _ hdk]; exact hσlt _ _ hdk (by omega)
    · rw [hpst _ hdk]; congr 1; omega
    · rw [hpair _ hdk]; congr 1; simp only [hρdef]; split_ifs <;> omega
lemma idxOf_of_add_eq {gs ge : Rg.X} {JR : Rg.JRows gs ge} {a : Fin JR.h} {r : ℤ}
    (h : JR.r₁ + (a : ℤ) = r) : GlueCover.idxOf JR r = a := by
  apply Fin.ext
  show (r - JR.r₁).toNat % JR.h = a.val
  rw [show r - JR.r₁ = (a.val : ℤ) by omega, Int.toNat_natCast, Nat.mod_eq_of_lt a.isLt]
end RowGraph.JDisc
end GNW.Five
end

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := GNW.FiveW._milestoneProp_8

def H2 : Prop := GNW.FiveW._milestoneProp_8 → GNW.GrunbaumNashWilliams.{0}

theorem main : H1 → H2 → OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 (@h1)

end OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
