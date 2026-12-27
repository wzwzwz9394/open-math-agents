import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1

-- Credit: @Cameron-Lyons
-- The even-order part of the conjecture of Álvarez, Becher, Mereb, Pajor and
-- Soto (arXiv:2407.17367) for k ≥ 7. DBRows.even proves all positive even
-- orders and allows arbitrary interval lengths. DBRows.four specializes to H4.
-- We use the permutation lemmas and occ_succ of @circular-reference-101 in R2.
--
-- Interleave m pairs of letters. Each pair identifies a position on one of
-- two cycles of permutation rows. The cut score is a sum of m prefix indicators
-- with an occasional unit correction. This correction permits a phase change
-- at any selected slot. The two positions witnessing the correction keep the
-- spread at most m, so telescoping gives discrepancy at most 2m.
--
-- The proof of connectivity and the Euler gluing come first. BuildTrack
-- derives the hypotheses from permutation rows. We give finite certificates
-- for 7 through 25 letters and two uniform path expansions for all larger
-- alphabets. The latter use an alternating path in the even cyclic group,
-- cut at steps that generate the group.

namespace DBRows
variable {A : Type}

/-- A family of permutation rows indexed by their first letters.
    The two distinguished rows are u and v. -/
structure Rows (A : Type) where
  u : A
  v : A
  p : A
  next : A → A
  row : A → List A

def Edge (x y : A) (l : List A) : Prop := ∃ a b, l = a ++ x :: y :: b

def Contact (l r : List A) : Prop :=
  ∃ a b c d t, l = a ++ t :: b ∧ r = c ++ t :: d ∧ a.Perm c

def Offset (p : A) (l r : List A) : Prop :=
  ∃ a b c d t, l = a ++ t :: b ∧ r = c ++ t :: d ∧ p ∉ a ∧ (p::a).Perm c

def Rows.D (R : Rows A) (x : A) := x = R.u ∨ x = R.v

/-- Ordinary contacts and simultaneous advancement generate every change of row. -/
def Sync (R : Rows A) : Prop :=
  ∀ Q : A → A → Prop, Equivalence Q →
    (∀ x y, Q x y → Q (R.next x) (R.next y)) →
    (∀ x y, Contact (R.row x) (R.row y) → Q x y) →
    ∀ x y, Q x y

structure Good [Fintype A] (k : ℕ) (R : Rows A) : Prop where
  card : Fintype.card A = k
  distinct : R.u ≠ R.v
  nextU : R.next R.u = R.v
  nextV : R.next R.v = R.u
  bij : Function.Bijective R.next
  len : ∀ x, (R.row x).length = k
  all : ∀ x y, y ∈ R.row x
  starts : ∀ x, (R.row x).head? = some x
  ends : ∀ x, (R.row x).getLast? = some (R.next x)
  pairs : ∀ x y, x ≠ y → ∃ i, Edge x y (R.row i)
  lastD : ∀ x, R.D x → ∃ w, R.row x = w ++ [R.p,R.next x]
  cross : ∃ x y, R.D x ∧ ¬ R.D y ∧ Contact (R.row x) (R.row y)
  forward : ∃ x y, R.D x ∧ ¬ R.D y ∧ Offset R.p (R.row x) (R.row y)
  together : Sync R

end DBRows

namespace DBRows
open Equiv

variable {A X : Type} {r : ℕ}

def unitAt [DecidableEq A] (p a : A) : ℤ := if p = a then 1 else 0

/-- Data at positions on the cyclic lists of rows. The phase modulus r may
    exceed the alphabet size. The two lists are D and its complement. -/
structure Track (A X : Type) (r : ℕ) where
  T : Perm X
  letter : X → A
  H : X → A → ℤ
  p : A
  D : X → Prop
  phase : X → Fin r
  jump : Fin r
  flag : X → X → Prop

namespace Track
variable [NeZero r] [DecidableEq A] (S : Track A X r)

def Hit (x y : X) : Prop := S.letter x = S.letter y ∧ S.H x = S.H y

def Lifted (x y : X) : Prop :=
  S.letter x = S.letter y ∧ ∀ a, S.H x a + unitAt S.p a = S.H y a

/-- An equivalence relation allowing contacts and simultaneous advancement
    must identify any two positions in the same phase. -/
def Flat : Prop :=
  ∀ Q : X → X → Prop, Equivalence Q →
    (∀ x y, Q x y → Q (S.T x) (S.T y)) →
    (∀ x y, S.Hit x y → Q x y) →
    ∀ x y, S.phase x = S.phase y → Q x y

structure Valid : Prop where
  read_pair : Function.Bijective (fun x => (S.letter x, S.letter (S.T x)))
  step : ∀ x a b, S.H (S.T x) a - S.H (S.T x) b =
    S.H x a - S.H x b + unitAt (S.letter x) a - unitAt (S.letter x) b
  cap : ∀ x a b, S.H x a - S.H x b ≤ 1
  extra : ∀ x y, S.D x → S.D y → S.flag x y → ∀ a b,
    (S.H x a - S.H x b) + (S.H y a - S.H y b) +
      (unitAt S.p a - unitAt S.p b) ≤ 2
  adv : ∀ x, S.phase (S.T x) = S.phase x + 1
  stays : ∀ x, S.D (S.T x) ↔ S.D x
  reverse : ∀ x y, S.flag y (S.T x) ↔ S.flag x y
  any_pair : ∀ a b, ∃ x y, S.D x ∧ S.D y ∧ S.phase x = a ∧ S.phase y = b ∧ S.flag x y
  generate : ∀ a : Fin r, ∃ n : ℕ, n • S.jump = a
  transitive : ∀ x y, S.D x → S.D y → ∃ n : ℕ, (S.T ^ n) x = y
  cross : ∃ x y, S.D x ∧ ¬S.D y ∧ S.Hit x y ∧ S.phase x = S.phase y
  shift : ∃ x y, S.D x ∧ ¬S.D y ∧ S.Lifted x y ∧ S.phase y = S.phase x + S.jump
  flat : S.Flat

end Track
end DBRows

namespace DBRows.Track
open Equiv Function

variable {A X : Type} {r m : ℕ}

abbrev Vec (X : Type) (m : ℕ) := Fin (m+1) → X

variable (S : Track A X r)

/-- Rotate the first position to the end and advance it by a step. -/
def F (m : ℕ) : Perm (Vec X m) where
  toFun v := Fin.lastCases (motive := fun _ => X) (S.T (v 0)) (fun i => v i.succ)
  invFun v := Fin.cases (motive := fun _ => X) (S.T.symm (v (Fin.last m))) (fun i => v i.castSucc)
  left_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem front (v : Vec X m) (i : Fin m) : S.F m v i.castSucc = v i.succ :=
  by simp [F]

theorem back (v : Vec X m) : S.F m v (Fin.last m) = S.T (v 0) :=
  by simp [F]

theorem prior (v : Vec X m) (i : Fin m) : (S.F m).symm v i.succ = v i.castSucc :=
  by simp [F]

theorem prior_zero (v : Vec X m) : (S.F m).symm v 0 = S.T.symm (v (Fin.last m)) :=
  by simp [F]

theorem rotate_first (v : Vec X m) (i : Fin (m+1)) : ((S.F m)^i.val) v 0 = v i := by
  induction i using Fin.induction generalizing v with
  | zero => simp
  | succ j ih =>
    rw [Fin.val_succ, pow_succ, Perm.mul_apply, ← Fin.val_castSucc j, ih, front]

theorem rotate_all (v : Vec X m) : ((S.F m)^(m+1)) v = S.T ∘ v := by
  have wrap (w : Vec X m) : ((S.F m)^(m+1)) w 0 = S.T (w 0) := by
    rw [pow_succ, Perm.mul_apply]
    exact (S.rotate_first (S.F m w) (Fin.last m)).trans (S.back w)
  funext i
  rw [← S.rotate_first (((S.F m)^(m+1)) v) i, ← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply,
    wrap, rotate_first]
  rfl

/-- The correction is constant on initial cycles. Its two witness positions
    provide exactly the slack needed for the bound on the spread. -/
def Mark (v : Vec X m) : Prop :=
  (∀ i, S.D (v i)) ∧ ∃ i j, i < j ∧ S.flag (v i) (v j)

variable [NeZero r] [DecidableEq A] {S : Track A X r}

theorem Valid.mark_F (h : S.Valid) (v : Vec X m) : S.Mark (S.F m v) ↔ S.Mark v := by
  constructor
  · rintro ⟨hd,i,j,lt,fl⟩
    constructor
    · intro t
      refine Fin.cases ?_ (fun a => ?_) t
      · exact (h.stays _).mp (S.back v ▸ hd (Fin.last m))
      · rw [← S.front v a]; exact hd _
    · induction i using Fin.lastCases with
      | last => exact False.elim ((Fin.le_last j).not_gt lt)
      | cast a =>
        rw [front] at fl
        induction j using Fin.lastCases with
        | last =>
          rw [back, h.reverse] at fl
          exact ⟨0, a.succ, Fin.succ_pos _, fl⟩
        | cast b =>
          rw [front] at fl
          exact ⟨a.succ, b.succ, Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp lt), fl⟩
  · rintro ⟨hd,i,j,lt,fl⟩
    constructor
    · intro t
      refine Fin.lastCases ?_ (fun a => ?_) t
      · rw [back, h.stays]; exact hd _
      · rw [front]; exact hd _
    · induction j using Fin.cases with
      | zero => exact False.elim ((Fin.zero_le i).not_gt lt)
      | succ b =>
        induction i using Fin.cases with
        | zero =>
          refine ⟨b.castSucc, Fin.last m, Fin.castSucc_lt_last _, ?_⟩
          rw [front, back, h.reverse]; exact fl
        | succ a =>
          refine ⟨a.castSucc, b.castSucc, Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp lt), ?_⟩
          rw [front, front]; exact fl

open scoped Classical in
noncomputable def bonus (S : Track A X r) (v : Vec X m) (a : A) : ℤ :=
  if S.Mark v then unitAt S.p a else 0

noncomputable def key (S : Track A X r) (v : Vec X m) :
    (Fin m → X) × A × (A → ℤ) :=
  (fun i => v i.castSucc, S.letter (v (Fin.last m)),
    fun a => S.H (v (Fin.last m)) a + S.bonus v a)

noncomputable def Z (S : Track A X r) (v : Vec X m) (a : A) : ℤ :=
  (∑ i, S.H (v i) a) + S.bonus v a

theorem Valid.bonus_F (h : S.Valid) (v : Vec X m) (a : A) :
    S.bonus (S.F m v) a = S.bonus v a := by
  unfold bonus
  rw [propext (h.mark_F v)]

omit [NeZero r] in
theorem Z_key {v w : Vec X m} (he : S.key v = S.key w) (a : A) : S.Z v a = S.Z w a := by
  have h1 := congrArg Prod.fst he
  have h2 := congrFun (congrArg (fun k => k.2.2) he) a
  dsimp [key] at h1 h2
  unfold Z
  rw [Fin.sum_univ_castSucc (fun i => S.H (v i) a), Fin.sum_univ_castSucc (fun i => S.H (w i) a),
    add_assoc, add_assoc, h2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg (fun x => S.H x a) (congrFun h1 i)

theorem Valid.Z_step (h : S.Valid) (v : Vec X m) (a b : A) :
    S.Z (S.F m v) a - S.Z (S.F m v) b =
      S.Z v a - S.Z v b + unitAt (S.letter (v 0)) a - unitAt (S.letter (v 0)) b := by
  have aux (c : A) : S.Z (S.F m v) c + S.H (v 0) c = S.Z v c + S.H (S.T (v 0)) c := by
    unfold Z
    rw [Fin.sum_univ_castSucc (fun i => S.H (S.F m v i) c), Fin.sum_univ_succ (fun i => S.H (v i) c)]
    simp only [front, back, h.bonus_F]
    ac_rfl
  have := h.step (v 0) a b
  have := aux a
  have := aux b
  omega

theorem Valid.Z_bound (h : S.Valid) (v : Vec X m) (a b : A) :
    S.Z v a - S.Z v b ≤ (m:ℤ) + 1 := by
  let d := fun i => S.H (v i) a - S.H (v i) b
  have cap (t : Finset (Fin (m+1))) : (∑ i ∈ t, d i) ≤ (t.card:ℤ) := by
    calc
      _ ≤ ∑ _i ∈ t, (1:ℤ) := Finset.sum_le_sum fun i _ => h.cap (v i) a b
      _ = _ := by simp
  have e : S.Z v a - S.Z v b = ∑ i, d i + (S.bonus v a - S.bonus v b) := by
    unfold Z d
    rw [Finset.sum_sub_distrib]
    abel
  rw [e]
  unfold bonus
  by_cases hv : S.Mark v
  · rw [if_pos hv, if_pos hv]
    obtain ⟨hd,i,j,lt,fl⟩ := hv
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨lt.ne', Finset.mem_univ _⟩
    have hrest := cap ((Finset.univ.erase i).erase j)
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hrest
    have he : d i + d j + (unitAt S.p a - unitAt S.p b) ≤ 2 :=
      h.extra _ _ (hd i) (hd j) fl a b
    rw [← Finset.sum_erase_add _ d (Finset.mem_univ i), ← Finset.sum_erase_add _ d hj]
    have := Fin.val_lt_last (Fin.ne_last_of_lt lt)
    omega
  · rw [if_neg hv, if_neg hv]
    have := cap Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega

end DBRows.Track

namespace DBRows.Track
open Equiv Function
open scoped Fin.CommRing

variable {A X : Type} {r m : ℕ}
variable [NeZero r] [DecidableEq A] {S : Track A X r} {P : Vec X m → Prop}

/-- A property of windows constant on each component of the graph. -/
structure Closed (S : Track A X r) (P : Vec X m → Prop) : Prop where
  turn : ∀ v, P (S.F m v) ↔ P v
  join : ∀ v w, S.key v = S.key w → (P v ↔ P w)

omit [NeZero r] [DecidableEq A] in
theorem all_slots (S : Track A X r) (P : Vec X m → Prop) (f : ∀ v, P (S.F m v) ↔ P v)
    (v : Vec X m) (n : ℕ) : P ((S.T^n) ∘ v) ↔ P v := by
  have pow (v : Vec X m) (i : ℕ) : P (((S.F m)^i) v) ↔ P v := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Perm.mul_apply, f, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.coe_mul, comp_assoc, ← S.rotate_all]
    exact (pow _ _).trans ih

theorem Valid.on_track (h : S.Valid) (x : X) (n : ℕ) :
    (S.D ((S.T^n) x) ↔ S.D x) ∧ S.phase ((S.T^n) x) = S.phase x + (n : Fin r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, h.stays, h.adv, ih.2, Nat.cast_succ, add_assoc]
    exact ⟨ih.1, rfl⟩

/-- Move the selected slot backwards to the last place without changing it.
    Every other slot has the same value on both sides of the switch. -/
theorem Closed.switch (c : S.Closed P) (h : S.Valid)
    (i : Fin (m+1)) (v w : Vec X m) (agree : ∀ j, j ≠ i → v j = w j)
    (letter : S.letter (v i) = S.letter (w i))
    (cost : ∀ a, S.H (v i) a + S.bonus v a = S.H (w i) a + S.bonus w a) : P v ↔ P w := by
  induction i using Fin.reverseInduction generalizing v w with
  | last =>
    apply c.join
    exact Prod.ext (funext fun i => agree _ (Fin.castSucc_lt_last i).ne)
      (Prod.ext letter (funext cost))
  | cast i ih =>
    have prev (u : Vec X m) : P u ↔ P ((S.F m).symm u) := by
      simpa only [Equiv.apply_symm_apply] using c.turn ((S.F m).symm u)
    have bonus_prev (u : Vec X m) (a : A) : S.bonus ((S.F m).symm u) a = S.bonus u a := by
      simpa only [Equiv.apply_symm_apply] using (h.bonus_F ((S.F m).symm u) a).symm
    refine (prev v).trans ((ih _ _ ?_ ?_ ?_).trans (prev w).symm)
    · intro j
      refine Fin.cases ?_ (fun b => ?_) j
      · intro _
        rw [prior_zero, prior_zero, agree _ (Fin.castSucc_lt_last i).ne']
      · intro ne
        rw [prior, prior, agree _ (by simpa using ne)]
    · rw [prior, prior]; exact letter
    · intro a
      rw [prior, prior, bonus_prev, bonus_prev]; exact cost a

omit [NeZero r] [DecidableEq A] in
theorem unmarked {v : Vec X m} {i : Fin (m+1)} (he : ¬S.D (v i)) : ¬S.Mark v :=
  fun hv => he (hv.1 i)

theorem Closed.helper (c : S.Closed P) (h : S.Valid) (i : Fin (m+1))
    (v : Vec X m) (aux : ∃ j, j ≠ i ∧ ¬S.D (v j))
    (x y : X) (eq : S.phase x = S.phase y) : P (update v i x) ↔ P (update v i y) := by
  let Q := fun x y : X => ∀ w : Vec X m, (∃ j, j ≠ i ∧ ¬S.D (w j)) →
    (P (update w i x) ↔ P (update w i y))
  have e : Equivalence Q :=
    ⟨fun _ _ _ => Iff.rfl, fun f w he => (f w he).symm, fun f g w he => (f w he).trans (g w he)⟩
  have adv (a b : X) (hab : Q a b) : Q (S.T a) (S.T b) := by
    rintro w ⟨j,hj,he⟩
    let u := S.T.symm ∘ w
    have ue : ¬S.D (u j) := by
      rw [← h.stays, show S.T (u j) = w j from S.T.apply_symm_apply _]
      exact he
    have spin (x : X) : P (update w i (S.T x)) ↔ P (update u i x) := by
      have t := all_slots S P c.turn (update u i x) 1
      rw [pow_one, comp_update, show S.T ∘ u = w from funext (fun q => S.T.apply_symm_apply (w q))] at t
      exact t
    exact (spin a).trans ((hab u ⟨j,hj,ue⟩).trans (spin b).symm)
  have hit (a b : X) (hab : S.Hit a b) : Q a b := by
    rintro w ⟨j,hj,he⟩
    have off (x : X) : ¬S.Mark (update w i x) :=
      unmarked (i := j) (by rw [update_of_ne hj]; exact he)
    apply c.switch h i
    · intro l hl; rw [update_of_ne hl, update_of_ne hl]
    · rw [update_self, update_self]; exact hab.1
    · intro z
      unfold bonus
      rw [if_neg (off a), if_neg (off b), update_self, update_self, hab.2]
  exact h.flat Q e adv hit x y eq v aux

end DBRows.Track

namespace DBRows.Track
open Equiv Function
open scoped Fin.CommRing

variable {A X : Type} {r m : ℕ}
variable [NeZero r] [DecidableEq A] {S : Track A X r} {P : Vec X m → Prop}

/-- A switch to a position outside D compensates for any lost correction.
    Its phase advance is recorded exactly, even when the modulus is larger
    than the number of letters. -/
theorem Closed.exit_to (c : S.Closed P) (h : S.Valid) (v : Vec X m) (i : Fin (m+1))
    (hd : S.D (v i)) (d e : X) (hd' : S.D d) (he : ¬S.D e)
    (same : S.letter d = S.letter e)
    (cost : ∀ a, S.H d a + S.bonus v a = S.H e a)
    (b : Fin r) (phase : S.phase e = S.phase d + b) :
    ∃ y, ¬S.D y ∧ S.phase y = S.phase (v i) + b ∧ (P v ↔ P (update v i y)) := by
  obtain ⟨t,ht⟩ := h.transitive _ _ hd hd'
  let y := (S.T^t).symm e
  have hy : (S.T^t) y = e := (S.T^t).apply_symm_apply _
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [← (h.on_track y t).1, hy]; exact he
  · have h1 := (h.on_track (v i) t).2
    have h2 := (h.on_track y t).2
    rw [ht] at h1
    rw [hy, phase, h1, add_right_comm] at h2
    exact add_right_cancel h2.symm
  · rw [← all_slots S P c.turn v t, ← all_slots S P c.turn (update v i y) t, comp_update, hy]
    let u := (S.T^t) ∘ v
    have hu : u i = d := ht
    have hm : S.Mark u ↔ S.Mark v := all_slots S S.Mark h.mark_F v t
    have hz : ¬S.Mark (update u i e) :=
      unmarked (i := i) (by rw [update_self]; exact he)
    change P u ↔ P (update u i e)
    apply c.switch h i
    · intro j ne; rw [update_of_ne ne]
    · rw [hu,update_self]; exact same
    · intro a
      rw [hu,update_self]
      unfold bonus
      rw [if_neg hz, add_zero, propext hm]
      exact cost a

theorem Closed.plain_exit (c : S.Closed P) (h : S.Valid) (v : Vec X m) (i : Fin (m+1))
    (hm : ¬S.Mark v) :
    ∃ y, ¬S.D y ∧ S.phase y = S.phase (v i) ∧ (P v ↔ P (update v i y)) := by
  by_cases hd : S.D (v i)
  · obtain ⟨d,e,hd',he,hc,hp⟩ := h.cross
    have cost (a : A) : S.H d a + S.bonus v a = S.H e a := by
      unfold bonus
      rw [if_neg hm,add_zero,hc.2]
    simpa only [add_zero] using c.exit_to h v i hd d e hd' he hc.1 cost 0 (by rw [add_zero,hp])
  · exact ⟨v i,hd,rfl,by rw [update_eq_self]⟩

theorem Closed.paid_exit (c : S.Closed P) (h : S.Valid) (v : Vec X m) (i : Fin (m+1))
    (hm : S.Mark v) :
    ∃ y, ¬S.D y ∧ S.phase y = S.phase (v i) + S.jump ∧ (P v ↔ P (update v i y)) := by
  obtain ⟨d,e,hd',he,hc,hp⟩ := h.shift
  refine c.exit_to h v i (hm.1 i) d e hd' he hc.1 ?_ S.jump hp
  intro a
  unfold bonus
  rw [if_pos hm]
  exact hc.2 a

theorem Valid.outer (h : S.Valid) : ∃ e : Fin r → X, ∀ t, ¬S.D (e t) ∧ S.phase (e t) = t := by
  obtain ⟨_,y,_,hy,_⟩ := h.cross
  refine ⟨fun t => (S.T ^ (t - S.phase y).val) y, fun t => ?_⟩
  dsimp
  rw [(h.on_track _ _).1, (h.on_track _ _).2, Fin.cast_val_eq_self, add_sub_cancel]
  exact ⟨hy,rfl⟩

theorem Valid.marked_lift (h : S.Valid) (hm : 0 < m) (v : Vec (Fin r) m) :
    ∃ w : Vec X m, S.Mark w ∧ S.phase ∘ w = v := by
  have lifts : ∀ t, ∃ y, S.D y ∧ S.phase y = t := by
    intro t
    obtain ⟨y,_,hy,_,hp,_,_⟩ := h.any_pair t t
    exact ⟨y,hy,hp⟩
  choose d hd hp using lifts
  obtain ⟨x,y,hx,hy,px,py,hf⟩ := h.any_pair (v 0) (v (Fin.last m))
  have lt : (0 : Fin (m+1)) < Fin.last m := by simpa [Fin.lt_def] using hm
  let w := update (update (d ∘ v) 0 x) (Fin.last m) y
  have hw : ∀ i, S.D (w i) ∧ S.phase (w i) = v i := by
    intro i
    by_cases hi : i = Fin.last m
    · rw [hi]; simp only [w,update_self]; exact ⟨hy,py⟩
    unfold w
    rw [update_of_ne hi]
    by_cases hj : i = 0
    · rw [hj,update_self]; exact ⟨hx,px⟩
    rw [update_of_ne hj]
    exact ⟨hd _, hp _⟩
  refine ⟨w,⟨fun i => (hw i).1, 0,Fin.last m,lt,?_⟩,funext fun i => (hw i).2⟩
  simp only [w, update_self, update_of_ne lt.ne]
  exact hf

end DBRows.Track

namespace DBRows.Track
open Equiv Function
open scoped Fin.CommRing

variable {A X : Type} {r m : ℕ}
variable [NeZero r] [DecidableEq A] {S : Track A X r} {P : Vec X m → Prop}

theorem Closed.change (c : S.Closed P) (h : S.Valid) (v : Vec X m)
    (i j : Fin (m+1)) (hj : j ≠ i) (he : ¬S.D (v j)) (y : X)
    (eq : S.phase (v i) = S.phase y) : P v ↔ P (update v i y) := by
  simpa only [update_eq_self] using c.helper h i v ⟨j,hj,he⟩ _ _ eq

/-- Fix the first slot as an auxiliary position in the other cycle,
    change all later slots, then use the last to change the first. -/
theorem Closed.normalize (c : S.Closed P) (h : S.Valid) (hm : 0 < m) (w : Vec X m)
    (hw : ∀ i, ¬S.D (w i)) (v : Vec X m) (hv : ¬S.Mark v)
    (eq : S.phase ∘ v = S.phase ∘ w) : P v ↔ P w := by
  have aux (t : Finset (Fin (m+1))) (u : Vec X m) (he : ¬S.D (u 0))
      (ep : S.phase ∘ u = S.phase ∘ w) (same : ∀ i, i ∉ t → i ≠ 0 → u i = w i) :
      P u ↔ P w := by
    induction t using Finset.induction_on generalizing u with
    | empty =>
      have last : Fin.last m ≠ 0 := by simp [hm.ne']
      have hl : ¬S.D (u (Fin.last m)) := by rw [same _ (by simp) last]; exact hw _
      have uq : update u 0 (w 0) = w := by
        funext j
        by_cases hj : j = 0
        · rw [hj,update_self]
        rw [update_of_ne hj,same _ (by simp) hj]
      exact (c.change h u 0 _ last hl (w 0) (congrFun ep 0)).trans (by rw [uq])
    | @insert i t _ ih =>
      by_cases hi : i = 0
      · subst i
        exact ih u he ep (fun a ha ne => same a (by simp [ha, ne]) ne)
      refine (c.change h u i 0 (Ne.symm hi) he (w i) (congrFun ep i)).trans (ih _ ?_ ?_ ?_)
      · rw [update_of_ne (Ne.symm hi)]; exact he
      · rw [comp_update,ep]
        exact update_eq_self i (S.phase ∘ w)
      · intro j hj ne
        by_cases ji : j = i
        · rw [ji,update_self]
        rw [update_of_ne ji,same _ (by simp [ji,hj]) ne]
  obtain ⟨y,hy,py,exit⟩ := c.plain_exit h v 0 hv
  refine exit.trans (aux Finset.univ _ ?_ ?_ (by simp))
  · rw [update_self]; exact hy
  · rw [comp_update, py, show update (S.phase ∘ v) 0 (S.phase (v 0)) = S.phase ∘ v from
      update_eq_self 0 (S.phase ∘ v), eq]

variable {e : Fin r → X}

theorem Closed.canonical (c : S.Closed P) (h : S.Valid) (hm : 0 < m)
    (he : ∀ t, ¬S.D (e t) ∧ S.phase (e t) = t) (v : Vec X m) (hv : ¬S.Mark v) :
    P v ↔ P (e ∘ (S.phase ∘ v)) :=
  c.normalize h hm _ (fun _ => (he _).1) v hv (funext fun _ => (he _).2.symm)

theorem Closed.bridge (c : S.Closed P) (h : S.Valid) (hm : 0 < m)
    (he : ∀ t, ¬S.D (e t) ∧ S.phase (e t) = t) (v : Vec X m) (hv : S.Mark v)
    (i : Fin (m+1)) : P v ↔ P (e ∘ ((S.phase ∘ v) + Pi.single i S.jump)) := by
  obtain ⟨y,hy,py,exit⟩ := c.paid_exit h v i hv
  have hz : ¬S.Mark (update v i y) := unmarked (i := i) (by rw [update_self]; exact hy)
  have ep : S.phase ∘ update v i y = (S.phase ∘ v) + Pi.single i S.jump := by
    rw [comp_update]
    funext j
    by_cases ji : j = i
    · simp [ji,py]
    · simp [ji]
  refine exit.trans ((c.canonical h hm he _ hz).trans ?_)
  rw [ep]

theorem Closed.jumps (c : S.Closed P) (h : S.Valid) (hm : 0 < m)
    (he : ∀ t, ¬S.D (e t) ∧ S.phase (e t) = t)
    (v : Vec (Fin r) m) (i j : Fin (m+1)) :
    P (e ∘ (v + Pi.single i S.jump)) ↔ P (e ∘ (v + Pi.single j S.jump)) := by
  obtain ⟨w,hw,hp⟩ := h.marked_lift hm v
  rw [← hp]
  exact (c.bridge h hm he w hw i).symm.trans (c.bridge h hm he w hw j)

end DBRows.Track

namespace DBRows.Track
open Equiv Function
open scoped Fin.CommRing

variable {A X : Type} {r m : ℕ}
variable [NeZero r] [DecidableEq A] {S : Track A X r} {P : Vec X m → Prop}

omit [DecidableEq A] in
theorem collect_phases (U : Vec (Fin r) m → Prop)
    (move : ∀ (v : Vec (Fin r) m) (i j : Fin (m+1)) (x : Fin r),
      U (v + Pi.single i x) ↔ U (v + Pi.single j x)) (v : Vec (Fin r) m) :
    U v ↔ U (Pi.single 0 (∑ i, v i)) := by
  have aux (t : Finset (Fin (m+1))) (w : Vec (Fin r) m) :
      U (w + ∑ i ∈ t, Pi.single i (v i)) ↔ U (w + Pi.single 0 (∑ i ∈ t, v i)) := by
    induction t using Finset.induction_on generalizing w with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Pi.single_add,
        ← add_assoc, ← add_assoc, add_right_comm]
      refine (move _ i 0 (v i)).trans ?_
      rw [add_right_comm]
      exact ih _
  simpa only [Finset.univ_sum_single, zero_add] using aux Finset.univ 0

variable {e : Fin r → X}

theorem Closed.transfer (c : S.Closed P) (h : S.Valid) (hm : 0 < m)
    (he : ∀ t, ¬S.D (e t) ∧ S.phase (e t) = t)
    (v : Vec (Fin r) m) (i j : Fin (m+1)) (x : Fin r) :
    P (e ∘ (v + Pi.single i x)) ↔ P (e ∘ (v + Pi.single j x)) := by
  obtain ⟨n,rfl⟩ := h.generate x
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Pi.single_add, Pi.single_add, ← add_assoc, ← add_assoc]
    refine (c.jumps h hm he _ i j).trans ?_
    rw [add_right_comm v _ (Pi.single j S.jump), add_right_comm v _ (Pi.single j S.jump)]
    exact ih _

theorem Closed.increment (c : S.Closed P) (h : S.Valid) (hm : 0 < m)
    (he : ∀ t, ¬S.D (e t) ∧ S.phase (e t) = t) (x : Fin r) :
    P (e ∘ (Pi.single 0 x : Vec (Fin r) m)) ↔
    P (e ∘ (Pi.single (Fin.last m) (x+1) : Vec (Fin r) m)) := by
  let v := e ∘ (Pi.single 0 x : Vec (Fin r) m)
  have hv : ¬S.Mark v := unmarked (i := 0) (he _).1
  have hz : ¬S.Mark (S.F m v) := by rw [h.mark_F]; exact hv
  have ep : S.phase ∘ (S.F m v) = Pi.single (Fin.last m) (x+1) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [comp_apply,back,h.adv]
      simp [v,(he _).2]
    · rw [comp_apply,front]
      simp [v,(he _).2,(Fin.castSucc_lt_last j).ne]
  refine (c.turn v).symm.trans ((c.canonical h hm he _ hz).trans ?_)
  rw [ep]

theorem Closed.equal_outer (c : S.Closed P) (h : S.Valid) (hm : 0 < m)
    (he : ∀ t, ¬S.D (e t) ∧ S.phase (e t) = t) (v : Vec (Fin r) m) :
    P (e ∘ v) ↔ P (e ∘ (0 : Vec (Fin r) m)) := by
  refine (collect_phases (fun u => P (e ∘ u)) (c.transfer h hm he) v).trans ?_
  have aux (n : ℕ) : P (e ∘ (Pi.single 0 (n : Fin r) : Vec (Fin r) m)) ↔
      P (e ∘ (0 : Vec (Fin r) m)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      refine Iff.trans ?_ ((c.increment h hm he n).symm.trans ih)
      simpa only [zero_add] using c.transfer h hm he 0 0 (Fin.last m) ((n : Fin r)+1)
  simpa only [Fin.cast_val_eq_self] using aux (∑ i, v i).val

/-- Rotation and equality of source keys generate the indiscrete relation. -/
theorem Closed.constant (c : S.Closed P) (h : S.Valid) (hm : 0 < m)
    (v w : Vec X m) : P v ↔ P w := by
  obtain ⟨e,he⟩ := h.outer
  have aux (u : Vec X m) : P u ↔ P (e ∘ (0 : Vec (Fin r) m)) := by
    by_cases hu : S.Mark u
    · exact (c.bridge h hm he u hu 0).trans (c.equal_outer h hm he _)
    · exact (c.canonical h hm he u hu).trans (c.equal_outer h hm he _)
  exact (aux v).trans (aux w).symm

/-- For one slot no transfer between coordinates is needed. Ordinary
    contacts identify all positions of equal phase. -/
theorem Closed.one {U : Vec X 0 → Prop} (c : S.Closed U) (h : S.Valid) (v w : Vec X 0) :
    U v ↔ U w := by
  let V := fun x : X => (fun _ : Fin 1 => x)
  have rep (u : Vec X 0) : u = V (u 0) := funext fun i => congrArg u (by omega : i = 0)
  have turn (x : X) : U (V (S.T x)) ↔ U (V x) := by
    have t := all_slots S U c.turn (V x) 1
    rw [pow_one] at t
    exact t
  let Q := fun x y => U (V x) ↔ U (V y)
  have eq : Equivalence Q :=
    ⟨fun _ => Iff.rfl,fun h => Iff.symm h,fun l r => Iff.trans l r⟩
  have adv (x y : X) (g : Q x y) : Q (S.T x) (S.T y) :=
    (turn x).trans (g.trans (turn y).symm)
  have hit (x y : X) (g : S.Hit x y) : Q x y := by
    have off (z : X) : ¬S.Mark (V z) := by
      rintro ⟨_,i,j,lt,_⟩
      omega
    apply c.join
    refine Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext g.1 (funext fun a => ?_))
    change S.H x a + S.bonus (V x) a = S.H y a + S.bonus (V y) a
    unfold bonus
    rw [if_neg (off x),if_neg (off y),g.2]
  let n := (S.phase (w 0) - S.phase (v 0)).val
  have same : S.phase ((S.T^n) (v 0)) = S.phase (w 0) := by
    rw [(h.on_track _ _).2, Fin.cast_val_eq_self,add_sub_cancel]
  have a : U (V ((S.T^n) (v 0))) ↔ U (V (v 0)) := all_slots S U c.turn (V (v 0)) n
  rw [rep v,rep w]
  exact a.symm.trans (h.flat Q eq adv hit _ _ same)

theorem Closed.all (c : S.Closed P) (h : S.Valid) (v w : Vec X m) : P v ↔ P w := by
  by_cases hm : m = 0
  · subst m; exact c.one h v w
  · exact c.constant h (Nat.pos_of_ne_zero hm) v w

end DBRows.Track

namespace DBRows
open Equiv OMA.R_de_bruijn_minimum_discrepancy_R2

/-- Euler gluing by successor exchanges. Begin with the rotation cycles and
    enlarge the distinguished cycle, preserving all original connections. -/
theorem glue {V K : Type} [Finite V] (F : Perm V) (key : V → K)
    (conn : ∀ P : V → Prop, (∀ x, P (F x) ↔ P x) →
      (∀ x y, key x = key y → (P x ↔ P y)) → ∀ x y, P x ↔ P y)
    (a : V) : ∃ σ : Perm V, (∀ v, key (σ v) = key (F v)) ∧ ∀ v, σ.SameCycle a v := by
  classical
  let pool := fun σ : Perm V => (∀ v, key (σ v) = key (F v)) ∧ ∀ v, σ.SameCycle v (F v)
  let U := {s : Set V | ∃ σ : Perm V, pool σ ∧ s = {x | σ.SameCycle a x}}
  have hU : U.Nonempty :=
    ⟨{x | F.SameCycle a x},F,⟨fun _ => rfl, fun _ => ⟨1,by simp⟩⟩,rfl⟩
  obtain ⟨_,⟨σ,⟨good,stay⟩,rfl⟩,big⟩ := (Set.toFinite U).exists_maximal hU
  have step (x : V) : σ.SameCycle x (σ x) := ⟨1,by simp⟩
  have join (u v : V) (eq : key (σ u) = key (σ v)) (hu : σ.SameCycle a u) :
      σ.SameCycle a v := by
    by_cases e : σ.SameCycle u v
    · exact hu.trans e
    let τ := σ * Equiv.swap u v
    have hτ : pool τ := by
      refine ⟨fun z => ?_, fun z => merge_mono σ u v e (stay z)⟩
      change key ((σ * Equiv.swap u v) z) = _
      rw [Perm.mul_apply, ← good z]
      by_cases zu : z = u
      · rw [zu,swap_apply_left,eq]
      by_cases zv : z = v
      · rw [zv,swap_apply_right,eq]
      rw [swap_apply_of_ne_of_ne zu zv]
    have sub : {z | σ.SameCycle a z} ⊆ {z | τ.SameCycle a z} := fun _ h => merge_mono σ u v e h
    exact big (show {z | τ.SameCycle a z} ∈ U from ⟨τ,hτ,rfl⟩) sub
      ((merge_mono σ u v e hu).trans (merge_xy σ u v e))
  have forward (x y : V) (eq : key x = key y) (hx : σ.SameCycle a x) :
      σ.SameCycle a y := by
    obtain ⟨u,rfl⟩ := σ.surjective x
    obtain ⟨v,rfl⟩ := σ.surjective y
    exact (join u v eq (hx.trans (step u).symm)).trans (step v)
  have turn (x : V) : σ.SameCycle a (F x) ↔ σ.SameCycle a x :=
    ⟨fun h => h.trans (stay x).symm,fun h => h.trans (stay x)⟩
  have link (x y : V) (e : key x = key y) : σ.SameCycle a x ↔ σ.SameCycle a y :=
    ⟨forward x y e,forward y x e.symm⟩
  exact ⟨σ, good,fun v => (conn _ turn link a v).mp (Perm.SameCycle.refl σ a)⟩

end DBRows

namespace DBRows
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {V : Type} {n k : ℕ}

def walk (σ : Perm V) (u : V) (s : ℕ) := (σ^s) u

theorem walk_next (σ : Perm V) (u : V) (s : ℕ) : walk σ u (s+1) = σ (walk σ u s) := by
  rw [walk, walk, pow_succ', Perm.mul_apply]

theorem circle [Fintype V] (u : V) (σ : Perm V) (f : V → Fin k)
    (card : Fintype.card V = k ^ n) (hσ : ∀ v, σ.SameCycle u v)
    (sep : ∀ i j : ℕ, (∀ t < n, f (walk σ u (i+t)) = f (walk σ u (j+t))) →
      walk σ u i = walk σ u j) :
    IsDeBruijn n k (f ∘ walk σ u) := by
  classical
  have hc : σ.IsCycleOn (↑(Finset.univ : Finset V)) := by
    refine ⟨by simp, fun x _ y _ => ?_⟩
    exact (hσ x).symm.trans (hσ y)
  have period (s : ℕ) : (σ^s) u = u ↔ k^n ∣ s := by
    rw [← card, ← Finset.card_univ]
    exact hc.pow_apply_eq (Finset.mem_univ _)
  have unique (i j : ℕ) (hij : i ≤ j) (hj : j < k^n) (he : walk σ u i = walk σ u j) :
      i = j := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hij
    unfold walk at he
    rw [pow_add,Perm.mul_apply] at he
    have hz := Nat.eq_zero_of_dvd_of_lt ((period t).mp ((σ^i).injective he.symm)) (by omega)
    omega
  constructor
  · intro i
    simp only [Function.comp_apply,walk,pow_add,Perm.mul_apply,(period _).mpr (dvd_refl (k^n))]
  · intro i j hi hj h
    have he := sep i j h
    rcases le_total i j with e|e
    · exact unique _ _ e hj he
    · exact (unique _ _ e hi he.symm).symm

/-- Telescope counts, with no restriction on the length of the interval. -/
theorem telescope (w : ℕ → Fin k) (z : ℕ → Fin k → ℤ)
    (step : ∀ i a b, z (i+1) a - z (i+1) b =
      z i a - z i b + unitAt (w i) a - unitAt (w i) b)
    (s L : ℕ) (a b : Fin k) :
    (occ w a s L : ℤ) - occ w b s L =
      (z (s+L) a - z (s+L) b) - (z s a - z s b) := by
  induction L with
  | zero => simp [occ]
  | succ L ih =>
    rw [occ_succ,occ_succ,← Nat.add_assoc,step]
    simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,unitAt]
    omega

def Sol (n k : ℕ) : Prop := ∃ w : ℕ → Fin k, IsDeBruijn n k w ∧
  ∀ s L (a b : Fin k), occ w a s L ≤ occ w b s L + n

namespace Track
variable {A X : Type} {r m : ℕ} [NeZero r] [DecidableEq A] {S : Track A X r}
variable {σ : Perm (Vec X m)}

omit [NeZero r] in
/-- The first half of a window reads the first letters of the slots. -/
theorem read_first (ok : ∀ v, S.key (σ v) = S.key (S.F m v))
    (u : Vec X m) (s : ℕ) (i : Fin (m+1)) :
    walk σ u (s+i.val) 0 = walk σ u s i := by
  induction i using Fin.induction generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [show s + j.succ.val = s+1+j.castSucc.val by simp;omega, ih, walk_next]
    exact (congrFun (congrArg Prod.fst (ok _)) j).trans (S.front _ _)

omit [NeZero r] in
theorem read_second (ok : ∀ v, S.key (σ v) = S.key (S.F m v))
    (u : Vec X m) (s : ℕ) (i : Fin (m+1)) :
    S.letter (walk σ u (s+(m+1+i.val)) 0) = S.letter (S.T (walk σ u s i)) := by
  rw [show s+(m+1+i.val) = (s+i.val+1)+(Fin.last m).val by simp;omega,
    read_first ok, walk_next]
  have a : S.letter (σ (walk σ u (s+i.val)) (Fin.last m)) =
      S.letter (S.F m (walk σ u (s+i.val)) (Fin.last m)) :=
    congrArg (fun k => k.2.1) (ok _)
  rw [a, back, read_first ok]

theorem Valid.deBruijn [Fintype X] [Fintype A] (h : S.Valid) (e : A ≃ Fin k)
    (ok : ∀ v, S.key (σ v) = S.key (S.F m v))
    (u : Vec X m) (tour : ∀ v, σ.SameCycle u v) :
    IsDeBruijn (2*(m+1)) k ((fun v : Vec X m => e (S.letter (v 0))) ∘ walk σ u) := by
  have ca : Fintype.card A = k := (Fintype.card_congr e).trans (Fintype.card_fin k)
  have cx := Fintype.card_congr (Equiv.ofBijective _ h.read_pair)
  rw [Fintype.card_prod,ca] at cx
  refine circle u σ _ ?_ tour ?_
  · rw [pow_mul,pow_two]
    simp [Vec,cx]
  intro i j he
  funext t
  have f := e.injective (he t.val (by omega))
  have g := e.injective (he (m+1+t.val) (by omega))
  rw [read_first ok,read_first ok] at f
  rw [read_second ok,read_second ok] at g
  exact h.read_pair.1 (Prod.ext f g)

theorem Valid.solve [Fintype X] [Fintype A] (h : S.Valid) (ca : Fintype.card A = k) : Sol (2*(m+1)) k := by
  let e := Fintype.equivFinOfCardEq ca
  obtain ⟨x,_⟩ := h.outer
  let u : Vec X m := fun _ => x 0
  obtain ⟨σ,ok,tour⟩ := glue (S.F m) S.key
    (fun P h₁ h₂ => Closed.all ⟨h₁,h₂⟩ h) u
  let w := (fun v : Vec X m => e (S.letter (v 0))) ∘ walk σ u
  let z := fun i a => S.Z (walk σ u i) (e.symm a)
  have step (i : ℕ) (a b : Fin k) : z (i+1) a - z (i+1) b =
      z i a - z i b + unitAt (w i) a - unitAt (w i) b := by
    unfold z
    rw [walk_next, Z_key (ok _), Z_key (ok _), h.Z_step]
    simp only [w,Function.comp_apply,unitAt,Equiv.eq_symm_apply]
  refine ⟨w,h.deBruijn e ok u tour,?_⟩
  intro s L a b
  have := telescope w z step s L a b
  unfold z at this
  have := h.Z_bound (walk σ u (s+L)) (e.symm a) (e.symm b)
  have := h.Z_bound (walk σ u s) (e.symm b) (e.symm a)
  omega

end Track
end DBRows

namespace DBRows
namespace BT

open Equiv

variable {A : Type} {k : ℕ} {R : Rows A} [Fintype A]

theorem nodup (g : Good k R) (x : A) : (R.row x).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  apply Function.Bijective.injective
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun y => List.mem_iff_get.mp (g.all x y), ?_⟩
  rw [Fintype.card_fin, g.len, g.card]

/-- Each position is indexed by its row's first letter and the column within it. -/
def letter (g : Good k R) (z : A × Fin k) : A :=
  (R.row z.1)[z.2.val]'(by rw [g.len]; exact z.2.isLt)

theorem get_letter (g : Good k R) (x : A) (i : Fin k) :
    (R.row x)[i.val]? = some (letter g (x, i)) :=
  List.getElem?_eq_getElem (by rw [g.len]; exact i.isLt)

theorem at_split (g : Good k R) {x a : A} {u v : List A}
    (h : R.row x = u ++ a :: v) {i : Fin k} (hi : i.val = u.length) :
    letter g (x, i) = a ∧ (R.row x).take i.val = u := by
  constructor
  · apply Option.some.inj
    rw [← get_letter, h, hi, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [h, hi, List.take_left]

theorem split_lt (g : Good k R) {x a : A} {u v : List A}
    (h : R.row x = u ++ a :: v) : u.length < k := by
  rw [← g.len x, h, List.length_append, List.length_cons]
  omega

variable [NeZero k]

def advance (R : Rows A) (z : A × Fin k) : A × Fin k :=
  (if z.2.val + 1 < k then z.1 else R.next z.1, z.2 + 1)

noncomputable def T (g : Good k R) : Perm (A × Fin k) :=
  ofBijective (advance R) (Finite.injective_iff_bijective.mp (by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    have hij : i = j := add_right_cancel (congrArg Prod.snd h : i + 1 = j + 1)
    subst j
    have hxy := congrArg Prod.fst h
    simp only [advance] at hxy
    refine Prod.ext ?_ rfl
    split at hxy
    · exact hxy
    · exact g.bij.1 hxy))

theorem inside (g : Good k R) (x : A) {i : Fin k} (h : i.val + 1 < k) :
    T g (x, i) = (x, ⟨i.val + 1, h⟩) := by
  change advance R (x, i) = _
  simp only [advance, if_pos h]
  exact Prod.ext rfl (Fin.ext (Fin.val_add_one_of_lt' h))

theorem wrap (g : Good k R) (x : A) {i : Fin k} (h : i.val + 1 = k) :
    T g (x, i) = (R.next x, 0) := by
  change advance R (x, i) = _
  simp only [advance, if_neg (Nat.not_lt.mpr h.ge)]
  refine Prod.ext rfl ?_
  change i + 1 = 0
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, h, Nat.mod_self, Fin.val_zero]

theorem from_start (g : Good k R) (x : A) (i : Fin k) :
    (T g ^ i.val) (x, 0) = (x, i) := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    rw [Fin.val_mk, pow_zero, Perm.one_apply]
    exact Prod.ext rfl (Fin.ext (Fin.val_zero k))
  | succ n ih =>
    have hn' : n < k := by omega
    rw [Fin.val_mk, pow_succ', Perm.mul_apply, ih hn', inside g x hn]

theorem next_row (g : Good k R) (x : A) :
    (T g ^ k) (x, 0) = (R.next x, 0) := by
  let i : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
  have hi : i.val + 1 = k := Nat.sub_add_cancel (NeZero.pos k)
  calc
    _ = (T g ^ (i.val + 1)) (x, 0) := by rw [hi]
    _ = _ := by rw [pow_succ', Perm.mul_apply, from_start, wrap g x hi]

omit [NeZero k] in
theorem last_letter (g : Good k R) (x : A) {i : Fin k} (hi : i.val + 1 = k) :
    letter g (x, i) = R.next x := by
  apply Option.some.inj
  rw [← get_letter, ← g.ends, List.getLast?_eq_getElem?, g.len, ← Nat.eq_sub_of_add_eq hi]

theorem first_letter (g : Good k R) (x : A) : letter g (x, 0) = x := by
  apply Option.some.inj
  rw [← get_letter, Fin.val_zero, ← List.head?_eq_getElem?, g.starts]

/-- Distinct pairs occur inside rows. A row boundary reads its last letter twice. -/
theorem read_pair (g : Good k R) :
    Function.Bijective (fun z => (letter g z, letter g (T g z))) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨a, b⟩
    by_cases hab : a = b
    · subst b
      obtain ⟨x, hx⟩ := g.bij.2 a
      let i : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
      have hi : i.val + 1 = k := Nat.sub_add_cancel (NeZero.pos k)
      refine ⟨(x, i), ?_⟩
      dsimp only
      rw [last_letter g x hi, wrap g x hi, first_letter g, hx]
    · obtain ⟨x, u, v, h⟩ := g.pairs a b hab
      have h' : R.row x = (u ++ [a]) ++ b :: v := by simp [h]
      have hu : u.length + 1 < k := by simpa using split_lt g h'
      let i : Fin k := ⟨u.length, by omega⟩
      refine ⟨(x, i), ?_⟩
      dsimp only
      rw [(at_split g h (i := i) rfl).1, inside g x (i := i) hu]
      exact Prod.ext rfl (at_split g h' (i := ⟨_, hu⟩) (by simp)).1
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, g.card]

/-- Undo a fixed number of steps using another nonnegative power. -/
theorem undo {X : Type} [Finite X] (P : Perm X) (n : ℕ) :
    ∃ m : ℕ, ∀ z, (P ^ m) ((P ^ n) z) = z := by
  refine ⟨n * (orderOf (P ^ n) - 1), fun z => ?_⟩
  rw [pow_mul, ← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos _),
    pow_orderOf_eq_one, Perm.one_apply]

theorem transitive (g : Good k R) (z w : A × Fin k) (hz : R.D z.1) (hw : R.D w.1) :
    ∃ n : ℕ, (T g ^ n) z = w := by
  rcases z with ⟨x, i⟩
  rcases w with ⟨y, j⟩
  have starts : ∃ n : ℕ, (T g ^ n) (x, 0) = (y, 0) := by
    by_cases h : x = y
    · exact ⟨0, by rw [pow_zero, Perm.one_apply, h]⟩
    refine ⟨k, ?_⟩
    rw [next_row]
    change R.D x at hz
    change R.D y at hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
      first | exact (h rfl).elim | rw [g.nextU] | rw [g.nextV]
  obtain ⟨n, hn⟩ := starts
  obtain ⟨m, hm⟩ := undo (T g) i.val
  have back := hm (x, 0)
  rw [from_start] at back
  refine ⟨j.val + n + m, ?_⟩
  rw [pow_add, pow_add, Perm.mul_apply, back, Perm.mul_apply, hn, from_start]

theorem stays (g : Good k R) (z : A × Fin k) : R.D (T g z).1 ↔ R.D z.1 := by
  change R.D (advance R z).1 ↔ _
  simp only [advance]
  split
  · exact Iff.rfl
  · constructor
    · rintro (h | h)
      · exact Or.inr (g.bij.1 (h.trans g.nextV.symm))
      · exact Or.inl (g.bij.1 (h.trans g.nextU.symm))
    · rintro (h | h)
      · exact Or.inr (by rw [h, g.nextU])
      · exact Or.inl (by rw [h, g.nextV])

/-- Start in row u and try row v for the second position. If that is the
immediate successor, its phase differs, so the lift in row u works. -/
theorem any_pair (hk : 7 ≤ k) (g : Good k R) (a b : Fin k) :
    ∃ z w : A × Fin k, R.D z.1 ∧ R.D w.1 ∧ z.2 = a ∧ w.2 = b ∧ w ≠ z ∧ w ≠ T g z := by
  by_cases h : (R.v, b) = T g (R.u, a)
  · have hba : b = a + 1 := congrArg Prod.snd h
    have h1 : (1 : Fin k) ≠ 0 := by
      apply Fin.ne_of_val_ne
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k), Fin.val_zero]
      exact Nat.one_ne_zero
    refine ⟨(R.u, a), (R.u, b), Or.inl rfl, Or.inl rfl, rfl, rfl, ?_, ?_⟩
    · intro he
      have he' : a + 1 = a + 0 := hba.symm.trans ((congrArg Prod.snd he).trans (add_zero a).symm)
      exact h1 (add_left_cancel he')
    · rw [← h]
      exact fun he => g.distinct (congrArg Prod.fst he)
  · refine ⟨(R.u, a), (R.v, b), Or.inl rfl, Or.inr rfl, rfl, rfl, ?_, h⟩
    exact fun he => g.distinct (congrArg Prod.fst he.symm)

variable [DecidableEq A]

def hist (R : Rows A) (z : A × Fin k) (a : A) : ℤ :=
  if a ∈ (R.row z.1).take z.2.val then 1 else 0

omit [NeZero k] in
/-- Include the current letter, which cannot already occur in the prefix. -/
theorem include_letter (g : Good k R) (x : A) (i : Fin k) (a : A) :
    (if a ∈ (R.row x).take (i.val + 1) then (1 : ℤ) else 0) =
      hist R (x, i) a + unitAt (letter g (x, i)) a := by
  rw [List.take_add_one, get_letter g]
  by_cases ha : letter g (x, i) = a
  · subst a
    have hf : letter g (x, i) ∉ (R.row x).take i.val := by
      intro hm
      obtain ⟨j, hj, hj'⟩ := List.mem_take_iff_getElem.mp hm
      have he : j = i.val := (nodup g x).getElem_inj_iff.mp hj'
      exact (Nat.ne_of_lt (lt_min_iff.mp hj).1) he
    simp [hist, unitAt, hf]
  · simp [hist, unitAt, ha, Ne.symm ha]

/-- The correction for passing the end of a row is the same for every letter. -/
theorem step_at (g : Good k R) (x : A) (i : Fin k) (a : A) :
    hist R (T g (x, i)) a + (if i.val + 1 < k then 0 else 1) =
      hist R (x, i) a + unitAt (letter g (x, i)) a := by
  rw [← include_letter g]
  by_cases h : i.val + 1 < k
  · rw [inside g x h, if_pos h, add_zero]
    rfl
  · have hi : i.val + 1 = k := by omega
    rw [wrap g x hi, if_neg h, List.take_of_length_le (by rw [g.len, hi]), if_pos (g.all x a)]
    simp [hist]

theorem step (g : Good k R) (z : A × Fin k) (a b : A) :
    hist R (T g z) a - hist R (T g z) b =
      hist R z a - hist R z b + unitAt (letter g z) a - unitAt (letter g z) b := by
  rcases z with ⟨x, i⟩
  have ha := step_at g x i a
  have hb := step_at g x i b
  omega

omit [Fintype A] [NeZero k] in
theorem bounds (R : Rows A) (z : A × Fin k) (a : A) :
    0 ≤ hist R z a ∧ hist R z a ≤ 1 := by
  unfold hist
  split <;> omega

omit [NeZero k] in
/-- In a distinguished row only the last position has passed p. Its letter is
the only one still missing. -/
theorem saturated (g : Good k R) (z : A × Fin k) (hz : R.D z.1) (b : A)
    (hp : hist R z R.p = 1) (hb : hist R z b = 0) :
    z.2.val + 1 = k ∧ R.next z.1 = b := by
  rcases z with ⟨x, i⟩
  change R.D x at hz
  obtain ⟨w, hw⟩ := g.lastD x hz
  have hl : w.length + 2 = k := by simpa [hw] using g.len x
  have hi : i.val + 1 = k := by
    by_contra h
    have hm : R.p ∈ (R.row x).take i.val := by simpa [hist] using hp
    rw [hw, List.take_append_of_le_length (by omega)] at hm
    have nd := nodup g x
    rw [hw] at nd
    exact (List.nodup_append.mp nd).2.2 R.p (List.take_subset _ _ hm) R.p (by simp) rfl
  refine ⟨hi, ?_⟩
  have hall := include_letter g x i b
  rw [List.take_of_length_le (by rw [g.len, hi]), if_pos (g.all x b), hb,
    last_letter g x hi] at hall
  by_contra hn
  simp [unitAt, hn] at hall

omit [NeZero k] in
/-- Exceeding two would force both positions to be last with the same missing
letter. Injectivity of the next-row map then forces the positions to agree. -/
theorem extra (g : Good k R) (z w : A × Fin k) (hz : R.D z.1) (hw : R.D w.1)
    (hne : w ≠ z) (a b : A) :
    (hist R z a - hist R z b) + (hist R w a - hist R w b) +
      (unitAt R.p a - unitAt R.p b) ≤ 2 := by
  have hza := bounds R z a
  have hzb := bounds R z b
  have hwa := bounds R w a
  have hwb := bounds R w b
  unfold unitAt
  by_cases ha : R.p = a
  · subst a
    rw [if_pos rfl]
    split
    · omega
    · by_contra h
      obtain ⟨iz, ez⟩ := saturated g z hz b (by omega) (by omega)
      obtain ⟨iw, ew⟩ := saturated g w hw b (by omega) (by omega)
      exact hne (Prod.ext (g.bij.1 (ew.trans ez.symm)) (Fin.ext (by omega)))
  · rw [if_neg ha]
    split <;> omega

noncomputable def track (g : Good k R) : Track A (A × Fin k) k where
  T := T g
  letter := letter g
  H := hist R
  p := R.p
  D z := R.D z.1
  phase := Prod.snd
  jump := 1
  flag z w := w ≠ z ∧ w ≠ T g z

theorem contact (g : Good k R) {x y : A} (c : Contact (R.row x) (R.row y)) :
    ∃ i : Fin k, (track g).Hit (x, i) (y, i) := by
  obtain ⟨u, v, s, t, a, hx, hy, hp⟩ := c
  let i : Fin k := ⟨u.length, split_lt g hx⟩
  obtain ⟨ex, fx⟩ := at_split g hx (i := i) rfl
  obtain ⟨ey, fy⟩ := at_split g hy (i := i) hp.length_eq
  refine ⟨i, ex.trans ey.symm, ?_⟩
  funext b
  change hist R (x, i) b = hist R (y, i) b
  simp only [hist, fx, fy, hp.mem_iff]

theorem shift (g : Good k R) :
    ∃ z w : A × Fin k, R.D z.1 ∧ ¬R.D w.1 ∧ (track g).Lifted z w ∧ w.2 = z.2 + 1 := by
  obtain ⟨x, y, dx, dy, u, v, s, t, a, hx, hy, hn, hp⟩ := g.forward
  let i : Fin k := ⟨u.length, split_lt g hx⟩
  let j : Fin k := ⟨s.length, split_lt g hy⟩
  have hij : i.val + 1 = j.val := hp.length_eq
  obtain ⟨ex, fx⟩ := at_split g hx (i := i) rfl
  obtain ⟨ey, fy⟩ := at_split g hy (i := j) rfl
  refine ⟨(x, i), (y, j), dx, dy, ⟨ex.trans ey.symm, ?_⟩, ?_⟩
  · intro b
    change hist R (x, i) b + unitAt R.p b = hist R (y, j) b
    simp only [hist, fx, fy, ← hp.mem_iff, List.mem_cons, unitAt]
    by_cases h : R.p = b
    · subst b
      simp [hn]
    · simp [h, Ne.symm h]
  · change j = i + 1
    apply Fin.ext
    rw [Fin.val_add_one_of_lt' (by omega), hij]

theorem roll {X : Type} (P : Perm X) {Q : X → X → Prop}
    (hP : ∀ x y, Q x y → Q (P x) (P y)) (n : ℕ) {x y : X} (h : Q x y) :
    Q ((P ^ n) x) ((P ^ n) y) := by
  induction n with
  | zero => simpa only [pow_zero, Perm.one_apply] using h
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply]
    exact hP _ _ ih

/-- Pull a relation back to row starts, use synchronization there, and then
advance both starts to the requested column. -/
theorem flat (g : Good k R) : (track g).Flat := by
  intro Q e hT hHit
  change ∀ x y, Q x y → Q (T g x) (T g y) at hT
  have rows : ∀ x y, Q (x, 0) (y, 0) := by
    refine g.together (fun x y => Q (x, 0) (y, 0)) ?_ ?_ ?_
    · exact ⟨fun _ => e.refl _, fun h => e.symm h, fun h h' => e.trans h h'⟩
    · intro x y h
      simpa only [next_row] using roll (T g) hT k h
    · intro x y c
      obtain ⟨i, hi⟩ := contact g c
      obtain ⟨m, hm⟩ := undo (T g) i.val
      have back (a : A) : (T g ^ m) (a, i) = (a, 0) := by
        simpa only [from_start] using hm (a, 0)
      simpa only [back] using roll (T g) hT m (hHit _ _ hi)
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  change i = j at h
  subst j
  simpa only [from_start] using roll (T g) hT i.val (rows x y)

end BT

open BT in
open scoped Fin.CommRing in
/-- A good family of permutation rows yields a valid track with one phase per column. -/
theorem buildTrack {A : Type} [Fintype A] [DecidableEq A] {k : ℕ} [NeZero k]
    (hk : 7 ≤ k) {R : Rows A} (g : Good k R) :
    ∃ S : Track A (A × Fin k) k, S.Valid := by
  refine ⟨track g, {
    read_pair := read_pair g
    step := step g
    cap := ?_
    extra := fun z w hz hw h => extra g z w hz hw h.1
    adv := fun _ => rfl
    stays := stays g
    reverse := ?_
    any_pair := any_pair hk g
    generate := ?_
    transitive := transitive g
    cross := ?_
    shift := shift g
    flat := flat g
  }⟩
  · intro z a b
    change hist R z a - hist R z b ≤ 1
    have ha := bounds R z a
    have hb := bounds R z b
    omega
  · intro z w
    change (T g z ≠ w ∧ T g z ≠ T g w) ↔ (w ≠ z ∧ w ≠ T g z)
    rw [(T g).injective.ne_iff]
    exact and_comm.trans (and_congr ne_comm ne_comm)
  · intro a
    refine ⟨a.val, ?_⟩
    change a.val • (1 : Fin k) = a
    rw [nsmul_one]
    exact Fin.cast_val_eq_self a
  · obtain ⟨x, y, hx, hy, c⟩ := g.cross
    obtain ⟨i, hi⟩ := contact g c
    exact ⟨(x, i), (y, i), hx, hy, hi, rfl⟩

end DBRows

/-! Finite permutation systems on seven through twenty-five letters.
The checks below prove all the fields of `Good` for any accepted table.
Only the final list of certificates needs evaluation by the kernel. -/

namespace DBRows
namespace SR

variable {k : ℕ}

/- A set of small indices is stored as a natural number, with one bit
per element. The same union operation works for letters and ordered pairs. -/
def bits {A : Type} (f : A → ℕ) (l : List A) : ℕ :=
  l.foldr (fun x b => f x ||| b) 0

lemma bits_spec {A : Type} {f : A → ℕ} {l : List A} {i : ℕ}
    (h : (bits f l).testBit i = true) : ∃ x ∈ l, (f x).testBit i = true := by
  induction l with
  | nil => simp [bits] at h
  | cons a l ih =>
    change (f a ||| bits f l).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, hi⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hi⟩

def full (l : List (Fin k)) : Bool :=
  bits (fun x => 2 ^ x.val) l == 2 ^ k - 1

lemma full_spec {l : List (Fin k)} (h : full l = true) (x : Fin k) : x ∈ l := by
  have hb : (bits (fun y => 2 ^ y.val) l).testBit x.val = true := by
    rw [eq_of_beq h, Nat.testBit_two_pow_sub_one, decide_eq_true x.isLt]
  obtain ⟨y, hy, he⟩ := bits_spec hb
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at he
  exact Fin.ext he ▸ hy

def index (x y : Fin k) := k * x.val + y.val

lemma index_lt (x y : Fin k) : index x y < k * k := by
  calc
    index x y < k * x.val + k := Nat.add_lt_add_left y.isLt _
    _ = k * (x.val + 1) := (Nat.mul_succ _ _).symm
    _ ≤ k * k := Nat.mul_le_mul_left _ x.isLt

lemma index_inj {a b x y : Fin k} (h : index a b = index x y) : a = x ∧ b = y := by
  unfold index at h
  have hb := congrArg (· % k) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt y.isLt] at hb
  rw [hb] at h
  exact ⟨Fin.ext (Nat.mul_left_cancel (Nat.zero_lt_of_lt y.isLt) (Nat.add_right_cancel h)),
    Fin.ext hb⟩

def arcs (x : Fin k) : List (Fin k) → ℕ
  | [] => 0
  | y :: t => 2 ^ index x y ||| arcs y t

lemma arcs_spec {x y a : Fin k} {l : List (Fin k)}
    (h : (arcs a l).testBit (index x y) = true) : Edge x y (a :: l) := by
  induction l generalizing a with
  | nil => simp [arcs] at h
  | cons b l ih =>
    rw [arcs, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := index_inj h
      exact ⟨[], l, rfl⟩
    · obtain ⟨s, t, he⟩ := ih h
      exact ⟨a :: s, t, congrArg (List.cons a) he⟩

/-- Put in the diagonal at the start, then collect all internal arcs. -/
def pairs (R : Rows (Fin k)) : Bool :=
  bits (fun x => 2 ^ index x x ||| arcs x (R.row x).tail) (List.finRange k) == 2 ^ (k * k) - 1

lemma pairs_spec {R : Rows (Fin k)} (h : pairs R = true)
    (hs : ∀ x, (R.row x).head? = some x) (x y : Fin k) (hne : x ≠ y) :
    ∃ i, Edge x y (R.row i) := by
  have hb : (bits (fun i => 2 ^ index i i ||| arcs i (R.row i).tail)
      (List.finRange k)).testBit (index x y) = true := by
    rw [eq_of_beq h, Nat.testBit_two_pow_sub_one, decide_eq_true (index_lt x y)]
  obtain ⟨a, _, ha⟩ := bits_spec hb
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at ha
  rcases ha with he | he
  · obtain ⟨rfl, rfl⟩ := index_inj he
    exact (hne rfl).elim
  · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp (hs a)
    refine ⟨a, ?_⟩
    rw [hl] at he ⊢
    exact arcs_spec he

/- Both kinds of contact use the same prefix permutation check.
The extra prefix is empty for ordinary contact, [p] for shifted contact. -/
def meet (l r t : List (Fin k)) (i : ℕ) : Bool :=
  let j := i + t.length
  (l.drop i).head?.isSome &&
    ((l.drop i).head? == (r.drop j).head?) &&
    (t ++ l.take i).isPerm (r.take j) &&
    t.all (fun p => decide (p ∉ l.take i))

lemma meet_spec {l r t : List (Fin k)} {i : ℕ} (h : meet l r t i = true) :
    ∃ a b c d x, l = a ++ x :: b ∧ r = c ++ x :: d ∧
      (∀ p ∈ t, p ∉ a) ∧ (t ++ a).Perm c := by
  simp only [meet, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq,
    List.isPerm_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨x, hx⟩, he⟩, hp⟩, ht⟩ := h
  obtain ⟨b, hb⟩ := List.head?_eq_some_iff.mp hx
  obtain ⟨d, hd⟩ := List.head?_eq_some_iff.mp (he.symm.trans hx)
  refine ⟨_, b, _, d, x, ?_, ?_, ht, hp⟩
  · rw [← hb, List.take_append_drop]
  · rw [← hd, List.take_append_drop]

lemma ordinary {l r : List (Fin k)} {i : ℕ} (h : meet l r [] i = true) : Contact l r := by
  obtain ⟨a, b, c, d, x, hl, hr, _, hp⟩ := meet_spec h
  exact ⟨a, b, c, d, x, hl, hr, hp⟩

lemma shifted {l r : List (Fin k)} {p : Fin k} {i : ℕ} (h : meet l r [p] i = true) :
    Offset p l r := by
  obtain ⟨a, b, c, d, x, hl, hr, ht, hp⟩ := meet_spec h
  exact ⟨a, b, c, d, x, hl, hr, ht p List.mem_cons_self, hp⟩

/- Starting with a cross-contact x ~ y, every even advance of y
is related to x, and every odd advance is related to next x.
We check coverage by these two lists and join them by one more
contact. For odd k the lists overlap and a reflexive contact suffices. -/
def walk (f : Fin k → Fin k) : ℕ → Fin k → List (Fin k)
  | 0, _ => []
  | n+1, x => x :: walk f n (f x)

def side (R : Rows (Fin k)) (x y : Fin k) :=
  x :: walk (fun a => R.next (R.next a)) k y

lemma side_spec {R : Rows (Fin k)} {Q : Fin k → Fin k → Prop} (eq : Equivalence Q)
    (adv : ∀ a b, Q a b → Q (R.next a) (R.next b)) {x y : Fin k}
    (hx : R.next (R.next x) = x) (h : Q x y) : ∀ a ∈ side R x y, Q x a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact eq.refl _
  suffices ∀ n b, Q x b → a ∈ walk (fun c => R.next (R.next c)) n b → Q x a from
    this k y h ha
  intro n
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    intro b hb hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hb
    · exact ih _ (hx ▸ adv _ _ (adv _ _ hb)) hm

def connects (R : Rows (Fin k)) (x y z w : Fin k) (j : ℕ) : Bool :=
  let s := side R x y
  let t := side R (R.next x) (R.next y)
  full (s ++ t) && s.contains z && t.contains w && meet (R.row z) (R.row w) [] j

lemma connects_spec {R : Rows (Fin k)} {x y z w : Fin k} {j : ℕ}
    (hx : R.next (R.next x) = x) (hc : Contact (R.row x) (R.row y))
    (h : connects R x y z w j = true) : Sync R := by
  intro Q eq adv touch
  simp only [connects, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hf, hz⟩, hw⟩, hm⟩ := h
  have hxy := touch x y hc
  have left := side_spec eq adv hx hxy
  have right := side_spec eq adv (congrArg R.next hx) (adv _ _ hxy)
  have step := eq.trans (left z hz) (eq.trans (touch z w (ordinary hm)) (eq.symm (right w hw)))
  have total (a : Fin k) : Q x a := by
    rcases List.mem_append.mp (full_spec hf a) with ha | ha
    · exact left a ha
    · exact eq.trans step (right a ha)
  exact fun a b => eq.trans (eq.symm (total a)) (total b)

def marked (R : Rows (Fin k)) (x : Fin k) := x == R.u || x == R.v

lemma marked_iff {R : Rows (Fin k)} {x : Fin k} : marked R x = true ↔ R.D x := by
  simp [marked, Rows.D]

def verify (R : Rows (Fin k)) (x y : Fin k) (i : ℕ) (z w : Fin k) (j : ℕ)
    (a b : Fin k) (m : ℕ) : Bool :=
  let L := List.finRange k
  (R.u != R.v) && (R.next R.u == R.v) && (R.next R.v == R.u) &&
  full (L.map R.next) &&
  (L.all fun c =>
    let l := R.row c
    (l.length == k) && full l && (l.head? == some c) && (l.getLast? == some (R.next c)) &&
    (!marked R c || l.drop (k - 2) == [R.p, R.next c])) &&
  pairs R &&
  marked R x && !marked R y && meet (R.row x) (R.row y) [] i &&
  connects R x y z w j &&
  marked R a && !marked R b && meet (R.row a) (R.row b) [R.p] m

lemma verify_spec (R : Rows (Fin k)) (x y : Fin k) (i : ℕ) (z w : Fin k) (j : ℕ)
    (a b : Fin k) (m : ℕ) (h : verify R x y i z w j a b m = true) : Good k R := by
  simp only [verify, Bool.and_assoc, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, marked_iff] at h
  obtain ⟨hne, hu, hv, hb, hr, hp, hx, hy, hm, hs, ha, hbb, hoff⟩ := h
  have row := fun c => hr c (List.mem_finRange c)
  have start := fun c => (row c).2.2.1
  have hc := ordinary hm
  refine ⟨Fintype.card_fin k, hne, hu, hv, ?_, fun c => (row c).1,
    fun c => full_spec (row c).2.1, start, fun c => (row c).2.2.2.1, pairs_spec hp start,
    ?_, ⟨x, y, hx, hy, hc⟩, ⟨a, b, ha, hbb, shifted hoff⟩, connects_spec ?_ hc hs⟩
  · refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, rfl⟩
    intro c
    obtain ⟨d, _, hd⟩ := List.mem_map.mp (full_spec hb c)
    exact ⟨d, hd⟩
  · intro c hd
    refine ⟨(R.row c).take (k - 2), ?_⟩
    rw [← (row c).2.2.2.2.resolve_left (not_not.mpr hd), List.take_append_drop]
  · rcases hx with rfl | rfl
    · rw [hu, hv]
    · rw [hv, hu]

/- The first table is used for size seven. For every other size keep
the first k rows of the second table and erase letters ≥ k. Each table
is sorted by the first letter, so the last letter names the next row. -/
def seven : List (List ℕ) :=
  [[0,6,4,3,5,2,1],
   [1,4,6,5,3,2,0],
   [2,6,0,4,5,1,3],
   [3,1,0,5,6,2,4],
   [4,1,6,3,0,2,5],
   [5,4,0,1,2,3,6],
   [6,1,5,0,3,4,2]]

def large : List (List ℕ) :=
  [[0,7,11,3,23,8,21,19,15,18,4,14,22,16,10,12,17,20,9,6,5,24,13,2,1],
   [1,11,22,20,12,10,15,8,6,24,17,13,14,3,18,19,7,16,9,23,21,5,4,2,0],
   [2,19,21,16,24,7,14,6,4,17,12,11,1,15,0,9,13,18,22,8,20,23,10,5,3],
   [3,2,15,10,17,6,20,8,23,16,19,11,14,21,13,9,12,7,22,1,24,18,5,0,4],
   [4,7,0,3,16,23,13,24,22,21,12,6,10,19,14,20,15,1,9,2,17,11,5,8,18],
   [5,15,9,1,7,12,16,8,22,2,14,17,4,21,3,10,18,20,13,23,19,24,0,6,11],
   [6,9,18,23,14,0,22,10,11,2,8,3,1,12,4,20,19,13,16,21,15,17,5,7,24],
   [7,13,10,4,8,12,21,0,20,17,1,19,22,23,3,5,14,18,11,15,24,16,6,2,9],
   [8,13,1,6,7,15,19,2,22,12,3,21,17,14,23,9,11,18,16,20,24,4,0,5,10],
   [9,10,3,4,6,19,18,0,23,15,13,11,24,21,8,14,7,5,22,17,16,12,1,20,2],
   [10,7,4,24,9,22,15,3,20,11,17,23,0,21,18,12,2,13,6,1,16,14,8,5,19],
   [11,23,7,3,0,8,9,4,16,18,21,1,17,22,19,10,2,24,5,20,6,15,14,12,13],
   [12,20,5,1,23,22,13,4,15,11,10,21,9,7,19,8,0,14,24,2,18,3,6,16,17],
   [13,7,10,24,20,16,0,11,9,19,17,8,1,21,4,5,23,18,2,6,3,15,12,22,14],
   [14,19,5,11,13,3,22,9,0,16,2,4,18,10,23,1,8,17,7,21,6,12,24,15,20],
   [15,7,23,20,18,17,2,10,8,4,22,11,6,21,14,1,0,13,5,9,16,3,24,19,12],
   [16,22,5,12,8,24,11,19,4,1,14,10,0,2,20,21,7,9,3,13,17,18,15,6,23],
   [17,3,14,4,23,24,12,18,9,8,7,2,21,11,0,19,20,1,10,22,6,13,15,5,16],
   [18,6,0,12,19,9,20,14,11,16,1,5,21,24,23,2,3,7,17,15,22,4,10,13,8],
   [19,23,6,22,18,7,8,15,2,16,11,4,13,20,0,24,1,3,12,9,17,21,10,14,5],
   [20,3,11,12,23,5,6,8,10,16,4,19,1,2,7,18,13,0,17,9,24,14,15,21,22],
   [21,20,22,7,6,14,13,12,0,18,1,4,3,17,24,10,9,5,2,23,11,8,19,16,15],
   [22,0,10,6,18,24,8,2,12,14,16,5,17,19,3,9,15,23,4,11,20,7,1,13,21],
   [23,17,0,15,4,12,5,18,14,9,21,2,11,7,20,10,1,22,24,3,8,16,13,19,6],
   [24,6,17,10,20,4,9,14,2,5,13,22,3,19,0,1,18,8,11,21,23,12,15,16,7]]

def entries (k : ℕ) (x : Fin k) : List (Fin k) :=
  let table := if k == 7 then seven else large
  (table[x.val]?.getD []).filterMap fun a => if h : a < k then some ⟨a, h⟩ else none

def system (k : ℕ) [NeZero k] : Rows (Fin k) where
  u := 0
  v := 1
  p := 2
  next x := (entries k x).getLastD x
  row := entries k

/-- Each triple specifies two row starts and a zero-based offset in the
first row. The three triples witness a cross-contact, a contact joining
the two sides, and a shifted contact, in that order. -/
lemma system_good (k : ℕ) (lo : 7 ≤ k) (hi : k ≤ 25) :
    Good k (@system k ⟨by omega⟩) := by
  interval_cases k
  · exact verify_spec (system 7)  1 4 2  4 4 0  0 2 2 (by decide +kernel)
  · exact verify_spec (system 8)  0 4 4  4 7 2  1 3 4 (by decide +kernel)
  · exact verify_spec (system 9)  1 8 2  8 8 0  1 3 5 (by decide +kernel)
  · exact verify_spec (system 10)  1 8 2  9 0 7  1 3 6 (by decide +kernel)
  · exact verify_spec (system 11)  0 9 8  9 9 0  1 3 7 (by decide +kernel)
  · exact verify_spec (system 12)  0 9 9  0 11 4  1 3 8 (by decide +kernel)
  · exact verify_spec (system 13)  0 11 4  11 11 0  1 3 9 (by decide +kernel)
  · exact verify_spec (system 14)  0 11 4  7 13 2  1 3 10 (by decide +kernel)
  · exact verify_spec (system 15)  0 11 4  11 11 0  1 3 11 (by decide +kernel)
  · exact verify_spec (system 16)  0 11 4  7 13 2  1 3 12 (by decide +kernel)
  · exact verify_spec (system 17)  0 11 4  11 11 0  1 3 13 (by decide +kernel)
  · exact verify_spec (system 18)  0 11 4  7 13 2  1 3 14 (by decide +kernel)
  · exact verify_spec (system 19)  0 11 4  11 11 0  1 3 15 (by decide +kernel)
  · exact verify_spec (system 20)  0 11 4  7 13 2  1 3 16 (by decide +kernel)
  · exact verify_spec (system 21)  0 11 4  11 11 0  1 3 17 (by decide +kernel)
  · exact verify_spec (system 22)  0 11 4  7 13 2  1 3 18 (by decide +kernel)
  · exact verify_spec (system 23)  0 11 4  11 11 0  1 3 19 (by decide +kernel)
  · exact verify_spec (system 24)  0 11 5  7 13 2  1 3 20 (by decide +kernel)
  · exact verify_spec (system 25)  0 11 5  11 11 0  1 3 21 (by decide +kernel)

end SR

theorem smallRows (k : ℕ) (lo : 7 ≤ k) (hi : k ≤ 25) : ∃ R : Rows (Fin k), Good k R :=
  ⟨_, SR.system_good k lo hi⟩

end DBRows

namespace DBRows

theorem fromRows {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (hk : 7 ≤ k) {R : Rows A} (g : Good k R) (m : ℕ) : Sol (2*(m+1)) k := by
  let : NeZero k := ⟨by omega⟩
  obtain ⟨S,h⟩ := buildTrack hk g
  exact h.solve g.card

theorem small (k m : ℕ) (lo : 7 ≤ k) (hi : k ≤ 25) : Sol (2*(m+1)) k := by
  obtain ⟨R,g⟩ := smallRows k lo hi
  exact fromRows lo g m

end DBRows

namespace DBRows

/-- A path system on the new letters. The slots are cyclically indexed.
    Q and B stand for full paths and cut fragments. -/
structure Parts (s h : ℕ) where
  g : ZMod (2*h)
  U : Fin (s+1) → ZMod (2*h)
  V : Fin (s+1) → ZMod (2*h)
  Q : Fin (s+1) → List (ZMod (2*h))
  B : Fin (s+1) → List (ZMod (2*h))
  unit : ∀ x : ZMod (2*h), ∃ n : ℕ, n • g = x
  nz : g ≠ 0
  first : U 0 = 0
  last : V (Fin.last s) = g
  qlen : ∀ i, (Q i).length = 2*h
  qall : ∀ i x, x ∈ Q i
  qhead : ∀ i, (Q i).head? = some (U i)
  qend : ∀ i, (Q i).getLast? = some (V i)
  blen : ∑ i, (B i).length = 2*h
  ball : ∀ x, ∃ i, x ∈ B i
  bhead : ∀ i, (B i).head? = some (U i)
  bend : ∀ i, (B i).getLast? = some (V (i+1))
  cover : ∀ x y, x ≠ y → (∃ i, Edge x y (Q i)) ∨
    ∃ (i : Fin (s+1)) (t : ZMod (2*h)), t ≠ 0 ∧ Edge x y ((B i).map (· + t))

end DBRows

/-! Choosing the cuts for the expanded rows. We keep the last cut coprime
to the full modulus, in addition to the condition on each odd step. -/

namespace DBRows
namespace AC

open Finset

/-- Admissible cuts strictly before the designated endpoint. -/
def prior (h g : ℕ) : Finset ℕ :=
  (range g).filter fun a => Nat.Coprime (2 * a + 1) (2 * h)

/-- A small totient forces a small modulus. In a prime multiplication
`p * a`, both totients divide that of the product. This bounds `p` by 12
and (inductively) `a` by 30. Check the two totient formulas in this range. -/
lemma small_totient (n : ℕ) : n.totient < 12 → n ≤ 30 := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro h
    by_cases ha : a = 0
    · simp [ha]
    have hpos := Nat.totient_pos.mpr (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero ha))
    have hpa := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd (Nat.dvd_mul_right p a))
    rw [Nat.totient_prime hp] at hpa
    have hap := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd (Nat.dvd_mul_left a p))
    have ha' := ih (lt_of_le_of_lt hap h)
    have step : ∀ a : Fin 31, ∀ p : Fin 13, 2 ≤ p.val →
        (if p.val ∣ a.val then p.val else p.val - 1) * a.val.totient < 12 →
        p.val * a.val ≤ 30 := by decide
    apply step ⟨a, by omega⟩ ⟨p, by omega⟩ hp.two_le
    change (if p ∣ a then p else p - 1) * a.totient < 12
    split
    · rwa [← Nat.totient_mul_of_prime_of_dvd hp ‹p ∣ a›]
    · rwa [← Nat.totient_mul_of_prime_of_not_dvd hp ‹¬p ∣ a›]

/-- Every reduced residue is an odd step of an earlier cut or its reflection. -/
lemma reflection {h g : ℕ} (hg : h ≤ 2 * g) :
    (2 * h).totient ≤ 2 * (prior h g).card := by
  let U := prior h g
  have cover : (range (2 * h)).filter (Nat.Coprime (2 * h)) ⊆
      U.image (fun a => 2 * a + 1) ∪ U.image (fun a => 2 * h - (2 * a + 1)) := by
    intro n hn
    obtain ⟨hn, hc⟩ := mem_filter.mp hn
    replace hn := mem_range.mp hn
    obtain ⟨a, rfl⟩ := Nat.coprime_two_left.mp hc.coprime_mul_right
    apply mem_union.mpr
    by_cases ha : a < g
    · exact Or.inl (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr ha, hc.symm⟩, rfl⟩)
    · have hr := (Nat.coprime_self_sub_left hn.le).mpr hc.symm
      rw [show 2 * h - (2 * a + 1) = 2 * (h - 1 - a) + 1 by omega] at hr
      exact Or.inr (mem_image.mpr ⟨h - 1 - a,
        mem_filter.mpr ⟨mem_range.mpr (by omega), hr⟩, by omega⟩)
  rw [Nat.totient_eq_card_coprime, two_mul (prior h g).card]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

/-- Below modulus 32 we can check the rank of the endpoint directly. -/
lemma six_before {h g : ℕ} (hh : 10 ≤ h) (hg : h ≤ 2 * g) (hgh : g < h)
    (hu : Nat.Coprime g (2 * h)) (hc : Nat.Coprime (2 * g + 1) (2 * h)) :
    6 ≤ (prior h g).card := by
  by_cases ht : (2 * h).totient < 12
  · have hm := small_totient _ ht
    have small : ∀ h g : Fin 16, 10 ≤ h.val → h.val ≤ 2 * g.val → g.val < h.val →
        Nat.Coprime g.val (2 * h.val) → Nat.Coprime (2 * g.val + 1) (2 * h.val) →
        6 ≤ (prior h g).card := by decide
    exact small ⟨h, by omega⟩ ⟨g, by omega⟩ hh hg hgh hu hc
  · have := reflection hg
    omega

/-- In the case `h = 7*t`, both numbers we test are minus one modulo `2*t`. -/
lemma unit_seven {g t : ℕ} (hd : 2 * t ∣ g + 1) (h7 : ¬7 ∣ g) :
    Nat.Coprime g (2 * (7 * t)) := by
  have hc : Nat.Coprime g (g + 1) := by simp
  rw [mul_left_comm]
  exact (Nat.prime_seven.coprime_iff_not_dvd.mpr h7).symm.mul_right (hc.of_dvd_right hd)

/-- Choose an admissible unit in the upper half of the interval. -/
lemma endpoint {h : ℕ} (hh : 10 ≤ h) :
    ∃ g, h ≤ 2 * g ∧ g < h ∧ Nat.Coprime g (2 * h) ∧ Nat.Coprime (2 * g + 1) (2 * h) := by
  by_cases he : 2 ∣ h
  · refine ⟨h - 1, by omega, by omega, ?_, ?_⟩
    · refine (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).mul_right ?_
      exact (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
    · rw [show 2 * (h - 1) + 1 = 2 * h - 1 by omega]
      exact (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  by_cases h7 : 7 ∣ h
  · obtain ⟨t, rfl⟩ := h7
    -- The argument for multiples of seven works for either parity.
    clear he
    -- The four coefficients 4, 8, 6, 12 are distinct modulo seven.
    have tests : (¬7 ∣ 4 * t - 1) ∧ (¬7 ∣ 2 * (4 * t - 1) + 1) ∨
        (¬7 ∣ 6 * t - 1) ∧ (¬7 ∣ 2 * (6 * t - 1) + 1) := by omega
    rcases tests with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨4 * t - 1, by omega, by omega,
        unit_seven ⟨2, by omega⟩ h₁, unit_seven ⟨4, by omega⟩ h₂⟩
    · exact ⟨6 * t - 1, by omega, by omega,
        unit_seven ⟨3, by omega⟩ h₁, unit_seven ⟨6, by omega⟩ h₂⟩
  · refine ⟨h - 4, by omega, by omega, ?_, ?_⟩
    · have h2 : Nat.Coprime 2 h := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
      refine (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).mul_right ?_
      exact (Nat.coprime_self_sub_left (by omega)).mpr (h2.pow_left 2)
    · rw [show 2 * (h - 4) + 1 = 2 * h - 7 by omega]
      apply (Nat.coprime_self_sub_left (by omega)).mpr
      exact (show Nat.Coprime 7 2 by decide).mul_right
        (Nat.prime_seven.coprime_iff_not_dvd.mpr h7)

end AC

open Finset in
/-- Select the requested number of cuts, retaining zero and the marked endpoint. -/
theorem cuts {s h : ℕ} (hs : s = 6 ∨ s = 7) (hh : 10 ≤ h) :
    ∃ a : Fin s → ℕ, StrictMono a ∧ (∀ i, a i < h) ∧ (∀ i, i.val = 0 → a i = 0) ∧
      (∀ i, Nat.Coprime (2 * a i + 1) (2 * h)) ∧
      (∀ i, i.val + 1 = s → Nat.Coprime (a i) (2 * h)) := by
  obtain ⟨g, hg, hgh, hu, hc⟩ := AC.endpoint hh
  have hrank := AC.six_before hh hg hgh hu hc
  let U := insert g (AC.prior h g)
  have hends : ({0, g} : Finset ℕ) ⊆ U := by
    simp [insert_subset_iff, U, AC.prior, show 0 < g by omega]
  have hmin : ({0, g} : Finset ℕ).card ≤ s :=
    (card_insert_le _ _).trans (by rw [card_singleton]; omega)
  have hmax : s ≤ U.card := by
    have hnot : g ∉ AC.prior h g := by simp [AC.prior]
    unfold U
    rw [card_insert_of_notMem hnot]
    omega
  obtain ⟨T, hkeep, hsub, hcard⟩ := exists_subsuperset_card_eq hends hmin hmax
  have hzero : 0 ∈ T := hkeep (by simp)
  have hlast : g ∈ T := hkeep (by simp)
  have hmem (x : ℕ) (hx : x ∈ T) : x ≤ g ∧ Nat.Coprime (2 * x + 1) (2 * h) := by
    rcases mem_insert.mp (hsub hx) with rfl | hx'
    · exact ⟨le_rfl, hc⟩
    · obtain ⟨hxg, hxc⟩ := mem_filter.mp hx'
      exact ⟨(mem_range.mp hxg).le, hxc⟩
  have htop : T.max' ⟨g, hlast⟩ = g :=
    le_antisymm (T.max'_le _ g fun x hx => (hmem x hx).1) (T.le_max' g hlast)
  have hspos : 0 < s := by omega
  refine ⟨T.orderEmbOfFin hcard, (T.orderEmbOfFin hcard).strictMono, ?_, ?_, ?_, ?_⟩
  · intro i
    exact lt_of_le_of_lt (hmem _ (T.orderEmbOfFin_mem hcard i)).1 hgh
  · intro i hi
    rw [show i = ⟨0, hspos⟩ from Fin.ext hi, orderEmbOfFin_zero hcard hspos]
    exact Nat.eq_zero_of_le_zero (T.min'_le 0 hzero)
  · intro i
    exact (hmem _ (T.orderEmbOfFin_mem hcard i)).2
  · intro i hi
    rw [show i = ⟨s - 1, by omega⟩ from Fin.ext (show i.val = s - 1 by omega),
      orderEmbOfFin_last hcard hspos, htop]
    exact hu

end DBRows

/-! The path system for the new letters. A zigzag supplies an edge of each
nonzero difference. At a cut we complete that edge to a cycle with constant
step. Away from cuts we use translates of the fragments. -/

namespace DBRows
namespace PT

variable {A : Type} {n s h : ℕ}

lemma map_edge {x y : A} {l : List A} (f : A → A) (e : Edge x y l) :
    Edge (f x) (f y) (l.map f) := by
  obtain ⟨a, b, rfl⟩ := e
  exact ⟨a.map f, b.map f, by simp⟩

/-- Values of a sequence at positions in the half-open interval [l,r). -/
def segment (f : ℕ → A) (l r : ℕ) : List A :=
  (List.range (r - l)).map fun k => f (l + k)

lemma segment_length (f : ℕ → A) (l r : ℕ) :
    (segment f l r).length = r - l := by simp [segment]

lemma segment_head (f : ℕ → A) {l r : ℕ} (h : l < r) :
    (segment f l r).head? = some (f l) := by
  simp [segment, List.head?_range, (Nat.sub_pos_of_lt h).ne']

lemma segment_end (f : ℕ → A) {l r : ℕ} (h : l < r) :
    (segment f l r).getLast? = some (f (r - 1)) := by
  simp [segment, List.getLast?_range, (Nat.sub_pos_of_lt h).ne',
    show l + (r - l - 1) = r - 1 by omega]

lemma segment_mem (f : ℕ → A) {l r j : ℕ} (hl : l ≤ j) (hr : j < r) :
    f j ∈ segment f l r :=
  List.mem_map.mpr ⟨j - l, List.mem_range.mpr (by omega), congrArg f (Nat.add_sub_of_le hl)⟩

lemma segment_edge (f : ℕ → A) {l r j : ℕ} (hl : l ≤ j) (hr : j + 1 < r) :
    Edge (f j) (f (j + 1)) (segment f l r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  let xs := segment f l r
  have h₁ : k + 1 < xs.length := by rw [segment_length]; omega
  have h₀ : k < xs.length := by omega
  refine ⟨xs.take k, xs.drop (k + 1 + 1), ?_⟩
  calc
    xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
    _ = _ := by
      rw [List.drop_eq_getElem_cons h₀, List.drop_eq_getElem_cons h₁]
      simp only [xs, segment, List.getElem_map, List.getElem_range, Nat.add_assoc]

/-- The alternating sequence 0, -1, 1, -2, 2, ... -/
def zig (n j : ℕ) : ZMod n :=
  if j % 2 = 0 then ↑(j / 2) else -↑(j / 2 + 1)

lemma zig_even (n a : ℕ) : zig n (2 * a) = a := by
  rw [zig, if_pos (by omega), show 2 * a / 2 = a by omega]

lemma zig_odd (n a : ℕ) : zig n (2 * a + 1) = -↑(a + 1 : ℕ) := by
  rw [zig, if_neg (by omega), show (2 * a + 1) / 2 = a by omega]

/-- Difference of the arc cut after the letter a. -/
def step (n a : ℕ) : ZMod n := -↑(2 * a + 1 : ℕ)

lemma odd_step (n a : ℕ) : zig n (2 * a + 1) - zig n (2 * a) = step n a := by
  rw [zig_odd, zig_even, step, show 2 * a + 1 = a + 1 + a by omega,
    Nat.cast_add (a + 1) a, neg_add, sub_eq_add_neg]

lemma even_step (n a : ℕ) :
    zig n (2 * a + 1 + 1) - zig n (2 * a + 1) = ↑(2 * a + 1 + 1 : ℕ) := by
  rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, zig_even, zig_odd, sub_neg_eq_add,
    two_mul, Nat.cast_add (a + 1) (a + 1)]

lemma neg_cast {a b : ℕ} (he : a + b = n) : -(a : ZMod n) = b := by
  rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, he, ZMod.natCast_self]

lemma zig_all [NeZero (2 * h)] (x : ZMod (2 * h)) :
    ∃ j < 2 * h, zig (2 * h) j = x := by
  have hx := x.val_lt
  by_cases hx' : x.val < h
  · exact ⟨2 * x.val, by omega, (zig_even _ _).trans x.natCast_zmod_val⟩
  · refine ⟨2 * (2 * h - x.val - 1) + 1, by omega, ?_⟩
    rw [zig_odd, neg_cast (b := x.val) (by omega), ZMod.natCast_zmod_val]

/-- Even differences occur as positive steps. For an odd difference d, use
the negative step of magnitude 2h - d. -/
lemma zig_diff [NeZero (2 * h)] (d : ZMod (2 * h)) (hd : d ≠ 0) :
    ∃ j, j + 1 < 2 * h ∧ zig (2 * h) (j + 1) - zig (2 * h) j = d := by
  have hlt := d.val_lt
  have hn := mt (ZMod.val_eq_zero d).mp hd
  rcases Nat.mod_two_eq_zero_or_one d.val with he | he
  · let a := d.val / 2 - 1
    refine ⟨2 * a + 1, by omega, ?_⟩
    rw [even_step, show 2 * a + 1 + 1 = d.val by omega, ZMod.natCast_zmod_val]
  · let a := (2 * h - d.val) / 2
    refine ⟨2 * a, by omega, ?_⟩
    rw [odd_step, step, neg_cast (b := d.val) (by omega), ZMod.natCast_zmod_val]

/-- Begin just after the cut and end at a. A unit step visits every residue. -/
def walk (n a j : ℕ) : ZMod n := a + (↑(j + 1 : ℕ) * step n a)

lemma walk_start (n a : ℕ) : walk n a 0 = zig n (2 * a + 1) := by
  rw [walk, Nat.cast_one, one_mul, ← odd_step, zig_even, add_sub_cancel]

lemma walk_end [NeZero n] (a : ℕ) : walk n a (n - 1) = a := by
  rw [walk, Nat.sub_one_add_one (NeZero.ne n), ZMod.natCast_self, zero_mul, add_zero]

lemma walk_step (n a j : ℕ) : walk n a (j + 1) = walk n a j + step n a := by
  rw [walk, walk, Nat.cast_succ (j + 1), add_mul, one_mul, add_assoc]

lemma solve_mul {d : ZMod n} (hu : IsUnit d) (x : ZMod n) : ∃ z, z * d = x :=
  ⟨x * d⁻¹, by rw [mul_assoc, ZMod.inv_mul_of_unit d hu, mul_one]⟩

lemma walk_all [NeZero n] {a : ℕ} (hc : Nat.Coprime (2 * a + 1) n) (x : ZMod n) :
    ∃ j < n, walk n a j = x := by
  have hu : IsUnit (step n a) := ((ZMod.isUnit_iff_coprime _ _).mpr hc).neg
  obtain ⟨z, hz⟩ := solve_mul hu (x - a)
  refine ⟨(z - 1).val, ZMod.val_lt _, ?_⟩
  rw [walk, Nat.cast_succ, ZMod.natCast_zmod_val, sub_add_cancel, hz, add_sub_cancel]

/-- The only missing edge of this difference is the closing edge out of a. -/
lemma walk_edge [NeZero n] {a : ℕ} (hc : Nat.Coprime (2 * a + 1) n) {x y : ZMod n}
    (hd : step n a = y - x) (hx : x ≠ a) :
    Edge x y (segment (walk n a) 0 n) := by
  obtain ⟨j, hj, he⟩ := walk_all hc x
  have hj' : j + 1 < n := by
    by_contra hn
    rw [show j = n - 1 by omega, walk_end] at he
    exact hx he.symm
  have e := segment_edge (walk n a) (Nat.zero_le j) hj'
  rwa [walk_step, he, hd, add_sub_cancel] at e

/-- Left endpoints of the fragments, with 0 before all the cuts. -/
def lo (a : Fin s → ℕ) : Fin (s + 1) → ℕ :=
  Fin.cases 0 fun k => 2 * a k + 1

/-- Exclusive right endpoints, with n after all the cuts. -/
def hi (n : ℕ) (a : Fin s → ℕ) : Fin (s + 1) → ℕ :=
  Fin.lastCases n fun k => lo a k.succ

lemma lo_mono {a : Fin s → ℕ} (hm : StrictMono a) : StrictMono (lo a) := by
  intro i j hij
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i hij).elim
  | succ k =>
    cases i using Fin.cases with
    | zero => simp [lo]
    | succ l =>
      have := hm (Fin.succ_lt_succ_iff.mp hij)
      simp only [lo, Fin.cases_succ]
      omega

lemma bounds [NeZero (2 * h)] {a : Fin s → ℕ} (hm : StrictMono a) (ha : ∀ k, a k < h)
    (i : Fin (s + 1)) : lo a i < hi (2 * h) a i := by
  cases i using Fin.lastCases with
  | last =>
    rw [hi, Fin.lastCases_last]
    suffices ∀ j, lo a j < 2 * h from this (Fin.last s)
    intro j
    cases j using Fin.cases with
    | zero => exact NeZero.pos (2 * h)
    | succ k =>
      rw [lo, Fin.cases_succ]
      have := ha k
      omega
  | cast k =>
    rw [hi, Fin.lastCases_castSucc]
    exact lo_mono hm Fin.castSucc_lt_succ

/-- If no fragment contains j, every successive boundary is at most j. -/
lemma locate (a : Fin s → ℕ) {j : ℕ} (hj : j < n) :
    ∃ i, lo a i ≤ j ∧ j < hi n a i := by
  by_contra hn
  have next (i) (h : lo a i ≤ j) : hi n a i ≤ j :=
    le_of_not_gt fun he => hn ⟨i, h, he⟩
  have left (i : Fin (s + 1)) : lo a i ≤ j := by
    induction i using Fin.induction with
    | zero => exact Nat.zero_le j
    | succ k ih => simpa only [hi, Fin.lastCases_castSucc] using next _ ih
  have hl := next _ (left (Fin.last s))
  rw [hi, Fin.lastCases_last] at hl
  exact hj.not_ge hl

lemma cut_at {a : Fin s → ℕ} {i : Fin (s + 1)} {j : ℕ} (hj : j + 1 < n)
    (he : j + 1 = hi n a i) : ∃ k, j = 2 * a k := by
  cases i using Fin.lastCases with
  | last =>
    rw [hi, Fin.lastCases_last] at he
    exact (hj.ne he).elim
  | cast k =>
    rw [hi, Fin.lastCases_castSucc, lo, Fin.cases_succ] at he
    exact ⟨k, Nat.succ.inj he⟩

def fragment (n : ℕ) (a : Fin s → ℕ) (i : Fin (s + 1)) : List (ZMod n) :=
  segment (zig n) (lo a i) (hi n a i)

/-- Summing length + left endpoint = right endpoint cancels all interior cuts. -/
lemma total_length {a : Fin s → ℕ} (hp : ∀ i, lo a i < hi n a i) :
    ∑ i, (fragment n a i).length = n := by
  have hs : (∑ i, (fragment n a i).length) + ∑ i, lo a i = ∑ i, hi n a i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fragment, segment_length, Nat.sub_add_cancel (hp i).le]
  rw [Fin.sum_univ_succ (lo a), Fin.sum_univ_castSucc (hi n a)] at hs
  simp only [hi, Fin.lastCases_castSucc, Fin.lastCases_last, lo, Fin.cases_zero,
    Fin.cases_succ, zero_add] at hs
  omega

/-- The full paths, indexed first by the zigzag and then by the cuts. -/
def route (n : ℕ) (a : Fin s → ℕ) : Fin (s + 1) → ℕ → ZMod n :=
  Fin.cases (zig n) fun k => walk n (a k)

lemma route_start (n : ℕ) (a : Fin s → ℕ) (i : Fin (s + 1)) :
    zig n (lo a i) = route n a i 0 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ k => rw [route, Fin.cases_succ, walk_start, lo, Fin.cases_succ]

lemma route_end [NeZero n] (a : Fin s → ℕ) (i : Fin (s + 1)) :
    zig n (hi n a i - 1) = route n a (i + 1) (n - 1) := by
  cases i using Fin.lastCases with
  | last => rw [hi, Fin.lastCases_last, Fin.last_add_one, route, Fin.cases_zero]
  | cast k =>
    rw [hi, Fin.lastCases_castSucc, lo, Fin.cases_succ, Nat.add_sub_cancel, zig_even,
      Fin.coeSucc_eq_succ, route, Fin.cases_succ, walk_end]

lemma route_all [NeZero (2 * h)] {a : Fin s → ℕ}
    (hc : ∀ k, Nat.Coprime (2 * a k + 1) (2 * h)) (i : Fin (s + 1)) (x : ZMod (2 * h)) :
    ∃ j < 2 * h, route (2 * h) a i j = x := by
  cases i using Fin.cases with
  | zero => exact zig_all x
  | succ k =>
    rw [route, Fin.cases_succ]
    exact walk_all (hc k) x

/-- Start with the zigzag edge of the desired difference. Its translate is
either the edge itself, a translated fragment edge, or an edge of a cut path. -/
lemma cover [NeZero (2 * h)] {a : Fin s → ℕ}
    (hc : ∀ k, Nat.Coprime (2 * a k + 1) (2 * h)) (x y : ZMod (2 * h)) (hne : x ≠ y) :
    (∃ i, Edge x y (segment (route (2 * h) a i) 0 (2 * h))) ∨
      ∃ i t, t ≠ 0 ∧ Edge x y ((fragment (2 * h) a i).map (· + t)) := by
  obtain ⟨j, hj, hd⟩ := zig_diff (y - x) (sub_ne_zero.mpr hne.symm)
  let t := x - zig (2 * h) j
  have hx : zig (2 * h) j + t = x := add_sub_cancel _ _
  have hy : zig (2 * h) (j + 1) + t = y := by
    dsimp [t]
    rw [← add_sub_assoc, add_comm, add_sub_assoc, hd, add_sub_cancel]
  by_cases ht : t = 0
  · rw [ht, add_zero] at hx hy
    have e := segment_edge (zig (2 * h)) (Nat.zero_le j) hj
    rw [hx, hy] at e
    exact Or.inl ⟨0, e⟩
  obtain ⟨i, hl, hr⟩ := locate a (show j < 2 * h by omega)
  by_cases hstay : j + 1 < hi (2 * h) a i
  · have e := map_edge (· + t) (segment_edge (zig (2 * h)) hl hstay)
    rw [hx, hy] at e
    exact Or.inr ⟨i, t, ht, e⟩
  obtain ⟨k, hk⟩ := cut_at hj (show j + 1 = hi (2 * h) a i by omega)
  rw [hk, odd_step] at hd
  have hx' : x ≠ (a k : ZMod (2 * h)) := by
    apply sub_ne_zero.mp
    simpa only [t, hk, zig_even] using ht
  refine Or.inl ⟨k.succ, ?_⟩
  rw [route, Fin.cases_succ]
  exact walk_edge (hc k) hd hx'

end PT

open PT in
/-- The new-letter paths and fragments with a generating last endpoint. -/
theorem parts {s h : ℕ} (hs : s = 6 ∨ s = 7) (hh : 10 ≤ h) : Nonempty (Parts s h) := by
  obtain ⟨a, hm, ha, _, hc, hg⟩ := cuts hs hh
  have : NeZero (2 * h) := ⟨by omega⟩
  have : Fact (1 < 2 * h) := ⟨by omega⟩
  -- The last cut gives the generator and its path occupies slot s.
  let k : Fin s := ⟨s - 1, by omega⟩
  have klast : k.val + 1 = s := by simp only [k]; omega
  have hu : IsUnit (a k : ZMod (2 * h)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hg k klast)
  have hp := bounds hm ha
  refine ⟨{
    g := a k
    U := fun i => route (2 * h) a i 0
    V := fun i => route (2 * h) a i (2 * h - 1)
    Q := fun i => segment (route (2 * h) a i) 0 (2 * h)
    B := fragment (2 * h) a
    unit := ?_
    nz := hu.ne_zero
    first := ?_
    last := ?_
    qlen := ?_
    qall := ?_
    qhead := fun i => segment_head _ (NeZero.pos (2 * h))
    qend := fun i => segment_end _ (NeZero.pos (2 * h))
    blen := total_length hp
    ball := ?_
    bhead := ?_
    bend := ?_
    cover := cover hc
  }⟩
  · intro x
    obtain ⟨z, hz⟩ := solve_mul hu x
    exact ⟨z.val, by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, hz]⟩
  · change zig (2 * h) 0 = 0
    simp [zig]
  · rw [show Fin.last s = k.succ from Fin.ext klast.symm, route, Fin.cases_succ, walk_end]
  · intro i
    rw [segment_length, Nat.sub_zero]
  · intro i x
    obtain ⟨j, hj, rfl⟩ := route_all hc i x
    exact segment_mem _ (Nat.zero_le j) hj
  · intro x
    obtain ⟨j, hj, rfl⟩ := zig_all x
    obtain ⟨i, hl, hr⟩ := locate a hj
    exact ⟨i, segment_mem _ hl hr⟩
  · intro i
    rw [fragment, segment_head _ (hp i), route_start]
  · intro i
    rw [fragment, segment_end _ (hp i), route_end]

end DBRows

namespace DBRows.Expand
open Sum

variable {s h : ℕ}

/-- A template with a hole in each row. Index by the path that goes
    into that hole. The retained letters are numbered consecutively.
    Index zero starts at a hole. The row starting with inc ends at one. -/
structure Seed (s : ℕ) where
  pre : Fin (s+1) → List (Fin s)
  post : Fin (s+1) → List (Fin s)
  idx : Fin s → Fin (s+1)
  inc : Fin s
  nxt : Fin s → Fin s
  b : Fin s → Fin s
  order : Fin (s+1) → Fin (s+1)

structure Seed.Valid [NeZero s] (C : Seed s) : Prop where
  distinct : (0 : Fin s) ≠ 1
  n0 : C.nxt 0 = 1
  n1 : C.nxt 1 = 0
  bij : ∀ y, ∃ x, C.nxt x = y
  idxall : ∀ i, i = 0 ∨ ∃ x, C.idx x = i
  first : C.pre 0 = []
  last : (C.post 0).getLast? = some (C.nxt C.inc)
  starts : ∀ x, (C.pre (C.idx x)).head? = some x
  ends : ∀ x, x ≠ C.inc → (C.post (C.idx x)).getLast? = some (C.nxt x)
  hole : C.idx C.inc = Fin.last s ∧ C.post (Fin.last s) = []
  len : ∀ i, (C.pre i).length + (C.post i).length = s
  all : ∀ i x, x ∈ C.pre i ∨ x ∈ C.post i
  pairs : ∀ x y, x ≠ y → ∃ i, [x,y] <:+: C.pre i ∨ [x,y] <:+: C.post i
  allb : ∀ x, ∃ j, C.b j = x
  allord : ∀ i, ∃ j, C.order j = i
  fst : C.order 0 = 0
  lst : C.order (Fin.last s) + 1 = Fin.last s
  before : ∀ j, (C.pre (C.order j.succ)).getLast? = some (C.b j)
  after : ∀ j, (C.post (C.order j.castSucc + 1)).head? = some (C.b j)
  d : ∀ x, (x = 0 ∨ x = 1) → x ≠ C.inc ∧
    let ys := C.post (C.idx x)
    ys = ys.take (ys.length - 2) ++ [2,C.nxt x]

def seed6 : Seed 6 where
  pre := ![[], [5,0], [1], [0,5,4], [4,1,0,3], [2,4,5], [3,5,1,4,0,2]]
  post := ![[1,5,2,3,0,4], [4,3,1,2], [5,3,4,2,0], [3,2,1], [2,5], [0,1,3], []]
  idx := ![3, 2, 5, 6, 4, 1]
  inc := 3
  nxt := ![1, 0, 3, 4, 5, 2]
  b := ![4, 2, 1, 3, 0, 5]
  order := ![0, 3, 6, 2, 4, 1, 5]

theorem valid6 : seed6.Valid := by constructor <;> decide +kernel

def seed7 : Seed 7 where
  pre := ![[], [4,6,3,1], [3,6,2], [6,0,5,3], [5,1,3,0,4], [1,5], [0,6], [2,3,4,5,6,1,0]]
  post := ![[1,6,5,2,4,0,3], [0,2,5], [5,0,1,4], [4,1,2], [2,6], [6,4,3,2,0], [3,5,4,2,1], []]
  idx := ![6, 5, 7, 2, 1, 4, 3]
  inc := 2
  nxt := ![1, 0, 3, 4, 5, 6, 2]
  b := ![0, 1, 5, 3, 2, 4, 6]
  order := ![0, 7, 1, 5, 3, 2, 4, 6]

theorem valid7 : seed7.Valid := by constructor <;> decide +kernel

end DBRows.Expand

namespace DBRows.Expand
open Sum

variable {s h : ℕ}
variable {C : Seed s} {p : Parts s h}

abbrev Letters (s h : ℕ) := Fin s ⊕ ZMod (2*h)

/-- A path replacing the missing symbol in an original row. -/
def special (C : Seed s) (p : Parts s h) (i : Fin (s+1)) : List (Letters s h) :=
  (C.pre i).map inl ++ (p.Q i).map inr ++ (C.post i).map inl

def piece (C : Seed s) (p : Parts s h) (t : ZMod (2*h)) (j : Fin (s+1)) : List (Letters s h) :=
  ((p.B (C.order j)).map (· + t)).map inr

def sep (C : Seed s) (h : ℕ) (j : Fin (s+1)) : List (Letters s h) :=
  Fin.lastCases (motive := fun _ => List (Letters s h)) [] (fun i => [inl (C.b i)]) j

def block (C : Seed s) (p : Parts s h) (t : ZMod (2*h)) (j : Fin (s+1)) :=
  piece C p t j ++ sep C h j

/-- Translate the fragments together, interleaving the retained letters. -/
def inserted (C : Seed s) (p : Parts s h) (t : ZMod (2*h)) :=
  (List.ofFn (block C p t)).flatten

def next (C : Seed s) (p : Parts s h) : Letters s h → Letters s h
  | inl x => if x = C.inc then inr p.g else inl (C.nxt x)
  | inr t => if t = 0 then inl (C.nxt C.inc) else inr (t + p.g)

def row (C : Seed s) (p : Parts s h) : Letters s h → List (Letters s h)
  | inl x => special C p (C.idx x)
  | inr t => if t = 0 then special C p 0 else inserted C p t

def rows [NeZero s] (C : Seed s) (p : Parts s h) : Rows (Letters s h) where
  u := inl 0
  v := inl 1
  p := inl 2
  next := next C p
  row := row C p

theorem sep_early (C : Seed s) (h : ℕ) (j : Fin s) :
    sep C h j.castSucc = [inl (C.b j)] := by simp [sep]

theorem sep_late (C : Seed s) (h : ℕ) :
    sep C h (Fin.last s) = [] := by simp [sep]

theorem boundary {A : Type} {x y : A} {l r : List A}
    (hx : l.getLast? = some x) (hy : r.head? = some y) : [x,y] <:+: l ++ r := by
  obtain ⟨a,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨b,rfl⟩ := List.head?_eq_some_iff.mp hy
  exact ⟨a,b,by simp⟩

theorem edge_iff {A : Type} {x y : A} {l : List A} : Edge x y l ↔ [x,y] <:+: l := by
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b,by simp⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b,by simp⟩

theorem together {A : Type} (f : Fin (s+1) → List A) (j : Fin s) :
    f j.castSucc ++ f j.succ <:+: (List.ofFn f).flatten := by
  have q : [f j.castSucc,f j.succ] <:+: List.ofFn f := by
    let l := List.ofFn f
    have h₁ : j.val < l.length := by simp [l]
    have h₂ : j.val + 1 < l.length := by simp [l]
    refine ⟨l.take j.val, l.drop (j.val + 1 + 1), ?_⟩
    change _ = l
    conv_rhs => rw [← List.take_append_drop j.val l, List.drop_eq_getElem_cons h₁, List.drop_eq_getElem_cons h₂]
    simp only [l,List.getElem_ofFn,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using q.flatten

theorem contained (C : Seed s) (p : Parts s h) (t : ZMod (2*h)) (j : Fin (s+1)) :
    piece C p t j <:+: inserted C p t := by
  have mem : block C p t j ∈ List.ofFn (block C p t) := List.mem_ofFn.mpr ⟨j,rfl⟩
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  unfold inserted
  rw [e,List.flatten_append,List.flatten_cons]
  apply List.IsInfix.trans _ List.infix_append_right
  apply List.IsInfix.trans _ List.infix_append_left
  exact List.infix_append_left

theorem piece_start (C : Seed s) (p : Parts s h) (t : ZMod (2*h)) (j : Fin (s+1)) :
    (piece C p t j).head? = some (inr (p.U (C.order j) + t)) := by
  simp only [piece,List.head?_map,p.bhead,Option.map_some]

theorem piece_end (C : Seed s) (p : Parts s h) (t : ZMod (2*h)) (j : Fin (s+1)) :
    (piece C p t j).getLast? = some (inr (p.V (C.order j + 1) + t)) := by
  simp only [piece,List.getLast?_map,p.bend,Option.map_some]

variable [NeZero s]

theorem special_used (g : C.Valid) (p : Parts s h) (i : Fin (s+1)) :
    ∃ x, row C p x = special C p i := by
  rcases g.idxall i with rfl|⟨x,rfl⟩
  · exact ⟨inr 0,by simp [row]⟩
  · exact ⟨inl x,rfl⟩

theorem insert_len (g : C.Valid) (p : Parts s h) (t : ZMod (2*h)) :
    (inserted C p t).length = s + 2*h := by
  let e := Equiv.ofBijective C.order (Finite.surjective_iff_bijective.mp g.allord)
  have sums : ∑ j, (p.B (C.order j)).length = 2*h :=
    (Equiv.sum_comp e (fun i => (p.B i).length)).trans p.blen
  have rest : ∑ j, (sep C h j).length = s := by
    rw [Fin.sum_univ_castSucc]
    simp only [sep_early,sep_late,List.length_singleton,List.length_nil]
    simp
  rw [inserted,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply, block, piece,List.length_append,List.length_map,Finset.sum_add_distrib,
    sums,rest,add_comm (2*h)]

theorem insert_start (g : C.Valid) (p : Parts s h) (t : ZMod (2*h)) :
    (inserted C p t).head? = some (inr t) := by
  rw [inserted,List.ofFn_succ,List.flatten_cons,block,List.head?_append,List.head?_append,piece_start,
    g.fst,p.first,zero_add]
  rfl

theorem insert_end (g : C.Valid) (p : Parts s h) (t : ZMod (2*h)) :
    (inserted C p t).getLast? = some (inr (t+p.g)) := by
  rw [inserted,List.ofFn_succ',List.concat_eq_append,List.flatten_append,
    List.flatten_cons,List.flatten_nil,List.append_nil,block,sep_late,List.append_nil,
    List.getLast?_append,piece_end,g.lst,p.last,add_comm p.g]
  rfl

theorem insert_all (g : C.Valid) (p : Parts s h) (t : ZMod (2*h)) (x : Letters s h) :
    x ∈ inserted C p t := by
  cases x with
  | inl y =>
    obtain ⟨j,rfl⟩ := g.allb y
    refine List.mem_flatten.mpr ⟨block C p t j.castSucc, List.mem_ofFn.mpr ⟨_,rfl⟩, ?_⟩
    simp [block,sep_early]
  | inr y =>
    obtain ⟨i,hi⟩ := p.ball (y-t)
    obtain ⟨j,rfl⟩ := g.allord i
    apply (contained C p t j).subset
    exact List.mem_map.mpr ⟨y,List.mem_map.mpr ⟨_,hi,sub_add_cancel _ _⟩,rfl⟩

end DBRows.Expand

namespace DBRows.Expand
open Sum

variable {s h : ℕ}
variable {C : Seed s} {p : Parts s h}

variable [NeZero s]

theorem old_pairs (g : C.Valid) (p : Parts s h) (x y : Fin s) (ne : x ≠ y) :
    ∃ v, Edge (inl x) (inl y) (row C p v) := by
  obtain ⟨i,hi⟩ := g.pairs x y ne
  obtain ⟨v,hv⟩ := special_used g p i
  refine ⟨v,edge_iff.mpr ?_⟩
  rw [hv,special]
  rcases hi with a|a
  · exact (a.map inl).trans (List.infix_append_left.trans List.infix_append_left)
  · exact (a.map inl).trans List.infix_append_right

theorem new_pairs (g : C.Valid) (p : Parts s h) (x y : ZMod (2*h)) (ne : x ≠ y) :
    ∃ v, Edge (inr x) (inr y) (row C p v) := by
  rcases p.cover x y ne with ⟨i,hi⟩|⟨i,t,ht,hi⟩
  · obtain ⟨v,hv⟩ := special_used g p i
    refine ⟨v,edge_iff.mpr ?_⟩
    rw [hv,special]
    exact ((edge_iff.mp hi).map inr).trans (List.infix_append _ _ _)
  · obtain ⟨j,rfl⟩ := g.allord i
    refine ⟨inr t,edge_iff.mpr ?_⟩
    rw [row,if_neg ht]
    exact ((edge_iff.mp hi).map inr).trans (contained C p t j)

/-- At translation zero an ordinary path supplies the pair. All other
    translations place the same initial letter after the same separator. -/
theorem entering (g : C.Valid) (p : Parts s h) (x : Fin s) (y : ZMod (2*h)) :
    ∃ v, Edge (inl x) (inr y) (row C p v) := by
  obtain ⟨j,rfl⟩ := g.allb x
  let i := C.order j.succ
  obtain ⟨t,ht⟩ : ∃ t, p.U i + t = y := ⟨y-p.U i,add_sub_cancel _ _⟩
  rw [← ht]
  by_cases tz : t = 0
  · obtain ⟨v,hv⟩ := special_used g p i
    refine ⟨v,edge_iff.mpr ?_⟩
    rw [hv,special,tz,add_zero]
    refine List.IsInfix.trans (boundary ?_ ?_) List.infix_append_left
    · rw [List.getLast?_map, g.before j]; rfl
    · rw [List.head?_map, p.qhead]; rfl
  · refine ⟨inr t, edge_iff.mpr ?_⟩
    rw [row,if_neg tz]
    refine List.IsInfix.trans (boundary ?_ ?_) (together (block C p t) j)
    · simp only [block,sep_early,List.getLast?_append,List.getLast?_singleton]; rfl
    · rw [block,List.head?_append,piece_start]; rfl

theorem leaving (g : C.Valid) (p : Parts s h) (x : ZMod (2*h)) (y : Fin s) :
    ∃ v, Edge (inr x) (inl y) (row C p v) := by
  obtain ⟨j,rfl⟩ := g.allb y
  let i := C.order j.castSucc + 1
  obtain ⟨t,ht⟩ : ∃ t, p.V i + t = x := ⟨x-p.V i,add_sub_cancel _ _⟩
  rw [← ht]
  by_cases tz : t = 0
  · obtain ⟨v,hv⟩ := special_used g p i
    refine ⟨v,edge_iff.mpr ?_⟩
    rw [hv,special,tz,add_zero]
    apply boundary
    · rw [List.getLast?_append, List.getLast?_map (l := p.Q i), p.qend]; rfl
    · rw [List.head?_map, g.after j]; rfl
  · refine ⟨inr t, edge_iff.mpr ?_⟩
    rw [row,if_neg tz]
    have mem : block C p t j.castSucc <:+: inserted C p t :=
      List.infix_append_left.trans (together (block C p t) j)
    apply List.IsInfix.trans _ mem
    rw [block,sep_early]
    exact boundary (piece_end _ _ _ _) rfl

theorem all_pairs (g : C.Valid) (p : Parts s h) (x y : Letters s h) (ne : x ≠ y) :
    ∃ v, Edge x y (row C p v) := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact old_pairs g p a b (fun e => ne (congrArg inl e))
    | inr b => exact entering g p a b
  | inr a =>
    cases y with
    | inl b => exact leaving g p a b
    | inr b => exact new_pairs g p a b (fun e => ne (congrArg inr e))

end DBRows.Expand

namespace DBRows.Expand
open Sum

variable {s h : ℕ}
variable {C : Seed s} {p : Parts s h}

variable [NeZero s]

theorem next_bij [NeZero (2*h)] (g : C.Valid) (p : Parts s h) :
    Function.Bijective (next C p) := by
  apply Finite.surjective_iff_bijective.mp
  rintro (y|y)
  · obtain ⟨x,rfl⟩ := g.bij y
    by_cases e : x = C.inc
    · exact ⟨inr 0, by simp [next,e]⟩
    · exact ⟨inl x, by simp [next,e]⟩
  · by_cases e : y = p.g
    · exact ⟨inl C.inc,by simp [next,e]⟩
    · exact ⟨inr (y-p.g),by rw [next,if_neg (sub_ne_zero.mpr e),sub_add_cancel]⟩

theorem row_len (g : C.Valid) (p : Parts s h) (x : Letters s h) :
    (row C p x).length = s + 2*h := by
  have aux (i : Fin (s+1)) : (special C p i).length = s + 2*h := by
    simp only [special,List.length_append,List.length_map,p.qlen]
    have := g.len i
    omega
  rcases x with a|t
  · exact aux _
  · rw [row]
    split
    · exact aux _
    · exact insert_len g p _

theorem row_all (g : C.Valid) (p : Parts s h) (x y : Letters s h) : y ∈ row C p x := by
  have aux (i : Fin (s+1)) : y ∈ special C p i := by
    cases y with
    | inl a =>
      rcases g.all i a with e|e
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem e))
      · exact List.mem_append_right _ (List.mem_map_of_mem e)
    | inr a =>
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (p.qall i a)))
  rcases x with a|t
  · exact aux _
  · rw [row]
    split
    · exact aux _
    · exact insert_all g p _ y

theorem row_start (g : C.Valid) (p : Parts s h) (x : Letters s h) :
    (row C p x).head? = some x := by
  rcases x with a|t
  · rw [row,special,List.head?_append,List.head?_append,List.head?_map,g.starts]; rfl
  · by_cases tz : t = 0
    · rw [row,if_pos tz,special,g.first,List.map_nil,List.nil_append,
        List.head?_append,List.head?_map,p.qhead,p.first,tz]
      rfl
    · rw [row,if_neg tz,insert_start g]

theorem row_end (g : C.Valid) (p : Parts s h) (x : Letters s h) :
    (row C p x).getLast? = some (next C p x) := by
  rcases x with a|t
  · rw [row,next,special]
    by_cases ha : a = C.inc
    · rw [if_pos ha,ha,g.hole.1,g.hole.2,List.map_nil,List.append_nil,
        List.getLast?_append,List.getLast?_map (l := p.Q _),p.qend,p.last]
      rfl
    · rw [if_neg ha,List.getLast?_append,List.getLast?_map,g.ends _ ha]
      rfl
  · by_cases tz : t = 0
    · rw [row,if_pos tz,next,if_pos tz,special,List.getLast?_append,List.getLast?_map,g.last]
      rfl
    · rw [row,if_neg tz,next,if_neg tz,insert_end g]

theorem last_D (g : C.Valid) (p : Parts s h) (x : Letters s h) (hx : (rows C p).D x) :
    ∃ w, row C p x = w ++ [inl 2,next C p x] := by
  have aux (a : Fin s) (ha : a = 0 ∨ a = 1) :
      ∃ w, row C p (inl a) = w ++ [inl 2,next C p (inl a)] := by
    obtain ⟨ne,e⟩ := g.d a ha
    let ys := C.post (C.idx a)
    refine ⟨(C.pre (C.idx a)).map inl ++ (p.Q (C.idx a)).map inr ++
      (ys.take (ys.length - 2)).map inl, ?_⟩
    rw [row,special,next,if_neg ne, e, List.map_append,List.append_assoc _ _ [_,_]]
    rfl
  rcases hx with rfl|rfl
  · exact aux _ (.inl rfl)
  · exact aux _ (.inr rfl)

/-- Everything that depends on the choice of contacts is isolated here. -/
structure Joins (C : Seed s) (p : Parts s h) : Prop where
  cross : ∃ x y, (rows C p).D x ∧ ¬(rows C p).D y ∧ Contact (row C p x) (row C p y)
  forward : ∃ x y, (rows C p).D x ∧ ¬(rows C p).D y ∧
    Offset (inl 2) (row C p x) (row C p y)
  sync : Sync (rows C p)

theorem expanded [NeZero (2*h)] (g : C.Valid) (j : Joins C p) :
    Good (s+2*h) (rows C p) := by
  refine ⟨?_, fun e => g.distinct (Sum.inl.inj e), ?_, ?_, next_bij g p, row_len g p,
    row_all g p, row_start g p, row_end g p, all_pairs g p, last_D g p, j.cross, j.forward, j.sync⟩
  · rw [Fintype.card_sum,Fintype.card_fin,ZMod.card]
  · change next C p (inl 0) = inl 1
    rw [next,if_neg (g.d 0 (.inl rfl)).1, g.n0]
  · change next C p (inl 1) = inl 0
    rw [next,if_neg (g.d 1 (.inr rfl)).1, g.n1]

end DBRows.Expand

namespace DBRows.Expand
open Sum

variable {s h : ℕ}
variable {C : Seed s} {p : Parts s h}

def pref (p : Parts s h) (i : Fin (s+1)) (a b : List (Fin s)) : List (Letters s h) :=
  a.map inl ++ (p.Q i).map inr ++ b.map inl

theorem split_at (p : Parts s h) (i : Fin (s+1)) (a b : List (Fin s))
    (t : Fin s) (d : List (Fin s)) :
    a.map inl ++ (p.Q i).map inr ++ (b ++ t::d).map inl =
      pref p i a b ++ inl t :: d.map inl := by
  simp only [pref,List.map_append,List.map_cons,List.append_assoc]

theorem pref_cut (p : Parts s h) (i : Fin (s+1)) (a b : List (Fin s)) :
    (pref p i a b).Perm ((p.Q i).map inr ++ (a ++ b).map inl) := by
  rw [List.map_append,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem pref_excl (p : Parts s h) (i : Fin (s+1)) (a b : List (Fin s))
    (x : Fin s) (hx : x ∉ a ++ b) : inl x ∉ pref p i a b := by
  simpa [pref,List.mem_append,not_or] using hx

variable [NeZero (2*h)]

theorem path_perm (p : Parts s h) (i j : Fin (s+1)) : (p.Q i).Perm (p.Q j) := by
  have nd (t : Fin (s+1)) : (p.Q t).Nodup := by
    apply List.nodup_iff_injective_get.mpr
    apply Function.Bijective.injective
    refine (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun y => List.mem_iff_get.mp (p.qall t y), ?_⟩
    rw [Fintype.card_fin,p.qlen,ZMod.card]
  exact (List.perm_ext_iff_of_nodup (nd i) (nd j)).mpr fun a => iff_of_true (p.qall i a) (p.qall j a)

theorem same_pref (p : Parts s h) (i j : Fin (s+1)) (a b c d : List (Fin s))
    (e : (a ++ b).Perm (c ++ d)) : (pref p i a b).Perm (pref p j c d) :=
  (pref_cut p i a b).trans ((((path_perm p i j).map inr).append (e.map inl)).trans
    (pref_cut p j c d).symm)

/-- Old rows at 0 and 5 meet at 3. Rows at 1 and the new zero
    meet at 5, and have the shifted contact at 3. -/
theorem meet6 (p : Parts 6 h) :
    Contact (row seed6 p (inl 0)) (row seed6 p (inl 5)) := by
  exact ⟨pref p 3 [0,5,4] [], [inl 2,inl 1],
    pref p 1 [5,0] [4], [inl 1,inl 2],inl 3,
    split_at p 3 [0,5,4] [] 3 [2,1],split_at p 1 [5,0] [4] 3 [1,2],
    same_pref p 3 1 [0,5,4] [] [5,0] [4] (by decide)⟩

theorem meet6' (p : Parts 6 h) :
    Contact (row seed6 p (inl 1)) (row seed6 p (inr 0)) := by
  rw [show row seed6 p (inr 0) = special seed6 p 0 by simp [row]]
  exact ⟨pref p 2 [1] [], [inl 3,inl 4,inl 2,inl 0],
    pref p 0 [] [1], [inl 2,inl 3,inl 0,inl 4],inl 5,
    split_at p 2 [1] [] 5 [3,4,2,0],split_at p 0 [] [1] 5 [2,3,0,4],
    same_pref p 2 0 [1] [] [] [1] (by decide)⟩

theorem shift6 (p : Parts 6 h) :
    Offset (inl 2) (row seed6 p (inl 1)) (row seed6 p (inr 0)) := by
  rw [show row seed6 p (inr 0) = special seed6 p 0 by simp [row]]
  exact ⟨pref p 2 [1] [5], [inl 4,inl 2,inl 0],
    pref p 0 [] [1,5,2], [inl 0,inl 4],inl 3,
    split_at p 2 [1] [5] 3 [4,2,0],split_at p 0 [] [1,5,2] 3 [0,4],
    pref_excl p 2 [1] [5] 2 (by decide),
    same_pref p 2 0 [2,1] [5] [] [1,5,2] (by decide)⟩

/-- The second template uses only one ordinary contact. -/
theorem meet7 (p : Parts 7 h) :
    Contact (row seed7 p (inl 0)) (row seed7 p (inl 6)) := by
  exact ⟨pref p 6 [0,6] [3,5], [inl 2,inl 1],
    pref p 3 [6,0,5,3] [], [inl 1,inl 2],inl 4,
    split_at p 6 [0,6] [3,5] 4 [2,1],split_at p 3 [6,0,5,3] [] 4 [1,2],
    same_pref p 6 3 [0,6] [3,5] [6,0,5,3] [] (by decide)⟩

theorem shift7 (p : Parts 7 h) :
    Offset (inl 2) (row seed7 p (inl 1)) (row seed7 p (inr 0)) := by
  rw [show row seed7 p (inr 0) = special seed7 p 0 by simp [row]]
  exact ⟨pref p 5 [1,5] [6], [inl 3,inl 2,inl 0],
    pref p 0 [] [1,6,5,2], [inl 0,inl 3],inl 4,
    split_at p 5 [1,5] [6] 4 [3,2,0],split_at p 0 [] [1,6,5,2] 4 [0,3],
    pref_excl p 5 [1,5] [6] 2 (by decide),
    same_pref p 5 0 [2,1,5] [6] [] [1,6,5,2] (by decide)⟩

end DBRows.Expand

namespace DBRows.Expand
open Sum

variable {s h : ℕ}
variable {C : Seed s} {p : Parts s h}

/-- The path of row starts from the incoming old row to the new zero. -/
def chain (C : Seed s) (p : Parts s h) (n : ℕ) : Letters s h :=
  if n = 0 then inl C.inc else inr (n • p.g)

theorem step_chain (C : Seed s) (p : Parts s h) (n : ℕ) (hn : n < 2*h) :
    next C p (chain C p n) = chain C p (n+1) := by
  by_cases e : n = 0
  · subst n
    simp [chain,next]
  have nz : n • p.g ≠ 0 := by
    intro hz
    obtain ⟨t,ht⟩ := p.unit 1
    rw [nsmul_eq_mul] at ht hz
    apply Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero e) hn
    apply (ZMod.natCast_eq_zero_iff n (2*h)).mp
    rw [← mul_one (n : ZMod (2*h)), ← ht, mul_left_comm, hz, mul_zero]
  rw [chain, if_neg e, next, if_neg nz,chain, if_neg (Nat.succ_ne_zero n),succ_nsmul]

variable [NeZero (2*h)]

theorem chain_end (C : Seed s) (p : Parts s h) : chain C p (2*h) = inr 0 := by
  rw [chain, if_neg (NeZero.ne _),nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem chain_visits (C : Seed s) (p : Parts s h) (x : ZMod (2*h)) :
    ∃ n ≤ 2*h, chain C p n = inr x := by
  obtain ⟨n,hn⟩ := p.unit x
  have val : (n % (2*h)) • p.g = x := by
    rw [nsmul_eq_mul,ZMod.natCast_mod,← nsmul_eq_mul,hn]
  by_cases e : n % (2*h) = 0
  · rw [e,zero_smul] at val
    exact ⟨2*h,le_rfl,by rw [chain_end,val]⟩
  · exact ⟨_,(Nat.mod_lt n (NeZero.pos (2*h))).le,by rw [chain,if_neg e,val]⟩

variable [NeZero s]
variable {Q : Letters s h → Letters s h → Prop}

/-- Starting in D, take the same number of steps in both row cycles.
    The newly inserted path has even length. -/
theorem chain_even (g : C.Valid)
    (adv : ∀ x y, Q x y → Q (next C p x) (next C p y))
    (e : Q (inl 1) (inl C.inc)) : Q (inl 1) (inr 0) := by
  have aux (t : ℕ) (ht : t ≤ h) : Q (inl 1) (chain C p (2*t)) := by
    induction t with
    | zero => simpa only [chain,if_true,mul_zero] using e
    | succ t ih =>
      have a := adv _ _ (adv _ _ (ih (by omega)))
      rw [step_chain _ _ _ (by omega),step_chain _ _ _ (by omega),
        show next C p (inl 1) = inl 0 by rw [next,if_neg (g.d 1 (.inr rfl)).1,g.n1],
        show next C p (inl 0) = inl 1 by rw [next,if_neg (g.d 0 (.inl rfl)).1,g.n0],
        show 2*t+1+1 = 2*(t+1) by omega] at a
      exact a
  rw [← chain_end C p]
  exact aux h le_rfl

theorem sync_of_core (g : C.Valid) (eq : Equivalence Q)
    (adv : ∀ x y, Q x y → Q (next C p x) (next C p y))
    (core : ∀ z, Q (inl 0) (inl z)) : ∀ x y, Q x y := by
  have aux (n : ℕ) (hn : n ≤ 2*h) : Q (inl 0) (chain C p n) := by
    induction n with
    | zero => simpa only [chain,if_true] using core C.inc
    | succ n ih =>
      have a := adv _ _ (ih (by omega))
      rw [step_chain _ _ _ (by omega),show next C p (inl 0) = inl 1 by
        rw [next,if_neg (g.d 0 (.inl rfl)).1,g.n0]] at a
      exact eq.trans (core 1) a
  have all (x : Letters s h) : Q (inl 0) x := by
    rcases x with z|z
    · exact core _
    obtain ⟨n,hn,e⟩ := chain_visits C p z
    rw [← e]
    exact aux _ hn
  exact fun x y => eq.trans (eq.symm (all x)) (all y)

end DBRows.Expand

namespace DBRows.Expand
open Sum

variable {s h : ℕ}
variable {C : Seed s} {p : Parts s h}

variable [NeZero (2*h)]

theorem joins6 (p : Parts 6 h) : Joins seed6 p := by
  refine ⟨⟨inl 0,inl 5,.inl rfl,?_,meet6 p⟩,⟨inl 1,inr 0,.inr rfl,?_,shift6 p⟩,?_⟩
  · simp [Rows.D,rows]
  · simp [Rows.D,rows]
  intro Q eq adv contact
  change ∀ x y, Q x y → Q (next seed6 p x) (next seed6 p y) at adv
  have a : Q (inl 0) (inl 5) := contact _ _ (meet6 p)
  have b : Q (inl 1) (inr 0) := contact _ _ (meet6' p)
  have q4 := adv _ _ b
  rw [show next seed6 p (inr 0) = inl 4 by rw [next,if_pos rfl]; rfl] at q4
  change Q (inl 0) (inl 4) at q4
  have q5 : Q (inl 1) (inl 5) := adv _ _ q4
  have q1 := eq.trans a (eq.symm q5)
  have q2 : Q (inl 0) (inl 2) := adv _ _ q5
  have q3 : Q (inl 1) (inl 3) := adv _ _ q2
  apply sync_of_core valid6 eq adv
  intro i
  fin_cases i
  · exact eq.refl _
  · exact q1
  · exact q2
  · exact eq.trans q1 q3
  · exact q4
  · exact a

theorem joins7 (p : Parts 7 h) : Joins seed7 p := by
  refine ⟨⟨inl 0,inl 6,.inl rfl,?_,meet7 p⟩,⟨inl 1,inr 0,.inr rfl,?_,shift7 p⟩,?_⟩
  · simp [Rows.D,rows]
  · simp [Rows.D,rows]
  intro Q eq adv contact
  change ∀ x y, Q x y → Q (next seed7 p x) (next seed7 p y) at adv
  have a : Q (inl 0) (inl 6) := contact _ _ (meet7 p)
  have q2 : Q (inl 1) (inl 2) := adv _ _ a
  have b := chain_even valid7 adv q2
  have q3 := adv _ _ b
  rw [show next seed7 p (inr 0) = inl 3 by rw [next,if_pos rfl]; rfl] at q3
  change Q (inl 0) (inl 3) at q3
  have q4 : Q (inl 1) (inl 4) := adv _ _ q3
  have q5 : Q (inl 0) (inl 5) := adv _ _ q4
  have q6 : Q (inl 1) (inl 6) := adv _ _ q5
  have q1 := eq.trans a (eq.symm q6)
  apply sync_of_core valid7 eq adv
  intro i
  fin_cases i
  · exact eq.refl _
  · exact q1
  · exact eq.trans q1 q2
  · exact q3
  · exact eq.trans q1 q4
  · exact q5
  · exact a

end DBRows.Expand

namespace DBRows
open Expand

theorem largeRows (s h : ℕ) [NeZero (2*h)] (hs : s = 6 ∨ s = 7) (hh : 10 ≤ h) :
    ∃ R : Rows (Letters s h), Good (s + 2*h) R := by
  obtain ⟨p⟩ := parts hs hh
  rcases hs with rfl|rfl
  · exact ⟨_,expanded valid6 (joins6 p)⟩
  · exact ⟨_,expanded valid7 (joins7 p)⟩

end DBRows

namespace DBRows

theorem large (s h m : ℕ) (hs : s = 6 ∨ s = 7) (hh : 10 ≤ h) :
    Sol (2*(m+1)) (s+2*h) := by
  let : NeZero (2*h) := ⟨by omega⟩
  obtain ⟨R,g⟩ := largeRows s h hs hh
  exact fromRows (by omega) g m

/-- Every even order on an alphabet of at least seven letters. -/
theorem even (k m : ℕ) (hk : 7 ≤ k) : Sol (2*(m+1)) k := by
  by_cases hi : k ≤ 25
  · exact small k m hk hi
  let s := 6+k%2
  let h := k/2-3
  have e : k = s+2*h := by unfold s h; omega
  rw [e]
  exact large s h m (by unfold s; omega) (by unfold h; omega)

theorem four (k : ℕ) (hk : 7 ≤ k) : Sol 4 k := even k 1 hk

end DBRows

theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1.H4 := by
  intro k hk
  obtain ⟨w,hw,hb⟩ := DBRows.four k hk
  exact ⟨w,hw,fun s L a b _ => hb s L a b⟩
