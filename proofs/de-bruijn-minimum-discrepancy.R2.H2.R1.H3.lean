import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1

-- Credit: @Cameron-Lyons
-- Four symbols. The initial cycle, four marked families and the attachment
-- of all adjacent-letter orbits are described below.
-- Source: the incremented cycling register of Álvarez, Becher, Mereb,
-- Pajor and Soto, arXiv:2407.17367. The general permutation joining lemmas
-- used here were proved in reduction R2 by @circular-reference-101.

-- The construction works for every n ≥ 7. Keep a correction z on the
-- histogram H of each window. A step bv → vc changes z by e_(b+1) - e_c,
-- so H+z changes by e_(b+1) - e_b. We bound its sums on four singletons
-- and two adjacent pairs, which control the six pairwise differences.
-- First join the three register cycles meeting a constant suffix. Then
-- join four families with one marked letter, using a prescribed residue
-- to attach every adjacent-letter orbit at depth zero. The remaining
-- cycles can be joined without a depth restriction. All indices start at 0.

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

abbrev A := Fin 4
abbrev W (m : ℕ) := Fin (m+1) → A
abbrev Z := A → ℤ
def E (d : A) : Z := fun a => if a = d then 1 else 0

variable {m : ℕ}

def last (x : W m) := x (Fin.last m)
def TailEq (x y : W m) : Prop := ∀ i : Fin m, x i.succ = y i.succ
def Shifts (σ : Perm (W m)) : Prop := ∀ (x : W m) (i : Fin m), σ x i.castSucc = x i.succ
def slide (x : W m) (a : A) : W m :=
  fun i => if h : i.val < m then x ⟨i.val+1, by omega⟩ else a

theorem last_slide (x : W m) (a : A) : last (slide x a) = a := by
  simp [last, slide]

theorem slide_early (x : W m) (a : A) (i : Fin m) : slide x a i.castSucc = x i.succ := by
  simp only [slide, Fin.val_castSucc, dif_pos i.isLt]
  rfl

theorem tailEq_of_slide {x y : W m} {a b : A} (h : slide x a = slide y b) : TailEq x y := by
  intro i
  rw [← slide_early x a i, h, slide_early]

theorem eq_head_tail {x y : W m} (h : x 0 = y 0) (t : TailEq x y) : x = y := by
  funext i
  exact Fin.cases h t i

theorem tailslide {x y : W m} (h : TailEq x y) (a : A) : slide x a = slide y a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change last (slide x a) = last (slide y a)
    rw [last_slide, last_slide]
  · rw [slide_early, slide_early, h]

def reg (x : W m) := slide x (x 0 + 1)

theorem reg_inj : Function.Injective (@reg m) := by
  intro x y h
  apply eq_head_tail _ (tailEq_of_slide h)
  have he := congrArg last h
  simp only [reg, last_slide, add_left_inj] at he
  exact he

noncomputable def R (m : ℕ) : Perm (W m) :=
  Equiv.ofBijective reg (Finite.injective_iff_bijective.mp reg_inj)

def Orb (x y : W m) : Prop := (R m).SameCycle x y

theorem orfl (x : W m) : Orb x x := Perm.SameCycle.refl _ _
theorem Orb.symm {x y : W m} (h : Orb x y) : Orb y x := Perm.SameCycle.symm h
theorem Orb.trans {x y z : W m} (h : Orb x y) (g : Orb y z) : Orb x z :=
  Perm.SameCycle.trans h g
theorem oreg (x : W m) : Orb x (reg x) := ⟨1, by rw [zpow_one]; rfl⟩

def tr (x : W m) (t : A) : W m := fun i => x i + t
def roll (x : W m) (r : ℕ) : W m := fun i =>
  if h : i.val + r < m+1 then x ⟨i.val+r, h⟩
  else x ⟨(i.val+r) % (m+1), Nat.mod_lt _ (by omega)⟩ + 1

theorem roll_front (x : W m) (r : ℕ) (i : Fin (m+1)) (h : i.val+r < m+1) :
    roll x r i = x ⟨i.val+r,h⟩ := dif_pos h

theorem roll_back (x : W m) (r : ℕ) (hr : r ≤ m+1) (i : Fin (m+1))
    (h : m+1 ≤ i.val+r) : roll x r i = x ⟨i.val+r-(m+1), by omega⟩ + 1 := by
  simp only [roll, dif_neg (not_lt.mpr h)]
  congr 2
  apply Fin.ext
  dsimp
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show i.val + r - (m+1) < m+1 by omega)]

theorem roll_zero (x : W m) : roll x 0 = x := by
  funext i
  exact roll_front _ _ _ i.isLt

theorem roll_all (x : W m) : roll x (m+1) = tr x 1 := by
  funext i
  rw [roll_back x _ le_rfl i (by omega)]
  simp [tr]

theorem roll_succ (x : W m) (r : ℕ) (hr : r ≤ m) :
    roll x (r+1) = reg (roll x r) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change roll x (r+1) (Fin.last m) = last (slide (roll x r) (roll x r 0 + 1))
    rw [last_slide, roll_front x r 0 (by simp; omega), roll_back x _ (by omega) _ (by simp)]
    congr 2
    exact Fin.ext (by simp; omega)
  · rw [reg, slide_early]
    have h : j.castSucc.val + (r+1) = j.succ.val + r := by simp; omega
    simp only [roll, h]

theorem roll_orb (x : W m) (r : ℕ) (hr : r ≤ m+1) : Orb x (roll x r) := by
  induction r with
  | zero => rw [roll_zero]; exact orfl x
  | succ r ih =>
    rw [roll_succ _ _ (by omega)]
    exact (ih (by omega)).trans (oreg _)

theorem tr_one (x : W m) : Orb x (tr x 1) := by
  rw [← roll_all]
  exact roll_orb _ _ le_rfl

theorem tr_zero (x : W m) : tr x 0 = x := by
  funext i
  simp [tr]

theorem tr_add (x : W m) (s t : A) : tr (tr x s) t = tr x (s+t) := by
  funext i
  simp [tr, add_assoc]

theorem tr_orb (x : W m) (t : A) : Orb x (tr x t) := by
  have two : Orb x (tr x 2) := by
    rw [show (2:A) = 1+1 by decide, ← tr_add]
    exact (tr_one x).trans (tr_one _)
  fin_cases t
  · change Orb x (tr x 0)
    rw [tr_zero]
    exact orfl _
  · exact tr_one _
  · exact two
  · change Orb x (tr x 3)
    rw [show (3:A) = 2+1 by decide, ← tr_add]
    exact two.trans (tr_one _)

theorem reg_tr (x : W m) (t : A) : reg (tr x t) = tr (reg x) t := by
  funext i
  simp only [reg, slide, tr]
  split
  · rfl
  · ac_rfl

theorem orb_form {x y : W m} (h : Orb x y) :
    ∃ r : Fin (m+1), ∃ t : A, y = tr (roll x r.val) t := by
  let P := fun y : W m => ∃ r : Fin (m+1), ∃ t : A, y = tr (roll x r.val) t
  apply closed_cycle (R m) P _ h
  · exact ⟨0,0,by simp [roll_zero, tr_zero]⟩
  · rintro y ⟨r,t,rfl⟩
    change P (reg _)
    rw [reg_tr, ← roll_succ _ _ (by omega)]
    by_cases hr : r.val < m
    · exact ⟨⟨r.val+1,by omega⟩,t,rfl⟩
    · have he : r.val = m := by omega
      rw [he, roll_all]
      exact ⟨0,1+t,by simp [roll_zero, tr_add]⟩

theorem roll_hit (x : W m) (i : Fin (m+1)) : roll x i.val 0 = x i := by
  rw [roll_front _ _ _ (by simp; omega)]
  simp

def Apart (x y : W m) (i : Fin (m+1)) : Prop := ∀ j, j ≠ i → x j = y j

theorem rolled_tail {x y : W m} {i : Fin (m+1)} (h : Apart x y i) (t : A) :
    TailEq (tr (roll x i.val) t) (tr (roll y i.val) t) := by
  intro j
  simp only [tr]
  by_cases hj : j.succ.val + i.val < m+1
  · rw [roll_front _ _ _ hj, roll_front _ _ _ hj, h _ (by simp [Fin.ext_iff])]
  · rw [roll_back _ _ (by omega) _ (by omega), roll_back _ _ (by omega) _ (by omega),
        h _ (by simp [Fin.ext_iff]; omega)]

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

/- At a constant suffix, postcompose the normal register output with
   (0 1 3). All other successors remain unchanged at this stage. -/
def twist (j : A) : A := ![1,3,2,0] j

def Flat (x : W m) : Prop := ∀ i : Fin m, x i.succ = last x

theorem flat_iff {x y : W m} (h : TailEq x y) (hm : 1 ≤ m) : Flat x ↔ Flat y := by
  have e : last x = last y := by
    have he := h ⟨m-1,by omega⟩
    have h' : (⟨m-1,by omega⟩ : Fin m).succ = Fin.last m :=
      Fin.ext (by simp; omega)
    rw [h'] at he
    exact he
  simp only [Flat, h _, e]

noncomputable def init (x : W m) : W m := by
  classical
  exact slide x (if Flat x then twist (x 0+1) else x 0+1)

theorem init_inj (hm : 1 ≤ m) : Function.Injective (@init m) := by
  classical
  intro x y h
  unfold init at h
  have ht := tailEq_of_slide h
  apply eq_head_tail _ ht
  have he := congrArg last h
  simp only [last_slide, flat_iff ht hm] at he
  have ti : ∀ a b : A, twist (a+1) = twist (b+1) → a = b := by decide
  by_cases hf : Flat y
  · simp only [if_pos hf] at he
    exact ti _ _ he
  · simpa [hf] using he

noncomputable def start (hm : 1 ≤ m) : Perm (W m) :=
  Equiv.ofBijective init (Finite.injective_iff_bijective.mp (init_inj hm))

theorem start_shift (hm : 1 ≤ m) : Shifts (start hm) := by
  intro x i
  change init x i.castSucc = _
  unfold init
  exact slide_early _ _ _

theorem start_normal (hm : 1 ≤ m) (x : W m) (hx : ¬Flat x) : start hm x = reg x := by
  change init x = _
  simp [init, hx, reg]

-- One row records the states a^i c (a+1)^(m-i) for i decreasing from m.
abbrev Row := A × A
def seg (u : Row) (i : ℕ) : W m := fun j =>
  if j.val < i then u.1 else if j.val = i then u.2 else u.1+1

def stop (m : ℕ) (u : Row) := if u.2 = u.1 then m else if u.2 = u.1+1 then 1 else 0

def offset (u : Row) : Z :=
  let special : Z := ![-1,1,0,1]
  (![![E 3, E 3, E 0, E 1], ![E 3, E 0, E 0, E 1],
     ![E 3, E 0, E 0, E 1], ![special, E 0, E 0, E 1]] : A → A → Z) u.1 u.2

def center (u : Row) := if u.2 = u.1 then u.1 else u.1+1
def first (u : Row) := if u.2 = u.1 ∨ u.2 = u.1+1 then u.1 else u.2
def nextRow (u : Row) : Row := (center u, twist (first u+1))

def InHub (x : W m) (z : Z) : Prop :=
  ∃ (u : Row) (i : ℕ), stop m u ≤ i ∧ i ≤ m ∧ x = seg u i ∧ z = offset u

def Hub (x : W m) : Prop := ∃ z, InHub x z

theorem stop_le (hm : 1 ≤ m) (u : Row) : stop m u ≤ m := by
  unfold stop
  split_ifs <;> omega

theorem seg_head (_hm : 1 ≤ m) (u : Row) :
    (seg u (stop m u) : W m) 0 = first u := by
  simp only [first, stop, seg, Fin.val_zero]
  split_ifs <;> simp_all

theorem seg_tail (u : Row) (j : Fin m) :
    (seg u (stop m u) : W m) j.succ = center u := by
  simp only [seg, stop, center, Fin.val_succ]
  split_ifs <;> first | rfl | omega | solve_by_elim

theorem seg_flat (hm : 1 ≤ m) (u : Row) : Flat (seg u (stop m u) : W m) := by
  intro i
  have he := seg_tail u (⟨m-1, by omega⟩ : Fin m)
  have h' : (⟨m-1,by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp; omega)
  rw [h'] at he
  exact (seg_tail u i).trans he.symm

theorem uniform_slide {x : W m} (a c : A) (h : ∀ j : Fin m, x j.succ = a) :
    slide x c = seg (a,c) m := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change last (slide x c) = _
    rw [last_slide]
    simp [seg]
  · rw [slide_early, h]
    simp [seg, j.isLt]

theorem next_seg (hm : 1 ≤ m) (u : Row) :
    start hm (seg u (stop m u)) = seg (nextRow u) m := by
  change init _ = _
  rw [init, if_pos (seg_flat hm u), seg_head hm]
  exact uniform_slide _ _ (seg_tail u)

theorem next_offset (u : Row) :
    offset (nextRow u) = offset u + E (first u + 1) - E (nextRow u).2 := by
  funext a
  exact (show ∀ u : Row, ∀ a : A,
    offset (nextRow u) a = offset u a + E (first u+1) a - E (nextRow u).2 a by decide) u a

theorem seg_last (u : Row) : last (seg u m : W m) = u.2 := by
  simp [last, seg]

theorem seg_walk (hm : 1 ≤ m) (h2 : 2 ≤ m) (u : Row) (i : ℕ)
    (hl : stop m u ≤ i) (hu : i+1 ≤ m) :
    start hm (seg u (i+1)) = seg u i ∧
      last (start hm (seg u (i+1))) = (seg u (i+1) : W m) 0 + 1 := by
  have ne : u.2 ≠ u.1 := by
    intro e
    simp [stop, e] at hl
    omega
  have nf : ¬Flat (seg u (i+1) : W m) := by
    intro f
    have hf := f ⟨i,by omega⟩
    simp only [seg, Fin.val_succ, lt_self_iff_false, ↓reduceIte] at hf
    by_cases hi : i = 0
    · subst i
      have h : u.2 ≠ u.1+1 := by
        intro e
        simp [stop, e] at hl
      simp [last, seg, show ¬m < 0+1 by omega, show m ≠ 1 by omega] at hf
      exact h hf
    · have hf' := f ⟨0, by omega⟩
      simp only [seg, Fin.val_succ, if_pos (show 0+1 < i+1 by omega)] at hf'
      exact ne (hf.trans hf'.symm)
  rw [start_normal hm _ nf, reg]
  refine ⟨?_, last_slide _ _⟩
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · change last (slide _ _) = _
    rw [last_slide]
    simp [seg, show ¬ m < i by omega, show m ≠ i by omega]
  · rw [slide_early]
    simp [seg]

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

def root (m : ℕ) : W m := fun _ => 0

theorem first_seg (m : ℕ) : (seg (0,0) m : W m) = root m := by
  funext i
  simp only [seg, root]
  split_ifs <;> first | rfl | omega

theorem root_in (hm : 1 ≤ m) : InHub (root m) (offset (0,0)) :=
  ⟨(0,0),m,stop_le hm _,le_rfl,(first_seg m).symm,rfl⟩

theorem hub_step (hm : 1 ≤ m) (h2 : 2 ≤ m) {x : W m} {z : Z} (h : InHub x z) :
    InHub (start hm x) (z + E (x 0 + 1) - E (last (start hm x))) := by
  obtain ⟨u,i,hl,hu,rfl,rfl⟩ := h
  by_cases e : i = stop m u
  · subst i
    rw [next_seg hm, seg_last, seg_head hm, ← next_offset]
    exact ⟨_,m,stop_le hm _,le_rfl,rfl,rfl⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨h1,h3⟩ := seg_walk hm h2 u j (by omega) hu
    rw [h3, add_sub_cancel_right, h1]
    exact ⟨u,j,by omega,by omega,rfl,rfl⟩

theorem seg_connected (hm : 1 ≤ m) (h2 : 2 ≤ m) (u : Row) (i : ℕ)
    (hl : stop m u ≤ i) (hu : i ≤ m) :
    (start hm).SameCycle (seg u m) (seg u i) := by
  induction hu using Nat.decreasingInduction with
  | self => exact Perm.SameCycle.refl _ _
  | of_succ i hi ih =>
    apply (ih (by omega)).trans
    exact ⟨1, by rw [zpow_one]; exact (seg_walk hm h2 u i hl hi).1⟩

theorem all_rows (u : Row) : ∃ j : Fin 16, (nextRow^[j.val]) (0,0) = u := by
  exact (show ∀ u : Row, ∃ j : Fin 16, (nextRow^[j.val]) (0,0) = u by decide +kernel) u

theorem hub_connected (hm : 1 ≤ m) (h2 : 2 ≤ m) {x : W m} {z : Z} (h : InHub x z) :
    (start hm).SameCycle (root m) x := by
  obtain ⟨u,i,hl,hu,rfl,rfl⟩ := h
  refine Perm.SameCycle.trans ?_ (seg_connected hm h2 u i hl hu)
  have reach : ∀ j : ℕ, (start hm).SameCycle (root m) (seg ((nextRow^[j]) (0,0)) m) := by
    intro j
    induction j with
    | zero => rw [Function.iterate_zero_apply, first_seg]
    | succ j ih =>
      let v := (nextRow^[j]) (0,0)
      have ht := seg_connected hm h2 v (stop m v) le_rfl (stop_le hm v)
      rw [Function.iterate_succ_apply']
      exact (ih.trans ht).trans ⟨1,by rw [zpow_one]; exact next_seg hm v⟩
  obtain ⟨j, rfl⟩ := all_rows u
  exact reach _

theorem root_unique (hm : 1 ≤ m) {z : Z} (h : InHub (root m) z) :
    z = offset (0,0) := by
  obtain ⟨⟨a,c⟩,i,hl,hu,he,rfl⟩ := h
  have hc := congrFun he ⟨i, by omega⟩
  simp [root,seg] at hc
  subst c
  by_cases hi : i = 0
  · subst i
    have hx := congrFun he (Fin.last m)
    simp [root, seg, show m ≠ 0 by omega] at hx
    simp [stop, ← hx] at hl
    split at hl <;> omega
  · have hx := congrFun he 0
    simp [root, seg, show 0 < i by omega] at hx
    rw [← hx]

theorem hub_unique (hm : 1 ≤ m) (h2 : 2 ≤ m) {x : W m} {z v : Z}
    (hz : InHub x z) (hv : InHub x v) : z = v := by
  let Bad := fun y : W m => ∃ a b, InHub y a ∧ InHub y b ∧ a ≠ b
  have step : ∀ y, Bad y → Bad (start hm y) := by
    rintro y ⟨a,b,ha,hb,ne⟩
    exact ⟨_,_,hub_step hm h2 ha,hub_step hm h2 hb,fun e =>
      ne (add_right_cancel (sub_left_inj.mp e))⟩
  by_contra e
  obtain ⟨a,b,ha,hb,ne⟩ := closed_cycle (start hm) Bad step
    (hub_connected hm h2 hz).symm ⟨z,v,hz,hv,e⟩
  exact ne ((root_unique hm ha).trans (root_unique hm hb).symm)

theorem hub_reg (hm : 1 ≤ m) (h2 : 2 ≤ m) (x : W m) (h : Hub x) : Hub (reg x) := by
  by_cases hf : Flat x
  · rw [reg, uniform_slide _ _ hf]
    exact ⟨_,_,m,stop_le hm _,le_rfl,rfl,rfl⟩
  · obtain ⟨z,hz⟩ := h
    rw [← start_normal hm x hf]
    exact ⟨_,hub_step hm h2 hz⟩

theorem hub_orb (hm : 1 ≤ m) (h2 : 2 ≤ m) {x y : W m} (h : Orb x y) (hx : Hub x) :
    Hub y := closed_cycle (R m) Hub (hub_reg hm h2) h hx

theorem flat_hub (hm : 1 ≤ m) (h2 : 2 ≤ m) {x : W m} (f : Flat x) : Hub x := by
  apply hub_orb hm h2 (oreg x).symm
  rw [reg, uniform_slide _ _ f]
  exact ⟨_,_,m,stop_le hm _,le_rfl,rfl,rfl⟩

def Bit (a : A) : Prop := a = 0 ∨ a = 1
def Binary (x : W m) := ∀ i, Bit (x i)

theorem hub_endpoints (hm : 2 ≤ m) {x : W m} (hx : Hub x) (h₀ : x 0 = 1)
    (h₁ : Bit (last x)) :
    Binary x ∧ ∀ i j : Fin (m+1), 0 < i.val → i.val < m → 0 < j.val → j.val < m → x i = x j := by
  obtain ⟨_,⟨a,c⟩,r,_,hr,rfl,rfl⟩ := hx
  by_cases e : r = 0
  · subst r
    simp [last,seg,show m ≠ 0 by omega] at h₁
    constructor
    · intro i
      by_cases hi : i.val = 0
      · rw [show i = 0 from Fin.ext hi,h₀]; exact Or.inr rfl
      simpa [seg,hi] using h₁
    · intro i j hi _ hj _
      simp [seg,ne_of_gt hi,ne_of_gt hj]
  · simp [seg,show 0 < r by omega] at h₀
    subst a
    by_cases er : r = m
    · subst r
      simp [last,seg] at h₁
      constructor
      · intro i
        by_cases hi : i.val = m
        · simpa [seg,hi] using h₁
        · simp [Bit,seg,show i.val < m by omega]
      · intro i j _ hi _ hj
        simp [seg,hi,hj]
    · simp [last,seg,not_lt.mpr hr,Ne.symm er] at h₁
      exact False.elim ((show ¬Bit (1+1) by unfold Bit; decide) h₁)

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

/- A marked word has first letter 1 and just one nonbinary letter 3.
   Its zero-based position is between one and four. -/
structure Mark (x : W m) (i : Fin (m+1)) : Prop where
  lo : 1 ≤ i.val
  hi : i.val ≤ 4
  head : x 0 = 1
  hit : x i = 3
  bits : ∀ j, j ≠ i → Bit (x j)

theorem Mark.no2 {x : W m} {i : Fin (m+1)} (h : Mark x i) (j : Fin (m+1)) : x j ≠ 2 := by
  by_cases e : j = i
  · rw [e, h.hit]; decide
  rcases h.bits _ e with he|he <;> rw [he] <;> decide

theorem Mark.out (hm : 6 ≤ m) {x : W m} {i : Fin (m+1)} (h : Mark x i) : ¬Hub x := by
  intro he
  have hi := h.hi
  have hb := (hub_endpoints (by omega) he h.head
    (h.bits (Fin.last m) (by simp [Fin.ext_iff]; omega))).1 i
  rw [h.hit] at hb
  exact (show ¬Bit 3 by unfold Bit; decide) hb

theorem cut_left (x : W m) (r j : Fin (m+1)) (t : A) (h : r.val ≤ j.val) :
    tr (roll x r.val) t ⟨j.val-r.val,by omega⟩ = x j+t := by
  simp only [tr]
  rw [roll_front _ _ _ (by dsimp; omega)]
  congr 2
  exact Fin.ext (by dsimp; omega)

theorem cut_right (x : W m) (r j : Fin (m+1)) (t : A) (h : j.val < r.val) :
    tr (roll x r.val) t ⟨m+1-r.val+j.val,by omega⟩ = x j+1+t := by
  simp only [tr]
  rw [roll_back _ _ (by omega) _ (by dsimp; omega)]
  congr 3
  exact Fin.ext (by dsimp; omega)

theorem Mark.free (hm : 6 ≤ m) {x y : W m} {i : Fin (m+1)} (hx : Mark x i)
    (hy : Orb x y) : ¬Binary y := by
  obtain ⟨r,t,rfl⟩ := orb_form hy
  intro h
  have opp : ∀ t : A, Bit (1+t) → Bit (3+t) → False := by unfold Bit; decide
  have opp' : ∀ t : A, Bit (1+1+t) → Bit (0+t) → False := by unfold Bit; decide
  by_cases e : r.val = 0
  · rw [e, roll_zero] at h
    have h₁ := h 0
    have h₂ := h i
    simp only [tr, hx.head, hx.hit] at h₁ h₂
    exact opp _ h₁ h₂
  have back (k : Fin (m+1)) (hk : k.val < r.val) : Bit (x k+1+t) := by
    rw [← cut_right x r k t hk]
    exact h _
  have front (k : Fin (m+1)) (hk : r.val ≤ k.val) : Bit (x k+t) := by
    rw [← cut_left x r k t hk]
    exact h _
  have h0 := back 0 (by change 0 < r.val;omega)
  rw [hx.head] at h0
  by_cases hi : i.val < r.val
  · have h3 := back i hi
    rw [hx.hit, show (3:A)+1 = 0 by decide] at h3
    exact opp' _ h0 h3
  have ht := hx.hi
  have he := front (Fin.last m) (by simp; omega)
  rcases hx.bits (Fin.last m) (by simp [Fin.ext_iff]; omega) with e|e
  · rw [e] at he
    exact opp' _ h0 he
  · rw [e] at he
    have h3 := front i (by omega)
    rw [hx.hit] at h3
    exact opp _ he h3

theorem notbit2 (a : A) (h : Bit a) : ¬Bit (a+2) :=
  (show ∀ a : A, Bit a → ¬Bit (a+2) by unfold Bit; decide) a h

/-- The distinguished position and orientation are unambiguous on the whole orbit. -/
theorem Mark.unique (hm : 6 ≤ m) {x y : W m} {i j : Fin (m+1)}
    (hx : Mark x i) (hy : Mark y j) (ho : Orb x y) : y = x ∧ i = j := by
  obtain ⟨r,t,rfl⟩ := orb_form ho
  have f := hy.head
  simp only [tr, roll_hit] at f
  have hi := hx.hi
  have hj := hy.hi
  by_cases e : r.val = 0
  · have er : r = 0 := Fin.ext e
    rw [er, hx.head] at f
    have ht : t = 0 := add_left_cancel (f.trans (add_zero _).symm)
    rw [e,roll_zero,ht,tr_zero] at hy ⊢
    refine ⟨rfl, ?_⟩
    by_contra h
    have b := hy.bits i h
    rw [hx.hit] at b
    exact (show ¬Bit 3 by unfold Bit; decide) b
  exfalso
  have h0 := cut_right x r 0 t (by change 0 < r.val;omega)
  rw [hx.head] at h0
  have casesT : t = 0 ∨ t = 1 ∨ t = 2 := by
    exact (show ∀ a b : A, a ≠ 2 → a+b = 1 → b = 0 ∨ b = 1 ∨ b = 2
      by decide) _ _ (hx.no2 r) f
  rcases casesT with ht | ht | ht
  · subst t
    exact hy.no2 _ h0
  · subst t
    have hj' : (⟨m+1-r.val+(0:Fin (m+1)).val,by simp;omega⟩ : Fin (m+1)) = j := by
      by_contra ne
      have b := hy.bits _ ne
      rw [h0] at b
      exact (show ¬Bit (1+1+1) by unfold Bit; decide) b
    have hval := congrArg Fin.val hj'
    simp only [Fin.val_zero] at hval
    obtain ⟨k,hk,hki⟩ : ∃ k : Fin (m+1), 1 ≤ k.val ∧ k.val < r.val ∧ k ≠ i := by
      by_cases hi' : i.val = 1
      · exact ⟨⟨2,by omega⟩,by simp,by dsimp;omega,by simp [Fin.ext_iff,hi']⟩
      · exact ⟨⟨1,by omega⟩,by simp,by dsimp;omega,by simp [Fin.ext_iff,Ne.symm hi']⟩
    have hb := hy.bits ⟨m+1-r.val+k.val,by omega⟩ (by simp [Fin.ext_iff];omega)
    rw [cut_right _ _ _ _ hki.1, add_assoc] at hb
    exact notbit2 _ (hx.bits k hki.2) hb
  · subst t
    have er : r = i := by
      by_contra ne
      have b := hx.bits _ ne
      exact (show ∀ a : A, Bit a → a+2 ≠ 1 by unfold Bit;decide) _ b f
    subst r
    have tail (k : Fin (m+1)) (hk : 4 < k.val) : k.val-i.val = j.val := by
      by_contra ne
      have b := hy.bits ⟨k.val-i.val,by omega⟩ (by simpa [Fin.ext_iff] using ne)
      rw [cut_left _ _ _ _ (by omega)] at b
      exact notbit2 _ (hx.bits k (by simp [Fin.ext_iff];omega)) b
    have t₁ := tail ⟨5,by omega⟩ (by simp)
    have t₂ := tail ⟨6,by omega⟩ (by simp)
    dsimp at t₁ t₂
    omega

def weight (x : W m) : A := ∑ i, x i
def residue (i : ℕ) : A := if i = 4 then 1 else if i = 3 then 2 else if i = 2 then 3 else 0
def Allowed (x : W m) (d : A) : Prop :=
  ∀ y, Orb x y → (Binary y → d = 0) ∧ ∀ j, Mark y j → d + weight y = residue j.val

theorem mark_allowed (hm : 6 ≤ m) {x : W m} {i : Fin (m+1)} (h : Mark x i) {d : A}
    (hd : d + weight x = residue i.val) : Allowed x d := by
  intro y hy
  refine ⟨fun h' => (Mark.free hm h hy h').elim, ?_⟩
  intro j hj
  obtain ⟨rfl,rfl⟩ := Mark.unique hm h hj hy
  exact hd

theorem bin_allowed (hm : 6 ≤ m) {x : W m} (h : Binary x) : Allowed x 0 := by
  intro y hy
  exact ⟨fun _ => rfl, fun j hj => (Mark.free hm hj hy.symm h).elim⟩

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

/- The set S is one cycle of σ. The uncovered words still follow the
   register. On each added orbit z is one unit vector. The last field
   records the only place a later exchange at this word can be made. -/
structure Part (m : ℕ) where
  S : Set (W m)
  σ : Perm (W m)
  z : W m → Z
  shift : Shifts σ
  conn : ∀ x ∈ S, σ.SameCycle (root m) x
  step : ∀ x ∈ S, σ x ∈ S ∧ z (σ x) = z x + E (x 0+1) - E (last (σ x))
  base : ∀ x v, InHub x v → x ∈ S ∧ z x = v
  ordinary : ∀ x ∈ S, ¬Hub x → ∃ d, Allowed x d ∧ ∀ y, Orb x y → y ∈ S ∧ z y = E d
  out : ∀ x ∉ S, σ x = reg x
  ready : ∀ p ∈ S, ∀ q ∉ S, TailEq p q → z p = E (q 0+1) → σ p = reg p

theorem initial (hm : 1 ≤ m) (h2 : 2 ≤ m) : Nonempty (Part m) := by
  classical
  let z := fun x : W m => if h : Hub x then Classical.choose h else (0 : Z)
  have spec : ∀ x, Hub x → InHub x (z x) := by
    intro x hx
    simp only [z, dif_pos hx]
    exact Classical.choose_spec hx
  refine ⟨⟨{x | Hub x}, start hm, z, start_shift hm, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun x hx => hub_connected hm h2 (spec x hx)
  · intro x hx
    have h := hub_step hm h2 (spec x hx)
    have hy : Hub (start hm x) := ⟨_,h⟩
    exact ⟨hy,hub_unique hm h2 (spec _ hy) h⟩
  · intro x v hx
    exact ⟨⟨_,hx⟩,hub_unique hm h2 (spec x ⟨_,hx⟩) hx⟩
  · exact fun _ h hn => (hn h).elim
  · exact fun x hx => start_normal hm x (fun h => hx (flat_hub hm h2 h))
  · intro p _ q hq ht _
    exact start_normal hm p (fun h => hq (flat_hub hm h2 ((flat_iff ht hm).mp h)))

theorem Part.orb (C : Part m) (hm : 1 ≤ m) (h2 : 2 ≤ m)
    {x y : W m} (h : Orb x y) (hx : x ∈ C.S) : y ∈ C.S := by
  by_cases a : Hub x
  · obtain ⟨z,hz⟩ := hub_orb hm h2 h a
    exact (C.base _ z hz).1
  obtain ⟨_,_,hd⟩ := C.ordinary x hx a
  exact (hd y h).1

theorem Part.outside (C : Part m) (hm : 1 ≤ m) (h2 : 2 ≤ m)
    {q : W m} (hq : q ∉ C.S) {y : W m} (h : Orb q y) :
    y ∉ C.S ∧ C.σ.SameCycle q y := by
  have step : ∀ x, Orb q x ∧ C.σ.SameCycle q x →
      Orb q (R m x) ∧ C.σ.SameCycle q (R m x) := by
    rintro x ⟨hx,hc⟩
    have hu : x ∉ C.S := fun e => hq (C.orb hm h2 hx.symm e)
    exact ⟨hx.trans (oreg _), hc.trans ⟨1, by rw [zpow_one, C.out x hu]; rfl⟩⟩
  exact ⟨fun e => hq (C.orb hm h2 h.symm e),
    (closed_cycle (R m) (fun x => Orb q x ∧ C.σ.SameCycle q x) step h
      ⟨orfl _,Perm.SameCycle.refl _ _⟩).2⟩

theorem E_inj {a b : A} (h : E a = E b) : a = b := by
  by_contra he
  have hh := congrFun h a
  simp [E, he] at hh

theorem partner {p q u : W m} (h : TailEq p q) (g : TailEq p u)
    (he : E (q 0+1) = E (u 0+1)) : q = u :=
  eq_head_tail (add_right_cancel (E_inj he)) (fun i => (h i).symm.trans (g i))

theorem move_label (v w : Z) : v + w - v = w := by abel

theorem attach (C : Part m) (hm : 1 ≤ m) (h2 : 2 ≤ m)
    (p q : W m) (hp : p ∈ C.S) (hq : q ∉ C.S) (ht : TailEq p q)
    (he : C.z p = E (q 0+1)) (hd : Allowed q (p 0+1)) :
    ∃ D : Part m, C.S ⊆ D.S ∧ q ∈ D.S := by
  classical
  let S : Set (W m) := {x | x ∈ C.S ∨ Orb q x}
  let z := fun x => if x ∈ C.S then C.z x else E (p 0+1)
  let τ := C.σ * swap p q
  have sub : C.S ⊆ S := fun _ h => Or.inl h
  have mem : q ∈ S := Or.inr (orfl _)
  have hpq : ¬C.σ.SameCycle p q :=
    fun h => hq (closed_cycle C.σ (· ∈ C.S) (fun x hx => (C.step x hx).1) h hp)
  have zp : ∀ x ∈ C.S, z x = C.z x := fun _ hx => if_pos hx
  have zq : ∀ x, Orb q x → z x = E (p 0+1) :=
    fun _ hx => if_neg (C.outside hm h2 hq hx).1
  have sp : τ p = reg q := by simp only [τ,Perm.mul_apply,swap_apply_left,C.out q hq]
  have sq : τ q = reg p := by
    simp only [τ,Perm.mul_apply,swap_apply_right,C.ready p hp q hq ht he]
  have so (x : W m) (a : x ≠ p) (b : x ≠ q) : τ x = C.σ x := by
    dsimp only [τ]
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne a b]
  have sr : reg p ∈ C.S := C.orb hm h2 (oreg _) hp
  have zs : z (reg p) = C.z p := by
    rw [zp _ sr]
    have ss := (C.step p hp).2
    rw [C.ready p hp q hq ht he, reg, last_slide, add_sub_cancel_right] at ss
    exact ss
  suffices ∃ D : Part m, D.S = S by
    obtain ⟨D,hD⟩ := this
    exact ⟨D,by rw [hD]; exact sub, by rw [hD]; exact mem⟩
  refine ⟨⟨S,τ,z,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro x i
    by_cases a : x = p
    · subst x
      rw [sp,reg,slide_early,ht i]
    by_cases b : x = q
    · subst x
      rw [sq,reg,slide_early,ht i]
    rw [so x a b,C.shift x i]
  · intro x hx
    rcases hx with h|h
    · exact merge_mono C.σ p q hpq (C.conn _ h)
    · exact (merge_mono C.σ p q hpq (C.conn _ hp)).trans
        ((merge_xy C.σ p q hpq).trans (merge_mono C.σ p q hpq (C.outside hm h2 hq h).2))
  · intro x hx
    by_cases a : x = p
    · subst x
      rw [sp, zp _ hp, he, zq _ (oreg q), reg, last_slide, move_label]
      exact ⟨Or.inr (oreg q),rfl⟩
    by_cases b : x = q
    · subst x
      rw [sq, zs, he, zq _ (orfl q), reg, last_slide, move_label]
      exact ⟨sub sr,rfl⟩
    rw [so x a b]
    rcases hx with h|h
    · obtain ⟨hh,hh'⟩ := C.step _ h
      rw [zp _ hh,zp _ h,hh']
      exact ⟨sub hh,rfl⟩
    · have hr := h.trans (oreg x)
      rw [C.out _ (C.outside hm h2 hq h).1,zq _ h,zq _ hr,reg,last_slide,add_sub_cancel_right]
      exact ⟨Or.inr hr,rfl⟩
  · intro x v h
    obtain ⟨hx,hz⟩ := C.base x v h
    exact ⟨sub hx,(zp _ hx).trans hz⟩
  · intro x hx hn
    rcases hx with h|h
    · obtain ⟨d,ha,hb⟩ := C.ordinary _ h hn
      refine ⟨d,ha,fun y hy => ?_⟩
      obtain ⟨hy',hzy⟩ := hb _ hy
      exact ⟨sub hy',(zp _ hy').trans hzy⟩
    · exact ⟨_,fun y hy => hd _ (h.trans hy),fun y hy =>
        ⟨Or.inr (h.trans hy),zq y (h.trans hy)⟩⟩
  · intro x hx
    have a : x ≠ p := fun e => hx (e.symm ▸ sub hp)
    have b : x ≠ q := fun e => hx (e.symm ▸ mem)
    exact (so x a b).trans (C.out _ (fun h => hx (sub h)))
  · intro x hx y hy ht' he'
    have a : x ≠ p := by
      intro e
      subst x
      rw [zp _ hp,he] at he'
      exact hy (partner ht ht' he' ▸ mem)
    have b : x ≠ q := by
      intro e
      subst x
      rw [zq _ (orfl q)] at he'
      have h' : TailEq q p := fun i => (ht i).symm
      exact hy (partner h' ht' he' ▸ sub hp)
    rw [so x a b]
    rcases hx with h|h
    · exact C.ready x h y (fun hy' => hy (sub hy')) ht' ((zp _ h).symm.trans he')
    · exact C.out _ (C.outside hm h2 hq h).1

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

def Largest (C : Part m) : Prop := ∀ D : Part m, C.S ⊆ D.S → D.S ⊆ C.S

theorem get_largest (hm : 6 ≤ m) : ∃ C : Part m, Largest C := by
  classical
  let U := Set.range (@Part.S m)
  have hp : U.Nonempty := by
    obtain ⟨C⟩ := initial (m:=m) (by omega) (by omega)
    exact ⟨C.S,C,rfl⟩
  obtain ⟨_,⟨C,rfl⟩,h⟩ := (Set.toFinite U).exists_maximal hp
  exact ⟨C,fun D hD => h (show D.S ∈ U from ⟨D,rfl⟩) hD⟩

theorem Largest.join {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {p q : W m} (hp : p ∈ C.S) (ht : TailEq p q) (he : C.z p = E (q 0+1))
    (hd : Allowed q (p 0+1)) : q ∈ C.S := by
  by_contra hq
  obtain ⟨D,hsub,hmem⟩ := attach C (by omega) (by omega) p q hp hq ht he hd
  exact hq (h D hsub hmem)

theorem Allowed.orb {x y : W m} {d : A} (a : Allowed x d) (b : Orb x y) : Allowed y d :=
  fun _ h => a _ (b.trans h)

/-- At an ordinary orbit, rotate and translate a one-coordinate change
    to align its new letter with the depth. -/
theorem Largest.change {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {x y : W m} {i : Fin (m+1)} (hx : x ∈ C.S) (hn : ¬Hub x) (ha : Apart x y i)
    (permit : ∀ d, Allowed x d → Allowed y (d + x i - y i)) : y ∈ C.S := by
  obtain ⟨d,ad,whole⟩ := C.ordinary x hx hn
  let t := d - y i - 1
  let p := tr (roll x i.val) t
  let q := tr (roll y i.val) t
  have op : Orb x p := (roll_orb x i.val (by omega)).trans (tr_orb _ _)
  have oq : Orb y q := (roll_orb y i.val (by omega)).trans (tr_orb _ _)
  have ep : p 0+1 = d + x i - y i := by
    simp only [p,tr,roll_hit,t]
    abel
  have eq : q 0+1 = d := by
    simp only [q,tr,roll_hit,t]
    abel
  have hy := h.join hm (whole _ op).1 (rolled_tail ha t)
    (by rw [eq]; exact (whole _ op).2) (by rw [ep]; exact (permit d ad).orb oq)
  exact C.orb (by omega) (by omega) oq.symm hy

theorem weight_apart {x y : W m} {i : Fin (m+1)} (h : Apart x y i) :
    weight x + y i = weight y + x i := by
  simp only [weight]
  rw [← Finset.sum_erase_add _ x (Finset.mem_univ i), ← Finset.sum_erase_add _ y (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, x j = ∑ j ∈ Finset.univ.erase i, y j :=
    Finset.sum_congr rfl fun j hj => h _ (Finset.mem_erase.mp hj).1
  rw [he]
  ac_rfl

theorem weight_reg (x : W m) : weight (reg x) = weight x + 1 := by
  unfold weight
  rw [Fin.sum_univ_castSucc (reg x),Fin.sum_univ_succ x]
  change (∑ i : Fin m, reg x i.castSucc) + last (reg x) = _
  simp only [reg,last_slide,slide_early]
  ac_rfl

theorem change_weight {x y : W m} {i : Fin (m+1)} (h : Apart x y i) (d : A) :
    d + x i - y i + weight y = d + weight x := by
  have e := weight_apart h
  calc
    _ = d + (weight y + x i) - y i := by abel
    _ = _ := by rw [← e]; abel

/-- Connect every vertex of a product of sets of allowed letters. -/
theorem fill_product (P : Fin (m+1) → A → Prop) (S : Set (W m))
    (h : ∀ (x y : W m) (i : Fin (m+1)), (∀ j, P j (x j)) → (∀ j, P j (y j)) →
      x ∈ S → Apart x y i → y ∈ S)
    (x : W m) (hx : ∀ j, P j (x j)) (h₀ : x ∈ S) (y : W m) (hy : ∀ j, P j (y j)) :
    y ∈ S := by
  let v := fun (u : Finset (Fin (m+1))) (i : Fin (m+1)) => if i ∈ u then y i else x i
  have ok : ∀ u j, P j (v u j) := by
    intro u j
    dsimp [v]
    split
    · exact hy j
    · exact hx j
  have all : ∀ u, v u ∈ S := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa [v] using h₀
    | @insert i s _ ih =>
      apply h _ _ i (ok s) (ok _) ih
      intro j hj
      simp [v,hj]
  simpa [v] using all Finset.univ

def Family (C : Part m) (i : Fin (m+1)) := ∀ x, Mark x i → x ∈ C.S

theorem fill_mark {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {x : W m} {i : Fin (m+1)} (hx : Mark x i) (e : x ∈ C.S) : Family C i := by
  let P := fun j a => (j = 0 → a = (1:A)) ∧ (j = i → a = 3) ∧ (j ≠ i → Bit a)
  have eq : ∀ y : W m, Mark y i ↔ ∀ j, P j (y j) := by
    intro y
    exact ⟨fun g j => ⟨fun q => q.symm ▸ g.head,fun q => q.symm ▸ g.hit,g.bits j⟩,
      fun g => ⟨hx.lo,hx.hi,(g 0).1 rfl,(g i).2.1 rfl,fun j => (g j).2.2⟩⟩
  intro y hy
  apply fill_product P C.S _ x ((eq _).mp hx) e y ((eq _).mp hy)
  intro u v j hu hv hmem ha
  have hmu := (eq _).mpr hu
  apply h.change hm hmem (Mark.out hm hmu) ha
  intro d ad
  apply mark_allowed hm ((eq _).mpr hv)
  rw [change_weight ha]
  exact (ad u (orfl u)).2 _ hmu

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

def spike (m : ℕ) : W m := fun k => if k = 0 then 1 else 0

theorem spike_hub (hm : 6 ≤ m) : InHub (roll (spike m) 4) (E 0) := by
  refine ⟨(0,2),m-3,?_,by omega,?_,rfl⟩
  · simp [stop]
  funext k
  by_cases hk : k.val + 4 < m+1
  · rw [roll_front _ _ _ hk]
    have ne : (⟨k.val+4,hk⟩ : Fin (m+1)) ≠ 0 := by intro he; have := congrArg Fin.val he; simp at this
    simp [spike, seg, show k.val < m-3 by omega, ne]
  · rw [roll_back _ _ (by omega) _ (by omega)]
    by_cases h : k.val = m-3
    · simp [spike, seg, h, show m-3+4-(m+1) = 0 by omega]
    · have ne : (⟨k.val+4-(m+1),by omega⟩ : Fin (m+1)) ≠ 0 := by
        intro he
        have := congrArg Fin.val he
        simp only [Fin.val_zero] at this
        omega
      simp only [spike,seg,if_neg ne,if_neg h, if_neg (show ¬k.val < m-3 by omega)]

theorem make_mark (x : W m) (bin : Binary x) (one : x 0 = 1)
    (i : Fin (m+1)) (lo : 1 ≤ i.val) (hi : i.val ≤ 4) :
    Mark (Function.update x i 3) i ∧ Apart x (Function.update x i 3) i := by
  have ne : (0:Fin (m+1)) ≠ i := by simp [Fin.ext_iff];omega
  refine ⟨⟨lo,hi,by simp [ne,one], by simp, ?_⟩,fun j hj => by simp [hj]⟩
  intro j hj
  simpa [hj] using bin j

theorem marked_start {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    (i : Fin (m+1)) (hi : i.val = 4) : Family C i := by
  let x := spike m
  let y := Function.update x i 3
  have bin : Binary x := by
    intro k
    unfold x spike
    split <;> simp [Bit]
  obtain ⟨hy,ha⟩ := make_mark x bin (by simp [x,spike]) i (by omega) (by omega)
  change Mark y i at hy
  apply fill_mark h hm hy
  have hp : InHub (roll x i.val) (E 0) := by rw [hi]; exact spike_hub hm
  obtain ⟨p₀,p₁⟩ := C.base _ _ hp
  have ht : TailEq (roll x i.val) (roll y i.val) := by
    simpa only [tr_zero] using rolled_tail ha 0
  have xi : x i = 0 := by simp [x,spike,show i ≠ 0 by simp [Fin.ext_iff,hi]]
  have wx : weight x = 1 := by simp [weight,x,spike]
  have wy : weight y = 0 := by
    have eq : weight x + y i = weight y + x i := weight_apart ha
    rw [wx,hy.hit,xi,add_zero] at eq
    exact eq.symm
  have ay : Allowed y 1 := mark_allowed hm hy (by rw [wy,hi];rfl)
  have oq : Orb y (roll y i.val) := roll_orb y i.val (by omega)
  apply C.orb (by omega) (by omega) oq.symm
  apply h.join hm p₀ ht
  · rw [roll_hit,hy.hit,p₁];rfl
  · rw [roll_hit,xi,zero_add];exact ay.orb oq

theorem residue_next (i : ℕ) (hi : 2 ≤ i) (ht : i ≤ 4) :
    residue i+1 = residue (i-1) := by
  interval_cases i <;> decide

/-- Move the mark one position towards the beginning, using the shift
    in the register to increase the prescribed residue by one. -/
theorem marked_next {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {i j : Fin (m+1)} (lo : 1 ≤ j.val) (hi : i.val ≤ 4)
    (eq : i.val = j.val+1) (old : Family C i) : Family C j := by
  let x : W m := fun k => if k = i then 3 else 1
  have mx : Mark x i := by
    refine ⟨by omega, hi, ?_,by simp [x],fun k hk => ?_⟩
    · simp [x,show (0:Fin (m+1)) ≠ i by simp [Fin.ext_iff];omega]
    · simp [x,hk,Bit]
  let u := Function.update x 0 3
  have ha : Apart x u 0 := fun k hk => by simp [u,hk]
  have uj (k : Fin m) : u k.succ = x k.succ := by simp [u]
  have edge (k : Fin m) : reg u k.castSucc = x k.succ := by rw [reg,slide_early,uj]
  have hit (k : Fin m) : k.succ = i ↔ k.castSucc = j := by
    simp [Fin.ext_iff, eq]
  have pm : Mark (reg u) j := by
    refine ⟨lo,by omega,?_,?_,?_⟩
    · let a : Fin m := ⟨0,by omega⟩
      have h0 : a.castSucc = 0 := rfl
      rw [← h0,edge]
      simp [x,show a.succ ≠ i by simp [a,Fin.ext_iff];omega]
    · let b : Fin m := ⟨j.val,by omega⟩
      have h1 : b.castSucc = j := rfl
      rw [← h1,edge,(hit b).mpr h1,mx.hit]
    · intro k
      refine Fin.lastCases ?_ (fun l => ?_) k
      · intro _
        change Bit (last (slide u (u 0+1)))
        rw [last_slide,show u 0 = 3 by simp [u]]
        exact Or.inl rfl
      · intro ne
        rw [edge]
        exact mx.bits _ (mt (hit l).mp ne)
  apply fill_mark h hm pm
  apply C.orb (by omega) (by omega) (oreg u)
  apply h.change hm (old x mx) (Mark.out hm mx) ha
  intro d hd
  apply Allowed.orb _ (oreg u).symm
  apply mark_allowed hm pm
  rw [weight_reg, ← add_assoc, change_weight ha, (hd x (orfl _)).2 i mx,
      residue_next _ (by omega) hi,show i.val-1 = j.val by omega]

theorem marked_all {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {x : W m} {i : Fin (m+1)} (hx : Mark x i) : x ∈ C.S := by
  have all : ∀ k : ℕ, k ≤ 4 → 1 ≤ k → ∀ j : Fin (m+1), j.val = k → Family C j := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact fun _ j hj => marked_start h hm j hj
    | of_succ k hk ih =>
      intro hk' j hj
      let i : Fin (m+1) := ⟨k+1,by omega⟩
      exact marked_next h hm (by omega) (show i.val ≤ 4 from hk)
        (by simp [i,hj]) (ih (by omega) i rfl)
  exact all _ hx.hi hx.lo _ rfl x hx

theorem anchored_binary {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {x : W m} (hb : Binary x) (hx : x 0 = 1) : x ∈ C.S := by
  have cover : ∀ a : A, ∃ k : Fin 5, 1 ≤ k.val ∧ residue k.val = a := by decide
  obtain ⟨k,hk,he⟩ := cover (weight x)
  let i : Fin (m+1) := ⟨k.val,by omega⟩
  let y := Function.update x i 3
  obtain ⟨hy,ha⟩ := make_mark x hb hx i hk (by dsimp [i];omega)
  have rev : Apart y x i := fun j hj => (ha j hj).symm
  apply h.change hm (marked_all h hm hy) (Mark.out hm hy) rev
  intro d ad
  have eq := change_weight rev d
  rw [(ad y (orfl y)).2 _ hy,show residue i.val = weight x from he] at eq
  rw [add_right_cancel (eq.trans (zero_add _).symm)]
  exact bin_allowed hm hb

theorem binary_all {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {x : W m} (hb : Binary x) : x ∈ C.S := by
  classical
  by_cases e : ∃ i, x i = 1
  · let s := Finset.univ.filter (fun i => x i = 1)
    have hs : s.Nonempty := by
      obtain ⟨i,hi⟩ := e
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let j := s.min' hs
    have head : roll x j.val 0 = 1 := by
      rw [roll_hit]; exact (Finset.mem_filter.mp (s.min'_mem hs)).2
    apply C.orb (by omega) (by omega) (roll_orb x j.val (by omega)).symm
    apply anchored_binary h hm _ head
    intro i
    by_cases hi : i.val + j.val < m+1
    · rw [roll_front _ _ _ hi];exact hb _
    · let k : Fin (m+1) := ⟨i.val+j.val-(m+1),by omega⟩
      rw [roll_back _ _ (by omega) _ (by omega)]
      have hk : k.val < j.val := by dsimp [k];omega
      rcases hb k with g|g
      · exact Or.inr (by change x k+1 = 1; rw [g,zero_add])
      · have he : j ≤ k := s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)
        exact False.elim ((not_lt.mpr he) hk)
  · have eq : x = root m := by
      funext k
      exact (hb k).resolve_right (fun g => e ⟨k,g⟩)
    rw [eq]
    exact (C.base _ _ (root_in (by omega))).1

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

theorem freely {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {x y : W m} {i : Fin (m+1)} (hx : x ∈ C.S) (hn : ¬Hub x)
    (ha : Apart x y i) : y ∈ C.S := by
  by_contra hy
  apply hy
  apply h.change hm hx hn ha
  intro _ _ v ho
  have bad : v ∉ C.S := fun hv => hy (C.orb (by omega) (by omega) ho.symm hv)
  exact ⟨fun hv => (bad (binary_all h hm hv)).elim,
    fun _ hv => (bad (marked_all h hm hv)).elim⟩

/- Cover the subcube starting in 1, 3 and ending in 0 first.
   Each such word is outside the initial cycle. -/
def Lock (k : Fin (m+1)) (a : A) : Prop :=
  (k.val = 0 → a = 1) ∧ (k.val = 1 → a = 3) ∧ (k.val = m → a = 0)

theorem lock_hub (hm : 6 ≤ m) {x : W m} (g : ∀ j, Lock j (x j)) : ¬Hub x := by
  intro he
  have hl : last x = 0 := (g _).2.2 rfl
  have hb := (hub_endpoints (by omega) he ((g 0).1 rfl) (Or.inl hl)).1
  let j : Fin (m+1) := ⟨1,by omega⟩
  have h3 := hb j
  rw [(g j).2.1 rfl] at h3
  exact (show ¬Bit 3 by unfold Bit; decide) h3

theorem all_locked {C : Part m} (h : Largest C) (hm : 6 ≤ m) {y : W m}
    (hy : ∀ j, Lock j (y j)) : y ∈ C.S := by
  let i : Fin (m+1) := ⟨1,by omega⟩
  let x : W m := fun k => if k.val = 0 then 1 else if k.val = 1 then 3 else 0
  have mx : Mark x i := by
    refine ⟨le_rfl,by simp [i],by simp [x],by simp [x,i],?_⟩
    intro k hn
    have ne : k.val ≠ 1 := fun e => hn (Fin.ext e)
    simp only [x,if_neg ne]
    split <;> simp [Bit]
  have gx : ∀ k, Lock k (x k) := by
    intro k
    refine ⟨fun he => ?_,fun he => ?_,fun he => ?_⟩
    · simp only [x,he,if_true]
    · simp only [x,he,one_ne_zero,if_false,if_true]
    · simp only [x,he,if_neg (show m ≠ 0 by omega),if_neg (show m ≠ 1 by omega)]
  exact fill_product Lock C.S
    (fun _ _ _ gu _ hu ha => freely h hm hu (lock_hub hm gu) ha)
    x gx (marked_all h hm mx) y hy

theorem all_anchors {C : Part m} (h : Largest C) (hm : 6 ≤ m) {x : W m}
    (hh : x 0 = 1) (hl : last x = 0) : x ∈ C.S := by
  let i : Fin (m+1) := ⟨1,by omega⟩
  let y := Function.update x i 3
  have gy : ∀ k, Lock k (y k) := by
    intro k
    refine ⟨fun a => ?_, fun a => ?_,fun a => ?_⟩
    · rw [show k = 0 from Fin.ext a]
      have e : (0 : Fin (m+1)) ≠ i := by simp [i,Fin.ext_iff]
      simp [y,e,hh]
    · rw [show k = i from Fin.ext a]
      simp [y]
    · have ne : k ≠ i := by simp [Fin.ext_iff,i,a];omega
      rw [show y k = x k from Function.update_of_ne ne _ _, show k = Fin.last m from Fin.ext a]
      exact hl
  exact freely h hm (all_locked h hm gy) (lock_hub hm gy)
    (i:=i) (fun j hj => Function.update_of_ne hj _ _)

def Different (x : W m) : Prop :=
  ∃ i j : Fin (m+1), 0 < i.val ∧ i.val < m ∧ 0 < j.val ∧ j.val < m ∧ x i ≠ x j

theorem interior {C : Part m} (h : Largest C) (hm : 6 ≤ m)
    {x : W m} (hx : Different x) : x ∈ C.S := by
  let p := Function.update x 0 (last x+1)
  let t := -last x
  let y := tr p t
  have hp : Apart p x 0 := fun j hj => Function.update_of_ne hj _ _
  have hh : y 0 = 1 := by
    simp only [y,tr,p,Function.update_self,t]
    abel
  have hl : last y = 0 := by
    change p (Fin.last m) + t = 0
    rw [hp _ (by simp [Fin.ext_iff];omega)]
    exact add_neg_cancel _
  have ho : Orb p y := tr_orb p t
  have hnp : ¬Hub p := by
    intro g
    have hg := hub_orb (by omega) (by omega) ho g
    obtain ⟨i,j,h₁,h₂,h₃,h₄,ne⟩ := hx
    have e := (hub_endpoints (by omega) hg hh (Or.inl hl)).2 i j h₁ h₂ h₃ h₄
    change p i + t = p j + t at e
    rw [hp i (by intro h;subst i;simp at h₁),hp j (by intro h;subst j;simp at h₃)] at e
    exact ne (add_right_cancel e)
  exact freely h hm (C.orb (by omega) (by omega) ho.symm (all_anchors h hm hh hl)) hnp hp

theorem interior_next (hm : 6 ≤ m) (x : W m) (hx : ¬Different x) (hf : ¬Flat x) :
    Different (reg x) := by
  let i : Fin m := ⟨1,by omega⟩
  let j : Fin m := ⟨m-1,by omega⟩
  have hi : i.succ.val = 2 := rfl
  have hj : j.succ = Fin.last m := Fin.ext (by simp [j];omega)
  refine ⟨i.castSucc,j.castSucc,by simp [i],i.isLt,by simp [j];omega,j.isLt,?_⟩
  rw [reg,slide_early,slide_early,hj]
  intro e
  apply hf
  intro k
  by_cases he : k.succ.val = m
  · exact congrArg x (show k.succ = Fin.last m from Fin.ext he)
  · have h' : x k.succ = x i.succ := by
      by_contra ne
      exact hx ⟨_,_, by simp,by omega,by omega,by omega,ne⟩
    exact h'.trans e

theorem full (hm : 6 ≤ m) : ∃ C : Part m, ∀ x, x ∈ C.S := by
  obtain ⟨C,h⟩ := get_largest hm
  refine ⟨C,fun x => ?_⟩
  by_cases hf : Flat x
  · obtain ⟨v,g⟩ := flat_hub (by omega) (by omega) hf
    exact (C.base x v g).1
  by_cases hx : Different x
  · exact interior h hm hx
  exact C.orb (by omega) (by omega) (oreg x).symm (interior h hm (interior_next hm x hx hf))

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

/- Singletons and the two adjacent pairs not containing zero.
   Together these give all six comparisons, up to reversal. -/
abbrev Cut := Fin 6

def flag (r : Cut) : A → ℤ :=
  (![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1],
     ![0,1,1,0], ![0,0,1,1]] : Cut → A → ℤ) r

def val (r : Cut) (z : Z) := ∑ a, flag r a * z a
def count (r : Cut) (x : W m) := ∑ i, flag r (x i)
def score (r : Cut) (x : W m) (z : Z) := count r x + val r z

theorem val_unit (r : Cut) (a : A) : val r (E a) = flag r a := by
  simp [val,E]

theorem val_change (r : Cut) (z : Z) (a b : A) :
    val r (z + E a - E b) = val r z + flag r a - flag r b := by
  simp only [val, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [show (∑ i, flag r i * E a i) = flag r a from val_unit r a,
    show (∑ i, flag r i * E b i) = flag r b from val_unit r b]

theorem score_step (C : Part m) (r : Cut) (x : W m) (hx : x ∈ C.S) :
    score r (C.σ x) (C.z (C.σ x)) =
      score r x (C.z x) + flag r (x 0+1) - flag r (x 0) := by
  have e : count r (C.σ x) + flag r (x 0) = count r x + flag r (last (C.σ x)) := by
    unfold count
    rw [Fin.sum_univ_castSucc (fun i => flag r (C.σ x i)),
      Fin.sum_univ_succ (fun i => flag r (x i))]
    simp only [C.shift x, last]
    ac_rfl
  rw [score, score, (C.step x hx).2, val_change]
  omega

theorem flag_bit (r : Cut) (a : A) : flag r a = 0 ∨ flag r a = 1 :=
  (show ∀ r : Cut, ∀ a : A, flag r a = 0 ∨ flag r a = 1 by decide) r a

theorem count_at (r : Cut) (x : W m) (k : Fin (m+1)) :
    flag r (x k) ≤ count r x ∧ count r x ≤ (m:ℤ) + flag r (x k) := by
  let s := Finset.univ.erase k
  have lo : (0:ℤ) ≤ ∑ j ∈ s, flag r (x j) := by
    apply Finset.sum_nonneg
    intro j _
    have := flag_bit r (x j)
    omega
  have hi : ∑ j ∈ s, flag r (x j) ≤ (m:ℤ) := by
    calc
      _ ≤ ∑ _j ∈ s, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        have := flag_bit r (x j)
        omega
      _ = _ := by simp [s,Finset.card_erase_of_mem]
  rw [count, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  unfold s at lo hi
  omega

def Fits (r : Cut) (x : W m) (z : Z) : Prop :=
  (-1 ≤ val r z ∧ val r z ≤ 1) ∧
  (val r z = -1 → ∃ i, flag r (x i) = 1) ∧
  (val r z = 1 → ∃ i, flag r (x i) = 0)

theorem fits_score {r : Cut} {x : W m} {z : Z} (h : Fits r x z) :
    0 ≤ score r x z ∧ score r x z ≤ (m:ℤ)+1 := by
  obtain ⟨⟨lo,hi⟩,neg,pos⟩ := h
  have ha := count_at r x 0
  have hb := flag_bit r (x 0)
  unfold score
  constructor
  · by_cases e : val r z = -1
    · obtain ⟨i,he⟩ := neg e
      have := count_at r x i
      omega
    omega
  · by_cases e : val r z = 1
    · obtain ⟨i,he⟩ := pos e
      have := count_at r x i
      omega
    omega

/-- The two indicated letters are present throughout the corresponding
    part of a segment. Check its correction on the six possible cuts. -/
def Test (r : Cut) (u : Row) (b : A) : Prop :=
  (-1 ≤ val r (offset u) ∧ val r (offset u) ≤ 1) ∧
  (val r (offset u) = -1 → flag r u.2 = 1 ∨ flag r b = 1) ∧
  (val r (offset u) = 1 → flag r u.2 = 0 ∨ flag r b = 0)

theorem hub_table : ∀ (r : Cut) (u : Row),
    Test r u u.1 ∧ (u.2 ≠ u.1 → u.2 ≠ u.1+1 → Test r u (u.1+1)) := by
  unfold Test
  decide +kernel

theorem fits_hub (hm : 6 ≤ m) (r : Cut) {x : W m} {z : Z} (h : InHub x z) :
    Fits r x z := by
  obtain ⟨u,i,hl,hu,rfl,rfl⟩ := h
  let y : W m := seg u i
  have hc : y ⟨i,by omega⟩ = u.2 := by simp [y,seg]
  obtain ⟨k,hk⟩ : ∃ k, Test r u (y k) := by
    by_cases e : i = 0
    · subst i
      refine ⟨Fin.last m,?_⟩
      rw [show y (Fin.last m) = u.1+1 by simp [y,seg,show m ≠ 0 by omega]]
      apply (hub_table r u).2
      · intro he; simp [stop,he] at hl;omega
      · intro he; simp [stop,he] at hl
    · refine ⟨0,?_⟩
      rw [show y 0 = u.1 by simp [y,seg,show 0 < i by omega]]
      exact (hub_table r u).1
  have witness (v : ℤ) (ht : flag r u.2 = v ∨ flag r (y k) = v) :
      ∃ j, flag r (y j) = v := by
    rcases ht with he|he
    · exact ⟨_, (congrArg (flag r) hc).trans he⟩
    · exact ⟨k,he⟩
  exact ⟨hk.1,fun e => witness _ (hk.2.1 e),fun e => witness _ (hk.2.2 e)⟩

theorem flag_shape : ∀ r : Cut,
    (∀ a b : A, flag r a = 1 → flag r b = 1 → a = b) ∨
    (flag r 0 = 0 ∧ ∃ t : A, ∀ a : A, flag r a = 1 → Bit (a+t)) := by
  unfold Bit
  decide +kernel

theorem fits_normal (hm : 6 ≤ m) (r : Cut) {x : W m} (hf : ¬Hub x)
    {d : A} (hd : Allowed x d) : Fits r x (E d) := by
  unfold Fits
  rw [val_unit]
  have he := flag_bit r d
  refine ⟨by omega,by intro;omega,?_⟩
  intro h
  by_contra hn
  have all (i) : flag r (x i) = 1 := (flag_bit _ _).resolve_left (fun e => hn ⟨i,e⟩)
  rcases flag_shape r with one|⟨hz,t,ht⟩
  · exact hf (flat_hub (by omega) (by omega) (fun j => one _ _ (all j.succ) (all (Fin.last m))))
  · have bin : Binary (tr x t) := fun i => ht _ (all i)
    have eq := (hd _ (tr_orb x t)).1 bin
    rw [eq,hz] at h
    omega

theorem bounded (hm : 6 ≤ m) (C : Part m) (r : Cut) (x : W m) (hx : x ∈ C.S) :
    0 ≤ score r x (C.z x) ∧ score r x (C.z x) ≤ (m:ℤ)+1 := by
  apply fits_score
  by_cases he : Hub x
  · obtain ⟨z,hz⟩ := he
    rw [(C.base x z hz).2]
    exact fits_hub hm r hz
  obtain ⟨d,hd,ho⟩ := C.ordinary x hx he
  rw [(ho _ (orfl x)).2]
  exact fits_normal hm r he hd

end FourLetter

namespace FourLetter
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

def state (C : Part m) (s : ℕ) := (C.σ ^ s) (root m)
def readout (C : Part m) (s : ℕ) := state C s 0

theorem state_next (C : Part m) (s : ℕ) : state C (s+1) = C.σ (state C s) := by
  rw [state, state, pow_succ', Perm.mul_apply]

theorem window (C : Part m) (s : ℕ) (i : Fin (m+1)) : readout C (s+i.val) = state C s i := by
  induction i using Fin.induction generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show s + k.succ.val = s+1+k.castSucc.val by simp;omega, ih, state_next, C.shift]

-- The permutation has a single cycle on the entire set of windows.
theorem circle (C : Part m) (hall : ∀ x, x ∈ C.S) :
    IsDeBruijn (m+1) 4 (readout C) := by
  classical
  have hc : C.σ.IsCycleOn (↑(Finset.univ : Finset (W m))) := by
    refine ⟨by simp, fun x _ y _ => ?_⟩
    exact (C.conn x (hall x)).symm.trans (C.conn y (hall y))
  have period (s : ℕ) : state C s = root m ↔ 4^(m+1) ∣ s := by
    have card : (Finset.univ : Finset (W m)).card = 4^(m+1) := by simp [W,A]
    rw [← card]
    exact hc.pow_apply_eq (Finset.mem_univ _)
  have sep (i j : ℕ) (hij : i ≤ j) (hj : j < 4^(m+1)) (he : state C i = state C j) :
      i = j := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hij
    unfold state at he
    rw [pow_add,Perm.mul_apply] at he
    have hz := Nat.eq_zero_of_dvd_of_lt ((period t).mp ((C.σ^i).injective he.symm)) (by omega)
    omega
  constructor
  · intro i
    have e := (period _).mpr (dvd_refl (4^(m+1)))
    unfold readout state
    rw [pow_add,Perm.mul_apply,show (C.σ ^ (4^(m+1))) (root m) = _ from e]
  · intro i j hi hj h
    have he : state C i = state C j := by
      funext k
      rw [← window, ← window]
      exact h k.val k.isLt
    rcases le_total i j with e|e
    · exact sep _ _ e hj he
    · exact (sep _ _ e hi he.symm).symm

def Reflects (r : Cut) (a b : A) : Prop :=
  ∀ c : A, flag r (c+1) - flag r c =
    (if c = a then (1:ℤ) else 0) - (if c = b then 1 else 0)

theorem comparisons : ∀ a b : A, a = b ∨ (∃ r, Reflects r a b) ∨ (∃ r, Reflects r b a) := by
  unfold Reflects
  decide +kernel

def level (C : Part m) (r : Cut) (s : ℕ) := score r (state C s) (C.z (state C s))

theorem telescope (C : Part m) (hall : ∀ x, x ∈ C.S) (s L : ℕ)
    (r : Cut) (a b : A) (hr : Reflects r a b) :
    level C r (s+L) - level C r s =
      (occ (readout C) a s L : ℤ) - occ (readout C) b s L := by
  induction L with
  | zero => simp [occ]
  | succ L ih =>
    have step : level C r (s+L+1) = level C r (s+L) + flag r (readout C (s+L)+1)
        - flag r (readout C (s+L)) := by
      unfold level readout
      rw [state_next,score_step _ _ _ (hall _)]
    rw [Nat.add_succ, Nat.succ_eq_add_one (s+L), step, occ_succ, occ_succ]
    have e := hr (readout C (s+L))
    split_ifs at e ⊢ <;> omega

theorem block_bound (hm : 6 ≤ m) (C : Part m) (hall : ∀ x, x ∈ C.S)
    (s L : ℕ) (a b : A) : occ (readout C) a s L ≤ occ (readout C) b s L + (m+1) := by
  have bounds (r : Cut) (t : ℕ) : 0 ≤ level C r t ∧ level C r t ≤ (m:ℤ)+1 :=
    bounded hm C r _ (hall _)
  rcases comparisons a b with e|⟨r,hr⟩|⟨r,hr⟩
  · subst b; omega
  · have := telescope C hall s L r a b hr
    have := bounds r s
    have := bounds r (s+L)
    omega
  · have := telescope C hall s L r b a hr
    have := bounds r s
    have := bounds r (s+L)
    omega

/-- The construction works from order seven on. The bound holds on
    blocks of every length in the periodic extension. -/
theorem four (n : ℕ) (hn : 7 ≤ n) :
    ∃ w : ℕ → Fin 4, IsDeBruijn n 4 w ∧
      ∀ s L (a b : Fin 4), occ w a s L ≤ occ w b s L + n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨C,hall⟩ := full (m:=m) (by omega)
  exact ⟨readout C, circle C hall, block_bound (by omega) C hall⟩

end FourLetter

theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1.H3 := by
  intro n hn
  obtain ⟨w,hw,hb⟩ := FourLetter.four n (by omega)
  exact ⟨w,hw,fun s L a b _ => hb s L a b⟩
