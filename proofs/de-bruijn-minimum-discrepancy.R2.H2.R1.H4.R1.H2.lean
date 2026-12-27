import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1

-- Credit: @Cameron-Lyons
-- Five letters at every order n ≥ 3. The proof works on blocks of arbitrary length.
-- The stars, marker families and contacts for n ≥ 6 are based on the construction
-- of @sturdy4days in Left to Solve desk note 3221752 (27 December 2026).
-- The underlying cycling register is from Álvarez, Becher, Mereb, Pajor and Soto,
-- arXiv:2407.17367. We use the permutation lemmas in R2 by @circular-reference-101.
-- The three short certificates were generated separately.

-- For n ≥ 6 each window carries one extra symbol called its depth. With that
-- symbol included, the change in the histogram at every step is e_(x+1) - e_x
-- for the outgoing letter x. On every singleton or cyclically adjacent pair the
-- corresponding count stays in [0,n]. The stars protect the windows that could
-- violate this condition. We connect their cycles to the marker orbits, assign
-- the remaining free depths by maximality, and join all cycles by swaps.

namespace DBFive
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

abbrev A := Fin 5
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
  · change Orb x (tr x 4)
    rw [show (4:A) = 2+2 by decide, ← tr_add]
    have h := tr_one (tr x 2)
    rw [show tr (tr x 2) 2 = tr (tr (tr x 2) 1) 1 by rw [tr_add (tr x 2) 1 1];rfl]
    exact two.trans (h.trans (tr_one _))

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

end DBFive

/- The blank templates, five ordinary families and six auxiliary words
   follow @sturdy4days, Left to Solve desk note 3221752 (27 Dec 2026).
   We use zero-based indices and write m = n-1. -/
namespace DBFive

variable {m : ℕ}

def Bit (a : A) := a = 0 ∨ a = 1
def Binary (x : W m) := ∀ i, Bit (x i)
def digit (x : W m) (i : ℕ) : A := if h : i < m+1 then x ⟨i,h⟩ else 0

theorem digit_fin (x : W m) (i : Fin (m+1)) : digit x i.val = x i := by
  unfold digit
  rw [dif_pos i.isLt]

theorem digit_zero (x : W m) : digit x 0 = x 0 := by
  simp [digit]

theorem digit_last (x : W m) : digit x m = last x := by
  simp [digit,last,Fin.last]

def MainStar (x : W m) (i : Fin (m+1)) : Prop :=
  i.val = 1 ∧ x 0 = 1 ∧ (∀ j, 2 ≤ j.val → Bit (x j)) ∧
    ((∃ j, 3 ≤ j.val ∧ j.val < m ∧ x j = 1) ∨ (digit x 2 = 1 ∧ last x = 1))

def StarB (x : W m) (i : Fin (m+1)) : Prop :=
  i.val = 2 ∧ x 0 = 1 ∧ ∀ j, j.val ≠ 0 → j.val ≠ 2 → x j = 0

def StarC (x : W m) (i : Fin (m+1)) : Prop :=
  i.val = m ∧ x 0 = 1 ∧ digit x 1 = 1 ∧ ∀ j, 2 ≤ j.val → j.val < m → x j = 0

def StarRep (x : W m) (i : Fin (m+1)) : Prop := MainStar x i ∨ StarB x i ∨ StarC x i
def Special (x : W m) : Prop := ∃ y i, StarRep y i ∧ Orb y x
def Ordinary (x : W m) : Prop := ¬ Special x

def Pat (r a b c : A) : Prop :=
  (r = 0 ∧ a = 1 ∧ b = 4 ∧ Bit c) ∨
  (r = 2 ∧ a = 4 ∧ b = 2 ∧ Bit c) ∨
  (r = 3 ∧ a = 0 ∧ Bit b ∧ c = 3) ∨
  (r = 4 ∧ a = 1 ∧ Bit b ∧ c = 4) ∨
  (r = 1 ∧ a = 4 ∧ Bit b ∧ c = 2)

def AuxPat (r a b c : A) : Prop :=
  (r = 4 ∧ a = 0 ∧ b = 1 ∧ c = 4) ∨
  (r = 4 ∧ a = 1 ∧ b = 0 ∧ c = 2) ∨
  (r = 2 ∧ a = 1 ∧ b = 2 ∧ c = 0) ∨
  (r = 3 ∧ a = 2 ∧ b = 0 ∧ c = 0) ∨
  (r = 1 ∧ a = 3 ∧ b = 1 ∧ c = 0) ∨
  (r = 1 ∧ a = 4 ∧ b = 1 ∧ c = 0)

def Family (x : W m) (r : A) : Prop :=
  x 0 = 1 ∧ Pat r (digit x 1) (digit x 2) (digit x 3) ∧ ∀ j, 4 ≤ j.val → Bit (x j)

def Aux (x : W m) (r : A) : Prop :=
  x 0 = 1 ∧ AuxPat r (digit x 1) (digit x 2) (digit x 3) ∧ ∀ j, 4 ≤ j.val → x j = 0

def Marker (x : W m) (r : A) : Prop := Family x r ∨ Aux x r

def weight (x : W m) : A := ∑ i, x i

theorem Special.orb {x y : W m} (hx : Special x) (h : Orb x y) : Special y := by
  obtain ⟨z,i,g,o⟩ := hx
  exact ⟨z,i,g,o.trans h⟩

theorem Ordinary.orb {x y : W m} (hx : Ordinary x) (h : Orb x y) : Ordinary y :=
  fun e => hx (e.orb h.symm)

def atPhase (x : W m) (q : Fin (m+1)) (c : A) := tr (roll x q.val) c

def UniqueStars (m : ℕ) : Prop :=
  ∀ (x : W m) (i : Fin (m+1)), StarRep x i →
    ∀ (q : Fin (m+1)) (c : A) (j : Fin (m+1)), StarRep (atPhase x q c) j →
      q.val = 0 ∧ c = 0 ∧ i = j

def MarkersOK (m : ℕ) : Prop :=
  (∀ (x : W m) (r : A), Marker x r → Ordinary x) ∧
    (∀ (x : W m) (r : A), Marker x r → ∀ (y : W m) (s : A), Marker y s →
      Orb x y → r - weight x = s - weight y)

end DBFive

namespace DBFive
open OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

/-- The construction will work on blocks of arbitrary length. -/
def Sol (n : ℕ) := ∃ w : ℕ → A, IsDeBruijn n 5 w ∧
  ∀ s L (a b : A), occ w a s L ≤ occ w b s L + n

-- Singletons and adjacent pairs around the pentagon.
abbrev Cut := Fin 10
def flag (r : Cut) : A → ℤ :=
  (![![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0], ![0,0,0,1,0], ![0,0,0,0,1],
     ![1,1,0,0,0], ![0,1,1,0,0], ![0,0,1,1,0], ![0,0,0,1,1], ![1,0,0,0,1]] : Cut → A → ℤ) r

def Reflects (r : Cut) (a b : A) : Prop :=
  ∀ c : A, flag r (c+1) - flag r c =
    (if c = a then (1:ℤ) else 0) - (if c = b then 1 else 0)

theorem comparisons : ∀ a b : A, a = b ∨ (∃ r, Reflects r a b) ∨ (∃ r, Reflects r b a) := by
  unfold Reflects
  decide +kernel

theorem flag_bit : ∀ (r : Cut) (a : A), flag r a = 0 ∨ flag r a = 1 := by decide +kernel

theorem telescope {n : ℕ} (w : ℕ → A) (H : Cut → ℕ → ℤ)
    (hs : ∀ r i, H r (i+1) = H r i + flag r (w i+1) - flag r (w i))
    (hr : ∀ r i, 0 ≤ H r i ∧ H r i ≤ (n:ℤ)) :
    ∀ s L (a b : A), occ w a s L ≤ occ w b s L + n := by
  have pair (s L : ℕ) (a b : A) (r : Cut) (e : Reflects r a b) :
      occ w a s L ≤ occ w b s L + n ∧ occ w b s L ≤ occ w a s L + n := by
    have diff : H r (s+L) - H r s = (occ w a s L : ℤ) - occ w b s L := by
      induction L with
      | zero => simp [occ]
      | succ L ih =>
        rw [Nat.add_succ,Nat.succ_eq_add_one (s+L),hs,occ_succ,occ_succ]
        have he := e (w (s+L))
        split_ifs at he ⊢ <;> omega
    have := hr r s
    have := hr r (s+L)
    omega
  intro s L a b
  rcases comparisons a b with e|⟨r,hr'⟩|⟨r,hr'⟩
  · subst b; omega
  · exact (pair s L a b r hr').1
  · exact (pair s L b a r hr').2

end DBFive

namespace DBFive
open Equiv OMA.S_de_bruijn_minimum_discrepancy OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

/-- The extra letter at each window is its depth. A step either passes it on
    or exchanges it with the register's usual output. -/
def Keeps (d : W m → A) (x y : W m) : Prop :=
  (last y = x 0+1 ∧ d y = d x) ∨ (last y = d x ∧ d y = x 0+1)

def Works (d : W m → A) (σ : Perm (W m)) : Prop :=
  Shifts σ ∧ ∀ x, Keeps d x (σ x)

def Link (d : W m → A) (p q : W m) : Prop :=
  TailEq p q ∧ d p = q 0 + 1 ∧ d q = p 0 + 1

def Safe (d : W m → A) : Prop :=
  ∀ (x : W m) (r : Cut), flag r (d x) = 1 → ∃ i, flag r (x i) = 0

theorem Link.flip {d : W m → A} {p q : W m} (h : Link d p q) : Link d q p :=
  ⟨fun i => (h.1 i).symm,h.2.2,h.2.1⟩

theorem Link.same {d : W m → A} {p q y : W m} (h : Link d p q) (g : Keeps d q y) :
    Keeps d p y := by
  rcases g with ⟨a,b⟩|⟨a,b⟩
  · right; exact ⟨a.trans h.2.1.symm,b.trans h.2.2⟩
  · left; exact ⟨a.trans h.2.2,b.trans h.2.1.symm⟩

theorem Works.swap {d : W m → A} {σ : Perm (W m)} {p q : W m}
    (h : Works d σ) (g : Link d p q) : Works d (σ * Equiv.swap p q) := by
  classical
  constructor
  · intro x i
    by_cases e : x = p
    · subst x
      rw [Perm.mul_apply,swap_apply_left,h.1 q i,g.1 i]
    by_cases f : x = q
    · subst x
      rw [Perm.mul_apply,swap_apply_right,h.1 p i,g.1 i]
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne e f,h.1 x i]
  · intro x
    by_cases e : x = p
    · subst x
      rw [Perm.mul_apply,swap_apply_left]
      exact g.same (h.2 _)
    by_cases f : x = q
    · subst x
      rw [Perm.mul_apply,swap_apply_right]
      exact g.flip.same (h.2 _)
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne e f]
    exact h.2 x

def Closes (σ : Perm (W m)) (d : W m → A) (P : W m → Prop) : Prop :=
  (∀ x, P x → P (σ x)) ∧ ∀ x y, Link d x y → P x → P y

def Connected (σ : Perm (W m)) (d : W m → A) : Prop :=
  ∀ P : W m → Prop, Closes σ d P → (∃ x, P x) → ∀ x, P x

theorem oneCycle {σ : Perm (W m)} {d : W m → A} (hw : Works d σ)
    (hc : Connected σ d) (a : W m) :
    ∃ τ : Perm (W m), Works d τ ∧ ∀ x, τ.SameCycle a x := by
  classical
  let Pool := fun τ : Perm (W m) => Works d τ ∧ ∀ x, τ.SameCycle x (σ x)
  let U := {s : Set (W m) | ∃ τ : Perm (W m), Pool τ ∧ s = {x | τ.SameCycle a x}}
  have hU : U.Nonempty :=
    ⟨{x | σ.SameCycle a x},σ,⟨hw,fun x => ⟨1,by simp⟩⟩,rfl⟩
  obtain ⟨_,⟨τ,⟨good,stay⟩,rfl⟩,big⟩ := (Set.toFinite U).exists_maximal hU
  refine ⟨τ,good,hc (τ.SameCycle a) ⟨fun x hx => hx.trans (stay x),?_⟩
    ⟨a,Perm.SameCycle.refl _ _⟩⟩
  intro x y l hx
  by_cases e : τ.SameCycle x y
  · exact hx.trans e
  let ρ := τ * Equiv.swap x y
  have hρ : Pool ρ := ⟨good.swap l,fun t => merge_mono τ x y e (stay t)⟩
  have sub : {z | τ.SameCycle a z} ⊆ {z | ρ.SameCycle a z} := fun _ h => merge_mono τ x y e h
  exact big (show {z | ρ.SameCycle a z} ∈ U from ⟨ρ,hρ,rfl⟩) sub
    ((merge_mono τ x y e hx).trans (merge_xy τ x y e))

end DBFive

namespace DBFive
open Equiv OMA.S_de_bruijn_minimum_discrepancy

variable {m : ℕ}

def root (m : ℕ) : W m := fun _ => 0

def state (σ : Perm (W m)) (s : ℕ) := (σ ^ s) (root m)
def readout (σ : Perm (W m)) (s : ℕ) := state σ s 0

theorem state_next (σ : Perm (W m)) (s : ℕ) : state σ (s+1) = σ (state σ s) := by
  rw [state, state, pow_succ', Perm.mul_apply]

theorem window (σ : Perm (W m)) (sh : Shifts σ) (s : ℕ) (i : Fin (m+1)) : readout σ (s+i.val) = state σ s i := by
  induction i using Fin.induction generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show s + k.succ.val = s+1+k.castSucc.val by simp;omega, ih, state_next, sh]

-- The permutation has a single cycle on the entire set of windows.
theorem circle (σ : Perm (W m)) (sh : Shifts σ) (hσ : ∀ x, σ.SameCycle (root m) x) :
    IsDeBruijn (m+1) 5 (readout σ) := by
  classical
  have hc : σ.IsCycleOn (↑(Finset.univ : Finset (W m))) := by
    refine ⟨by simp, fun x _ y _ => ?_⟩
    exact (hσ x).symm.trans (hσ y)
  have period (s : ℕ) : state σ s = root m ↔ 5^(m+1) ∣ s := by
    have card : (Finset.univ : Finset (W m)).card = 5^(m+1) := by simp [W,A]
    rw [← card]
    exact hc.pow_apply_eq (Finset.mem_univ _)
  have sep (i j : ℕ) (hij : i ≤ j) (hj : j < 5^(m+1)) (he : state σ i = state σ j) :
      i = j := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hij
    unfold state at he
    rw [pow_add,Perm.mul_apply] at he
    have hz := Nat.eq_zero_of_dvd_of_lt ((period t).mp ((σ^i).injective he.symm)) (by omega)
    omega
  constructor
  · intro i
    have e := (period _).mpr (dvd_refl (5^(m+1)))
    unfold readout state
    rw [pow_add,Perm.mul_apply,show (σ ^ (5^(m+1))) (root m) = _ from e]
  · intro i j hi hj h
    have he : state σ i = state σ j := by
      funext k
      rw [← window σ sh, ← window σ sh]
      exact h k.val k.isLt
    rcases le_total i j with e|e
    · exact sep _ _ e hj he
    · exact (sep _ _ e hi he.symm).symm

def count (r : Cut) (x : W m) := ∑ i, flag r (x i)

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

def score (d : W m → A) (r : Cut) (x : W m) := count r x + flag r (d x)

theorem score_step {σ : Perm (W m)} {d : W m → A} (h : Works d σ) (r : Cut) (x : W m) :
    score d r (σ x) = score d r x + flag r (x 0+1) - flag r (x 0) := by
  have e : count r (σ x) + flag r (x 0) = count r x + flag r (last (σ x)) := by
    unfold count
    rw [Fin.sum_univ_castSucc (fun i => flag r (σ x i)), Fin.sum_univ_succ (fun i => flag r (x i))]
    simp only [h.1 x, last]
    ac_rfl
  unfold score
  rcases h.2 x with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] at e <;> rw [b] <;> omega

theorem score_bounds {d : W m → A} (h : Safe d) (r : Cut) (x : W m) :
    0 ≤ score d r x ∧ score d r x ≤ ((m+1:ℕ):ℤ) := by
  have := count_at r x 0
  have := flag_bit r (x 0)
  unfold score
  rcases flag_bit r (d x) with e|e
  · omega
  · obtain ⟨i,hi⟩ := h x r e
    have := count_at r x i
    omega

theorem solveFrom {σ : Perm (W m)} {d : W m → A}
    (h : Works d σ) (hs : Safe d) (hc : Connected σ d) : Sol (m+1) := by
  obtain ⟨τ,g,e⟩ := oneCycle h hc (root m)
  refine ⟨readout τ,circle τ g.1 e,
    telescope _ (fun r i => score d r (state τ i)) ?_
      (fun r i => score_bounds hs r (state τ i))⟩
  intro r i
  rw [state_next]
  exact score_step g r _

end DBFive

namespace DBFive
open Equiv

variable {m : ℕ}

def put (x : W m) (i : Fin (m+1)) (a : A) : W m := Function.update x i a

theorem put_hit (x : W m) (i : Fin (m+1)) (a : A) : put x i a i = a :=
  Function.update_self _ _ _

theorem put_miss (x : W m) (i j : Fin (m+1)) (a : A) (h : j ≠ i) :
    put x i a j = x j := Function.update_of_ne h _ _

theorem put_original (x : W m) (i : Fin (m+1)) : put x i (x i) = x := by
  funext j
  by_cases h : j = i
  · rw [h, put_hit]
  exact put_miss _ _ _ _ h

theorem put_apart (x : W m) (i : Fin (m+1)) (a b : A) :
    Apart (put x i a) (put x i b) i := by
  intro j h
  rw [put_miss _ _ _ _ h, put_miss _ _ _ _ h]

theorem star_put (hm : 5 ≤ m) {x : W m} {i : Fin (m+1)} (h : StarRep x i) (a : A) :
    StarRep (put x i a) i := by
  have miss (j : ℕ) (hj : j < m+1) (hne : j ≠ i.val) :
      digit (put x i a) j = digit x j := by
    unfold digit
    rw [dif_pos hj, dif_pos hj, put_miss _ _ _ _ (by simp [Fin.ext_iff,hne])]
  rcases h with ⟨hi,hx,hb,ht⟩|⟨hi,hx,hb⟩|⟨hi,hx,h1,hb⟩
  · left
    refine ⟨hi, ?_, ?_, ?_⟩
    · rw [put_miss _ _ _ _ (by simp [Fin.ext_iff,hi]), hx]
    · intro j hj
      rw [put_miss _ _ _ _ (by intro e; subst j; omega)]
      exact hb _ hj
    · rcases ht with ⟨j,hj,hk,hg⟩|⟨h2,he⟩
      · left
        exact ⟨j,hj,hk,(put_miss _ _ _ _ (by intro e; subst j; omega)).trans hg⟩
      · right
        rw [miss 2 (by omega) (by omega), ← digit_last, miss m (by omega) (by omega), digit_last]
        exact ⟨h2,he⟩
  · right; left
    refine ⟨hi, ?_, ?_⟩
    · rw [put_miss _ _ _ _ (by simp [Fin.ext_iff,hi]), hx]
    intro j h0 h2
    rw [put_miss _ _ _ _ (by intro e; subst j; omega)]
    exact hb _ h0 h2
  · right; right
    refine ⟨hi, ?_, (miss 1 (by omega) (by omega)).trans h1, ?_⟩
    · rw [put_miss _ _ _ _ (by simp [Fin.ext_iff,hi]; omega), hx]
    intro j h0 h2
    rw [put_miss _ _ _ _ (by intro e; subst j; omega)]
    exact hb _ h0 h2

theorem phase_head (x : W m) (q : Fin (m+1)) (c : A) :
    atPhase x q c 0 = x q + c := by simp only [atPhase,tr,roll_hit]

theorem phase_orb (x : W m) (q : Fin (m+1)) (c : A) :
    Orb x (atPhase x q c) := (roll_orb x _ (by omega)).trans (tr_orb _ _)

theorem roll_tr (x : W m) (j : ℕ) (hj : j ≤ m+1) (t : A) :
    roll (tr x t) j = tr (roll x j) t := by
  induction j with
  | zero => rw [roll_zero,roll_zero]
  | succ j ih => rw [roll_succ _ _ (by omega),ih (by omega),reg_tr,roll_succ _ _ (by omega)]

theorem roll_inj (j : ℕ) (hj : j ≤ m+1) : Function.Injective (fun x : W m => roll x j) := by
  intro x y he
  change roll x j = roll y j at he
  induction j with
  | zero => simpa only [roll_zero] using he
  | succ j ih =>
    rw [roll_succ _ _ (by omega), roll_succ _ _ (by omega)] at he
    exact ih (by omega) (reg_inj he)

theorem roll_step_add (x : W m) (a b : ℕ) (h : a+b ≤ m+1) :
    roll (roll x a) b = roll x (a+b) := by
  induction b with
  | zero => rw [roll_zero,Nat.add_zero]
  | succ b ih =>
    rw [roll_succ _ _ (by omega),ih (by omega), Nat.add_succ, roll_succ x (a+b) (by omega)]

theorem frame_le (hu : UniqueStars m) {x : W m} {i q r : Fin (m+1)} {c t : A}
    (h : StarRep x i) (e : atPhase x q c = atPhase x r t) (hl : q.val ≤ r.val) :
    q = r ∧ c = t := by
  let v : Fin (m+1) := ⟨r.val-q.val,by omega⟩
  have eq : atPhase x v (t-c) = x := by
    apply roll_inj (m:=m) q.val (by omega)
    change roll (atPhase x v (t-c)) q.val = roll x q.val
    unfold atPhase
    rw [roll_tr _ _ (by omega),roll_step_add _ _ _ (by unfold v;dsimp;omega),
      show v.val + q.val = r.val by unfold v;dsimp;omega]
    have k := congrArg (fun y => tr y (-c)) e
    dsimp only [atPhase] at k
    rw [tr_add, tr_add, add_neg_cancel, tr_zero] at k
    rw [sub_eq_add_neg,← k]
  obtain ⟨h₁,h₂,_⟩ := hu x i h v (t-c) i (by rwa [eq])
  exact ⟨Fin.ext (by unfold v at h₁;dsimp at h₁;omega),(sub_eq_zero.mp h₂).symm⟩

theorem frame_eq (hu : UniqueStars m) {x y : W m} {i j q r : Fin (m+1)} {c t : A}
    (h : StarRep x i) (g : StarRep y j) (e : atPhase x q c = atPhase y r t) :
    x = y ∧ i = j ∧ q = r ∧ c = t := by
  have o : Orb x y := (phase_orb x q c).trans (by rw [e]; exact (phase_orb y r t).symm)
  obtain ⟨s,a,hsa⟩ := orb_form o
  change y = atPhase x s a at hsa
  have hh := hu x i h s a j (by rwa [← hsa])
  simp only [atPhase,hh.1,hh.2.1,roll_zero,tr_zero] at hsa
  subst y
  refine ⟨rfl,hh.2.2,?_⟩
  rcases le_total q.val r.val with hle|hle
  · exact frame_le hu h e hle
  · obtain ⟨e1,e2⟩ := frame_le hu h e.symm hle
    exact ⟨e1.symm,e2.symm⟩

end DBFive

namespace DBFive
open Equiv

variable {m : ℕ}

-- The blank has reached the front of the window.
def Pivot (p : W m) : Prop :=
  ∃ (x : W m) (i : Fin (m+1)) (c : A), StarRep x i ∧ p = atPhase x i c

theorem pivot_any {x : W m} {i : Fin (m+1)} (h : StarRep x i) (c : A) :
    Pivot (atPhase x i c) := ⟨x,i,c,h,rfl⟩

theorem pivot_iff (hu : UniqueStars m) {x : W m} {i : Fin (m+1)} (h : StarRep x i)
    (q : Fin (m+1)) (c : A) : Pivot (atPhase x q c) ↔ q = i := by
  constructor
  · rintro ⟨y,j,t,g,e⟩
    obtain ⟨_,u,v,_⟩ := frame_eq hu h g e
    exact v.trans u.symm
  · rintro rfl
    exact pivot_any h c

theorem tail_pivot (hm : 5 ≤ m) {p q : W m} (h : Pivot p) (g : TailEq p q) :
    Pivot q := by
  obtain ⟨x,i,c,hx,rfl⟩ := h
  let y := put x i (q 0-c)
  have ha : Apart x y i := fun j hj => (put_miss x i j (q 0-c) hj).symm
  refine ⟨y,i,c, star_put hm hx _, eq_head_tail ?_ ?_⟩
  · rw [phase_head,show y i = _ from put_hit _ _ _, sub_add_cancel]
  · intro j
    exact (g j).symm.trans (rolled_tail ha c j)

noncomputable def tick (p : W m) : W m := by
  classical
  exact if Pivot p then slide p (p 0+3) else reg p

theorem tick_pivot {p : W m} (h : Pivot p) : tick p = slide p (p 0+3) := by
  classical
  exact if_pos h

theorem tick_normal {p : W m} (h : ¬ Pivot p) : tick p = reg p := by
  classical
  exact if_neg h

theorem tick_shift (p : W m) (i : Fin m) : tick p i.castSucc = p i.succ := by
  by_cases h : Pivot p
  · rw [tick_pivot h,slide_early]
  rw [tick_normal h,reg,slide_early]

theorem tick_inj (hm : 5 ≤ m) : Function.Injective (@tick m) := by
  intro p q e
  have t : TailEq p q := fun i => by rw [← tick_shift p i,e,tick_shift]
  have f := congrArg last e
  refine eq_head_tail ?_ t
  by_cases h : Pivot p
  · rw [tick_pivot h,tick_pivot (tail_pivot hm h t),last_slide,last_slide] at f
    exact add_right_cancel f
  · have g : ¬ Pivot q := fun u => h (tail_pivot hm u (fun i => (t i).symm))
    rw [tick_normal h,tick_normal g] at e
    exact congrFun (reg_inj e) _

noncomputable def initial (hm : 5 ≤ m) : Perm (W m) :=
  Equiv.ofBijective tick (Finite.injective_iff_bijective.mp (tick_inj hm))

theorem tick_ord {p : W m} (h : Ordinary p) : tick p = reg p := by
  apply tick_normal
  rintro ⟨x,i,c,g,rfl⟩
  exact h ⟨x,i,g,phase_orb _ _ _⟩

-- Before roll q the blank's current value has advanced by one exactly
-- when q is strictly greater than its position.
def beyond (i q : Fin (m+1)) : A := if i.val < q.val then 1 else 0

def starDepth (x : W m) (i q : Fin (m+1)) (c : A) := x i + c + beyond i q + 3

def Follows (d : W m → A) : Prop :=
  ∀ (x : W m) (i : Fin (m+1)), StarRep x i →
    ∀ q c, d (atPhase x q c) = starDepth x i q c

def Fixed (d : W m → A) : Prop :=
  ∀ x : W m, Ordinary x → ∀ y, Orb x y → d y = d x

theorem depth_offset (x : W m) (i q : Fin (m+1)) (c : A) :
    ∃ j, starDepth x i q c = atPhase x q c j + 3 := by
  by_cases h : i.val < q.val
  · let j : Fin (m+1) := ⟨m+1-q.val+i.val,by omega⟩
    refine ⟨j,?_⟩
    have e : m+1 ≤ j.val + q.val := by unfold j; dsimp; omega
    have eq : (⟨j.val + q.val - (m+1),by omega⟩ : Fin (m+1)) = i := by
      apply Fin.ext; unfold j; dsimp; omega
    simp only [starDepth,beyond,h,if_true,atPhase,tr,roll_back x _ (by omega) j e,eq]
    abel
  · let j : Fin (m+1) := ⟨i.val-q.val,by omega⟩
    refine ⟨j,?_⟩
    have e : j.val + q.val < m+1 := by unfold j;dsimp;omega
    have eq : (⟨j.val + q.val,e⟩ : Fin (m+1)) = i := by
      apply Fin.ext;unfold j;dsimp;omega
    simp only [starDepth,beyond,h,if_false,atPhase,tr,roll_front x _ j e,eq,add_zero]

theorem special_frame {p : W m} (h : Special p) :
    ∃ x i q c, StarRep x i ∧ p = atPhase x q c := by
  obtain ⟨x,i,hx,o⟩ := h
  obtain ⟨q,c,e⟩ := orb_form o
  exact ⟨x,i,q,c,hx,e⟩

theorem safe_of (cov : ∀ x : W m, Binary x → Special x) {d : W m → A} (h : Follows d) :
    Safe d := by
  have opp : ∀ (r : Cut) (a : A), flag r (a+3) = 1 → flag r a = 0 := by decide +kernel
  have bits : ∀ r : Cut, ∃ t : A, ∀ a : A, flag r a = 1 → Bit (a+t) := by
    unfold Bit
    decide +kernel
  intro p r hp
  by_cases e : Special p
  · obtain ⟨x,i,q,c,hx,rfl⟩ := special_frame e
    obtain ⟨j,hj⟩ := depth_offset x i q c
    rw [h _ i hx q c,hj] at hp
    exact ⟨j,opp _ _ hp⟩
  · obtain ⟨t,ht⟩ := bits r
    by_contra no
    have hb : Binary (tr p t) := by
      intro j
      exact ht _ ((flag_bit r (p j)).resolve_left (fun h0 => no ⟨j,h0⟩))
    exact e ((cov _ hb).orb (tr_orb p t).symm)

end DBFive

namespace DBFive
open Equiv OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

def value (k t : A) : A := k + 2*t

def pt (x : W m) (i : Fin (m+1)) (k : A) (q : Fin (m+1)) (c : A) :=
  atPhase (put x i (value k (c + beyond i q))) q c

theorem as_pt {p : W m} (h : Special p) :
    ∃ x i k q c, StarRep x i ∧ p = pt x i k q c := by
  obtain ⟨x,i,q,c,hx,rfl⟩ := special_frame h
  exact ⟨x,i,x i - 2*(c + beyond i q),q,c,hx,by rw [pt,value,sub_add_cancel,put_original]⟩

theorem pt_depth (hm : 5 ≤ m) {d : W m → A} (f : Follows d)
    {x : W m} {i : Fin (m+1)} (h : StarRep x i) (k : A) (q : Fin (m+1)) (c : A) :
    d (pt x i k q c) = value k (c + beyond i q) + (c + beyond i q) + 3 := by
  rw [pt, f _ i (star_put hm h _),starDepth,put_hit,add_assoc _ c]

def Next (q : Fin (m+1)) (c : A) (r : Fin (m+1)) (t : A) : Prop :=
  (r.val = q.val+1 ∧ t = c) ∨ (q.val = m ∧ r = 0 ∧ t = c+1)

theorem Next.regular {q r : Fin (m+1)} {c t : A} (g : Next q c r t) (x : W m) :
    reg (atPhase x q c) = atPhase x r t := by
  unfold atPhase
  rw [reg_tr,← roll_succ _ _ (by omega)]
  rcases g with ⟨he,rfl⟩ | ⟨he,rfl,rfl⟩
  · rw [he]
  · rw [he,roll_all,tr_add,add_comm (1 : A),Fin.val_zero,roll_zero]

theorem Next.delta {q r : Fin (m+1)} {c t : A} (g : Next q c r t) (i : Fin (m+1)) :
    t + beyond i r = c + beyond i q + (if q = i then 1 else 0) := by
  rcases g with ⟨he,rfl⟩ | ⟨he,rfl,rfl⟩
  · by_cases h : q = i
    · subst q
      simp [beyond,he]
    have hi : i.val < r.val ↔ i.val < q.val := by omega
    simp [beyond,hi,h]
  · have hi : i.val < q.val ↔ q ≠ i := by omega
    by_cases h : q = i <;> simp [beyond,hi,h]

theorem pt_pivot (hm : 5 ≤ m) (hu : UniqueStars m)
    {x : W m} {i : Fin (m+1)} (h : StarRep x i) (k c : A) :
    tick (pt x i k i c) = reg (atPhase (put x i (value k (c+1))) i c) := by
  have add : ∀ a b : A, value a b + b + 3 = value a (b+1) + b + 1 := by decide +kernel
  have hi : beyond i i = 0 := by simp [beyond]
  rw [pt,hi,add_zero,tick_pivot ((pivot_iff hu (star_put hm h _) _ _).mpr rfl),reg,
    phase_head,phase_head,put_hit,put_hit,add]
  exact tailslide (rolled_tail (put_apart _ _ _ _) c) _

theorem pt_step (hm : 5 ≤ m) (hu : UniqueStars m)
    {x : W m} {i : Fin (m+1)} (h : StarRep x i) (k : A)
    {q r : Fin (m+1)} {c t : A} (g : Next q c r t) :
    tick (pt x i k q c) = pt x i k r t := by
  have e := g.delta i
  by_cases u : q = i
  · subst q
    simp only [if_true,show beyond i i = 0 by simp [beyond],add_zero] at e
    rw [pt_pivot hm hu h,g.regular,pt,e]
  · rw [if_neg u,add_zero] at e
    rw [pt, tick_normal (fun b => u ((pivot_iff hu (star_put hm h _) q c).mp b)),g.regular,pt,e]

theorem pt_keeps (hm : 5 ≤ m) (hu : UniqueStars m) {d : W m → A} (f : Follows d)
    {x : W m} {i : Fin (m+1)} (h : StarRep x i) (k : A)
    {q r : Fin (m+1)} {c t : A} (g : Next q c r t) :
    Keeps d (pt x i k q c) (tick (pt x i k q c)) := by
  have e := g.delta i
  have de := pt_depth hm f h k r t
  rw [← pt_step hm hu h k g,e] at de
  by_cases u : q = i
  · subst q
    have hi : beyond i i = 0 := by simp [beyond]
    simp only [if_true,hi,add_zero] at de
    have add : ∀ a b : A, value a (b+1) + (b+1) + 3 = value a b + b + 1 := by decide +kernel
    right
    constructor
    · rw [pt_depth hm f h,pt,hi,add_zero,tick_pivot (pivot_any (star_put hm h _) c),
        last_slide,phase_head,put_hit]
    · rw [de,add,pt,hi,add_zero,phase_head,put_hit]
  · left
    constructor
    · rw [pt, tick_normal (fun b => u ((pivot_iff hu (star_put hm h _) q c).mp b)),reg,last_slide]
    rw [de,if_neg u,add_zero,pt_depth hm f h]

theorem init_works (hm : 5 ≤ m) (hu : UniqueStars m) {d : W m → A}
    (f : Follows d) (g : Fixed d) : Works d (initial hm) := by
  refine ⟨tick_shift,?_⟩
  intro p
  change Keeps d p (tick p)
  by_cases h : Special p
  · obtain ⟨x,i,k,q,c,hx,rfl⟩ := as_pt h
    have gg : ∃ r t, Next q c r t := by
      by_cases e : q.val < m
      · exact ⟨⟨q.val+1,by omega⟩,c,Or.inl ⟨rfl,rfl⟩⟩
      exact ⟨0,c+1,Or.inr ⟨by omega,rfl,rfl⟩⟩
    obtain ⟨r,t,he⟩ := gg
    exact pt_keeps hm hu f hx k he
  · rw [tick_ord h]
    exact Or.inl ⟨last_slide _ _,g _ h _ (oreg _)⟩

theorem Closes.tick_iff {hm : 5 ≤ m} {d : W m → A} {P : W m → Prop}
    (hp : Closes (initial hm) d P) (x : W m) : P (tick x) ↔ P x :=
  ⟨closed_cycle _ P hp.1 (Perm.SameCycle.symm (show (initial hm).SameCycle x (tick x) from
    ⟨1,by rw [zpow_one];rfl⟩)),hp.1 x⟩

theorem Closes.pt_iff {hm : 5 ≤ m} (hu : UniqueStars m) {d : W m → A} {P : W m → Prop}
    (hp : Closes (initial hm) d P) {x : W m} {i : Fin (m+1)} (h : StarRep x i) (k : A)
    (q : Fin (m+1)) (c : A) :
    P (pt x i k q c) ↔ P (pt x i k 0 0) := by
  have step {u v : Fin (m+1)} {a b : A} (g : Next u a v b) :
      P (pt x i k v b) ↔ P (pt x i k u a) := by
    rw [← pt_step hm hu h k g]
    exact hp.tick_iff _
  have run (a : A) (u : Fin (m+1)) : P (pt x i k u a) ↔ P (pt x i k 0 a) := by
    induction u using Fin.induction with
    | zero => rfl
    | succ j ih => exact Iff.trans (step (Or.inl ⟨rfl,rfl⟩ : Next j.castSucc a j.succ a)) ih
  have inc (a : A) : P (pt x i k 0 (a+1)) ↔ P (pt x i k 0 a) :=
    (step (Or.inr ⟨rfl,rfl,rfl⟩ : Next (Fin.last m) a 0 (a+1))).trans (run a _)
  refine (run c q).trans ?_
  induction c using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have e : j.succ = j.castSucc + (1:A) := by clear ih; revert j; decide +kernel
    rw [e,inc,ih]

end DBFive

namespace DBFive
open Equiv OMA.R_de_bruijn_minimum_discrepancy_R2

variable {m : ℕ}

def Given (d : W m → A) : Prop := ∀ y r, Marker y r → d y + weight y = r

structure Scheme (d : W m → A) : Prop where
  follows : Follows d
  fixed : Fixed d
  given : Given d

def Marked (p : W m) (a : A) : Prop :=
  ∃ x r, Marker x r ∧ Orb x p ∧ a = r - weight x

theorem Marked.orb {p q : W m} {a : A} (h : Marked p a) (g : Orb p q) : Marked q a := by
  obtain ⟨x,r,hx,o,e⟩ := h
  exact ⟨x,r,hx,o.trans g,e⟩

theorem get_scheme (hu : UniqueStars m) (hmk : MarkersOK m) : ∃ d : W m → A, Scheme d := by
  classical
  let D (p : W m) (a : A) := (∃ x i q c, StarRep x i ∧ p = atPhase x q c ∧
    a = starDepth x i q c) ∨ Marked p a
  have uniq (p : W m) (a b : A) (ha : D p a) (hb : D p b) : a = b := by
    rcases ha with ⟨x,i,q,c,hx,rfl,rfl⟩ | ⟨x,r,hx,ox,rfl⟩ <;>
      rcases hb with ⟨y,j,u,t,hy,e,rfl⟩ | ⟨y,s,hy,oy,rfl⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := frame_eq hu hx hy e
      rfl
    · exact False.elim ((hmk.1 _ _ hy).orb oy ⟨x,i,hx,phase_orb _ _ _⟩)
    · subst p
      exact False.elim ((hmk.1 _ _ hx).orb ox ⟨y,j,hy,phase_orb _ _ _⟩)
    · exact hmk.2 _ _ hx _ _ hy (ox.trans oy.symm)
  let d := fun p : W m => if h : ∃ a, D p a then h.choose else (0:A)
  have hit (p : W m) (a : A) (h : D p a) : d p = a := by
    have ex : ∃ u, D p u := ⟨a,h⟩
    rw [show d p = _ from dif_pos ex]
    exact uniq _ _ _ ex.choose_spec h
  refine ⟨d, fun x i h q c => hit _ _ (Or.inl ⟨x,i,q,c,h,rfl,rfl⟩), ?_, ?_⟩
  · intro x hx y o
    have n (z : W m) (h : Ordinary z) (a : A) (g : D z a) : Marked z a := by
      rcases g with ⟨u,i,q,c,hu,rfl,_⟩|g
      · exact (h ⟨u,i,hu,phase_orb _ _ _⟩).elim
      · exact g
    by_cases e : ∃ a, D x a
    · obtain ⟨a,ha⟩ := e
      rw [hit x a ha,hit y a (Or.inr ((n _ hx _ ha).orb o))]
    have f : ¬ ∃ a, D y a := by
      rintro ⟨a,h⟩
      exact e ⟨a,Or.inr ((n _ (hx.orb o) _ h).orb o.symm)⟩
    simp only [d,dif_neg e,dif_neg f]
  · intro x r h
    rw [hit x (r-weight x) (Or.inr ⟨x,r,h,orfl _,rfl⟩),sub_add_cancel]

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

theorem change_weight {x y : W m} {i : Fin (m+1)} (h : Apart x y i) (a : A) :
    a + x i - y i + weight y = a + weight x := by
  have e := weight_apart h
  calc
    _ = a + (weight y + x i) - y i := by abel
    _ = _ := by rw [← e]; abel

theorem Closes.ord {hm : 5 ≤ m} {d : W m → A} {P : W m → Prop}
    (hp : Closes (initial hm) d P) {x y : W m} (hx : Ordinary x) (o : Orb x y)
    (p : P x) : P y := by
  have f : ∀ z, Ordinary z ∧ P z → Ordinary (R m z) ∧ P (R m z) := by
    rintro z ⟨hz,g⟩
    refine ⟨hz.orb (oreg z),?_⟩
    change P (reg z)
    rw [← tick_ord hz]
    exact hp.1 z g
  exact (closed_cycle (R m) _ f o ⟨hx,p⟩).2

theorem Closes.change {hm : 5 ≤ m} {d : W m → A} {P : W m → Prop}
    (hp : Closes (initial hm) d P) (f : Fixed d)
    {x y : W m} {i : Fin (m+1)} (hx : Ordinary x) (hy : Ordinary y) (a : Apart x y i)
    (e : d x + weight x = d y + weight y) (p : P x) : P y := by
  let t := d x - y i - 1
  have eq : d x + x i - y i = d y := add_right_cancel ((change_weight a _).trans e)
  have l : Link d (atPhase x i t) (atPhase y i t) := by
    refine ⟨rolled_tail a t,?_,?_⟩
    · rw [f _ hx _ (phase_orb x i t),phase_head]
      unfold t
      abel
    rw [f _ hy _ (phase_orb y i t),phase_head,← eq]
    unfold t
    abel
  exact hp.ord (hy.orb (phase_orb y i t)) (phase_orb y i t).symm
    (hp.2 _ _ l (hp.ord hx (phase_orb x i t) p))

def phase (x : W m) (i : Fin (m+1)) (k : A) : A := weight x - x i + 3 + 2*k

-- A contact specifies the ordinary word and the position at which to roll it.
def Meets (x : W m) (i : Fin (m+1)) (y : W m) : Prop :=
  ∃ j, j ≠ i ∧ Apart (put x i (y i)) y j ∧ y j = y i + 2 + beyond i j

theorem phase_surj (x : W m) (i : Fin (m+1)) (r : A) : ∃ k, phase x i k = r := by
  have h : ∀ a b : A, ∃ k, a + 2*k = b := by decide +kernel
  exact h _ _

theorem contact_id {x y : W m} {i j : Fin (m+1)} (ne : j ≠ i)
    (a : Apart (put x i (y i)) y j) (b : y j = y i + 2 + beyond i j)
    {k c : A} (v : value k (c + beyond i j) = y i) :
    x j + c + 1 + weight y = phase x i k := by
  have p : Apart x (put x i (y i)) i := fun u hu => (put_miss _ _ _ _ hu).symm
  have e := change_weight p (0:A)
  rw [zero_add,zero_add,put_hit] at e
  have g := change_weight a (0:A)
  rw [zero_add,zero_add,put_miss _ _ _ _ ne] at g
  have l : ∀ k c u : A, 2*value k (c+u) + c + u = 2*k := by decide +kernel
  have t := l k c (beyond i j)
  rw [v] at t
  calc
    _ = (x i - y i + weight (put x i (y i))) - x i + 3 + 2*k := by
      rw [← g,b,← t,show (2:A)*y i = y i + y i from (by rw [show (2:A) = 1+1 by decide,add_mul,one_mul]),show (3:A) = 2+1 by decide]
      abel
    _ = _ := by rw [e,phase]

theorem Closes.contact {hm : 5 ≤ m} (hu : UniqueStars m) {d : W m → A} {P : W m → Prop}
    (hp : Closes (initial hm) d P) (s : Scheme d)
    {x : W m} {i : Fin (m+1)} (h : StarRep x i) (k : A) {y : W m}
    (hy : Ordinary y) (a : Meets x i y) (e : d y + weight y = phase x i k) :
    P (pt x i k 0 0) ↔ P y := by
  obtain ⟨j,ne,ap,b⟩ := a
  have solve : ∀ u v w : A, ∃ c, value u (c+v) = w := by decide +kernel
  obtain ⟨c,vc⟩ := solve k (beyond i j) (y i)
  have l : Link d (pt x i k j c) (atPhase y j c) := by
    refine ⟨?_,?_,?_⟩
    · rw [pt,vc]
      exact rolled_tail ap c
    · rw [pt_depth hm s.follows h,vc,phase_head,b,show (3:A) = 2+1 by decide]
      abel
    · rw [s.fixed _ hy _ (phase_orb y j c),pt,vc,phase_head,put_miss _ _ _ _ ne]
      exact add_right_cancel (e.trans (contact_id ne ap b vc).symm)
  have g := hp.pt_iff hu h k j c
  constructor
  · intro z
    exact hp.ord (hy.orb (phase_orb y j c)) (phase_orb y j c).symm (hp.2 _ _ l (g.mpr z))
  · intro z
    exact g.mp (hp.2 _ _ l.flip (hp.ord hy (phase_orb y j c) z))

end DBFive

namespace DBFive
namespace Table

variable {m : ℕ}

-- Only the first four and the last positions of the fixed table can be nonzero.
abbrev Row := Fin 5 → A
def row (a b c : A) : Row := ![1,a,b,c,0]
def moved (a b c : A) : Row := ![a,b,c,0,2]
def slot (hm : 5 ≤ m) (i : Fin 5) : Fin (m+1) :=
  ⟨if i.val < 4 then i.val else m,by split <;> omega⟩
def expand (m : ℕ) (x : Row) : W m := fun j =>
  if h : j.val < 4 then x ⟨j.val,by omega⟩ else if j.val = m then x 4 else 0
def pad (m : ℕ) (a b c : A) := expand m (row a b c)

theorem slot_lt (hm : 5 ≤ m) {i j : Fin 5} :
    (slot hm i).val < (slot hm j).val ↔ i.val < j.val := by
  dsimp only [slot]
  split_ifs <;> omega

theorem slot_ne (hm : 5 ≤ m) {i j : Fin 5} (h : j ≠ i) : slot hm j ≠ slot hm i := by
  intro e
  have g := congrArg Fin.val e
  dsimp only [slot] at g
  apply h
  apply Fin.ext
  revert g
  split_ifs <;> omega

theorem read (hm : 5 ≤ m) (x : Row) (i : Fin 5) : expand m x (slot hm i) = x i := by
  by_cases h : i.val < 4
  · simp only [expand,slot,if_pos h,dif_pos h]
  have e : i = 4 := Fin.ext (by change i.val = 4;omega)
  subst i
  simp [expand,slot,show ¬m < 4 by omega]

theorem firstFour (hm : 5 ≤ m) (x : Row) (i : ℕ) (hi : i < 4) :
    digit (expand m x) i = x ⟨i,by omega⟩ := by
  rw [digit,dif_pos (show i < m+1 by omega)]
  exact dif_pos hi

theorem zeros (a b c : A) (j : Fin (m+1)) (hj : 4 ≤ j.val) : pad m a b c j = 0 := by
  unfold pad expand
  rw [dif_neg (by omega)]
  split <;> rfl

theorem pad_head (m : ℕ) (a b c : A) : pad m a b c 0 = 1 := rfl

theorem reg_pad (hm : 5 ≤ m) (a b c : A) :
    reg (pad m a b c) = expand m (moved a b c) := by
  funext j
  by_cases e : j.val < m
  · rw [reg,slide,dif_pos e]
    by_cases f : j.val < 4
    · have g : expand m (moved a b c) j = moved a b c ⟨j.val,by omega⟩ := dif_pos f
      rw [g]
      rcases j with ⟨i,hi⟩
      dsimp only at *
      interval_cases i
      · rfl
      · rfl
      · rfl
      · exact zeros a b c _ (by dsimp;omega)
    rw [zeros _ _ _ _ (by dsimp;omega)]
    simp only [expand,dif_neg f,if_neg (show j.val ≠ m by omega)]
  · have v : j.val = m := by omega
    rw [reg,slide,dif_neg e,pad_head]
    simp only [expand,dif_neg (show ¬j.val < 4 by omega),if_pos v]
    rfl

theorem lift_all (hm : 5 ≤ m) (x y : Row) (i j : Fin 5)
    (e : ∀ u, u ≠ i → u ≠ j → x u = y u)
    (s : Fin (m+1)) (a : s ≠ slot hm i) (b : s ≠ slot hm j) :
    expand m x s = expand m y s := by
  by_cases h : s.val < 4
  · let u : Fin 5 := ⟨s.val,by omega⟩
    have t : s = slot hm u := Fin.ext (by simp [slot,u,h])
    rw [t,read hm,read hm]
    exact e u (fun g => a (by rw [t,g])) (fun g => b (by rw [t,g]))
  by_cases g : s.val = m
  · have t : s = slot hm 4 := Fin.ext (by simp [slot,g])
    rw [t,read hm,read hm]
    exact e 4 (fun l => a (by rw [t,l])) (fun l => b (by rw [t,l]))
  simp only [expand,dif_neg h,if_neg g]

theorem apart (hm : 5 ≤ m) {x y : Row} (i : Fin 5)
    (e : ∀ u, u ≠ i → x u = y u) : Apart (expand m x) (expand m y) (slot hm i) :=
  fun s hs => lift_all hm x y i i (fun u h _ => e u h) s hs hs

theorem meet (hm : 5 ≤ m) {x y : Row} {i : Fin 5} (j : Fin 5)
    (e : j ≠ i ∧ (∀ u, u ≠ i → u ≠ j → x u = y u) ∧
      y j = y i + 2 + (if i.val < j.val then 1 else 0)) :
    Meets (expand m x) (slot hm i) (expand m y) := by
  refine ⟨slot hm j,slot_ne hm e.1,?_,?_⟩
  · intro s hs
    by_cases h : s = slot hm i
    · rw [h,put_hit]
    rw [put_miss _ _ _ _ h]
    exact lift_all hm x y i j e.2.1 s h hs
  simp only [read hm,beyond,slot_lt]
  exact e.2.2

theorem pad_family (hm : 5 ≤ m) {a b c r : A} (e : Pat r a b c) : Family (pad m a b c) r := by
  refine ⟨rfl,?_,fun j h => Or.inl (zeros _ _ _ j h)⟩
  unfold pad
  rw [firstFour hm _ 1 (by decide),firstFour hm _ 2 (by decide),firstFour hm _ 3 (by decide)]
  exact e

theorem pad_marker (hm : 5 ≤ m) {a b c r : A} (e : Pat r a b c ∨ AuxPat r a b c) :
    Marker (pad m a b c) r := by
  rcases e with e|e
  · exact Or.inl (pad_family hm e)
  right
  refine ⟨rfl,?_,zeros _ _ _⟩
  unfold pad
  rw [firstFour hm _ 1 (by decide),firstFour hm _ 2 (by decide),firstFour hm _ 3 (by decide)]
  exact e

theorem pad_eq (hm : 5 ≤ m) {x : W m} {a b c : A}
    (z : x 0 = 1) (x1 : digit x 1 = a) (x2 : digit x 2 = b) (x3 : digit x 3 = c)
    (endz : ∀ j, 4 ≤ j.val → x j = 0) : x = pad m a b c := by
  funext j
  by_cases e : j.val < 4
  · rw [← digit_fin x j,← digit_fin (pad m a b c) j,pad,firstFour hm _ _ e]
    rcases j with ⟨i,hi⟩
    dsimp only at *
    interval_cases i
    · exact (digit_zero x).trans z
    · exact x1
    · exact x2
    · exact x3
  exact (endz _ (by omega)).trans (zeros a b c _ (by omega)).symm

def baseB (m : ℕ) := pad m 0 0 0
def baseC (m : ℕ) := pad m 1 0 0

theorem star_b (hm : 5 ≤ m) : StarB (baseB m) (slot hm 2) := by
  refine ⟨rfl,rfl,?_⟩
  intro j hj _
  by_cases h : j.val < 4
  · rw [← digit_fin (baseB m) j,baseB,pad,firstFour hm _ _ h]
    rcases j with ⟨i,hi⟩
    dsimp only at *
    interval_cases i <;> first | rfl | contradiction
  exact zeros _ _ _ j (by omega)

theorem star_c (hm : 5 ≤ m) : StarC (baseC m) (slot hm 4) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [baseC,pad,firstFour hm _ 1 (by decide)]
    rfl
  intro j hj _
  by_cases h : j.val < 4
  · rw [← digit_fin (baseC m) j,baseC,pad,firstFour hm _ _ h]
    rcases j with ⟨i,hi⟩
    dsimp only at *
    interval_cases i <;> rfl
  exact zeros _ _ _ j (by omega)

end Table
end DBFive

namespace DBFive

variable {m : ℕ} {d : W m → A} {P : W m → Prop}

def Tagged (d : W m → A) (x : W m) (r : A) : Prop := Ordinary x ∧ d x + weight x = r

theorem Scheme.tag (s : Scheme d) (hmk : MarkersOK m)
    {x : W m} {r : A} (a : Marker x r) : Tagged d x r :=
  ⟨hmk.1 _ _ a,s.given _ _ a⟩

theorem Tagged.turn (s : Scheme d) {x : W m} {r : A} (h : Tagged d x r) :
    Tagged d (reg x) (r+1) := by
  refine ⟨h.1.orb (oreg x),?_⟩
  rw [s.fixed _ h.1 _ (oreg x),weight_reg,← add_assoc,h.2]

theorem Closes.step_tag {hm : 5 ≤ m} (hp : Closes (initial hm) d P) (s : Scheme d)
    {x y : W m} {r : A} {i : Fin (m+1)}
    (a : Tagged d x r) (b : Tagged d y r) (g : Apart x y i) (hx : P x) : P y :=
  hp.change s.fixed a.1 b.1 g (a.2.trans b.2.symm) hx

-- Go through the unique key of this phase in the given template.
theorem Closes.bridge {hm : 5 ≤ m} (hu : UniqueStars m) (hp : Closes (initial hm) d P)
    (s : Scheme d) {x y z : W m} {r : A} {i : Fin (m+1)}
    (h : StarRep x i) (a : Tagged d y r) (b : Tagged d z r)
    (u : Meets x i y) (v : Meets x i z) (hy : P y) : P z := by
  obtain ⟨k,hk⟩ := phase_surj x i r
  exact (hp.contact hu s h k b.1 v (b.2.trans hk.symm)).mp
    ((hp.contact hu s h k a.1 u (a.2.trans hk.symm)).mpr hy)

namespace Table

def seed (m : ℕ) := pad m 4 1 0

theorem seed_mk (hm : 5 ≤ m) : Marker (seed m) 1 :=
  pad_marker hm (a:=4) (b:=1) (c:=0) (by unfold Pat AuxPat Bit; decide +kernel)

theorem stamp (hm : 5 ≤ m) (hmk : MarkersOK m) (s : Scheme d) (a b c r : A)
    (h : Pat r a b c ∨ AuxPat r a b c) : Tagged d (expand m (row a b c)) r :=
  s.tag hmk (pad_marker hm h)

theorem moved_tag (hm : 5 ≤ m) (s : Scheme d) {a b c r : A}
    (h : Tagged d (expand m (row a b c)) r) : Tagged d (expand m (moved a b c)) (r+1) :=
  by rw [← reg_pad hm]; exact h.turn s

theorem moved_iff {hm : 5 ≤ m} (hp : Closes (initial hm) d P) {a b c r : A}
    (h : Tagged d (expand m (row a b c)) r) :
    P (expand m (moved a b c)) ↔ P (expand m (row a b c)) := by
  rw [← reg_pad hm]
  exact ⟨hp.ord (h.1.orb (oreg _)) (oreg _).symm,hp.ord h.1 (oreg _)⟩

theorem all_pad {hm : 5 ≤ m} (hu : UniqueStars m) (hmk : MarkersOK m) (s : Scheme d)
    (hp : Closes (initial hm) d P) (st : P (seed m)) :
    ∀ a b c r, Pat r a b c ∨ AuxPat r a b c → P (pad m a b c) := by
  have t1003 := stamp hm hmk s 0 0 3 3 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1013 := stamp hm hmk s 0 1 3 3 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1014 := stamp hm hmk s 0 1 4 4 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1102 := stamp hm hmk s 1 0 2 4 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1104 := stamp hm hmk s 1 0 4 4 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1114 := stamp hm hmk s 1 1 4 4 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1120 := stamp hm hmk s 1 2 0 2 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1140 := stamp hm hmk s 1 4 0 0 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1141 := stamp hm hmk s 1 4 1 0 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1200 := stamp hm hmk s 2 0 0 3 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1310 := stamp hm hmk s 3 1 0 1 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1402 := stamp hm hmk s 4 0 2 1 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1410 := stamp hm hmk s 4 1 0 1 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1412 := stamp hm hmk s 4 1 2 1 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1420 := stamp hm hmk s 4 2 0 2 (by unfold Pat AuxPat Bit; decide +kernel)
  have t1421 := stamp hm hmk s 4 2 1 2 (by unfold Pat AuxPat Bit; decide +kernel)
  have p1410 : P (expand m (row 4 1 0)) := st
  have p1412 : P (expand m (row 4 1 2)) := by
    exact hp.step_tag s t1410 t1412 (apart hm 3 (by decide +kernel)) p1410
  have p1310 : P (expand m (row 3 1 0)) := by
    exact hp.step_tag s t1410 t1310 (apart hm 1 (by decide +kernel)) p1410
  have p1141 : P (expand m (row 1 4 1)) := by
    apply (moved_iff hp t1141).mp
    exact hp.step_tag s t1410 (moved_tag hm s t1141) (apart hm 4 (by decide +kernel)) p1410
  have p1140 : P (expand m (row 1 4 0)) := by
    exact hp.step_tag s t1141 t1140 (apart hm 3 (by decide +kernel)) p1141
  have p1114 : P (expand m (row 1 1 4)) := by
    apply (moved_iff hp t1114).mp
    exact hp.step_tag s t1140 (moved_tag hm s t1114) (apart hm 4 (by decide +kernel)) p1140
  have p1104 : P (expand m (row 1 0 4)) := by
    exact hp.step_tag s t1114 t1104 (apart hm 2 (by decide +kernel)) p1114
  have p1102 : P (expand m (row 1 0 2)) := by
    exact hp.step_tag s t1104 t1102 (apart hm 3 (by decide +kernel)) p1104
  have p1014 : P (expand m (row 0 1 4)) := by
    exact hp.step_tag s t1114 t1014 (apart hm 1 (by decide +kernel)) p1114
  have p1120 : P (expand m (row 1 2 0)) := by
    exact hp.bridge hu s (Or.inr (Or.inr (star_c hm))) (moved_tag hm s t1410) t1120
      (meet hm 0 (by decide +kernel)) (meet hm 2 (by decide +kernel)) ((moved_iff hp t1410).mpr p1410)
  have p1420 : P (expand m (row 4 2 0)) := by
    exact hp.step_tag s t1120 t1420 (apart hm 1 (by decide +kernel)) p1120
  have p1200 : P (expand m (row 2 0 0)) := by
    exact hp.step_tag s (moved_tag hm s t1120) t1200 (apart hm 4 (by decide +kernel)) ((moved_iff hp t1120).mpr p1120)
  have p1003 : P (expand m (row 0 0 3)) := by
    exact hp.bridge hu s (Or.inr (Or.inl (star_b hm))) t1200 t1003
      (meet hm 1 (by decide +kernel)) (meet hm 3 (by decide +kernel)) p1200
  have p1421 : P (expand m (row 4 2 1)) := by
    exact hp.step_tag s t1420 t1421 (apart hm 3 (by decide +kernel)) p1420
  have p1013 : P (expand m (row 0 1 3)) := by
    exact hp.step_tag s t1003 t1013 (apart hm 2 (by decide +kernel)) p1003
  have p1402 : P (expand m (row 4 0 2)) := by
    exact hp.step_tag s t1412 t1402 (apart hm 2 (by decide +kernel)) p1412
  intro a b c r h
  rcases h with
    (⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl⟩ |
     ⟨rfl, rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl, rfl⟩) |
    (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
     ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
  all_goals assumption

end Table
end DBFive

namespace DBFive
open Table

variable {m : ℕ} {d : W m → A} {P : W m → Prop}

theorem Closes.marker {hm : 5 ≤ m} (hu : UniqueStars m) (hmk : MarkersOK m) (s : Scheme d)
    (hp : Closes (initial hm) d P) (st : P (seed m)) {x : W m} {r : A} (h : Marker x r) : P x := by
  have tab := all_pad hu hmk s hp st
  rcases h with ⟨z,b,g⟩|⟨z,b,g⟩
  · let v (u : Finset (Fin (m+1))) : W m := fun j => if j.val < 4 ∨ j ∈ u then x j else 0
    have eq (u) (j : ℕ) (hj : j < 4) : digit (v u) j = digit x j := by
      have l : j < m+1 := by omega
      rw [digit,digit,dif_pos l,dif_pos l]
      exact if_pos (Or.inl hj)
    have tag (u) : Tagged d (v u) r := by
      apply s.tag hmk
      left
      refine ⟨(if_pos (Or.inl (by decide : (0:ℕ) < 4))).trans z,?_,?_⟩
      · rw [eq u 1 (by decide),eq u 2 (by decide),eq u 3 (by decide)]
        exact b
      · intro j hj
        unfold v
        split
        · exact g j hj
        exact Or.inl rfl
    have all (u) : P (v u) := by
      induction u using Finset.induction_on with
      | empty =>
        have t : v ∅ = pad m (digit x 1) (digit x 2) (digit x 3) := by
          refine pad_eq hm ?_ (eq _ _ (by decide)) (eq _ _ (by decide)) (eq _ _ (by decide)) ?_
          · simpa [v] using z
          · intro j hj
            simp [v,not_lt.mpr hj]
        rw [t]
        exact tab _ _ _ _ (Or.inl b)
      | @insert i u _ ih =>
        apply hp.step_tag s (tag u) (tag _) (i:=i) _ ih
        intro j hj
        simp [v,hj]
    simpa [v] using all Finset.univ
  · exact (pad_eq hm z rfl rfl rfl g).symm ▸ tab _ _ _ _ (Or.inr b)

def hole (x : W m) (i j : Fin (m+1)) (v : A) := put (put x i v) j (v+3)

theorem hole_meets (x : W m) (i j : Fin (m+1)) (v : A) (g : i.val < j.val) :
    Meets x i (hole x i j v) := by
  have ne : i ≠ j := by omega
  refine ⟨j,ne.symm,?_,?_⟩
  · unfold hole
    rw [put_miss _ _ _ _ ne,put_hit]
    intro u h
    rw [put_miss _ _ _ _ h]
  · rw [hole,put_hit,put_miss _ _ _ _ ne,put_hit,beyond,if_pos g,add_assoc]
    rfl

theorem hole_miss {x : W m} {i j t : Fin (m+1)} {v : A}
    (a : t.val ≠ i.val) (b : t.val ≠ j.val) : hole x i j v t = x t := by
  rw [hole,put_miss _ _ _ _ (by omega),put_miss _ _ _ _ (by omega)]

theorem hole_tag (hm : 5 ≤ m) {x : W m} {i j : Fin (m+1)}
    (h : MainStar x i) (hj : j.val = 2 ∨ j.val = 3) (v r : A)
    (t : Pat r v (if j.val = 2 then v+3 else digit x 2)
      (if j.val = 3 then v+3 else digit x 3)) : Marker (hole x i j v) r := by
  have hi := h.1
  have ne : i ≠ j := by omega
  have a : digit (hole x i j v) 1 = v := by
    rw [← hi, digit_fin,hole,put_miss _ _ _ _ ne,put_hit]
  have b (u : ℕ) (l : 2 ≤ u) (g : u ≤ 3) :
      digit (hole x i j v) u = if j.val = u then v+3 else digit x u := by
    split
    · subst u
      rw [digit_fin,hole,put_hit]
    rw [digit,digit,dif_pos (by omega),dif_pos (by omega)]
    exact hole_miss (by dsimp;omega) (by dsimp;omega)
  left
  refine ⟨(hole_miss (by simp;omega) (by simp;omega)).trans h.2.1,?_,?_⟩
  · rw [a,b 2 (by decide) (by decide),b 3 (by decide) (by decide)]
    exact t
  intro u hg
  rw [hole_miss (by omega) (by omega)]
  exact h.2.2.1 _ (by omega)

theorem main_meets (hm : 5 ≤ m) {x : W m} {i : Fin (m+1)} (h : MainStar x i) (r : A) :
    ∃ y, Marker y r ∧ Meets x i y := by
  let j : Fin (m+1) := ⟨2,by omega⟩
  let u : Fin (m+1) := ⟨3,by omega⟩
  have b : Bit (digit x 2) := by rw [digit,dif_pos (by omega)]; exact h.2.2.1 _ le_rfl
  have c : Bit (digit x 3) := by rw [digit,dif_pos (by omega)]; exact h.2.2.1 _ (by dsimp;omega)
  have small (v r : A) (g : Pat r v (v+3) (digit x 3)) :
      ∃ y, Marker y r ∧ Meets x i y :=
    ⟨_,hole_tag hm h (Or.inl (rfl : j.val = 2)) v r g,
      hole_meets _ _ _ _ (by rw [h.1];exact Nat.lt_succ_self _)⟩
  have large (v r : A) (g : Pat r v (digit x 2) (v+3)) :
      ∃ y, Marker y r ∧ Meets x i y :=
    ⟨_,hole_tag hm h (Or.inr (rfl : u.val = 3)) v r g,
      hole_meets _ _ _ _ (by rw [h.1];change 1 < 3;decide)⟩
  fin_cases r
  · exact small 1 0 (Or.inl ⟨rfl,rfl,rfl,c⟩)
  · exact large 4 1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,b,rfl⟩))))
  · exact small 4 2 (Or.inr (Or.inl ⟨rfl,rfl,rfl,c⟩))
  · exact large 0 3 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,b,rfl⟩)))
  · exact large 1 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,b,rfl⟩))))

end DBFive

namespace DBFive
open Table

variable {m : ℕ} {d : W m → A} {P : W m → Prop}

theorem Meets.transfer {x y z : W m} {i : Fin (m+1)} (h : Meets x i y)
    (e : Apart x z i) : Meets z i y := by
  obtain ⟨j,n,a,b⟩ := h
  refine ⟨j,n,?_,b⟩
  intro u g
  by_cases h : u = i
  · rw [h,put_hit]
  rw [put_miss _ _ _ _ h,← e _ h,← a u g,put_miss _ _ _ _ h]

theorem StarB.same {x : W m} {i : Fin (m+1)} (hm : 5 ≤ m) (a : StarB x i) :
    i = slot hm 2 ∧ Apart (baseB m) x i := by
  have v := a.1
  have e : i = slot hm 2 := Fin.ext v
  refine ⟨e,?_⟩
  intro j hj
  by_cases t : j = 0
  · rw [t,a.2.1];rfl
  have f : j.val ≠ 0 := fun z => t (Fin.ext z)
  have g : j.val ≠ 2 := by omega
  rw [a.2.2 j f g,(star_b hm).2.2 j f g]

theorem StarC.same {x : W m} {i : Fin (m+1)} (hm : 5 ≤ m) (a : StarC x i) :
    i = slot hm 4 ∧ Apart (baseC m) x i := by
  have v := a.1
  have e : i = slot hm 4 := Fin.ext v
  refine ⟨e,?_⟩
  intro j hj
  by_cases t : j = 0
  · rw [t,a.2.1];rfl
  by_cases f : j.val = 1
  · rw [← digit_fin (baseC m) j,← digit_fin x j,f,(star_c hm).2.2.1,a.2.2.1]
  have z : j.val ≠ 0 := fun g => t (Fin.ext g)
  have u : 2 ≤ j.val := by omega
  have w : j.val < m := by omega
  rw [a.2.2.2 j u w,(star_c hm).2.2.2 j u w]

-- The ten contacts for B and C, grouped by the desired phase.
theorem aux_meets {hm : 5 ≤ m} (hu : UniqueStars m) (hmk : MarkersOK m) (s : Scheme d)
    (hp : Closes (initial hm) d P) (st : P (seed m)) {x : W m} {i : Fin (m+1)}
    (hx : StarB x i ∨ StarC x i) (r : A) : ∃ y, Tagged d y r ∧ P y ∧ Meets x i y := by
  have tab := all_pad hu hmk s hp st
  have regular (a b c u : A) (g : Pat u a b c ∨ AuxPat u a b c) :
      Tagged d (expand m (row a b c)) u ∧ P (expand m (row a b c)) :=
    ⟨stamp hm hmk s a b c u g,tab _ _ _ _ g⟩
  have turned (a b c u : A) (g : Pat u a b c ∨ AuxPat u a b c) :
      Tagged d (expand m (moved a b c)) (u+1) ∧ P (expand m (moved a b c)) := by
    obtain ⟨h,t⟩ := regular _ _ _ _ g
    exact ⟨moved_tag hm s h,(moved_iff hp h).mpr t⟩
  rcases hx with h|h
  · obtain ⟨rfl,e⟩ := h.same hm
    fin_cases r
    · obtain ⟨tag,ok⟩ := regular 1 4 0 0 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 1 (by decide +kernel)) e⟩
    · obtain ⟨tag,ok⟩ := regular 3 1 0 1 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 1 (by decide +kernel)) e⟩
    · obtain ⟨tag,ok⟩ := regular 4 2 0 2 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 1 (by decide +kernel)) e⟩
    · obtain ⟨tag,ok⟩ := regular 2 0 0 3 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 1 (by decide +kernel)) e⟩
    · obtain ⟨tag,ok⟩ := regular 0 1 4 4 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 3 (by decide +kernel)) e⟩
  · obtain ⟨rfl,e⟩ := h.same hm
    fin_cases r
    · obtain ⟨tag,ok⟩ := turned 1 1 4 4 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 2 (by decide +kernel)) e⟩
    · obtain ⟨tag,ok⟩ := turned 1 4 0 0 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 1 (by decide +kernel)) e⟩
    · obtain ⟨tag,ok⟩ := regular 1 2 0 2 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 2 (by decide +kernel)) e⟩
    · obtain ⟨tag,ok⟩ := regular 2 0 0 3 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 1 (by decide +kernel)) e⟩
    · obtain ⟨tag,ok⟩ := regular 1 0 2 4 (by unfold Pat AuxPat Bit; decide +kernel)
      exact ⟨_,tag,ok,Meets.transfer (meet hm 3 (by decide +kernel)) e⟩

theorem Closes.special {hm : 5 ≤ m} (hu : UniqueStars m) (hmk : MarkersOK m) (s : Scheme d)
    (hp : Closes (initial hm) d P) (st : P (seed m)) {p : W m} (h : Special p) : P p := by
  obtain ⟨x,i,k,q,c,hx,rfl⟩ := as_pt h
  apply (hp.pt_iff hu hx k q c).mpr
  have f : ∃ y, Tagged d y (phase x i k) ∧ P y ∧ Meets x i y := by
    rcases hx with g | g
    · obtain ⟨y,hy,t⟩ := main_meets hm g (phase x i k)
      exact ⟨y,s.tag hmk hy,hp.marker hu hmk s st hy,t⟩
    exact aux_meets hu hmk s hp st g _
  obtain ⟨y,⟨o,e⟩,hy,t⟩ := f
  exact (hp.contact hu s hx k o t e).mpr hy

end DBFive

namespace DBFive
namespace UQ

variable {m : ℕ} {x y : W m} {i j : Fin (m+1)} {r k : ℕ} {c : A}

/-- A cut moves the prefix to the end and increments precisely that prefix,
before translating the whole word. -/
structure Cut (x y : W m) (r : ℕ) (c : A) : Prop where
  front : ∀ k : ℕ, k + r ≤ m → digit y k = digit x (k + r) + c
  back : ∀ k : ℕ, k < r → digit y (m + 1 - r + k) = digit x k + 1 + c

theorem phaseCut (x : W m) (q : Fin (m+1)) (c : A) : Cut x (atPhase x q c) q.val c := by
  constructor
  · intro k hk
    rw [digit, dif_pos (by omega), atPhase, tr, roll_front _ _ _ (by dsimp; omega)]
    rw [digit, dif_pos (by omega)]
  · intro k hk
    rw [digit, dif_pos (by omega), atPhase, tr, roll_back _ _ (by omega) _ (by dsimp; omega)]
    rw [digit, dif_pos (by omega)]
    congr 3
    exact Fin.ext (by dsimp; omega)

theorem Cut.reverse (h : Cut x y r c) (hr : r ≤ m) : Cut y x (m + 1 - r) (-(1 + c)) := by
  constructor
  · intro k hk
    rw [Nat.add_comm k, h.back k (by omega)]
    abel
  · intro k hk
    rw [show m + 1 - (m + 1 - r) + k = k + r by omega, h.front k (by omega)]
    abel

theorem head (h : StarRep x i) : x 0 = 1 := by
  rcases h with a | b | d
  · exact a.2.1
  · exact b.2.1
  · exact d.2.1

theorem mainBit (a : MainStar x i) (hl : 2 ≤ k) (hu : k ≤ m) : Bit (digit x k) := by
  rw [digit, dif_pos (by omega)]
  exact a.2.2.1 _ hl

theorem bZero (b : StarB x i) (hu : k ≤ m) (h0 : k ≠ 0) (h2 : k ≠ 2) : digit x k = 0 := by
  rw [digit, dif_pos (by omega)]
  exact b.2.2 _ h0 h2

theorem cZero (d : StarC x i) (hl : 2 ≤ k) (hu : k < m) : digit x k = 0 := by
  rw [digit, dif_pos (by omega)]
  exact d.2.2.2 _ hl hu

theorem offBlank (h : StarRep x i) (hu : k ≤ m) (hne : k ≠ i.val) : Bit (digit x k) := by
  by_cases hk : k = 0
  · rw [hk, digit_zero, head h]
    exact Or.inr rfl
  rcases h with a | b | d
  · rw [a.1] at hne
    exact mainBit a (by omega) hu
  · rw [b.1] at hne
    exact Or.inl (bZero b hu hk hne)
  · rw [d.1] at hne
    by_cases h1 : k = 1
    · exact Or.inr (h1.symm ▸ d.2.2.1)
    · exact Or.inl (cZero d (by omega) (by omega))

theorem middleBit (h : StarRep x i) (hl : 3 ≤ k) (hu : k < m) : Bit (digit x k) := by
  apply offBlank h (by omega)
  rcases h with a | b | d
  · rw [a.1]; omega
  · rw [b.1]; omega
  · rw [d.1]; omega

/-- The main family has a 1 in both intervals, possibly at different positions. -/
theorem witnesses (hm : 5 ≤ m) (a : MainStar x i) :
    (∃ k : ℕ, 2 ≤ k ∧ k < m ∧ digit x k = 1) ∧
    (∃ k : ℕ, 3 ≤ k ∧ k ≤ m ∧ digit x k = 1) := by
  rcases a.2.2.2 with ⟨j,hj,hjm,he⟩ | ⟨h2,hm'⟩
  · rw [← digit_fin x j] at he
    exact ⟨⟨j.val, by omega, hjm, he⟩, ⟨j.val, hj, by omega, he⟩⟩
  · exact ⟨⟨2, le_rfl, by omega, h2⟩, ⟨m, by omega, le_rfl, by rwa [digit_last]⟩⟩

theorem sameBlank (hm : 5 ≤ m) (hx : StarRep x i) (hy : StarRep x j) : i = j := by
  have ab {s t} (a : MainStar x s) (b : StarB x t) : False := by
    obtain ⟨k,hk,hu,he⟩ := (witnesses hm a).2
    exact zero_ne_one ((bZero b hu (by omega) (by omega)).symm.trans he)
  have ac {s t} (a : MainStar x s) (d : StarC x t) : False := by
    obtain ⟨k,hk,hu,he⟩ := (witnesses hm a).1
    exact zero_ne_one ((cZero d hk hu).symm.trans he)
  have bc {s t} (b : StarB x s) (d : StarC x t) : False :=
    zero_ne_one ((bZero b (k := 1) (by omega) (by omega) (by omega)).symm.trans d.2.2.1)
  rcases hx with a | b | d <;> rcases hy with a' | b' | d'
  · exact Fin.ext (a.1.trans a'.1.symm)
  · exact (ab a b').elim
  · exact (ac a d').elim
  · exact (ab a' b).elim
  · exact Fin.ext (b.1.trans b'.1.symm)
  · exact (bc b d').elim
  · exact (ac a' d).elim
  · exact (bc b' d).elim
  · exact Fin.ext (d.1.trans d'.1.symm)

theorem shiftBit : ∀ a c : A, Bit a → a + c = 1 → Bit c := by
  unfold Bit
  decide

theorem noTwo : ∀ c : A, Bit c → ¬ Bit (1 + 1 + c) := by
  unfold Bit
  decide

theorem noZero : ∀ c : A, Bit c → 1 + c ≠ 0 := by
  unfold Bit
  decide

theorem noPair {a c : A} (ha : Bit a) (h : a + c = 0) (h' : 1 + 1 + c = 0) : False := by
  have he : a = 1 + 1 := add_right_cancel (h.trans h'.symm)
  rw [he] at ha
  exact (show ¬Bit ((1 : A) + 1) by unfold Bit; decide) ha

theorem Cut.wrappedHead (h : Cut x y r c) (h0 : x 0 = 1) (hr : 0 < r) :
    digit y (m + 1 - r) = 1 + 1 + c := by
  simpa only [Nat.add_zero, digit_zero, h0] using h.back 0 hr

theorem cutMain (hm : 5 ≤ m) (a : MainStar x i) (hy : StarRep y j) (h : Cut x y 1 c) :
    False := by
  have hend : digit y m = 1 + 1 + c := by
    simpa only [Nat.add_sub_cancel] using h.wrappedHead a.2.1 (by omega)
  rcases hy with a' | b | d
  · obtain ⟨k,hk,hu,h1⟩ := (witnesses hm a').1
    rw [h.front k (by omega)] at h1
    have hc := shiftBit _ c (mainBit a (k := k + 1) (by omega) (by omega)) h1
    have he := mainBit a' (k := m) (by omega) le_rfl
    rw [hend] at he
    exact noTwo c hc he
  · have h3 := bZero b (k := 3) (by omega) (by omega) (by omega)
    have he := bZero b (k := m) le_rfl (by omega) (by omega)
    rw [h.front 3 (by omega)] at h3
    rw [hend] at he
    exact noPair (mainBit a (k := 4) (by omega) (by omega)) h3 he
  · have h1 := d.2.2.1
    rw [h.front 1 (by omega)] at h1
    have hc := shiftBit _ c (mainBit a (k := 2) le_rfl (by omega)) h1
    obtain ⟨k,hk,hu,he⟩ := (witnesses hm a).2
    have hz := cZero d (k := k - 1) (by omega) (by omega)
    rw [h.front _ (by omega), Nat.sub_add_cancel (by omega), he] at hz
    exact noZero c hc hz

theorem cutB (hm : 5 ≤ m) (b : StarB x i) (hy : StarRep y j) (h : Cut x y 2 c) :
    False := by
  have h3 := middleBit hy (k := 3) (by omega) (by omega)
  have he := middleBit hy (k := m + 1 - 2) (by omega) (by omega)
  rw [h.front 3 (by omega), bZero b (by omega) (by omega) (by omega), zero_add] at h3
  rw [h.wrappedHead b.2.1 (by omega)] at he
  exact noTwo c h3 he

theorem cutC (hm : 5 ≤ m) (d : StarC x i) (hy : StarRep y j) (h : Cut x y m c) :
    False := by
  have h1 : digit y 1 = 1 + 1 + c := by
    simpa only [Nat.add_sub_cancel_left] using h.wrappedHead d.2.1 (by omega)
  have h2 : digit y 2 = 1 + 1 + c := by
    simpa only [Nat.add_sub_cancel_left, d.2.2.1] using h.back 1 (by omega)
  have late (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ m) : digit y k = 1 + c := by
    have he := h.back (k - 1) (by omega)
    rw [show m + 1 - m + (k - 1) = k by omega, cZero d (by omega) (by omega), zero_add] at he
    exact he
  rcases hy with a | b | d'
  · obtain ⟨k,hk,hu,he⟩ := (witnesses hm a).2
    rw [late k hk hu] at he
    have hb := mainBit a (k := 2) le_rfl (by omega)
    rw [h2] at hb
    exact noTwo c (shiftBit 1 c (Or.inr rfl) he) hb
  · have h3 := bZero b (k := 3) (by omega) (by omega) (by omega)
    have he := bZero b (k := 1) (by omega) (by omega) (by omega)
    rw [late 3 (by omega) (by omega)] at h3
    rw [h1] at he
    exact noPair (Or.inr rfl) h3 he
  · have hz := cZero d' (k := 2) le_rfl (by omega)
    rw [h2, ← h1, d'.2.2.1] at hz
    exact one_ne_zero hz

theorem noBlankCut (hm : 5 ≤ m) (hx : StarRep x i) (hy : StarRep y j) (h : Cut x y i.val c) :
    False := by
  rcases hx with a | b | d
  · rw [a.1] at h
    exact cutMain hm a hy h
  · rw [b.1] at h
    exact cutB hm b hy h
  · rw [d.1] at h
    exact cutC hm d hy h

/-- A nonzero cut must meet a blank in at least one direction. Otherwise
the new head forces a binary translation and the old head becomes 2 or 3. -/
theorem cutZero (hm : 5 ≤ m) (hx : StarRep x i) (hy : StarRep y j)
    (h : Cut x y r c) (hr : r ≤ m) : r = 0 := by
  by_contra hn
  by_cases hi : r = i.val
  · rw [hi] at h
    exact noBlankCut hm hx hy h
  by_cases hj : m + 1 - r = j.val
  · have inv := h.reverse hr
    rw [hj] at inv
    exact noBlankCut hm hy hx inv
  have h0 := h.front 0 (by omega)
  rw [digit_zero, head hy, Nat.zero_add] at h0
  have hc := shiftBit _ _ (offBlank hx hr hi) h0.symm
  have he := offBlank hy (by omega) hj
  rw [h.wrappedHead (head hx) (by omega)] at he
  exact noTwo c hc he

end UQ

theorem uniqueStars {m : ℕ} (hm : 5 ≤ m) : UniqueStars m := by
  intro x i hx q c j hy
  have hq := UQ.cutZero hm hx hy (UQ.phaseCut x q c) (by omega)
  rw [atPhase, hq, roll_zero] at hy
  have hc := UQ.head hy
  simp only [tr, UQ.head hx, add_eq_left] at hc
  rw [hc, tr_zero] at hy
  exact ⟨hq, hc, UQ.sameBlank hm hx hy⟩

namespace UQ

variable {m : ℕ} {x : W m}

/-- Cutting just before the first 1 wraps only zeros, so the word stays
binary. If there is no 1, a translation gives the all-ones word. -/
theorem binaryHead (hb : Binary x) : ∃ y : W m, Orb x y ∧ Binary y ∧ y 0 = 1 := by
  by_cases h : ∃ k : ℕ, k ≤ m ∧ digit x k = 1
  · obtain ⟨hk,he⟩ := Nat.find_spec h
    let q : Fin (m+1) := ⟨Nat.find h, by omega⟩
    have small (j : Fin (m+1)) (hj : j.val < q.val) : x j = 0 := by
      apply (hb j).resolve_right
      intro e
      exact Nat.find_min h hj ⟨by omega, by rwa [digit_fin]⟩
    refine ⟨roll x q.val, roll_orb _ _ (by omega), ?_, ?_⟩
    · intro i
      by_cases hi : i.val + q.val < m+1
      · rw [roll_front _ _ _ hi]
        exact hb _
      · rw [roll_back _ _ (by omega) _ (by omega), small _ (by dsimp; omega), zero_add]
        exact Or.inr rfl
    · rw [roll_hit, ← digit_fin x q]
      exact he
  · have hz (i : Fin (m+1)) : x i = 0 := by
      exact (hb i).resolve_right fun e => h ⟨i.val, by omega, by rwa [digit_fin]⟩
    refine ⟨tr x 1, tr_orb x 1, ?_, ?_⟩
    · intro i
      right
      simp [tr, hz]
    · simp [tr, hz]

theorem rollCut (x : W m) {r : ℕ} (hr : r ≤ m) : Cut x (roll x r) r 0 := by
  have h := phaseCut x ⟨r, by omega⟩ 0
  rw [atPhase, tr_zero] at h
  exact h

/-- The exceptional word with a 1 at each end rolls to a main star. -/
theorem rollLast (hm : 5 ≤ m) (he : digit x m = 1)
    (hz : ∀ k : ℕ, 1 ≤ k → k < m → digit x k = 0) : Special x := by
  have h := rollCut x (r := m) le_rfl
  have h0 := h.front 0 (by omega)
  rw [digit_zero, Nat.zero_add, he, add_zero] at h0
  have tail (j : Fin (m+1)) (hj : 2 ≤ j.val) : roll x m j = 1 := by
    have e := h.back (j.val - 1) (by omega)
    rw [show m + 1 - m + (j.val - 1) = j.val by omega, digit_fin,
        hz _ (by omega) (by omega), zero_add, add_zero] at e
    exact e
  refine ⟨roll x m, ⟨1, by omega⟩, Or.inl ⟨rfl, h0, fun j hj => Or.inr (tail j hj), ?_⟩,
    (roll_orb x m (by omega)).symm⟩
  exact Or.inl ⟨⟨3, by omega⟩, le_rfl, by dsimp; omega, tail _ (by dsimp; omega)⟩

/-- The exceptional word starting 111 and ending in zeros rolls to star C. -/
theorem rollOne (hm : 5 ≤ m) (h1 : digit x 1 = 1) (h2 : digit x 2 = 1)
    (hz : ∀ k : ℕ, 3 ≤ k → k ≤ m → digit x k = 0) : Special x := by
  have h := rollCut x (r := 1) (by omega)
  refine ⟨roll x 1, Fin.last m, Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_⟩),
    (roll_orb x 1 (by omega)).symm⟩
  · rw [← digit_zero (roll x 1), h.front 0 (by omega), Nat.zero_add, h1, add_zero]
  · rw [h.front 1 (by omega), h2, add_zero]
  · intro j hj hu
    rw [← digit_fin (roll x 1) j, h.front _ (by omega), hz _ (by omega) (by omega), add_zero]

theorem binaryLeading (hm : 5 ≤ m) (hb : Binary x) (h0 : x 0 = 1) : Special x := by
  by_cases ha : MainStar x ⟨1, by omega⟩
  · exact ⟨x, _, Or.inl ha, orfl _⟩
  have bit (k : ℕ) (hk : k ≤ m) : Bit (digit x k) := by
    rw [digit, dif_pos (by omega)]
    exact hb _
  have mid (k : ℕ) (hl : 3 ≤ k) (hu : k < m) : digit x k = 0 := by
    apply (bit k (by omega)).resolve_right
    intro e
    refine ha ⟨rfl, h0, fun j _ => hb j, Or.inl ⟨⟨k, by omega⟩, hl, hu, ?_⟩⟩
    rwa [digit, dif_pos (by omega)] at e
  have ends (h2 : digit x 2 = 1) (he : digit x m = 1) : False :=
    ha ⟨rfl, h0, fun j _ => hb j, Or.inr ⟨h2, by rwa [digit_last] at he⟩⟩
  rcases bit 1 (by omega) with h1 | h1
  · rcases bit m le_rfl with he | he
    · refine ⟨x, ⟨2, by omega⟩, Or.inr (Or.inl ⟨rfl, h0, ?_⟩), orfl _⟩
      intro j hj h2
      rw [← digit_fin x j]
      by_cases hj1 : j.val = 1
      · rwa [hj1]
      by_cases hjm : j.val = m
      · rwa [hjm]
      exact mid _ (by omega) (by omega)
    · apply rollLast hm he
      intro k hl hu
      by_cases hk : k = 1
      · rwa [hk]
      by_cases hk2 : k = 2
      · rw [hk2]
        exact (bit 2 (by omega)).resolve_right (fun e => ends e he)
      exact mid k (by omega) hu
  · rcases bit 2 (by omega) with h2 | h2
    · refine ⟨x, Fin.last m, Or.inr (Or.inr ⟨rfl, h0, h1, ?_⟩), orfl _⟩
      intro j hj hu
      rw [← digit_fin x j]
      by_cases hj2 : j.val = 2
      · rwa [hj2]
      exact mid _ (by omega) hu
    · apply rollOne hm h1 h2
      intro k hl hu
      by_cases hk : k = m
      · rw [hk]
        exact (bit m le_rfl).resolve_right (ends h2)
      exact mid k hl (by omega)

end UQ

theorem binarySpecial {m : ℕ} (hm : 5 ≤ m) {x : W m} (hb : Binary x) : Special x := by
  obtain ⟨y,ho,hy,h0⟩ := UQ.binaryHead hb
  exact (UQ.binaryLeading hm hy h0).orb ho.symm

end DBFive

namespace DBFive
namespace MU

local instance bitDec (a : A) : Decidable (Bit a) := by unfold Bit; infer_instance
local instance patDec (r a b c : A) : Decidable (Pat r a b c) := by unfold Pat; infer_instance
local instance auxDec (r a b c : A) : Decidable (AuxPat r a b c) := by unfold AuxPat; infer_instance

/-- Each digit after the four-letter prefix is binary. A nonzero digit there
    can only come from one of the five families. -/
abbrev Later (r a b c d : A) := Bit d ∧ (d = 0 ∨ Pat r a b c)

/-- Local consequences of the sixteen possible prefixes. The last three
    clauses test cuts after one, two or three letters. In each, the first
    digit after the cut must translate to 1 and the wrapped 1 to 1 + 1 + t.
    For cut 1, d lands at index 4. For cut 2, d lands at index 2. For cut 3,
    d and e are the source digits landing at indices 1 and 2. -/
structure PrefixLaws (r a b c : A) : Prop where
  label : ∀ s, Pat s a b c ∨ AuxPat s a b c → r = s
  main : Bit b → Bit c → c = 0 ∧ ¬Pat r a b c
  noB : a = 0 → c ≠ 0
  noC : a = 1 → b = 0 → c ≠ 0
  no44 : a ≠ 4 ∨ b ≠ 4
  after1 : (a = 2 ∨ a = 3) → Bit b ∧ Bit c
  after2 : (b = 2 ∨ b = 3) → Bit c
  shifted : ∀ t, Bit t → Bit (a + 1 + t) → Bit (b + 1 + t) → Bit (c + 1 + t) → False
  cut1 : ∀ t, a + t = 1 → (Bit (1 + 1 + t) ∨ (b + t = 1 ∧ c + t = 0)) →
    ∀ d, Later r a b c d → Bit (d + t) → False
  cut2 : ∀ t, b + t = 1 → Bit (1 + 1 + t) → (Bit (a + 1 + t) ∨ c + t = 1) →
    ∀ d, Later r a b c d → (c + t ≠ 4 ∨ d + t ≠ 4) → False
  cut3 : ∀ t, c + t = 1 → ((1 + 1 + t = 2 ∨ 1 + 1 + t = 3) → Bit (b + 1 + t)) →
    Bit (a + 1 + t) →
    ∀ d e, Later r a b c d → Later r a b c e → (d + t ≠ 4 ∨ e + t ≠ 4) → False

theorem laws {a b c r : A} (h : Pat r a b c ∨ AuxPat r a b c) : PrefixLaws r a b c := by
  rcases h with
    (⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl⟩ |
     ⟨rfl, rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl, rfl⟩) |
    (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
     ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
  all_goals constructor <;> decide

variable {m : ℕ} {x y : W m} {r : A} {u : Fin (m+1)}

theorem at_digit (x : W m) {i : ℕ} (hi : i ≤ m) :
    digit x i = x ⟨i, by omega⟩ :=
  digit_fin x ⟨i, by omega⟩

theorem marker_prefix (h : Marker x r) :
    Pat r (digit x 1) (digit x 2) (digit x 3) ∨
    AuxPat r (digit x 1) (digit x 2) (digit x 3) :=
  h.imp (fun g => g.2.1) (fun g => g.2.1)

theorem later (h : Marker x r) (i : ℕ) (hi : 4 ≤ i) (him : i ≤ m) :
    Later r (digit x 1) (digit x 2) (digit x 3) (digit x i) := by
  rw [at_digit x him]
  rcases h with ⟨_, hp, hb⟩ | ⟨_, _, hz⟩
  · exact ⟨hb _ hi, .inr hp⟩
  · exact ⟨.inl (hz _ hi), .inl (hz _ hi)⟩

theorem main_bit (h : MainStar x u) (i : ℕ) (hi : 2 ≤ i) (him : i ≤ m) :
    Bit (digit x i) := by
  rw [at_digit x him]
  exact h.2.2.1 _ hi

theorem b_zero (h : StarB x u) (i : ℕ) (him : i ≤ m) (h0 : i ≠ 0) (h2 : i ≠ 2) :
    digit x i = 0 := by
  rw [at_digit x him]
  exact h.2.2 _ h0 h2

theorem c_zero (h : StarC x u) (i : ℕ) (hi : 2 ≤ i) (him : i < m) :
    digit x i = 0 := by
  rw [at_digit x him.le]
  exact h.2.2.2 _ hi him

/-- When the digits at indices 2 and 3 are binary, the marker is auxiliary
    and all digits from index 3 onward vanish. This excludes a main star. -/
theorem not_star (hm : 5 ≤ m) (hx : Marker x r) (hs : StarRep x u) : False := by
  have p := laws (marker_prefix hx)
  rcases hs with h | h | h
  · obtain ⟨hc, hp⟩ := p.main (main_bit h 2 le_rfl (by omega))
      (main_bit h 3 (by omega) (by omega))
    have zero (j : ℕ) (hj : 3 ≤ j) (hjm : j ≤ m) : digit x j = 0 := by
      by_cases he : j = 3
      · rwa [he]
      · exact (later hx j (by omega) hjm).2.resolve_right hp
    rcases h.2.2.2 with ⟨j, hj, hjm, hj1⟩ | ⟨_, hl⟩
    · have he := zero j.val hj hjm.le
      rw [digit_fin, hj1] at he
      exact one_ne_zero he
    · have he := zero m (by omega) le_rfl
      rw [digit_last, hl] at he
      exact one_ne_zero he
  · exact p.noB (b_zero h 1 (by omega) (by decide) (by decide))
      (b_zero h 3 (by omega) (by decide) (by decide))
  · exact p.noC h.2.2.1 (c_zero h 2 le_rfl (by omega))
      (c_zero h 3 (by omega) (by omega))

/-- Constraints common to every possible target of a cut. Only StarC can
    have a nonbinary last letter. After a 2 or 3 all later digits are binary. -/
structure Target (y : W m) : Prop where
  head : digit y 0 = 1
  middle : ∀ i, 4 ≤ i → i < m → Bit (digit y i)
  edge : Bit (digit y m) ∨ (digit y 1 = 1 ∧ digit y 2 = 0)
  no44 : digit y 1 ≠ 4 ∨ digit y 2 ≠ 4
  after : ∀ i j, 0 < i → i < j → j ≤ m →
    (digit y i = 2 ∨ digit y i = 3) → Bit (digit y j)

theorem marker_target (hm : 5 ≤ m) (hx : Marker x r) : Target x := by
  have p := laws (marker_prefix hx)
  have h0 : x 0 = 1 := hx.elim (fun h => h.1) (fun h => h.1)
  refine ⟨(digit_zero x).trans h0, fun i hi him => (later hx i hi him.le).1,
    .inl (later hx m (by omega) le_rfl).1, p.no44, ?_⟩
  intro i j hi hij hj h
  by_cases h4 : 4 ≤ j
  · exact (later hx j h4 hj).1
  have cases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (p.after1 h).1
  · exact (p.after1 h).2
  · exact p.after2 h

theorem star_target (hm : 5 ≤ m) (hs : StarRep x u) : Target x := by
  have not4 : ∀ a : A, Bit a → a ≠ 4 := by decide
  have not23 : ∀ a : A, Bit a → (a = 2 ∨ a = 3) → False := by decide
  rcases hs with h | h | h
  · refine ⟨(digit_zero x).trans h.2.1, fun i hi him => main_bit h i (by omega) him.le,
      .inl (main_bit h m (by omega) le_rfl),
      .inr (not4 _ (main_bit h 2 le_rfl (by omega))), ?_⟩
    intro i j hi hij hj _
    exact main_bit h j (by omega) hj
  · have h1 := b_zero h 1 (by omega) (by decide) (by decide)
    refine ⟨(digit_zero x).trans h.2.1, fun i hi him =>
      .inl (b_zero h i him.le (by omega) (by omega)),
      .inl (.inl (b_zero h m le_rfl (by omega) (by omega))),
      .inl (not4 _ (.inl h1)), ?_⟩
    intro i j hi hij hj he
    by_cases h2 : j = 2
    · have e : i = 1 := by omega
      rw [e] at he
      exact (not23 _ (.inl h1) he).elim
    · exact .inl (b_zero h j hj (by omega) h2)
  · have h1 := h.2.2.1
    refine ⟨(digit_zero x).trans h.2.1, fun i hi him => .inl (c_zero h i (by omega) him),
      .inr ⟨h1, c_zero h 2 le_rfl (by omega)⟩, .inl (not4 _ (.inr h1)), ?_⟩
    intro i j hi hij hj he
    have hb : Bit (digit x i) := by
      by_cases e : i = 1
      · rw [e]; exact .inr h1
      · exact .inl (c_zero h i (by omega) (by omega))
    exact (not23 _ hb he).elim

variable {q : ℕ} {t : A}

theorem front (he : y = tr (roll x q) t) (i : ℕ) (hi : i + q ≤ m) :
    digit y i = digit x (i + q) + t := by
  rw [he, at_digit _ (show i ≤ m by omega), at_digit x hi]
  unfold tr
  rw [roll_front x q _ (Nat.lt_succ_of_le hi)]

theorem back (he : y = tr (roll x q) t) (hq : q ≤ m) (i j : ℕ) (hi : i ≤ m)
    (hij : i + q = m + 1 + j) : digit y i = digit x j + 1 + t := by
  rw [he, at_digit _ hi, at_digit x (show j ≤ m by omega)]
  unfold tr
  rw [roll_back x q (by omega) _ (by dsimp; omega)]
  congr 3
  exact Fin.ext (by dsimp; omega)

/-- A cut of at least four positions wraps the entire prefix. Its initial
    1 becomes a 2 or 3, forcing the next three translated letters to be bits.
    The shorter cuts use the boundary constraints in the prefix table. -/
theorem cut_identity (hm : 5 ≤ m) (hx : Marker x r) (hy : Target y)
    (hq : q ≤ m) (he : y = tr (roll x q) t) : q = 0 ∧ t = 0 := by
  have p := laws (marker_prefix hx)
  have hx0 := (marker_target hm hx).head
  have h0 := hy.head
  rw [front he 0 (by omega), Nat.zero_add] at h0
  have h4 := hy.middle 4 le_rfl (by omega)
  have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ 4 ≤ q := by omega
  rcases cases with rfl | rfl | rfl | rfl | hq4
  · rw [hx0] at h0
    exact ⟨rfl, add_left_cancel (h0.trans (add_zero _).symm)⟩
  · have hedge := hy.edge
    rw [back he hq m 0 le_rfl (by omega), hx0, front he 1 (by omega),
      front he 2 (by omega)] at hedge
    rw [front he 4 (by omega)] at h4
    exact (p.cut1 t h0 hedge _ (later hx 5 (by omega) (by omega)) h4).elim
  · have hedge := hy.edge.imp_right And.left
    have hw := hy.middle (m - 1) (by omega) (by omega)
    rw [back he hq (m - 1) 0 (by omega) (by omega), hx0] at hw
    rw [back he hq m 1 le_rfl (by omega), front he 1 (by omega)] at hedge
    have h44 := hy.no44
    rw [front he 1 (by omega), front he 2 (by omega)] at h44
    exact (p.cut2 t h0 hw hedge _ (later hx 4 (by omega) (by omega)) h44).elim
  · have hw := hy.after (m - 2) m (by omega) (by omega) le_rfl
    have hw' := hy.middle (m - 1) (by omega) (by omega)
    have h44 := hy.no44
    rw [back he hq (m - 2) 0 (by omega) (by omega), hx0,
      back he hq m 2 le_rfl (by omega)] at hw
    rw [back he hq (m - 1) 1 (by omega) (by omega)] at hw'
    rw [front he 1 (by omega), front he 2 (by omega)] at h44
    exact (p.cut3 t h0 hw hw' _ _ (later hx 4 le_rfl (by omega))
      (later hx 5 (by omega) (by omega)) h44).elim
  · have ht : Bit t := by
      have hbit : ∀ a b : A, Bit a → a + b = 1 → Bit b := by decide
      exact hbit _ _ (later hx q hq4 hq).1 h0
    let k := m + 1 - q
    have hk : digit y k = 2 ∨ digit y k = 3 := by
      rw [back he hq k 0 (by omega) (by omega), hx0]
      rcases ht with rfl | rfl <;> decide
    have hb (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : Bit (digit x i + 1 + t) := by
      have h := hy.after k (k + i) (by omega) (by omega) (by omega) hk
      rw [back he hq (k + i) i (by omega) (by omega)] at h
      exact h
    exact (p.shifted t ht (hb 1 le_rfl (by decide)) (hb 2 (by decide) (by decide))
      (hb 3 (by decide) le_rfl)).elim

theorem orbit_eq (hm : 5 ≤ m) (hx : Marker x r) (hy : Target y) (h : Orb x y) :
    y = x := by
  obtain ⟨q, t, he⟩ := orb_form h
  obtain ⟨hq, ht⟩ := cut_identity hm hx hy (by omega) he
  rw [he, hq, ht, roll_zero, tr_zero]

theorem marker_unique {s : A} (hm : 5 ≤ m) (hx : Marker x r) (hy : Marker y s)
    (h : Orb x y) : x = y ∧ r = s := by
  have e := orbit_eq hm hx (marker_target hm hy) h
  subst y
  exact ⟨rfl, (laws (marker_prefix hx)).label s (marker_prefix hy)⟩

end MU

theorem markersOK {m : ℕ} (hm : 5 ≤ m) : MarkersOK m := by
  constructor
  · rintro x r hx ⟨y, u, hy, h⟩
    have e := MU.orbit_eq hm hx (MU.star_target hm hy) h.symm
    subst y
    exact MU.not_star hm hx hy
  · intro x r hx y s hy h
    obtain ⟨rfl, rfl⟩ := MU.marker_unique hm hx hy h
    rfl

end DBFive

namespace DBFive
namespace OC

variable {m : ℕ}

/-- At a cut of the word, the letters before the cut wrap around and increase by one. -/
def fits (x : W m) (r : ℕ) (t : A) (j : Fin (m+1)) : Prop :=
  if j.val < r then Bit (x j + 1 + t) else Bit (x j + t)

/-- The coordinates in `u` rule out every binary phase. -/
def Block (x : W m) (u : Finset (Fin (m+1))) : Prop :=
  ∀ r t, ¬ ∀ j ∈ u, fits x r t j

theorem star_bit {x : W m} {i j : Fin (m+1)} (hs : StarRep x i) (hj : j ≠ i) :
    Bit (x j) := by
  by_cases h0 : j = 0
  · subst j
    right
    rcases hs with h | h | h <;> exact h.2.1
  have hv : j.val ≠ 0 := fun e => h0 (Fin.ext e)
  have hn : j.val ≠ i.val := fun e => hj (Fin.ext e)
  rcases hs with ⟨hi, -, hb, -⟩ | ⟨hi, -, hb⟩ | ⟨hi, -, h1, hb⟩
  · exact hb j (by omega)
  · exact Or.inl (hb j hv (by omega))
  · by_cases he : j.val = 1
    · right
      rw [← digit_fin x j, he, h1]
    · exact Or.inl (hb j (by omega) (by omega))

theorem special_cut {x : W m} (hx : Special x) :
    ∃ r t, ∃ k : Fin (m+1), ∀ j, j ≠ k → fits x r t j := by
  obtain ⟨y, i, hs, ho⟩ := hx
  obtain ⟨q, t, rfl⟩ := orb_form ho.symm
  let k : Fin (m+1) := if h : i.val + q.val < m+1 then ⟨i.val + q.val, h⟩
    else ⟨i.val + q.val - (m+1), by omega⟩
  refine ⟨q.val, t, k, ?_⟩
  intro j hj
  have inv (p : Fin (m+1)) (hp : p.val + q.val = j.val ∨ p.val + q.val = j.val + (m+1)) :
      p ≠ i := by
    intro he
    subst p
    have hk : j.val ≠ k.val := fun e => hj (Fin.ext e)
    dsimp [k] at hk
    split at hk <;> dsimp at hk <;> omega
  unfold fits
  split
  · let p : Fin (m+1) := ⟨j.val + (m+1) - q.val, by omega⟩
    have hp : p.val + q.val = j.val + (m+1) := by dsimp [p]; omega
    have hb := star_bit hs (inv p (Or.inr hp))
    rw [tr, roll_back _ _ (by omega) _ (by omega)] at hb
    simpa only [hp, Nat.add_sub_cancel] using hb
  · let p : Fin (m+1) := ⟨j.val - q.val, by omega⟩
    have hp : p.val + q.val = j.val := by dsimp [p]; omega
    have hb := star_bit hs (inv p (Or.inl hp))
    rw [tr, roll_front _ _ _ (by omega)] at hb
    simpa only [hp] using hb

theorem two_blocks {x : W m} {u v : Finset (Fin (m+1))}
    (hu : Block x u) (hv : Block x v) (hd : Disjoint u v) : Ordinary x := by
  intro hs
  obtain ⟨r, t, k, hk⟩ := special_cut hs
  by_cases h : k ∈ u
  · exact hv r t (fun j hj => hk j (fun e => Finset.disjoint_left.mp hd h (e ▸ hj)))
  · exact hu r t (fun j hj => hk j (fun e => h (e ▸ hj)))

theorem Block.agree {x y : W m} {u : Finset (Fin (m+1))}
    (hu : Block x u) (he : ∀ j ∈ u, x j = y j) : Block y u := by
  intro r t ht
  apply hu r t
  intro j hj
  simpa only [fits, he j hj] using ht j hj

theorem pair {x : W m} {i j : Fin (m+1)} (hij : i < j) (he : x j = x i + 3) :
    Block x {i, j} := by
  have bad : ∀ a t : A, (Bit (a+t) → ¬ Bit (a+3+t)) ∧
      (Bit (a+1+t) → ¬ Bit (a+3+t)) ∧ (Bit (a+1+t) → ¬ Bit (a+3+1+t)) := by
    unfold Bit
    decide
  intro r t ht
  have hi := ht i (by simp)
  have hj := ht j (by simp)
  rw [fits] at hi
  rw [fits, he] at hj
  split at hi <;> split at hj
  · exact (bad _ _).2.2 hi hj
  · exact (bad _ _).2.1 hi hj
  · omega
  · exact (bad _ _).1 hi hj

theorem triple {x : W m} {i j : Fin (m+1)} (h0 : x 0 = 0) (hi : x i = 2) (hj : x j = 4) :
    Block x {0, i, j} := by
  let possible : A → A → Prop := fun a t => Bit (a+1+t) ∨ Bit (a+t)
  have bad : ∀ t, possible 0 t → possible 2 t → ¬ possible 4 t := by
    unfold possible Bit
    decide
  intro r t ht
  have hp (k : Fin (m+1)) (hk : k ∈ ({0, i, j} : Finset (Fin (m+1)))) :
      possible (x k) t := by
    have hf := ht k hk
    unfold fits at hf
    split at hf
    · exact Or.inl hf
    · exact Or.inr hf
  exact bad t (h0 ▸ hp 0 (by simp)) (hi ▸ hp i (by simp)) (hj ▸ hp j (by simp))

/- If the support lies in three consecutive letters and there are no bad
   pairs, all low letters precede all high letters. Cut at the first high
   letter (or at the end), so that the prefix increases by one. -/
theorem interval_phase {x : W m} (a : A)
    (hc : ∀ i, x i = a-1 ∨ x i = a ∨ x i = a+1)
    (hn : ∀ i j, i < j → x j ≠ x i + 3) :
    ∃ y, Orb x y ∧ Binary y := by
  classical
  let P : ℕ → Prop := fun r => r = m+1 ∨ ∃ i, i.val = r ∧ x i = a+1
  have ex : ∃ r, P r := ⟨m+1, Or.inl rfl⟩
  let r := Nat.find ex
  have hr : r ≤ m+1 := Nat.find_min' ex (Or.inl rfl)
  have allowed : ∀ b z : A, z = b-1 ∨ z = b ∨ z = b+1 →
      (z ≠ b+1 → Bit (z+1 + -b)) ∧ (z ≠ b-1 → Bit (z + -b)) := by
    unfold Bit
    decide
  have before (i : Fin (m+1)) (hi : i.val < r) : Bit (x i + 1 + -a) :=
    (allowed _ _ (hc i)).1 (fun e => Nat.find_min ex hi (Or.inr ⟨i, rfl, e⟩))
  have after (i : Fin (m+1)) (hi : r ≤ i.val) : Bit (x i + -a) := by
    apply (allowed _ _ (hc i)).2
    intro he
    have spec : P r := Nat.find_spec ex
    rcases spec with h | ⟨k, hk, hkx⟩
    · omega
    have ha : ∀ b : A, b+1 ≠ b-1 ∧ b+1+3 = b-1 := by decide
    rcases (show k ≤ i by omega).eq_or_lt with e | lt
    · exact (ha a).1 (hkx.symm.trans ((congrArg x e).trans he))
    · exact hn k i lt (by rw [he, hkx, (ha a).2])
  refine ⟨tr (roll x r) (-a), (roll_orb x r hr).trans (tr_orb _ _), ?_⟩
  intro j
  unfold tr
  by_cases hj : j.val + r < m+1
  · rw [roll_front _ _ _ hj]
    exact after _ (by dsimp; omega)
  · rw [roll_back _ _ hr _ (by omega)]
    exact before _ (by dsimp; omega)

theorem card_pair (i j : Fin (m+1)) : ({i, j} : Finset (Fin (m+1))).card ≤ 2 := by
  simpa only [Finset.card_singleton] using Finset.card_insert_le i {j}

/-- An ordinary word starting with zero contains either a bad ordered pair
    or the three letters 0, 2, 4. -/
theorem small_block (cover : ∀ x : W m, Binary x → Special x)
    {x : W m} (hx : Ordinary x) (hz : x 0 = 0) :
    ∃ u : Finset (Fin (m+1)), u.card ≤ 2 ∧ Block x (insert 0 u) := by
  by_cases hp : ∃ i j, i < j ∧ x j = x i + 3
  · obtain ⟨i, j, hij, he⟩ := hp
    refine ⟨{i, j}, card_pair i j, ?_⟩
    exact fun r t g => pair hij he r t (fun k hk => g k (Finset.mem_insert_of_mem hk))
  have hn : ∀ i j, i < j → x j ≠ x i + 3 := fun i j h e => hp ⟨i, j, h, e⟩
  have hn3 (i : Fin (m+1)) : x i ≠ 3 := by
    by_cases h : i = 0
    · rw [h, hz]
      decide
    · simpa [hz] using hn 0 i (Fin.pos_iff_ne_zero.mpr h)
  have outside (a : A) (hc : ∀ i, x i = a-1 ∨ x i = a ∨ x i = a+1) : False := by
    obtain ⟨y, ho, hb⟩ := interval_phase a hc hn
    exact hx ((cover y hb).orb ho.symm)
  by_cases h2 : ∃ i, x i = 2
  · obtain ⟨i, hi⟩ := h2
    by_cases h4 : ∃ j, x j = 4
    · obtain ⟨j, hj⟩ := h4
      exact ⟨{i, j}, card_pair i j, triple hz hi hj⟩
    exfalso
    apply outside 1
    intro j
    exact (show ∀ b : A, b ≠ 3 → b ≠ 4 → b = 1-1 ∨ b = 1 ∨ b = 1+1 by decide)
      _ (hn3 j) (fun e => h4 ⟨j, e⟩)
  · exfalso
    apply outside 0
    intro j
    exact (show ∀ b : A, b ≠ 3 → b ≠ 2 → b = 0-1 ∨ b = 0 ∨ b = 0+1 by decide)
      _ (hn3 j) (fun e => h2 ⟨j, e⟩)

/-- The first position is reserved with p. At most two other positions
    are needed for the obstruction, leaving room for an auxiliary pair. -/
theorem fresh (hm : 5 ≤ m) {u d : Finset (Fin (m+1))} (hu : u.card ≤ 2) (hd : d.card ≤ 2) :
    ∃ i j : Fin (m+1), i < j ∧ Disjoint u {i, j} ∧ Disjoint d {i, j} := by
  have hc : 1 < (u ∪ d)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_union_le u d
    omega
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hc
  simp only [Finset.mem_compl, Finset.mem_union, not_or] at hi hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, by simp [hi.1, hj.1], by simp [hi.2, hj.2]⟩
  · exact ⟨j, i, h, by simp [hi.1, hj.1], by simp [hi.2, hj.2]⟩

theorem keep {x y : W m} {u : Finset (Fin (m+1))} {i j : Fin (m+1)}
    (hd : Disjoint u {i, j}) (ha : Apart x y j) : ∀ k ∈ u, x k = y k := by
  intro k hk
  exact ha k (fun e => Finset.disjoint_left.mp hd hk (by simp [e]))

def Closed (S : W m → Prop) : Prop :=
  ∀ x y i, Ordinary x → Ordinary y → Apart x y i → S x → S y

variable {S : W m → Prop}

theorem Closed.edge (hj : Closed S) {x y : W m} {i : Fin (m+1)}
    (hx : Ordinary x) (hy : Ordinary y) (ha : Apart x y i) : S x ↔ S y :=
  ⟨hj x y i hx hy ha, hj y x i hy hx (fun j h => (ha j h).symm)⟩

/-- A single edit makes a bad pair. The old obstruction remains in place. -/
theorem Closed.add_pair (hj : Closed S) {x : W m} (hx : Ordinary x)
    {u : Finset (Fin (m+1))} (hu : Block x u) {i j : Fin (m+1)}
    (hij : i < j) (hd : Disjoint u {i, j}) :
    ∃ y, Ordinary y ∧ (S x ↔ S y) ∧ Apart x y j ∧ y j = y i + 3 := by
  let y := Function.update x j (x i + 3)
  have ha : Apart x y j := fun k hk => (Function.update_of_ne hk _ _).symm
  have he : y j = y i + 3 := by rw [← ha i hij.ne]; exact Function.update_self _ _ _
  have hy := two_blocks (hu.agree (keep hd ha)) (pair hij he) hd
  exact ⟨y, hy, hj.edge hx hy ha, ha, he⟩

/-- Translate the first letter to zero, construct an auxiliary pair away
    from the chosen positions and the obstruction, then set position `p` to 3. -/
theorem anchor (hm : 5 ≤ m) (cover : ∀ x : W m, Binary x → Special x)
    (ho : ∀ x y, Orb x y → S x → S y) (hj : Closed S)
    {p : Fin (m+1)} (hp : 0 < p) {x : W m} (hx : Ordinary x) :
    ∃ z, Ordinary z ∧ (S x ↔ S z) ∧ z 0 = 0 ∧ z p = 3 := by
  let a := tr x (-x 0)
  have o : Orb x a := tr_orb _ _
  have hxa : S x ↔ S a := ⟨ho _ _ o, ho _ _ o.symm⟩
  have ha := hx.orb o
  have h0 : a 0 = 0 := by simp [a, tr]
  obtain ⟨u, hs, hu⟩ := small_block cover ha h0
  obtain ⟨i, j, hij, huij, hdij⟩ := fresh hm hs (card_pair 0 p)
  have dis : Disjoint (insert 0 u) ({i,j} : Finset (Fin (m+1))) := by
    refine Finset.disjoint_left.mpr ?_
    intro l h g
    rcases Finset.mem_insert.mp h with rfl|v
    · exact Finset.disjoint_left.mp hdij (by simp) g
    exact Finset.disjoint_left.mp huij v g
  obtain ⟨y, hy, hay, ay, ey⟩ := hj.add_pair ha hu hij dis
  obtain ⟨z, hz, hyz, yz, ez⟩ := hj.add_pair hy (pair hij ey) hp hdij.symm
  have z0 : z 0 = 0 := by rw [← yz _ hp.ne, ← keep hdij ay 0 (by simp), h0]
  exact ⟨z, hz, hxa.trans (hay.trans hyz), z0, by rw [ez, z0, zero_add]⟩

/-- Interpolate one coordinate at a time, fixing two disjoint obstructions. -/
theorem Closed.interpolate (hj : Closed S) {x y : W m} {u v : Finset (Fin (m+1))}
    (hu : Block x u) (hv : Block x v) (hd : Disjoint u v)
    (eu : ∀ i ∈ u, x i = y i) (ev : ∀ i ∈ v, x i = y i) : S x ↔ S y := by
  let z : Finset (Fin (m+1)) → W m := fun s i => if i ∈ s then y i else x i
  have hz (s : Finset (Fin (m+1))) : Ordinary (z s) := by
    have he (i) (hi : x i = y i) : x i = z s i := by simp [z, hi]
    exact two_blocks (hu.agree fun i h => he i (eu i h)) (hv.agree fun i h => he i (ev i h)) hd
  have path (s : Finset (Fin (m+1))) : S x ↔ S (z s) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : z ∅ = x := by funext i; simp [z]
      rw [e]
    | @insert i s _ ih =>
      refine ih.trans (hj.edge (i := i) (hz s) (hz (insert i s)) ?_)
      intro j hji
      simp [z, hji]
  have e : z Finset.univ = y := by funext i; simp [z]
  rw [← e]
  exact path _

/-- Two ordinary words agreeing on a bad pair can be joined. Give each
    one a separate auxiliary pair, then use a word that retains both. -/
theorem Closed.join (hj : Closed S) (hm : 5 ≤ m) {d : Finset (Fin (m+1))}
    (hd : d.card ≤ 2) {x y : W m} (hx : Ordinary x) (hy : Ordinary y)
    (hu : Block x d) (he : ∀ i ∈ d, x i = y i) : S x ↔ S y := by
  obtain ⟨i, j, hij, -, hdij⟩ := fresh hm (u := ∅) (by simp) hd
  obtain ⟨k, l, hkl, hijkl, hdkl⟩ := fresh hm (card_pair i j) hd
  obtain ⟨a, -, sxa, xa, ea⟩ := hj.add_pair hx hu hij hdij
  obtain ⟨b, -, syb, yb, eb⟩ := hj.add_pair hy (hu.agree he) hkl hdkl
  let z : W m := fun c => if c ∈ ({k, l} : Finset (Fin (m+1))) then b c else a c
  have az {u : Finset (Fin (m+1))} (h : Disjoint u {k, l}) : ∀ c ∈ u, a c = z c := by
    intro c hc
    exact (if_neg (Finset.disjoint_left.mp h hc)).symm
  have da := keep hdij xa
  have db := keep hdkl yb
  have bz (c) (hc : c ∈ d) : b c = z c := by
    rw [← db c hc, ← he c hc, da c hc, az hdkl c hc]
  have saz := hj.interpolate (hu.agree da) (pair hij ea) hdij (az hdkl) (az hijkl)
  have sbz := hj.interpolate ((hu.agree he).agree db) (pair hkl eb) hdkl bz
    (fun _ hc => (if_pos hc).symm)
  exact (sxa.trans saz).trans (syb.trans sbz).symm

end OC

theorem ordinaryConnect {m : ℕ} (hm : 5 ≤ m)
    (cover : ∀ x : W m, Binary x → Special x)
    (S : W m → Prop) (ho : ∀ x y, Orb x y → S x → S y)
    (hj : ∀ x y i, Ordinary x → Ordinary y → Apart x y i → S x → S y)
    (seed : ∃ x, Ordinary x ∧ S x) : ∀ x, Ordinary x → S x := by
  obtain ⟨x, hx, sx⟩ := seed
  intro y hy
  let p : Fin (m+1) := ⟨1, by omega⟩
  have hp : 0 < p := by simp [p, Fin.lt_def]
  obtain ⟨a, ha, sxa, a0, ap⟩ := OC.anchor hm cover ho hj hp hx
  obtain ⟨b, hb, syb, b0, bp⟩ := OC.anchor hm cover ho hj hp hy
  have hu : OC.Block a {0, p} := OC.pair hp (by rw [a0, ap, zero_add])
  have he : ∀ i ∈ ({0, p} : Finset (Fin (m+1))), a i = b i := by simp [a0, ap, b0, bp]
  have sab := OC.Closed.join hj hm (OC.card_pair 0 p) ha hb hu he
  exact syb.mpr (sab.mp (sxa.mp sx))

end DBFive

namespace DBFive
open Table

variable {m : ℕ} {d : W m → A} {hm : 5 ≤ m}

/-- Everything forced by the links and the initial permutation from a fixed seed. -/
def Reach (hm : 5 ≤ m) (d : W m → A) (x : W m) : Prop :=
  ∀ P, Closes (initial hm) d P → P (seed m) → P x

theorem seed_reach (hm : 5 ≤ m) (d : W m → A) : Reach hm d (seed m) := fun _ _ h => h

theorem reach_closed (hm : 5 ≤ m) (d : W m → A) : Closes (initial hm) d (Reach hm d) :=
  ⟨fun _ h P hp z => hp.1 _ (h P hp z),fun _ _ l h P hp z => hp.2 _ _ l (h P hp z)⟩

theorem reach_mono {f : W m → A} (e : ∀ x, Reach hm d x → f x = d x) {x : W m}
    (h : Reach hm d x) : Reach hm f x := by
  have old := reach_closed hm d
  have new := reach_closed hm f
  refine (h (fun y => Reach hm d y ∧ Reach hm f y) ⟨?_,?_⟩
    ⟨seed_reach hm d,seed_reach hm f⟩).2
  · exact fun y g => ⟨old.1 y g.1,new.1 y g.2⟩
  · rintro y z l ⟨hy,gy⟩
    have hz := old.2 y z l hy
    exact ⟨hz,new.2 y z ⟨l.1,(e _ hy).trans l.2.1,(e _ hz).trans l.2.2⟩ gy⟩

theorem Reach.orb (s : Scheme d) {x y : W m} (o : Orb x y) (h : Reach hm d x) :
    Reach hm d y := by
  by_cases a : Special x
  · exact (reach_closed hm d).special (uniqueStars hm) (markersOK hm) s (seed_reach hm d) (a.orb o)
  exact (reach_closed hm d).ord a o h

-- A change outside the reached part cannot remove any of its links.
theorem extend_depth (s : Scheme d) {x y : W m} {i : Fin (m+1)}
    (a : Ordinary x) (b : Ordinary y) (g : Apart x y i) (h : Reach hm d x) (u : ¬Reach hm d y) :
    ∃ f, Scheme f ∧ (∀ z, Reach hm d z → Reach hm f z) ∧ Reach hm f y := by
  classical
  let t := d x + x i - y i
  let f := fun z => if Orb y z then t else d z
  have old (z) (hz : Reach hm d z) : f z = d z :=
    if_neg (fun o => u (hz.orb s (Orb.symm o)))
  have sf : Scheme f := by
    constructor
    · intro w j hw q c
      have hd : Special (atPhase w q c) := ⟨w,j,hw,phase_orb _ _ _⟩
      rw [old _ ((reach_closed hm d).special (uniqueStars hm) (markersOK hm) s
        (seed_reach _ _) hd),s.follows w j hw]
    · intro w hw z o
      have eq : Orb y z ↔ Orb y w := ⟨fun e => e.trans o.symm,fun e => e.trans o⟩
      simp only [f,eq,s.fixed w hw z o]
    · intro w r hw
      rw [old _ ((reach_closed hm d).marker (uniqueStars hm) (markersOK hm) s
        (seed_reach _ _) hw),s.given _ _ hw]
  have sub : ∀ z, Reach hm d z → Reach hm f z := fun _ z => reach_mono old z
  refine ⟨f,sf,sub,(reach_closed hm f).change sf.fixed a b g ?_ (sub _ h)⟩
  rw [old x h,show f y = t from if_pos (orfl y)]
  exact (change_weight g _).symm

theorem choose_all (hm : 5 ≤ m) : ∃ d : W m → A, Scheme d ∧ ∀ x, Reach hm d x := by
  classical
  let U := {X : Set (W m) | ∃ d : W m → A, Scheme d ∧ X = {x | Reach hm d x}}
  have ex : U.Nonempty := by
    obtain ⟨d,s⟩ := get_scheme (uniqueStars hm) (markersOK hm)
    exact ⟨_,d,s,rfl⟩
  obtain ⟨_,⟨d,s,rfl⟩,big⟩ := (Set.toFinite U).exists_maximal ex
  have join (x y : W m) (i : Fin (m+1)) (a : Ordinary x) (b : Ordinary y)
      (g : Apart x y i) (h : Reach hm d x) : Reach hm d y := by
    by_contra u
    obtain ⟨f,sf,sub,hit⟩ := extend_depth s a b g h u
    exact u (big (show {z | Reach hm f z} ∈ U from ⟨f,sf,rfl⟩) (fun z hz => sub z hz) hit)
  have all := ordinaryConnect hm (fun _ => binarySpecial hm) (Reach hm d)
    (fun _ _ => Reach.orb s) join ⟨seed m,(markersOK hm).1 _ _ (seed_mk hm),seed_reach _ _⟩
  refine ⟨d,s,?_⟩
  intro x
  by_cases a : Special x
  · exact (reach_closed hm d).special (uniqueStars hm) (markersOK hm) s (seed_reach _ _) a
  exact all _ a

theorem connected_of_reach (h : ∀ x, Reach hm d x) : Connected (initial hm) d := by
  rintro P hp ⟨x,hx⟩ y
  apply h y P hp
  by_contra n
  have co : Closes (initial hm) d (fun z => ¬P z) :=
    ⟨fun z nz p => nz ((hp.tick_iff z).mp p),fun z w l nz p => nz (hp.2 w z l.flip p)⟩
  exact h x _ co n hx

theorem large (hm : 5 ≤ m) : Sol (m+1) := by
  obtain ⟨d,s,h⟩ := choose_all hm
  exact solveFrom (init_works hm (uniqueStars hm) s.follows s.fixed)
    (safe_of (fun _ => binarySpecial hm) s.follows) (connected_of_reach h)

end DBFive

namespace DBFive.Small
open OMA.S_de_bruijn_minimum_discrepancy

variable {k : Nat}

def encode (u : Nat → Fin k) : Nat → Nat
  | 0 => 0
  | n + 1 => (u n).val + k * encode u n

theorem encode_lt (u : Nat → Fin k) (n : Nat) : encode u n < k ^ n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h := Nat.mul_le_mul_left k (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at h
    rw [encode, Nat.pow_succ, Nat.mul_comm (k ^ n)]
    have := (u n).isLt
    omega

theorem decode {u v : Nat → Fin k} {n : Nat} (h : encode u n = encode v n) :
    ∀ t < n, u t = v t := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    rw [encode, encode] at h
    have hu := (u n).isLt
    have hv := (v n).isLt
    have hk : 0 < k := by omega
    intro t ht
    by_cases e : t = n
    · subst t
      have q := congrArg (· % k) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
        Nat.mod_eq_of_lt hv] at q
      exact Fin.ext q
    · have q := congrArg (· / k) h
      rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hu,
        Nat.div_eq_of_lt hv, Nat.zero_add, Nat.zero_add] at q
      exact ih q t (by omega)

theorem enc_iff {u v : ℕ → Fin k} {n : ℕ} (h : ∀ t < n, u t = v t) : encode u n = encode v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [encode,encode,h n (by omega),ih (fun t ht => h t (by omega))]

-- Each tape stores fields from low to high bits.
structure Certificate where
  letters : ℕ
  inverse : ℕ
  levels : Cut → ℕ

variable (n : ℕ) (C : Certificate)

def get (t w i : ℕ) := (t >>> (w*i)) % 2^w
def word (i : ℕ) : A := ⟨get C.letters 3 (i % 5^n) % 5, Nat.mod_lt _ (by decide)⟩
def idx (i : ℕ) := get C.inverse ((7*n+2)/3) (encode (fun t => word n C (i+t)) n)
def height (r : Cut) (i : ℕ) : ℤ := get (C.levels r) 3 (i % 5^n)

def test (i : ℕ) : Bool :=
  decide (idx n C i = i) &&
  (List.finRange 10).all (fun r => decide
    (height n C r i ≤ (n:ℤ) ∧
     height n C r (i+1) = height n C r i + flag r (word n C i+1) - flag r (word n C i)))

def valid := (List.range (5^n)).all (test n C)

theorem row (h : valid n C = true) (i : ℕ) (hi : i < 5^n) : test n C i = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr hi)

theorem deBruijn (h : valid n C = true) : IsDeBruijn n 5 (word n C) := by
  have inv (i : ℕ) (hi : i < 5^n) : idx n C i = i :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (row n C h i hi)).1
  constructor
  · intro i
    simp only [word,Nat.add_mod_right]
  · intro i j hi hj eq
    have e : encode (fun t => word n C (i+t)) n = encode (fun t => word n C (j+t)) n :=
      enc_iff eq
    exact (inv i hi).symm.trans ((congrArg (get C.inverse ((7*n+2)/3)) e).trans (inv j hj))

theorem update (h : valid n C = true) (r : Cut) (i : ℕ) :
    height n C r i ≤ (n:ℤ) ∧
    height n C r (i+1) = height n C r i + flag r (word n C i+1) - flag r (word n C i) := by
  have ht := (Bool.and_eq_true_iff.mp
    (row n C h (i % 5^n) (Nat.mod_lt _ (by positivity)))).2
  have hs := of_decide_eq_true (List.all_eq_true.mp ht r (by simp))
  simpa only [height, word, Nat.mod_mod, Nat.mod_add_mod] using hs

theorem accept (h : valid n C = true) : Sol n :=
  ⟨word n C, deBruijn n C h, telescope _ (height n C)
    (fun r i => (update n C h r i).2)
    (fun r i => ⟨Int.natCast_nonneg _, (update n C h r i).1⟩)⟩

-- Split long checks so the kernel need not retain an entire verification
-- of 5^5 positions in a single reduction.
def run (s len : ℕ) :=
  (List.range len).all (fun i => test n C (s+i))

theorem combine (s a b : ℕ) (ha : run n C s a = true)
    (hb : run n C (s+a) b = true) : run n C s (a+b) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hl := List.mem_range.mp hi
  by_cases e : i < a
  · exact List.all_eq_true.mp ha i (List.mem_range.mpr e)
  · have h := List.all_eq_true.mp hb (i-a) (List.mem_range.mpr (show i-a < b by omega))
    rwa [show s+a+(i-a) = s+i by omega] at h

theorem fromRun (h : run n C 0 (5^n) = true) : Sol n := by
  apply accept n C
  simpa only [valid,run,zero_add] using h

end DBFive.Small

namespace DBFive.Small

def data3 : Certificate :=
  ⟨0x384a11b4d40498126448e305240b7110208536ca9034482139226018d228b80051964b1144a10c36118642d0419880,
   0x397518663c359dabf6738198e986831fad9cf3ddb251c5812b2ebd254bae4dbf2cf31e0a46b10588850296f8e2a9b04758f3e22619a616ee689b21778bba48877a9c5fa303a7249399104a9097ad21e50c1d9b775eb2fda4555bf550be49b1f2a0445aee18be5a701f296a02928,
   ![0x349269249149229249a2402492924494d349249220924a4db4400522492490536924926912402524db488001292253,
     0x522492490536924d249229245249344804925248929a69249244124949b68800129b4924934892012926da44a488,
     0x244124949b68800a44924920a6d249a49245248a49268900924a4912534d24926da4400094da49249a449009491292,
     0x24912534d24924882492936d10014892492414da49349248a4914924d12012490094936d220004a6d24924d2252449,
     0x14924d120124949224a69a4924910492526da20029124924829b4926924914924d224804a49b691000253692489492,
     0x10524492480534924da24004925244a4890492522000526db44000100025224920129b69124124924a28824924a249,
     0x100025224920a48924900a69249b44800924a48949120924a44000a4db6882492490094db489209249251449288,
     0x244000a4db68800020004a4492414912492014d249368900124949129224124925144124924804a6da449049251249,
     0x149129224124948800149b6d100004000948924829224924029a4926d120024904924928a2092492402536d2249449,
     0x24926d12002492922524482492910002936da2000080012912490524492480536d2248249249451049249201289253]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part3_0 : run 3 data3 0 125 = true := by decide +kernel

theorem order3 : Sol 3 :=
  fromRun 3 data3
    part3_0

def data4 : Certificate :=
  ⟨0x33228d90d288865c29004c8037224d92910089046e349a2510408a40db6624222591104c12209196e249064c64042330a80471b4126493100d090c6c346281368a24300c9220d969044c20312231a0d460a3018e26584023236c24542097108427194c83030a251920052385a6c188b5010e06994143210da4a120b1004cc6214d02840e28592d01242da6114a06422e089c45030b0d88912581028e02544c46a145b00430c4d380165468b0425246186514e408168850425b6a288105370c08885c60248b2cc1014980e480b6524e130005489b7024092987088c26a424841071c85060b91a69184a000,
   0x1b914ca06e90405e4d2500e15228090a10fd554d66d616536ee0a695d68f90554c18345917aa390e8768164e3b0b3124955b86c970f15d80f4442e069411566b43c7f72e2931481095466715e98d2d3e4a27bcac5f0cc100d35853822956750744d8b82e9f2885201826e689cd01d96618467f1ac77a5464d4b399666f23c3bc8817a0b474df321266997375e1d451f50ae161be0d8fdec359068acbc27c0d55184825e98e16d1ac199a99b574ab349d347da17ed928ecc77d02a7ad837a26974a3a60a230ec838903c53a491ddc7406063008413e25385b54c64f0f58f328b63b40b3fcb453d3d92a351285978d1a5a8960c478720278496f489025450d3906d81db363462975482a064304f22150a864d95dc500408f4a0af8993f3dd644489d7402f3889b6d99e7fc1306d3299a5f7014294056769a89c1b89303e9b1a4642043ad754407e2026232d602de20731dd528ee37a1c8562a032372a9a0319e7209c6401302d40a8d119099506c9474248e4f9cf676657664b80d5f87cdd8d92f025b1992024ba0112c669644c3ea45168375fde428c670565a30df046d6b1353b2b4993a5c45f4973ec0491a310c8cd16d9845879104920e1c91c8d40a1803f58b58a13795af4e41d5c0f422c1f291231a1887dd5740c1608d34755521d44896c2d438c44b17b4dcb97c4066ace521d1c5c86e2ee085b15c7e9f39a2229204e6d18e4f1e25a5214306118e182b8f6269fe97a6f68cea9854986ca971633235ce37008196445f8c2261c38c1971c4fc6b8f361c2211d2b0148656e477850b7f61a8c8db709ad085e0369df0ccce83c345e255144cf511941719953210298111f1170d4e72417959e2e4a47a2c1bd95a411085224e2794a3d340392c8f0501ca514f87b8891cc5f654455945d49513830d52786a6691e0a5d16054d2fce0324fe16030844e3630a73612758c9c049bf69db75d07d7721467de6461087621e6c200960360513a3a003454916281c079f64cc2c5e9aa5c5f999d6885cf59808c90e2f1c12a569c10820e50ca51ee2d902512c5ed111241a4be15cd76f9db41e57009896a5f8909598b0432f40156000,
   ![0x48d224949224a49124a6da29b6892492494dc69a48924924949c6d149248928924944a49b71c69248924a49125371b69229a44929249244a6dc69125248904924925272344024924a49129b8d244949129245224000129b68925249129244a25244924a4526d244929c8d224925224920948a4924da4402492400494536da4d24936e391b4924938d124929248a49b6d349124a4494934924938e46d36da49a4892494e369124905249124949b68804a49248825249369a49248900949244824a24805249249145249391a29249248920a6da24920929249369349b6d124a4dc8da24a4db44924900029c,
     0x24924a2492512926da29b68924924a6dc69a4892492494dc71a4922492924494dc6da48a69124a49249129b71a44949b68924920005392349125248929244925271b45249224a49129b8d224949224920948a4924da4402492400494536da4d24936e391b4924938d124929248a49b6d349124a4494934924938e46d125244a49148900004a6da24949244a49128949124929149b49124a72348924829248924a4db44025249244129249b4d249244804a49224125124029249248a29249b49a4db6892526e46d36da24920929249391a29249248920a6da49a4892494e369124929120924924a4e4688,
     0x224a49125371b69229b68924924a6da29a4892492494dc69a44929249244a6dc6912526da2492480014e48d244949224124924949c8d100925248924944a49b71c69248924a49129b8d224924a24a49b6d349124a4494934924938e46d125244a49148900004a6da24949244a49128949124929149b49124a7234892494892482522924936910092490012514db6934924db8e46d24924e344924a4922094924da6924922402524912092892014924924514924da4d26db44929372369b6d24d244924a71b48924829249248920a6da24920929249391a29248924a4db44025249245248924a4e368a492,
     0x249129b71a44949b68924924a6da29b6892492494dc69a48924920005392349125248904924925272344024949224a49124949c6d14924892892494dc6da48a69124a49249129b8d224924a49125128949124929149b49124a7234892494892482522924936910092490012514db6934924db8e46d24924e344924a4922926db4d24492912524d24924e391b44949129245224000129b68925249129248904944900a49249228a4926d26936da24949b91b4db6926922492538da4492414924492526da20129249220929249391a29249248920a6da2492094924da6924922402524894936e38d2491249,
     0x129b8d244949224124924a6da29b6892492494dc69a48924924949c8d100925248929244925271b45249224a2492512926dc71a4922492924494dc6912526da2492480014e48d224924a49129b71b6934924db8e46d24924e344924a4922926db4d24492912524d24924e391b44949129245224000129b68925249129244a25244924a4526d244929c8d224925224920948a4924da44024924004945249369349b6d124a4dc8da6db49349124929c6d224920a4922492936d100949249104a4926d349249120129248920a6da24920929249391a29249248904944900a49249228a6db4914d2249492492,
     0x26890012490092914924e34924400014936e46912400002937246d124928924029369249391b44a48924929a4db6d269b4912000000538db6db4512492890000094db6e344000124929a6db68944924800944a24004924944000004825369229244a49b8db6d244a6db68904924a25244a48924a49144124924149b69249a48a4926da48904a6db68824924a4892926d224804945249224a7248db4894da4912412924914512490012912524db68800004a4880012524482924890012924512522912492526e36936db6d100929248a6924da24920000a6db69b49248829b6db691049252200001052492,
     0x124900a4da4924e34924400014924e46912400002936e46d129224924a6936db49a6d24480000014e36db6d144924a44000020a49249a25124924024a4524dc91b44924a24929a6db68900124a25244a48924a49144124924149b69249a48a4926da48904a6db68824924a4892926d224804945249224a7248db4882492002512890012492510000012094da48a4912926e36db49129b6da2412480094892926db44000025244000929224149244800949228929148924929371b49b6db4da4924414db6db4894da24920000a6db6d100929248a6924da49124129249145124925120000129b6dc688,
     0x224929a4db6d269b4924400014924e34912400002936e46912000000538db6db45124929100000829249268944924a2400002536db8d100004924029369249391b44a48924929a6db6890012490092926d224804945249224a7248db4882492002512890012492510000012094da48a4912926e36db49129b6da2412492894912922492924510492490526da49269229249b69224129b6da20924929220004949120a49224004a49144948a44924949b8da4db6da6d249220a6db6da44a6d248920949248a28924800929248a6924da24920000a6db6d10094892926db44000025244948a49b923689249,
     0x129a6db6d144924a4400014924e34924400002936e469124000020a49249a2512492890000094db6e34400012490092914937246d12492892402936db49a6d24480000014e36db68900124929a4da48a4912926e36db49129b6da2412492894912922492924510492490526da49269229249b69224129b6da20924929224a49b48920125149248929c9236d220924800944a24004924944000004825248a24a45224924a4dc6d26db6d36924910536db6d225369244904a49245144924004a4494936da20000129220000a6db6d100929248a6924da24920004949120a49224004a6d2492723689491249,
     0x36db68944924a2400014924e34924400002936e46912400002536db8d100004924024a4524dc91b44924a24900a4da4924e46d129224924a6936db45124929100000829249268900124929a6db6d269229249b69224129b6da20924929224a49b48920125149248929c9236d220924800944a24004924944000004825369229244a49b8db6d244a6db68904924a25244a48924a49144124924149b6936db69b49248829b6db69129b49224825249228a24920025224a49b6d100000949100024a48905249120025248a6924da24920000a6db6d100929248a24a45224924a4dc6d24934da48900000029c]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part4_0 : run 4 data4 0 78 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part4_78 : run 4 data4 78 78 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part4_156 : run 4 data4 156 78 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part4_234 : run 4 data4 234 78 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part4_312 : run 4 data4 312 78 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part4_390 : run 4 data4 390 78 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part4_468 : run 4 data4 468 78 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part4_546 : run 4 data4 546 79 = true := by decide +kernel

theorem order4 : Sol 4 :=
  fromRun 4 data4
    (combine 4 data4 0 312 313
      (combine 4 data4 0 156 156
        (combine 4 data4 0 78 78
          part4_0
          part4_78)
        (combine 4 data4 156 78 78
          part4_156
          part4_234))
      (combine 4 data4 312 156 157
        (combine 4 data4 312 78 78
          part4_312
          part4_390)
        (combine 4 data4 468 78 79
          part4_468
          part4_546)))

def data5 : Certificate :=
  ⟨0x352425b6e449024a0023246dc6920c92420017249116d80924d926000c9086da49a24c40010c9026db6424a42494800e481b62248928801992461b70a4921092d80013244db8928c92002248836da89260924c6004a49006d949324b40092431b61241124b20052451b6c349424c20008490b6cb4928892c01049196dc09228921800a9238db4124e124100452405b69b48c4482408848e46d06914890c81009198da6922092e00239214db45250124400272469b64a48024c8006e48934c94d00419010dc71271928a00a32081b8224db05246125300312411b66249168900810891b8da8d225121102412311b49a45c2426402448846e46906894880c89008d98d26d131100a12031b81a4e225322142306050385b4c445268120c00872389b8ca4502518040e411369949904a10031c81a6e23132194122642030244a365b48044c2406c48a46c969048184c0c07148996ca11031981a0e22a320b4104618430c451465968408c70869848a8482c08148e17130994ca05030181c0e27132a140b64048484c6c06948896cc0907098980ca9102c18d40d171109804a9002dc8126e129302152305b4424442446046a468b6a028b8084e08538c14d205130101c12271b29a8122cc2106218a10cb11051985a0c231460969808a9082d88128e12d401172109b10a4d82528012e40137214a30cb4504418440c47146996a108b0885088588c28d42d16210931095180629032dc41265168100c10871b89a8ca2502118240e311349964a08030c8186e289331941a06230321c42264b28040c8606c38944cc2506c10943216180a250b2d84028612c361452164b08250425c6026a428b60c4a064b8804cc8506016a408b70851885a4c22542016240a370b51845a4422442046246a368b51045930a0183228032e44d06514810cc10071989a6ca3102098220e39104d965208130c01872289b30a41826281b2c28142e16130a148b04850085c8c26d42a160b4a044b04050485c6c269428970809890a8d82c24142616030a450b65c4826482888208e08d34d14d104110111c71a71a28a20a02032381b4e245326040386444364448364c48064c8806cc8908c96d00919090d811291931a01a32260b29842284b2c04148616c309450c65868228c2086208a38cb4d05118590c205430161c0a270b2a04cb05050185c0c271429970a09820a8202e38134e146304350445a6622832084208638c34d44516418840cc7106990a210b3184198620c33144196620835094580429042dc6126a188b0c84508418c40d471171909a11131901a12229c20a6202a380b4d84528412c401472169c0ca71029980a0e03138114dc05270129c00a72029b20a4202638034e44636434844896600839094d80529012dc01272189b0ca51025920202432361b4a246324340446464368148c04870089c8ca6d08514c18540c111411971a09a2ca2102218230e35134634432424042646036a448b6488808cc8d06d18910d111111911a11a25a30221c2226232a340b4404448446c469468c28860b8a040b8604c38534c145404170409c70a8986ca8882c84108618c30d451165910209c30a6182a280b2e04238624c325440166408370c69868a8902c92a0000,
   0xbfebffb4eb9cb38a71a3fa58c00bb3abcc30b4fad5b20bceb9dc18b80be6aee9f4b06b6bb39aa0522241907a729a0c287097dfa4016f1f01bd209a594cf554729710c019205091d6939bb48cc8b35f56b2abd7b41145dc5b8c313da81bbc01cab507cd8027427e6ad685b47c3b32aeb211a1418619667bcf1033f75c3020b9e1883cd3e6a15c1911c3ff8f0a47b8143155d637a2ebe79c17854af680aef5788cf4965989f5aa326d827975b079da98e0bf9a7b6ca8a8e81a49c4b3aad393785942faa1446a2607e32f52338b28673525b2423032ea8721f79084616ee033448a739d769359296f9a1c14c29b7bae8b969339017d921c70a2a86ac5b21c47e0a0f66101aa28a4178283a36622317044242932923c1f1a22969ac92161be79b23626821020a08034a04c7a1a5a4ac8564e93504d014e4743420395552827f29b47a772a5e45cb49ea797113310a709f086c0267d83d95384092113562f09736c50a52589d80e2291d76966480d817693a53e8b641b788bb5b1e50747a55b8cd6ec65f3480a58b488005a3a603f5f67692c87504f76b338d8823bf154abe5751326cc7f87b59d3b634c87ad11568f2fc2a177b5dd58e6e556e7305b928805c2ba31ec328e562c60e5d13db0b41994a44bd81cb77b14afba66bc17051b224f7171cb7373a85ea61cb5149307b4c515c7ce0cd07383536180389900f86708c7436ba0285a00057e725d041374337ad75953694ec95685c6cf5f84e14ef47d75e3824883563b45ae2e16da4d62af2446116034b2b22b361bb3b16351a203101804a09d4193a429f61a3726010632d188b51066830576b06513bbd0a8753b75b8a31049879ed5028143f862831565a22f5c42da2c17741dd0212ec2ca2d3544b9f1ed8fe37f64e1890b00fb12d0de3ce195ab0a0117c3e7325532398927a1687475288d683c1a82480b4858bc11d3d640842156640027697e8f178e8d8b10bedbd8b58a481f94f951252bb829722263538434329595d415f7fb55e8a66518bf84663828f2f36f7940a2f90a6b566a69cbe89f291e2aca139c245fa0d79f08478615231c5e83354b013954268152969a46338f307465af09be67a5ab28c5790b8bad72273b8d00d194c6be2614976d37626c52485996f088476d3919f69a46452de2f0aa40e616727a87826e3f31e4b8e1fd82895d8aa29390e9760353c1067309b080bc0d56d76f49db0ea41096105298f0ee0f27c04670c07bc10b580a609a844a15613d44eb6d98b1734d3924a8b7b83de7d185f8e910718c1204351a557ca8e9c5aa79dea75af2b3bac0bd2b9ba57ad4c17aeda9f99f16e4ce9388cb7b33d97cc85a1a010218711b4309c0577aa29d9a89ad244538a3024479d6c139322a7a27781441a2179a07f4ab14d2815e333067c13452469553db1d6eb87f74f38c5749d268e58d2878e40b3b767047364920cc8986b925c5946ce75d5ad243b350173a3062304a869866592d92eb1ec12c1943248738233d5275b571f89717fa8a528e9099f145e1511384629bd0b70d06d26ef9a30e53f295c0340bb0e90ed7bb44998a7b710657ba74c16a9e8ca19f9d8ad19d57804aa694b1c5738e3491593b34a851eb8229709f09bc9a20ba989c15ad0b1bb339efb1abc7bc8c2ab65b7ca53a08a6cbc9b02ae9bf9c2bab7bafb97b66be1b49b7d9345041b891ba54ab4536255902a09982bf171d7daa6d16a21d1d1204bca4ca51d72470bb039504773ae2a9aea8e08ae6096adbfa7af10f5d75b3c2c3ee816b891c5ab87c882f73d7e1bb042c4f4632a10b9819c0765fb662b670fe40b62201bbe21834133e1a29b4a1173fa8d2a42b7e5528b13cb78393569183885483b50513062a0793671b95398fc80922491c6786430d3171a554436e901545ca83ab591994e42a53745aa3a09232a23d3863177492569032fe2e586d1f2a3ca2365c02ea0a9839b96755a696ab5fbddbf2b44aca71e9159477d42177db2a36a76c01bfa6e09434504779c16b77d84e3c523726945642416221e1d2a369649fc21120579623126320bbcb32c35e09a0814cb4a78514e434b51e14946f33d04d72527d7ed9af7a270c5df5c6499a5bb0423f5f36174ad8575903644e79514786ca60c4c34ea3af75937d4833512aa5a92dc6d54d1aeb38887d3a114f8e1b0051b4754f28af6e767334335c60a87b0553ba03a6ae7002c3764556bfb28305729c3197b05701466c77f31109b59e74dc7765d86a32f72b57a85b45895696e072bc2d7323bc5fe5e53ef8c76405f05cc8170e11df49f4b8b8ab40af6b28a7a1c674b1ad24a712ab925803c36f3327c948e3c84c00a87fe0c800a8300a073e89406e8620877e25bb02359bc03bb19056b066567e42d96d23a34e83e4f57f65cf15a9546338a164c8ba841a1128a2ee6f2922b9930070206013619db181b63ac63007701302c04509861539f29a5fc36d66305e2cc88650bb682e72c52ce5260ffa9b54f75689e40c99bc0e4fd80f5bf65531062322a01c2d52bc76f1d8be386f7668886971841e88f937a6494141280f60ab0d93e2190a92add177a2a32054639393bb4b1f455850d53f11881f8064808b73fb3d140356141c8ec2719928d3789a439f8bb6ba1c34bfda3eb1fb7fb6a521c271ef5535088b211381a80147b4173f63cc3fe55c7848ce26c9a68e7936a252852e96ed692b7a9006ab6608394289682353498554737f15ca0a683c62e89c6478b550665e0592c7881131b622fb56d05b62b198afa1b13a707a07200e0270403685f73812e06101ba03029e2d076a53a9ec3142c02c98fd0faaaf53175180a40797dbd74f82255d36502f26b491da0c31b52838e679bac94b7618836442791e38a93c00d440f0f110a1551723dd18baa6abfa5699e7b2101576444c1244014c1336ea9d10b20cb6cd01698512b3d47f945d0b60e40e87b6a9d9d4572a849bbacfb64a6bab6be091aab39811694c994f8df7ae3ed7c742b19b0fd18211655169012f53867745ba824593852fda3b9b8bdc9462a209377c455a3579532b4a614827c5de23e58f6c97585a8387aff6e687a6ff31856f9e66a25887318c60e0b3f74a2574bf0c78935ba90496c7f58a02892ffb1701239e05d2e6a9a99a6542bb86e1e70f518f31f1f381e3d0270c33a3dc261123f58e6a24b7942747262d65db6119700d60f02f9eb0f94065d2a0bbab1e240e3dc99dc119d09840b59babdfab28de19a676a819b77944a55a7afe5878c54be96bb16a991e681dc25b78b609eabaac10bdea80afdb159e9afcb90b91bf3b92b45a67a4ea03ae4b2facbbc2bf4706b934de4ff71f92fb469165181b3948a68a9654a2507d5a4f996bba718218a0417e1ff1cc7dcae57788117382a4b3086a48b3a96a8acc8c28f45eb6c1bc37c312361d1c0bf53e982ab52a6f7075da5c149407cb943273400953464c64a28334df0485000ae56415d79d72016595f7cf16c93068c6570ce77eb475348ac0748369176a584c84f36251914463e3c62381b454d8f780426a89a2f931294943ea694576fd010425a97ae292d86816354b43ca1c08d21f25139a2957441d37d62b76256bba1ea50a376700299659979cd6895a19fd006ba6bbbc202127199299107e82062197aa22c25e797a0508f35904223217f79184937526420043846a33820c1cda18978ad8bcc7dd5b601e59632dae622103736a0a37794bb35f4ed09b8120dc41f95708273987605085d4cc2a558b2d76d04a8b312536075f985286b5a43c34e24e54f06de5ee48c34c3aa75437847e51f6a956b2be75f14aacd38389139c4708c3b2d51648933e8f56fb66e35704e5ec88f0693b57265af6e27716c227ebc42e206b2977ee7c45841416db9b01249c9c084d77a361e68530b2b070d1c172d1da2455e0bf67463b76125c73ea8db63b60449a82b0c31a84b3a5cb53c1cb23b0ab37a70c2fbe5b052407081bc7281d55f45dbbbf7413b26185c23e58ef6364ae4958260be1a385807d734871032591b957d85b1019365328ac826704b4e83419b349d09e95209680d0d741a4793473a57683be6cb4c72a06e42b960d4a3b1324e61b4c483486659f3734eb4e04876d96023b004960088a06475a5016277732d237e0afa0039788c4845658d7b0f51135215e8be6f66692ab79e5e76993065aa7216bd6c476c2dd166b8d2920666d69607bf57f13c4d27d011f9ddbd1aec16d3d8186a88389931a2028053c87e68db7589775c3a26581932748a41500cf3f10ec1058c977f8e21ea9889eebc6a52b01b48503535bf020351c4768ad10e81582e4f307540a4123f98b08376298fb6426e8918a393162e465b674b439146a634484d42396323035d85046e9ae5c55f236360b37c2db87c51a6720542c20561457752f65683bb63f1deb271ac03b3c700906d0226af2395ce64b2ed7011b502b2992cb2c454ec0d30f2d47658f8127a91545557805402991ba0bfc1ee81941626b2848ff9677f089b0582faaf907138029d313aae97c64f31a94a2780f018a7b143f0b112a0e3571a6a9807c60fc12e458bdb4541476c86fe9e50df0c67f40119990f43cf1114261960f81e19cfab19b6586a98ba9a7f9e8a02ae34dd92ea9599517d7778698f37c23e85d93264a10ad16468b5336a414354c2f843dae143b3992b6a1d9ccba59287a908e790469a175b52204ba0db87558a2525a36dd75356a39bb2c6fa88e6e12965839c868472c7458da0c2c1bc2e1d4bbe3e48257337d7ac79b280c3bd2b8b128654865ff6269ff8d68bd5e66bcb8c7be11e3d7a1fb741923f08c8a51bef10d409641a38b4242246d5f16715671ab0085cd02ac0c126401818966af8aad2770e297fbda9e49981e09ceba8a948f24a068aae09cb78f4b95a2b2b5828d9bbdac6b119feb8bb73beeb41007c0baf7bd9ba7adfb2abbcc0ab29b59b5aa62b5bc21a7ba491c7213a631791fa74c71ab5c4d94fa1ae943c2292a51324b911a7caaa52c7137e9a4a9aab83aba2071c8a2c97325921a2147a522703d7aba6408a35437022d17a78c84433325f1fb44c4337ca79874d32295a48fa0671b5d56203c9090b5d16033b4c135a4da4b67fc1580434fb0a955f7ff2331af52f8a70c91809446a065200b792c235488c083184a92b6878470a137651413f63973f26524c3952908952019122f430d06f452a7d4396f886346baabac494108833952d450a307e320d71493d90b6b61ce7ea2b25bc024a32a4ba1966b59c9ab9799e169dbe9ad9c04b6fb84b4dbb2abbbcd9f39067de20870f91f6b15b71c97e52ad66601fa14a46a2d67f59797498d9c342e32e25a1f646096eae721b1c3a0e22223b21520f7a034f0387a6a7808583f36b22817578755a0a403e4f61537f77ac77a72f31d5d04bca657165e915b36008b0043369554ee3554d54b163409c37150f13a8a281322e1dc54364d0dd17b9266828bb42078dbec52a84295884593f69ba1208333454146428b73a2602473902ef8771fc90d3086f3051466a5f44d92385e434a8daf1b9a4cd7cb11a9bf3012a67995e267b74e58c7036b85ac0612d8323b5628d1376d195b7ba57a19e4a94908210b9b32b19a07bf8bae1b725471c1d07233ad6085d6b8873c6315fa6213e08d13ca8530788080d201494d09174886c02d5a5b5e7d36bf0463c41619fb2620994e333c7ec4986164e64c24826d43a04f135b3b976329b6c64db2b46df5fd5ef4b7af524936e48d7fd86159a66434d1598b96f105f3ab0446148852cd7554fc5be76e8873790aaadc39250c47f5608eb9f7b695208003fd9a52e86aa2345c96462c656c1b00262df2cf2bf530bd62f15277608a8109aa510014b0ca3d30e7a9cace1683ec181550384945a3427b7578796a1b3e89289f39d65318e26f3f447100c40540d99c8dd7938c41e5c24c0fb8fa4db2e4fe517549bb91fe81048a8c11228295c033f83256395e6568ab84b63d8f63116fc92ca1b29462466f688c1f90f22b35884843797701d0360a241e04f2d66063c25ed3772bd89051566d06877006a140c0730a1d93b663a1a7b09be47277408ee0bd8705b026649c0d67676e324d59e6d8889772396b0e6f56986c329157e9dc18527f8962730eb1e9bc520282d4118fa2e39139629ad37b0532f5b2606c64a29830ea909904157ef07097b0ef1297c54530c50f30f7585a7e9947c10ac14243aba44680da6dc6f99c70c13e39b18648d57bd19110c46c1aa125aac9e3a939ca581ac5b72adec09a611784d8942aa99a9a2b7a408978b44b32161f33a4b515752e69f54768613e39430c451ac344f93c2b1a319e0b6eb4c70e7e4a4598c1f51c220ea7717455972e7150034d450e1db925beb93e54024690ca5ea8c1195e16b7b557b9820bf71cfb873df8077477d29fa7eb4813b82b3af48608b86135bdadb8ea3fc5c8025bd51083d23eba33b3d18d4048dca4cbb812156263ca1ac1e43641d60566cc061a68ed49b59db0d57d27282c9acb25a8f97a0c4993ba39c68d41a99e2b71aa878a4b469eac29dfa44a76002beaa5db54b869f9af3adabd4b3cbb7c1dc05b0cb24ba2b70ac1001b85bd3b0b000,
   ![0x5b1a4924880012494e48d124800024925272db1a20000149249248a72344a49249249129cb2345249249b6d124925391a2924d249249396d8d129244924944924a72db1a49224900005371a25249224929249129c91a20a4924924924e58d12000492924924e5b1a44925249124805392c6924924922492538e344924824924929396d8d224929248925272c8d149249249124a49c6e34880012492494938e58db4924924db6d39646892492492092514e48d12492492536da29c91a24924924a6e469b9236924492494db68a2922892494924892494e4b1a6924892492494dcb258db49224924929271a6894492492480092536e349a48800124924a6dc69c6db4924924494db8d369229248924928928948a4522492512492524da725b1b49224924a49229a6d144924924949269c8da29248920004929248805271a4892492536da49c92c6d124924a49b49149c8da24924944a4490494892400492936d22526e369124925149120124a49224a49c72348920024924949369b4da6d24492400492536e34912536da24924824a44900149220125224824920024a6db4536da2924892494d244024925249a49a4e36d124924124904a48a2490092494924527238d244924904924804a4d224024944a44900025244804924a6db44a4934db48924829244024944924a49229b6d14db68924024924a49b49a6e369124924024949369349349b49124928949269244a6d22092480492492527238dc8db49224924a4db4d148944924924949c8da2936d224920004948920929128924925372348a49b4912480012526da44004a6d244924a4e46d249b72368924949b69a49129b6d124929124124900a49100129b6d149244a44a24925249129b71a6d244920124925249a4e371a4892492012492002936890524880012492526da69c8db49249244a4db4d26d220124924949b6914dc8d224920004a48904925229124004948924949369c6da25249124004924124949c8e34912524912492014934490012524da48929b91a44924800924a4934d348a24924924949b8e4b2369244924929271c8d229248924924129b4880092512524912536da2536da24a24924a6db4494938db44920029244004924a4d22492537234892526da44800125249129371c6d224924a4490002526da4524da6d244924124949369b49149b69124920024a4db4d36d229248924025245124924000929371c6d225249124925225149120124948944920129224025244804924025244924a6e469a49129248900024a49349b49a6da44920024944920029268924804928a48904924a49225249a72368924824920124904948a4490492482492092482924412492924d36d229b6d124000925124924149b44924a6db4524914db68900024920124929b96368929248924000929a48800925249149369c6da24924a24925224825269144920024924929371b4d26d24492400092524e36d129b6d124924a2534910012490002494494494494492492092912892892400492536e349a49a49124800129224129224125224925249149b69a6da44900124900124a4dc6d22526da4492494526da4492936d229248a4d22400092480524882524480012490012492414e5,
     0x2924924914e468949249249225396468a4924936da24924a72345249a49249272db1a2524892492892494e5b6349244920000a6e344a49244925249225392344149249249249cb1a69248924924920a72db1a4924880012494e48d12494924492014e4b1a4924924892494e4b1a24000925249249cb6348924a49224949cb2345249249244924a71c6892490492492524e39636d249249124a49c6e348800124924945392344924a4924db6d396468924924929b6d14e48d12492492536da28a48a24924924a6e469b92369244924904929396d8d224900004924a49c69a2512492492494dcb258db49224924929271b71a71b6d24924912536e349a48800124924a6dc69b4914924492494db8dc8db4da48929248929248a69b4512492492524da725b1b49224924a4934e46d1492449249492693692724b1b44924929248805271a4892492536da48a4e46d124924a49b49149369224949269b69129371b4892492936d225249a4912524e391a44924a49224a49b4da6d369224924949369b71a48929b6d12492536e46da49c92349b6da6d36db4936dc6da29b6d149244924a6db44a4922924d24d271b68924925249149b69a49129248a49229391c69224924949244949b8da44a49349b49124a4db4894924536da25249a6da44924a6db44a4934922524914db68a6db44924a4922524da4d371b48924924a49349b49a49a4da4892494936934922536da2924894924492936d34522512492492527238dc8db49224924a4e46d149b6912492494936922926d269244929b91a4524da4892492527236d34926dc8da2492526da44004a6d244924a4e46d24894db68924949b69b6da4e491a49b72368a49225249a4912924894db8d36922492524912924d271b8d244924925249129392d8da6db6894924912936d349b4880012492526da69c8db49249124a4db48a6e469124924949b6914db6926d244949369224a49b4e36d129248924949369b6da4e471a48929248924949c92c6da49b6da6d24494dc8d22492524db6d24e392c8da49124924a4934d348a24924924949b8e46914924492492927236892924d24d248929b6d129b6d12524912536da24a49c6da24924a6db4494924526da44929b91a4492936d22492524da48949b8e369124925249124a4dc6d22926d36922492526da49b4da48a4db4892494936e46da69b69149244924a4db4d24892924db91b8e369129248924929371c91b49b6da4934922526da44a4db48949244a4db4892537234d248949244924a49b49a4da4d36d224924a49349224a6dc69224949269b6914924524912924d391b44924a49225249149369b49149244a49229248a6db45249149269b6914db6892492924d24892537234892536da29248a6db44924a4922524914dcb1b44949244924929271b6892924d248a49b4e36d12492524912936d37246d349224a49224949b8da6936922492492924d271b6894db6892492524e36d125249124a4934934934934922494db91b8db8db6926db69b71a4d24d24892492526e369b6da4524da48929248a4db4d36d224925249125249a6e36912936d224924a4dc6d224949b6914924526da4492924894db68a4db48925249125249149cb6c688,
     0x26db4492494e468a4934924924e5b6344a49124925124929cb6c6924892400014dc68949248924a49244a7246882924924924939634d24912492492414e5b6349249100024929c91a24900004924a4e5b634400002924924914e468949249224925392c68900024949249272d8d224929248924029c96349249249124929c71a24924124924949cb6c69124949244929271b8d22000492492524e39636d249249124a4e591a24924924824945392344924a4924db68a72468924924929b91a6e48da4912492536da28a48a24924924a6db69cb2345249249249244a72c9636d248924924a49c69a2512492492494dcb2469369220004924929b71a71b6d24924912536e349a48a49224924a6dc69b49149244949244949269c96c6d248924929248a69b4512492492524da72368a49224924a49349b49149c6922492494db692724b1b4492492924880527236892492524da48a49b49124a4934db48949b8da44924949b6912924d248929271c8d22492524912524da6d369b49124924a49b4da6d24494db68924929b71a48929b6d129248a49b49125249a49a4db68a4922492536da29b6da6db6926938db4492492924d24db4d248949245249149c8e349124924a4922936e591b49b6da4da4892526da44a49349b6d12924d36d22492536da25249a49129248a6db4536da2492524914db6d269b8da4492492524da4da4d24d26d244924a49b49a49129b6d149244a49224949c8e37236d24892492936d345225124924925272368a4db48924924a4e46da6dc8dc6db4926dc8d22926d244924929b91b45249129b49124929391b4926dc8da2492526da44004a6db44924a4db4d24894db6892926d24524912924d248949244a6dc69b4912492924894926938dc6922492492924d26e4b2348a49224a49224949b69a7236d24924912936d349b4880012492526da45372348924924a4db48a6db44a49224a49b4912524da71b68949244924a49b4da4894db8d244949244924a4e471a48929248a49224a6e46912492926d24494dc8d22892492492526e392c8da49124924a4934d348a4922492494938e46926db6926924494db6894db68929248929b6d12524e36d12492536da24a4934936d22926dc8d224949b69124929b91b6924dc71b48924929248949b92c8da49369b4912492936d22926d24526da44924a49b4da48a4db48a4922492526da6924494926936934db48949244924949b8e36912924892524da4dc91b4926da44a4922526da44a4db91a69244a49224925372371b6d269b69124925249a4912936e349124a4934db48a49229248949269c8da24925249129248a49b4da48a49225249a6db69c9234db6d36db4db48a6db4492494926924494db9636924db6d14924536da2492536da4db6d392d8da24a4922492494dcb246926db8db6924da71b68924929248a49b69a6da45249125249124a4dc6d349b49124924949b8db8db44a6db44924929271b68929248925249a4e36e36e36da4936dc69349349224a4922926d269269244924929b71b4d24892926d24494924526da69b69124929248a4db6d371b48949b6912492526e369124a4db48a4922936d224949244a6db4526da4492924892924d372d91a292492,
     0x224925396d8d249124800029b8d12924912494924894e48d105249249249272c69a49224924924829cb6c69249220004925392344920000924949cb6c68800005249249229c8d129249249244a72c8d14924926db4492494e468a49349249249cb6348924a49224900a7258d249249244924a7258d120004924925272db1a44925249124a4e591a2924924922492538e58db49249244929271b8d22000492492524e38d12492924936db4e591a2492492482494539234492492494db68a29228924924929b91a6e48da4912492536da29c91a24924124a49249cb6c68944924924925372c9636d248924924a49c69a2524914924924494db8d269220004924929b71a71b6d24912492536e34da48a49224a49224a49c7246d144924924949369c96c6d248924929248a69b45249124925249a7236d36e46d124924a49220149c6922492494db692724b1b4492492926d24527236d249b6e37236936dc6d224924a4db48949b8db6926db8e46912492924892926d369b4da4892492524da6d369224a6db4492494db8d24494db6894924524da4892924d24d26d245249124929b6d14db68a49224a49c6da2492494926926938db6936db4db6d372471a48924925249149c8e36d12924894924492936d225249a4da48949269b69124929b6d12924d24894924536da29b6d124929248a6db44a4dc6d22492492926d269b8db6936922492524da4d24d26db68a49225249124a4e46d148944924924949c8e37236d24892492936d34526da44924925272368a49b49a49124a49b4914936922492494dc8d22924894db68924949b69100129b49124929391b4926dc8da2492526da69244a6db44949369229248949269244a6db49b6e34da48924949244a6dc6e46e34912492494926938dc6d225249125249124a4db4d26d220004924949b69a7236d24924912936d229b91a4492492526da4536da2524912537236d24db91c8db44a4922492524da71b6926dc69224a4922492527238d244949245249129b72348924949369224a6e46914924492492924d34d22892492492526e392c8da49124924a49c72348a49224a49224a6db44a6db4494924494db68929271b68924929b6d125249a49a49149369b49124a4db4892494dc8d224949b8da44924949244a4dc71b4892524da48924949b6914936922936d22492524da6d24526da4524912492936d34db4936dc6db49a6da44a49224924a4dc71b4894924492926d269b69124a49b49b6da4dc91b49b92369349225249124929b91a69244a4db4892492924d26d26e48e36d249b6e36da45249149244a4934e46d124929248949269b72391b69b6da4db6d36d229b6d14924524914924536da24924a4934db4939258db44949244a49229b6d124929b6d149245372348925249124924a6e58da24a4934922494938db4492494924524da71b6d22924892924892526e369a4da48924924a4dc6d34934936da2492494938db44a6db6924db71b9648d24d248925249a49a49a4912524914936934934922492494db8d269244949369224a4922936d34db4892494924526da4527236924db48924929371b48949b6da45249149b69124a4db4936da2936d224949244a6db8e4b23689292449249,
     0x129c91a20a4924924924e58d349244924924905396d8d249244000924a72468924000124929396d8d100000a49249245391a2524924924894e591a2924924db68924929c8d149269249249cb6c68949224924a24925396d8d249124800029c96349249249124929c96344800124a49249396c69124949244929396468a4924924892494e38d124920924924a4e5b634880012492494938e58db49249244929271b8d22492492092514e48d12492924936db4e591a24924924a6db4539236924492494db68a29228924924929b91a6e48d124925249124805371a25249224924929271a68944924924925372c9636d248a49224924a6dc69c6db4924924494db8d269220004924929b71a6d245249125249a49b72391a44a49224924a49229a6d144924924949369c96c6d24892492924d391b4524da4892492536da49c92c6d124924a49220149c69224924949369229391b4492924d26d245249a4912492526da44a4dc6d224a4934db4892494924494938e47236d24492492926d369b4da49b6da24924a6dc69224a6db44a4922926d24494db6926936922924892494db68a6db4524912524e36d124924a49349349c6da2524914924526da69244924929248a4e471a48949244a4922526e48da4db71b91b6924dc6db4892494db68949269b6936db4e491a4db6892494924536da29b6e36912492494936934dc6d22524912492926d26926936922524912924d249b96c8d36db49224924a4db4d148944924924949c8e37236d224924929391b4526da4d24892524da48a49b49124924a6e46914936936db44924a4e46d249b72368924949b69100129b4912492936d34922536da24a49b49149244a6db4922536da2924d26d244924a4922536e34da4d248924924a49349c6e349129248929248929b92369c8db49249244a4db4d26d220004924949b69a7248d22492492936d229b91a4db6d249b91a44949369b4912524912492926d38db44a49b49125249124929391c69224a4922924894db8d244924a49b49125372348a49224924949b8e4b236924492492924d34d22892492492524e391a45249125249149c9234936da24a49224a6db44a6db8db4492494db68929271b71b6d24e46da4892526da44924a6e469124a4dc6d224924a4922526e38da4492926d244924a4db48a49b4da49b6912492926d36922936d229248924949b69a6da45249a4912936d22524912492526e38da44a4922494936934db4892524da4d248949b6912936d22524912924892494dc8d34922526da4492494926936934db4d24892924d248929b6d36db49b6e392368924949244a4934e46d36922924894924524da6db68a49229248a49229b6d124925249a6da4536e349124a4922524914db6892494db68a49229b91a44929248924925372c6d125249a49124a49c6da24924a4922926d38db4494924494936924dc96471b6d24492492526e369a4da49a49124924a49c6da2536da2494926938db4494924492924d24d24d248929248a49b49a49a49124924a6dc6934934936db49149b6da6e48da6da44924a4922936d34db91b44949244924949b8da44a4db48929248a4db4892526da45249a6e48da4936db49c9234dc6d2249492449252492,
     0x368829248800029b6db8d124800000a724925b1a20124924924a71b6e345249249272c9248e344924929248829c92491a24924000a6e49258d124920924920a6db6dcb1a49224900a6db91a24924900000a72c92491a2000012494e49246882000000014e4b6db1a44924924829a6db6da2092524922539248da20124800025392492d8d22492492414dc92368804924925129b96d9234880000012536e48db44a24924949cb6491b44124929244a7236db68800005249272c6db6d100000a4924dc6936da44920149b6e4b1b49224000004928a7249248d12000400012536e48e4692249000293925b636892000000482924db96c6da48800000a49b6e469224a24924a6936e48d26922492402926d36d24d244904924804924a6e36e48d22490092927259236d120000124a4e48db8da24924020024a49271a6db6d124004924929a72492348800a4924934e36db69100125244944a2492402402524924d34db6da44804a49125120924925229b9246da2412000012524db8dc6da4892002412524db6da29a49249100a49a49245349249b44949349124a44a4924e46926da24924149248a4400492924da7236da4880092402522524890490012492938dc92368920024900025149248a24125244920104924944800a49249b4526db49224149124a4412492092494db49391a4924412400092924dc7236da44800124125249b69b4db49224824a48a4924536924d220024800004a4936e369b6922490094db92591a48920000129b6db8e34924890002012492894494912400526db6e34d24922480082924936da68a49248920949249228a6db6da44129b6db6914da49248825249a48929b49249a2924936d12524524490492494da6dc91a4892092000492927239236d124000920004a69b6db8d224948800004a4936e369244a2492526926e591b6d22000012924938e36db6890002092494d22494922482412492412524e48db4da24924824125248929b7248da29124924825369b6db4522494924914d36db6d120929124929b92d91b48900000124a4dc8dc8da4492002526e491b8d22492400494d249228804929124929a4924e349249a24900a4924934536db6922014492494400094924890526db6da28a49249120804924949a6e491b48900924920104a4924da6936da4892094892524db6934da49244824a4524926e46d26d22492412892924480492894926e491b4d224924804a4dc6da49a44924a48920944924a28924944800128924920a4db7246914912492410092524db4dc6da49120120124920144a4924402482524894890092492922939236da44124800920024a25248944900124804920149125244024949b6d271b49248804004924800a4d249220a4924db44a6da49244100000920029392491a68924924004029249128804924a49a4e48db49100924904a4934da4936912012000002526db91c6d24892000400494db6da71a49248800929b49225100000100124a44a44a4492002926926da6d24894892524db7234da49124800825249b48925228924904924a4da4dc8da49120900000900949b6db4d34924912012936924914524926d22526d248904000029124a4d124920800000900025391b6db,
     0x2492492494e36dc68a4924924e592491c6892492524910539249234492480014dc924b1a2492412492414db6db9634924492014db7234492492000014e592492344000024929c9248d120004000129c8db6db68829248800029b6db8d124924920a69b6db6882494924894e49248d104000000029c96db634892492490537248da20124924945392491b4402490000494db9236d128924925129b96d92348800000129c8db6da20000024949cb6491b4412492924939636db6880000526db92c6d248900000a4924dc6936da44920149225392492d8d22490000014e496d8da2480000012536e48e469224900029392491c91a48928924929a4db96c6da48800000a49b6e46934912492014936e48db8db49148924948949c9648db44800004924a6e36e48d22490092927246dc6d124920124a49b69269c9248d220029249271a6db6d124004924929a71b6db48800929249349a49244a24a4db69269a6db6d22402524924d22924912914dc9236d12092492522926dc6e36d24490012524db8db6d14d24924880524db6db4e36db7234936e36d249b49b6e47234936d124920a4924e46926db4926d391b6d24400492924da4db69149125248949c6e491b44900124929369c9248e36924db49225149249348a49b6924da2936da49120a49249b45249229224a6da49c8d24922092494db4926e391b6d22400092924db4db4da6da49124125249b69229b4926da24a4892494536e496469224800004a4936e369b6922490094db6dc71a49244800129b6db8dc6dc91b6926936db71a6924912400526db6e36d229b6db69104a6db6da68a49248920949249228a6d24924412924db6927236db71a6db6e368929229249149124a6d36e48d244904924949149391c91b6892000492926e39249258da49368924949a49b9646db48800004a4936e369244a24925149249c71b6db4480012924938da49369248a4524924522927246da6d12492412524db6927239246d148924924129b7249234da4936da48a69b6db68904949249271c92372369124800949b92d91b48900000124a4dc8dc69124920024a6e49238d24926d24894d249271a4924d124929a49249a29b6db49100a49249344a4936924da6936db6d14524924890526db6da4d37248da44804924949a6e49246d349b6d244904a4924da6db49a6d24922412524db6dc7236936912492094926db4894894936dc9648da6912492402526e491b71b49249a4db4dc6db6da6924934892526924934d26db92348a48924920a4db7246da6e36d248900925249229349b6db44a24a4db69369129244949149c91b6d220924929224a49a4db6934912524526db49c91b7246936da4db6938da4924402494924894d27249234d24926da2536d249220a4924db49392c9248d344924920029392491b8d26db6d24d27246da48804924a49a49b91b6e46d225224924a2936dc8e36924490002526db91b6d38d24924400494db6da4d12492512524e46e46e46db4934936dc91c8db6936924db8db91a6d24892400524db7236924da6924914892526d26e46d248904924a4da4937236da69a49248900949b6db48a29249369129369249144924a6d249b8d249228924929129372c92496c688,
     0x249220a72492468924900029b92496344924824924829b6db72c69248924029b6e468924924000029cb2492468800004925392491a24000800025391b6db6d10524910000536db71a2490000014e4924b634402492492494e36dc68a49249225392492344100000000a725b6d8d22492492414d36db6d10492492514e49246d100924000129c92496c69124924920a6e5b648d22000000494db9236d128924925129b9246d104924a49129c8db6da20000024949cb1b6db44000029249371a4db6912480526db92c6d248900000a4924e5b248da20124a49249cb2492391a48924000a4e496d8da2480000012536e48e46926922000002926db91a48928924929a4db96c6da48924900a49b72469349124a44924a4537248db92348924024a49c9648db44800004924a6e36e36892490092527246dc6e36db44900124924a69c9248d220029249271a6db6da44004949249a71b6db49a49b7246dc6d36db69120129249269a6db6d26d26e491b6890492492914936e371b6922480092926dc6da48a6924924402926db6d14d24926d12524d24922912924da6da49b6892490524927234936da49369c8db6922002494926d39246d36d24db6937237248da24800924949c6e492471b4926da49128a49249a4524db4926d149b6d24890524924da2924914912536d24e469249104924a6da49371c8db6912000494926e39236d36d24892092924db4da6da4936d125244924a29b6db8da6da4892402536e496469224800004a4936e38d24922400094db6dc6e36e48db49349b6db8d34924892002936db71b4494da49224825249248a29b6db69104a6db6da68a4924922094926db48a6d249268a4924d244949149248a6d249b69b72469224824924a6d36e48e48db44900024949391c9248e348925224924a2924db8da49128924949a49b9646db48800004a4924e38db6da24000949249c6d249b4492534db6db4da6dc9236d36892492092927246da6d36db68a4492492094db9246d148925248929b4db6db44824a49248a69b6db8d224000004929372372369124800949b92d91b4892490012537248dc69249369244a6924938d24926892494d24924d14db6da48805249249a25249b4926d349b6db68a2924924482936db6d269b9246d224024924a4d372492369a4db6922482524926d34924d36924912092926db49a6d249b48924904a4937236936936db69b8db4934892492012937248da6912492894926e36db6d349b6e36924dc6db6e38db6dc91a4524492490526db9236d371b6924480492926da6e36e492349a49b6db49b48949224a48a4e48db69104924949149b71b9246e36d24db4936da4e48db92349b6d26db49c6d249220124a4db6938dc92491a6924936d129b6924910524926da49c96492469a24924900149c9248dc6936db6926939236d24402492524d27248da4da44929124925149b6e471b4922480012936dc8dc8dc69249220024a6db6d38d24924d24db96c9237236da49a49b6e469b4922522494934936d36924492002926db91b48948a49248a4492936937236924482492526d249b96491b4d249244804a4db6da69a49249b48949b49248a2924936924dc69249144924a6d26e4b6492471a249249,
     0x10536db6e58d24912480536dc8d12492480000539649248d100000924a72492344800100004a7236db6da20a49220000a6db6e344920000029c92496c68804924924929c6db8d149249249cb249238d124924a49220a72492468924900029c96db634892492490534db6db44124a49244a72492468820000004a724925b1a44924924829b9246d100924924a29c9248db44a24924944a6e5b648d22000000494db92368800000925272d9246d104924a49129c8db6da20000149249cb1b49224000029249371a4db6912480526db92c6db6d100924000005372492c6892000000494db92391a48924000a4e496d8da24a49124924a6936e5b1b6922000002926db91a4892892480524db92349a48925225249b4db9246dc6d120000124929b8db92348924024a49c9648db4492480492939236e371b6db48800a49249c69b6db44900124924a69c9248d220024a4924d38db6da4d24db9236e369b6db4890094924934d36db6936937248db44824924948a6e49648db4912400494936e371b69b4924922014936db68a6924936892926924914d24926d36d24d244924829249391a49b68925229b6db49100124a49369c8db69b6926db49b91b9246d124004924a4e37248da6d124a48925269b6db71b4db9236da4d36db6924482924926d149b6d36d24e48db7234924882492536d24e469b6db48900024a49371c8db69b6924490494926da6d36d249b68929229249a72492591a4892000012924db8da6da4892402536e496469249120004a6db6e38d24db49125129249349a49244900149b6db8d34936d249244129b6db69a29249224825249248a29b6db69104a4936da45369249345249269224a6d24924536924db4db92349124124925369b7247246da24800124a49c8e48db4d224929124929a6db6e591b6d22000012924db8da49128924949a49b9646db6d120004a4924e38db72349249a6db6da6d36e491b69b4492490494939236d369b6db45224924904a6dc92368a4492924494da6db6da2412524924534db6dc6912492002526e4b646d224000004929372372369124800929b9246e348925224949c6db6dc69249344924a6924938d26db6d24402924924d14db7236da4e36db69225149249224149b6db68a2936db69120124925269b9246d228949249124129249369a4db69b4924890494936da4d36924da44924825249b91b49b49b6db4dc6da49a44924900949b9246d348924944a49371b6924512924db4926e36db71c6db6e36922922492482936dc91a4526924922402494936d371b7248da4d24db6da4e36936da49b69b9246db48824924a48a4e48dc92371b6926da49b71b91b4936d129244a49129b6924910092526db49c6e49246934492524494db4924882924936d129b8db6da28924924800a4e492469a25249224a2536db6922012492926939236d26d224948a4924d372496c8da49124000949b6e471b49b4924910012536db69c6924926926dcb6491b8d24892892924da4da49129124a49a49b69b4922490014936dc8d369369249269b4926e46db91b4922412492936937238db6da6924922402526db6d34d24924da44a4da49245149249b49b92c6db6d349249c8db725b248da689249209249,
     0x492491a2000012494e49246890002000094e46db6db4414924400014db6dc68924000005392492d8d10092492492538db71a29249249396492471a2492494924414e49248d124920005372492c6892490492490536db6e58d24912480536db6d104929249129c92491a20800000005392db6c69124924920a6e491b44024924928a7249236880492000094e4924b634880000012536e48db44a24924944a6e5b648d224929244a7236db68800000925272d9246d100000a4924e58db6da44920149b6e4b1b49224000029249371a4db68824924924829a6db91a249249000293925b636892000000494db92391a48924000900a49b6e469224a24924a6936e5b1b6922000002926dc91a4d24492480492914936e36d12092490092927259236d120000124929b8db92348924024949c91b71b44924804004924929a72492348800a49249c69b6db44900125249269c6db6d220024a48928944924804804a49249a69b6db48900949224a24124924a4537248db49148920024a49b71b8db49124929100a49b6db45349249220024a24924144924a45244944900024149249c8d24db44924829249148800925249b4e46db49100124804a44a49120920024925271b9246d124004920004a2924926914936d248945249229224149249368a4db6924494db4926d149244124929b69272349249144800125249b8e46db48900024824a4936d369b69244904949149248a6db6e36892922490094db92591a4892000012924db8da6da4890002536db71c69249124004024925128929224800a4db6dc69a49244924a20949249228a6db6da44129b6db69a29249224825249b6d229b49249104924a24800a44924a29b4926da24a48a48920924929b4db9234912412400092524e47246da24800124000028a4924e369244a2492526926e591b6d22000012924db8da49368900025249271c6db6d124928a4924d120929244904824924824a49c91b69b4492490480012482536e491b45224924900148a49244120929249229a6db6da24000900124a4dc8dc8da4492002526e4b646d22400000494dc92371a44924800129a49249a25249a24925349249c69249369220149249268a6db6d24894d249229124129249120a4db6db4514924922410092492934dc92369120124924020949249b4d26db49124a44824a49b6d269b4924890002412924dc8da4da44924825125248900000804a4dc92369a44924900925269224a24024949124128924945124928900025124924149b6e48d229224924820124a49b69b8db4922402402492402894924892922936da4da4412492524527246db48944900124004944a49129244024900924029224a4880492936da4e369249100800924900149a49244149249b6894db4924882000012400527249234d124924800805249225100924949349c91b6922012492092494526db91b48948920004a4db7238da49124800800929b6db4e349249100125369244a20000020024948948948924000928929229124804800a49b6e469b49224924a29124a4da49369a49120924949b49b91b49248a2000012012936db69a6924922402526d249228a4924da44a4da49245124929b4926e34922410000012000014e5]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_0 : run 5 data5 0 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_97 : run 5 data5 97 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_195 : run 5 data5 195 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_292 : run 5 data5 292 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_390 : run 5 data5 390 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_487 : run 5 data5 487 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_585 : run 5 data5 585 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_683 : run 5 data5 683 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_781 : run 5 data5 781 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_878 : run 5 data5 878 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_976 : run 5 data5 976 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1073 : run 5 data5 1073 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1171 : run 5 data5 1171 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1268 : run 5 data5 1268 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1366 : run 5 data5 1366 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1464 : run 5 data5 1464 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1562 : run 5 data5 1562 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1659 : run 5 data5 1659 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1757 : run 5 data5 1757 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1854 : run 5 data5 1854 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_1952 : run 5 data5 1952 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2049 : run 5 data5 2049 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2147 : run 5 data5 2147 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2245 : run 5 data5 2245 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2343 : run 5 data5 2343 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2440 : run 5 data5 2440 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2538 : run 5 data5 2538 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2636 : run 5 data5 2636 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2734 : run 5 data5 2734 97 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2831 : run 5 data5 2831 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_2929 : run 5 data5 2929 98 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem part5_3027 : run 5 data5 3027 98 = true := by decide +kernel

theorem order5 : Sol 5 :=
  fromRun 5 data5
    (combine 5 data5 0 1562 1563
      (combine 5 data5 0 781 781
        (combine 5 data5 0 390 391
          (combine 5 data5 0 195 195
            (combine 5 data5 0 97 98
              part5_0
              part5_97)
            (combine 5 data5 195 97 98
              part5_195
              part5_292))
          (combine 5 data5 390 195 196
            (combine 5 data5 390 97 98
              part5_390
              part5_487)
            (combine 5 data5 585 98 98
              part5_585
              part5_683)))
        (combine 5 data5 781 390 391
          (combine 5 data5 781 195 195
            (combine 5 data5 781 97 98
              part5_781
              part5_878)
            (combine 5 data5 976 97 98
              part5_976
              part5_1073))
          (combine 5 data5 1171 195 196
            (combine 5 data5 1171 97 98
              part5_1171
              part5_1268)
            (combine 5 data5 1366 98 98
              part5_1366
              part5_1464))))
      (combine 5 data5 1562 781 782
        (combine 5 data5 1562 390 391
          (combine 5 data5 1562 195 195
            (combine 5 data5 1562 97 98
              part5_1562
              part5_1659)
            (combine 5 data5 1757 97 98
              part5_1757
              part5_1854))
          (combine 5 data5 1952 195 196
            (combine 5 data5 1952 97 98
              part5_1952
              part5_2049)
            (combine 5 data5 2147 98 98
              part5_2147
              part5_2245)))
        (combine 5 data5 2343 391 391
          (combine 5 data5 2343 195 196
            (combine 5 data5 2343 97 98
              part5_2343
              part5_2440)
            (combine 5 data5 2538 98 98
              part5_2538
              part5_2636))
          (combine 5 data5 2734 195 196
            (combine 5 data5 2734 97 98
              part5_2734
              part5_2831)
            (combine 5 data5 2929 98 98
              part5_2929
              part5_3027)))))

end DBFive.Small

namespace DBFive

/-- On five letters, discrepancy at most the order, even on blocks longer than a period. -/
theorem five (n : ℕ) (hn : 3 ≤ n) : Sol n := by
  by_cases l : n ≤ 5
  · interval_cases n
    · exact Small.order3
    · exact Small.order4
    · exact Small.order5
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact large (by omega)

end DBFive

theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1.H2 := by
  intro n hn
  obtain ⟨w,hw,hb⟩ := DBFive.five n hn
  exact ⟨w,hw,fun s L a b _ => hb s L a b⟩
