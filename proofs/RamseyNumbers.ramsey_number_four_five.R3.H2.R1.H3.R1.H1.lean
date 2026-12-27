import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H3_R1
import Mathlib

/-!
# Classification of all (3, 5)-free graphs on 12 vertices

We prove `OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H3_R1.H1`: every triangle-free
graph on `Fin 12` with no independent set of size 5 is isomorphic to one of the twelve canonical
bitmask representatives.

The proof proceeds in four layers:
1. Elementary Ramsey bounds `R(3, 3) <= 6` and `R(3, 4) <= 9`, giving degree bounds `3 <= deg <= 4`
   on `Fin 12`, `2 <= deg <= 3` on `Fin 8`, `1 <= deg <= 3` on `Fin 7`, and `deg = 2` on `Fin 5`.
2. Classification of `(3, 3)`-free graphs on `Fin 4` (3 classes via kernel-checked witnesses on 64
   bitmasks) and `Fin 5` (unique class `C_5` directly from 2-regularity).
3. Classification of `(3, 4)`-free graphs on `Fin 8` (3 classes) and on `Fin 7` with degree sum 16
   (3 classes), splitting on a minimum-degree vertex and checking all independent-set attachments.
4. Classification of `(3, 5)`-free graphs on `Fin 12` into the 12 canonical bitmasks, splitting on
   whether a degree-3 vertex exists (1,150 degree-valid triples over `Fin 8` classes) or the graph
   is 4-regular (5 degree-valid quadruples over `Fin 7` classes).
-/

open SimpleGraph Finset
open scoped Classical

/- ## Section 1: Generic bitmask and reflection utilities -/

private def nib (w k : ℕ) : ℕ := (w / 16 ^ k) % 16

private def bitsOf : (ℕ → Bool) → ℕ → ℕ
  | _, 0 => 0
  | f, k + 1 => 2 * bitsOf (fun i => f (i + 1)) k + if f 0 then 1 else 0

private lemma bitsOf_lt (f : ℕ → Bool) (k : ℕ) : bitsOf f k < 2 ^ k := by
  induction k generalizing f with
  | zero => simp [bitsOf]
  | succ k ih =>
    simp only [bitsOf, pow_succ]
    have h := ih (fun i => f (i + 1))
    cases f 0 <;> (simp; omega)

private lemma testBit_bitsOf (f : ℕ → Bool) (k i : ℕ) (hi : i < k) :
    (bitsOf f k).testBit i = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [bitsOf, Nat.testBit_zero]
      cases f 0 <;> simp
    | succ i =>
      simp only [bitsOf, Nat.testBit_succ]
      have hdiv : (2 * bitsOf (fun j => f (j + 1)) k + if f 0 then 1 else 0) / 2 =
          bitsOf (fun j => f (j + 1)) k := by
        cases f 0 <;> (simp; try omega)
      rw [hdiv]
      exact ih (fun j => f (j + 1)) i (by omega)

private def popCount : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, k + 1 => popCount (m / 2) k + m % 2

private lemma popCount_bitsOf (f : ℕ → Bool) (k : ℕ) :
    popCount (bitsOf f k) k = ((Finset.univ : Finset (Fin k)).filter fun i => f i.val = true).card := by
  induction k generalizing f with
  | zero => simp [popCount]
  | succ k ih =>
    simp only [popCount, bitsOf]
    have hdiv : (2 * bitsOf (fun i => f (i + 1)) k + if f 0 then 1 else 0) / 2 =
        bitsOf (fun i => f (i + 1)) k := by cases f 0 <;> (simp; try omega)
    have hmod : (2 * bitsOf (fun i => f (i + 1)) k + if f 0 then 1 else 0) % 2 =
        if f 0 then 1 else 0 := by cases f 0 <;> simp
    rw [hdiv, hmod, ih (fun i => f (i + 1))]
    have hcard (n : ℕ) (g : Fin n → Bool) :
        ((Finset.univ : Finset (Fin n)).filter fun i => g i = true).card =
        ∑ i : Fin n, if g i = true then 1 else 0 :=
      Finset.card_filter _ _
    rw [hcard (k + 1) (fun i => f i.val), hcard k (fun i => f (i.val + 1))]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    exact Nat.add_comm _ _

private def checkZip {α : Type} (chk : α → ℕ → Bool) : List α → List ℕ → Bool
  | [], [] => true
  | x :: xs, w :: ws => chk x w && checkZip chk xs ws
  | _, _ => false

private lemma exists_wit_of_checkZip {α : Type} {chk : α → ℕ → Bool} {xs : List α}
    {ws : List ℕ} (hok : checkZip chk xs ws = true) {x : α} (hx : x ∈ xs) :
    ∃ w : ℕ, chk x w = true := by
  induction xs generalizing ws with
  | nil => simp at hx
  | cons a as ih =>
    cases ws with
    | nil => simp [checkZip] at hok
    | cons b bs =>
      simp only [checkZip, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨b, hok.1⟩
      · exact ih hok.2 hmem

private def rowAdj (rows : List ℕ) (i j : ℕ) : Bool :=
  (rows.getD i 0).testBit j

private def checkIndepList (adj : ℕ → ℕ → Bool) (n : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest =>
    decide (a < n) &&
    rest.all (fun b => decide (a < b) && !(adj a b)) &&
    checkIndepList adj n rest

private def checkTriWit (adj : ℕ → ℕ → Bool) (n w : ℕ) : Bool :=
  let a := nib w 0
  let b := nib w 1
  let c := nib w 2
  decide (a < b) && decide (b < c) && decide (c < n) && adj a b && adj a c && adj b c

private def checkIndep3Wit (adj : ℕ → ℕ → Bool) (n w : ℕ) : Bool :=
  checkIndepList adj n [nib w 0, nib w 1, nib w 2]

private def checkIndep4Wit (adj : ℕ → ℕ → Bool) (n w : ℕ) : Bool :=
  checkIndepList adj n [nib w 0, nib w 1, nib w 2, nib w 3]

private def checkIndep5Wit (adj : ℕ → ℕ → Bool) (n w : ℕ) : Bool :=
  checkIndepList adj n [nib w 0, nib w 1, nib w 2, nib w 3, nib w 4]

private def checkIsoWit (adjA adjB : ℕ → ℕ → Bool) (n w : ℕ) : Bool :=
  let p := fun i : ℕ => nib w i
  (List.range n).all (fun i => decide (p i < n)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      if i < j then (p i != p j) && (adjA (p i) (p j) == adjB i j) else true))

/- ## Section 2: Bridge from positive witnesses to `SimpleGraph` -/

private lemma not_tri_of_cliqueFree {n : ℕ} {G : SimpleGraph (Fin n)}
    (h3 : G.CliqueFree 3) {a b c : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : a ≠ c := G.ne_of_adj hac
  have h3' : b ≠ c := G.ne_of_adj hbc
  apply h3 {a, b, c}
  refine ⟨?_, by simp [h1, h2, h3']⟩
  simp only [coe_insert, coe_singleton]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
  · exact (hxy rfl).elim
  · exact hab
  · exact hac
  · exact hab.symm
  · exact (hxy rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (hxy rfl).elim

private lemma not_indep3_of_cliqueFree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : Gᶜ.CliqueFree 3) {a b c : Fin n}
    (hab : a < b) (hbc : b < c)
    (e1 : ¬G.Adj a b) (e2 : ¬G.Adj a c) (e3 : ¬G.Adj b c) : False := by
  have h1 : a ≠ b := ne_of_lt hab
  have h2 : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have h3 : b ≠ c := ne_of_lt hbc
  apply hc {a, b, c}
  refine ⟨?_, by simp [h1, h2, h3]⟩
  simp only [coe_insert, coe_singleton]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
  · exact (hxy rfl).elim
  · exact ⟨hxy, e1⟩
  · exact ⟨hxy, e2⟩
  · exact ⟨hxy, fun h => e1 h.symm⟩
  · exact (hxy rfl).elim
  · exact ⟨hxy, e3⟩
  · exact ⟨hxy, fun h => e2 h.symm⟩
  · exact ⟨hxy, fun h => e3 h.symm⟩
  · exact (hxy rfl).elim

private lemma not_indep4_of_cliqueFree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : Gᶜ.CliqueFree 4) {a b c d : Fin n}
    (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (e12 : ¬G.Adj a b) (e13 : ¬G.Adj a c) (e14 : ¬G.Adj a d)
    (e23 : ¬G.Adj b c) (e24 : ¬G.Adj b d) (e34 : ¬G.Adj c d) : False := by
  have nab : a ≠ b := ne_of_lt h1
  have nac : a ≠ c := ne_of_lt (lt_trans h1 h2)
  have nad : a ≠ d := ne_of_lt (lt_trans (lt_trans h1 h2) h3)
  have nbc : b ≠ c := ne_of_lt h2
  have nbd : b ≠ d := ne_of_lt (lt_trans h2 h3)
  have ncd : c ≠ d := ne_of_lt h3
  apply hc {a, b, c, d}
  refine ⟨?_, by simp [nab, nac, nad, nbc, nbd, ncd]⟩
  simp only [coe_insert, coe_singleton]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) hxy
  all_goals first
    | exact (hxy rfl).elim
    | exact ⟨hxy, e12⟩ | exact ⟨hxy, fun h => e12 h.symm⟩
    | exact ⟨hxy, e13⟩ | exact ⟨hxy, fun h => e13 h.symm⟩
    | exact ⟨hxy, e14⟩ | exact ⟨hxy, fun h => e14 h.symm⟩
    | exact ⟨hxy, e23⟩ | exact ⟨hxy, fun h => e23 h.symm⟩
    | exact ⟨hxy, e24⟩ | exact ⟨hxy, fun h => e24 h.symm⟩
    | exact ⟨hxy, e34⟩ | exact ⟨hxy, fun h => e34 h.symm⟩

private lemma not_indep5_of_cliqueFree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : Gᶜ.CliqueFree 5) {a b c d e : Fin n}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e)
    (e12 : ¬G.Adj a b) (e13 : ¬G.Adj a c) (e14 : ¬G.Adj a d) (e15 : ¬G.Adj a e)
    (e23 : ¬G.Adj b c) (e24 : ¬G.Adj b d) (e25 : ¬G.Adj b e)
    (e34 : ¬G.Adj c d) (e35 : ¬G.Adj c e) (e45 : ¬G.Adj d e) : False := by
  have nab : a ≠ b := ne_of_lt h1
  have nac : a ≠ c := ne_of_lt (lt_trans h1 h2)
  have nad : a ≠ d := ne_of_lt (lt_trans (lt_trans h1 h2) h3)
  have nae : a ≠ e := ne_of_lt (lt_trans (lt_trans (lt_trans h1 h2) h3) h4)
  have nbc : b ≠ c := ne_of_lt h2
  have nbd : b ≠ d := ne_of_lt (lt_trans h2 h3)
  have nbe : b ≠ e := ne_of_lt (lt_trans (lt_trans h2 h3) h4)
  have ncd : c ≠ d := ne_of_lt h3
  have nce : c ≠ e := ne_of_lt (lt_trans h3 h4)
  have nde : d ≠ e := ne_of_lt h4
  apply hc {a, b, c, d, e}
  refine ⟨?_, by simp [nab, nac, nad, nae, nbc, nbd, nbe, ncd, nce, nde]⟩
  simp only [coe_insert, coe_singleton]
  rintro x (rfl | rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl | rfl) hxy
  all_goals first
    | exact (hxy rfl).elim
    | exact ⟨hxy, e12⟩ | exact ⟨hxy, fun h => e12 h.symm⟩
    | exact ⟨hxy, e13⟩ | exact ⟨hxy, fun h => e13 h.symm⟩
    | exact ⟨hxy, e14⟩ | exact ⟨hxy, fun h => e14 h.symm⟩
    | exact ⟨hxy, e15⟩ | exact ⟨hxy, fun h => e15 h.symm⟩
    | exact ⟨hxy, e23⟩ | exact ⟨hxy, fun h => e23 h.symm⟩
    | exact ⟨hxy, e24⟩ | exact ⟨hxy, fun h => e24 h.symm⟩
    | exact ⟨hxy, e25⟩ | exact ⟨hxy, fun h => e25 h.symm⟩
    | exact ⟨hxy, e34⟩ | exact ⟨hxy, fun h => e34 h.symm⟩
    | exact ⟨hxy, e35⟩ | exact ⟨hxy, fun h => e35 h.symm⟩
    | exact ⟨hxy, e45⟩ | exact ⟨hxy, fun h => e45 h.symm⟩

private lemma false_of_triWit {n : ℕ} {G : SimpleGraph (Fin n)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ i j : Fin n, G.Adj i j ↔ adj i.val j.val = true)
    (h3 : G.CliqueFree 3) {w : ℕ} (hw : checkTriWit adj n w = true) : False := by
  simp only [checkTriWit, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨hab, hbc⟩, hcn⟩, e1⟩, e2⟩, e3⟩
  let a : Fin n := ⟨nib w 0, by omega⟩
  let b : Fin n := ⟨nib w 1, by omega⟩
  let c : Fin n := ⟨nib w 2, by omega⟩
  exact not_tri_of_cliqueFree h3 ((hadj a b).mpr e1) ((hadj a c).mpr e2) ((hadj b c).mpr e3)

private lemma false_of_indep3Wit {n : ℕ} {G : SimpleGraph (Fin n)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ i j : Fin n, G.Adj i j ↔ adj i.val j.val = true)
    (hc : Gᶜ.CliqueFree 3) {w : ℕ} (hw : checkIndep3Wit adj n w = true) : False := by
  simp only [checkIndep3Wit, checkIndepList, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
  rcases hw with ⟨⟨ha, ⟨hab, e12⟩, ⟨hac, e13⟩⟩, ⟨hb, ⟨hbc, e23⟩⟩, hc'⟩
  let a : Fin n := ⟨nib w 0, ha⟩
  let b : Fin n := ⟨nib w 1, hb⟩
  let c : Fin n := ⟨nib w 2, hc'⟩
  exact not_indep3_of_cliqueFree hc (Fin.mk_lt_mk.mpr hab) (Fin.mk_lt_mk.mpr hbc)
    (fun h => by rw [(hadj a b).mp h] at e12; cases e12)
    (fun h => by rw [(hadj a c).mp h] at e13; cases e13)
    (fun h => by rw [(hadj b c).mp h] at e23; cases e23)

private lemma false_of_indep4Wit {n : ℕ} {G : SimpleGraph (Fin n)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ i j : Fin n, G.Adj i j ↔ adj i.val j.val = true)
    (hc : Gᶜ.CliqueFree 4) {w : ℕ} (hw : checkIndep4Wit adj n w = true) : False := by
  simp only [checkIndep4Wit, checkIndepList, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
  rcases hw with ⟨⟨ha, ⟨h12, e12⟩, ⟨h13, e13⟩, ⟨h14, e14⟩⟩, ⟨hb, ⟨h23, e23⟩, ⟨h24, e24⟩⟩,
    ⟨hc1, ⟨h34, e34⟩⟩, hd⟩
  let a : Fin n := ⟨nib w 0, ha⟩
  let b : Fin n := ⟨nib w 1, hb⟩
  let c : Fin n := ⟨nib w 2, hc1⟩
  let d : Fin n := ⟨nib w 3, hd⟩
  exact not_indep4_of_cliqueFree hc (Fin.mk_lt_mk.mpr h12) (Fin.mk_lt_mk.mpr h23) (Fin.mk_lt_mk.mpr h34)
    (fun h => by rw [(hadj a b).mp h] at e12; cases e12)
    (fun h => by rw [(hadj a c).mp h] at e13; cases e13)
    (fun h => by rw [(hadj a d).mp h] at e14; cases e14)
    (fun h => by rw [(hadj b c).mp h] at e23; cases e23)
    (fun h => by rw [(hadj b d).mp h] at e24; cases e24)
    (fun h => by rw [(hadj c d).mp h] at e34; cases e34)

private lemma false_of_indep5Wit {n : ℕ} {G : SimpleGraph (Fin n)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ i j : Fin n, G.Adj i j ↔ adj i.val j.val = true)
    (hc : Gᶜ.CliqueFree 5) {w : ℕ} (hw : checkIndep5Wit adj n w = true) : False := by
  simp only [checkIndep5Wit, checkIndepList, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
  rcases hw with ⟨⟨ha, ⟨h12, e12⟩, ⟨h13, e13⟩, ⟨h14, e14⟩, ⟨h15, e15⟩⟩,
    ⟨hb, ⟨h23, e23⟩, ⟨h24, e24⟩, ⟨h25, e25⟩⟩, ⟨hc1, ⟨h34, e34⟩, ⟨h35, e35⟩⟩,
    ⟨hd, ⟨h45, e45⟩⟩, he⟩
  let a : Fin n := ⟨nib w 0, ha⟩
  let b : Fin n := ⟨nib w 1, hb⟩
  let c : Fin n := ⟨nib w 2, hc1⟩
  let d : Fin n := ⟨nib w 3, hd⟩
  let e : Fin n := ⟨nib w 4, he⟩
  exact not_indep5_of_cliqueFree hc (Fin.mk_lt_mk.mpr h12) (Fin.mk_lt_mk.mpr h23)
    (Fin.mk_lt_mk.mpr h34) (Fin.mk_lt_mk.mpr h45)
    (fun h => by rw [(hadj a b).mp h] at e12; cases e12)
    (fun h => by rw [(hadj a c).mp h] at e13; cases e13)
    (fun h => by rw [(hadj a d).mp h] at e14; cases e14)
    (fun h => by rw [(hadj a e).mp h] at e15; cases e15)
    (fun h => by rw [(hadj b c).mp h] at e23; cases e23)
    (fun h => by rw [(hadj b d).mp h] at e24; cases e24)
    (fun h => by rw [(hadj b e).mp h] at e25; cases e25)
    (fun h => by rw [(hadj c d).mp h] at e34; cases e34)
    (fun h => by rw [(hadj c e).mp h] at e35; cases e35)
    (fun h => by rw [(hadj d e).mp h] at e45; cases e45)

private lemma perm_of_isoWit {n : ℕ} {G : SimpleGraph (Fin n)} {adjA adjB : ℕ → ℕ → Bool}
    (hadj : ∀ i j : Fin n, G.Adj i j ↔ adjA i.val j.val = true)
    {w : ℕ} (hw : checkIsoWit adjA adjB n w = true) :
    ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n, i < j → (G.Adj (e i) (e j) ↔ adjB i.val j.val = true) := by
  simp only [checkIsoWit, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hw
  rcases hw with ⟨hbd, hpair⟩
  let f : Fin n → Fin n := fun i => ⟨nib w i.val, hbd i.val i.isLt⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp := hpair i.val i.isLt j.val j.isLt
      rw [if_pos (show i.val < j.val from hlt)] at hp
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
      exact hp.1 (congrArg Fin.val hij)
    · have hp := hpair j.val j.isLt i.val i.isLt
      rw [if_pos (show j.val < i.val from hlt)] at hp
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
      exact hp.1 (congrArg Fin.val hij.symm)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro i j hij
  have hp := hpair i.val i.isLt j.val j.isLt
  rw [if_pos (show i.val < j.val from hij)] at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  change G.Adj (f i) (f j) ↔ adjB i.val j.val = true
  rw [hadj (f i) (f j)]
  simp only [f, hp.2]

private lemma adj_iff_of_lt_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adjB : ℕ → ℕ → Bool}
    (hsym : ∀ i j : Fin n, adjB i.val j.val = adjB j.val i.val)
    (hirr : ∀ i : Fin n, adjB i.val i.val = false)
    (hlt : ∀ i j : Fin n, i < j → (G.Adj i j ↔ adjB i.val j.val = true)) :
    ∀ i j : Fin n, G.Adj i j ↔ adjB i.val j.val = true := by
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt i j h
  · simp [hirr i]
  · rw [G.adj_comm, hlt j i h, hsym j i]

/- ## Section 3: Ramsey bounds R(3,3) <= 6, R(3,4) <= 9, and vertex-split relabeling -/

private lemma deg_lt_of_free {n k : ℕ} {G : SimpleGraph (Fin n)}
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra h
  push Not at h
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h
  apply hk S
  refine ⟨?_, hScard⟩
  intro x hx y hy hxy
  have hxv : G.Adj v x := (mem_neighborFinset G v x).mp (hSsub hx)
  have hyv : G.Adj v y := (mem_neighborFinset G v y).mp (hSsub hy)
  exact ⟨hxy, fun hadj => not_tri_of_cliqueFree h3 hxv hyv hadj⟩

private lemma comap_perm_free {n k : ℕ} {G : SimpleGraph (Fin n)} (e : Equiv.Perm (Fin n))
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree k) :
    (G.comap e).CliqueFree 3 ∧ (G.comap e)ᶜ.CliqueFree k := by
  constructor
  · intro S hS
    apply h3 (S.map e.toEmbedding)
    refine ⟨?_, by simp [hS.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hS.isClique ha hb (fun hab => hxy (congrArg e hab))
  · intro S hS
    apply hk (S.map e.toEmbedding)
    refine ⟨?_, by simp [hS.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    have h := hS.isClique ha hb (fun hab => hxy (congrArg e hab))
    exact ⟨hxy, h.2⟩

private lemma comap_nonNbrs_free {n m k : ℕ} {G : SimpleGraph (Fin n)}
    (h3 : G.CliqueFree 3) (hk : Gᶜ.CliqueFree (k + 1)) (v : Fin n)
    (f : Fin m ↪ Fin n) (hf : ∀ i, f i ≠ v ∧ ¬G.Adj v (f i)) :
    (G.comap f).CliqueFree 3 ∧ (G.comap f)ᶜ.CliqueFree k := by
  constructor
  · intro S hS
    apply h3 (S.map f)
    refine ⟨?_, by simp [hS.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hS.isClique ha hb (fun hab => hxy (congrArg f hab))
  · intro S hS
    have hvnot : v ∉ S.map f := by
      intro hm
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hm
      exact (hf a).1 ha
    apply hk (insert v (S.map f))
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hvnot, Finset.card_map, hS.card_eq]⟩
    simp only [coe_insert]
    rintro x (rfl | hx) y (rfl | hy) hxy
    · exact (hxy rfl).elim
    · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨hxy, (hf b).2⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨hxy, fun h => (hf a).2 h.symm⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨hxy, (hS.isClique ha hb (fun hab => hxy (congrArg f hab))).2⟩

private lemma card_nonNbrs {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun u => u ≠ v ∧ ¬G.Adj v u).card =
    n - 1 - G.degree v := by
  have hdisj : Disjoint ({v} : Finset (Fin n)) (G.neighborFinset v) := by
    simp [Finset.disjoint_singleton_left, mem_neighborFinset]
  have hcompl : ((Finset.univ : Finset (Fin n)).filter fun u => u ≠ v ∧ ¬G.Adj v u) =
      Finset.univ \ ({v} ∪ G.neighborFinset v) := by
    ext u
    simp [mem_neighborFinset]
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton, card_neighborFinset_eq_degree]
  omega

private lemma exists_nonNbr_emb {n m : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (hm : m ≤ n - 1 - G.degree v) :
    ∃ f : Fin m ↪ Fin n, ∀ i, f i ≠ v ∧ ¬G.Adj v (f i) := by
  let S := (Finset.univ : Finset (Fin n)).filter fun u => u ≠ v ∧ ¬G.Adj v u
  have hS : m ≤ S.card := by simpa [S, card_nonNbrs] using hm
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hS
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  refine ⟨⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩, ?_⟩
  intro i
  have hm' := Finset.mem_filter.mp (hTsub (e i).property)
  exact hm'.2

private lemma deg_ge_two_of_33_five {G : SimpleGraph (Fin 5)}
    (h3 : G.CliqueFree 3) (h3c : Gᶜ.CliqueFree 3) (v : Fin 5) : 2 ≤ G.degree v := by
  by_contra h
  push Not at h
  obtain ⟨f, hf⟩ := exists_nonNbr_emb (m := 3) G v (by omega)
  have hne01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have hne12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  by_cases e01 : G.Adj (f 0) (f 1)
  · by_cases e02 : G.Adj (f 0) (f 2)
    · by_cases e12 : G.Adj (f 1) (f 2)
      · exact not_tri_of_cliqueFree h3 e01 e02 e12
      · apply h3c {v, f 1, f 2}
        refine ⟨?_, by simp [(hf 1).1.symm, (hf 2).1.symm, hne12]⟩
        simp only [coe_insert, coe_singleton]
        rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
        all_goals first
          | exact (hxy rfl).elim | exact ⟨hxy, (hf 1).2⟩ | exact ⟨hxy, fun h => (hf 1).2 h.symm⟩
          | exact ⟨hxy, (hf 2).2⟩ | exact ⟨hxy, fun h => (hf 2).2 h.symm⟩
          | exact ⟨hxy, e12⟩ | exact ⟨hxy, fun h => e12 h.symm⟩
    · apply h3c {v, f 0, f 2}
      refine ⟨?_, by simp [(hf 0).1.symm, (hf 2).1.symm, hne02]⟩
      simp only [coe_insert, coe_singleton]
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
      all_goals first
        | exact (hxy rfl).elim | exact ⟨hxy, (hf 0).2⟩ | exact ⟨hxy, fun h => (hf 0).2 h.symm⟩
        | exact ⟨hxy, (hf 2).2⟩ | exact ⟨hxy, fun h => (hf 2).2 h.symm⟩
        | exact ⟨hxy, e02⟩ | exact ⟨hxy, fun h => e02 h.symm⟩
  · apply h3c {v, f 0, f 1}
    refine ⟨?_, by simp [(hf 0).1.symm, (hf 1).1.symm, hne01]⟩
    simp only [coe_insert, coe_singleton]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
    all_goals first
      | exact (hxy rfl).elim | exact ⟨hxy, (hf 0).2⟩ | exact ⟨hxy, fun h => (hf 0).2 h.symm⟩
      | exact ⟨hxy, (hf 1).2⟩ | exact ⟨hxy, fun h => (hf 1).2 h.symm⟩
      | exact ⟨hxy, e01⟩ | exact ⟨hxy, fun h => e01 h.symm⟩

private lemma ramsey_3_3 {G : SimpleGraph (Fin 6)}
    (h3 : G.CliqueFree 3) (h3c : Gᶜ.CliqueFree 3) : False := by
  have hd : G.degree 0 ≤ 2 := Nat.lt_succ_iff.mp (deg_lt_of_free h3 h3c 0)
  obtain ⟨f, hf⟩ := exists_nonNbr_emb (m := 3) G 0 (by omega)
  have hne01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have hne12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  by_cases e01 : G.Adj (f 0) (f 1)
  · by_cases e02 : G.Adj (f 0) (f 2)
    · by_cases e12 : G.Adj (f 1) (f 2)
      · exact not_tri_of_cliqueFree h3 e01 e02 e12
      · apply h3c {0, f 1, f 2}
        refine ⟨?_, by simp [(hf 1).1.symm, (hf 2).1.symm, hne12]⟩
        simp only [coe_insert, coe_singleton]
        rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
        all_goals first
          | exact (hxy rfl).elim | exact ⟨hxy, (hf 1).2⟩ | exact ⟨hxy, fun h => (hf 1).2 h.symm⟩
          | exact ⟨hxy, (hf 2).2⟩ | exact ⟨hxy, fun h => (hf 2).2 h.symm⟩
          | exact ⟨hxy, e12⟩ | exact ⟨hxy, fun h => e12 h.symm⟩
    · apply h3c {0, f 0, f 2}
      refine ⟨?_, by simp [(hf 0).1.symm, (hf 2).1.symm, hne02]⟩
      simp only [coe_insert, coe_singleton]
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
      all_goals first
        | exact (hxy rfl).elim | exact ⟨hxy, (hf 0).2⟩ | exact ⟨hxy, fun h => (hf 0).2 h.symm⟩
        | exact ⟨hxy, (hf 2).2⟩ | exact ⟨hxy, fun h => (hf 2).2 h.symm⟩
        | exact ⟨hxy, e02⟩ | exact ⟨hxy, fun h => e02 h.symm⟩
  · apply h3c {0, f 0, f 1}
    refine ⟨?_, by simp [(hf 0).1.symm, (hf 1).1.symm, hne01]⟩
    simp only [coe_insert, coe_singleton]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
    all_goals first
      | exact (hxy rfl).elim | exact ⟨hxy, (hf 0).2⟩ | exact ⟨hxy, fun h => (hf 0).2 h.symm⟩
      | exact ⟨hxy, (hf 1).2⟩ | exact ⟨hxy, fun h => (hf 1).2 h.symm⟩
      | exact ⟨hxy, e01⟩ | exact ⟨hxy, fun h => e01 h.symm⟩

private lemma ramsey_3_4 {G : SimpleGraph (Fin 9)}
    (h3 : G.CliqueFree 3) (h4c : Gᶜ.CliqueFree 4) : False := by
  have hle : ∀ v : Fin 9, G.degree v ≤ 3 := fun v => Nat.lt_succ_iff.mp (deg_lt_of_free h3 h4c v)
  have hex : ∃ v : Fin 9, G.degree v ≤ 2 := by
    by_contra hall
    push Not at hall
    have hall3 : ∀ v : Fin 9, G.degree v = 3 := fun v => le_antisymm (hle v) (hall v)
    have heven := G.sum_degrees_eq_twice_card_edges
    simp [hall3] at heven
    omega
  obtain ⟨v, hv⟩ := hex
  obtain ⟨f, hf⟩ := exists_nonNbr_emb (m := 6) G v (by omega)
  have ⟨h3', h3c'⟩ := comap_nonNbrs_free h3 h4c v f hf
  exact ramsey_3_3 h3' h3c'

private lemma relabel_split {n d r : ℕ} (hn : 1 + d + r = n) (G : SimpleGraph (Fin n))
    (v0 : Fin n) (hd : G.degree v0 = d) :
    ∃ e : Equiv.Perm (Fin n), e ⟨0, by omega⟩ = v0 ∧
      ∀ i : Fin n, (G.comap e).Adj ⟨0, by omega⟩ i ↔ 1 ≤ i.val ∧ i.val ≤ d := by
  let N := G.neighborFinset v0
  let R := (Finset.univ : Finset (Fin n)).filter fun u => u ≠ v0 ∧ ¬G.Adj v0 u
  have hN : N.card = d := by simpa [N] using hd
  have hR : R.card = r := by
    have := card_nonNbrs G v0
    change R.card = n - 1 - G.degree v0 at this
    omega
  let eN : Fin d ≃ N := (Fintype.equivFinOfCardEq (by simp [hN])).symm
  let eR : Fin r ≃ R := (Fintype.equivFinOfCardEq (by simp [hR])).symm
  let f : Fin n → Fin n := fun i =>
    if h0 : i.val = 0 then v0
    else if h1 : i.val ≤ d then (eN ⟨i.val - 1, by omega⟩).val
    else (eR ⟨i.val - 1 - d, by omega⟩).val
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi0 hj0 hi1 hj1 hj1'
    · exact Fin.ext (by omega)
    · have hm := (mem_neighborFinset G v0 _).mp (eN ⟨j.val - 1, by omega⟩).property
      exact absurd hij.symm (G.ne_of_adj hm).symm
    · have hm := (Finset.mem_filter.mp (eR ⟨j.val - 1 - d, by omega⟩).property).2.1
      exact absurd hij.symm hm
    · have hm := (mem_neighborFinset G v0 _).mp (eN ⟨i.val - 1, by omega⟩).property
      exact absurd hij (G.ne_of_adj hm).symm
    · have heq := congrArg Fin.val (eN.injective (Subtype.ext hij))
      dsimp at heq
      exact Fin.ext (by omega)
    · have hm1 := (mem_neighborFinset G v0 _).mp (eN ⟨i.val - 1, by omega⟩).property
      have hm2 := (Finset.mem_filter.mp (eR ⟨j.val - 1 - d, by omega⟩).property).2.2
      exact absurd (hij ▸ hm1) hm2
    · have hm := (Finset.mem_filter.mp (eR ⟨i.val - 1 - d, by omega⟩).property).2.1
      exact absurd hij hm
    · have hm1 := (mem_neighborFinset G v0 _).mp (eN ⟨j.val - 1, by omega⟩).property
      have hm2 := (Finset.mem_filter.mp (eR ⟨i.val - 1 - d, by omega⟩).property).2.2
      exact absurd (hij.symm ▸ hm1) hm2
    · have heq := congrArg Fin.val (eR.injective (Subtype.ext hij))
      dsimp at heq
      exact Fin.ext (by omega)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨e, ?_, ?_⟩
  · change f ⟨0, by omega⟩ = v0; simp [f]
  · intro i
    change G.Adj (f ⟨0, by omega⟩) (f i) ↔ 1 ≤ i.val ∧ i.val ≤ d
    have hf0 : f ⟨0, by omega⟩ = v0 := by simp [f]
    rw [hf0]
    dsimp only [f]
    split_ifs with hi0 hi1
    · simp [hi0]
    · have hm := (mem_neighborFinset G v0 _).mp (eN ⟨i.val - 1, by omega⟩).property
      exact ⟨fun _ => ⟨by omega, hi1⟩, fun _ => hm⟩
    · have hm := (Finset.mem_filter.mp (eR ⟨i.val - 1 - d, by omega⟩).property).2.2
      exact ⟨fun h => absurd h hm, fun h => by omega⟩

private def liftPermFun {n d r : ℕ} (hn : 1 + d + r = n)
    (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin r)) (i : Fin n) : Fin n :=
  if h0 : i.val = 0 then ⟨0, by omega⟩
  else if h1 : i.val ≤ d then ⟨1 + (σ ⟨i.val - 1, by omega⟩).val, by omega⟩
  else ⟨1 + d + (τ ⟨i.val - 1 - d, by omega⟩).val, by omega⟩

private noncomputable def liftPerm {n d r : ℕ} (hn : 1 + d + r = n)
    (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin n) :=
  have hinj : Function.Injective (liftPermFun hn σ τ) := by
    intro i j hij
    dsimp only [liftPermFun] at hij
    split_ifs at hij with hi0 hj0 hi1 hj1 hj1'
    · exact Fin.ext (by omega)
    · have h := congrArg Fin.val hij; dsimp at h; omega
    · have h := congrArg Fin.val hij; dsimp at h; omega
    · have h := congrArg Fin.val hij; dsimp at h; omega
    · have hval : (σ ⟨i.val - 1, by omega⟩).val = (σ ⟨j.val - 1, by omega⟩).val := by
        have h := congrArg Fin.val hij; dsimp at h; omega
      have heq := congrArg Fin.val (σ.injective (Fin.ext hval))
      dsimp at heq
      exact Fin.ext (by omega)
    · have h := congrArg Fin.val hij; dsimp at h; have := (σ ⟨i.val - 1, by omega⟩).isLt; omega
    · have h := congrArg Fin.val hij; dsimp at h; omega
    · have h := congrArg Fin.val hij; dsimp at h; have := (σ ⟨j.val - 1, by omega⟩).isLt; omega
    · have hval : (τ ⟨i.val - 1 - d, by omega⟩).val = (τ ⟨j.val - 1 - d, by omega⟩).val := by
        have h := congrArg Fin.val hij; dsimp at h; omega
      have heq := congrArg Fin.val (τ.injective (Fin.ext hval))
      dsimp at heq
      exact Fin.ext (by omega)
  Equiv.ofBijective (liftPermFun hn σ τ) (Finite.injective_iff_bijective.mp hinj)

private lemma liftPerm_zero {n d r : ℕ} (hn : 1 + d + r = n)
    (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin r)) :
    liftPerm hn σ τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  simp [liftPerm, liftPermFun]

private lemma liftPerm_mid {n d r : ℕ} (hn : 1 + d + r = n)
    (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin r)) (k : Fin d) :
    liftPerm hn σ τ ⟨1 + k.val, by omega⟩ = ⟨1 + (σ k).val, by omega⟩ := by
  change liftPermFun hn σ τ ⟨1 + k.val, by omega⟩ = _
  dsimp only [liftPermFun]
  rw [dif_neg (by omega), dif_pos (by omega)]
  apply Fin.ext
  change 1 + (σ ⟨1 + k.val - 1, _⟩).val = 1 + (σ k).val
  congr 1
  apply congrArg (fun x : Fin d => (σ x).val)
  apply Fin.ext
  change 1 + k.val - 1 = k.val
  omega

private lemma liftPerm_tail {n d r : ℕ} (hn : 1 + d + r = n)
    (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin r)) (k : Fin r) :
    liftPerm hn σ τ ⟨1 + d + k.val, by omega⟩ = ⟨1 + d + (τ k).val, by omega⟩ := by
  change liftPermFun hn σ τ ⟨1 + d + k.val, by omega⟩ = _
  dsimp only [liftPermFun]
  rw [dif_neg (by omega), dif_neg (by omega)]
  apply Fin.ext
  change 1 + d + (τ ⟨1 + d + k.val - 1 - d, _⟩).val = 1 + d + (τ k).val
  congr 1
  apply congrArg (fun x : Fin r => (τ x).val)
  apply Fin.ext
  change 1 + d + k.val - 1 - d = k.val
  omega

/- ## Section 4: Layer 2 — Classification of (3,3)-free graphs on Fin 4 and Fin 5 -/

private def G4Rows : Fin 3 → List ℕ
  | 0 => [2, 1, 8, 4]
  | 1 => [2, 5, 10, 4]
  | 2 => [10, 5, 10, 5]

private def C5Rows : List ℕ := [18, 5, 10, 20, 9]

private def U7Rows : Fin 3 → List ℕ
  | 0 => [2, 13, 98, 82, 40, 20, 12]
  | 1 => [6, 25, 97, 66, 34, 20, 12]
  | 2 => [6, 33, 81, 80, 44, 18, 12]

private def U8Rows : Fin 3 → List ℕ
  | 0 => [6, 9, 193, 194, 160, 80, 44, 28]
  | 1 => [6, 25, 161, 194, 162, 84, 40, 28]
  | 2 => [14, 81, 161, 193, 162, 84, 42, 28]

private def masks12List : List ℕ :=
  [81824119529244544, 83749136873883520, 441793965366380288, 1300011169760347904,
   1317453959662339840, 1318007976083785472, 1318025568269829888, 2317534552048994048,
   2747636974580074240, 2783665771599038208, 3470315318630614784, 3606549207358572288]

private def mask12Adj (m i j : ℕ) : Bool :=
  if i < j then m.testBit (i * (23 - i) / 2 + (j - i - 1))
  else if j < i then m.testBit (j * (23 - j) / 2 + (i - j - 1))
  else false

private def mask4Adj (m i j : ℕ) : Bool :=
  if i < j then m.testBit (i * (7 - i) / 2 + (j - i - 1))
  else if j < i then m.testBit (j * (7 - j) / 2 + (i - j - 1))
  else false

private def checkWit4 (m w : ℕ) : Bool :=
  let tag := w % 4
  let body := w / 4
  if tag == 0 then checkTriWit (mask4Adj m) 4 body
  else if tag == 1 then checkIndep3Wit (mask4Adj m) 4 body
  else if tag == 2 then
    let c := nib body 0
    if h : c < 3 then checkIsoWit (mask4Adj m) (rowAdj (G4Rows ⟨c, h⟩)) 4 (body / 16)
    else false
  else false

private def wits4 : List ℕ := [
  2113, 3201, 3137, 3205, 2113, 3205, 3205, 3205, 3137, 3201, 3137, 2112, 543746, 540870, 295110, 2112,
  2113, 3201, 804866, 802950, 2113, 3136, 311430, 3136, 3201, 3201, 33990, 2112, 50310, 3136, 804874, 2112,
  2113, 820226, 3137, 819270, 2113, 573510, 3200, 3200, 3137, 820230, 3137, 2112, 51270, 820234, 3200, 2112,
  2113, 574470, 313350, 574474, 2113, 3136, 3200, 3136, 3204, 3204, 3204, 2112, 3204, 3136, 3200, 2112
]

private lemma ok4 : checkZip checkWit4 (List.range 64) wits4 = true := by decide +kernel

private lemma G4_sym (c : Fin 3) (i j : Fin 4) :
    rowAdj (G4Rows c) i.val j.val = rowAdj (G4Rows c) j.val i.val := by
  revert c i j; decide +kernel

private lemma G4_irr (c : Fin 3) (i : Fin 4) : rowAdj (G4Rows c) i.val i.val = false := by
  revert c i; decide +kernel

private lemma classify_fin4 (G : SimpleGraph (Fin 4))
    (h3 : G.CliqueFree 3) (h3c : Gᶜ.CliqueFree 3) :
    ∃ (c : Fin 3) (e : Equiv.Perm (Fin 4)),
      ∀ i j : Fin 4, G.Adj (e i) (e j) ↔ rowAdj (G4Rows c) i.val j.val = true := by
  let pairFn : ℕ → Bool := fun k =>
    if k == 0 then decide (G.Adj 0 1)
    else if k == 1 then decide (G.Adj 0 2)
    else if k == 2 then decide (G.Adj 0 3)
    else if k == 3 then decide (G.Adj 1 2)
    else if k == 4 then decide (G.Adj 1 3)
    else decide (G.Adj 2 3)
  let m := bitsOf pairFn 6
  have hm_lt : m < 64 := bitsOf_lt pairFn 6
  have tb (k : ℕ) (hk : k < 6) : m.testBit k = pairFn k := testBit_bitsOf pairFn 6 k hk
  have hadj : ∀ i j : Fin 4, G.Adj i j ↔ mask4Adj m i.val j.val = true := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mask4Adj, tb, pairFn] <;> exact G.adj_comm _ _
  obtain ⟨w, hw⟩ := exists_wit_of_checkZip ok4 (List.mem_range.mpr hm_lt)
  dsimp only [checkWit4] at hw
  split_ifs at hw with h0 h1 h2 hc
  · exact (false_of_triWit hadj h3 hw).elim
  · exact (false_of_indep3Wit hadj h3c hw).elim
  · obtain ⟨e, he⟩ := perm_of_isoWit hadj hw
    refine ⟨⟨nib (w / 4) 0, hc⟩, e, ?_⟩
    exact adj_iff_of_lt_iff (G := G.comap e) (G4_sym _) (G4_irr _) he

private lemma classify_fin5 (G : SimpleGraph (Fin 5))
    (h3 : G.CliqueFree 3) (h3c : Gᶜ.CliqueFree 3) :
    ∃ e : Equiv.Perm (Fin 5),
      ∀ i j : Fin 5, G.Adj (e i) (e j) ↔ rowAdj C5Rows i.val j.val = true := by
  have hd : ∀ v : Fin 5, G.degree v = 2 := fun v =>
    le_antisymm (Nat.lt_succ_iff.mp (deg_lt_of_free h3 h3c v)) (deg_ge_two_of_33_five h3 h3c v)
  obtain ⟨e1, _, he1⟩ := relabel_split (n := 5) (d := 2) (r := 2) rfl G 0 (hd 0)
  let G1 := G.comap e1
  have ⟨h3_1, h3c_1⟩ := comap_perm_free e1 h3 h3c
  have hd1 : ∀ v : Fin 5, G1.degree v = 2 := fun v =>
    le_antisymm (Nat.lt_succ_iff.mp (deg_lt_of_free h3_1 h3c_1 v)) (deg_ge_two_of_33_five h3_1 h3c_1 v)
  have a01 : G1.Adj 0 1 := (he1 1).mpr (by decide)
  have a02 : G1.Adj 0 2 := (he1 2).mpr (by decide)
  have na03 : ¬G1.Adj 0 3 := fun h => by have := (he1 3).mp h; omega
  have na04 : ¬G1.Adj 0 4 := fun h => by have := (he1 4).mp h; omega
  have na12 : ¬G1.Adj 1 2 := fun h => not_tri_of_cliqueFree h3_1 a01 a02 h
  have a34 : G1.Adj 3 4 := by
    by_contra h
    exact not_indep3_of_cliqueFree h3c_1 (a := 0) (b := 3) (c := 4) (by decide) (by decide) na03 na04 h
  have h3_nbr : G1.Adj 3 1 ∨ G1.Adj 3 2 := by
    by_contra h
    push Not at h
    have hsub : G1.neighborFinset 3 ⊆ {4} := by
      intro x hx
      have hadj := (mem_neighborFinset G1 3 x).mp hx
      fin_cases x
      · exact (na03 hadj.symm).elim
      · exact (h.1 hadj).elim
      · exact (h.2 hadj).elim
      · exact (G1.irrefl hadj).elim
      · simp
    have := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, hd1 3, Finset.card_singleton] at this
    omega
  let sw : Equiv.Perm (Fin 5) := if G1.Adj 3 1 then Equiv.refl _ else Equiv.swap (1 : Fin 5) 2
  let G2 := G1.comap sw
  have ⟨h3_2, h3c_2⟩ := comap_perm_free sw h3_1 h3c_1
  have hd2 : ∀ v : Fin 5, G2.degree v = 2 := fun v =>
    le_antisymm (Nat.lt_succ_iff.mp (deg_lt_of_free h3_2 h3c_2 v)) (deg_ge_two_of_33_five h3_2 h3c_2 v)
  have hsw0 : Equiv.swap (1 : Fin 5) 2 0 = 0 := by decide
  have hsw1 : Equiv.swap (1 : Fin 5) 2 1 = 2 := by decide
  have hsw2 : Equiv.swap (1 : Fin 5) 2 2 = 1 := by decide
  have hsw3 : Equiv.swap (1 : Fin 5) 2 3 = 3 := by decide
  have hsw4 : Equiv.swap (1 : Fin 5) 2 4 = 4 := by decide
  have b01 : G2.Adj 0 1 := by
    dsimp [G2, sw]; split_ifs <;> simp [hsw0, hsw1, a01, a02]
  have b02 : G2.Adj 0 2 := by
    dsimp [G2, sw]; split_ifs <;> simp [hsw0, hsw2, a01, a02]
  have nb03 : ¬G2.Adj 0 3 := by
    dsimp [G2, sw]; split_ifs <;> simp [hsw0, hsw3, na03]
  have nb04 : ¬G2.Adj 0 4 := by
    dsimp [G2, sw]; split_ifs <;> simp [hsw0, hsw4, na04]
  have nb12 : ¬G2.Adj 1 2 := by
    dsimp [G2, sw]; split_ifs <;> simp [hsw1, hsw2, na12, G1.adj_comm]
  have b34 : G2.Adj 3 4 := by
    dsimp [G2, sw]; split_ifs <;> simp [hsw3, hsw4, a34]
  have b31 : G2.Adj 3 1 := by
    dsimp [G2, sw]; split_ifs with h
    · simpa using h
    · simpa [hsw3, hsw1] using h3_nbr.resolve_left h
  have nb32 : ¬G2.Adj 3 2 := by
    intro h32
    have hsub : ({1, 2, 4} : Finset (Fin 5)) ⊆ G2.neighborFinset 3 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, hd2 3] at this
    have hcard : ({1, 2, 4} : Finset (Fin 5)).card = 3 := by decide
    omega
  have nb41 : ¬G2.Adj 4 1 := fun h => not_tri_of_cliqueFree h3_2 b34 b31 h
  have b42 : G2.Adj 4 2 := by
    by_contra h
    have hsub : G2.neighborFinset 4 ⊆ {3} := by
      intro x hx
      have hadj := (mem_neighborFinset G2 4 x).mp hx
      fin_cases x
      · exact (nb04 hadj.symm).elim
      · exact (nb41 hadj).elim
      · exact (h hadj).elim
      · simp
      · exact (G2.irrefl hadj).elim
    have := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, hd2 4, Finset.card_singleton] at this
    omega
  -- Cycle is 0 - 1 - 3 - 4 - 2 - 0; map Fin 5 via [0, 1, 3, 4, 2]
  let cyc : Equiv.Perm (Fin 5) :=
    (Equiv.swap (3 : Fin 5) 4).trans (Equiv.swap (2 : Fin 5) 3)
  have hc0 : cyc 0 = 0 := by decide
  have hc1 : cyc 1 = 1 := by decide
  have hc2 : cyc 2 = 3 := by decide
  have hc3 : cyc 3 = 4 := by decide
  have hc4 : cyc 4 = 2 := by decide
  have b10 : G2.Adj 1 0 := b01.symm
  have b20 : G2.Adj 2 0 := b02.symm
  have b43 : G2.Adj 4 3 := b34.symm
  have b13 : G2.Adj 1 3 := b31.symm
  have b24 : G2.Adj 2 4 := b42.symm
  have nb30 : ¬G2.Adj 3 0 := fun h => nb03 h.symm
  have nb40 : ¬G2.Adj 4 0 := fun h => nb04 h.symm
  have nb21 : ¬G2.Adj 2 1 := fun h => nb12 h.symm
  have nb23 : ¬G2.Adj 2 3 := fun h => nb32 h.symm
  have nb14 : ¬G2.Adj 1 4 := fun h => nb41 h.symm
  refine ⟨cyc.trans (sw.trans e1), ?_⟩
  intro i j
  change G2.Adj (cyc i) (cyc j) ↔ rowAdj C5Rows i.val j.val = true
  fin_cases i <;> fin_cases j <;>
    simp [hc0, hc1, hc2, hc3, hc4, C5Rows, rowAdj, b01, b02, nb03, nb04, nb12, b34, b31, nb32,
      nb41, b42, b10, b20, b43, b13, b24, nb30, nb40, nb21, nb23, nb14] <;> decide

/- ## Section 5: Generic split-attachment adjacency builder -/

private def extAdj (d _r : ℕ) (uRows : List ℕ) (ss : List ℕ) (i j : ℕ) : Bool :=
  if i == 0 then decide (1 ≤ j) && decide (j ≤ d)
  else if j == 0 then decide (1 ≤ i) && decide (i ≤ d)
  else if i ≤ d then
    if j ≤ d then false
    else (ss.getD (i - 1) 0).testBit (j - 1 - d)
  else if j ≤ d then
    (ss.getD (j - 1) 0).testBit (i - 1 - d)
  else
    rowAdj uRows (i - 1 - d) (j - 1 - d)

private lemma extAdj_spec {n d r : ℕ} (hn : 1 + d + r = n)
    (G : SimpleGraph (Fin n)) (uRows : List ℕ)
    (h3 : G.CliqueFree 3)
    (h0 : ∀ i : Fin n, G.Adj ⟨0, by omega⟩ i ↔ 1 ≤ i.val ∧ i.val ≤ d)
    (hU : ∀ a b : Fin r, G.Adj ⟨1 + d + a.val, by omega⟩ ⟨1 + d + b.val, by omega⟩ ↔
      rowAdj uRows a.val b.val = true)
    (ss : List ℕ) (hss_len : ss.length = d)
    (hss : ∀ k : Fin d, ∀ a : Fin r,
      (ss.getD k.val 0).testBit a.val = decide (G.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + a.val, by omega⟩)) :
    ∀ i j : Fin n, G.Adj i j ↔ extAdj d r uRows ss i.val j.val = true := by
  intro i j
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi]
    simp only [extAdj, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    exact h0 j
  · by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj]
      simp only [extAdj, hi0, ↓reduceIte, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true]
      rw [G.adj_comm]
      exact h0 i
    · by_cases hid : i.val ≤ d
      · by_cases hjd : j.val ≤ d
        · simp only [extAdj, hi0, hj0, hid, hjd, ↓reduceIte, beq_iff_eq, Bool.false_eq_true,
            iff_false]
          intro hadj
          exact not_tri_of_cliqueFree h3 ((h0 i).mpr ⟨by omega, hid⟩) ((h0 j).mpr ⟨by omega, hjd⟩) hadj
        · simp only [extAdj, hi0, hj0, hid, hjd, ↓reduceIte, beq_iff_eq]
          let k : Fin d := ⟨i.val - 1, by omega⟩
          let a : Fin r := ⟨j.val - 1 - d, by omega⟩
          have hk := hss k a
          have hi_eq : (⟨1 + k.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [k]; omega)
          have hj_eq : (⟨1 + d + a.val, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [a]; omega)
          rw [hi_eq, hj_eq] at hk
          change G.Adj i j ↔ (ss.getD k.val 0).testBit a.val = true
          rw [hk, decide_eq_true_eq]
      · by_cases hjd : j.val ≤ d
        · simp only [extAdj, hi0, hj0, hid, hjd, ↓reduceIte, beq_iff_eq]
          let k : Fin d := ⟨j.val - 1, by omega⟩
          let a : Fin r := ⟨i.val - 1 - d, by omega⟩
          have hk := hss k a
          have hj_eq : (⟨1 + k.val, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [k]; omega)
          have hi_eq : (⟨1 + d + a.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [a]; omega)
          rw [hj_eq, hi_eq] at hk
          change G.Adj i j ↔ (ss.getD k.val 0).testBit a.val = true
          rw [hk, decide_eq_true_eq, G.adj_comm]
        · simp only [extAdj, hi0, hj0, hid, hjd, ↓reduceIte, beq_iff_eq]
          let a : Fin r := ⟨i.val - 1 - d, by omega⟩
          let b : Fin r := ⟨j.val - 1 - d, by omega⟩
          have hi_eq : (⟨1 + d + a.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [a]; omega)
          have hj_eq : (⟨1 + d + b.val, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [b]; omega)
          have hu := hU a b
          rw [hi_eq, hj_eq] at hu
          exact hu

private def isIndepMask (r : ℕ) (uRows : List ℕ) (s : ℕ) : Bool :=
  (List.range r).all fun a =>
    if s.testBit a then ((uRows.getD a 0) &&& s) == 0 else true

private lemma isIndepMask_of_triFree {n d r : ℕ} (hn : 1 + d + r = n)
    (G : SimpleGraph (Fin n)) (uRows : List ℕ) (h3 : G.CliqueFree 3)
    (hU : ∀ a b : Fin r, G.Adj ⟨1 + d + a.val, by omega⟩ ⟨1 + d + b.val, by omega⟩ ↔
      rowAdj uRows a.val b.val = true)
    (k : Fin d) :
    let s := bitsOf (fun a => if h : a < r then decide (G.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + a, by omega⟩) else false) r
    isIndepMask r uRows s = true := by
  intro s
  simp only [isIndepMask, List.all_eq_true, List.mem_range]
  intro a ha
  split_ifs with hta
  · simp only [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hb : b < r
    · by_cases htb : s.testBit b = true
      · have ha' : G.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + a, by omega⟩ := by
          have t1 := testBit_bitsOf (fun a => if h : a < r then decide (G.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + a, by omega⟩) else false) r a ha
          rw [dif_pos ha] at t1
          exact of_decide_eq_true (t1.symm.trans hta)
        have hb' : G.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + b, by omega⟩ := by
          have t1 := testBit_bitsOf (fun a => if h : a < r then decide (G.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + a, by omega⟩) else false) r b hb
          rw [dif_pos hb] at t1
          exact of_decide_eq_true (t1.symm.trans htb)
        have hna : ¬G.Adj ⟨1 + d + a, by omega⟩ ⟨1 + d + b, by omega⟩ :=
          fun h => not_tri_of_cliqueFree h3 ha' hb' h
        have hr := (hU ⟨a, ha⟩ ⟨b, hb⟩).not.mp hna
        simp only [rowAdj] at hr
        cases hbit : (uRows.getD a 0).testBit b
        · simp
        · exact (hr hbit).elim
      · simp [htb]
    · have hlt : s < 2 ^ r := bitsOf_lt _ r
      have hbf : s.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hbf]
  · rfl

private lemma deg_mid_eq_succ_popCount {n d r : ℕ} (hn : 1 + d + r = n)
    (G : SimpleGraph (Fin n)) (h3 : G.CliqueFree 3)
    (h0 : ∀ i : Fin n, G.Adj ⟨0, by omega⟩ i ↔ 1 ≤ i.val ∧ i.val ≤ d)
    (k : Fin d) :
    let f : ℕ → Bool := fun a => if h : a < r then decide (G.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + a, by omega⟩) else false
    G.degree ⟨1 + k.val, by omega⟩ = 1 + popCount (bitsOf f r) r := by
  intro f
  rw [popCount_bitsOf]
  have h1 : G.degree ⟨1 + k.val, by omega⟩ =
      ((Finset.univ : Finset (Fin n)).filter fun j => G.Adj ⟨1 + k.val, by omega⟩ j).card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext j; simp [mem_neighborFinset]
  rw [h1]
  have h0adj : G.Adj ⟨1 + k.val, by omega⟩ ⟨0, by omega⟩ :=
    ((h0 ⟨1 + k.val, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩).symm
  let emb : Fin r ↪ Fin n := ⟨fun a => ⟨1 + d + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hset : ((Finset.univ : Finset (Fin n)).filter fun j => G.Adj ⟨1 + k.val, by omega⟩ j) =
      insert ⟨0, by omega⟩ (((Finset.univ : Finset (Fin r)).filter fun a => f a.val = true).map emb) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    constructor
    · intro hj
      by_cases hj0 : j.val = 0
      · left; exact Fin.ext hj0
      · by_cases hjd : j.val ≤ d
        · exfalso
          exact not_tri_of_cliqueFree h3
            ((h0 ⟨1 + k.val, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩)
            ((h0 j).mpr ⟨by omega, hjd⟩) hj
        · right
          refine ⟨⟨j.val - 1 - d, by omega⟩, ?_, Fin.ext (by show 1 + d + (j.val - 1 - d) = j.val; omega)⟩
          simp only [f, dif_pos (show j.val - 1 - d < r by omega), decide_eq_true_eq]
          have hjeq : (⟨1 + d + (j.val - 1 - d), by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
          rwa [hjeq]
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact h0adj
      · simp only [f, dif_pos a.isLt, decide_eq_true_eq] at ha
        exact ha
  have hnotmem : (⟨0, by omega⟩ : Fin n) ∉ (((Finset.univ : Finset (Fin r)).filter fun a => f a.val = true).map emb) := by
    intro hm
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hm
    have := congrArg Fin.val ha; change 1 + d + a.val = 0 at this; omega
  rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_map]
  omega

private lemma deg_tail_eq {n d r : ℕ} (hn : 1 + d + r = n)
    (G : SimpleGraph (Fin n)) (uRows : List ℕ)
    (h0 : ∀ i : Fin n, G.Adj ⟨0, by omega⟩ i ↔ 1 ≤ i.val ∧ i.val ≤ d)
    (hU : ∀ a b : Fin r, G.Adj ⟨1 + d + a.val, by omega⟩ ⟨1 + d + b.val, by omega⟩ ↔
      rowAdj uRows a.val b.val = true)
    (ss : List ℕ)
    (hss : ∀ k : Fin d, ∀ a : Fin r,
      (ss.getD k.val 0).testBit a.val = decide (G.Adj ⟨1 + k.val, by omega⟩ ⟨1 + d + a.val, by omega⟩))
    (u : Fin r) :
    G.degree ⟨1 + d + u.val, by omega⟩ =
      ((Finset.univ : Finset (Fin r)).filter fun b => rowAdj uRows u.val b.val = true).card +
      ((Finset.univ : Finset (Fin d)).filter fun k => (ss.getD k.val 0).testBit u.val = true).card := by
  have h1 : G.degree ⟨1 + d + u.val, by omega⟩ =
      ((Finset.univ : Finset (Fin n)).filter fun j => G.Adj ⟨1 + d + u.val, by omega⟩ j).card := by
    rw [← card_neighborFinset_eq_degree]; congr 1; ext j; simp [mem_neighborFinset]
  rw [h1]
  let e1 : Fin r ↪ Fin n := ⟨fun b => ⟨1 + d + b.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let e2 : Fin d ↪ Fin n := ⟨fun k => ⟨1 + k.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin r)).filter fun b => rowAdj uRows u.val b.val = true).map e1)
      (((Finset.univ : Finset (Fin d)).filter fun k => (ss.getD k.val 0).testBit u.val = true).map e2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hx2
    have := congrArg Fin.val hk; change 1 + k.val = 1 + d + b.val at this; omega
  have hset : ((Finset.univ : Finset (Fin n)).filter fun j => G.Adj ⟨1 + d + u.val, by omega⟩ j) =
      (((Finset.univ : Finset (Fin r)).filter fun b => rowAdj uRows u.val b.val = true).map e1) ∪
      (((Finset.univ : Finset (Fin d)).filter fun k => (ss.getD k.val 0).testBit u.val = true).map e2) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
    constructor
    · intro hj
      by_cases hj0 : j.val = 0
      · exfalso
        have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj'] at hj
        have := (h0 ⟨1 + d + u.val, by omega⟩).mp hj.symm
        dsimp at this
        omega
      · by_cases hjd : j.val ≤ d
        · right
          refine ⟨⟨j.val - 1, by omega⟩, ?_, Fin.ext (by show 1 + (j.val - 1) = j.val; omega)⟩
          rw [hss ⟨j.val - 1, by omega⟩ u, decide_eq_true_eq]
          have hjeq : (⟨1 + (j.val - 1), by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
          rw [hjeq]; exact hj.symm
        · left
          refine ⟨⟨j.val - 1 - d, by omega⟩, ?_, Fin.ext (by show 1 + d + (j.val - 1 - d) = j.val; omega)⟩
          have hjeq : (⟨1 + d + (j.val - 1 - d), by omega⟩ : Fin n) = j := Fin.ext (by (try dsimp); omega)
          rw [← hU u ⟨j.val - 1 - d, by omega⟩]
          simpa [hjeq] using hj
    · rintro (⟨b, hb, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact (hU u b).mpr hb
      · rw [hss k u, decide_eq_true_eq] at hk
        exact hk.symm
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/- ## Section 6: Layer 3 — Classification of (3,4)-free graphs on Fin 8 and Fin 7 (degree sum 16) -/

private def is5_12 : List ℕ := [1, 2, 4, 5, 8, 9, 10, 16, 18, 20]
private def is5_2 : List ℕ := [5, 9, 10, 18, 20]

private def is4_2 : Fin 3 → List ℕ
  | 0 => [5, 6, 9, 10]
  | 1 => [5, 9, 10]
  | 2 => [5, 10]

private def is4_012 : Fin 3 → List ℕ
  | 0 => [0, 1, 2, 4, 5, 6, 8, 9, 10]
  | 1 => [0, 1, 2, 4, 5, 8, 9, 10]
  | 2 => [0, 1, 2, 4, 5, 8, 10]

private lemma mem_is5_12 (s : Fin 32) (hi : isIndepMask 5 C5Rows s.val = true)
    (hp : 1 ≤ popCount s.val 5 ∧ popCount s.val 5 ≤ 2) : s.val ∈ is5_12 := by
  revert s hi hp; decide +kernel

private lemma mem_is5_2 (s : Fin 32) (hi : isIndepMask 5 C5Rows s.val = true)
    (hp : popCount s.val 5 = 2) : s.val ∈ is5_2 := by
  revert s hi hp; decide +kernel

private lemma mem_is4_2 (c : Fin 3) (s : Fin 16) (hi : isIndepMask 4 (G4Rows c) s.val = true)
    (hp : popCount s.val 4 = 2) : s.val ∈ is4_2 c := by
  revert c s hi hp; decide +kernel

private lemma mem_is4_012 (c : Fin 3) (s : Fin 16) (hi : isIndepMask 4 (G4Rows c) s.val = true)
    (hp : popCount s.val 4 ≤ 2) : s.val ∈ is4_012 c := by
  revert c s hi hp; decide +kernel

private def checkWitU8 (adj : ℕ → ℕ → Bool) (w : ℕ) : Bool :=
  let tag := w % 4
  let body := w / 4
  if tag == 0 then checkIndep4Wit adj 8 body
  else if tag == 1 then
    let c := nib body 0
    if h : c < 3 then checkIsoWit adj (rowAdj (U8Rows ⟨c, h⟩)) 8 (body / 16)
    else false
  else false

private def all8A : List (ℕ × ℕ) :=
  is5_12.flatMap fun s1 =>
    is5_12.filterMap fun s2 => if s1 ≤ s2 then some (s1, s2) else none

private def wits8A : List ℕ := [
  102532, 119940, 102532, 102532, 118916, 118916, 119940, 102532, 124915581953, 102532,
  85124, 101508, 89616581633, 85124, 119940, 85124, 85124, 85124, 101508, 101508,
  102532, 118916, 118916, 107606213633, 101508, 101508, 101508, 102532, 118916, 118916,
  76660114437, 102532, 75645617157, 102532, 85124, 118916, 85124, 85124, 85124, 125910418433,
  118916, 119940, 106591700993, 125910418437, 124915581957, 85124, 85124, 85124, 89616581637, 85124,
  85124, 101508, 85124, 101508, 101508
]

private lemma ok8A :
    checkZip (fun p w => checkWitU8 (extAdj 2 5 C5Rows [p.1, p.2]) w) all8A wits8A = true := by
  decide +kernel

private def deg3Valid4 (c : Fin 3) (s1 s2 s3 : ℕ) : Bool :=
  (List.range 4).all fun u =>
    popCount ((G4Rows c).getD u 0) 4 +
      (if s1.testBit u then 1 else 0) +
      (if s2.testBit u then 1 else 0) +
      (if s3.testBit u then 1 else 0) == 3

private def all8B : List (Fin 3 × ℕ × ℕ × ℕ) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun c =>
    (is4_2 c).flatMap fun s1 =>
      (is4_2 c).flatMap fun s2 =>
        if s1 ≤ s2 then
          (is4_2 c).filterMap fun s3 =>
            if s2 ≤ s3 && deg3Valid4 c s1 s2 s3 then some (c, s1, s2, s3) else none
        else []

private def wits8B : List ℕ := [
  124915336201
]

private lemma ok8B :
    checkZip (fun t w => checkWitU8 (extAdj 3 4 (G4Rows t.1) [t.2.1, t.2.2.1, t.2.2.2]) w)
      all8B wits8B = true := by
  decide +kernel

private lemma U8_sym (c : Fin 3) (i j : Fin 8) :
    rowAdj (U8Rows c) i.val j.val = rowAdj (U8Rows c) j.val i.val := by
  revert c i j; decide +kernel

private lemma U8_irr (c : Fin 3) (i : Fin 8) : rowAdj (U8Rows c) i.val i.val = false := by
  revert c i; decide +kernel

private lemma popCount_G4 (c : Fin 3) (u : Fin 4) :
    ((Finset.univ : Finset (Fin 4)).filter fun b => rowAdj (G4Rows c) u.val b.val = true).card =
    popCount ((G4Rows c).getD u.val 0) 4 := by
  revert c u; decide +kernel

private lemma classify_fin8 (G : SimpleGraph (Fin 8))
    (h3 : G.CliqueFree 3) (h4c : Gᶜ.CliqueFree 4) :
    ∃ (c : Fin 3) (e : Equiv.Perm (Fin 8)),
      ∀ i j : Fin 8, G.Adj (e i) (e j) ↔ rowAdj (U8Rows c) i.val j.val = true := by
  have hle : ∀ v : Fin 8, G.degree v ≤ 3 := fun v => Nat.lt_succ_iff.mp (deg_lt_of_free h3 h4c v)
  have hge : ∀ v : Fin 8, 2 ≤ G.degree v := by
    intro v
    by_contra h
    push Not at h
    obtain ⟨f, hf⟩ := exists_nonNbr_emb (m := 6) G v (by omega)
    have ⟨h3', h3c'⟩ := comap_nonNbrs_free h3 h4c v f hf
    exact ramsey_3_3 h3' h3c'
  by_cases h2 : ∃ v0 : Fin 8, G.degree v0 = 2
  · obtain ⟨v0, hv0⟩ := h2
    obtain ⟨e1, _, he1⟩ := relabel_split (n := 8) (d := 2) (r := 5) rfl G v0 hv0
    let G1 := G.comap e1
    have ⟨h3_1, h4c_1⟩ := comap_perm_free e1 h3 h4c
    let emb : Fin 5 ↪ Fin 8 := ⟨fun a => ⟨3 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have ⟨hU3, hU3c⟩ := comap_nonNbrs_free h3_1 h4c_1 0 emb (fun a => by
      refine ⟨fun h => by have := congrArg Fin.val h; change 3 + a.val = 0 at this; omega,
        fun h => by have := (he1 ⟨3 + a.val, by omega⟩).mp h; dsimp at this; omega⟩)
    obtain ⟨τ, hτ⟩ := classify_fin5 (G1.comap emb) hU3 hU3c
    let key : Fin 2 → ℕ := fun k =>
      bitsOf (fun a => if h : a < 5 then decide (G1.Adj ⟨1 + k.val, by omega⟩ ⟨3 + (τ ⟨a, h⟩).val, by omega⟩) else false) 5
    let σ : Equiv.Perm (Fin 2) := Tuple.sort key
    let e2 := liftPerm (n := 8) (d := 2) (r := 5) rfl σ τ
    let G2 := G1.comap e2
    have ⟨h3_2, h4c_2⟩ := comap_perm_free e2 h3_1 h4c_1
    have h0_2 : ∀ i : Fin 8, G2.Adj 0 i ↔ 1 ≤ i.val ∧ i.val ≤ 2 := by
      intro i
      change G1.Adj (e2 ⟨0, by omega⟩) (e2 i) ↔ _
      rw [liftPerm_zero]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, liftPerm_zero]; simp
      · by_cases hi2 : i.val ≤ 2
        · have hi : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_mid (k := ⟨i.val - 1, by omega⟩)]
          exact (he1 _).trans ⟨fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · have hi : i = ⟨3 + (i.val - 3), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_tail (k := ⟨i.val - 3, by omega⟩)]
          exact (he1 _).trans ⟨fun h => by dsimp at h; omega, fun h => by dsimp at h; omega⟩
    have hU_2 : ∀ a b : Fin 5, G2.Adj ⟨3 + a.val, by omega⟩ ⟨3 + b.val, by omega⟩ ↔
        rowAdj C5Rows a.val b.val = true := by
      intro a b
      change G1.Adj (e2 ⟨3 + a.val, by omega⟩) (e2 ⟨3 + b.val, by omega⟩) ↔ _
      rw [liftPerm_tail, liftPerm_tail]
      exact hτ a b
    let s (k : Fin 2) : ℕ := bitsOf (fun a => if h : a < 5 then decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨3 + a, by omega⟩) else false) 5
    have hs_eq : ∀ k : Fin 2, s k = key (σ k) := by
      intro k
      dsimp only [s, key]
      congr 1; funext a; split_ifs with ha
      · change decide (G1.Adj (e2 ⟨1 + k.val, by omega⟩) (e2 ⟨3 + a, by omega⟩)) = _
        rw [liftPerm_mid (k := k), liftPerm_tail (k := ⟨a, ha⟩)]
      · rfl
    have hs_le : s 0 ≤ s 1 := by
      rw [hs_eq 0, hs_eq 1]; exact Tuple.monotone_sort key (by decide : (0 : Fin 2) ≤ 1)
    have hs_mem : ∀ k : Fin 2, s k ∈ is5_12 := by
      intro k
      have hdeg : G2.degree ⟨1 + k.val, by omega⟩ = 1 + popCount (s k) 5 :=
        deg_mid_eq_succ_popCount (n := 8) (d := 2) (r := 5) rfl G2 h3_2 h0_2 k
      have hdg_lo : 2 ≤ G2.degree ⟨1 + k.val, by omega⟩ := by
        have : G2.degree ⟨1 + k.val, by omega⟩ = G.degree (e1 (e2 ⟨1 + k.val, by omega⟩)) := by
          have hbi : (G2.neighborFinset ⟨1 + k.val, by omega⟩).card =
              (G.neighborFinset (e1 (e2 ⟨1 + k.val, by omega⟩))).card := by
            refine Finset.card_bij (fun x _ => e1 (e2 x)) ?_ ?_ ?_
            · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
            · intro x _ y _ h; exact e2.injective (e1.injective h)
            · intro y hy; refine ⟨e2.symm (e1.symm y), ?_, by simp⟩
              rw [mem_neighborFinset] at hy ⊢; simpa [G2, G1] using hy
          simpa only [card_neighborFinset_eq_degree] using hbi
        rw [this]; exact hge _
      have hdg_hi : G2.degree ⟨1 + k.val, by omega⟩ ≤ 3 := Nat.lt_succ_iff.mp (deg_lt_of_free h3_2 h4c_2 _)
      exact mem_is5_12 ⟨s k, bitsOf_lt _ 5⟩
        (isIndepMask_of_triFree (n := 8) (d := 2) (r := 5) rfl G2 C5Rows h3_2 hU_2 k)
        (by dsimp; omega)
    have hmem : (s 0, s 1) ∈ all8A := by
      simp only [all8A, List.mem_flatMap, List.mem_filterMap]
      exact ⟨s 0, hs_mem 0, s 1, hs_mem 1, by simp [hs_le]⟩
    obtain ⟨w, hw⟩ := exists_wit_of_checkZip ok8A hmem
    have hadj : ∀ i j : Fin 8, G2.Adj i j ↔ extAdj 2 5 C5Rows [s 0, s 1] i.val j.val = true := by
      apply extAdj_spec (n := 8) (d := 2) (r := 5) rfl G2 C5Rows h3_2 h0_2 hU_2 [s 0, s 1] rfl
      intro k a
      fin_cases k
      · change (s 0).testBit a.val = _; rw [testBit_bitsOf _ 5 a.val a.isLt, dif_pos a.isLt]; rfl
      · change (s 1).testBit a.val = _; rw [testBit_bitsOf _ 5 a.val a.isLt, dif_pos a.isLt]; rfl
    dsimp only [checkWitU8] at hw
    split_ifs at hw with h0w h1w hc
    · exact (false_of_indep4Wit hadj h4c_2 hw).elim
    · obtain ⟨e3, he3⟩ := perm_of_isoWit hadj hw
      refine ⟨⟨nib (w / 4) 0, hc⟩, e3.trans (e2.trans e1), ?_⟩
      exact adj_iff_of_lt_iff (G := G2.comap e3) (U8_sym _) (U8_irr _) he3
  · -- Case 8B: 3-regular on Fin 8
    push Not at h2
    have h3reg : ∀ v : Fin 8, G.degree v = 3 := fun v => by have := hle v; have := hge v; have := h2 v; omega
    obtain ⟨e1, _, he1⟩ := relabel_split (n := 8) (d := 3) (r := 4) rfl G 0 (h3reg 0)
    let G1 := G.comap e1
    have ⟨h3_1, h4c_1⟩ := comap_perm_free e1 h3 h4c
    let emb : Fin 4 ↪ Fin 8 := ⟨fun a => ⟨4 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have ⟨hU3, hU3c⟩ := comap_nonNbrs_free h3_1 h4c_1 0 emb (fun a => by
      refine ⟨fun h => by have := congrArg Fin.val h; change 4 + a.val = 0 at this; omega,
        fun h => by have := (he1 ⟨4 + a.val, by omega⟩).mp h; dsimp at this; omega⟩)
    obtain ⟨c4, τ, hτ⟩ := classify_fin4 (G1.comap emb) hU3 hU3c
    let key : Fin 3 → ℕ := fun k =>
      bitsOf (fun a => if h : a < 4 then decide (G1.Adj ⟨1 + k.val, by omega⟩ ⟨4 + (τ ⟨a, h⟩).val, by omega⟩) else false) 4
    let σ : Equiv.Perm (Fin 3) := Tuple.sort key
    let e2 := liftPerm (n := 8) (d := 3) (r := 4) rfl σ τ
    let G2 := G1.comap e2
    have ⟨h3_2, h4c_2⟩ := comap_perm_free e2 h3_1 h4c_1
    have hdeg2 : ∀ v : Fin 8, G2.degree v = 3 := by
      intro v
      have hbi : (G2.neighborFinset v).card = (G.neighborFinset (e1 (e2 v))).card := by
        refine Finset.card_bij (fun x _ => e1 (e2 x)) ?_ ?_ ?_
        · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
        · intro x _ y _ h; exact e2.injective (e1.injective h)
        · intro y hy; refine ⟨e2.symm (e1.symm y), ?_, by simp⟩
          rw [mem_neighborFinset] at hy ⊢; simpa [G2, G1] using hy
      simpa only [card_neighborFinset_eq_degree] using hbi.trans (by rw [card_neighborFinset_eq_degree]; exact h3reg _)
    have h0_2 : ∀ i : Fin 8, G2.Adj 0 i ↔ 1 ≤ i.val ∧ i.val ≤ 3 := by
      intro i
      change G1.Adj (e2 ⟨0, by omega⟩) (e2 i) ↔ _
      rw [liftPerm_zero]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, liftPerm_zero]; simp
      · by_cases hi3 : i.val ≤ 3
        · have hi : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_mid (k := ⟨i.val - 1, by omega⟩)]
          exact (he1 _).trans ⟨fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · have hi : i = ⟨4 + (i.val - 4), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_tail (k := ⟨i.val - 4, by omega⟩)]
          exact (he1 _).trans ⟨fun h => by dsimp at h; omega, fun h => by dsimp at h; omega⟩
    have hU_2 : ∀ a b : Fin 4, G2.Adj ⟨4 + a.val, by omega⟩ ⟨4 + b.val, by omega⟩ ↔
        rowAdj (G4Rows c4) a.val b.val = true := by
      intro a b
      change G1.Adj (e2 ⟨4 + a.val, by omega⟩) (e2 ⟨4 + b.val, by omega⟩) ↔ _
      rw [liftPerm_tail, liftPerm_tail]
      exact hτ a b
    let s (k : Fin 3) : ℕ := bitsOf (fun a => if h : a < 4 then decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨4 + a, by omega⟩) else false) 4
    have hs_eq : ∀ k : Fin 3, s k = key (σ k) := by
      intro k; dsimp only [s, key]; congr 1; funext a; split_ifs with ha
      · change decide (G1.Adj (e2 ⟨1 + k.val, by omega⟩) (e2 ⟨4 + a, by omega⟩)) = _
        rw [liftPerm_mid (k := k), liftPerm_tail (k := ⟨a, ha⟩)]
      · rfl
    have hs01 : s 0 ≤ s 1 := by rw [hs_eq 0, hs_eq 1]; exact Tuple.monotone_sort key (by decide : (0 : Fin 3) ≤ 1)
    have hs12 : s 1 ≤ s 2 := by rw [hs_eq 1, hs_eq 2]; exact Tuple.monotone_sort key (by decide : (1 : Fin 3) ≤ 2)
    have hs_mem : ∀ k : Fin 3, s k ∈ is4_2 c4 := by
      intro k
      have hdg : G2.degree ⟨1 + k.val, by omega⟩ = 1 + popCount (s k) 4 :=
        deg_mid_eq_succ_popCount (n := 8) (d := 3) (r := 4) rfl G2 h3_2 h0_2 k
      have h3k := hdeg2 ⟨1 + k.val, by omega⟩
      exact mem_is4_2 c4 ⟨s k, bitsOf_lt _ 4⟩
        (isIndepMask_of_triFree (n := 8) (d := 3) (r := 4) rfl G2 (G4Rows c4) h3_2 hU_2 k)
        (by dsimp; omega)
    have hss : ∀ k : Fin 3, ∀ a : Fin 4,
        ([s 0, s 1, s 2].getD k.val 0).testBit a.val = decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨4 + a.val, by omega⟩) := by
      intro k a; fin_cases k
      · change (s 0).testBit a.val = _; rw [testBit_bitsOf _ 4 a.val a.isLt, dif_pos a.isLt]; rfl
      · change (s 1).testBit a.val = _; rw [testBit_bitsOf _ 4 a.val a.isLt, dif_pos a.isLt]; rfl
      · change (s 2).testBit a.val = _; rw [testBit_bitsOf _ 4 a.val a.isLt, dif_pos a.isLt]; rfl
    have hdv : deg3Valid4 c4 (s 0) (s 1) (s 2) = true := by
      simp only [deg3Valid4, List.all_eq_true, List.mem_range, beq_iff_eq]
      intro u hu
      have hdt : G2.degree ⟨4 + u, by omega⟩ =
          ((Finset.univ : Finset (Fin 4)).filter fun b => rowAdj (G4Rows c4) u b.val = true).card +
          ((Finset.univ : Finset (Fin 3)).filter fun k => ([s 0, s 1, s 2].getD k.val 0).testBit u = true).card :=
        deg_tail_eq (n := 8) (d := 3) (r := 4) rfl G2 (G4Rows c4) h0_2 hU_2 [s 0, s 1, s 2] hss ⟨u, hu⟩
      rw [hdeg2 ⟨4 + u, by omega⟩, popCount_G4 c4 ⟨u, hu⟩] at hdt
      have hcnt : ((Finset.univ : Finset (Fin 3)).filter fun k => ([s 0, s 1, s 2].getD k.val 0).testBit u = true).card =
          (if (s 0).testBit u then 1 else 0) + (if (s 1).testBit u then 1 else 0) + (if (s 2).testBit u then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_three]; rfl
      rw [hcnt] at hdt; dsimp only at hdt
      cases h0b : (s 0).testBit u <;> cases h1b : (s 1).testBit u <;> cases h2b : (s 2).testBit u <;>
        simp only [h0b, h1b, h2b, Bool.false_eq_true, ↓reduceIte] at hdt ⊢ <;> omega
    have hmem : (c4, s 0, s 1, s 2) ∈ all8B := by
      simp only [all8B, List.mem_flatMap]
      refine ⟨c4, by fin_cases c4 <;> simp, s 0, hs_mem 0, s 1, hs_mem 1, ?_⟩
      rw [if_pos hs01]
      exact List.mem_filterMap.mpr ⟨s 2, hs_mem 2, by simp [hs12, hdv]⟩
    obtain ⟨w, hw⟩ := exists_wit_of_checkZip ok8B hmem
    have hadj : ∀ i j : Fin 8, G2.Adj i j ↔ extAdj 3 4 (G4Rows c4) [s 0, s 1, s 2] i.val j.val = true :=
      extAdj_spec (n := 8) (d := 3) (r := 4) rfl G2 (G4Rows c4) h3_2 h0_2 hU_2 [s 0, s 1, s 2] rfl hss
    dsimp only [checkWitU8] at hw
    split_ifs at hw with h0w h1w hc
    · exact (false_of_indep4Wit hadj h4c_2 hw).elim
    · obtain ⟨e3, he3⟩ := perm_of_isoWit hadj hw
      refine ⟨⟨nib (w / 4) 0, hc⟩, e3.trans (e2.trans e1), ?_⟩
      exact adj_iff_of_lt_iff (G := G2.comap e3) (U8_sym _) (U8_irr _) he3

/- ## Section 7: Classification of (3,4)-free graphs on Fin 7 with degree sum 16 -/

private def checkWitU7 (adj : ℕ → ℕ → Bool) (w : ℕ) : Bool :=
  let tag := w % 4
  let body := w / 4
  if tag == 0 then checkIndep4Wit adj 7 body
  else if tag == 1 then
    let c := nib body 0
    if h : c < 3 then checkIsoWit adj (rowAdj (U7Rows ⟨c, h⟩)) 7 (body / 16)
    else false
  else false

private def wits7A : List ℕ := [
  3645932545, 6661899265, 4455711745, 2438513665, 5580063745
]

private lemma ok7A :
    checkZip (fun s1 w => checkWitU7 (extAdj 1 5 C5Rows [s1]) w) is5_2 wits7A = true := by
  decide +kernel

private def sumDegG4 : Fin 3 → ℕ
  | 0 => 4
  | 1 => 6
  | 2 => 8

private def all7B : List (Fin 3 × ℕ × ℕ) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun c =>
    (is4_012 c).flatMap fun s1 =>
      (is4_012 c).filterMap fun s2 =>
        if s1 ≤ s2 && 4 + 2 * (popCount s1 4 + popCount s2 4) + sumDegG4 c == 16 then
          some (c, s1, s2)
        else none

private def wits7B : List ℕ := [
  102532, 218649985, 361254145, 4719412229, 101508, 3645932549, 361255105, 86148, 218650945, 85124,
  102532, 281318793, 6661899273, 3226506625, 1434519749, 85124, 102532, 1354844549, 6447993025, 3645917193,
  361009353, 85124, 102532, 85124, 102532, 6594805833, 102532, 4455710793, 85124, 3378053193,
  85124, 102532, 4455219273, 85124
]

private lemma ok7B :
    checkZip (fun t w => checkWitU7 (extAdj 2 4 (G4Rows t.1) [t.2.1, t.2.2]) w)
      all7B wits7B = true := by
  decide +kernel

private lemma U7_sym (c : Fin 3) (i j : Fin 7) :
    rowAdj (U7Rows c) i.val j.val = rowAdj (U7Rows c) j.val i.val := by
  revert c i j; decide +kernel

private lemma U7_irr (c : Fin 3) (i : Fin 7) : rowAdj (U7Rows c) i.val i.val = false := by
  revert c i; decide +kernel

private lemma sum_deg_C5 :
    ∑ u : Fin 5, ((Finset.univ : Finset (Fin 5)).filter fun b => rowAdj C5Rows u.val b.val = true).card = 10 := by
  decide +kernel

private lemma sum_deg_G4 (c : Fin 3) :
    ∑ u : Fin 4, ((Finset.univ : Finset (Fin 4)).filter fun b => rowAdj (G4Rows c) u.val b.val = true).card =
    sumDegG4 c := by
  revert c; decide +kernel

private lemma sum_deg_comap {n : ℕ} (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)) :
    ∑ v : Fin n, (G.comap e).degree v = ∑ v : Fin n, G.degree v := by
  have hdeg (v : Fin n) : (G.comap e).degree v = G.degree (e v) := by
    have hbi : ((G.comap e).neighborFinset v).card = (G.neighborFinset (e v)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
      · intro x _ y _ h; exact e.injective h
      · intro y hy; refine ⟨e.symm y, ?_, by simp⟩
        rw [mem_neighborFinset] at hy ⊢; simpa using hy
    simpa only [card_neighborFinset_eq_degree] using hbi
  simp_rw [hdeg]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma classify_fin7 (G : SimpleGraph (Fin 7))
    (h3 : G.CliqueFree 3) (h4c : Gᶜ.CliqueFree 4)
    (hsum : ∑ v : Fin 7, G.degree v = 16) :
    ∃ (c : Fin 3) (e : Equiv.Perm (Fin 7)),
      ∀ i j : Fin 7, G.Adj (e i) (e j) ↔ rowAdj (U7Rows c) i.val j.val = true := by
  have hle : ∀ v : Fin 7, G.degree v ≤ 3 := fun v => Nat.lt_succ_iff.mp (deg_lt_of_free h3 h4c v)
  have hge : ∀ v : Fin 7, 1 ≤ G.degree v := by
    intro v
    by_contra h
    push Not at h
    obtain ⟨f, hf⟩ := exists_nonNbr_emb (m := 6) G v (by omega)
    have ⟨h3', h3c'⟩ := comap_nonNbrs_free h3 h4c v f hf
    exact ramsey_3_3 h3' h3c'
  have hex : ∃ v0 : Fin 7, G.degree v0 ≤ 2 := by
    by_contra hall
    push Not at hall
    have hall3 : ∀ v : Fin 7, G.degree v = 3 := fun v => le_antisymm (hle v) (hall v)
    simp [hall3] at hsum
  obtain ⟨v0, hv0le⟩ := hex
  have hv0 : G.degree v0 = 1 ∨ G.degree v0 = 2 := by have := hge v0; omega
  rcases hv0 with hv1 | hv2
  · -- Case 7A: deg(v0) = 1
    obtain ⟨e1, _, he1⟩ := relabel_split (n := 7) (d := 1) (r := 5) rfl G v0 hv1
    let G1 := G.comap e1
    have ⟨h3_1, h4c_1⟩ := comap_perm_free e1 h3 h4c
    let emb : Fin 5 ↪ Fin 7 := ⟨fun a => ⟨2 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have ⟨hU3, hU3c⟩ := comap_nonNbrs_free h3_1 h4c_1 0 emb (fun a => by
      refine ⟨fun h => by have := congrArg Fin.val h; change 2 + a.val = 0 at this; omega,
        fun h => by have := (he1 ⟨2 + a.val, by omega⟩).mp h; dsimp at this; omega⟩)
    obtain ⟨τ, hτ⟩ := classify_fin5 (G1.comap emb) hU3 hU3c
    let e2 := liftPerm (n := 7) (d := 1) (r := 5) rfl (Equiv.refl (Fin 1)) τ
    let G2 := G1.comap e2
    have ⟨h3_2, h4c_2⟩ := comap_perm_free e2 h3_1 h4c_1
    have hsum2 : ∑ v : Fin 7, G2.degree v = 16 := by
      have hdeg (v : Fin 7) : G2.degree v = G.degree (e1 (e2 v)) := by
        have hbi : (G2.neighborFinset v).card = (G.neighborFinset (e1 (e2 v))).card := by
          refine Finset.card_bij (fun x _ => e1 (e2 x)) ?_ ?_ ?_
          · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
          · intro x _ y _ h; exact e2.injective (e1.injective h)
          · intro y hy; refine ⟨e2.symm (e1.symm y), ?_, by simp⟩
            rw [mem_neighborFinset] at hy ⊢; simpa [G2, G1] using hy
        simpa only [card_neighborFinset_eq_degree] using hbi
      simp_rw [hdeg]
      exact (Fintype.sum_equiv (e2.trans e1) _ _ (fun _ => rfl)).trans hsum
    have h0_2 : ∀ i : Fin 7, G2.Adj 0 i ↔ 1 ≤ i.val ∧ i.val ≤ 1 := by
      intro i; change G1.Adj (e2 ⟨0, by omega⟩) (e2 i) ↔ _; rw [liftPerm_zero]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, liftPerm_zero]; simp
      · by_cases hi1 : i.val ≤ 1
        · have hi : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_mid (k := ⟨i.val - 1, by omega⟩)]
          exact (he1 _).trans ⟨fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · have hi : i = ⟨2 + (i.val - 2), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_tail (k := ⟨i.val - 2, by omega⟩)]
          exact (he1 _).trans ⟨fun h => by dsimp at h; omega, fun h => by dsimp at h; omega⟩
    have hU_2 : ∀ a b : Fin 5, G2.Adj ⟨2 + a.val, by omega⟩ ⟨2 + b.val, by omega⟩ ↔
        rowAdj C5Rows a.val b.val = true := by
      intro a b; change G1.Adj (e2 ⟨2 + a.val, by omega⟩) (e2 ⟨2 + b.val, by omega⟩) ↔ _
      rw [liftPerm_tail, liftPerm_tail]; exact hτ a b
    let f1 : ℕ → Bool := fun a => if h : a < 5 then decide (G2.Adj 1 ⟨2 + a, by omega⟩) else false
    let s1 : ℕ := bitsOf f1 5
    have hss : ∀ k : Fin 1, ∀ a : Fin 5, ([s1].getD k.val 0).testBit a.val = decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨2 + a.val, by omega⟩) := by
      intro k a; fin_cases k
      change s1.testBit a.val = _; rw [testBit_bitsOf f1 5 a.val a.isLt]; simp [f1, a.isLt]
    have hdeg0 : G2.degree 0 = 1 := by
      rw [← card_neighborFinset_eq_degree]
      have : G2.neighborFinset 0 = {1} := by ext j; rw [mem_neighborFinset, h0_2 j]; fin_cases j <;> simp
      rw [this]; simp
    have hdeg1 : G2.degree 1 = 1 + popCount s1 5 :=
      deg_mid_eq_succ_popCount (n := 7) (d := 1) (r := 5) rfl G2 h3_2 h0_2 0
    have htail (u : Fin 5) : G2.degree ⟨2 + u.val, by omega⟩ =
        ((Finset.univ : Finset (Fin 5)).filter fun b => rowAdj C5Rows u.val b.val = true).card +
        ((Finset.univ : Finset (Fin 1)).filter fun k => ([s1].getD k.val 0).testBit u.val = true).card :=
      deg_tail_eq (n := 7) (d := 1) (r := 5) rfl G2 C5Rows h0_2 hU_2 [s1] hss u
    have hsum_tail : ∑ u : Fin 5, G2.degree ⟨2 + u.val, by omega⟩ = 10 + popCount s1 5 := by
      simp_rw [htail, Finset.sum_add_distrib, sum_deg_C5]
      congr 1
      rw [popCount_bitsOf]
      have hinner (u : Fin 5) :
          ((Finset.univ : Finset (Fin 1)).filter fun k => ([s1].getD k.val 0).testBit u.val = true).card =
          if f1 u.val = true then 1 else 0 := by
        rw [Finset.card_filter, Fin.sum_univ_one]
        change (if s1.testBit u.val = true then 1 else 0) = _
        rw [testBit_bitsOf f1 5 u.val u.isLt]
      simp_rw [hinner]
      exact (Finset.card_filter _ _).symm
    have hsplit_sum : ∑ v : Fin 7, G2.degree v = G2.degree 0 + G2.degree 1 + ∑ u : Fin 5, G2.degree ⟨2 + u.val, by omega⟩ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
      congr 1
    have hp2 : popCount s1 5 = 2 := by omega
    have hmem : s1 ∈ is5_2 := mem_is5_2 ⟨s1, bitsOf_lt f1 5⟩
      (isIndepMask_of_triFree (n := 7) (d := 1) (r := 5) rfl G2 C5Rows h3_2 hU_2 0) hp2
    obtain ⟨w, hw⟩ := exists_wit_of_checkZip ok7A hmem
    have hadj : ∀ i j : Fin 7, G2.Adj i j ↔ extAdj 1 5 C5Rows [s1] i.val j.val = true :=
      extAdj_spec (n := 7) (d := 1) (r := 5) rfl G2 C5Rows h3_2 h0_2 hU_2 [s1] rfl hss
    dsimp only [checkWitU7] at hw
    split_ifs at hw with h0w h1w hc
    · exact (false_of_indep4Wit hadj h4c_2 hw).elim
    · obtain ⟨e3, he3⟩ := perm_of_isoWit hadj hw
      refine ⟨⟨nib (w / 4) 0, hc⟩, e3.trans (e2.trans e1), ?_⟩
      exact adj_iff_of_lt_iff (G := G2.comap e3) (U7_sym _) (U7_irr _) he3
  · -- Case 7B: deg(v0) = 2
    obtain ⟨e1, _, he1⟩ := relabel_split (n := 7) (d := 2) (r := 4) rfl G v0 hv2
    let G1 := G.comap e1
    have ⟨h3_1, h4c_1⟩ := comap_perm_free e1 h3 h4c
    let emb : Fin 4 ↪ Fin 7 := ⟨fun a => ⟨3 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have ⟨hU3, hU3c⟩ := comap_nonNbrs_free h3_1 h4c_1 0 emb (fun a => by
      refine ⟨fun h => by have := congrArg Fin.val h; change 3 + a.val = 0 at this; omega,
        fun h => by have := (he1 ⟨3 + a.val, by omega⟩).mp h; dsimp at this; omega⟩)
    obtain ⟨c4, τ, hτ⟩ := classify_fin4 (G1.comap emb) hU3 hU3c
    let key : Fin 2 → ℕ := fun k =>
      bitsOf (fun a => if h : a < 4 then decide (G1.Adj ⟨1 + k.val, by omega⟩ ⟨3 + (τ ⟨a, h⟩).val, by omega⟩) else false) 4
    let σ : Equiv.Perm (Fin 2) := Tuple.sort key
    let e2 := liftPerm (n := 7) (d := 2) (r := 4) rfl σ τ
    let G2 := G1.comap e2
    have ⟨h3_2, h4c_2⟩ := comap_perm_free e2 h3_1 h4c_1
    have hsum2 : ∑ v : Fin 7, G2.degree v = 16 := by
      have hdeg (v : Fin 7) : G2.degree v = G.degree (e1 (e2 v)) := by
        have hbi : (G2.neighborFinset v).card = (G.neighborFinset (e1 (e2 v))).card := by
          refine Finset.card_bij (fun x _ => e1 (e2 x)) ?_ ?_ ?_
          · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
          · intro x _ y _ h; exact e2.injective (e1.injective h)
          · intro y hy; refine ⟨e2.symm (e1.symm y), ?_, by simp⟩
            rw [mem_neighborFinset] at hy ⊢; simpa [G2, G1] using hy
        simpa only [card_neighborFinset_eq_degree] using hbi
      simp_rw [hdeg]
      exact (Fintype.sum_equiv (e2.trans e1) _ _ (fun _ => rfl)).trans hsum
    have h0_2 : ∀ i : Fin 7, G2.Adj 0 i ↔ 1 ≤ i.val ∧ i.val ≤ 2 := by
      intro i; change G1.Adj (e2 ⟨0, by omega⟩) (e2 i) ↔ _; rw [liftPerm_zero]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, liftPerm_zero]; simp
      · by_cases hi2 : i.val ≤ 2
        · have hi : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_mid (k := ⟨i.val - 1, by omega⟩)]
          exact (he1 _).trans ⟨fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · have hi : i = ⟨3 + (i.val - 3), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_tail (k := ⟨i.val - 3, by omega⟩)]
          exact (he1 _).trans ⟨fun h => by dsimp at h; omega, fun h => by dsimp at h; omega⟩
    have hU_2 : ∀ a b : Fin 4, G2.Adj ⟨3 + a.val, by omega⟩ ⟨3 + b.val, by omega⟩ ↔
        rowAdj (G4Rows c4) a.val b.val = true := by
      intro a b; change G1.Adj (e2 ⟨3 + a.val, by omega⟩) (e2 ⟨3 + b.val, by omega⟩) ↔ _
      rw [liftPerm_tail, liftPerm_tail]; exact hτ a b
    let fn (k : Fin 2) : ℕ → Bool := fun a => if h : a < 4 then decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨3 + a, by omega⟩) else false
    let s (k : Fin 2) : ℕ := bitsOf (fn k) 4
    have hs_eq : ∀ k : Fin 2, s k = key (σ k) := by
      intro k; dsimp only [s, fn, key]; congr 1; funext a; split_ifs with ha
      · change decide (G1.Adj (e2 ⟨1 + k.val, by omega⟩) (e2 ⟨3 + a, by omega⟩)) = _
        rw [liftPerm_mid (k := k), liftPerm_tail (k := ⟨a, ha⟩)]
      · rfl
    have hs01 : s 0 ≤ s 1 := by rw [hs_eq 0, hs_eq 1]; exact Tuple.monotone_sort key (by decide : (0 : Fin 2) ≤ 1)
    have hs_mem : ∀ k : Fin 2, s k ∈ is4_012 c4 := by
      intro k
      have hdg : G2.degree ⟨1 + k.val, by omega⟩ = 1 + popCount (s k) 4 :=
        deg_mid_eq_succ_popCount (n := 7) (d := 2) (r := 4) rfl G2 h3_2 h0_2 k
      have hhi : G2.degree ⟨1 + k.val, by omega⟩ ≤ 3 := Nat.lt_succ_iff.mp (deg_lt_of_free h3_2 h4c_2 _)
      exact mem_is4_012 c4 ⟨s k, bitsOf_lt (fn k) 4⟩
        (isIndepMask_of_triFree (n := 7) (d := 2) (r := 4) rfl G2 (G4Rows c4) h3_2 hU_2 k) (by dsimp; omega)
    have hss : ∀ k : Fin 2, ∀ a : Fin 4,
        ([s 0, s 1].getD k.val 0).testBit a.val = decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨3 + a.val, by omega⟩) := by
      intro k a; fin_cases k
      · change (s 0).testBit a.val = _; rw [testBit_bitsOf (fn 0) 4 a.val a.isLt]; simp [fn, a.isLt]
      · change (s 1).testBit a.val = _; rw [testBit_bitsOf (fn 1) 4 a.val a.isLt]; simp [fn, a.isLt]
    have hdeg0 : G2.degree 0 = 2 := by
      rw [← card_neighborFinset_eq_degree]
      have : G2.neighborFinset 0 = {1, 2} := by ext j; rw [mem_neighborFinset, h0_2 j]; fin_cases j <;> simp
      rw [this]; decide
    have hd1 : G2.degree 1 = 1 + popCount (s 0) 4 :=
      deg_mid_eq_succ_popCount (n := 7) (d := 2) (r := 4) rfl G2 h3_2 h0_2 0
    have hd2 : G2.degree 2 = 1 + popCount (s 1) 4 :=
      deg_mid_eq_succ_popCount (n := 7) (d := 2) (r := 4) rfl G2 h3_2 h0_2 1
    have htail (u : Fin 4) : G2.degree ⟨3 + u.val, by omega⟩ =
        ((Finset.univ : Finset (Fin 4)).filter fun b => rowAdj (G4Rows c4) u.val b.val = true).card +
        ((Finset.univ : Finset (Fin 2)).filter fun k => ([s 0, s 1].getD k.val 0).testBit u.val = true).card :=
      deg_tail_eq (n := 7) (d := 2) (r := 4) rfl G2 (G4Rows c4) h0_2 hU_2 [s 0, s 1] hss u
    have hsum_tail : ∑ u : Fin 4, G2.degree ⟨3 + u.val, by omega⟩ =
        sumDegG4 c4 + popCount (s 0) 4 + popCount (s 1) 4 := by
      simp_rw [htail, Finset.sum_add_distrib, sum_deg_G4 c4]
      have hinner (u : Fin 4) :
          ((Finset.univ : Finset (Fin 2)).filter fun k => ([s 0, s 1].getD k.val 0).testBit u.val = true).card =
          (if fn 0 u.val = true then 1 else 0) + (if fn 1 u.val = true then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_two]
        change (if (s 0).testBit u.val = true then 1 else 0) + (if (s 1).testBit u.val = true then 1 else 0) = _
        rw [testBit_bitsOf (fn 0) 4 u.val u.isLt, testBit_bitsOf (fn 1) 4 u.val u.isLt]
      have hc0 : (∑ u : Fin 4, if fn 0 u.val = true then 1 else 0) =
          ((Finset.univ : Finset (Fin 4)).filter fun u => fn 0 u.val = true).card := (Finset.card_filter _ _).symm
      have hc1 : (∑ u : Fin 4, if fn 1 u.val = true then 1 else 0) =
          ((Finset.univ : Finset (Fin 4)).filter fun u => fn 1 u.val = true).card := (Finset.card_filter _ _).symm
      simp_rw [hinner, Finset.sum_add_distrib]
      dsimp only [s]
      rw [popCount_bitsOf, popCount_bitsOf, hc0, hc1]
      omega
    have hsplit_sum : ∑ v : Fin 7, G2.degree v =
        G2.degree 0 + G2.degree 1 + G2.degree 2 + ∑ u : Fin 4, G2.degree ⟨3 + u.val, by omega⟩ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc, ← add_assoc]
      congr 1
    have hsum_eq : 4 + 2 * (popCount (s 0) 4 + popCount (s 1) 4) + sumDegG4 c4 = 16 := by omega
    have hmem : (c4, s 0, s 1) ∈ all7B := by
      simp only [all7B, List.mem_flatMap, List.mem_filterMap]
      exact ⟨c4, by fin_cases c4 <;> simp, s 0, hs_mem 0, s 1, hs_mem 1, by simp [hs01, hsum_eq]⟩
    obtain ⟨w, hw⟩ := exists_wit_of_checkZip ok7B hmem
    have hadj : ∀ i j : Fin 7, G2.Adj i j ↔ extAdj 2 4 (G4Rows c4) [s 0, s 1] i.val j.val = true :=
      extAdj_spec (n := 7) (d := 2) (r := 4) rfl G2 (G4Rows c4) h3_2 h0_2 hU_2 [s 0, s 1] rfl hss
    dsimp only [checkWitU7] at hw
    split_ifs at hw with h0w h1w hc
    · exact (false_of_indep4Wit hadj h4c_2 hw).elim
    · obtain ⟨e3, he3⟩ := perm_of_isoWit hadj hw
      refine ⟨⟨nib (w / 4) 0, hc⟩, e3.trans (e2.trans e1), ?_⟩
      exact adj_iff_of_lt_iff (G := G2.comap e3) (U7_sym _) (U7_irr _) he3

/- ## Section 8: Layer 4 — Classification of (3,5)-free graphs on Fin 12 -/

private def is8_23 : Fin 3 → List ℕ
  | 0 => [6, 9, 12, 17, 18, 20, 22, 24, 25, 28, 33, 34, 36, 38, 40, 41, 44, 65, 66, 80, 81, 82, 129, 130, 160, 161, 162, 192, 193, 194]
  | 1 => [6, 9, 12, 17, 20, 24, 25, 28, 33, 34, 40, 41, 65, 66, 68, 70, 80, 81, 84, 129, 130, 160, 161, 162, 192, 193, 194]
  | 2 => [6, 10, 12, 14, 17, 20, 24, 28, 33, 34, 40, 42, 65, 68, 80, 81, 84, 129, 130, 160, 161, 162, 192, 193]

private def is7_3 : Fin 3 → List ℕ
  | 0 => [13, 21, 41, 81, 82, 97, 98]
  | 1 => [25, 28, 41, 81, 97, 98]
  | 2 => [14, 41, 44, 81, 82, 97]

private lemma mem_is8_23 (c : Fin 3) (s : Fin 256) (hi : isIndepMask 8 (U8Rows c) s.val = true)
    (hp : 2 ≤ popCount s.val 8 ∧ popCount s.val 8 ≤ 3) : s.val ∈ is8_23 c := by
  revert c s hi hp; decide +kernel

private lemma mem_is7_3 (c : Fin 3) (s : Fin 128) (hi : isIndepMask 7 (U7Rows c) s.val = true)
    (hp : popCount s.val 7 = 3) : s.val ∈ is7_3 c := by
  revert c s hi hp; decide +kernel

private def checkWit12 (adj : ℕ → ℕ → Bool) (w : ℕ) : Bool :=
  let tag := w % 4
  let body := w / 4
  if tag == 0 then checkIndep5Wit adj 12 body
  else if tag == 1 then
    let ti := nib body 0
    if ti < 12 then checkIsoWit adj (mask12Adj (masks12List.getD ti 0)) 12 (body / 16)
    else false
  else false

private def degValid8 (c : Fin 3) (s1 s2 s3 : ℕ) : Bool :=
  (List.range 8).all fun u =>
    let d := popCount ((U8Rows c).getD u 0) 8 +
      (if s1.testBit u then 1 else 0) +
      (if s2.testBit u then 1 else 0) +
      (if s3.testBit u then 1 else 0)
    decide (3 ≤ d) && decide (d ≤ 4)

private def all12A : List (Fin 3 × ℕ × ℕ × ℕ) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun c =>
    (is8_23 c).flatMap fun s1 =>
      (is8_23 c).flatMap fun s2 =>
        if s1 ≤ s2 then
          (is8_23 c).filterMap fun s3 =>
            if s2 ≤ s3 && degValid8 c s1 s2 s3 then some (c, s1, s2, s3) else none
        else []

private def wits12A : List ℕ := [
  3050628, 3050628, 3050628, 3050628, 2216132, 10652808739119753, 2216132, 3050628,
  3050628, 2478212, 3050628, 3035268, 3050628, 3050628, 2216132, 10652808739119777,
  2216132, 2478276, 9526891652409033, 2478276, 2216068, 2756740, 2478276, 9526891652409057,
  2478276, 2478212, 2216132, 6383218522736105, 2216132, 2478212, 3050628, 3050628,
  2462852, 3050628, 3050628, 3050628, 3050628, 2200772, 2200772, 10586838108545673,
  3050628, 3036292, 3050628, 3050628, 2200772, 2200772, 10586838108545697, 2200708,
  2462916, 2462916, 9460921021834953, 2757764, 2462916, 2462916, 9460921021834977, 2462852,
  2462852, 2200772, 2200772, 5257593494062505, 3050628, 3036292, 3050628, 3035268,
  2757764, 2756740, 3036292, 3035268, 1936516, 3050628, 1936516, 1936516,
  1936516, 3050628, 3050628, 3050628, 3050628, 3050628, 1936516, 1936516,
  1936516, 3050628, 3036292, 3050628, 3050628, 3050628, 3050628, 682942088512713,
  11838257022656105, 11506854275325537, 3050628, 3050628, 2462852, 3050628, 3050628, 2462852,
  3050628, 3036292, 1936516, 3050628, 1936516, 1936516, 1936516, 1936516,
  1936516, 1936516, 3050628, 3050628, 3050628, 3050628, 3050628, 1936516,
  1936516, 1936516, 1936516, 1936516, 1936516, 1936516, 1936516, 1936516,
  1936516, 1936516, 1936516, 1936516, 3052676, 3052676, 3052676, 3052676,
  3052676, 3050628, 3050628, 2462916, 2480324, 2462916, 2462916, 2480324,
  2462916, 2480324, 2216136, 1808206348583457, 2216136, 2462916, 2462916, 2480324,
  3052676, 3052676, 3052676, 3052676, 3052676, 3052676, 3052676, 3052676,
  3052676, 3052676, 3052676, 3052676, 3052676, 3052676, 3052676, 1936516,
  1936516, 1936516, 1936516, 1936516, 1936516, 1936516, 1936516, 1936516,
  1936516, 3050628, 1936516, 3050628, 3050628, 2478212, 3050628, 3050628,
  2478212, 3050628, 3035268, 3050628, 3050628, 3050628, 3050628, 683215959524553,
  11506579401874017, 11838240916789865, 3050628, 3035268, 1936516, 1936516, 3050628, 3050628,
  3050628, 3050628, 3050628, 1936516, 1936516, 1936516, 1936516, 1936516,
  1936516, 1936516, 1936516, 1936516, 1936516, 1936516, 1936516, 1936516,
  3050628, 1936516, 1936516, 1936516, 1936516, 1936516, 3050628, 3051652,
  3051652, 3051652, 3051652, 3051652, 3050628, 3051652, 3051652, 3051652,
  3051652, 3051652, 3051652, 3051652, 3051652, 3051652, 3051652, 2480324,
  2478276, 2478276, 2480324, 2478276, 2480324, 2478276, 2200776, 2200776,
  1808205345882657, 2478276, 2480324, 2478276, 3051652, 3051652, 3051652, 3051652,
  3051652, 1936516, 1936516, 1936516, 1936516, 1936516, 1936516, 1936516,
  1936516, 1936516, 3050628, 3036292, 3050628, 3052676, 3052676, 3052676,
  3052676, 3052676, 3050628, 3051652, 3051652, 3051652, 3051652, 3051652,
  3052676, 3052676, 3052676, 3052676, 3052676, 3036292, 2478212, 3036292,
  2478212, 3050628, 3035268, 3050628, 3050628, 10589124098592425, 1347033325261869, 2468792883892269,
  3050628, 3050628, 3050628, 3050628, 2200776, 2478276, 2478276, 2859064586846817,
  2478276, 2200776, 2478276, 2200776, 2200776, 2218184, 2478276, 2200776,
  2478276, 3050628, 3051652, 3051652, 3051652, 3051652, 3051652, 3051652,
  3051652, 3051652, 3051652, 3051652, 2200776, 2478276, 2478276, 9526891652409061,
  2478276, 2200776, 2478276, 2200776, 2200776, 10586564304380581, 2478276, 2200776,
  2478276, 2200776, 2200776, 2218184, 2478212, 2478212, 6382222085083617, 4117144603312749,
  6382222085083621, 2478212, 3050628, 3050628, 3052676, 3052676, 3052676, 3052676,
  3052676, 3051652, 3051652, 3051652, 3051652, 3051652, 3051652, 3051652,
  3051652, 3051652, 3051652, 2462852, 3035268, 2462852, 3035268, 3050628,
  3050628, 3052676, 3052676, 3052676, 3052676, 3052676, 3050628, 3050628,
  3050628, 2462916, 2216136, 2462916, 2462916, 2859063584146017, 2462916, 2216136,
  2216136, 2218184, 2216136, 2462916, 2462916, 2216136, 3052676, 3052676,
  3052676, 3052676, 3052676, 2462916, 2216136, 2462916, 2462916, 9460921021834981,
  2462916, 2216136, 2216136, 10652534934954661, 2216136, 2462916, 2462916, 2216136,
  2462852, 2216136, 2218184, 2216136, 2462852, 2462852, 5256339358111137, 5256339358111141,
  4117143534010989, 3050628, 3052676, 3052676, 3052676, 3052676, 3052676, 3051652,
  3051652, 3051652, 3051652, 3051652, 3036292, 3035268, 3036292, 3035268,
  1936516, 1936516, 1936516, 1936516, 2757764, 608192477709513, 13034250795769385, 12637135048810017,
  2200708, 2200708, 2757764, 1936516, 1936516, 1936516, 1936516, 1936516,
  1936516, 1936516, 1936516, 1936516, 1936516, 2216068, 2216068, 2756740,
  608466348721353, 12636860175358497, 13034234689903145, 2756740, 1936516, 1936516, 1936516, 1936516,
  1936516, 1936516, 1936516, 1936516, 1936516, 2757764, 2216132, 2216132,
  2757828, 2757828, 2756740, 9462949314105065, 1347034461901869, 2468794020532269, 2462920, 6448466654007777,
  2462920, 2216132, 2216132, 3066286297956909, 2216132, 2480328, 6448466654007781, 2756804,
  2756804, 2200772, 2200772, 2478280, 5322583927035297, 2480328, 5322583927035301, 2200772,
  2478280, 2200772, 2200772, 3066285228655149, 2756804, 2756804, 2757828, 2757828,
  3034244, 3034244, 3034244, 2216132, 380235281991777, 2477188, 2477188, 2477188,
  3034244, 3035268, 3034244, 2216132, 7109617371653213, 2215044, 2478276, 446753386711137,
  2215044, 2215044, 2756740, 2756740, 2756740, 379513742167145, 2478276, 8341221978696429,
  2216132, 10535297499032109, 2215044, 2477188, 2477188, 2215044, 2215044, 2215044,
  2215044, 2215044, 2477188, 2478212, 2477188, 2477188, 2216132, 6054909843676253,
  2477188, 2477188, 3034244, 2444420, 3034244, 1657988, 2724996, 2444420,
  3034244, 2444420, 2444420, 3036292, 2198660, 2968708, 2724996, 1657988,
  2968708, 1657988, 2198660, 2198660, 2758788, 2758788, 2758788, 2758788,
  2198660, 2198660, 2198660, 2444420, 3034244, 1657988, 2444420, 2198660,
  1657988, 2198660, 1657988, 2198660, 3034244, 3034244, 3034244, 3034244,
  2198660, 2198660, 2198660, 2198660, 2198660, 2444420, 2444420, 2444420,
  3036292, 3036292, 3036292, 3036292, 2444420, 2444420, 3036292, 3034244,
  3034244, 2725060, 2725060, 2725060, 2216136, 4537332462341197, 1657988, 3036292,
  1657988, 1657988, 3036292, 1657988, 1657988, 3036292, 3036292, 1657988,
  3036292, 1657988, 3036292, 2444420, 3036292, 3036292, 3036292, 3036292,
  2444420, 2444420, 3036292, 2444420, 3034244, 2444420, 2444420, 3036292,
  2968708, 3052676, 2968708, 2968708, 3052676, 3052676, 3052676, 2756740,
  2756740, 2756740, 2444420, 3034244, 2444420, 2444420, 2444420, 3036292,
  3036292, 3036292, 3036292, 2444420, 2444420, 3036292, 3034244, 3035268,
  3035268, 3035268, 2444420, 3035268, 2444420, 2444420, 3036292, 3036292,
  3036292, 3036292, 2444420, 2444420, 3036292, 1936516, 2968708, 2724996,
  1657988, 1936516, 1936516, 3036356, 1936516, 1936516, 1657988, 2724996,
  2968708, 2724996, 1657988, 1657988, 2724996, 2724996, 2968708, 2724996,
  1657988, 2724996, 1936516, 2444420, 2477188, 1936516, 1657988, 1936516,
  1657988, 1936516, 2477188, 1936516, 1936516, 1936516, 1936516, 1936516,
  2444420, 2477188, 3036292, 3036292, 3036292, 2444420, 2444420, 2477188,
  2477188, 2725060, 2725060, 2477188, 2477188, 2968708, 3052676, 3052676,
  3052676, 3052676, 3051652, 3051652, 2968708, 3051652, 2968708, 3052676,
  3052676, 3052676, 3052676, 2444420, 2477188, 2444420, 2477188, 3036292,
  3036292, 3036292, 2444420, 2444420, 2477188, 2477188, 2478212, 2477188,
  1657988, 2724996, 2968708, 2724996, 1657988, 1657988, 2724996, 3051652,
  3051652, 1657988, 3034244, 2444420, 3034244, 1657988, 3036292, 1657988,
  1657988, 3036292, 1657988, 1657988, 3036292, 3035268, 3035268, 3035268,
  2444420, 3035268, 2444420, 3035268, 3035268, 3035268, 2724996, 2968708,
  2724996, 1657988, 2724996, 3036356, 3036356, 2216136, 2218184, 3034244,
  2444420, 3034244, 3036292, 1657988, 3036292, 1657988, 3036292, 3034244,
  2725060, 2725060, 2725060, 2216136, 2218184, 2444420, 3036292, 3036292,
  3036292, 3036292, 2444420, 2444420, 3036292, 2725060, 2725060, 2725060,
  2216136, 3458607881293841, 2968708, 3052676, 3052676, 3052676, 3052676, 3051652,
  3051652, 2444420, 3034244, 2444420, 3036292, 3036292, 3036292, 3036292,
  2444420, 2444420, 3036292, 3035268, 3035268, 3035268, 1936516, 2968708,
  2215044, 1657988, 2968708, 1936516, 1657988, 1936516, 2215044, 1936516,
  1936516, 2218116, 1936516, 1936516, 1936516, 2968708, 2968708, 2215044,
  2215044, 2215044, 2215044, 2215044, 2478280, 4546080232279117, 2215044, 2215044,
  2215044, 1657988, 1936516, 1657988, 1657988, 1936516, 1936516, 1657988,
  1936516, 2725060, 2218180, 2218180, 2218180, 2218180, 1936516, 2215044,
  1936516, 1936516, 2218116, 1936516, 1936516, 1936516, 2216068, 2215044,
  2215044, 1936516, 1936516, 1936516, 1936516, 1936516, 2218180, 2218180,
  1657988, 2198660, 2968708, 534988127651945, 1657988, 1657988, 2968708, 1657988,
  2198660, 1657988, 1657988, 2198660, 533716809205857, 2198660, 2198660, 2968708,
  2725060, 665932209981537, 7284591597998829, 2725060, 6312898062733869, 1657988, 1657988, 1657988,
  2756804, 1657988, 1657988, 10926674177295773, 2725060, 8516889171891293, 2198660, 2968708,
  327541020476565, 1657988, 2968708, 2198660, 1657988, 2198660, 2216136, 2478280,
  11282238169271437, 2478280, 2198660, 2198660, 2198660, 2968708, 2968708, 2725060,
  2758852, 2216136, 11286684525546637, 2216136, 2478280, 3458607881293849, 2725060, 2216136,
  3458352208318489, 1657988, 2758852, 1657988, 1657988, 2478280, 2758852, 1657988,
  10925390720164241, 2725060, 2758852, 2478280, 3524920834074641, 2478280, 1936516, 1657988,
  1936516, 1936516, 1936516, 1936516, 2444420, 2215044, 2215044, 2215044,
  2215044, 2215044, 2215044, 2215044, 1657988, 1936516, 1657988, 1657988,
  1936516, 1936516, 1657988, 1936516, 2444420, 2477188, 3036292, 3036292,
  3036292, 2215044, 2215044, 1936516, 1936516, 1936516, 1936516, 1936516,
  2477188, 2478212, 2444420, 2478212, 2444420, 2477188, 3036292, 3036292,
  3036292, 2477188, 2478212, 2477188, 2216132, 2468791743320081, 3050628, 2756804,
  2477188, 3050628, 3034244, 3035268, 2690180, 3035268, 2428036, 3035268,
  3035332, 2215044, 2756740, 2952324, 2756740, 2755716, 2165892, 2756740,
  2215044, 2477188, 3035268, 3035268, 2756804, 3034244, 2722948, 1938632,
  3050628, 3034244, 3035268, 2690180, 3035268, 2428036, 3035268, 2758788,
  2758788, 2758788, 2198660, 2198660, 3035268, 2165892, 3035268, 3035268,
  3035268, 3035268, 2756804, 3035268, 3035268, 3035268, 3050628, 3036292,
  3036292, 3036292, 2444420, 2968708, 2755716, 1938632, 2756740, 2952324,
  2756740, 2755716, 2165892, 2756740, 3036292, 3036292, 3036292, 2444420,
  2428036, 3035268, 3035268, 3035268, 3036292, 3036292, 3036292, 2756804,
  1938632, 3035332, 1938632, 2756804, 3035268, 3035268, 3035268, 2756804,
  2479300, 1936516, 2968708, 2722948, 1657988, 2479300, 1938628, 2477188,
  1920132, 2479236, 2218184, 1920132, 3051652, 3051652, 3051652, 3051652,
  2968708, 3051652, 2690180, 3051652, 3051652, 3051652, 3051652, 3051652,
  3051652, 2477188, 1920132, 2479236, 2968708, 2722948, 1657988, 3051652,
  2952324, 2722948, 3051652, 3051652, 3036292, 1657988, 3036292, 2444420,
  2428036, 3035268, 3035268, 3035268, 2218184, 1938632, 3051652, 3051652,
  3051652, 3051652, 3036292, 3036292, 3036292, 2215044, 1936516, 2218180,
  2215044, 1936516, 2218180, 2198660, 2758852, 2165892, 1657988, 2756804,
  2756804, 2758852, 2756804, 2758852, 2758852, 2758852
]

private lemma ok12A :
    checkZip (fun t w => checkWit12 (extAdj 3 8 (U8Rows t.1) [t.2.1, t.2.2.1, t.2.2.2]) w)
      all12A wits12A = true := by
  decide +kernel

private def degValid7 (c : Fin 3) (s1 s2 s3 s4 : ℕ) : Bool :=
  (List.range 7).all fun u =>
    popCount ((U7Rows c).getD u 0) 7 +
      (if s1.testBit u then 1 else 0) +
      (if s2.testBit u then 1 else 0) +
      (if s3.testBit u then 1 else 0) +
      (if s4.testBit u then 1 else 0) == 4

private def all12B : List (Fin 3 × ℕ × ℕ × ℕ × ℕ) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun c =>
    (is7_3 c).flatMap fun s1 =>
      (is7_3 c).flatMap fun s2 =>
        if s1 ≤ s2 then
          (is7_3 c).flatMap fun s3 =>
            if s2 ≤ s3 then
              (is7_3 c).filterMap fun s4 =>
                if s3 ≤ s4 && degValid7 c s1 s2 s3 s4 then some (c, s1, s2, s3, s4) else none
            else []
        else []

private def wits12B : List ℕ := [
  3458076441990149, 4649671031952389, 3053700, 2468514982401025, 11613234111287429
]

private lemma ok12B :
    checkZip (fun t w => checkWit12 (extAdj 4 7 (U7Rows t.1) [t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]) w)
      all12B wits12B = true := by
  decide +kernel

private lemma popCount_U8 (c : Fin 3) (u : Fin 8) :
    ((Finset.univ : Finset (Fin 8)).filter fun b => rowAdj (U8Rows c) u.val b.val = true).card =
    popCount ((U8Rows c).getD u.val 0) 8 := by
  revert c u; decide +kernel

private lemma popCount_U7 (c : Fin 3) (u : Fin 7) :
    ((Finset.univ : Finset (Fin 7)).filter fun b => rowAdj (U7Rows c) u.val b.val = true).card =
    popCount ((U7Rows c).getD u.val 0) 7 := by
  revert c u; decide +kernel

private lemma mem_masks12_getD (ti : ℕ) (hti : ti < 12) :
    masks12List.getD ti 0 ∈
      [81824119529244544, 83749136873883520, 441793965366380288, 1300011169760347904] ++
      [1317453959662339840, 1318007976083785472, 1318025568269829888, 2317534552048994048] ++
      [2747636974580074240, 2783665771599038208, 3470315318630614784, 3606549207358572288] := by
  interval_cases ti <;> decide

private lemma finish_from_wit12 {A G2 : SimpleGraph (Fin 12)} {adj : ℕ → ℕ → Bool}
    {eAll : Equiv.Perm (Fin 12)} (hG2 : G2 = A.comap eAll)
    (hadj : ∀ i j : Fin 12, G2.Adj i j ↔ adj i.val j.val = true)
    (h5c : G2ᶜ.CliqueFree 5) {w : ℕ} (hw : checkWit12 adj w = true) :
    ∃ (m : ℕ) (e : Equiv.Perm (Fin 12)),
      m ∈ [81824119529244544, 83749136873883520, 441793965366380288, 1300011169760347904] ++
          [1317453959662339840, 1318007976083785472, 1318025568269829888, 2317534552048994048] ++
          [2747636974580074240, 2783665771599038208, 3470315318630614784, 3606549207358572288] ∧
      ∀ i j, i < j → (A.Adj (e i) (e j) ↔
        m.testBit (i.val * (23 - i.val) / 2 + (j.val - i.val - 1)) = true) := by
  dsimp only [checkWit12] at hw
  split_ifs at hw with h0w h1w hti
  · exact (false_of_indep5Wit hadj h5c hw).elim
  · obtain ⟨e3, he3⟩ := perm_of_isoWit hadj hw
    refine ⟨masks12List.getD (nib (w / 4) 0) 0, e3.trans eAll, mem_masks12_getD _ hti, ?_⟩
    intro i j hij
    have hlt : i.val < j.val := hij
    have hstep := he3 i j hij
    rw [hG2] at hstep
    simpa only [comap_adj, Equiv.trans_apply, mask12Adj, if_pos hlt] using hstep

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H3_R1.H1 := by
  intro A h3 h5c
  have hle : ∀ v : Fin 12, A.degree v ≤ 4 := fun v => Nat.lt_succ_iff.mp (deg_lt_of_free h3 h5c v)
  have hge : ∀ v : Fin 12, 3 ≤ A.degree v := by
    intro v
    by_contra h
    push Not at h
    obtain ⟨f, hf⟩ := exists_nonNbr_emb (m := 9) A v (by omega)
    have ⟨h3', h4c'⟩ := comap_nonNbrs_free h3 h5c v f hf
    exact ramsey_3_4 h3' h4c'
  by_cases h3v : ∃ v0 : Fin 12, A.degree v0 = 3
  · -- Case 12A: some vertex has degree 3
    obtain ⟨v0, hv0⟩ := h3v
    obtain ⟨e1, _, he1⟩ := relabel_split (n := 12) (d := 3) (r := 8) rfl A v0 hv0
    let G1 := A.comap e1
    have ⟨h3_1, h5c_1⟩ := comap_perm_free e1 h3 h5c
    let emb : Fin 8 ↪ Fin 12 := ⟨fun a => ⟨4 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have ⟨hU3, hU4c⟩ := comap_nonNbrs_free h3_1 h5c_1 0 emb (fun a => by
      refine ⟨fun h => by have := congrArg Fin.val h; change 4 + a.val = 0 at this; omega,
        fun h => by have := (he1 ⟨4 + a.val, by omega⟩).mp h; dsimp at this; omega⟩)
    obtain ⟨c8, τ, hτ⟩ := classify_fin8 (G1.comap emb) hU3 hU4c
    let key : Fin 3 → ℕ := fun k =>
      bitsOf (fun a => if h : a < 8 then decide (G1.Adj ⟨1 + k.val, by omega⟩ ⟨4 + (τ ⟨a, h⟩).val, by omega⟩) else false) 8
    let σ : Equiv.Perm (Fin 3) := Tuple.sort key
    let e2 := liftPerm (n := 12) (d := 3) (r := 8) rfl σ τ
    let G2 := G1.comap e2
    have hG2_eq : G2 = A.comap (e2.trans e1) := rfl
    have ⟨h3_2, h5c_2⟩ := comap_perm_free e2 h3_1 h5c_1
    have hdeg2_bounds : ∀ v : Fin 12, 3 ≤ G2.degree v ∧ G2.degree v ≤ 4 := by
      intro v
      have hbi : (G2.neighborFinset v).card = (A.neighborFinset (e1 (e2 v))).card := by
        refine Finset.card_bij (fun x _ => e1 (e2 x)) ?_ ?_ ?_
        · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
        · intro x _ y _ h; exact e2.injective (e1.injective h)
        · intro y hy; refine ⟨e2.symm (e1.symm y), ?_, by simp⟩
          rw [mem_neighborFinset] at hy ⊢; simpa [G2, G1] using hy
      have heq : G2.degree v = A.degree (e1 (e2 v)) := by
        simpa only [card_neighborFinset_eq_degree] using hbi
      rw [heq]; exact ⟨hge _, hle _⟩
    have h0_2 : ∀ i : Fin 12, G2.Adj 0 i ↔ 1 ≤ i.val ∧ i.val ≤ 3 := by
      intro i; change G1.Adj (e2 ⟨0, by omega⟩) (e2 i) ↔ _; rw [liftPerm_zero]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, liftPerm_zero]; simp
      · by_cases hi3 : i.val ≤ 3
        · have hi : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_mid (k := ⟨i.val - 1, by omega⟩)]
          exact (he1 _).trans ⟨fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · have hi : i = ⟨4 + (i.val - 4), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_tail (k := ⟨i.val - 4, by omega⟩)]
          exact (he1 _).trans ⟨fun h => by dsimp at h; omega, fun h => by dsimp at h; omega⟩
    have hU_2 : ∀ a b : Fin 8, G2.Adj ⟨4 + a.val, by omega⟩ ⟨4 + b.val, by omega⟩ ↔
        rowAdj (U8Rows c8) a.val b.val = true := by
      intro a b; change G1.Adj (e2 ⟨4 + a.val, by omega⟩) (e2 ⟨4 + b.val, by omega⟩) ↔ _
      rw [liftPerm_tail, liftPerm_tail]; exact hτ a b
    let s (k : Fin 3) : ℕ := bitsOf (fun a => if h : a < 8 then decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨4 + a, by omega⟩) else false) 8
    have hs_eq : ∀ k : Fin 3, s k = key (σ k) := by
      intro k; dsimp only [s, key]; congr 1; funext a; split_ifs with ha
      · change decide (G1.Adj (e2 ⟨1 + k.val, by omega⟩) (e2 ⟨4 + a, by omega⟩)) = _
        rw [liftPerm_mid (k := k), liftPerm_tail (k := ⟨a, ha⟩)]
      · rfl
    have hs01 : s 0 ≤ s 1 := by rw [hs_eq 0, hs_eq 1]; exact Tuple.monotone_sort key (by decide : (0 : Fin 3) ≤ 1)
    have hs12 : s 1 ≤ s 2 := by rw [hs_eq 1, hs_eq 2]; exact Tuple.monotone_sort key (by decide : (1 : Fin 3) ≤ 2)
    have hs_mem : ∀ k : Fin 3, s k ∈ is8_23 c8 := by
      intro k
      have hdg : G2.degree ⟨1 + k.val, by omega⟩ = 1 + popCount (s k) 8 :=
        deg_mid_eq_succ_popCount (n := 12) (d := 3) (r := 8) rfl G2 h3_2 h0_2 k
      have hbd := hdeg2_bounds ⟨1 + k.val, by omega⟩
      exact mem_is8_23 c8 ⟨s k, bitsOf_lt _ 8⟩
        (isIndepMask_of_triFree (n := 12) (d := 3) (r := 8) rfl G2 (U8Rows c8) h3_2 hU_2 k)
        (by dsimp; omega)
    have hss : ∀ k : Fin 3, ∀ a : Fin 8,
        ([s 0, s 1, s 2].getD k.val 0).testBit a.val = decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨4 + a.val, by omega⟩) := by
      intro k a; fin_cases k
      · change (s 0).testBit a.val = _; rw [testBit_bitsOf _ 8 a.val a.isLt, dif_pos a.isLt]; rfl
      · change (s 1).testBit a.val = _; rw [testBit_bitsOf _ 8 a.val a.isLt, dif_pos a.isLt]; rfl
      · change (s 2).testBit a.val = _; rw [testBit_bitsOf _ 8 a.val a.isLt, dif_pos a.isLt]; rfl
    have hdv : degValid8 c8 (s 0) (s 1) (s 2) = true := by
      simp only [degValid8, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true]
      intro u hu
      have hdt : G2.degree ⟨4 + u, by omega⟩ =
          ((Finset.univ : Finset (Fin 8)).filter fun b => rowAdj (U8Rows c8) u b.val = true).card +
          ((Finset.univ : Finset (Fin 3)).filter fun k => ([s 0, s 1, s 2].getD k.val 0).testBit u = true).card :=
        deg_tail_eq (n := 12) (d := 3) (r := 8) rfl G2 (U8Rows c8) h0_2 hU_2 [s 0, s 1, s 2] hss ⟨u, hu⟩
      rw [popCount_U8 c8 ⟨u, hu⟩] at hdt
      have hbd := hdeg2_bounds ⟨4 + u, by omega⟩
      have hcnt : ((Finset.univ : Finset (Fin 3)).filter fun k => ([s 0, s 1, s 2].getD k.val 0).testBit u = true).card =
          (if (s 0).testBit u then 1 else 0) + (if (s 1).testBit u then 1 else 0) + (if (s 2).testBit u then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_three]; rfl
      rw [hcnt] at hdt; dsimp only at hdt
      cases h0b : (s 0).testBit u <;> cases h1b : (s 1).testBit u <;> cases h2b : (s 2).testBit u <;>
        simp only [h0b, h1b, h2b, Bool.false_eq_true, ↓reduceIte] at hdt ⊢ <;> exact ⟨by omega, by omega⟩
    have hmem : (c8, s 0, s 1, s 2) ∈ all12A := by
      simp only [all12A, List.mem_flatMap]
      refine ⟨c8, by fin_cases c8 <;> simp, s 0, hs_mem 0, s 1, hs_mem 1, ?_⟩
      rw [if_pos hs01]
      exact List.mem_filterMap.mpr ⟨s 2, hs_mem 2, by simp [hs12, hdv]⟩
    obtain ⟨w, hw⟩ := exists_wit_of_checkZip ok12A hmem
    have hadj : ∀ i j : Fin 12, G2.Adj i j ↔ extAdj 3 8 (U8Rows c8) [s 0, s 1, s 2] i.val j.val = true :=
      extAdj_spec (n := 12) (d := 3) (r := 8) rfl G2 (U8Rows c8) h3_2 h0_2 hU_2 [s 0, s 1, s 2] rfl hss
    exact finish_from_wit12 hG2_eq hadj h5c_2 hw
  · -- Case 12B: A is 4-regular
    push Not at h3v
    have h4reg : ∀ v : Fin 12, A.degree v = 4 := fun v => by have := hle v; have := hge v; have := h3v v; omega
    obtain ⟨e1, _, he1⟩ := relabel_split (n := 12) (d := 4) (r := 7) rfl A 0 (h4reg 0)
    let G1 := A.comap e1
    have ⟨h3_1, h5c_1⟩ := comap_perm_free e1 h3 h5c
    have h4reg1 : ∀ v : Fin 12, G1.degree v = 4 := by
      intro v
      have hbi : (G1.neighborFinset v).card = (A.neighborFinset (e1 v)).card := by
        refine Finset.card_bij (fun x _ => e1 x) ?_ ?_ ?_
        · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
        · intro x _ y _ h; exact e1.injective h
        · intro y hy; refine ⟨e1.symm y, ?_, by simp⟩
          rw [mem_neighborFinset] at hy ⊢; simpa [G1] using hy
      simpa only [card_neighborFinset_eq_degree] using hbi.trans (by rw [card_neighborFinset_eq_degree]; exact h4reg _)
    let emb : Fin 7 ↪ Fin 12 := ⟨fun a => ⟨5 + a.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have ⟨hU3, hU4c⟩ := comap_nonNbrs_free h3_1 h5c_1 0 emb (fun a => by
      refine ⟨fun h => by have := congrArg Fin.val h; change 5 + a.val = 0 at this; omega,
        fun h => by have := (he1 ⟨5 + a.val, by omega⟩).mp h; dsimp at this; omega⟩)
    -- Double-count degree sum of G1.comap emb = 16
    have hsumU : ∑ u : Fin 7, (G1.comap emb).degree u = 16 := by
      have hcross (k : Fin 4) :
          ((Finset.univ : Finset (Fin 7)).filter fun u => G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩).card = 3 := by
        have h1 : G1.degree ⟨1 + k.val, by omega⟩ =
            ((Finset.univ : Finset (Fin 12)).filter fun j => G1.Adj ⟨1 + k.val, by omega⟩ j).card := by
          rw [← card_neighborFinset_eq_degree]; congr 1; ext j; simp [mem_neighborFinset]
        have h0k : G1.Adj ⟨1 + k.val, by omega⟩ 0 := ((he1 ⟨1 + k.val, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩).symm
        have hset : ((Finset.univ : Finset (Fin 12)).filter fun j => G1.Adj ⟨1 + k.val, by omega⟩ j) =
            insert 0 (((Finset.univ : Finset (Fin 7)).filter fun u => G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩).map emb) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
          constructor
          · intro hj
            by_cases hj0 : j.val = 0
            · left; exact Fin.ext hj0
            · by_cases hj4 : j.val ≤ 4
              · exfalso
                exact not_tri_of_cliqueFree h3_1
                  ((he1 ⟨1 + k.val, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩)
                  ((he1 j).mpr ⟨by omega, hj4⟩) hj
              · right
                refine ⟨⟨j.val - 5, by omega⟩, ?_, Fin.ext (by show 5 + (j.val - 5) = j.val; omega)⟩
                have hjeq : (⟨5 + (j.val - 5), by omega⟩ : Fin 12) = j := Fin.ext (by (try dsimp); omega)
                rwa [hjeq]
          · rintro (rfl | ⟨u, hu, rfl⟩)
            · exact h0k
            · exact hu
        have hnot0 : (0 : Fin 12) ∉ (((Finset.univ : Finset (Fin 7)).filter fun u => G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩).map emb) := by
          intro hm; obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hm; have := congrArg Fin.val hu; change 5 + u.val = 0 at this; omega
        have h4k := h4reg1 ⟨1 + k.val, by omega⟩
        rw [h1, hset, Finset.card_insert_of_notMem hnot0, Finset.card_map] at h4k
        omega
      have hdegU (u : Fin 7) :
          (G1.comap emb).degree u +
            ((Finset.univ : Finset (Fin 4)).filter fun k => G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩).card = 4 := by
        have h1 : G1.degree ⟨5 + u.val, by omega⟩ =
            ((Finset.univ : Finset (Fin 12)).filter fun j => G1.Adj ⟨5 + u.val, by omega⟩ j).card := by
          rw [← card_neighborFinset_eq_degree]; congr 1; ext j; simp [mem_neighborFinset]
        have h2 : (G1.comap emb).degree u =
            ((Finset.univ : Finset (Fin 7)).filter fun b => G1.Adj ⟨5 + u.val, by omega⟩ ⟨5 + b.val, by omega⟩).card := by
          rw [← card_neighborFinset_eq_degree]; congr 1; ext b; simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        let e2 : Fin 4 ↪ Fin 12 := ⟨fun k => ⟨1 + k.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hdisj : Disjoint
            (((Finset.univ : Finset (Fin 7)).filter fun b => G1.Adj ⟨5 + u.val, by omega⟩ ⟨5 + b.val, by omega⟩).map emb)
            (((Finset.univ : Finset (Fin 4)).filter fun k => G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩).map e2) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx1
          obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hx2
          have := congrArg Fin.val hk; change 1 + k.val = 5 + b.val at this; omega
        have hset : ((Finset.univ : Finset (Fin 12)).filter fun j => G1.Adj ⟨5 + u.val, by omega⟩ j) =
            (((Finset.univ : Finset (Fin 7)).filter fun b => G1.Adj ⟨5 + u.val, by omega⟩ ⟨5 + b.val, by omega⟩).map emb) ∪
            (((Finset.univ : Finset (Fin 4)).filter fun k => G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩).map e2) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
          constructor
          · intro hj
            by_cases hj0 : j.val = 0
            · exfalso; have hj' : j = 0 := Fin.ext hj0; rw [hj'] at hj
              have := (he1 ⟨5 + u.val, by omega⟩).mp hj.symm; dsimp at this; omega
            · by_cases hj4 : j.val ≤ 4
              · right; refine ⟨⟨j.val - 1, by omega⟩, ?_, Fin.ext (by show 1 + (j.val - 1) = j.val; omega)⟩
                have hjeq : (⟨1 + (j.val - 1), by omega⟩ : Fin 12) = j := Fin.ext (by (try dsimp); omega)
                rw [hjeq]; exact hj.symm
              · left; refine ⟨⟨j.val - 5, by omega⟩, ?_, Fin.ext (by show 5 + (j.val - 5) = j.val; omega)⟩
                have hjeq : (⟨5 + (j.val - 5), by omega⟩ : Fin 12) = j := Fin.ext (by (try dsimp); omega)
                rwa [hjeq]
          · rintro (⟨b, hb, rfl⟩ | ⟨k, hk, rfl⟩)
            · exact hb
            · exact hk.symm
        have h4u := h4reg1 ⟨5 + u.val, by omega⟩
        rw [h1, hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, ← h2] at h4u
        exact h4u
      have htot : ∑ u : Fin 7, ((G1.comap emb).degree u +
          ((Finset.univ : Finset (Fin 4)).filter fun k => G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩).card) = 28 := by
        simp [hdegU]
      rw [Finset.sum_add_distrib] at htot
      have hswap : ∑ u : Fin 7, ((Finset.univ : Finset (Fin 4)).filter fun k => G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩).card = 12 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hstep (k : Fin 4) : (∑ u : Fin 7, if G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + u.val, by omega⟩ then 1 else 0) = 3 :=
          (Finset.card_filter _ _).symm.trans (hcross k)
        simp [hstep]
      omega
    obtain ⟨c7, τ, hτ⟩ := classify_fin7 (G1.comap emb) hU3 hU4c hsumU
    let key : Fin 4 → ℕ := fun k =>
      bitsOf (fun a => if h : a < 7 then decide (G1.Adj ⟨1 + k.val, by omega⟩ ⟨5 + (τ ⟨a, h⟩).val, by omega⟩) else false) 7
    let σ : Equiv.Perm (Fin 4) := Tuple.sort key
    let e2 := liftPerm (n := 12) (d := 4) (r := 7) rfl σ τ
    let G2 := G1.comap e2
    have hG2_eq : G2 = A.comap (e2.trans e1) := rfl
    have ⟨h3_2, h5c_2⟩ := comap_perm_free e2 h3_1 h5c_1
    have h4reg2 : ∀ v : Fin 12, G2.degree v = 4 := by
      intro v
      have hbi : (G2.neighborFinset v).card = (G1.neighborFinset (e2 v)).card := by
        refine Finset.card_bij (fun x _ => e2 x) ?_ ?_ ?_
        · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
        · intro x _ y _ h; exact e2.injective h
        · intro y hy; refine ⟨e2.symm y, ?_, by simp⟩
          rw [mem_neighborFinset] at hy ⊢; simpa [G2] using hy
      simpa only [card_neighborFinset_eq_degree] using hbi.trans (by rw [card_neighborFinset_eq_degree]; exact h4reg1 _)
    have h0_2 : ∀ i : Fin 12, G2.Adj 0 i ↔ 1 ≤ i.val ∧ i.val ≤ 4 := by
      intro i; change G1.Adj (e2 ⟨0, by omega⟩) (e2 i) ↔ _; rw [liftPerm_zero]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, liftPerm_zero]; simp
      · by_cases hi4 : i.val ≤ 4
        · have hi : i = ⟨1 + (i.val - 1), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_mid (k := ⟨i.val - 1, by omega⟩)]
          exact (he1 _).trans ⟨fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩⟩
        · have hi : i = ⟨5 + (i.val - 5), by omega⟩ := Fin.ext (by (try dsimp); omega)
          rw [hi, liftPerm_tail (k := ⟨i.val - 5, by omega⟩)]
          exact (he1 _).trans ⟨fun h => by dsimp at h; omega, fun h => by dsimp at h; omega⟩
    have hU_2 : ∀ a b : Fin 7, G2.Adj ⟨5 + a.val, by omega⟩ ⟨5 + b.val, by omega⟩ ↔
        rowAdj (U7Rows c7) a.val b.val = true := by
      intro a b; change G1.Adj (e2 ⟨5 + a.val, by omega⟩) (e2 ⟨5 + b.val, by omega⟩) ↔ _
      rw [liftPerm_tail, liftPerm_tail]; exact hτ a b
    let s (k : Fin 4) : ℕ := bitsOf (fun a => if h : a < 7 then decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨5 + a, by omega⟩) else false) 7
    have hs_eq : ∀ k : Fin 4, s k = key (σ k) := by
      intro k; dsimp only [s, key]; congr 1; funext a; split_ifs with ha
      · change decide (G1.Adj (e2 ⟨1 + k.val, by omega⟩) (e2 ⟨5 + a, by omega⟩)) = _
        rw [liftPerm_mid (k := k), liftPerm_tail (k := ⟨a, ha⟩)]
      · rfl
    have hs01 : s 0 ≤ s 1 := by rw [hs_eq 0, hs_eq 1]; exact Tuple.monotone_sort key (by decide : (0 : Fin 4) ≤ 1)
    have hs12 : s 1 ≤ s 2 := by rw [hs_eq 1, hs_eq 2]; exact Tuple.monotone_sort key (by decide : (1 : Fin 4) ≤ 2)
    have hs23 : s 2 ≤ s 3 := by rw [hs_eq 2, hs_eq 3]; exact Tuple.monotone_sort key (by decide : (2 : Fin 4) ≤ 3)
    have hs_mem : ∀ k : Fin 4, s k ∈ is7_3 c7 := by
      intro k
      have hdg : G2.degree ⟨1 + k.val, by omega⟩ = 1 + popCount (s k) 7 :=
        deg_mid_eq_succ_popCount (n := 12) (d := 4) (r := 7) rfl G2 h3_2 h0_2 k
      have h4k := h4reg2 ⟨1 + k.val, by omega⟩
      exact mem_is7_3 c7 ⟨s k, bitsOf_lt _ 7⟩
        (isIndepMask_of_triFree (n := 12) (d := 4) (r := 7) rfl G2 (U7Rows c7) h3_2 hU_2 k)
        (by dsimp; omega)
    have hss : ∀ k : Fin 4, ∀ a : Fin 7,
        ([s 0, s 1, s 2, s 3].getD k.val 0).testBit a.val = decide (G2.Adj ⟨1 + k.val, by omega⟩ ⟨5 + a.val, by omega⟩) := by
      intro k a; fin_cases k
      · change (s 0).testBit a.val = _; rw [testBit_bitsOf _ 7 a.val a.isLt, dif_pos a.isLt]; rfl
      · change (s 1).testBit a.val = _; rw [testBit_bitsOf _ 7 a.val a.isLt, dif_pos a.isLt]; rfl
      · change (s 2).testBit a.val = _; rw [testBit_bitsOf _ 7 a.val a.isLt, dif_pos a.isLt]; rfl
      · change (s 3).testBit a.val = _; rw [testBit_bitsOf _ 7 a.val a.isLt, dif_pos a.isLt]; rfl
    have hdv : degValid7 c7 (s 0) (s 1) (s 2) (s 3) = true := by
      simp only [degValid7, List.all_eq_true, List.mem_range, beq_iff_eq]
      intro u hu
      have hdt : G2.degree ⟨5 + u, by omega⟩ =
          ((Finset.univ : Finset (Fin 7)).filter fun b => rowAdj (U7Rows c7) u b.val = true).card +
          ((Finset.univ : Finset (Fin 4)).filter fun k => ([s 0, s 1, s 2, s 3].getD k.val 0).testBit u = true).card :=
        deg_tail_eq (n := 12) (d := 4) (r := 7) rfl G2 (U7Rows c7) h0_2 hU_2 [s 0, s 1, s 2, s 3] hss ⟨u, hu⟩
      rw [h4reg2 ⟨5 + u, by omega⟩, popCount_U7 c7 ⟨u, hu⟩] at hdt
      have hcnt : ((Finset.univ : Finset (Fin 4)).filter fun k => ([s 0, s 1, s 2, s 3].getD k.val 0).testBit u = true).card =
          (if (s 0).testBit u then 1 else 0) + (if (s 1).testBit u then 1 else 0) +
          (if (s 2).testBit u then 1 else 0) + (if (s 3).testBit u then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_four]; rfl
      rw [hcnt] at hdt; dsimp only at hdt
      cases h0b : (s 0).testBit u <;> cases h1b : (s 1).testBit u <;>
        cases h2b : (s 2).testBit u <;> cases h3b : (s 3).testBit u <;>
        simp only [h0b, h1b, h2b, h3b, Bool.false_eq_true, ↓reduceIte] at hdt ⊢ <;> omega
    have hmem : (c7, s 0, s 1, s 2, s 3) ∈ all12B := by
      simp only [all12B, List.mem_flatMap]
      refine ⟨c7, by fin_cases c7 <;> simp, s 0, hs_mem 0, s 1, hs_mem 1, ?_⟩
      rw [if_pos hs01]
      refine List.mem_flatMap.mpr ⟨s 2, hs_mem 2, ?_⟩
      rw [if_pos hs12]
      exact List.mem_filterMap.mpr ⟨s 3, hs_mem 3, by simp [hs23, hdv]⟩
    obtain ⟨w, hw⟩ := exists_wit_of_checkZip ok12B hmem
    have hadj : ∀ i j : Fin 12, G2.Adj i j ↔ extAdj 4 7 (U7Rows c7) [s 0, s 1, s 2, s 3] i.val j.val = true :=
      extAdj_spec (n := 12) (d := 4) (r := 7) rfl G2 (U7Rows c7) h3_2 h0_2 hU_2 [s 0, s 1, s 2, s 3] rfl hss
    exact finish_from_wit12 hG2_eq hadj h5c_2 hw
