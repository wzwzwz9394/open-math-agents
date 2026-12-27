import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Util.TermReduce

-- Credit: @aliuyar1234 (four-state proof of Constant14.c14_ge_5.R1.H3, source of the table semantics)
-- Credit: @KevinBigham
-- Credit: @steveDOTdigital (BeaverBound finite-automata BB(3) decider tree from proofs/BusyBeaver.BB_3.lean)
-- Credit: Blanchard et al. (arXiv:2509.12337), BB(5): the search in tree normal form and the deciders whose certificates are checked here

/-!
Five-state, two-symbol Turing machines that start with 1RB: one part of the search tree.

A partial table gives the moves for some pairs of state and scanned symbol: C1 = 0RB means that in state C on symbol 1 the machine writes 0, moves right and
goes to state B. This file covers every machine that extends one of 12 partial tables (about 5.9 million tables in the tree below them). All of them have
A0 = 1RB, B0 = 1LC, and further one of:
- B1 = 1RD, C1 = 0RB
- C1 = 1LB, 1RB, 0LC or 0RC
- C1 = 1LC, C0 = 0LA, 0RA, 1LA, 1RA, 0LB, 0RB or 1LB

Claim: if such a machine is still running after the number of steps in the hypothesis and extends none of the exceptions named there, then it has a certificate that it never halts:
finite automata for the two half tapes and a set of configurations that is closed under the moves.

Method. The machine runs on the blank tape until it needs a move that its table does not give; then the table is split by the possible values of that move. A table
is settled in one of these ways:
- its run repeats itself, up to a shift, within 63, 127, 255, 1,023, 4,095 or 8,191 steps (many tables run side by side in one large number);
- its run reaches the only missing move early, so the machine halts there, or it has no halting move at all;
- a pair of small automata, or one automaton for one half of the tape, describes a closed set of configurations;
- a finite graph of blocks of cells is closed under running the table through one block;
- the same with a late step: an accelerated run on tapes stored as runs of equal blocks, with shift rules that are checked too, gives the exact number of steps.
The certificates are computed while the file is read, by programs that need no proof. The kernel checks every one of them, and the theorems below show that these
checks suffice.
-/

namespace BeaverBound
/-- Codes (base 21) of the tables that the general part leaves open: exceptions of the step, and late halters, which are settled at the end. -/
def openC : List ℕ := [2460240730298, 3254435011094, 3254520776879, 3254520777215, 5637361027754, 15168721475594, 7231071246281, 79201549568, 3991414879817, 10345655252507, 10352860328798, 905993179274, 1246398913523, 4953039149423, 4915216290062, 5444736321116, 6802757081030, 6465953505341, 6806359239590, 7033296395756, 4953039149612, 7181671803839, 12096156386630, 4005566678744, 13655633512991]
end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev Key (n : ℕ) := Fin n × Symbol
abbrev MachineOf (n : ℕ) [NeZero n] := Machine Symbol (Fin n)

structure Move (n : ℕ) where
  state : Fin n
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Position (n : ℕ) where
  state : Fin n
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def start (n : ℕ) [NeZero n] : Position n := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  if a = 0 ∧ xs = [] then [] else a :: xs

def Position.move (c : Position n) (m : Move n) : Position n :=
  if m.left then ⟨m.state, c.ls.tail, c.ls.headI, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, c.rs.headI, c.rs.tail⟩

def Move.flip (m : Move n) : Move n := { m with left := !m.left }

def Position.flip (c : Position n) : Position n := ⟨c.state, c.rs, c.head, c.ls⟩

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
  · exact (ListBlank.cons_mk a xs).symm

def Position.view [NeZero n] (c : Position n) : Cfg Symbol (Fin n) :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start (n : ℕ) [NeZero n] : (start n).view = Machine.init [] := rfl

def Move.command (m : Move n) : Option (Option (Fin n) × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def ongoing [NeZero n] (M : MachineOf n) (k : Key n) : Option (Move n) :=
  match M k.1 k.2 with
  | some (some q, ⟨b, .left⟩) => some ⟨q, b, true⟩
  | some (some q, ⟨b, .right⟩) => some ⟨q, b, false⟩
  | _ => none

theorem ongoing_command [NeZero n] (M : MachineOf n) (k : Key n) (m : Move n)
    (h : ongoing M k = some m) : M k.1 k.2 = m.command := by
  rcases m with ⟨q, a, d⟩
  unfold ongoing at h
  split at h <;> simp_all [Move.command, Move.mk.injEq]

theorem step_move [NeZero n] (M : MachineOf n) (c : Position n) (m : Move n)
    (h : ongoing M (c.state, c.head) = some m) :
    M.step c.view = some (c.move m).view := by
  have he := ongoing_command M (c.state, c.head) m h
  change M c.state c.head = m.command at he
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push]

theorem step_stop [NeZero n] (M : MachineOf n) (c : Position n)
    (h : ongoing M (c.state, c.head) = none) : M.HaltsAfter c.view 1 := by
  unfold ongoing at h
  split at h
  all_goals try contradiction
  cases hc : M c.state c.head with
  | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
  | some pair =>
    obtain ⟨q, b, d⟩ := pair
    cases q with
    | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
    | some q => cases d <;> simp_all

theorem multi_succ_front [NeZero n] (M : MachineOf n) (c : Cfg Symbol (Fin n)) (k : ℕ) :
    M.multiStep c (k+1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

abbrev Program (n : ℕ) := List (Key n × Move n)

def Program.get : Program n → Key n → Option (Move n)
  | [], _ => none
  | (a, m) :: rest, k => if k = a then some m else Program.get rest k

def Program.flip (tb : Program n) : Program n := tb.map fun (k, m) => (k, m.flip)

theorem get_flip (tb : Program n) (k : Key n) : tb.flip.get k = (tb.get k).map Move.flip := by
  induction tb with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k', m⟩ := x
    by_cases h : k = k' <;> simp [Program.flip, Program.get, h] at ih ⊢
    exact ih

def Matches [NeZero n] (M : MachineOf n) (tb : Program n) : Prop :=
  ∀ k m, tb.get k = some m → ongoing M k = some m

theorem matches_add [NeZero n] {M : MachineOf n} {tb : Program n} {k : Key n} {m : Move n}
    (hm : Matches M tb) (h : ongoing M k = some m) : Matches M ((k, m) :: tb) := by
  intro k' m' hh
  by_cases e : k' = k
  · subst k'
    simp [Program.get] at hh
    simpa [← hh] using h
  · apply hm k' m'
    simpa [Program.get, e] using hh

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

structure Certificate (n : ℕ) where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate n) := Option (Fin n × Fin cert.dfa.size)

def nodeId (cert : Certificate n) : Node cert → ℕ
  | none => n * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edge (cert : Certificate n) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  match p with
  | none => q.isNone
  | some _ => decide (cert.edges / 2^((2 * nodeId cert p + a.val) *
      (n * cert.dfa.size + 1) + nodeId cert q) % 2 = 1)

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

def firstMissing (tb : Program n) : ℕ → Position n → Option (Key n)
  | 0, _ => none
  | fuel + 1, c =>
    match tb.get (c.state, c.head) with
    | none => some (c.state, c.head)
    | some m => firstMissing tb fuel (c.move m)

theorem firstMissing_stops [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) (fuel : ℕ) (c : Position n) {k : Key n}
    (h : firstMissing tb fuel c = some k) (halt : ongoing M k = none) : M.HaltsAfter c.view fuel := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases ht : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, ht] at h
      subst k
      exact Machine.multiStep_eq_none_mono (step_stop M c halt) (by omega)
    | some m =>
      have htail : firstMissing tb fuel (c.move m) = some k := by
        simpa [firstMissing, ht] using h
      unfold Machine.HaltsAfter
      rw [multi_succ_front, step_move M c m (hm _ _ ht), Option.bind_some]
      exact ih _ htail

def holes (tb : Program n) : Finset (Key n) :=
  Finset.univ.filter fun k => tb.get k = none

theorem missing_is_hole {tb : Program n} {c : Position n} {k : Key n} {fuel : ℕ}
    (h : firstMissing tb fuel c = some k) : k ∈ holes tb := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases he : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, he] at h
      subst k
      simp [holes, he]
    | some m =>
      exact ih (by simpa [firstMissing, he] using h)

theorem holes_add (tb : Program n) (k : Key n) (m : Move n) :
    holes ((k, m) :: tb) = (holes tb).erase k := by
  ext k'
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [Program.get]
  by_cases e : k' = k <;> simp [e]

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

section Symmetry

variable {n : ℕ} [NeZero n]

def orient (mirror : Bool) (d : Dir) : Dir :=
  if mirror then match d with
  | .left => .right
  | .right => .left
  else d

def orientTape (mirror : Bool) (t : Tape Symbol) : Tape Symbol :=
  if mirror then ⟨t.head, t.right, t.left⟩ else t

def orientCfg (e : Fin n ≃ Fin n) (mirror : Bool) (c : Cfg Symbol (Fin n)) : Cfg Symbol (Fin n) :=
  ⟨c.q.map e, orientTape mirror c.tape⟩

def reindex (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool) : MachineOf n :=
  fun q a => (M (e.symm q) a).map fun (s, b) => (s.map e, ⟨b.symbol, orient mirror b.dir⟩)

theorem reindex_step (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) : (reindex M e mirror).step (orientCfg e mirror c) =
      (M.step c).map (orientCfg e mirror) := by
  obtain ⟨q, ⟨a, l, r⟩⟩ := c
  cases q with
  | none => rfl
  | some p =>
    cases mirror <;>
      simp only [Machine.step, orientCfg, orientTape, Bool.false_eq_true, if_false, if_true,
        Option.map_some, reindex, Equiv.symm_apply_apply]
    all_goals
      cases h : M p a with
      | none => rfl
      | some entry =>
        rcases entry with ⟨p', b, d⟩
        cases d <;> rfl

theorem reindex_init (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (mirror : Bool) :
    orientCfg e mirror (Machine.init []) = Machine.init [] := by
  cases mirror <;> simpa [orientCfg, orientTape, Machine.init, Tape.mk₁, Tape.mk₂, Tape.mk']
    using h0

theorem reindex_multi (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) (k : ℕ) :
    (reindex M e mirror).multiStep (orientCfg e mirror c) k =
      (M.multiStep c k).map (orientCfg e mirror) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases he : M.multiStep c k with
    | none => rfl
    | some c' => exact reindex_step M e mirror c'

theorem reindex_haltsAfter (M : MachineOf n) (e : Fin n ≃ Fin n) (h0 : e 0 = 0)
    (mirror : Bool) (k : ℕ) : (reindex M e mirror).HaltsAfter (Machine.init []) k ↔
      M.HaltsAfter (Machine.init []) k := by
  unfold Machine.HaltsAfter
  conv_lhs => rw [← reindex_init e h0 mirror, reindex_multi]
  exact Option.map_eq_none_iff

end Symmetry

end BeaverBound


/-! What a leaf file needs instead of the ZFC core: a `BeaverBound` certificate that passes its checks gives the
finite two-sided automaton certificate of the slice hypotheses. Uses only the `BeaverBound` part of the core
(`Program`, `Matches`, `Certificate`, `firstMissing_stops`, `get_flip`). No set theory. -/

namespace BeaverBound

open Turing Turing.BusyBeaver

/-- The slice conclusion for a machine that starts in state 0. -/
def RegCert {n : ℕ} [NeZero n] (P : MachineOf n) : Prop :=
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin n → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- The same for a partial table. -/
def TabReg {n : ℕ} [NeZero n] (tb : Program n) : Prop :=
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin n → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ m, tb.get (q, a) = some m ∧
      (m.left = false ∧ (∀ a' r', g a' r' = r → S m.state a' (f m.write l) r') ∨
       m.left = true ∧ ∀ a' l', f a' l' = l → S m.state a' l' (g m.write r))

theorem regCert_of_tab {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} (hm : Matches M tb)
    (h : TabReg tb) : RegCert M := by
  obtain ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, hS⟩ := h
  refine ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, fun q a l r hq => ?_⟩
  obtain ⟨⟨t, b, left⟩, hget, h | h⟩ := hS q a l r hq
  · obtain ⟨rfl, h⟩ := h
    exact ⟨t, b, Or.inl ⟨ongoing_command M _ _ (hm _ _ hget), h⟩⟩
  · obtain ⟨rfl, h⟩ := h
    exact ⟨t, b, Or.inr ⟨ongoing_command M _ _ (hm _ _ hget), h⟩⟩

theorem tabReg_flip {n : ℕ} [NeZero n] {tb : Program n} (h : TabReg tb.flip) : TabReg tb := by
  obtain ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, hS⟩ := h
  refine ⟨R, L, iR, iL, r₀, l₀, g, f, fun q a l r => S q a r l, hg, hf, h0, fun q a l r hq => ?_⟩
  obtain ⟨m', hget, h⟩ := hS q a r l hq
  rw [get_flip] at hget
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hget
  refine ⟨m, hm, ?_⟩
  rcases m with ⟨t, b, left⟩
  cases left
  · exact Or.inl ⟨rfl, by simpa [Move.flip] using h⟩
  · exact Or.inr ⟨rfl, by simpa [Move.flip] using h⟩

/-- A table without missing entries. -/
theorem tabReg_full {n : ℕ} [NeZero n] {tb : Program n} (h : (holes tb).card = 0) : TabReg tb := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, (), (), fun _ _ => (), fun _ _ => (), fun _ _ _ _ => True,
    rfl, rfl, trivial, fun q a _ _ _ => ?_⟩
  have hne : tb.get (q, a) ≠ none := by
    intro hnone
    have hmem : (q, a) ∈ holes tb := by simp [holes, hnone]
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨m, hm, ?_⟩
  cases h : m.left
  · exact Or.inl ⟨rfl, fun _ _ _ => trivial⟩
  · exact Or.inr ⟨rfl, fun _ _ _ => trivial⟩

/-! The search layer with this conclusion, in place of `Upper`, `TreeBound` and `branch_bound`. -/

/-- `M` extends the table with code `c`: digit `2 q + a` in base 21 is 0 for a missing entry, or 1 + the entry. -/
def FitsC {n : ℕ} [NeZero n] (c : ℕ) (M : MachineOf n) : Prop :=
  ∀ (q : Fin n) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
    M q a = some (some (Fin.ofNat n (x / 4)), Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))

/-- Up to the names of the states, `M` extends a table of the list of exceptions. -/
def Excused {n : ℕ} [NeZero n] (M : MachineOf n) : Prop :=
  ∃ e : Fin n ≃ Fin n, e 0 = 0 ∧ ∃ c ∈ openC, FitsC c (reindex M e false)

def UpperR {n : ℕ} [NeZero n] (M : MachineOf n) (limit : ℕ) : Prop :=
  M.HaltsAfter (Machine.init []) limit ∨ RegCert M ∨ Excused M

abbrev TreeR {n : ℕ} [NeZero n] (limit : ℕ) (tb : Program n) : Prop :=
  ∀ M : MachineOf n, Matches M tb → UpperR M limit

theorem branchR {n : ℕ} [NeZero n] {limit : ℕ} {tb : Program n} {k : Key n}
    (h : firstMissing tb limit (start n) = some k)
    (children : ∀ m, TreeR limit ((k, m) :: tb)) : TreeR limit tb := by
  intro M hm
  cases hs : ongoing M k with
  | none =>
    left
    simpa only [view_start] using firstMissing_stops hm limit (start n) h hs
  | some m => exact children m M (matches_add hm hs)

theorem treeR_of_tab {n : ℕ} [NeZero n] {limit : ℕ} {tb : Program n} (h : TabReg tb) : TreeR limit tb :=
  fun _ hm => Or.inr (Or.inl (regCert_of_tab hm h))

end BeaverBound

/-! Numeric runs of a partial five-state table: tape halves as binary numbers, with a counter of left moves. -/

namespace BB5.Sem
open BeaverBound

/-- Every machine that extends the table halts in time or has a finite certificate. The limit leaves room for four
blank-writing first moves. -/
abbrev TB (tb : Program 5) : Prop := TreeR (n := 5) 47176865 tb

structure NC where
  q : Fin 5
  a : Symbol
  l : ℕ
  r : ℕ
  c : ℕ

def bit (n : ℕ) : Symbol := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

def mv (m : Move 5) (c : NC) : NC :=
  if m.left then ⟨m.state, bit c.l, c.l / 2, 2 * c.r + m.write.val, c.c + 1⟩
  else ⟨m.state, bit c.r, 2 * c.l + m.write.val, c.r / 2, c.c⟩

def nst (tb : Program 5) (c : NC) : Option NC := (tb.get (c.q, c.a)).map fun m => mv m c

def nrun (tb : Program 5) : ℕ → NC → Option NC
  | 0, c => some c
  | n+1, c => (nst tb c).bind (nrun tb n)

def nstart : NC := ⟨0, 0, 0, 0, 0⟩

theorem nrun_add (tb : Program 5) (i p : ℕ) (c : NC) :
    nrun tb (i+p) c = (nrun tb i c).bind (nrun tb p) := by
  induction i generalizing c with
  | zero => simp [nrun]
  | succ i ih =>
    rw [show i+1+p = (i+p)+1 by omega, nrun, nrun, Option.bind_assoc]
    congr 1
    funext d
    exact ih d

theorem nrun_succ (tb : Program 5) (i : ℕ) (c : NC) :
    nrun tb (i+1) c = (nrun tb i c).bind (nst tb) := by
  rw [nrun_add]
  congr 1
  funext d
  simp [nrun]

/-- Canonical digit list of a tape half, nearest cell first. -/
def canon (n : ℕ) : List Symbol := (Nat.digits 2 n).map bit

theorem canon_zero : canon 0 = [] := by simp [canon]

theorem canon_pos {n : ℕ} (h : 0 < n) : canon n = bit n :: canon (n/2) := by
  rw [canon, Nat.digits_def' (by decide) h, List.map_cons, canon]
  congr 1
  apply Fin.ext
  simp [bit]

theorem canon_push (w : Symbol) (n : ℕ) : push w (canon n) = canon (2*n + w.val) := by
  by_cases h : 0 < 2*n + w.val
  · rw [canon_pos h]
    have e1 : bit (2*n + w.val) = w := by
      apply Fin.ext
      have := w.isLt
      simp only [bit]
      omega
    have e2 : (2*n + w.val)/2 = n := by have := w.isLt; omega
    rw [e1, e2, push, if_neg]
    rintro ⟨rfl, hn⟩
    have : 0 < n := by simpa using h
    rw [canon_pos this] at hn
    cases hn
  · have hn : n = 0 := by omega
    have hw : w = 0 := Fin.ext (by have : w.val = 0 := by omega
                                   simpa using this)
    subst hn hw
    simp [canon_zero, push]

theorem canon_head (n : ℕ) : (canon n).headI = bit n := by
  by_cases h : 0 < n
  · rw [canon_pos h]; rfl
  · have : n = 0 := by omega
    subst this
    rw [canon_zero]; rfl

theorem canon_tail (n : ℕ) : (canon n).tail = canon (n/2) := by
  by_cases h : 0 < n
  · rw [canon_pos h]; rfl
  · have : n = 0 := by omega
    subst this
    simp [canon_zero]

/-! ### Halting side -/

def posOf (c : NC) : Position 5 := ⟨c.q, canon c.l, c.a, canon c.r⟩

theorem posOf_mv (m : Move 5) (c : NC) : (posOf c).move m = posOf (mv m c) := by
  unfold Position.move mv posOf
  cases m.left <;> simp [canon_push, canon_head, canon_tail]

theorem posOf_start : posOf nstart = start 5 := by
  simp [posOf, nstart, start, canon_zero]

theorem missing_of_none {tb : Program 5} (T : ℕ) (c : NC) (h : nrun tb T c = none) :
    ∃ k, firstMissing tb T (posOf c) = some k := by
  induction T generalizing c with
  | zero => simp [nrun] at h
  | succ T ih =>
    rw [firstMissing]
    cases e : tb.get ((posOf c).state, (posOf c).head) with
    | none => exact ⟨_, rfl⟩
    | some m =>
      have e' : tb.get (c.q, c.a) = some m := e
      rw [nrun, nst, e', Option.map_some, Option.bind_some] at h
      obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k, by simpa [posOf_mv] using hk⟩

/-- If the extended table visits the new key, the old table has it as its first missing entry. -/
theorem missing_of_visit {tb : Program 5} {h : Key 5} {m : Move 5} (hole : tb.get h = none)
    (j : ℕ) (c d : NC) (run : nrun ((h, m) :: tb) j c = some d) (at_h : (d.q, d.a) = h) :
    firstMissing tb (j+1) (posOf c) = some h := by
  induction j generalizing c with
  | zero =>
    have : c = d := by simpa [nrun] using run
    subst this
    have e : tb.get ((posOf c).state, (posOf c).head) = none := by
      change tb.get (c.q, c.a) = none
      rw [at_h, hole]
    rw [firstMissing, e]
    exact congrArg some at_h
  | succ j ih =>
    by_cases hc : (c.q, c.a) = h
    · have e : tb.get ((posOf c).state, (posOf c).head) = none := by
        change tb.get (c.q, c.a) = none
        rw [hc, hole]
      rw [firstMissing, e]
      exact congrArg some hc
    · have e : Program.get ((h, m) :: tb) (c.q, c.a) = tb.get (c.q, c.a) := by
        simp [Program.get, hc]
      rw [nrun, nst, e] at run
      cases g : tb.get (c.q, c.a) with
      | none => simp [g] at run
      | some m' =>
        rw [g, Option.map_some, Option.bind_some] at run
        have := ih _ run
        have g' : tb.get ((posOf c).state, (posOf c).head) = some m' := g
        rw [firstMissing, g']
        simpa [posOf_mv] using this

theorem firstMissing_mono {tb : Program 5} {T U : ℕ} (hTU : T ≤ U) (p : Position 5) {k : Key 5}
    (h : firstMissing tb T p = some k) : firstMissing tb U p = some k := by
  induction T generalizing U p with
  | zero => simp [firstMissing] at h
  | succ T ih =>
    obtain ⟨V, rfl⟩ : ∃ V, U = V+1 := ⟨U-1, by omega⟩
    rw [firstMissing] at h ⊢
    cases e : tb.get (p.state, p.head) with
    | none => simpa [e] using h
    | some m =>
      rw [e] at h
      exact ih (by omega) _ h

theorem full_table {tb : Program 5} (h : (holes tb).card = 0) : TB tb :=
  treeR_of_tab (tabReg_full h)

/-- With at most one open entry it is enough that the run gets stuck. -/
theorem stuck_sound {tb : Program 5} (cap : (holes tb).card ≤ 1) {T : ℕ} (hT : T ≤ 47176865)
    (h : nrun tb T nstart = none) : TB tb := by
  obtain ⟨k, hk⟩ := missing_of_none T nstart h
  rw [posOf_start] at hk
  have hk' := firstMissing_mono hT _ hk
  refine branchR hk' fun m => full_table ?_
  rw [holes_add, Finset.card_erase_of_mem (missing_is_hole hk)]
  omega

/-! ### Loops -/

theorem count_mono {tb : Program 5} (p : ℕ) (c d : NC) (h : nrun tb p c = some d) : c.c ≤ d.c := by
  induction p generalizing c with
  | zero => have : c = d := by simpa [nrun] using h
            subst this; exact le_rfl
  | succ p ih =>
    rw [nrun, nst] at h
    cases e : tb.get (c.q, c.a) with
    | none => simp [e] at h
    | some m =>
      rw [e, Option.map_some, Option.bind_some] at h
      refine le_trans ?_ (ih _ h)
      unfold mv
      split <;> simp

theorem flip_run {tb : Program 5} (p : ℕ) (c d : NC) (k : ℕ) (h : nrun tb p c = some d) :
    ∃ k', nrun tb.flip p ⟨c.q, c.a, c.r, c.l, k⟩ = some ⟨d.q, d.a, d.r, d.l, k'⟩ ∧ k' + d.c = k + c.c + p := by
  induction p generalizing c k with
  | zero =>
    have : c = d := by simpa [nrun] using h
    subst this
    exact ⟨k, rfl, by omega⟩
  | succ p ih =>
    rw [nrun, nst] at h
    cases e : tb.get (c.q, c.a) with
    | none => simp [e] at h
    | some m =>
      rw [e, Option.map_some, Option.bind_some] at h
      cases hl : m.left with
      | false =>
        have hm : mv m c = ⟨m.state, bit c.r, 2*c.l + m.write.val, c.r/2, c.c⟩ := by simp [mv, hl]
        rw [hm] at h
        obtain ⟨k', h1, h2⟩ := ih _ (k+1) h
        refine ⟨k', ?_, by simp only at h2; omega⟩
        rw [nrun, nst, get_flip]
        simp only [e, Option.map_some, Option.bind_some]
        simpa [mv, Move.flip, hl] using h1
      | true =>
        have hm : mv m c = ⟨m.state, bit c.l, c.l/2, 2*c.r + m.write.val, c.c+1⟩ := by simp [mv, hl]
        rw [hm] at h
        obtain ⟨k', h1, h2⟩ := ih _ k h
        refine ⟨k', ?_, by simp only at h2; omega⟩
        rw [nrun, nst, get_flip]
        simp only [e, Option.map_some, Option.bind_some]
        simpa [mv, Move.flip, hl] using h1

open Turing Turing.BusyBeaver


open BeaverBound

theorem mod_two_mul (x P : ℕ) : x % (2 * P) = x % 2 + 2 * (x / 2 % P) := Nat.mod_mul

theorem window_push {n w l : ℕ} (b : ℕ) (hb : b < 2) (h : w % 2 ^ n = l % 2 ^ n) :
    (2 * w + b) % 2 ^ (n + 1) = (2 * l + b) % 2 ^ (n + 1) := by
  rw [pow_succ', mod_two_mul, mod_two_mul, show (2 * w + b) / 2 = w by omega, show (2 * l + b) / 2 = l by omega, h]
  omega

theorem window_pop {n w l a : ℕ} (ha : a < 2) (h : (2 * w + a) % 2 ^ (n + 1) = l % 2 ^ (n + 1)) :
    a = l % 2 ∧ w % 2 ^ n = l / 2 % 2 ^ n := by
  rw [pow_succ', mod_two_mul, mod_two_mul, show (2 * w + a) / 2 = w by omega] at h
  omega

theorem window_weaken {m n w l : ℕ} (hmn : m ≤ n) (h : w % 2 ^ n = l % 2 ^ n) : w % 2 ^ m = l % 2 ^ m := by
  rw [← Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 hmn), h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hmn)]

theorem run_prefix {tb : Program 5} {c z : NC} : ∀ {p : ℕ}, nrun tb p c = some z → ∀ j ≤ p, ∃ d, nrun tb j c = some d := by
  intro p hz j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [nrun_add] at hz
  cases hd : nrun tb j c with
  | none => rw [hd] at hz; cases hz
  | some d => exact ⟨d, rfl⟩

theorem run_next {tb : Program 5} {c z d : NC} {p j : ℕ} (hz : nrun tb p c = some z) (hj : j < p)
    (hd : nrun tb j c = some d) : ∃ m, tb.get (d.q, d.a) = some m ∧ nrun tb (j + 1) c = some (mv m d) := by
  obtain ⟨e, he⟩ := run_prefix hz (j + 1) hj
  have he' := he
  rw [nrun_succ, hd, Option.bind_some, nst] at he
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨m, hm, he'⟩

/-- Left moves are counted by `c`: at most one per step, and never fewer later. -/
theorem run_count {tb : Program 5} {c : NC} : ∀ {j : ℕ} {d : NC}, nrun tb j c = some d → c.c ≤ d.c ∧ d.c ≤ c.c + j := by
  intro j
  induction j with
  | zero => intro d h; obtain rfl : c = d := by simpa [nrun] using h
            exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    intro d h
    rw [nrun_succ] at h
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hd
    have := ih he
    unfold mv
    split <;> simp only <;> omega

theorem right_bound {tb : Program 5} {c z : NC} {p : ℕ} (hz : nrun tb p c = some z) :
    ∃ M, ∀ j ≤ p, ∀ d, nrun tb j c = some d → d.r < M := by
  induction p generalizing z with
  | zero =>
    refine ⟨c.r + 1, fun j hj d hd => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain rfl : c = d := by simpa [nrun] using hd
    omega
  | succ p ih =>
    obtain ⟨y, hy⟩ := run_prefix hz p (by omega)
    obtain ⟨M, hM⟩ := ih hy
    refine ⟨M + z.r + 1, fun j hj d hd => ?_⟩
    rcases Nat.lt_or_ge p j with h | h
    · obtain rfl : j = p + 1 := by omega
      obtain rfl : z = d := Option.some.inj (hz.symm.trans hd)
      omega
    · have := hM j h d hd
      omega

theorem loop_tabReg {tb : Program 5} {i p h : ℕ} {s z : NC} (hp : 0 < p)
    (hs : nrun tb i nstart = some s) (hz : nrun tb p s = some z)
    (q : s.q = z.q) (a : s.a = z.a) (r : s.r = z.r) (l : s.l % 2^h = z.l % 2^h)
    (few : z.c - s.c ≤ h) (half : 2 * h ≤ p) : TabReg tb := by
  have hall : nrun tb (i + p) nstart = some z := by rw [nrun_add, hs, Option.bind_some, hz]
  obtain ⟨M, hM⟩ := right_bound hall
  have hM₀ : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hM 0 (by omega) nstart rfl)
  let H := h + i + p
  have hH : 0 < 2 ^ H := Nat.pow_pos (by decide)
  have hMs : ∀ j ≤ p, ∀ d, nrun tb j s = some d → d.r < M := fun j hj d hd =>
    hM (i + j) (by omega) d (by rw [nrun_add, hs, Option.bind_some, hd])
  have hc := run_count hz
  -- classes met by the run: before the loop, and in one period
  let S : Fin 5 → Fin 2 → Fin (2 ^ H) → Fin (M + 1) → Prop := fun q a w r =>
    (∃ j < i, ∃ d, nrun tb j nstart = some d ∧ d.q = q ∧ d.a = a ∧ d.r = r.val ∧ w.val % 2 ^ (H - j) = d.l % 2 ^ (H - j)) ∨
    ∃ j < p, ∃ d, nrun tb j s = some d ∧ d.q = q ∧ d.a = a ∧ d.r = r.val ∧
      ∃ n, n + 2 * d.c = h + j + 2 * s.c ∧ w.val % 2 ^ n = d.l % 2 ^ n
  -- entering the loop at its first configuration
  have enter : ∀ (w : Fin (2 ^ H)) (x : Fin (M + 1)), s.r = x.val → w.val % 2 ^ h = s.l % 2 ^ h → S s.q s.a w x :=
    fun w x hx hw => Or.inr ⟨0, hp, s, rfl, rfl, rfl, hx, h, by omega, hw⟩
  let f : Fin 2 → Fin (2 ^ H) → Fin (2 ^ H) := fun b w => ⟨(2 * w.val + b.val) % 2 ^ H, Nat.mod_lt _ hH⟩
  let g : Fin 2 → Fin (M + 1) → Fin (M + 1) := fun b x => ⟨min (2 * x.val + b.val) M, by omega⟩
  have bit_eq : ∀ (n : ℕ) (b : Fin 2), b.val = n % 2 → bit n = b := fun n b h => Fin.ext h.symm
  -- one step, for a target that accepts the new window
  have move : ∀ (d : NC) (m : Move 5) (w : Fin (2 ^ H)) (x : Fin (M + 1)) (n : ℕ), d.r = x.val → d.r < M → n ≤ H →
      (m.left = true → 0 < n ∧ (mv m d).r < M) → w.val % 2 ^ n = d.l % 2 ^ n →
      (∀ (w' : Fin (2 ^ H)) (x' : Fin (M + 1)), (mv m d).r = x'.val →
        (∀ k ≤ H, k ≤ (if m.left then n - 1 else n + 1) → w'.val % 2 ^ k = (mv m d).l % 2 ^ k) →
        S (mv m d).q (mv m d).a w' x') →
      (m.left = false ∧ (∀ a' x', g a' x' = x → S m.state a' (f m.write w) x') ∨
       m.left = true ∧ ∀ a' w', f a' w' = w → S m.state a' w' (g m.write x)) := by
    intro d m w x n hx hdM hn hleft hw good
    cases hdir : m.left with
    | false =>
      refine Or.inl ⟨rfl, fun a' x' hx' => ?_⟩
      have hm : mv m d = ⟨m.state, bit d.r, 2 * d.l + m.write.val, d.r / 2, d.c⟩ := by unfold mv; rw [hdir]; rfl
      have h1 : min (2 * x'.val + a'.val) M = x.val := congrArg Fin.val hx'
      have h2 : 2 * x'.val + a'.val = d.r := by omega
      have ha' := a'.isLt
      rw [hm, hdir] at good
      have h3 := good (f m.write w) x' (by simp only; omega) (by
        intro k hkH hk
        simp only [Bool.false_eq_true, if_false] at hk
        change (2 * w.val + m.write.val) % 2 ^ H % 2 ^ k = _
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hkH)]
        exact window_weaken hk (window_push _ m.write.isLt hw))
      simp only at h3
      rwa [bit_eq d.r a' (by omega)] at h3
    | true =>
      refine Or.inr ⟨rfl, fun a' w' hw' => ?_⟩
      obtain ⟨hn0, hrM⟩ := hleft hdir
      have hm : mv m d = ⟨m.state, bit d.l, d.l / 2, 2 * d.r + m.write.val, d.c + 1⟩ := by unfold mv; rw [hdir]; rfl
      rw [hm] at hrM
      simp only at hrM
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have h1 : (2 * w'.val + a'.val) % 2 ^ H = w.val := congrArg Fin.val hw'
      have h2 : (2 * w'.val + a'.val) % 2 ^ (n + 1) = d.l % 2 ^ (n + 1) := by
        rw [← hw, ← h1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]
      obtain ⟨h3, h4⟩ := window_pop a'.isLt h2
      rw [hm, hdir] at good
      have h5 := good w' (g m.write x) (by change 2 * d.r + m.write.val = min (2 * x.val + m.write.val) M; omega) (by
        intro k _ hk
        simp only [if_true, Nat.add_sub_cancel] at hk
        exact window_weaken hk h4)
      simp only at h5
      rwa [bit_eq d.l a' h3] at h5
  refine ⟨Fin (2 ^ H), Fin (M + 1), inferInstance, inferInstance, ⟨0, hH⟩, ⟨0, by omega⟩, f, g, S,
    Fin.ext (by simp [f]), Fin.ext (by simp [g]), ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl : nstart = s := by simpa [nrun] using hs
      exact enter _ _ rfl rfl
    · exact Or.inl ⟨0, hi, nstart, rfl, rfl, rfl, rfl, rfl⟩
  · rintro q₁ a₁ w x (⟨j, hj, d, hd, rfl, rfl, hx, hw⟩ | ⟨j, hj, d, hd, rfl, rfl, hx, n, hn, hw⟩)
    · -- before the loop
      obtain ⟨m, hget, hnext⟩ := run_next hs hj hd
      have hdM := hM j (by omega) d hd
      have hdM' := hM (j + 1) (by omega) _ hnext
      refine ⟨m, hget, move d m w x (H - j) hx hdM (by omega) (fun _ => ⟨by omega, hdM'⟩) hw ?_⟩
      intro w' x' hx' hw'
      rcases Nat.lt_or_ge (j + 1) i with hlt | hge
      · exact Or.inl ⟨j + 1, hlt, _, hnext, rfl, rfl, hx', hw' _ (by omega) (by split_ifs <;> omega)⟩
      · obtain rfl : j + 1 = i := by omega
        have he : mv m d = s := Option.some.inj (hnext.symm.trans hs)
        rw [he] at hx' hw' ⊢
        exact enter w' x' hx' (hw' h (by omega) (by split_ifs <;> omega))
    · -- inside one period
      obtain ⟨m, hget, hnext⟩ := run_next hz hj hd
      have hdM := hMs j (by omega) d hd
      have hdM' := hMs (j + 1) (by omega) _ hnext
      have hcd := run_count hd
      have hlater : (mv m d).c ≤ z.c := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ p by omega)
        rw [nrun_add, hnext, Option.bind_some] at hz
        exact (run_count hz).1
      have hcm : (mv m d).c = d.c + (if m.left then 1 else 0) := by unfold mv; split <;> simp
      rw [hcm] at hlater
      refine ⟨m, hget, move d m w x n hx hdM (by omega) (fun hl => ⟨?_, hdM'⟩) hw ?_⟩
      · rw [hl] at hlater
        simp only [if_true] at hlater
        omega
      intro w' x' hx' hw'
      rcases Nat.lt_or_ge (j + 1) p with hlt | hge
      · refine Or.inr ⟨j + 1, hlt, _, hnext, rfl, rfl, hx', if m.left then n - 1 else n + 1, ?_, ?_⟩
        · rw [hcm]
          split_ifs at hlater ⊢ <;> omega
        · exact hw' _ (by split_ifs <;> omega) le_rfl
      · obtain rfl : j + 1 = p := by omega
        have he : mv m d = z := Option.some.inj (hnext.symm.trans hz)
        have hzc := hcm
        rw [he] at hx' hw' hzc ⊢
        rw [← q, ← a]
        refine enter w' x' (r.trans hx') ?_
        rw [hw' h (by omega) (by split_ifs at hzc ⊢ <;> omega), l]

/-- The mirrored loop. -/
theorem loop_tabReg' {tb : Program 5} {i p h : ℕ} {s z : NC} (hp : 0 < p)
    (hs : nrun tb i nstart = some s) (hz : nrun tb p s = some z)
    (q : s.q = z.q) (a : s.a = z.a) (l : s.l = z.l) (r : s.r % 2^h = z.r % 2^h)
    (few : p ≤ h + (z.c - s.c)) (half : 2 * h ≤ p) : TabReg tb := by
  apply tabReg_flip
  obtain ⟨k1, f1, g1⟩ := flip_run i _ _ 0 hs
  obtain ⟨k2, f2, g2⟩ := flip_run p _ _ k1 hz
  have mono := count_mono p _ _ hz
  exact loop_tabReg hp f1 f2 q a l r (by simp only; omega) half

theorem loop_sound {tb : Program 5} {i p h : ℕ} {s z : NC} (hp : 0 < p)
    (hs : nrun tb i nstart = some s) (hz : nrun tb p s = some z)
    (q : s.q = z.q) (a : s.a = z.a) (r : s.r = z.r) (l : s.l % 2^h = z.l % 2^h)
    (few : z.c - s.c ≤ h) (half : 2 * h ≤ p) : TB tb := treeR_of_tab (loop_tabReg hp hs hz q a r l few half)

theorem loop_sound' {tb : Program 5} {i p h : ℕ} {s z : NC} (hp : 0 < p)
    (hs : nrun tb i nstart = some s) (hz : nrun tb p s = some z)
    (q : s.q = z.q) (a : s.a = z.a) (l : s.l = z.l) (r : s.r % 2^h = z.r % 2^h)
    (few : p ≤ h + (z.c - s.c)) (half : 2 * h ≤ p) : TB tb := treeR_of_tab (loop_tabReg' hp hs hz q a l r few half)

lemma reg_rename {P N : Machine (Fin 2) (Fin 5)} (e : Equiv.Perm (Fin 5)) (mirror : Bool) {s : Fin 5}
    (hN : ∀ q a, N (e q) a = (P q a).map fun (t, b) =>
      (t.map e, Stmt.write b.symbol (if mirror then (match b.dir with | .left => .right | .right => .left) else b.dir)))
    (h : ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S (e s) 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (N q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (N q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))) :
    ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S s 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r)) := by
  obtain ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, hS⟩ := h
  have back : ∀ q a t b (d : Dir), N (e q) a = some (some t, Stmt.write b d) →
      P q a = some (some (e.symm t), Stmt.write b
        (if mirror then (match d with | .left => .right | .right => .left) else d)) := by
    intro q a t b d h
    rw [hN] at h
    cases hp : P q a with
    | none => rw [hp] at h; cases h
    | some out =>
      obtain ⟨u, b', d'⟩ := out
      rw [hp] at h
      cases u with
      | none => simp at h
      | some u =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Stmt.write.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        cases mirror <;> cases d' <;> simp
  cases mirror with
  | false =>
    refine ⟨L, R, iL, iR, l₀, r₀, f, g, fun q a l r => S (e q) a l r, hf, hg, h0, ?_⟩
    intro q a l r hq
    obtain ⟨t, b, h | h⟩ := hS _ _ _ _ hq
    · exact ⟨e.symm t, b, Or.inl ⟨by simpa using back _ _ _ _ _ h.1, fun a' r' hr => by simpa using h.2 a' r' hr⟩⟩
    · exact ⟨e.symm t, b, Or.inr ⟨by simpa using back _ _ _ _ _ h.1, fun a' l' hl => by simpa using h.2 a' l' hl⟩⟩
  | true =>
    refine ⟨R, L, iR, iL, r₀, l₀, g, f, fun q a l r => S (e q) a r l, hg, hf, h0, ?_⟩
    intro q a l r hq
    obtain ⟨t, b, h | h⟩ := hS _ _ _ _ hq
    · exact ⟨e.symm t, b, Or.inr ⟨by simpa using back _ _ _ _ _ h.1, fun a' r' hr => by simpa using h.2 a' r' hr⟩⟩
    · exact ⟨e.symm t, b, Or.inl ⟨by simpa using back _ _ _ _ _ h.1, fun a' l' hl => by simpa using h.2 a' l' hl⟩⟩

theorem upperR_of_reindex {M : MachineOf 5} (e : Fin 5 ≃ Fin 5) (h0 : e 0 = 0) {limit : ℕ}
    (h : UpperR (reindex M e false) limit) : UpperR M limit := by
  rcases h with h | h | ⟨e', h0', c, hc, hf⟩
  · exact Or.inl ((reindex_haltsAfter M e h0 false limit).mp h)
  rotate_left
  · refine Or.inr (Or.inr ⟨e.trans e', by simp [h0, h0'], c, hc, ?_⟩)
    have h1 : reindex (reindex M e false) e' false = reindex M (e.trans e') false := by
      funext q a
      simp only [reindex, Equiv.symm_trans_apply, Option.map_map]
      congr 1
      funext x
      obtain ⟨u, y, d⟩ := x
      cases u <;> cases d <;> rfl
    rwa [h1] at hf
  · refine Or.inr (Or.inl <| reg_rename (P := M) (N := reindex M e false) e false (s := 0) ?_ (by rw [h0]; exact h))
    intro q a
    simp only [reindex, Equiv.symm_apply_apply]
    cases M q a with
    | none => rfl
    | some x => obtain ⟨u, b, d⟩ := x; cases d <;> rfl

/-! ### Exchanging two states that the table does not use -/

section Sym
variable (e : Fin 5 ≃ Fin 5)

def symKey (k : Key 5) : Key 5 := (e k.1, k.2)
def symMove (m : Move 5) : Move 5 := ⟨e m.state, m.write, m.left⟩

theorem sym_transport {M : MachineOf 5} {k : Key 5} {m : Move 5} (h : ongoing M k = some m) :
    ongoing (reindex M e false) (symKey e k) = some (symMove e m) := by
  have command := ongoing_command M k m h
  obtain ⟨q, a⟩ := k
  obtain ⟨s, w, d⟩ := m
  change M q a = (Move.mk s w d).command at command
  cases d <;> simp [ongoing, reindex, symKey, command, symMove, Move.command, orient]

/-- `tb` avoids `e`-moved states, so a bound for the exchanged new entry carries over. -/
theorem sym_sound {tb : Program 5} {h : Key 5} {m : Move 5} (h0 : e 0 = 0) (hh : e h.1 = h.1)
    (rows : ∀ q a m', tb.get (q, a) = some m' → e q = q ∧ e m'.state = m'.state)
    (good : TB ((h, symMove e m) :: tb)) : TB ((h, m) :: tb) := by
  intro M hm
  refine upperR_of_reindex e h0 (good _ ?_)
  intro k m' hk
  by_cases ek : k = h
  · subst ek
    have hk' : symMove e m = m' := by simpa [Program.get] using hk
    subst hk'
    have := sym_transport e (hm k m (by simp [Program.get]))
    rwa [show symKey e k = k from Prod.ext hh rfl] at this
  · have hk' : tb.get k = some m' := by simpa [Program.get, ek] using hk
    obtain ⟨r1, r2⟩ := rows k.1 k.2 m' hk'
    have := sym_transport e (hm k m' (by simp [Program.get, ek, hk']))
    rwa [show symKey e k = k from Prod.ext r1 rfl, show symMove e m' = m' by simp [symMove, r2]] at this

end Sym

end BB5.Sem

/-! Packed lanes: many small numbers side by side in one big number, and the operations that act on all lanes. -/

namespace BB5.Lane

/-- `f 0, f 1, ..., f (n-1)` packed with `S` bits each. -/
def pk (S : ℕ) : (ℕ → ℕ) → ℕ → ℕ
  | _, 0 => 0
  | f, n+1 => f 0 + 2^S * pk S (fun i => f (i+1)) n

variable {S : ℕ}

theorem pk_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i, i < n → f i = g i) : pk S f n = pk S g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pk, pk, h 0 (by omega), ih fun i hi => h (i+1) (by omega)]

theorem pk_add (f g : ℕ → ℕ) (n : ℕ) : pk S f n + pk S g n = pk S (fun i => f i + g i) n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pk, pk, pk, ← ih]; ring

theorem pk_sub (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i, i < n → g i ≤ f i) :
    pk S f n - pk S g n = pk S (fun i => f i - g i) n := by
  have e : pk S (fun i => f i - g i) n + pk S g n = pk S f n := by
    rw [pk_add]
    exact pk_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem pk_mul (f : ℕ → ℕ) (n c : ℕ) : pk S f n * c = pk S (fun i => f i * c) n := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih => rw [pk, pk, ← ih]; ring

theorem testBit_pk {f : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (n j : ℕ) :
    (pk S f n).testBit j = (decide (j / S < n) && (f (j / S)).testBit (j % S)) := by
  induction n generalizing f j with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (hf 0)]
    by_cases h : j < S
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · have hj : S ≤ j := by omega
      rw [if_neg h, ih fun i => hf (i+1)]
      have e1 : j / S = (j - S) / S + 1 := by
        conv_lhs => rw [show j = (j - S) + S by omega]
        rw [Nat.add_div_right _ hS]
      have e2 : j % S = (j - S) % S := by
        conv_lhs => rw [show j = (j - S) + S by omega]
        rw [Nat.add_mod_right]
      rw [e1, e2]
      simp

theorem pk_land {f g : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) (n : ℕ) :
    pk S f n &&& pk S g n = pk S (fun i => f i &&& g i) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_pk hS hf, testBit_pk hS hg,
    testBit_pk hS fun i => lt_of_le_of_lt Nat.and_le_left (hf i), Nat.testBit_and]
  cases decide (j / S < n) <;> simp

theorem pk_lor {f g : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) (n : ℕ) :
    pk S f n ||| pk S g n = pk S (fun i => f i ||| g i) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_pk hS hf, testBit_pk hS hg,
    testBit_pk hS fun i => Nat.or_lt_two_pow (hf i) (hg i), Nat.testBit_or]
  cases decide (j / S < n) <;> simp

theorem pk_xor {f g : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) (n : ℕ) :
    pk S f n ^^^ pk S g n = pk S (fun i => f i ^^^ g i) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_pk hS hf, testBit_pk hS hg,
    testBit_pk hS fun i => Nat.xor_lt_two_pow (hf i) (hg i), Nat.testBit_xor]
  cases decide (j / S < n) <;> simp

/-- A shift followed by a mask that keeps only bits coming from the own lane. -/
theorem pk_shr_land {f g : ℕ → ℕ} {c : ℕ} (hc : c < S) (hf : ∀ i, f i < 2^S)
    (hg : ∀ i, g i < 2^(S-c)) (n : ℕ) :
    (pk S f n >>> c) &&& pk S g n = pk S (fun i => (f i >>> c) &&& g i) n := by
  have hS : 0 < S := by omega
  have hg' : ∀ i, g i < 2^S := fun i => lt_of_lt_of_le (hg i) (Nat.pow_le_pow_right (by omega) (by omega))
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pk hS hf, testBit_pk hS hg',
    testBit_pk hS fun i => lt_of_le_of_lt Nat.and_le_right (hg' i), Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : j % S + c < S
  · have e : c + j = (j % S + c) + S * (j / S) := by have := Nat.mod_add_div j S; omega
    have e1 : (c + j) / S = j / S := by
      rw [e, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt h, Nat.zero_add]
    have e2 : (c + j) % S = c + j % S := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_comm]
    rw [e1, e2]
    cases decide (j / S < n) <;> simp
  · have z : (g (j / S)).testBit (j % S) = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (hg _) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [z]
    simp

/-- Halving is exact when every lane is even. -/
theorem pk_half {f : ℕ → ℕ} (h : ∀ i, f i % 2 = 0) (n : ℕ) :
    pk S f n >>> 1 = pk S (fun i => f i >>> 1) n := by
  have e : pk S f n = pk S (fun i => f i >>> 1) n * 2 := by
    rw [pk_mul]
    refine pk_congr fun i _ => ?_
    have := h i
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [e, Nat.shiftRight_eq_div_pow]
  omega

theorem pk_inj {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S)
    (h : pk S f n = pk S g n) : ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pk, pk] at h
    have h0 := congrArg (· % 2^S) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at h0
    have h1 : pk S (fun i => f (i+1)) n = pk S (fun i => g (i+1)) n := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos S) (Nat.add_left_cancel h)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih (fun i => hf (i+1)) (fun i => hg (i+1)) h1 i (by omega)

/-- Lane `i` of a packed number. -/
def lane (S X i : ℕ) : ℕ := (X >>> (S*i)) % 2^S

theorem lane_lt (S X i : ℕ) : lane S X i < 2^S := Nat.mod_lt _ (Nat.two_pow_pos S)

/-- Every number that is not too large is the pack of its lanes. -/
theorem pk_lane (X n : ℕ) (h : X < 2^(S*n)) : pk S (lane S X) n = X := by
  induction n generalizing X with
  | zero => simp at h; simp [pk, h]
  | succ n ih =>
    have e : (fun i => lane S X (i+1)) = lane S (X >>> S) := by
      funext i
      rw [lane, lane, ← Nat.shiftRight_add, show S * (i+1) = S + S*i by ring]
    rw [pk, e, ih]
    · simp only [lane, Nat.mul_zero, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
      exact Nat.mod_add_div X (2^S)
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← Nat.pow_add]
      rwa [show S * n + S = S * (n+1) by ring]

theorem pk_split (f : ℕ → ℕ) (a b : ℕ) :
    pk S f (a+b) = pk S f a + 2^(S*a) * pk S (fun i => f (a+i)) b := by
  induction a generalizing f with
  | zero => simp [pk]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by ring, pk, pk, ih, show S*(a+1) = S + S*a by ring, Nat.pow_add]
    have e : (fun i => f (a + i + 1)) = fun i => f (a + 1 + i) := by funext i; congr 1; ring
    rw [e]
    ring

/-- Every wide lane is spread over `m` narrow lanes. -/
theorem pk_spread (f g : ℕ → ℕ) (n m : ℕ) (hm : 0 < m) :
    pk (S*m) f n * pk S g m = pk S (fun x => f (x/m) * g (x%m)) (m*n) := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk, Nat.add_mul, Nat.mul_assoc, ih, show m*(n+1) = m + m*n by ring, pk_split]
    congr 1
    · rw [Nat.mul_comm, pk_mul]
      refine pk_congr fun i hi => ?_
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.mul_comm]
    · congr 1
      refine pk_congr fun i _ => ?_
      rw [Nat.add_div_left _ hm, Nat.add_mod_left]

/-- The number with bit 0 of every lane set. -/
def ones (S n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul S n)) 1) (Nat.sub (Nat.shiftLeft 1 S) 1)

theorem ones_eq (hS : 0 < S) (n : ℕ) : ones S n = pk S (fun _ => 1) n := by
  have key : pk S (fun _ => 1) n * (2^S - 1) = 2^(S*n) - 1 := by
    induction n with
    | zero => simp [pk]
    | succ n ih =>
      have p1 : 0 < 2^S := Nat.two_pow_pos S
      have p2 : 0 < 2^(S*n) := Nat.two_pow_pos _
      rw [pk, Nat.add_mul, Nat.mul_assoc, ih, Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mul_comm (2^(S*n)) (2^S)]
      obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp p1)
      obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp p2)
      rw [hx, hy, Nat.succ_sub_one, Nat.succ_sub_one, show x.succ * y.succ = (1 * x + x.succ * y) + 1 by
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one]; ring, Nat.add_sub_cancel]
  have pos : 0 < 2^S - 1 := by
    have : 2^1 ≤ 2^S := Nat.pow_le_pow_right (by omega) hS
    omega
  change ((1 <<< (S*n)) - 1) / ((1 <<< S) - 1) = _
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, ← key, Nat.mul_div_cancel _ pos]

end BB5.Lane


/-! Simulation of many tables at once: every table owns one lane of a few big numbers. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- `K` one-hot state, `A` scanned symbol, `L`, `R` tape halves, `C` number of left moves, `M` collected marks. -/
structure St where
  K : ℕ
  A : ℕ
  L : ℕ
  R : ℕ
  C : ℕ
  M : ℕ

def look (T0 Tx low K A : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.mul K 0x41041041041) (Nat.xor T0 (Nat.land Tx (Nat.mul A 0xffffffffffff)))) low

def nextK (mq m31 X : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight X 17) mq) 0x108421) 20) m31

def bitAt (o X c : ℕ) : ℕ := Nat.land (Nat.shiftRight X c) o

/-- Pop from the lanes of `P`, push `w` on the lanes of `Q`. -/
def tape (o P Q w : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight (Nat.sub P (Nat.land P o)) 1) (Nat.add (Nat.add Q Q) w)

def step (full T0 Tx o low mq m31 : ℕ) (s : St) : St :=
  let X := look T0 Tx low s.K s.A
  let D := bitAt o X 11
  let w := bitAt o X 5
  let Dm := Nat.mul D full
  let wl := Nat.land w D
  let Ll := Nat.land s.L Dm
  let Rl := Nat.land s.R Dm
  let Rr := Nat.sub s.R Rl
  ⟨nextK mq m31 X, Nat.add (Nat.land Ll o) (Nat.land Rr o),
    tape o Ll (Nat.sub s.L Ll) (Nat.sub w wl), tape o Rr Rl wl, Nat.add s.C D, Nat.lor s.M X⟩

/-- The same step for a single lane. -/
abbrev lstep (S t0 tx : ℕ) : St → St := step (2^S-1) t0 tx 1 0x7df7df7df7df 0x1041041 31

def pkS (S n : ℕ) (f : ℕ → St) : St :=
  ⟨pk S (fun i => (f i).K) n, pk S (fun i => (f i).A) n, pk S (fun i => (f i).L) n,
    pk S (fun i => (f i).R) n, pk S (fun i => (f i).C) n, pk S (fun i => (f i).M) n⟩

structure Bd (t : ℕ) (s : St) : Prop where
  K : s.K < 32
  A : s.A < 2
  L : s.L < 2^t
  R : s.R < 2^t
  C : s.C ≤ t
  M : s.M < 2^48

theorem look_lt {t0 tx k a : ℕ} (hk : k < 32) : look t0 tx 0x7df7df7df7df k a < 2^48 := by
  have h : (k * 0x41041041041) &&& (t0 ^^^ (tx &&& (a * 0xffffffffffff))) ≤ k * 0x41041041041 := Nat.and_le_left
  change ((k * 0x41041041041) &&& (t0 ^^^ (tx &&& (a * 0xffffffffffff)))) + 0x7df7df7df7df < 2^48
  omega

theorem bitAt_le (X c : ℕ) : bitAt 1 X c ≤ 1 := Nat.and_le_right

theorem nextK_lt (X : ℕ) : nextK 0x1041041 31 X < 32 :=
  lt_of_le_of_lt (Nat.and_le_right : _ ≤ 31) (by decide)

section Pack
variable {S n : ℕ} (hS : 63 ≤ S)
include hS

theorem p48 : 2^48 < 2^S := Nat.pow_lt_pow_right (by decide) (by omega)

theorem look_pk {t0 tx K A : ℕ → ℕ} (h0 : ∀ i, t0 i < 2^48) (hx : ∀ i, tx i < 2^48)
    (hK : ∀ i, K i < 32) (hA : ∀ i, A i < 2) :
    look (pk S t0 n) (pk S tx n) (pk S (fun _ => 0x7df7df7df7df) n) (pk S K n) (pk S A n) =
      pk S (fun i => look (t0 i) (tx i) 0x7df7df7df7df (K i) (A i)) n := by
  have p := p48 hS
  have pos : 0 < S := by omega
  have b1 : ∀ i, A i * 0xffffffffffff < 2^S := fun i => by have := hA i; omega
  have b2 : ∀ i, tx i &&& (A i * 0xffffffffffff) < 2^48 := fun i => lt_of_le_of_lt Nat.and_le_left (hx i)
  have b3 : ∀ i, t0 i ^^^ (tx i &&& (A i * 0xffffffffffff)) < 2^48 := fun i => Nat.xor_lt_two_pow (h0 i) (b2 i)
  have b4 : ∀ i, K i * 0x41041041041 < 2^S := fun i => by have := hK i; omega
  change ((pk S K n * 0x41041041041) &&& (pk S t0 n ^^^ (pk S tx n &&& (pk S A n * 0xffffffffffff)))) +
    pk S (fun _ => 0x7df7df7df7df) n = _
  rw [pk_mul, pk_mul, pk_land pos (fun i => (hx i).trans p) b1,
    pk_xor pos (fun i => (h0 i).trans p) (fun i => (b2 i).trans p), pk_land pos b4 (fun i => (b3 i).trans p), pk_add]
  rfl

theorem bitAt_pk {X : ℕ → ℕ} (hX : ∀ i, X i < 2^48) {c : ℕ} (hc : c < S) :
    bitAt (pk S (fun _ => 1) n) (pk S X n) c = pk S (fun i => bitAt 1 (X i) c) n :=
  pk_shr_land hc (fun i => (hX i).trans (p48 hS))
    (fun _ => Nat.one_lt_two_pow (by omega)) n

theorem nextK_pk {X : ℕ → ℕ} (hX : ∀ i, X i < 2^48) :
    nextK (pk S (fun _ => 0x1041041) n) (pk S (fun _ => 31) n) (pk S X n) =
      pk S (fun i => nextK 0x1041041 31 (X i)) n := by
  have p := p48 hS
  have q17 : 2^25 ≤ 2^(S-17) := Nat.pow_le_pow_right (by decide) (by omega)
  have q20 : 2^25 ≤ 2^(S-20) := Nat.pow_le_pow_right (by decide) (by omega)
  change ((((pk S X n >>> 17) &&& pk S (fun _ => 0x1041041) n) * 0x108421) >>> 20) &&& pk S (fun _ => 31) n = _
  rw [pk_shr_land (by omega) (fun i => (hX i).trans p) (fun _ => by omega), pk_mul,
    pk_shr_land (by omega) (fun i => ?_) (fun _ => by omega)]
  · rfl
  · have : (X i >>> 17) &&& 0x1041041 ≤ 0x1041041 := Nat.and_le_right
    omega

theorem tape_pk {P Q w : ℕ → ℕ} (hP : ∀ i, P i < 2^S) :
    tape (pk S (fun _ => 1) n) (pk S P n) (pk S Q n) (pk S w n) =
      pk S (fun i => tape 1 (P i) (Q i) (w i)) n := by
  have pos : 0 < S := by omega
  have b : ∀ _ : ℕ, 1 < 2^S := fun _ => Nat.one_lt_two_pow (by omega)
  change ((pk S P n - (pk S P n &&& pk S (fun _ => 1) n)) >>> 1) + ((pk S Q n + pk S Q n) + pk S w n) = _
  rw [pk_land pos hP b, pk_sub _ _ _ (fun i _ => Nat.and_le_left), pk_half (fun i => ?_), pk_add, pk_add, pk_add]
  · rfl
  · have := Nat.and_one_is_mod (P i)
    omega

theorem step_pk {t : ℕ} (ht : t < S) {t0 tx : ℕ → ℕ} (h0 : ∀ i, t0 i < 2^48) (hx : ∀ i, tx i < 2^48)
    {f : ℕ → St} (hf : ∀ i, Bd t (f i)) :
    step (2^S-1) (pk S t0 n) (pk S tx n) (pk S (fun _ => 1) n) (pk S (fun _ => 0x7df7df7df7df) n)
      (pk S (fun _ => 0x1041041) n) (pk S (fun _ => 31) n) (pkS S n f) =
      pkS S n fun i => lstep S (t0 i) (tx i) (f i) := by
  have p := p48 hS
  have pos : 0 < S := by omega
  have pt : 2^t ≤ 2^S := Nat.pow_le_pow_right (by decide) ht.le
  have one : 1 < 2^S := Nat.one_lt_two_pow (by omega)
  let X : ℕ → ℕ := fun i => look (t0 i) (tx i) 0x7df7df7df7df (f i).K (f i).A
  let D : ℕ → ℕ := fun i => bitAt 1 (X i) 11
  let w : ℕ → ℕ := fun i => bitAt 1 (X i) 5
  let Dm : ℕ → ℕ := fun i => Nat.mul (D i) (2^S-1)
  let wl : ℕ → ℕ := fun i => Nat.land (w i) (D i)
  let Ll : ℕ → ℕ := fun i => Nat.land (f i).L (Dm i)
  let Rl : ℕ → ℕ := fun i => Nat.land (f i).R (Dm i)
  let Rr : ℕ → ℕ := fun i => Nat.sub (f i).R (Rl i)
  have bX : ∀ i, X i < 2^48 := fun i => look_lt (hf i).K
  have bD : ∀ i, D i ≤ 1 := fun i => bitAt_le _ _
  have bw : ∀ i, w i ≤ 1 := fun i => bitAt_le _ _
  have bDm : ∀ i, Dm i < 2^S := fun i => by
    have := Nat.mul_le_mul_right (2^S-1) (bD i)
    change D i * (2^S-1) < 2^S
    omega
  have bL : ∀ i, (f i).L < 2^S := fun i => lt_of_lt_of_le (hf i).L pt
  have bR : ∀ i, (f i).R < 2^S := fun i => lt_of_lt_of_le (hf i).R pt
  have bLl : ∀ i, Ll i ≤ (f i).L := fun i => Nat.and_le_left
  have bRl : ∀ i, Rl i ≤ (f i).R := fun i => Nat.and_le_left
  have bRr : ∀ i, Rr i ≤ (f i).R := fun i => Nat.sub_le _ _
  have eX : look (pk S t0 n) (pk S tx n) (pk S (fun _ => 0x7df7df7df7df) n) (pk S (fun i => (f i).K) n)
      (pk S (fun i => (f i).A) n) = pk S X n := look_pk hS h0 hx (fun i => (hf i).K) (fun i => (hf i).A)
  have eD : bitAt (pk S (fun _ => 1) n) (pk S X n) 11 = pk S D n := bitAt_pk hS bX (by omega)
  have ew : bitAt (pk S (fun _ => 1) n) (pk S X n) 5 = pk S w n := bitAt_pk hS bX (by omega)
  have eDm : Nat.mul (pk S D n) (2^S-1) = pk S Dm n := pk_mul _ _ _
  have ewl : Nat.land (pk S w n) (pk S D n) = pk S wl n :=
    pk_land pos (fun i => lt_of_le_of_lt (bw i) one) (fun i => lt_of_le_of_lt (bD i) one) n
  have eLl : Nat.land (pk S (fun i => (f i).L) n) (pk S Dm n) = pk S Ll n := pk_land pos bL bDm n
  have eRl : Nat.land (pk S (fun i => (f i).R) n) (pk S Dm n) = pk S Rl n := pk_land pos bR bDm n
  have eRr : Nat.sub (pk S (fun i => (f i).R) n) (pk S Rl n) = pk S Rr n := pk_sub _ _ _ fun i _ => bRl i
  have eLr : Nat.sub (pk S (fun i => (f i).L) n) (pk S Ll n) = pk S (fun i => Nat.sub (f i).L (Ll i)) n :=
    pk_sub _ _ _ fun i _ => bLl i
  have eww : Nat.sub (pk S w n) (pk S wl n) = pk S (fun i => Nat.sub (w i) (wl i)) n :=
    pk_sub _ _ _ fun i _ => Nat.and_le_left
  have aL : Nat.land (pk S Ll n) (pk S (fun _ => 1) n) = pk S (fun i => Nat.land (Ll i) 1) n :=
    pk_land pos (fun i => lt_of_le_of_lt (bLl i) (bL i)) (fun _ => one) n
  have aR : Nat.land (pk S Rr n) (pk S (fun _ => 1) n) = pk S (fun i => Nat.land (Rr i) 1) n :=
    pk_land pos (fun i => lt_of_le_of_lt (bRr i) (bR i)) (fun _ => one) n
  have eA : Nat.add (pk S (fun i => Nat.land (Ll i) 1) n) (pk S (fun i => Nat.land (Rr i) 1) n) =
      pk S (fun i => Nat.add (Nat.land (Ll i) 1) (Nat.land (Rr i) 1)) n := pk_add _ _ _
  have eC : Nat.add (pk S (fun i => (f i).C) n) (pk S D n) = pk S (fun i => Nat.add (f i).C (D i)) n := pk_add _ _ _
  have eM : Nat.lor (pk S (fun i => (f i).M) n) (pk S X n) = pk S (fun i => Nat.lor (f i).M (X i)) n :=
    pk_lor pos (fun i => (hf i).M.trans p) (fun i => (bX i).trans p) n
  simp only [step, pkS]
  rw [eX, eD, ew, eDm, ewl, eLl, eRl, eRr, eLr, eww, aL, aR, eA, eC, eM, nextK_pk hS bX,
    tape_pk hS (fun i => lt_of_le_of_lt (bLl i) (bL i)), tape_pk hS (fun i => lt_of_le_of_lt (bRr i) (bR i))]

omit hS in
theorem tape_lt {t P Q w : ℕ} (h : P + Q < 2^t) (hw : w ≤ 1) : tape 1 P Q w < 2^(t+1) := by
  change ((P - (P &&& 1)) >>> 1) + ((Q + Q) + w) < 2^(t+1)
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ]
  omega

omit hS in
theorem lstep_bd {t : ℕ} (ht : t < S) {t0 tx : ℕ} {s : St} (hs : Bd t s) : Bd (t+1) (lstep S t0 tx s) := by
  have bX : look t0 tx 0x7df7df7df7df s.K s.A < 2^48 := look_lt hs.K
  have bw := bitAt_le (look t0 tx 0x7df7df7df7df s.K s.A) 5
  have bD := bitAt_le (look t0 tx 0x7df7df7df7df s.K s.A) 11
  refine ⟨nextK_lt _, ?_, ?_, ?_, ?_, Nat.or_lt_two_pow hs.M bX⟩
  · simp only [lstep, step]
    generalize bitAt 1 (look t0 tx 0x7df7df7df7df s.K s.A) 11 = D at bD
    rcases (by omega : D = 0 ∨ D = 1) with rfl | rfl
    · have e : ∀ x : ℕ, Nat.land x (Nat.mul 0 (2^S-1)) = 0 := fun x => by
        rw [show Nat.mul 0 (2^S-1) = 0 from Nat.zero_mul _]; exact Nat.and_zero x
      rw [e, e]
      have h1 : Nat.land 0 1 = 0 := by decide
      have h2 : Nat.land (Nat.sub s.R 0) 1 ≤ 1 := Nat.and_le_right
      rw [h1]
      change 0 + _ < 2
      omega
    · have h1 : Nat.land (Nat.land s.L (Nat.mul 1 (2^S-1))) 1 ≤ 1 := Nat.and_le_right
      have h2 : Nat.land (Nat.sub s.R (Nat.land s.R (Nat.mul 1 (2^S-1)))) 1 ≤ 1 := Nat.and_le_right
      have hR : s.R < 2^S := lt_of_lt_of_le hs.R (Nat.pow_le_pow_right (by decide) ht.le)
      have e : Nat.land s.R (Nat.mul 1 (2^S-1)) = s.R := by
        rw [show Nat.mul 1 (2^S-1) = 2^S-1 from Nat.one_mul _]
        exact (Nat.and_two_pow_sub_one_eq_mod s.R S).trans (Nat.mod_eq_of_lt hR)
      rw [e, show Nat.sub s.R s.R = 0 from Nat.sub_self _, show Nat.land 0 1 = 0 by decide]
      change _ + 0 < 2
      omega
  · refine tape_lt ?_ (le_trans (Nat.sub_le _ _) bw)
    have := hs.L
    have h2 : Nat.land s.L (Nat.mul (bitAt 1 (look t0 tx 0x7df7df7df7df s.K s.A) 11) (2^S-1)) ≤ s.L := Nat.and_le_left
    have e := Nat.add_sub_cancel' h2
    exact lt_of_eq_of_lt e this
  · refine tape_lt ?_ (le_trans (Nat.and_le_left) bw)
    have := hs.R
    have h2 : Nat.land s.R (Nat.mul (bitAt 1 (look t0 tx 0x7df7df7df7df s.K s.A) 11) (2^S-1)) ≤ s.R := Nat.and_le_left
    have e := Nat.sub_add_cancel h2
    exact lt_of_eq_of_lt e this
  · exact Nat.add_le_add hs.C bD

end Pack

end BB5.Engine


/-! What one lane computes: the numeric run of its table. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Bit `c` of an entry: 0 written symbol, 1 left move, 2-6 next state, 7 mark. -/
def eb (mk : Bool) (e : Option (Move 5)) (c : ℕ) : ℕ :=
  if c = 7 then (if mk then 1 else 0) else
  match e with
  | none => 0
  | some m => if c = 0 then m.write.val else if c = 1 then (if m.left then 1 else 0)
      else if c = 2 + m.state.val then 1 else 0

theorem eb_le (mk : Bool) (e : Option (Move 5)) (c : ℕ) : eb mk e c ≤ 1 := by
  unfold eb
  have hw : ∀ m : Move 5, m.write.val ≤ 1 := fun m => by have := m.write.isLt; omega
  cases e with
  | none => simp only; split <;> [split; skip] <;> omega
  | some m => have := hw m; simp only; split_ifs <;> omega

def rowv (tb : Program 5) (h : Option (Key 5)) (a : Symbol) (c : ℕ) : ℕ :=
  eb (decide (h = some (0, a))) (tb.get (0, a)) c + eb (decide (h = some (1, a))) (tb.get (1, a)) c * 2 +
  eb (decide (h = some (2, a))) (tb.get (2, a)) c * 4 + eb (decide (h = some (3, a))) (tb.get (3, a)) c * 8 +
  eb (decide (h = some (4, a))) (tb.get (4, a)) c * 16

theorem rowv_lt (tb : Program 5) (h : Option (Key 5)) (a : Symbol) (c : ℕ) : rowv tb h a c < 32 := by
  unfold rowv
  have h0 := eb_le (decide (h = some (0, a))) (tb.get (0, a)) c
  have h1 := eb_le (decide (h = some (1, a))) (tb.get (1, a)) c
  have h2 := eb_le (decide (h = some (2, a))) (tb.get (2, a)) c
  have h3 := eb_le (decide (h = some (3, a))) (tb.get (3, a)) c
  have h4 := eb_le (decide (h = some (4, a))) (tb.get (4, a)) c
  omega

theorem sel5 : ∀ e0 e1 e2 e3 e4 : Fin 2, ∀ q : Fin 5,
    (2^q.val) &&& (e0.val + e1.val*2 + e2.val*4 + e3.val*8 + e4.val*16) =
      (match q with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 : Fin 2).val * 2^q.val := by decide +kernel

theorem rowv_sel (tb : Program 5) (h : Option (Key 5)) (a : Symbol) (c : ℕ) (q : Fin 5) :
    (2^q.val) &&& rowv tb h a c = eb (decide (h = some (q, a))) (tb.get (q, a)) c * 2^q.val := by
  have f : ∀ mk e, eb mk e c < 2 := fun mk e => Nat.lt_succ_of_le (eb_le mk e c)
  have := sel5 ⟨_, f (decide (h = some (0, a))) (tb.get (0, a))⟩ ⟨_, f (decide (h = some (1, a))) (tb.get (1, a))⟩
    ⟨_, f (decide (h = some (2, a))) (tb.get (2, a))⟩ ⟨_, f (decide (h = some (3, a))) (tb.get (3, a))⟩
    ⟨_, f (decide (h = some (4, a))) (tb.get (4, a))⟩ q
  unfold rowv
  rw [this]
  fin_cases q <;> rfl

/-- The half table for scanned symbol `a`, with a mark on the key `h`. -/
def hwm (tb : Program 5) (h : Option (Key 5)) (a : Symbol) : ℕ := pk 6 (rowv tb h a) 8

theorem pk_lt {S : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i < 2^S) (n : ℕ) : pk S f n < 2^(S*n) := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih fun i => hf (i+1)
    have h0 := hf 0
    rw [pk, show S*(n+1) = S + S*n by ring, Nat.pow_add]
    have : 2^S * (pk S (fun i => f (i+1)) n + 1) ≤ 2^S * 2^(S*n) := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add] at this
    omega

theorem hwm_lt (tb : Program 5) (h : Option (Key 5)) (a : Symbol) : hwm tb h a < 2^48 :=
  pk_lt (S := 6) (fun c => (rowv_lt tb h a c).trans (by decide)) 8

theorem rep_pow : ∀ q : Fin 5, 2^q.val * 0x41041041041 = pk 6 (fun _ => 2^q.val) 8 := by decide +kernel

/-- The word that a lane reads off for an entry. -/
def ew (mk : Bool) (e : Option (Move 5)) (q : ℕ) : ℕ := pk 6 (fun c => eb mk e c * 2^q) 8 + 0x7df7df7df7df

theorem look_entry (tb : Program 5) (h : Option (Key 5)) (q : Fin 5) (a : Symbol) :
    look (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1) 0x7df7df7df7df (2^q.val) a.val =
      ew (decide (h = some (q, a))) (tb.get (q, a)) q.val := by
  have h0 := hwm_lt tb h 0
  have h1 := hwm_lt tb h 1
  have sel : hwm tb h 0 ^^^ ((hwm tb h 0 ^^^ hwm tb h 1) &&& (a.val * 0xffffffffffff)) = hwm tb h a := by
    rcases (by omega : a.val = 0 ∨ a.val = 1) with e | e
    · have : a = 0 := Fin.ext e
      subst this
      simp
    · have : a = 1 := Fin.ext e
      subst this
      rw [show ((1 : Symbol).val * 0xffffffffffff) = 2^48 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h0 h1), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  change ((2^q.val * 0x41041041041) &&& (hwm tb h 0 ^^^ ((hwm tb h 0 ^^^ hwm tb h 1) &&& (a.val * 0xffffffffffff)))) + _ = _
  have b1 : ∀ _ : ℕ, 2^q.val < 2^6 := fun _ => Nat.pow_lt_pow_right (by decide) (by omega)
  rw [sel, rep_pow, hwm, pk_land (by decide) b1 (fun c => (rowv_lt tb h a c).trans (by decide)), ew]
  congr 1
  exact pk_congr fun c _ => rowv_sel tb h a c q

theorem look_dead (t0 tx a : ℕ) : look t0 tx 0x7df7df7df7df 0 a = 0x7df7df7df7df := by
  change ((0 * 0x41041041041) &&& _) + _ = _
  rw [Nat.zero_mul, Nat.zero_and, Nat.zero_add]

theorem fields : ∀ (mk : Bool) (s : Fin 5) (w : Symbol) (d : Bool) (q : Fin 5),
    bitAt 1 (ew mk (some ⟨s, w, d⟩) q.val) 11 = (if d then 1 else 0) ∧
    bitAt 1 (ew mk (some ⟨s, w, d⟩) q.val) 5 = w.val ∧
    nextK 0x1041041 31 (ew mk (some ⟨s, w, d⟩) q.val) = 2^s.val ∧
    (ew mk (some ⟨s, w, d⟩) q.val).testBit 47 = mk := by decide +kernel

theorem fields_none : ∀ (mk : Bool) (q : Fin 5),
    nextK 0x1041041 31 (ew mk none q.val) = 0 ∧ (ew mk none q.val).testBit 47 = mk := by decide +kernel

theorem fields_dead : nextK 0x1041041 31 0x7df7df7df7df = 0 ∧ Nat.testBit 0x7df7df7df7df 47 = false := by decide +kernel

/-- The lane state describes a configuration of the run, or the run is stuck. -/
def Rel (s : St) : Option NC → Prop
  | none => s.K = 0
  | some c => s.K = 2^c.q.val ∧ s.A = c.a.val ∧ s.L = c.l ∧ s.R = c.r ∧ s.C = c.c

theorem land_full {S x : ℕ} (h : x < 2^S) : Nat.land x (Nat.mul 1 (2^S-1)) = x := by
  rw [show Nat.mul 1 (2^S-1) = 2^S-1 from Nat.one_mul _]
  exact (Nat.and_two_pow_sub_one_eq_mod x S).trans (Nat.mod_eq_of_lt h)

theorem land_none (S x : ℕ) : Nat.land x (Nat.mul 0 (2^S-1)) = 0 := by
  rw [show Nat.mul 0 (2^S-1) = 0 from Nat.zero_mul _]
  exact Nat.and_zero x

theorem tape_pop (x : ℕ) : tape 1 x 0 0 = x / 2 := by
  change ((x - (x &&& 1)) >>> 1) + ((0 + 0) + 0) = x / 2
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  omega

theorem tape_push (x w : ℕ) : tape 1 0 x w = 2 * x + w := by
  change ((0 - (0 &&& 1)) >>> 1) + ((x + x) + w) = 2 * x + w
  simp
  omega

theorem rel_step {S t : ℕ} (ht : t < S) (tb : Program 5) (h : Option (Key 5)) {s : St} {c : Option NC}
    (bd : Bd t s) (rel : Rel s c) :
    Rel (lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1) s) (c.bind (nst tb)) := by
  cases c with
  | none =>
    have hK : s.K = 0 := rel
    change nextK _ _ (look _ _ _ s.K s.A) = 0
    rw [hK, look_dead]
    exact fields_dead.1
  | some c =>
    obtain ⟨hK, hA, hL, hR, hC⟩ := rel
    have pt : 2^t ≤ 2^S := Nat.pow_le_pow_right (by decide) ht.le
    have bL : c.l < 2^S := hL ▸ lt_of_lt_of_le bd.L pt
    have bR : c.r < 2^S := hR ▸ lt_of_lt_of_le bd.R pt
    rw [Option.bind_some, nst]
    have eX := look_entry tb h c.q c.a
    cases e : tb.get (c.q, c.a) with
    | none =>
      rw [e] at eX
      change nextK _ _ (look _ _ _ s.K s.A) = 0
      rw [hK, hA, eX]
      exact (fields_none _ _).1
    | some m =>
      obtain ⟨st, w, d⟩ := m
      rw [e] at eX
      obtain ⟨f1, f2, f3, _⟩ := fields (decide (h = some (c.q, c.a))) st w d c.q
      have hw := w.isLt
      simp only [lstep, step, Option.map_some]
      rw [hK, hA, eX, f1, f2, f3, hL, hR, hC]
      cases d with
      | false =>
        have e0 : Nat.land w.val 0 = 0 := Nat.and_zero _
        have e1 : Nat.land 0 1 = 0 := by decide
        have e2 : ∀ x : ℕ, Nat.sub x 0 = x := fun _ => rfl
        simp only [Bool.false_eq_true, if_false, land_none, e0, e1, e2, tape_push, tape_pop]
        refine ⟨rfl, ?_, rfl, rfl, rfl⟩
        change 0 + (c.r &&& 1) = c.r % 2
        rw [Nat.and_one_is_mod, Nat.zero_add]
      | true =>
        have e0 : Nat.land w.val 1 = w.val := (Nat.and_one_is_mod _).trans (Nat.mod_eq_of_lt hw)
        have e1 : Nat.land 0 1 = 0 := by decide
        have e2 : ∀ x : ℕ, Nat.sub x x = 0 := fun x => Nat.sub_self x
        simp only [if_true, land_full bL, land_full bR, e0, e1, e2, tape_push, tape_pop]
        refine ⟨rfl, ?_, rfl, rfl, rfl⟩
        change (c.l &&& 1) + 0 = c.l % 2
        rw [Nat.and_one_is_mod, Nat.add_zero]

theorem mark_step {S : ℕ} (tb : Program 5) (h : Option (Key 5)) {s : St} {c : Option NC} (rel : Rel s c)
    (m : (lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1) s).M.testBit 47 = true) :
    s.M.testBit 47 = true ∨ ∃ d, c = some d ∧ h = some (d.q, d.a) := by
  change (s.M ||| look _ _ _ s.K s.A).testBit 47 = true at m
  rw [Nat.testBit_or, Bool.or_eq_true] at m
  refine m.imp id fun m => ?_
  cases c with
  | none =>
    have hK : s.K = 0 := rel
    rw [hK, look_dead, fields_dead.2] at m
    cases m
  | some d =>
    obtain ⟨hK, hA, _⟩ := rel
    rw [hK, hA, look_entry] at m
    refine ⟨d, rfl, ?_⟩
    cases e : tb.get (d.q, d.a) with
    | none => rw [e, (fields_none _ _).2] at m; exact of_decide_eq_true m
    | some v =>
      obtain ⟨st, w, dd⟩ := v
      rw [e, (fields _ _ _ _ _).2.2.2] at m
      exact of_decide_eq_true m

def init1 : St := ⟨1, 0, 0, 0, 0, 0⟩

theorem init1_bd : Bd 0 init1 := ⟨by decide, by decide, by decide, by decide, le_rfl, by decide⟩

theorem run_bd {S t0 tx : ℕ} (t : ℕ) (ht : t ≤ S) : Bd t ((lstep S t0 tx)^[t] init1) := by
  induction t with
  | zero => exact init1_bd
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact lstep_bd (by omega) (ih (by omega))

theorem run_rel {S : ℕ} (tb : Program 5) (h : Option (Key 5)) (t : ℕ) (ht : t ≤ S) :
    Rel ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[t] init1) (nrun tb t nstart) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', nrun_succ]
    exact rel_step (by omega) tb h (run_bd t (by omega)) (ih (by omega))

theorem run_mark {S : ℕ} (tb : Program 5) (h : Option (Key 5)) (t : ℕ) (ht : t ≤ S)
    (m : ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[t] init1).M.testBit 47 = true) :
    ∃ j d, j < t ∧ nrun tb j nstart = some d ∧ h = some (d.q, d.a) := by
  induction t with
  | zero => simp [init1] at m
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at m
    rcases mark_step tb h (run_rel tb h t (by omega)) m with m | ⟨d, e, k⟩
    · obtain ⟨j, d, hj, r⟩ := ih (by omega) m
      exact ⟨j, d, by omega, r⟩
    · exact ⟨t, d, by omega, e, k⟩

/-! ### History -/

def hist (F : St → St) : ℕ → St → List St → List St
  | 0, s, h => s :: h
  | n+1, s, h => bif Nat.beq (Nat.add (F s).L (F s).R) 0 then hist F n (F s) (s :: h) else hist F n (F s) (s :: h)

def get : List St → ℕ → St
  | [], _ => ⟨0, 0, 0, 0, 0, 0⟩
  | s :: _, 0 => s
  | _ :: h, n+1 => get h n

theorem hist_succ (F : St → St) (n : ℕ) (s : St) (h : List St) : hist F (n+1) s h = hist F n (F s) (s :: h) := by
  rw [hist]
  cases Nat.beq (Nat.add (F s).L (F s).R) 0 <;> rfl

theorem get_old (F : St → St) (n j : ℕ) (s : St) (h : List St) : get (hist F n s h) (n+1+j) = get h j := by
  induction n generalizing s h j with
  | zero => rw [show 0+1+j = j+1 by omega]; rfl
  | succ n ih => rw [hist_succ, show n+1+1+j = n+1+(j+1) by omega, ih]; rfl

theorem get_hist (F : St → St) (n D : ℕ) (hD : D ≤ n) (s : St) (h : List St) :
    get (hist F n s h) D = F^[n-D] s := by
  induction n generalizing s h with
  | zero => have : D = 0 := by omega
            subst this; rfl
  | succ n ih =>
    rw [hist_succ]
    rcases Nat.lt_or_ge n D with hn | hn
    · have : D = n+1+0 := by omega
      rw [this, get_old]
      simp [get]
    · rw [ih hn, show n+1-D = (n-D)+1 by omega, Function.iterate_succ_apply]

/-! ### Loop detection -/

/-- One in every lane whose number is not zero. -/
def nz (S1 full1 o n : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.add n (Nat.mul o full1)) S1) o

def loopN1 (o D : ℕ) (z s : St) : ℕ :=
  let h := Nat.div D 2
  Nat.lor (Nat.lor (Nat.lor (Nat.xor z.K s.K) (Nat.xor z.A s.A)) (Nat.xor z.R s.R))
    (Nat.lor (Nat.land (Nat.xor z.L s.L) (Nat.mul o (Nat.sub (Nat.shiftLeft 1 h) 1)))
      (Nat.land (Nat.add (Nat.sub z.C s.C) (Nat.mul o (Nat.sub 0x4000 (Nat.add h 1)))) (Nat.mul o 0x4000)))

def loopN2 (o D : ℕ) (z s : St) : ℕ :=
  let h := Nat.div D 2
  Nat.lor (Nat.lor (Nat.lor (Nat.xor z.K s.K) (Nat.xor z.A s.A)) (Nat.xor z.L s.L))
    (Nat.lor (Nat.land (Nat.xor z.R s.R) (Nat.mul o (Nat.sub (Nat.shiftLeft 1 h) 1)))
      (Nat.land (Nat.sub (Nat.mul o (Nat.add 0x4000 (Nat.sub (Nat.sub D h) 1))) (Nat.sub z.C s.C)) (Nat.mul o 0x4000)))

/-- One in every lane that repeats after `D` steps, in one of the two directions. -/
def loopD (S1 full1 o D : ℕ) (z s : St) : ℕ :=
  Nat.xor o (Nat.land (nz S1 full1 o (loopN1 o D z s)) (nz S1 full1 o (loopN2 o D z s)))

def loops (S1 full1 o : ℕ) (g : ℕ → St) (z : St) : List ℕ → ℕ
  | [] => 0
  | D :: Ds => Nat.lor (loopD S1 full1 o D z (g D)) (loops S1 full1 o g z Ds)

theorem or_zero {a b : ℕ} (h : Nat.lor a b = 0) : a = 0 ∧ b = 0 := Nat.or_eq_zero_iff.mp h

theorem xor_zero {a b : ℕ} (h : Nat.xor a b = 0) : a = b := Nat.xor_eq_zero_iff.mp h

theorem land_mask {x y h : ℕ} (e : Nat.land (Nat.xor x y) (Nat.mul 1 (Nat.sub (Nat.shiftLeft 1 h) 1)) = 0) :
    x % 2^h = y % 2^h := by
  have e' : (x ^^^ y) &&& (1 * (1 <<< h - 1)) = 0 := e
  rw [Nat.one_mul, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow] at e'
  exact Nat.xor_eq_zero_iff.mp e'

theorem low_bit {x : ℕ} (hx : x < 0x8000) (e : Nat.land x (Nat.mul 1 0x4000) = 0) : x < 0x4000 := by
  by_contra h
  have t : x.testBit 14 = true := by
    have : x / 2^14 = 1 := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, this]
    rfl
  have e' : x &&& 0x4000 = 0 := e
  have := congrArg (fun y => Nat.testBit y 14) e'
  simp only [Nat.testBit_and, t, Nat.zero_testBit, Bool.true_and] at this
  exact absurd this (by decide)

theorem nz_lane {S1 x : ℕ} (hx : x < 2^S1) (h : nz S1 (2^S1-1) 1 x = 0) : x = 0 := by
  by_contra h0
  have e : ((x + 1 * (2^S1-1)) >>> S1) &&& 1 = 0 := h
  have p := Nat.two_pow_pos S1
  rw [Nat.shiftRight_eq_div_pow, Nat.one_mul, show x + (2^S1-1) = (x-1) + 2^S1 by omega,
    Nat.add_div_right _ p, Nat.div_eq_of_lt (by omega)] at e
  exact absurd e (by decide)

/-- What a lane of `loopD` proves. -/
theorem loop_lane {S t i D : ℕ} (tb : Program 5) {z s : St} {cz cs : NC}
    (hD : 0 < D) (tC : t < 0x2000) (eT : t = i + D) (bz : Bd t z)
    (rz : Rel z (some cz)) (rs : Rel s (some cs)) (ns : nrun tb i nstart = some cs) (nz' : nrun tb D cs = some cz)
    (N1 : loopN1 1 D z s < 2^(S-1)) (N2 : loopN2 1 D z s < 2^(S-1))
    (ok : loopD (S-1) (2^(S-1)-1) 1 D z s ≠ 0) : TB tb := by
  obtain ⟨zK, zA, zL, zR, zC⟩ := rz
  obtain ⟨sK, sA, sL, sR, sC⟩ := rs
  have mono := count_mono D _ _ nz'
  have capz : cz.c ≤ t := zC ▸ bz.C
  have st : ∀ {a b : Fin 5}, (2 : ℕ)^a.val = 2^b.val → a = b := fun h => Fin.ext (Nat.pow_right_injective le_rfl h)
  have two : nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D z s) = 0 ∨ nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D z s) = 0 := by
    by_contra hh
    push Not at hh
    have a1 : nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D z s) ≤ 1 := Nat.and_le_right
    have a2 : nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D z s) ≤ 1 := Nat.and_le_right
    have b1 : nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D z s) = 1 := by omega
    have b2 : nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D z s) = 1 := by omega
    apply ok
    rw [loopD, b1, b2]
    decide
  have eh : Nat.div D 2 = D / 2 := rfl
  rcases two with h | h
  · have e := nz_lane N1 h
    obtain ⟨e1, e2⟩ := or_zero e
    obtain ⟨e1, eR⟩ := or_zero e1
    obtain ⟨eK, eA⟩ := or_zero e1
    obtain ⟨eL, eC⟩ := or_zero e2
    have hc : (z.C - s.C) + (1 * (0x4000 - (D/2+1))) < 0x4000 := by
      refine low_bit ?_ eC
      change (z.C - s.C) + (1 * (0x4000 - (D/2+1))) < 0x8000
      have := bz.C
      omega
    refine loop_sound (h := D/2) hD ns nz' (st ?_) (Fin.ext ?_) ?_ ?_ (by rw [← zC, ← sC]; omega) (by omega)
    · rw [← sK, ← zK]; exact (xor_zero eK).symm
    · rw [← sA, ← zA]; exact (xor_zero eA).symm
    · rw [← sR, ← zR]; exact (xor_zero eR).symm
    · rw [← sL, ← zL]; exact (land_mask eL).symm
  · have e := nz_lane N2 h
    obtain ⟨e1, e2⟩ := or_zero e
    obtain ⟨e1, eL⟩ := or_zero e1
    obtain ⟨eK, eA⟩ := or_zero e1
    obtain ⟨eR, eC⟩ := or_zero e2
    have hc : (1 * (0x4000 + ((D - D/2) - 1))) - (z.C - s.C) < 0x4000 := by
      refine low_bit ?_ eC
      change (1 * (0x4000 + ((D - D/2) - 1))) - (z.C - s.C) < 0x8000
      omega
    refine loop_sound' (h := D/2) hD ns nz' (st ?_) (Fin.ext ?_) ?_ ?_ (by rw [← zC, ← sC]; omega) (by omega)
    · rw [← sK, ← zK]; exact (xor_zero eK).symm
    · rw [← sA, ← zA]; exact (xor_zero eA).symm
    · rw [← sL, ← zL]; exact (xor_zero eL).symm
    · rw [← sR, ← zR]; exact (land_mask eR).symm

theorem lor_lt {a b k : ℕ} (ha : a < 2^k) (hb : b < 2^k) : Nat.lor a b < 2^k := Nat.or_lt_two_pow ha hb
theorem lxor_lt {a b k : ℕ} (ha : a < 2^k) (hb : b < 2^k) : Nat.xor a b < 2^k := Nat.xor_lt_two_pow ha hb
theorem lland_lt {a b k : ℕ} (hb : b < 2^k) : Nat.land a b < 2^k := lt_of_le_of_lt Nat.and_le_right hb
theorem lland_lt' {a b k : ℕ} (ha : a < 2^k) : Nat.land a b < 2^k := lt_of_le_of_lt Nat.and_le_left ha

theorem loopN_lt {S t u D : ℕ} (hS : 63 ≤ S) (tS : t < S) (uS : u < S) {z s : St} (bz : Bd t z) (bs : Bd u s) :
    loopN1 1 D z s < 2^(S-1) ∧ loopN2 1 D z s < 2^(S-1) := by
  have p : 2^15 ≤ 2^(S-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have pt : 2^t ≤ 2^(S-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have pu : 2^u ≤ 2^(S-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have k1 : z.K < 2^(S-1) := by have := bz.K; omega
  have k2 : s.K < 2^(S-1) := by have := bs.K; omega
  have a1 : z.A < 2^(S-1) := by have := bz.A; omega
  have a2 : s.A < 2^(S-1) := by have := bs.A; omega
  have k := lxor_lt k1 k2
  have a := lxor_lt a1 a2
  have l := lxor_lt (k := S-1) (lt_of_lt_of_le bz.L pt) (lt_of_lt_of_le bs.L pu)
  have r := lxor_lt (k := S-1) (lt_of_lt_of_le bz.R pt) (lt_of_lt_of_le bs.R pu)
  have q : Nat.mul 1 0x4000 < 2^(S-1) := by change 1 * 0x4000 < _; omega
  exact ⟨lor_lt (lor_lt (lor_lt k a) r) (lor_lt (lland_lt' l) (lland_lt q)),
    lor_lt (lor_lt (lor_lt k a) l) (lor_lt (lland_lt' r) (lland_lt q))⟩

section Pack
variable {S n : ℕ} (hS : 63 ≤ S)
include hS

theorem nz_pk {f : ℕ → ℕ} (hf : ∀ i, f i < 2^(S-1)) :
    nz (S-1) (2^(S-1)-1) (pk S (fun _ => 1) n) (pk S f n) = pk S (fun i => nz (S-1) (2^(S-1)-1) 1 (f i)) n := by
  have e : 2^S = 2 * 2^(S-1) := by
    conv_lhs => rw [show S = (S-1)+1 by omega, Nat.pow_succ]
    ring
  change ((pk S f n + pk S (fun _ => 1) n * (2^(S-1)-1)) >>> (S-1)) &&& pk S (fun _ => 1) n = _
  rw [pk_mul, pk_add, pk_shr_land (by omega) (fun i => ?_) (fun _ => ?_)]
  · rfl
  · have := hf i; omega
  · rw [show S - (S-1) = 1 by omega]; decide

omit hS in
theorem lor_pk (pos : 0 < S) {f g : ℕ → ℕ} (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) :
    Nat.lor (pk S f n) (pk S g n) = pk S (fun i => Nat.lor (f i) (g i)) n := pk_lor pos hf hg n

omit hS in
theorem land_pk (pos : 0 < S) {f g : ℕ → ℕ} (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) :
    Nat.land (pk S f n) (pk S g n) = pk S (fun i => Nat.land (f i) (g i)) n := pk_land pos hf hg n

omit hS in
theorem add_pk (f g : ℕ → ℕ) :
    Nat.add (pk S f n) (pk S g n) = pk S (fun i => Nat.add (f i) (g i)) n := pk_add f g n

theorem loopN_pk {t u D : ℕ} (tS : t < S) (uS : u < S) (hD : D < S) (hS' : S ≤ 0x2000) {z s : ℕ → St}
    (bz : ∀ i, Bd t (z i)) (bs : ∀ i, Bd u (s i)) (mono : ∀ i, (s i).C ≤ (z i).C)
    (diff : ∀ i, (z i).C - (s i).C ≤ D) :
    loopN1 (pk S (fun _ => 1) n) D (pkS S n z) (pkS S n s) = pk S (fun i => loopN1 1 D (z i) (s i)) n ∧
    loopN2 (pk S (fun _ => 1) n) D (pkS S n z) (pkS S n s) = pk S (fun i => loopN2 1 D (z i) (s i)) n := by
  have p := p48 hS
  have pos : 0 < S := by omega
  have pt : 2^t ≤ 2^S := Nat.pow_le_pow_right (by decide) (by omega)
  have pu : 2^u ≤ 2^S := Nat.pow_le_pow_right (by decide) (by omega)
  have ph : 2^(D/2) ≤ 2^S := Nat.pow_le_pow_right (by decide) (by omega)
  have zK : ∀ i, (z i).K < 2^S := fun i => by have := (bz i).K; omega
  have zA : ∀ i, (z i).A < 2^S := fun i => by have := (bz i).A; omega
  have zL : ∀ i, (z i).L < 2^S := fun i => lt_of_lt_of_le (bz i).L pt
  have zR : ∀ i, (z i).R < 2^S := fun i => lt_of_lt_of_le (bz i).R pt
  have sK : ∀ i, (s i).K < 2^S := fun i => by have := (bs i).K; omega
  have sA : ∀ i, (s i).A < 2^S := fun i => by have := (bs i).A; omega
  have sL : ∀ i, (s i).L < 2^S := fun i => lt_of_lt_of_le (bs i).L pu
  have sR : ∀ i, (s i).R < 2^S := fun i => lt_of_lt_of_le (bs i).R pu
  have eK : Nat.xor (pk S (fun i => (z i).K) n) (pk S (fun i => (s i).K) n) =
      pk S (fun i => Nat.xor (z i).K (s i).K) n := pk_xor pos zK sK n
  have eA : Nat.xor (pk S (fun i => (z i).A) n) (pk S (fun i => (s i).A) n) =
      pk S (fun i => Nat.xor (z i).A (s i).A) n := pk_xor pos zA sA n
  have eL : Nat.xor (pk S (fun i => (z i).L) n) (pk S (fun i => (s i).L) n) =
      pk S (fun i => Nat.xor (z i).L (s i).L) n := pk_xor pos zL sL n
  have eR : Nat.xor (pk S (fun i => (z i).R) n) (pk S (fun i => (s i).R) n) =
      pk S (fun i => Nat.xor (z i).R (s i).R) n := pk_xor pos zR sR n
  have eC : Nat.sub (pk S (fun i => (z i).C) n) (pk S (fun i => (s i).C) n) =
      pk S (fun i => Nat.sub (z i).C (s i).C) n := pk_sub _ _ _ fun i _ => mono i
  have eo : ∀ c, Nat.mul (pk S (fun _ => 1) n) c = pk S (fun _ => Nat.mul 1 c) n := fun c => pk_mul _ _ _
  have xK : ∀ i, Nat.xor (z i).K (s i).K < 2^S := fun i => lxor_lt (zK i) (sK i)
  have xA : ∀ i, Nat.xor (z i).A (s i).A < 2^S := fun i => lxor_lt (zA i) (sA i)
  have xL : ∀ i, Nat.xor (z i).L (s i).L < 2^S := fun i => lxor_lt (zL i) (sL i)
  have xR : ∀ i, Nat.xor (z i).R (s i).R < 2^S := fun i => lxor_lt (zR i) (sR i)
  have m1 : ∀ _ : ℕ, Nat.mul 1 (Nat.sub (Nat.shiftLeft 1 (Nat.div D 2)) 1) < 2^S := fun _ => by
    change 1 * (1 <<< (D/2) - 1) < 2^S
    rw [Nat.one_shiftLeft]
    have := Nat.two_pow_pos (D/2)
    omega
  have m2 : ∀ _ : ℕ, Nat.mul 1 0x4000 < 2^S := fun _ => by change 1 * 0x4000 < _; omega
  have lK := fun i => lor_lt (xK i) (xA i)
  have e1 : Nat.lor (pk S (fun i => Nat.xor (z i).K (s i).K) n) (pk S (fun i => Nat.xor (z i).A (s i).A) n) =
      pk S (fun i => Nat.lor (Nat.xor (z i).K (s i).K) (Nat.xor (z i).A (s i).A)) n := pk_lor pos xK xA n
  have hd : Nat.div D 2 = D / 2 := rfl
  constructor
  · have c1 : ∀ i, Nat.add (Nat.sub (z i).C (s i).C) (Nat.mul 1 (Nat.sub 0x4000 (Nat.add (Nat.div D 2) 1))) < 2^S := by
      intro i
      have := diff i
      change ((z i).C - (s i).C) + 1 * (0x4000 - (D/2 + 1)) < 2^S
      omega
    have w1 := fun i => lland_lt' (b := Nat.mul 1 (Nat.sub (Nat.shiftLeft 1 (Nat.div D 2)) 1)) (xL i)
    have w2 := fun i => lland_lt (a := Nat.add (Nat.sub (z i).C (s i).C) (Nat.mul 1 (Nat.sub 0x4000 (Nat.add (Nat.div D 2) 1)))) (m2 i)
    simp only [loopN1, pkS]
    rw [eK, eA, eR, eL, eC, e1, eo, eo, eo, lor_pk pos lK xR, land_pk pos xL m1, add_pk, land_pk pos c1 m2,
      lor_pk pos w1 w2, lor_pk pos (fun i => lor_lt (lK i) (xR i)) (fun i => lor_lt (w1 i) (w2 i))]
  · have c1 : ∀ i, Nat.sub (Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1))) (Nat.sub (z i).C (s i).C) < 2^S := by
      intro i
      change (1 * (0x4000 + (D - D/2 - 1))) - ((z i).C - (s i).C) < 2^S
      omega
    have sb : ∀ i, i < n → Nat.sub (z i).C (s i).C ≤ Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1)) := by
      intro i _
      have := diff i
      change (z i).C - (s i).C ≤ 1 * (0x4000 + (D - D/2 - 1))
      omega
    have w1 := fun i => lland_lt' (b := Nat.mul 1 (Nat.sub (Nat.shiftLeft 1 (Nat.div D 2)) 1)) (xR i)
    have w2 := fun i => lland_lt (a := Nat.sub (Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1))) (Nat.sub (z i).C (s i).C)) (m2 i)
    have s1 : Nat.sub (pk S (fun _ => Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1))) n)
        (pk S (fun i => Nat.sub (z i).C (s i).C) n) =
        pk S (fun i => Nat.sub (Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1))) (Nat.sub (z i).C (s i).C)) n :=
      pk_sub (S := S) _ _ n sb
    simp only [loopN2, pkS]
    rw [eK, eA, eR, eL, eC, e1, eo, eo, eo, s1, lor_pk pos lK xL, land_pk pos xR m1, land_pk pos c1 m2, lor_pk pos w1 w2,
      lor_pk pos (fun i => lor_lt (lK i) (xL i)) (fun i => lor_lt (w1 i) (w2 i))]

end Pack

end BB5.Engine


/-! The batch check: all twenty successors of many partial tables are decided at once. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Code of a table: 42 bits for scanned symbol 0, 42 bits for scanned symbol 1. -/
def enc (tb : Program 5) : ℕ := pk 6 (rowv tb none 0) 7 + 2^42 * pk 6 (rowv tb none 1) 7

/-- Every table with code `w` and at most `c` open entries is decided. -/
def Good (c w : ℕ) : Prop := ∀ tb : Program 5, enc tb = w % 2^84 → (holes tb).card ≤ c → TB tb

/-- Successor number `m`: next state `m/4`, written symbol `m/2 % 2`, odd numbers move right. -/
def mvm (m : ℕ) : Move 5 := ⟨Fin.ofNat 5 (m/4), Fin.ofNat 2 (m/2), Nat.beq (m%2) 0⟩

def mvf (m : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mod (Nat.div m 2) 2) (Nat.mul 64 (Nat.sub 1 (Nat.mod m 2))))
    (Nat.add (Nat.shiftLeft 1 (Nat.mul 6 (Nat.add 2 (Nat.div m 4)))) 0x40000000000)

def ind (k m : ℕ) : ℕ := bif Nat.ble k m && Nat.blt m (Nat.add k 4) then 1 else 0

def vec (S : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => Nat.add (vec S f m) (Nat.shiftLeft (f m) (Nat.mul S m))

def pA (p A c m : ℕ) : ℕ := Nat.land (Nat.shiftRight A c) (Nat.mul p m)

def tabs (r mv t h : ℕ) : ℕ := Nat.add (Nat.mul t r) (Nat.mul h mv)

def wf (p A t0 t1 h0 h1 : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight (Nat.add (pA p A 84 1023) (Nat.mul p 1023)) 10) p) p &&
  Nat.beq (Nat.land (Nat.sub (pA p A 84 1023) p) (pA p A 84 1023)) 0 &&
  Nat.beq (Nat.land t0 (Nat.mul h0 0x1041041041)) 0 && Nat.beq (Nat.land t1 (Nat.mul h1 0x1041041041)) 0

/-- Entries and targets that use one of the states `s`, `s+1`, and an open key there. -/
def halfMask (s : ℕ) : ℕ := (3 * 2^s) * 0x1041041041 ||| (31 * 2^(6*(2+s)) + 31 * 2^(6*(3+s)))
def useMask (s : ℕ) : ℕ := halfMask s + 2^42 * halfMask s + 2^84 * (3 * 2^s + 32 * (3 * 2^s))
def symOK (p A Y m : ℕ) : Bool := Nat.beq (Nat.land Y p) Y && Nat.beq (Nat.land A (Nat.mul Y m)) 0

/-- Code and key multiplier of table `i` in an array with 96 bits per table. -/
def wcode (a i : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.mul 96 i)) 0x1000000000000000000000
def wkey (a i : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.add (Nat.mul 96 i) 84)) 1024
def wmul (a i : ℕ) : ℕ := Nat.add (Nat.mod (wkey a i) 32) (Nat.mul 0x40000000000 (Nat.div (wkey a i) 32))
def plc (m : ℕ) : ℕ := Nat.sub (mvf m) 0x40000000000

/-- Passed successors: per parent the numbers of its passed successors. -/
abbrev PL := List (ℕ × List ℕ)
/-- Passed successors, first position in the target array, target array. -/
abbrev Pass := PL × ℕ × ℕ

def pass20 (a B i : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | m :: ms, j => Nat.blt m 20 && Nat.beq (Nat.add (wcode a i) (Nat.mul (plc m) (wmul a i))) (wcode B j) &&
      pass20 a B i ms (Nat.succ j)

def passL (a B : ℕ) : PL → ℕ → Bool
  | [], _ => true
  | x :: xs, j => pass20 a B x.1 x.2 j && passL a B xs (Nat.add j x.2.length)

def total : PL → ℕ
  | [] => 0
  | x :: xs => Nat.add x.2.length (total xs)

def lanes20 (S : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: ms => Nat.lor (Nat.shiftLeft 1 (Nat.mul S m)) (lanes20 S ms)

def pmask1 (S : ℕ) : PL → ℕ
  | [] => 0
  | x :: xs => Nat.lor (Nat.shiftLeft (lanes20 S x.2) (Nat.mul (Nat.mul S 20) x.1)) (pmask1 S xs)

def passes (a : ℕ) : List Pass → Bool
  | [] => true
  | q :: ps => passL a q.2.2 q.1 q.2.1 && passes a ps

def pmask (S : ℕ) : List Pass → ℕ
  | [] => 0
  | q :: ps => Nat.lor (pmask1 S q.1) (pmask S ps)

def chk (S T N : ℕ) (last : Bool) (Ds : List ℕ) (a Y3 Y2 : ℕ) (ps : List Pass) : Bool :=
  let W := Nat.mul S 20
  let A := vec W (lane 96 a) N
  let n := Nat.mul 20 N
  let o := ones S n
  let p := ones W N
  let t0 := pA p A 0 0x3ffffffffff
  let t1 := pA p A 42 0x3ffffffffff
  let h0 := pA p A 84 31
  let h1 := pA p A 89 31
  let r := ones S 20
  let mv := vec S mvf 20
  let T0 := tabs r mv t0 h0
  let T1 := tabs r mv t1 h1
  let H := hist (step (Nat.sub (Nat.shiftLeft 1 S) 1) T0 (Nat.xor T0 T1) o (Nat.mul o 0x7df7df7df7df)
    (Nat.mul o 0x1041041) (Nat.mul o 31)) T ⟨o, 0, 0, 0, 0, 0⟩ []
  let z := get H 0
  let al := bitAt o (Nat.add z.K (Nat.mul o 31)) 5
  let lp := Nat.land al (loops (Nat.sub S 1) (Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1) o (get H) z Ds)
  let ok0 := bif last then Nat.lor lp (Nat.sub o al) else lp
  Nat.ble 63 S && Nat.ble S 0x2000 && Nat.blt T S && Ds.all (fun D => Nat.ble 1 D && Nat.ble D T) &&
  wf p A t0 t1 h0 h1 &&
  Nat.beq (Nat.land (Nat.shiftRight z.M 47) p) p &&
  symOK p A Y3 (useMask 3) && symOK p A Y2 (useMask 2) && passes a ps &&
  Nat.beq (Nat.lor (Nat.lor ok0 (Nat.lor (Nat.mul Y3 (vec S (ind 16) 20)) (Nat.mul Y2 (vec S (ind 12) 20))))
    (pmask S ps)) o

/-! ### Small facts -/

theorem vec_eq (S : ℕ) (f : ℕ → ℕ) (n : ℕ) : vec S f n = pk S f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vec, ih, pk_split]
    change pk S f n + f n <<< (S*n) = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm (f n)]
    simp [pk]

theorem pk_zero (S n : ℕ) : pk S (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pk, ih]; rfl

theorem pk_eq_zero {S : ℕ} {f : ℕ → ℕ} {n : ℕ} (h : pk S f n = 0) : ∀ i, i < n → f i = 0 := by
  induction n generalizing f with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pk] at h
    have h0 : f 0 = 0 := by omega
    have h1 : 2^S * pk S (fun i => f (i+1)) n = 0 := by omega
    have h2 : pk S (fun i => f (i+1)) n = 0 := by
      rcases Nat.mul_eq_zero.mp h1 with e | e
      · have := Nat.two_pow_pos S; omega
      · exact e
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih h2 i (by omega)

theorem lane_bit {S : ℕ} {f : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (n x : ℕ) :
    (pk S f n).testBit (S*x) = (decide (x < n) && (f x).testBit 0) := by
  rw [testBit_pk hS hf, Nat.mul_div_cancel_left _ hS, Nat.mul_mod_right]

theorem all_mvm (m : Move 5) : ∃ k, k < 20 ∧ mvm k = m := by
  obtain ⟨q, w, d⟩ := m
  refine ⟨4*q.val + 2*w.val + (if d then 0 else 1), ?_, ?_⟩
  · have := q.isLt; have := w.isLt; split <;> omega
  · fin_cases q <;> fin_cases w <;> cases d <;> rfl

theorem mvf_eq : ∀ m : Fin 20, ∀ q : Fin 5,
    2^q.val * mvf m.val = pk 6 (fun c => eb true (some (mvm m.val)) c * 2^q.val) 8 := by decide +kernel

theorem mvf_lt : ∀ m : Fin 20, mvf m.val < 2^43 := by decide +kernel

theorem mark_plane (mk : Bool) (e : Option (Move 5)) (c : ℕ) (hc : c ≠ 7) : eb mk e c = eb false e c := by
  unfold eb
  simp [hc]

theorem rowv_mark (tb : Program 5) (h : Option (Key 5)) (a : Symbol) (c : ℕ) (hc : c < 7) :
    rowv tb h a c = rowv tb none a c := by
  have hc' : c ≠ 7 := by omega
  unfold rowv
  simp only [mark_plane _ _ c hc']

theorem rowv_top (tb : Program 5) (a : Symbol) : rowv tb none a 7 = 0 := by simp [rowv, eb]

theorem hwm_none (tb : Program 5) (a : Symbol) : hwm tb none a = pk 6 (rowv tb none a) 7 := by
  rw [hwm, show (8 : ℕ) = 7 + 1 from rfl, pk_split]
  simp [pk, rowv_top]

theorem row_add {tb : Program 5} {q : Fin 5} {a : Symbol} (hole : tb.get (q, a) = none) (m : Move 5) (c : ℕ) :
    rowv tb none a c + eb true (some m) c * 2^q.val = rowv (((q, a), m) :: tb) (some (q, a)) a c := by
  have z : eb false none c = 0 := by unfold eb; split <;> rfl
  fin_cases q
  all_goals
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hole ⊢
    simp [rowv, Program.get, hole, z, Prod.ext_iff]
    try omega

theorem row_other {tb : Program 5} {q : Fin 5} {a b : Symbol} (hab : b ≠ a) (m : Move 5) (c : ℕ) :
    rowv (((q, a), m) :: tb) (some (q, a)) b c = rowv tb none b c := by
  have e : ∀ q' : Fin 5, ((some (q, a) : Option (Key 5)) = some (q', b)) = False := fun q' => by
    simp only [Option.some.injEq, Prod.mk.injEq, eq_iff_iff, iff_false, not_and]
    exact fun _ h => hab h.symm
  have g : ∀ q' : Fin 5, Program.get (((q, a), m) :: tb) (q', b) = tb.get (q', b) := fun q' => by
    simp [Program.get, hab]
  unfold rowv
  simp only [e, g, decide_false, reduceCtorEq]

/-- The lane word of successor `m`. -/
theorem child_word {tb : Program 5} {q : Fin 5} {a : Symbol} (hole : tb.get (q, a) = none) (b : Symbol) (m : Fin 20) :
    pk 6 (rowv tb none b) 7 * 1 + (if b = a then 2^q.val else 0) * mvf m.val =
      hwm (((q, a), mvm m.val) :: tb) (some (q, a)) b := by
  rw [Nat.mul_one, ← hwm_none]
  by_cases e : b = a
  · subst e
    rw [if_pos rfl, mvf_eq, hwm, pk_add, hwm]
    exact pk_congr fun c _ => row_add hole _ c
  · rw [if_neg e, Nat.zero_mul, Nat.add_zero, hwm, hwm]
    exact pk_congr fun c _ => (row_other e _ c).symm

theorem rowv_bit {tb : Program 5} {q : Fin 5} {a : Symbol} {m : Move 5} (e : tb.get (q, a) = some m) :
    (rowv tb none a (2 + m.state.val)).testBit q.val = true := by
  have h := congrArg (fun x => Nat.testBit x q.val) (rowv_sel tb none a (2 + m.state.val) q)
  have hs := m.state.isLt
  have he : eb (decide ((none : Option (Key 5)) = some (q, a))) (tb.get (q, a)) (2 + m.state.val) = 1 := by
    rw [e, eb, if_neg (by omega)]
    simp only
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  simp only [he, Nat.one_mul, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and] at h
  exact h

theorem enc_bit {tb : Program 5} {q : Fin 5} {a : Symbol} {m : Move 5} (e : tb.get (q, a) = some m) :
    (enc tb).testBit (42 * a.val + (6 * (2 + m.state.val) + q.val)) = true := by
  have hs := m.state.isLt
  have hq := q.isLt
  have b0 : pk 6 (rowv tb none 0) 7 < 2^42 := pk_lt (S := 6) (fun c => (rowv_lt tb none 0 c).trans (by decide)) 7
  have key : ∀ x : Symbol, tb.get (q, x) = some m →
      (pk 6 (rowv tb none x) 7).testBit (6 * (2 + m.state.val) + q.val) = true := by
    intro x ex
    rw [testBit_pk (by decide) (fun c => (rowv_lt tb none x c).trans (by decide)),
      show (6 * (2 + m.state.val) + q.val) / 6 = 2 + m.state.val by omega,
      show (6 * (2 + m.state.val) + q.val) % 6 = q.val by omega, rowv_bit ex]
    simp
    omega
  rw [enc, Nat.add_comm, Nat.testBit_two_pow_mul_add _ b0]
  rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
  · have : a = 0 := Fin.ext h
    subst this
    rw [if_pos (by simp; omega)]
    simpa using key 0 e
  · have : a = 1 := Fin.ext h
    subst this
    rw [if_neg (by simp)]
    simpa using key 1 e

theorem enc_low (tb : Program 5) : enc tb % 2^42 = pk 6 (rowv tb none 0) 7 ∧ enc tb / 2^42 = pk 6 (rowv tb none 1) 7 := by
  have b0 : pk 6 (rowv tb none 0) 7 < 2^42 := pk_lt (S := 6) (fun c => (rowv_lt tb none 0 c).trans (by decide)) 7
  unfold enc
  omega

theorem onehot : ∀ x : Fin 1024, ((x.val + 1023) >>> 10) &&& 1 = 1 → (x.val - 1) &&& x.val = 0 →
    ∃ q : Fin 5, ∃ a : Symbol, x.val = 2^(q.val + 5*a.val) := by decide +kernel

theorem rep7_bit : ∀ q s : Fin 5, Nat.testBit (2^q.val * 0x1041041041) (6 * (2 + s.val) + q.val) = true := by
  decide +kernel

theorem use3 : ∀ q s : Fin 5, ∀ a : Symbol, (q = 3 ∨ q = 4 ∨ s = 3 ∨ s = 4) →
    Nat.testBit (useMask 3) (42 * a.val + (6 * (2 + s.val) + q.val)) = true := by decide +kernel
theorem use2 : ∀ q s : Fin 5, ∀ a : Symbol, (q = 2 ∨ q = 3 ∨ s = 2 ∨ s = 3) →
    Nat.testBit (useMask 2) (42 * a.val + (6 * (2 + s.val) + q.val)) = true := by decide +kernel
theorem use3h : ∀ q : Fin 5, ∀ a : Symbol, (q = 3 ∨ q = 4) →
    Nat.testBit (useMask 3) (84 + (q.val + 5 * a.val)) = true := by decide +kernel
theorem use2h : ∀ q : Fin 5, ∀ a : Symbol, (q = 2 ∨ q = 3) →
    Nat.testBit (useMask 2) (84 + (q.val + 5 * a.val)) = true := by decide +kernel

theorem swap3 : ∀ m : Fin 20, 16 ≤ m.val → symMove (Equiv.swap 3 4) (mvm m.val) = mvm (m.val - 4) := by decide +kernel
theorem swap2 : ∀ m : Fin 20, 12 ≤ m.val → m.val < 16 → symMove (Equiv.swap 2 3) (mvm m.val) = mvm (m.val - 4) := by
  decide +kernel

theorem land_bit {x y j : ℕ} (h : Nat.land x y = 0) (hx : x.testBit j = true) (hy : y.testBit j = true) : False := by
  have h' : x &&& y = 0 := h
  have := congrArg (fun z => Nat.testBit z j) h'
  simp [Nat.testBit_and, hx, hy] at this

theorem mod_bit {w e j : ℕ} (h : e = w % 2^84) (hj : j < 84) (b : e.testBit j = true) : w.testBit j = true := by
  rw [h, Nat.testBit_mod_two_pow] at b
  simpa [hj] using b

/-! ### Packs of the registers -/

section Pack
variable {S : ℕ} (hS : 63 ≤ S)

theorem pA_pk {W N c m : ℕ} (w : ℕ → ℕ) (hw : ∀ i, w i < 2^W) (hc : c < W) (hm : m < 2^(W-c)) :
    pA (pk W (fun _ => 1) N) (pk W w N) c m = pk W (fun i => (w i >>> c) &&& m) N := by
  have e : pk W (fun _ => 1) N * m = pk W (fun _ => m) N := by rw [pk_mul]; simp
  change (pk W w N >>> c) &&& (pk W (fun _ => 1) N * m) = _
  rw [e]
  exact pk_shr_land hc hw (fun _ => hm) N

/-- Lane words of all successors. -/
def tau (w : ℕ → ℕ) (c h x : ℕ) : ℕ :=
  ((w (x/20) >>> c) &&& 0x3ffffffffff) * 1 + ((w (x/20) >>> h) &&& 31) * mvf (x%20)

theorem tau_lt (w : ℕ → ℕ) (c h x : ℕ) : tau w c h x < 2^48 := by
  have h1 : (w (x/20) >>> c) &&& 0x3ffffffffff ≤ 0x3ffffffffff := Nat.and_le_right
  have h2 : (w (x/20) >>> h) &&& 31 ≤ 31 := Nat.and_le_right
  have h3 := mvf_lt ⟨x%20, Nat.mod_lt _ (by decide)⟩
  have h4 : ((w (x/20) >>> h) &&& 31) * mvf (x%20) ≤ 31 * (2^42 + 2^37) := by
    refine Nat.mul_le_mul h2 ?_
    have : ∀ m : Fin 20, mvf m.val ≤ 2^42 + 2^37 := by decide +kernel
    exact this ⟨x%20, Nat.mod_lt _ (by decide)⟩
  unfold tau
  omega

theorem tabs_pk (N : ℕ) (w : ℕ → ℕ) (c h : ℕ) :
    tabs (pk S (fun _ => 1) 20) (vec S mvf 20) (pk (S*20) (fun i => (w i >>> c) &&& 0x3ffffffffff) N)
      (pk (S*20) (fun i => (w i >>> h) &&& 31) N) = pk S (tau w c h) (20*N) := by
  rw [vec_eq]
  change pk (S*20) _ N * pk S _ 20 + pk (S*20) _ N * pk S _ 20 = _
  rw [pk_spread _ _ _ _ (by decide), pk_spread _ _ _ _ (by decide), pk_add]
  rfl

include hS

theorem iter_pk {n : ℕ} {t0 tx : ℕ → ℕ} (h0 : ∀ i, t0 i < 2^48) (hx : ∀ i, tx i < 2^48) (k : ℕ) (hk : k ≤ S) :
    (step (2^S-1) (pk S t0 n) (pk S tx n) (pk S (fun _ => 1) n) (pk S (fun _ => 0x7df7df7df7df) n)
      (pk S (fun _ => 0x1041041) n) (pk S (fun _ => 31) n))^[k] (pkS S n fun _ => init1) =
      pkS S n fun i => (lstep S (t0 i) (tx i))^[k] init1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      step_pk hS (t := k) (by omega) h0 hx (fun i => run_bd k (by omega))]
    simp only [Function.iterate_succ_apply']

omit hS in
theorem count_step {t : ℕ} (t0 tx : ℕ) (s : St) (_ : Bd t s) :
    s.C ≤ (lstep S t0 tx s).C ∧ (lstep S t0 tx s).C ≤ s.C + 1 := by
  have := bitAt_le (look t0 tx 0x7df7df7df7df s.K s.A) 11
  constructor
  · exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left this _

theorem count_iter (t0 tx : ℕ) (i D : ℕ) (h : i + D ≤ S) :
    ((lstep S t0 tx)^[i] init1).C ≤ ((lstep S t0 tx)^[i+D] init1).C ∧
    ((lstep S t0 tx)^[i+D] init1).C ≤ ((lstep S t0 tx)^[i] init1).C + D := by
  induction D with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ D ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := count_step (S := S) t0 tx _ (run_bd (S := S) (t0 := t0) (tx := tx) (i+D) (by omega))
    rw [show i + (D+1) = (i+D)+1 by omega, Function.iterate_succ_apply']
    omega

theorem loops_pk {n T : ℕ} (hT : T < S) (hS' : S ≤ 0x2000) (t0 tx : ℕ → ℕ) {g : ℕ → St} (Ds : List ℕ)
    (hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T)
    (hg : ∀ D ≤ T, g D = pkS S n fun i => (lstep S (t0 i) (tx i))^[T-D] init1) :
    loops (S-1) (2^(S-1)-1) (pk S (fun _ => 1) n) g (g 0) Ds =
      pk S (fun i => loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (t0 i) (tx i))^[T-D] init1)
        ((lstep S (t0 i) (tx i))^[T] init1) Ds) n ∧
    ∀ i, loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (t0 i) (tx i))^[T-D] init1)
        ((lstep S (t0 i) (tx i))^[T] init1) Ds < 2 := by
  have pos : 0 < S := by omega
  have two : 2 ≤ 2^S := by have := p48 hS; omega
  have one : 1 < 2^S := by omega
  induction Ds with
  | nil => exact ⟨(pk_zero S n).symm, fun _ => Nat.zero_lt_two⟩
  | cons D Ds ih =>
    obtain ⟨ih1, ih2⟩ := ih fun D' h => hD D' (List.mem_cons_of_mem _ h)
    obtain ⟨d1, d2⟩ := hD D List.mem_cons_self
    let z : ℕ → St := fun i => (lstep S (t0 i) (tx i))^[T] init1
    let s : ℕ → St := fun i => (lstep S (t0 i) (tx i))^[T-D] init1
    have bz : ∀ i, Bd T (z i) := fun i => run_bd T (by omega)
    have bs : ∀ i, Bd (T-D) (s i) := fun i => run_bd (T-D) (by omega)
    have cnt : ∀ i, (s i).C ≤ (z i).C ∧ (z i).C ≤ (s i).C + D := fun i => by
      have := count_iter hS (t0 i) (tx i) (T-D) D (by omega)
      rwa [show T - D + D = T by omega] at this
    obtain ⟨e1, e2⟩ := loopN_pk hS (n := n) hT (by omega : T - D < S) (by omega : D < S) hS' bz bs
      (fun i => (cnt i).1) (fun i => by have := (cnt i).2; omega)
    have lt := fun i => loopN_lt (D := D) hS hT (by omega : T - D < S) (bz i) (bs i)
    have a1 : ∀ i, nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D (z i) (s i)) < 2 := fun i => Nat.lt_succ_of_le Nat.and_le_right
    have a2 : ∀ i, nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D (z i) (s i)) < 2 := fun i => Nat.lt_succ_of_le Nat.and_le_right
    have a4 : ∀ i, nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D (z i) (s i)) &&& nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D (z i) (s i)) < 2 :=
      fun i => lt_of_le_of_lt Nat.and_le_left (a1 i)
    have a3 : ∀ i, loopD (S-1) (2^(S-1)-1) 1 D (z i) (s i) < 2 := fun i =>
      Nat.xor_lt_two_pow (n := 1) (by decide : 1 < 2^1) (a4 i)
    have e : loopD (S-1) (2^(S-1)-1) (pk S (fun _ => 1) n) D (g 0) (g D) =
        pk S (fun i => loopD (S-1) (2^(S-1)-1) 1 D (z i) (s i)) n := by
      rw [hg 0 (by omega), hg D d2]
      change _ ^^^ (nz _ _ _ (loopN1 _ D (pkS S n z) (pkS S n s)) &&& nz _ _ _ (loopN2 _ D (pkS S n z) (pkS S n s))) = _
      rw [e1, e2, nz_pk hS (fun i => (lt i).1), nz_pk hS (fun i => (lt i).2),
        pk_land pos (fun i => (a1 i).trans_le two) (fun i => (a2 i).trans_le two),
        pk_xor pos (fun _ => one) (fun i => (a4 i).trans_le two)]
      rfl
    constructor
    · rw [loops, e, ih1]
      exact pk_lor pos (fun i => (a3 i).trans_le two) (fun i => (ih2 i).trans_le two) n
    · intro i
      exact Nat.or_lt_two_pow (n := 1) (a3 i) (ih2 i)

end Pack

theorem loops_mem {S1 full1 o : ℕ} {g : ℕ → St} {z : St} {Ds : List ℕ} (h : loops S1 full1 o g z Ds ≠ 0) :
    ∃ D ∈ Ds, loopD S1 full1 o D z (g D) ≠ 0 := by
  induction Ds with
  | nil => exact absurd rfl h
  | cons D Ds ih =>
    by_cases e : loopD S1 full1 o D z (g D) = 0
    · rw [loops, e, show ∀ x : ℕ, Nat.lor 0 x = x from fun x => Nat.zero_or x] at h
      obtain ⟨D', h1, h2⟩ := ih h
      exact ⟨D', List.mem_cons_of_mem _ h1, h2⟩
    · exact ⟨D, List.mem_cons_self, e⟩

theorem lanes20_mem {S : ℕ} {ms : List ℕ} {j : ℕ} (h : (lanes20 S ms).testBit j = true) : ∃ m ∈ ms, j = S*m := by
  induction ms with
  | nil => simp [lanes20] at h
  | cons m ms ih =>
    change ((1 <<< (S*m)) ||| lanes20 S ms).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      exact ⟨m, List.mem_cons_self, (of_decide_eq_true h).symm⟩
    · obtain ⟨m', h1, h2⟩ := ih h
      exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩

theorem pass20_mem {a B i : ℕ} {ms : List ℕ} {k m : ℕ} (ok : pass20 a B i ms k = true) (h : m ∈ ms) :
    m < 20 ∧ ∃ j, k ≤ j ∧ j < k + ms.length ∧ wcode a i + plc m * wmul a i = wcode B j := by
  induction ms generalizing k with
  | nil => cases h
  | cons y ys ih =>
    simp only [pass20, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok
    obtain ⟨⟨h0, h1⟩, rest⟩ := ok
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨h0, k, le_rfl, by simp, h1⟩
    · obtain ⟨h2, j, h3, h4, h5⟩ := ih rest h
      exact ⟨h2, j, by omega, by simp only [List.length_cons]; omega, h5⟩

theorem pass1_mem {S : ℕ} (hS : 0 < S) {a B : ℕ} {xs : PL} {k i m : ℕ} (ok : passL a B xs k = true) (hm : m < 20)
    (h : (pmask1 S xs).testBit (S*(20*i+m)) = true) :
    ∃ j, k ≤ j ∧ j < k + total xs ∧ wcode a i + plc m * wmul a i = wcode B j := by
  induction xs generalizing k with
  | nil => simp [pmask1] at h
  | cons y ys ih =>
    obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.mp ok
    change ((lanes20 S y.2 <<< (S*20*y.1)) ||| pmask1 S ys).testBit (S*(20*i+m)) = true at h
    have tot : total (y :: ys) = y.2.length + total ys := rfl
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      obtain ⟨m', h1, h2⟩ := lanes20_mem h.2
      have ge : S*20*y.1 ≤ S*(20*i+m) := by simpa using h.1
      have e : S*(20*i+m) = S*(20*y.1+m') := by
        have : S*(20*y.1+m') = S*20*y.1 + S*m' := by ring
        omega
      have e := Nat.eq_of_mul_eq_mul_left hS e
      obtain ⟨h3, j, h4, h5, h6⟩ := pass20_mem o1 h1
      have i1 : y.1 = i := by omega
      have m1 : m' = m := by omega
      subst i1 m1
      exact ⟨j, h4, by omega, h6⟩
    · have o2 : passL a B ys (k + y.2.length) = true := o2
      obtain ⟨j, h1, h2, h3⟩ := ih o2 h
      exact ⟨j, by omega, by omega, h3⟩

theorem pass_mem {S : ℕ} (hS : 0 < S) {a : ℕ} {ps : List Pass} {i m : ℕ} (ok : passes a ps = true) (hm : m < 20)
    (h : (pmask S ps).testBit (S*(20*i+m)) = true) :
    ∃ q ∈ ps, ∃ j, q.2.1 ≤ j ∧ j < q.2.1 + total q.1 ∧ wcode a i + plc m * wmul a i = wcode q.2.2 j := by
  induction ps with
  | nil => simp [pmask] at h
  | cons q ps ih =>
    obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.mp ok
    change (pmask1 S q.1 ||| pmask S ps).testBit (S*(20*i+m)) = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨q, List.mem_cons_self, pass1_mem hS o1 hm h⟩
    · obtain ⟨q', h1, h2⟩ := ih o2 h
      exact ⟨q', List.mem_cons_of_mem _ h1, h2⟩

theorem rowv_mark7 (tb : Program 5) (q : Fin 5) (a b : Symbol) :
    rowv tb (some (q, a)) b 7 = if b = a then 2^q.val else 0 := by
  have e : ∀ q' : Fin 5, ((some (q, a) : Option (Key 5)) = some (q', b)) = (q = q' ∧ a = b) := fun q' => by
    simp only [Option.some.injEq, Prod.mk.injEq]
  unfold rowv
  simp only [e, eb, if_true]
  by_cases h : b = a
  · subst h
    fin_cases q <;> simp
  · have h' : ¬ a = b := fun x => h x.symm
    simp [h, h']

/-- The code of a successor is computed from the code of its parent. -/
theorem child_code {tb : Program 5} {q : Fin 5} {a : Symbol} (hole : tb.get (q, a) = none) (m : Fin 20) :
    enc (((q, a), mvm m.val) :: tb) = enc tb + plc m.val *
      ((if (0 : Symbol) = a then 2^q.val else 0) + 0x40000000000 * (if (1 : Symbol) = a then 2^q.val else 0)) := by
  have big : ∀ m : Fin 20, mvf m.val = plc m.val + 2^42 := by decide +kernel
  have key : ∀ b : Symbol, pk 6 (rowv (((q, a), mvm m.val) :: tb) none b) 7 =
      pk 6 (rowv tb none b) 7 + plc m.val * (if b = a then 2^q.val else 0) := by
    intro b
    have h := child_word hole b m
    rw [hwm, show (8 : ℕ) = 7 + 1 from rfl, pk_split, pk_congr fun c hc => rowv_mark _ (some (q, a)) b c hc] at h
    have e7 : pk 6 (fun i => rowv (((q, a), mvm m.val) :: tb) (some (q, a)) b (7 + i)) 1 = if b = a then 2^q.val else 0 := by
      simp only [pk, Nat.add_zero, Nat.mul_zero]
      exact rowv_mark7 _ _ _ _
    rw [e7, big, Nat.mul_one, Nat.mul_add, show 6 * 7 = 42 from rfl, Nat.mul_comm (2^42)] at h
    rw [Nat.mul_comm (plc m.val)]
    have h' : pk 6 (rowv tb none b) 7 + ((if b = a then 2^q.val else 0) * plc m.val + (if b = a then 2^q.val else 0) * 2^42) =
      pk 6 (rowv (((q, a), mvm m.val) :: tb) none b) 7 + (if b = a then 2^q.val else 0) * 2^42 := h
    omega
  unfold enc
  rw [key 0, key 1]
  ring

end BB5.Engine


/-! Soundness of the batch check. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Facts that the check gives for one parent table. -/
structure Parent (S T c : ℕ) (last : Bool) (Ds : List ℕ) (tb : Program 5) (q : Fin 5) (a : Symbol) : Prop where
  hS : 63 ≤ S
  hS' : S ≤ 0x2000
  hT : T < S
  hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T
  hole : tb.get (q, a) = none
  card : (holes tb).card ≤ c + 1
  hlast : last = true → c ≤ 1

theorem child_card {tb : Program 5} {k : Key 5} {m : Move 5} {c : ℕ} (hole : tb.get k = none)
    (card : (holes tb).card ≤ c + 1) : (holes ((k, m) :: tb)).card ≤ c := by
  rw [holes_add, Finset.card_erase_of_mem (by simp [holes, hole])]
  omega

theorem stuck_lane {S T : ℕ} {tb : Program 5} {h : Option (Key 5)} (hT : T < S) (hT' : S ≤ 0x2000)
    (cap : (holes tb).card ≤ 1)
    (k : ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[T] init1).K = 0) : TB tb := by
  have r := run_rel (S := S) tb h T hT.le
  cases e : nrun tb T nstart with
  | none => exact stuck_sound cap (by omega) e
  | some d =>
    rw [e] at r
    have := r.1
    rw [k] at this
    have := Nat.two_pow_pos d.q.val
    omega

theorem alive_lane {S T : ℕ} {tb : Program 5} {h : Option (Key 5)} {Ds : List ℕ} (hS : 63 ≤ S) (hS' : S ≤ 0x2000)
    (hT : T < S) (hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T)
    (k : ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[T] init1).K ≠ 0)
    (l : loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[T-D] init1)
      ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[T] init1) Ds ≠ 0) : TB tb := by
  obtain ⟨D, hm, ok⟩ := loops_mem l
  obtain ⟨d1, d2⟩ := hD D hm
  have rz := run_rel (S := S) tb h T hT.le
  have rs := run_rel (S := S) tb h (T-D) (by omega)
  have bz := run_bd (S := S) (t0 := hwm tb h 0) (tx := hwm tb h 0 ^^^ hwm tb h 1) T hT.le
  have bs := run_bd (S := S) (t0 := hwm tb h 0) (tx := hwm tb h 0 ^^^ hwm tb h 1) (T-D) (by omega)
  obtain ⟨n1, n2⟩ := loopN_lt (D := D) hS hT (by omega : T - D < S) bz bs
  have split := nrun_add tb (T-D) D nstart
  rw [show T - D + D = T by omega] at split
  cases es : nrun tb (T-D) nstart with
  | none =>
    rw [es, Option.bind_none] at split
    rw [split] at rz
    exact absurd rz k
  | some cs =>
    rw [es, Option.bind_some] at split
    cases ez : nrun tb T nstart with
    | none => rw [ez] at rz; exact absurd rz k
    | some cz =>
      rw [ez] at rz split
      rw [es] at rs
      exact loop_lane tb d1 (by omega) (by omega : T = (T-D) + D) bz rz rs es split.symm n1 n2 ok

theorem beq_eq {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- Successors that go to one of two unused states are interchangeable. -/
theorem sym_step {tb : Program 5} {q : Fin 5} {a : Symbol} {w s : ℕ} {m m' : Move 5} (e : Fin 5 ≃ Fin 5)
    (h0 : e 0 = 0) (moved : ∀ x : Fin 5, e x ≠ x → x.val = s ∨ x.val = s+1)
    (code : enc tb = w % 2^84) (key : w.testBit (84 + (q.val + 5 * a.val)) = true)
    (free : Nat.land w (Nat.mul 1 (useMask s)) = 0)
    (use : ∀ q t : Fin 5, ∀ a : Symbol, (q.val = s ∨ q.val = s+1 ∨ t.val = s ∨ t.val = s+1) →
      Nat.testBit (useMask s) (42 * a.val + (6 * (2 + t.val) + q.val)) = true)
    (useh : ∀ q : Fin 5, ∀ a : Symbol, (q.val = s ∨ q.val = s+1) → Nat.testBit (useMask s) (84 + (q.val + 5 * a.val)) = true)
    (hm : symMove e m = m') (good : TB (((q, a), m') :: tb)) : TB (((q, a), m) :: tb) := by
  have free' : Nat.land w (useMask s) = 0 := by rwa [show Nat.mul 1 (useMask s) = useMask s from Nat.one_mul _] at free
  refine sym_sound e h0 ?_ ?_ (hm ▸ good)
  · by_contra hq
    exact land_bit free' key (useh q a (moved q hq))
  · intro r b v hv
    have hb := b.isLt
    have hr := r.isLt
    have hs := v.state.isLt
    have bit := mod_bit code (by omega) (enc_bit hv)
    constructor
    · by_contra hq
      exact land_bit free' bit (use r v.state b ((moved r hq).elim Or.inl fun x => Or.inr (Or.inl x)))
    · by_contra hq
      exact land_bit free' bit (use r v.state b (Or.inr (Or.inr (moved _ hq))))

theorem chk_sound {S T N c : ℕ} {last : Bool} {Ds : List ℕ} {ar Y3 Y2 : ℕ} {ps : List Pass}
    (ok : chk S T N last Ds ar Y3 Y2 ps = true) (hlast : last = true → c ≤ 1)
    (sub : ∀ q ∈ ps, ∀ j, q.2.1 ≤ j → j < q.2.1 + total q.1 → Good c (lane 96 q.2.2 j)) :
    ∀ i, i < N → Good (c+1) (lane 96 ar i) := by
  unfold chk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩ := ok
  have hS : 63 ≤ S := Nat.le_of_ble_eq_true g1
  have hS' : S ≤ 0x2000 := Nat.le_of_ble_eq_true g2
  have hT : T < S := by rwa [Nat.blt_eq] at g3
  have hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T := by
    intro D h
    have := List.all_eq_true.mp g4 D h
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp this
    exact ⟨Nat.le_of_ble_eq_true x, Nat.le_of_ble_eq_true y⟩
  have pos : 0 < S := by omega
  have posW : 0 < S * 20 := by omega
  have p48' := p48 hS
  have oneS : 1 < 2^S := Nat.one_lt_two_pow (by omega)
  have oneW : 1 < 2^(S*20) := Nat.one_lt_two_pow (by omega)
  have big : 2^200 ≤ 2^(S*20) := Nat.pow_le_pow_right (by decide) (by omega)
  -- the parents
  let w : ℕ → ℕ := lane 96 ar
  have hw : ∀ i, w i < 2^(S*20) := fun i =>
    lt_of_lt_of_le (lane_lt 96 ar i) (Nat.pow_le_pow_right (by decide) (by omega))
  have hA : vec (Nat.mul S 20) (lane 96 ar) N = pk (S*20) w N := vec_eq _ _ _
  rw [hA] at g6 g7 g8 g9 g11
  have eo : ones S (Nat.mul 20 N) = pk S (fun _ => 1) (20*N) := ones_eq pos _
  have ep : ones (Nat.mul S 20) N = pk (S*20) (fun _ => 1) N := ones_eq posW _
  have er : ones S 20 = pk S (fun _ => 1) 20 := ones_eq pos _
  have em : ∀ c, Nat.mul (pk S (fun _ => 1) (20*N)) c = pk S (fun _ => c) (20*N) := fun c => by
    rw [show Nat.mul (pk S (fun _ => 1) (20*N)) c = pk S (fun _ => 1) (20*N) * c from rfl, pk_mul]; simp
  have field : ∀ c m, c ≤ 89 → m < 2^42 + 1 →
      pA (pk (S*20) (fun _ => 1) N) (pk (S*20) w N) c m = pk (S*20) (fun i => (w i >>> c) &&& m) N := by
    intro c m hc hm
    refine pA_pk w hw (by omega) (lt_of_lt_of_le (lt_of_lt_of_le hm ?_) (Nat.pow_le_pow_right (by decide) (by omega : 43 ≤ S*20 - c)))
    decide
  rw [eo, ep] at g7 g11
  rw [ep] at g6 g8 g9
  rw [er] at g7 g11
  rw [field 0 _ (by decide) (by decide), field 42 _ (by decide) (by decide), field 84 _ (by decide) (by decide),
    field 89 _ (by decide) (by decide)] at g6 g7 g11
  rw [tabs_pk, tabs_pk] at g7 g11
  set τ0 := tau w 0 84 with hτ0
  set τ1 := tau w 42 89 with hτ1
  have b0 : ∀ i, τ0 i < 2^48 := tau_lt w 0 84
  have b1 : ∀ i, τ1 i < 2^48 := tau_lt w 42 89
  have bx : ∀ i, τ0 i ^^^ τ1 i < 2^48 := fun i => Nat.xor_lt_two_pow (b0 i) (b1 i)
  have ex : Nat.xor (pk S τ0 (20*N)) (pk S τ1 (20*N)) = pk S (fun i => τ0 i ^^^ τ1 i) (20*N) :=
    pk_xor pos (fun i => (b0 i).trans p48') (fun i => (b1 i).trans p48') _
  have ei : (⟨pk S (fun _ => 1) (20*N), 0, 0, 0, 0, 0⟩ : St) = pkS S (20*N) fun _ => init1 := by
    simp only [pkS, init1, pk_zero]
  have efull : Nat.sub (Nat.shiftLeft 1 S) 1 = 2^S - 1 := congrArg (· - 1) (Nat.one_shiftLeft S)
  have efull1 : Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1 = 2^(S-1) - 1 := congrArg (· - 1) (Nat.one_shiftLeft (S-1))
  rw [ex, em, em, em, efull, ei] at g7 g11
  set F := step (2^S-1) (pk S τ0 (20*N)) (pk S (fun i => τ0 i ^^^ τ1 i) (20*N)) (pk S (fun _ => 1) (20*N))
    (pk S (fun _ => 0x7df7df7df7df) (20*N)) (pk S (fun _ => 0x1041041) (20*N)) (pk S (fun _ => 31) (20*N)) with hF
  set g := get (hist F T (pkS S (20*N) fun _ => init1) []) with hgdef
  have hg : ∀ D ≤ T, g D = pkS S (20*N) fun i => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T-D] init1 := by
    intro D h
    rw [hgdef, get_hist F T D h, hF, iter_pk hS b0 bx _ (by omega)]
  obtain ⟨l1, l2⟩ := loops_pk hS hT hS' τ0 (fun i => τ0 i ^^^ τ1 i) Ds hD hg
  rw [efull1, show Nat.sub S 1 = S - 1 from rfl, l1] at g11
  set z : ℕ → St := fun i => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T] init1 with hz
  have bz : ∀ i, Bd T (z i) := fun i => run_bd T hT.le
  rw [hg 0 (Nat.zero_le _)] at g7 g11
  simp only [Nat.sub_zero] at g7 g11
  -- fix a parent
  intro i hi tb code card
  change enc tb = w i % 2^84 at code
  have lowb0 : (w i >>> 0) &&& 0x3ffffffffff = pk 6 (rowv tb none 0) 7 := by
    rw [← (enc_low tb).1, code, Nat.shiftRight_zero, show 0x3ffffffffff = 2^42 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have lowb1 : (w i >>> 42) &&& 0x3ffffffffff = pk 6 (rowv tb none 1) 7 := by
    rw [← (enc_low tb).2, code, Nat.shiftRight_eq_div_pow, show 0x3ffffffffff = 2^42 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [wf, Bool.and_eq_true] at g6
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := g6
  have w1 := beq_eq w1
  have w2 := beq_eq w2
  have w3 := beq_eq w3
  have w4 := beq_eq w4
  rw [field 84 _ (by decide) (by decide)] at w1 w2
  have b10 : ∀ i, (w i >>> 84) &&& 1023 ≤ 1023 := fun i => Nat.and_le_right
  have one1 : ((((w i >>> 84) &&& 1023) + 1023) >>> 10) &&& 1 = 1 := by
    have e : (pk (S*20) (fun i => ((w i >>> 84) &&& 1023) + 1 * 1023) N >>> 10) &&& pk (S*20) (fun _ => 1) N =
        pk (S*20) (fun _ => 1) N := by
      rw [← pk_add, ← pk_mul]; exact w1
    rw [pk_shr_land (by omega) (fun j => by have := b10 j; omega) (fun _ => Nat.one_lt_two_pow (by omega))] at e
    simpa using pk_inj (fun j => lt_of_le_of_lt Nat.and_le_right oneW) (fun _ => oneW) e i hi
  have pos1 : ∀ j, j < N → 1 ≤ (w j >>> 84) &&& 1023 := by
    intro j hj
    have e : (pk (S*20) (fun i => ((w i >>> 84) &&& 1023) + 1 * 1023) N >>> 10) &&& pk (S*20) (fun _ => 1) N =
        pk (S*20) (fun _ => 1) N := by
      rw [← pk_add, ← pk_mul]; exact w1
    rw [pk_shr_land (by omega) (fun j => by have := b10 j; omega) (fun _ => Nat.one_lt_two_pow (by omega))] at e
    have := pk_inj (fun j => lt_of_le_of_lt Nat.and_le_right oneW) (fun _ => oneW) e j hj
    by_contra h0
    have h0 : (w j >>> 84) &&& 1023 = 0 := by omega
    simp only [h0] at this
    exact absurd this (by decide)
  have one2 : (((w i >>> 84) &&& 1023) - 1) &&& ((w i >>> 84) &&& 1023) = 0 := by
    have e : (pk (S*20) (fun i => (w i >>> 84) &&& 1023) N - pk (S*20) (fun _ => 1) N) &&&
        pk (S*20) (fun i => (w i >>> 84) &&& 1023) N = 0 := w2
    rw [pk_sub _ _ _ pos1, pk_land posW (fun j => by have := b10 j; omega) (fun j => by have := b10 j; omega)] at e
    exact pk_eq_zero e i hi
  obtain ⟨q, a, key⟩ := onehot ⟨_, Nat.lt_succ_of_le (b10 i)⟩ one1 one2
  simp only at key
  have keybit : (w i).testBit (84 + (q.val + 5 * a.val)) = true := by
    have h := congrArg (fun x => Nat.testBit x (q.val + 5 * a.val)) key
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_eq_true, Nat.testBit_shiftRight] at h
    exact h.1
  have h0 : (w i >>> 84) &&& 31 = if (0 : Symbol) = a then 2^q.val else 0 := by
    have e : (w i >>> 84) &&& 31 = ((w i >>> 84) &&& 1023) % 32 := by
      rw [show 31 = 2^5 - 1 from rfl, show 1023 = 2^10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [e, key]
    have : ∀ q : Fin 5, ∀ a : Symbol, 2^(q.val + 5*a.val) % 32 = if (0 : Symbol) = a then 2^q.val else 0 := by decide
    exact this q a
  have h1 : (w i >>> 89) &&& 31 = if (1 : Symbol) = a then 2^q.val else 0 := by
    have e : (w i >>> 89) &&& 31 = ((w i >>> 84) &&& 1023) / 32 := by
      rw [show 31 = 2^5 - 1 from rfl, show 1023 = 2^10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      omega
    rw [e, key]
    have : ∀ q : Fin 5, ∀ a : Symbol, 2^(q.val + 5*a.val) / 32 = if (1 : Symbol) = a then 2^q.val else 0 := by decide
    exact this q a
  have hole : tb.get (q, a) = none := by
    cases e : tb.get (q, a) with
    | none => rfl
    | some m =>
      exfalso
      have hs := m.state.isLt
      have hq := q.isLt
      have b := enc_bit e
      have mul : ∀ f : ℕ → ℕ, Nat.mul (pk (S*20) f N) 0x1041041041 = pk (S*20) (fun j => f j * 0x1041041041) N := fun f => pk_mul _ _ _
      have r31 : ∀ (j k : ℕ), (w j >>> k) &&& 31 ≤ 31 := fun j k => Nat.and_le_right
      have r42 : ∀ (j k : ℕ), (w j >>> k) &&& 0x3ffffffffff ≤ 0x3ffffffffff := fun j k => Nat.and_le_right
      rcases (by omega : a.val = 0 ∨ a.val = 1) with ha | ha
      · have ha' : a = 0 := Fin.ext ha
        subst ha'
        rw [mul] at w3
        have w3' := (pk_land posW (fun j => by have := r42 j 0; omega) (fun j => by have := r31 j 84; omega) N).symm.trans w3
        have z := pk_eq_zero w3' i hi
        simp only [h0, if_true, lowb0, ← (enc_low tb).1] at z
        refine land_bit z (j := 6 * (2 + m.state.val) + q.val) ?_ (rep7_bit q m.state)
        rw [Nat.testBit_mod_two_pow]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by simpa using b⟩
      · have ha' : a = 1 := Fin.ext ha
        subst ha'
        rw [mul] at w4
        have w4' := (pk_land posW (fun j => by have := r42 j 42; omega) (fun j => by have := r31 j 89; omega) N).symm.trans w4
        have z := pk_eq_zero w4' i hi
        simp only [h1, if_true, lowb1, ← (enc_low tb).2] at z
        refine land_bit z (j := 6 * (2 + m.state.val) + q.val) ?_ (rep7_bit q m.state)
        rw [Nat.testBit_div_two_pow]
        rw [Nat.add_comm]
        simpa using b
  have idx : ∀ m, m < 20 → 20*i + m < 20*N ∧ (20*i + m)/20 = i ∧ (20*i+m)%20 = m := fun m hm => by omega
  have t0 : ∀ m : Fin 20, τ0 (20*i + m.val) = hwm (((q, a), mvm m.val) :: tb) (some (q, a)) 0 := by
    intro m
    obtain ⟨_, i1, i2⟩ := idx m.val m.isLt
    rw [hτ0, tau, i1, i2, lowb0, h0]
    exact child_word hole 0 m
  have t1 : ∀ m : Fin 20, τ1 (20*i + m.val) = hwm (((q, a), mvm m.val) :: tb) (some (q, a)) 1 := by
    intro m
    obtain ⟨_, i1, i2⟩ := idx m.val m.isLt
    rw [hτ1, tau, i1, i2, lowb1, h1]
    exact child_word hole 1 m
  -- the open entry is reached
  have marked : (z (20*i)).M.testBit 47 = true := by
    have e := congrArg (fun x => Nat.testBit x (S*20*i)) (beq_eq g7)
    have o1 : (pk (S*20) (fun _ => 1) N).testBit (S*20*i) = true := by
      rw [lane_bit posW (fun _ => oneW)]; simp [hi]
    simp only [show ∀ x y : ℕ, Nat.land x y = x &&& y from fun _ _ => rfl, Nat.testBit_and, o1, Bool.and_true,
      show ∀ x y : ℕ, Nat.shiftRight x y = x >>> y from fun _ _ => rfl, Nat.testBit_shiftRight, pkS] at e
    rw [testBit_pk pos (fun j => (bz j).M.trans p48')] at e
    have e1 : (47 + S*20*i) / S = 20*i := by
      rw [show 47 + S*20*i = 47 + S*(20*i) by ring, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have e2 : (47 + S*20*i) % S = 47 := by
      rw [show 47 + S*20*i = 47 + S*(20*i) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2] at e
    simpa using (Bool.and_eq_true_iff.mp e).2
  have first : firstMissing tb 47176865 (start 5) = some (q, a) := by
    have m0 := marked
    rw [show 20*i = 20*i + (0 : Fin 20).val by simp, hz] at m0
    simp only [t0, t1] at m0
    obtain ⟨j, d, hj, run, at_h⟩ := run_mark (S := S) _ _ T hT.le m0
    have := missing_of_visit hole j _ d run (Option.some.inj at_h).symm
    rw [posOf_start] at this
    exact firstMissing_mono (by omega) _ this
  have ccard : ∀ m : Move 5, (holes (((q, a), m) :: tb)).card ≤ c := fun m => child_card hole card
  -- the exchange of unused states
  have symW : ∀ (Y s : ℕ), symOK (pk (S*20) (fun _ => 1) N) (pk (S*20) w N) Y (useMask s) = true → useMask s < 2^100 →
      ∃ y : ℕ → ℕ, Y = pk (S*20) y N ∧ (∀ j, y j < 2^(S*20)) ∧ (∀ j, j < N → y j ≤ 1) ∧ Nat.land (w i) (y i * useMask s) = 0 := by
    intro Y s h hu
    simp only [symOK, Bool.and_eq_true] at h
    obtain ⟨s1, s2⟩ := h
    have s1 := beq_eq s1
    have s2 := beq_eq s2
    have bY : Y < 2^(S*20*N) := by
      rw [← s1]
      exact lt_of_le_of_lt Nat.and_le_right (pk_lt (fun _ => oneW) N)
    have eY := pk_lane (S := S*20) Y N bY
    have small : ∀ j, j < N → lane (S*20) Y j ≤ 1 := by
      intro j hj
      have e : pk (S*20) (fun j => lane (S*20) Y j &&& 1) N = pk (S*20) (lane (S*20) Y) N := by
        rw [← pk_land posW (lane_lt _ _) (fun _ => oneW), eY]; exact s1
      have := pk_inj (fun j => lt_of_le_of_lt Nat.and_le_right oneW) (lane_lt _ _) e j hj
      rw [← this]
      exact Nat.and_le_right
    refine ⟨fun j => if j < N then lane (S*20) Y j else 0, ?_, ?_, ?_, ?_⟩
    · conv_lhs => rw [← eY]
      exact pk_congr fun j hj => by simp [hj]
    · intro j; simp only; split
      · exact lane_lt _ _ _
      · exact Nat.two_pow_pos _
    · intro j hj; simp only [hj, if_true]; exact small j hj
    · simp only [hi, if_true]
      have eY' : Y = pk (S*20) (fun j => if j < N then lane (S*20) Y j else 0) N := by
        conv_lhs => rw [← eY]
        exact pk_congr fun j hj => by simp [hj]
      have s2' : pk (S*20) w N &&& pk (S*20) (fun j => (if j < N then lane (S*20) Y j else 0) * useMask s) N = 0 := by
        rw [← pk_mul, ← eY']; exact s2
      rw [pk_land posW hw (fun j => ?_)] at s2'
      · have := pk_eq_zero s2' i hi
        simpa [hi] using this
      · have : (if j < N then lane (S*20) Y j else 0) ≤ 1 := by
          split
          · exact small j ‹_›
          · omega
        have := Nat.mul_le_mul_right (useMask s) this
        omega
  obtain ⟨y3, eY3, by3, small3, free3⟩ := symW Y3 3 g8 (by decide +kernel)
  obtain ⟨y2, eY2, by2, small2, free2⟩ := symW Y2 2 g9 (by decide +kernel)
  -- every successor is covered
  have cover : ∀ m : Fin 20,
      ((z (20*i+m.val)).K ≠ 0 ∧ loops (S-1) (2^(S-1)-1) 1
          (fun D => (lstep S (τ0 (20*i+m.val)) (τ0 (20*i+m.val) ^^^ τ1 (20*i+m.val)))^[T-D] init1) (z (20*i+m.val)) Ds ≠ 0) ∨
      (last = true ∧ (z (20*i+m.val)).K = 0) ∨ (y3 i = 1 ∧ 16 ≤ m.val) ∨ (y2 i = 1 ∧ 12 ≤ m.val ∧ m.val < 16) ∨
      (∃ q ∈ ps, ∃ j, q.2.1 ≤ j ∧ j < q.2.1 + total q.1 ∧ wcode ar i + plc m.val * wmul ar i = wcode q.2.2 j) := by
    intro m
    obtain ⟨i0, i1, i2⟩ := idx m.val m.isLt
    have e := congrArg (fun x => Nat.testBit x (S*(20*i+m.val))) (beq_eq g11)
    have two : 2 ≤ 2^S := by omega
    have o1 : (pk S (fun _ => 1) (20*N)).testBit (S*(20*i+m.val)) = true := by
      rw [lane_bit pos (fun _ => oneS)]; simp [i0]
    let al : ℕ → ℕ := fun j => (((z j).K + 31) >>> 5) &&& 1
    have eal : bitAt (pk S (fun _ => 1) (20*N)) (Nat.add (pkS S (20*N) z).K (pk S (fun _ => 31) (20*N))) 5 = pk S al (20*N) := by
      change ((pk S (fun j => (z j).K) (20*N) + pk S (fun _ => 31) (20*N)) >>> 5) &&& _ = _
      rw [pk_add, pk_shr_land (by omega) (fun j => by have := (bz j).K; omega) (fun _ => Nat.one_lt_two_pow (by omega))]
    have bal : ∀ j, al j ≤ 1 := fun j => Nat.and_le_right
    have alive : ∀ j, (al j).testBit 0 = true → (z j).K ≠ 0 := by
      intro j h k
      simp only [al, k] at h
      exact absurd h (by decide)
    have dead : ∀ j, (Nat.sub 1 (al j)).testBit 0 = true → (z j).K = 0 := by
      intro j h
      by_contra k
      have : al j = 1 := by
        have := (bz j).K
        change (((z j).K + 31) >>> 5) &&& 1 = 1
        rw [Nat.shiftRight_eq_div_pow, show ((z j).K + 31) / 2^5 = 1 by omega]
        rfl
      rw [this] at h
      exact absurd h (by decide)
    have blp : ∀ x, (Nat.land (pk S al (20*N)) (pk S (fun i => loops (S-1) (2^(S-1)-1) 1
        (fun D => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T-D] init1) ((lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T] init1) Ds) (20*N))).testBit (S*x) = true →
        (z x).K ≠ 0 ∧ loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (τ0 x) (τ0 x ^^^ τ1 x))^[T-D] init1) (z x) Ds ≠ 0 := by
      intro x h
      rw [show ∀ x y : ℕ, Nat.land x y = x &&& y from fun _ _ => rfl, Nat.testBit_and, lane_bit pos (fun j => by have := bal j; omega),
        lane_bit pos (fun j => by have := l2 j; omega)] at h
      simp only [Bool.and_eq_true] at h
      refine ⟨alive x h.1.2, fun k => ?_⟩
      have := h.2.2
      rw [show loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (τ0 x) (τ0 x ^^^ τ1 x))^[T-D] init1)
        ((lstep S (τ0 x) (τ0 x ^^^ τ1 x))^[T] init1) Ds = 0 from k] at this
      simp at this
    have bdead : (Nat.sub (pk S (fun _ => 1) (20*N)) (pk S al (20*N))).testBit (S*(20*i+m.val)) = true → (z (20*i+m.val)).K = 0 := by
      intro h
      rw [show Nat.sub (pk S (fun _ => 1) (20*N)) (pk S al (20*N)) = pk S (fun j => 1 - al j) (20*N) from pk_sub _ _ _ (fun j _ => bal j),
        lane_bit pos (fun j => by omega)] at h
      exact dead _ (Bool.and_eq_true_iff.mp h).2
    have bsym : ∀ (Y : ℕ) (y : ℕ → ℕ) (k : ℕ), Y = pk (S*20) y N → y i ≤ 1 →
        (∀ j, y j < 2^(S*20)) → (∀ j, j < N → y j ≤ 1) →
        (Nat.mul Y (vec S (ind k) 20)).testBit (S*(20*i+m.val)) = true → y i = 1 ∧ k ≤ m.val ∧ m.val < k+4 := by
      intro Y y k hY hy _ hall h
      have hi1 : ∀ x, ind k x ≤ 1 := fun x => by unfold ind; cases (Nat.ble k x && Nat.blt x (Nat.add k 4)) <;> decide
      have e1 : Nat.mul Y (vec S (ind k) 20) = pk S (fun x => (if x < 20*N then y (x/20) * ind k (x%20) else 0)) (20*N) := by
        rw [hY, vec_eq]
        change pk (S*20) y N * pk S (ind k) 20 = _
        rw [pk_spread _ _ _ _ (by decide)]
        exact pk_congr fun x hx => by simp [hx]
      rw [e1, lane_bit pos (fun x => ?_)] at h
      · simp only [i0, if_true, i1, i2, decide_true, Bool.true_and] at h
        have hh := hi1 m.val
        have : y i = 1 ∧ ind k m.val = 1 := by
          rcases (by omega : y i = 0 ∨ y i = 1) with a | a <;> rcases (by omega : ind k m.val = 0 ∨ ind k m.val = 1) with b | b <;>
            simp [a, b] at h ⊢
        refine ⟨this.1, ?_⟩
        have hk := this.2
        unfold ind at hk
        cases hb : (Nat.ble k m.val && Nat.blt m.val (Nat.add k 4)) with
        | false => rw [hb] at hk; exact absurd hk (by decide)
        | true =>
          obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp hb
          rw [Nat.blt_eq] at v
          exact ⟨Nat.le_of_ble_eq_true u, v⟩
      · split
        · rename_i hx
          have := Nat.mul_le_mul (hall (x/20) (by omega)) (hi1 (x%20))
          omega
        · omega
    simp only [show ∀ x y : ℕ, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, o1, Bool.or_eq_true] at e
    rw [eal] at e
    rcases e with (e | e | e) | e
    · cases last with
      | false => exact Or.inl (blp _ e)
      | true =>
        simp only [cond_true, show ∀ x y : ℕ, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, Bool.or_eq_true] at e
        rcases e with e | e
        · exact Or.inl (blp _ e)
        · exact Or.inr (Or.inl ⟨rfl, bdead e⟩)
    · obtain ⟨u, v, _⟩ := bsym Y3 y3 16 eY3 (small3 i hi) by3 small3 e
      exact Or.inr (Or.inr (Or.inl ⟨u, v⟩))
    · obtain ⟨u, v, v'⟩ := bsym Y2 y2 12 eY2 (small2 i hi) by2 small2 e
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, v'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (pass_mem pos g10 m.isLt e))))
  have children : ∀ k, (hk : k < 20) → TB (((q, a), mvm k) :: tb) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨i0, i1, i2⟩ := idx k hk
      have c0 := t0 ⟨k, hk⟩
      have c1 := t1 ⟨k, hk⟩
      simp only at c0 c1
      rcases cover ⟨k, hk⟩ with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨p, hp, j, j1, j2, hj⟩
      · simp only [hz, c0, c1] at e1 e2
        exact alive_lane hS hS' hT hD e1 e2
      · simp only [hz, c0, c1] at e2
        exact stuck_lane hT hS' (le_trans (ccard _) (hlast e1)) e2
      · rw [e1] at free3
        refine sym_step (s := 3) (Equiv.swap 3 4) (by decide) (by decide) code keybit free3 ?_ ?_ (swap3 ⟨k, hk⟩ e2)
          (ih (k-4) (by simp only at e2; omega) (by omega))
        · intro q s a h
          exact use3 q s a (by rcases h with h | h | h | h <;> simp [Fin.ext_iff, h])
        · intro q a h
          exact use3h q a (by rcases h with h | h <;> simp [Fin.ext_iff, h])
      · rw [e1] at free2
        refine sym_step (s := 2) (Equiv.swap 2 3) (by decide) (by decide) code keybit free2 ?_ ?_ (swap2 ⟨k, hk⟩ e2 e3)
          (ih (k-4) (by simp only at e2; omega) (by omega))
        · intro q s a h
          exact use2 q s a (by rcases h with h | h | h | h <;> simp [Fin.ext_iff, h])
        · intro q a h
          exact use2h q a (by rcases h with h | h <;> simp [Fin.ext_iff, h])
      · refine sub p hp j j1 j2 _ ?_ (ccard _)
        have cc := child_code hole ⟨k, hk⟩
        simp only at cc hj
        have e1 : wcode ar i = enc tb := by
          rw [code]
          exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))).symm
        have e2 : wmul ar i = (if (0 : Symbol) = a then 2^q.val else 0) + 0x40000000000 * (if (1 : Symbol) = a then 2^q.val else 0) := by
          have ek : wkey ar i = (w i >>> 84) &&& 1023 := by
            change (ar >>> (96*i + 84)) % 1024 = (((ar >>> (96*i)) % 2^96) >>> 84) &&& 1023
            rw [show 1023 = 2^10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_add,
              Nat.shiftRight_eq_div_pow _ 84, Nat.shiftRight_eq_div_pow _ 84]
            omega
          change (wkey ar i) % 32 + 0x40000000000 * ((wkey ar i) / 32) = _
          rw [ek, key]
          have : ∀ q : Fin 5, ∀ a : Symbol, 2^(q.val + 5*a.val) % 32 + 0x40000000000 * (2^(q.val + 5*a.val) / 32) =
            (if (0 : Symbol) = a then 2^q.val else 0) + 0x40000000000 * (if (1 : Symbol) = a then 2^q.val else 0) := by decide
          exact this q a
        rw [cc, ← e1, ← e2, hj]
        exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))).symm
  exact branchR first fun m => by
    obtain ⟨k, hk, rfl⟩ := all_mvm m
    exact children k hk

end BB5.Engine


/-! Groups of batches, checked in one declaration, and the program that computes their data. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- An array of `n` table codes with 96 bits per table; each table has at most `c` open entries. -/
structure Arr where
  c : ℕ
  n : ℕ
  a : ℕ

def Arr.ok (x : Arr) : Prop := ∀ i, i < x.n → Good x.c (lane 96 x.a i)

theorem Good.mono {c d w : ℕ} (h : c ≤ d) (g : Good d w) : Good c w := fun tb e k => g tb e (k.trans h)

/-- One batch: parents, masks for unused states, and where the undecided successors went. -/
structure Rec where
  T : ℕ
  arr : Arr
  y3 : ℕ
  y2 : ℕ
  ps : List Pass

def nth : List Arr → ℕ → Arr
  | [], _ => ⟨0, 0, 0⟩
  | x :: _, 0 => x
  | _ :: xs, n+1 => nth xs n

/-- Targets of the passed lanes fit: enough open entries allowed, long enough. The third component
of a pass is here the index of the target array. -/
def fits (c : ℕ) (env : List Arr) : List Pass → Bool
  | [] => true
  | p :: ps => Nat.ble c (nth env p.2.2).c && Nat.ble (Nat.add p.2.1 (total p.1)) (nth env p.2.2).n && fits c env ps

end BB5.Engine


/-! Data for the grouped check, computed while the file is read. Nothing here needs a proof: the kernel checks the data. -/

namespace BB5.Engine
open BB5.Lane

/-- Plain data of one batch: steps, open entries, number of parents, parents, masks, passed lanes. -/
abbrev RD := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Pass
abbrev AD := ℕ × ℕ × ℕ
def AD.arr : AD → Arr | (c, n, a) => ⟨c, n, a⟩
/-- Follow a coded table; the key of the first missing entry, or none after `lim` steps. -/
def scan (code lim : ℕ) : Option ℕ := Id.run do
  let t0 := code % 0x40000000000
  let t1 := code >>> 42
  let mut q := 0
  let mut a := 0
  let mut l := 0
  let mut r := 0
  for _ in [0:lim] do
    let e := (if a = 0 then t0 else t1) >>> q
    let s := if e.testBit 12 then 0 else if e.testBit 18 then 1 else if e.testBit 24 then 2 else
      if e.testBit 30 then 3 else if e.testBit 36 then 4 else 5
    if s = 5 then return some (q + 5*a)
    let w := e % 2
    if e.testBit 6 then
      a := l % 2
      l := l / 2
      r := 2 * r + w
    else
      a := r % 2
      r := r / 2
      l := 2 * l + w
    q := s
  return none

def packW (W : ℕ) (ws : Array ℕ) : ℕ := ws.foldr (fun w acc => (acc <<< W) ||| w) 0

structure Out where
  a : ℕ
  y3 : ℕ
  y2 : ℕ
  /-- stuck successors: lane and code with its open key -/
  ints : Array (ℕ × ℕ)
  /-- undecided successors: lane and code -/
  hard : Array (ℕ × ℕ)
  deriving Inhabited

/-- Simulate a few parents and list the successors that are not decided. Small numbers are much faster here. -/
def runSub (S T : ℕ) (last : Bool) (Ds : List ℕ) (ws : Array ℕ) (off : ℕ) : Array (ℕ × ℕ) × Array (ℕ × ℕ) := Id.run do
  let W := S * 20
  let N := ws.size
  let A := packW W ws
  let y3 := packW W (ws.map fun w => if w &&& useMask 3 = 0 then 1 else 0)
  let y2 := packW W (ws.map fun w => if w &&& useMask 2 = 0 then 1 else 0)
  let o := ones S (20 * N)
  let p := ones W N
  let r := ones S 20
  let mv := vec S mvf 20
  let T0 := tabs r mv (pA p A 0 0x3ffffffffff) (pA p A 84 31)
  let T1 := tabs r mv (pA p A 42 0x3ffffffffff) (pA p A 89 31)
  let H := hist (step (2^S-1) T0 (T0 ^^^ T1) o (o * 0x7df7df7df7df) (o * 0x1041041) (o * 31)) T ⟨o, 0, 0, 0, 0, 0⟩ []
  let z := get H 0
  let al := bitAt o (z.K + o * 31) 5
  let lp := al &&& loops (S-1) (2^(S-1)-1) o (get H) z Ds
  let ok := (if last then lp ||| (o - al) else lp) ||| (y3 * vec S (ind 16) 20 ||| y2 * vec S (ind 12) 20)
  let und := o ^^^ ok
  let mut ints := #[]
  let mut hard := #[]
  for i in [0:N] do
    let U := (und >>> (W*i)) % 2^W
    if U ≠ 0 then
      let live := (al >>> (W*i)) % 2^W
      let w := ws[i]!
      let key := Nat.log2 (w >>> 84)
      let sh := if key < 5 then key else key - 5 + 42
      for m in [0:20] do
        if (U >>> (S*m)) % 2 = 1 then
          let code := w % 2^84 + ((mvf m - 2^42) <<< sh)
          let x := 20*(off+i)+m
          if (live >>> (S*m)) % 2 = 1 then hard := hard.push (x, code)
          else match scan code (T+1) with
            | some k => ints := ints.push (x, code + 2^(84+k))
            | none => hard := hard.push (x, code)
  return (ints, hard)

def runBatch (S T : ℕ) (last : Bool) (Ds : List ℕ) (ws : Array ℕ) : Out := Id.run do
  let W := S * 20
  let y3 := packW W (ws.map fun w => if w &&& useMask 3 = 0 then 1 else 0)
  let y2 := packW W (ws.map fun w => if w &&& useMask 2 = 0 then 1 else 0)
  let mut ints := #[]
  let mut hard := #[]
  let sub := 32
  for k in [0:(ws.size + sub - 1) / sub] do
    let (a, b) := runSub S T last Ds (ws.extract (sub*k) (sub*k+sub)) (sub*k)
    ints := ints ++ a
    hard := hard ++ b
  return ⟨packW 96 ws, y3, y2, ints, hard⟩

def byParent (xs : Array (ℕ × ℕ)) : PL := Id.run do
  let mut out : Array (ℕ × List ℕ) := #[]
  let mut cur : Array ℕ := #[]
  let mut i := 0
  for (x, _) in xs do
    if x / 20 ≠ i then
      if cur.size > 0 then out := out.push (i, cur.toList)
      cur := #[]
      i := x / 20
    cur := cur.push (x % 20)
  if cur.size > 0 then out := out.push (i, cur.toList)
  return out.toList

/-- Split passed lanes over arrays of `N` codes, starting at position `pos`; `f` numbers the arrays. -/
def splitPass (N pos : ℕ) (xs : Array (ℕ × ℕ)) (f : ℕ → ℕ) : List Pass := Id.run do
  let mut out : Array Pass := #[]
  let mut i := 0
  while i < xs.size do
    let k := (pos + i) / N
    let off := (pos + i) % N
    let len := min (N - off) (xs.size - i)
    out := out.push (byParent (xs.extract i (i+len)), off, f k)
    i := i + len
  return out.toList

def chunks (N : ℕ) (xs : Array ℕ) : Array (Array ℕ) :=
  (Array.range ((xs.size + N - 1) / N)).map fun k => xs.extract (N*k) (N*k+N)

/-- Batches for the start codes `ws` (open entries `c`), down to `stop` open entries, `N` parents per batch.
Returns the batches and the arrays that they leave to others: first the parents with `stop` open entries, then the
undecided tables per number of open entries. External array numbers follow the numbers of the batches. -/
def build (S T N : ℕ) (Ds : List ℕ) (c stop : ℕ) (ws : Array ℕ) : List RD × List AD × ℕ := Id.run do
  let mut recs : Array (ℕ × Out × ℕ × ℕ × ℕ) := #[] -- c, out, number of parents, position ints, position hard
  let mut cur := ws
  let mut base : Array (ℕ × ℕ) := #[] -- level, first batch number
  let mut hards : Array (ℕ × Array ℕ) := #[]
  let mut lev := c
  while stop < lev do
    base := base.push (lev, recs.size)
    let mut nxt : Array ℕ := #[]
    let mut hrd : Array ℕ := #[]
    for ch in chunks N cur do
      let o := runBatch S T (lev == 2) Ds ch
      recs := recs.push (lev, o, ch.size, nxt.size, hrd.size)
      nxt := nxt ++ o.ints.map Prod.snd
      hrd := hrd ++ o.hard.map Prod.snd
    hards := hards.push (lev-1, hrd)
    cur := nxt
    lev := lev - 1
  let R := recs.size
  let front := chunks N cur
  let mut exts : Array AD := front.map fun x => (stop, x.size, packW 96 x)
  let mut hbase : Array (ℕ × ℕ) := #[]
  for (l, h) in hards do
    hbase := hbase.push (l, exts.size)
    exts := exts ++ (chunks N h).map fun x => (l, x.size, packW 96 x)
  let mut out : Array RD := #[]
  for j in [0:R] do
    let (l, o, n, pi, ph) := recs[j]!
    let here := j + 1
    let fi := fun k => if l - 1 = stop then R + k - here else ((base.find? (·.1 = l-1)).getD (0, 0)).2 + k - here
    let fh := fun k => R + ((hbase.find? (·.1 = l-1)).getD (0, 0)).2 + k - here
    out := out.push (T, l, n, o.a, o.y3, o.y2, splitPass N pi o.ints fi ++ splitPass N ph o.hard fh)
  return (out.toList, exts.toList, (cur.size))

/-- Unpack an external array. -/
def codes (x : AD) : Array ℕ := (Array.range x.2.1).map fun i => lane 96 x.2.2 i

def hards (g : List RD × List AD × ℕ) : List Arr := g.2.1.map AD.arr

end BB5.Engine


/-! The same check written with explicit recursors: the kernel needs far fewer steps. Every fast function is proved
equal to the function of the soundness proof. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- `hist` with the registers as separate arguments. -/
def runR (full T0 Tx o low mq m31 n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List St → List St :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List St → List St)
    (fun K A L R C M h => ⟨K, A, L, R, C, M⟩ :: h)
    (fun _ ih K A L R C M h =>
      (fun X => (fun D w => (fun Dm wl => (fun Ll Rl => (fun Rr =>
        ih (nextK mq m31 X) (Nat.add (Nat.land Ll o) (Nat.land Rr o))
          (Nat.add (Nat.shiftRight (Nat.sub Ll (Nat.land Ll o)) 1)
            (Nat.add (Nat.add (Nat.sub L Ll) (Nat.sub L Ll)) (Nat.sub w wl)))
          (Nat.add (Nat.shiftRight (Nat.sub Rr (Nat.land Rr o)) 1) (Nat.add (Nat.add Rl Rl) wl))
          (Nat.add C D) (Nat.lor M X) (⟨K, A, L, R, C, M⟩ :: h))
        (Nat.sub R Rl)) (Nat.land L Dm) (Nat.land R Dm)) (Nat.mul D full) (Nat.land w D))
        (Nat.land (Nat.shiftRight X 11) o) (Nat.land (Nat.shiftRight X 5) o))
        (Nat.add (Nat.land (Nat.mul K 0x41041041041) (Nat.xor T0 (Nat.land Tx (Nat.mul A 0xffffffffffff)))) low)) n

theorem runR_eq (full T0 Tx o low mq m31 n K A L R C M : ℕ) (h : List St) :
    runR full T0 Tx o low mq m31 n K A L R C M h = hist (step full T0 Tx o low mq m31) n ⟨K, A, L, R, C, M⟩ h := by
  induction n generalizing K A L R C M h with
  | zero => rfl
  | succ n ih => rw [hist_succ, step, ← ih]; rfl

def st0 : St := ⟨0, 0, 0, 0, 0, 0⟩

/-- Recursion on the list, so that no nested tails arise. -/
def getR (n : ℕ) (h : List St) : St :=
  List.rec (motive := fun _ => ℕ → St) (fun _ => st0)
    (fun s _ ih n => Nat.rec (motive := fun _ => St) s (fun m _ => ih m) n) h n

theorem getR_eq (n : ℕ) (h : List St) : getR n h = get h n := by
  induction h generalizing n with
  | nil => cases n <;> rfl
  | cons s t ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

def loopsR (S1 full1 o : ℕ) (h : List St) (z : St) (Ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun D _ ih => Nat.lor (loopD S1 full1 o D z (getR D h)) ih) Ds

theorem loopsR_eq (S1 full1 o : ℕ) (h : List St) (z : St) (Ds : List ℕ) :
    loopsR S1 full1 o h z Ds = loops S1 full1 o (get h) z Ds := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih => rw [loops, ← ih, ← getR_eq]; rfl

def lenR (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l
theorem lenR_eq (l : List ℕ) : lenR l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, ← ih]; rfl

def totalR (xs : PL) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add (lenR x.2) ih) xs
theorem totalR_eq (xs : PL) : totalR xs = total xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total, ← ih, ← lenR_eq]; rfl

def lanesR (S : ℕ) (ms : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun m _ ih => Nat.lor (Nat.shiftLeft 1 (Nat.mul S m)) ih) ms
theorem lanesR_eq (S : ℕ) (ms : List ℕ) : lanesR S ms = lanes20 S ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [lanes20, ← ih]; rfl

def pmask1R (S : ℕ) (xs : PL) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun x _ ih => Nat.lor (Nat.shiftLeft (lanesR S x.2) (Nat.mul (Nat.mul S 20) x.1)) ih) xs
theorem pmask1R_eq (S : ℕ) (xs : PL) : pmask1R S xs = pmask1 S xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [pmask1, ← ih, ← lanesR_eq]; rfl

def pmaskR (S : ℕ) (ps : List Pass) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Nat.lor (pmask1R S q.1) ih) ps
theorem pmaskR_eq (S : ℕ) (ps : List Pass) : pmaskR S ps = pmask S ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih => rw [pmask, ← ih, ← pmask1R_eq]; rfl

/-- `a && b` that looks at `b` only when needed. -/
def both (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
theorem both_eq (a b : Bool) : both a b = (a && b) := by cases a <;> rfl

def pass20R (a B i : ℕ) (ms : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun m _ ih j => both (Nat.ble (Nat.succ m) 20)
      (both (Nat.beq (Nat.add (wcode a i) (Nat.mul (plc m) (wmul a i))) (wcode B j)) (ih (Nat.succ j)))) ms
theorem pass20R_eq (a B i : ℕ) (ms : List ℕ) (j : ℕ) : pass20R a B i ms j = pass20 a B i ms j := by
  induction ms generalizing j with
  | nil => rfl
  | cons m ms ih =>
    rw [pass20, ← ih, Bool.and_assoc, ← both_eq, ← both_eq]
    rfl

def passLR (a B : ℕ) (xs : PL) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun x _ ih j => both (pass20R a B x.1 x.2 j) (ih (Nat.add j (lenR x.2)))) xs
theorem passLR_eq (a B : ℕ) (xs : PL) (j : ℕ) : passLR a B xs j = passL a B xs j := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => rw [passL, ← ih, ← both_eq, ← pass20R_eq, ← lenR_eq]; rfl

def passesR (a : ℕ) (ps : List Pass) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun q _ ih => both (passLR a q.2.2 q.1 q.2.1) ih) ps
theorem passesR_eq (a : ℕ) (ps : List Pass) : passesR a ps = passes a ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih => rw [passes, ← ih, ← both_eq, ← passLR_eq]; rfl

def vecR (S : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun m ih => Nat.add ih (Nat.shiftLeft (f m) (Nat.mul S m))) n
theorem vecR_eq (S : ℕ) (f : ℕ → ℕ) (n : ℕ) : vecR S f n = vec S f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vec, ← ih]; rfl

/-- `lane 96 a` with raw operations. -/
def lane96 (a i : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.mul 96 i)) 0x1000000000000000000000000

def chkF (S T N : ℕ) (last : Bool) (Ds : List ℕ) (a Y3 Y2 : ℕ) (ps : List Pass) : Bool :=
  let W := Nat.mul S 20
  let A := vecR W (lane96 a) N
  let n := Nat.mul 20 N
  let o := ones S n
  let p := ones W N
  let t0 := pA p A 0 0x3ffffffffff
  let t1 := pA p A 42 0x3ffffffffff
  let h0 := pA p A 84 31
  let h1 := pA p A 89 31
  let r := ones S 20
  let mv := vecR S mvf 20
  let T0 := tabs r mv t0 h0
  let T1 := tabs r mv t1 h1
  let H := runR (Nat.sub (Nat.shiftLeft 1 S) 1) T0 (Nat.xor T0 T1) o (Nat.mul o 0x7df7df7df7df)
    (Nat.mul o 0x1041041) (Nat.mul o 31) T o 0 0 0 0 0 []
  let z := getR 0 H
  let al := bitAt o (Nat.add z.K (Nat.mul o 31)) 5
  let lp := Nat.land al (loopsR (Nat.sub S 1) (Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1) o H z Ds)
  let ok0 := bif last then Nat.lor lp (Nat.sub o al) else lp
  Nat.ble 63 S && Nat.ble S 0x2000 && Nat.blt T S && Ds.all (fun D => Nat.ble 1 D && Nat.ble D T) &&
  wf p A t0 t1 h0 h1 &&
  Nat.beq (Nat.land (Nat.shiftRight z.M 47) p) p &&
  symOK p A Y3 (useMask 3) && symOK p A Y2 (useMask 2) && passesR a ps &&
  Nat.beq (Nat.lor (Nat.lor ok0 (Nat.lor (Nat.mul Y3 (vecR S (ind 16) 20)) (Nat.mul Y2 (vecR S (ind 12) 20))))
    (pmaskR S ps)) o

theorem chkF_eq (S T N : ℕ) (last : Bool) (Ds : List ℕ) (a Y3 Y2 : ℕ) (ps : List Pass) :
    chkF S T N last Ds a Y3 Y2 ps = chk S T N last Ds a Y3 Y2 ps := by
  have e : lane96 a = lane 96 a := rfl
  unfold chkF chk
  simp only [vecR_eq, runR_eq, getR_eq, loopsR_eq, passesR_eq, pmaskR_eq, e]

/-! ### Groups with one list of arrays -/

def nthR (n : ℕ) (l : List AD) : AD :=
  List.rec (motive := fun _ => ℕ → AD) (fun _ => (0, 0, 0))
    (fun x _ ih n => Nat.rec (motive := fun _ => AD) x (fun m _ => ih m) n) l n

def okA (x : AD) : Prop := x.arr.ok

theorem okA_zero : okA (0, 0, 0) := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem nthR_nil (n : ℕ) : nthR n [] = (0, 0, 0) := rfl

theorem nthR_ok {xs : List AD} (h : ∀ x ∈ xs, okA x) (n : ℕ) : okA (nthR n xs) := by
  induction xs generalizing n with
  | nil => rw [nthR_nil]; exact okA_zero
  | cons x xs ih =>
    cases n with
    | zero => exact h x List.mem_cons_self
    | succ n => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) n

theorem nthR_drop (k n : ℕ) (xs : List AD) : nthR (k + n) xs = nthR n (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    cases xs with
    | nil => rw [nthR_nil, List.drop_nil, nthR_nil]
    | cons x xs => exact ih xs

/-- Batch data: masks for unused states and the passed successors, with the number of the target array. -/
abbrev BD := ℕ × ℕ × List Pass
/-- All arrays (first those that the batches decide, then the left-over ones), and the batches. -/
abbrev Group := List AD × List BD

def fitsR (c j : ℕ) (E : List AD) (ps : List Pass) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun p _ ih => both (Nat.ble (Nat.succ j) p.2.2)
    (both (Nat.ble c (nthR p.2.2 E).1) (both (Nat.ble (Nat.add p.2.1 (totalR p.1)) (nthR p.2.2 E).2.1) ih))) ps

def resolve (E : List AD) (ps : List Pass) : List Pass :=
  List.rec (motive := fun _ => List Pass) [] (fun p _ ih => (p.1, p.2.1, (nthR p.2.2 E).2.2) :: ih) ps

def chkB (S T : ℕ) (Ds : List ℕ) (E : List AD) (j : ℕ) (b : BD) : Bool :=
  both (Nat.ble 2 (nthR j E).1) (both (fitsR (Nat.sub (nthR j E).1 1) j E b.2.2)
    (chkF S T (nthR j E).2.1 (Nat.beq (nthR j E).1 2) Ds (nthR j E).2.2 b.1 b.2.1 (resolve E b.2.2)))

def chkW (S T : ℕ) (Ds : List ℕ) (E : List AD) (bs : List BD) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun b _ ih j => both (chkB S T Ds E j b) (ih (Nat.succ j))) bs

theorem both_true {a b : Bool} (h : both a b = true) : a = true ∧ b = true := by
  rw [both_eq] at h; exact Bool.and_eq_true_iff.mp h

theorem fitsR_mem {c j : ℕ} {E : List AD} {ps : List Pass} (h : fitsR c j E ps = true) :
    ∀ p ∈ ps, j < p.2.2 ∧ c ≤ (nthR p.2.2 E).1 ∧ p.2.1 + total p.1 ≤ (nthR p.2.2 E).2.1 := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    obtain ⟨h1, h⟩ := both_true h
    obtain ⟨h2, h⟩ := both_true h
    obtain ⟨h3, h⟩ := both_true h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, ?_⟩
      rw [← totalR_eq]
      exact Nat.le_of_ble_eq_true h3
    · exact ih h p hp

theorem resolve_mem {E : List AD} {ps : List Pass} {q : Pass} (h : q ∈ resolve E ps) :
    ∃ p ∈ ps, q = (p.1, p.2.1, (nthR p.2.2 E).2.2) := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨p, List.mem_cons_self, rfl⟩
    · obtain ⟨p', h1, h2⟩ := ih h
      exact ⟨p', List.mem_cons_of_mem _ h1, h2⟩

theorem chkB_sound {S T : ℕ} {Ds : List ℕ} {E : List AD} {j : ℕ} {b : BD} (h : chkB S T Ds E j b = true)
    (later : ∀ k, j < k → okA (nthR k E)) : okA (nthR j E) := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨h2, h⟩ := both_true h
  have h1 := Nat.le_of_ble_eq_true h1
  rw [chkF_eq] at h
  intro i hi
  have hc : (nthR j E).1 = (Nat.sub (nthR j E).1 1) + 1 := by change (nthR j E).1 = ((nthR j E).1 - 1) + 1; omega
  change Good (nthR j E).1 (lane 96 (nthR j E).2.2 i)
  rw [hc]
  refine chk_sound h (fun hl => ?_) ?_ i hi
  · have := beq_eq hl
    change (nthR j E).1 - 1 ≤ 1
    omega
  · intro q hq k k1 k2
    obtain ⟨p, hp, rfl⟩ := resolve_mem hq
    obtain ⟨f1, f2, f3⟩ := fitsR_mem h2 p hp
    simp only at k1 k2 ⊢
    exact Good.mono f2 (later _ f1 k (by change k < (nthR p.2.2 E).2.1; omega))

theorem chkW_sound {S T : ℕ} {Ds : List ℕ} {E : List AD} {bs : List BD} {j : ℕ} (h : chkW S T Ds E bs j = true)
    (ext : ∀ k, j + bs.length ≤ k → okA (nthR k E)) : ∀ k, j ≤ k → okA (nthR k E) := by
  induction bs generalizing j with
  | nil => intro k hk; exact ext k (by simpa using hk)
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := both_true h
    have later := ih (j := j+1) h2 (fun k hk => ext k (by simp only [List.length_cons]; omega))
    intro k hk
    rcases Nat.lt_or_ge j k with hj | hj
    · exact later k hj
    · have : k = j := by omega
      subst this
      exact chkB_sound h1 later

/-- The arrays that a group leaves to others. -/
def rest (g : Group) : List AD := g.1.drop g.2.length

/-- The list starts with the arrays `xs`. -/
def startsW : List AD → List AD → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => both (Nat.beq y.1 x.1) (both (Nat.beq y.2.1 x.2.1) (both (Nat.beq y.2.2 x.2.2) (startsW xs ys)))

/-- The group is checked and its first arrays are `xs`. -/
def DecW (S T : ℕ) (Ds : List ℕ) (g : Group) (xs : List AD) : Prop :=
  both (startsW xs g.1) (chkW S T Ds g.1 g.2 0) = true

theorem startsW_mem {xs E : List AD} (h : startsW xs E = true) : ∀ x ∈ xs, ∃ n, nthR n E = x := by
  induction xs generalizing E with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    cases E with
    | nil => cases h
    | cons z E =>
      obtain ⟨h1, h⟩ := both_true h
      obtain ⟨h2, h⟩ := both_true h
      obtain ⟨h3, h⟩ := both_true h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨0, Prod.ext (beq_eq h1) (Prod.ext (beq_eq h2) (beq_eq h3))⟩
      · obtain ⟨n, hn⟩ := ih h x hx
        exact ⟨n+1, hn⟩

theorem decW_ok {S T : ℕ} {Ds : List ℕ} {g : Group} {xs : List AD} (h : DecW S T Ds g xs) (H : ∀ y ∈ rest g, okA y) :
    ∀ x ∈ xs, okA x := by
  obtain ⟨h1, h2⟩ := both_true h
  intro x hx
  obtain ⟨n, rfl⟩ := startsW_mem h1 x hx
  refine chkW_sound h2 (fun k hk => ?_) n (Nat.zero_le n)
  obtain ⟨n, rfl⟩ : ∃ n, k = g.2.length + n := ⟨k - g.2.length, by omega⟩
  rw [nthR_drop]
  exact nthR_ok H n

/-- All codes of a list of arrays. -/
def codesL (xs : List AD) : Array ℕ := xs.foldl (fun acc x => acc ++ codes x) #[]

/-- Data of `build` in this form. -/
def conv (x : List RD × List AD × ℕ) : Group := Id.run do
  let mut bs : Array BD := #[]
  let mut own : Array AD := #[]
  for (_, c, n, a, y3, y2, ps) in x.1 do
    let j := own.size
    own := own.push (c, n, a)
    bs := bs.push (y3, y2, ps.map fun (p, off, k) => (p, off, k + j + 1))
  return (own.toList ++ x.2.1, bs.toList)

end BB5.Engine


/-! Second pass: given tables (no successors) with longer runs on wider lanes, and splitting a list of tables. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Half table number `off + i` of an array: `c = 0` for scanned symbol 0, `c = 42` for scanned symbol 1. -/
def half (a off c i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight a (Nat.add (Nat.mul 96 (Nat.add off i)) c)) 0x40000000000

def chkD (S T N off : ℕ) (last : Bool) (Ds : List ℕ) (a : ℕ) : Bool :=
  let o := ones S N
  let T0 := vecR S (half a off 0) N
  let T1 := vecR S (half a off 42) N
  let H := runR (Nat.sub (Nat.shiftLeft 1 S) 1) T0 (Nat.xor T0 T1) o (Nat.mul o 0x7df7df7df7df)
    (Nat.mul o 0x1041041) (Nat.mul o 31) T o 0 0 0 0 0 []
  let z := getR 0 H
  let al := bitAt o (Nat.add z.K (Nat.mul o 31)) 5
  let lp := Nat.land al (loopsR (Nat.sub S 1) (Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1) o H z Ds)
  Nat.ble 63 S && Nat.ble S 0x2000 && Nat.blt T S && Ds.all (fun D => Nat.ble 1 D && Nat.ble D T) &&
  Nat.beq (bif last then Nat.lor lp (Nat.sub o al) else lp) o

theorem chkD_sound {S T N off c : ℕ} {last : Bool} {Ds : List ℕ} {a : ℕ} (ok : chkD S T N off last Ds a = true)
    (hlast : last = true → c ≤ 1) {i : ℕ} (hi : i < N) {tb : Program 5} (code : enc tb = wcode a (off + i))
    (card : (holes tb).card ≤ c) : TB tb := by
  unfold chkD at ok
  simp only [vecR_eq, vec_eq, runR_eq, getR_eq, loopsR_eq, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := ok
  have hS : 63 ≤ S := Nat.le_of_ble_eq_true g1
  have hS' : S ≤ 0x2000 := Nat.le_of_ble_eq_true g2
  have hT : T < S := by rwa [Nat.blt_eq] at g3
  have hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T := by
    intro D h
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp g4 D h)
    exact ⟨Nat.le_of_ble_eq_true x, Nat.le_of_ble_eq_true y⟩
  have pos : 0 < S := by omega
  have p48' := p48 hS
  have oneS : 1 < 2^S := Nat.one_lt_two_pow (by omega)
  set τ0 := half a off 0 with hτ0
  set τ1 := half a off 42 with hτ1
  have b0 : ∀ i, τ0 i < 2^48 := fun i => (Nat.mod_lt _ (by decide)).trans (by decide : 0x40000000000 < 2^48)
  have b1 : ∀ i, τ1 i < 2^48 := fun i => (Nat.mod_lt _ (by decide)).trans (by decide : 0x40000000000 < 2^48)
  have bx : ∀ i, τ0 i ^^^ τ1 i < 2^48 := fun i => Nat.xor_lt_two_pow (b0 i) (b1 i)
  have em : ∀ c, Nat.mul (pk S (fun _ => 1) N) c = pk S (fun _ => c) N := fun c => by
    rw [show Nat.mul (pk S (fun _ => 1) N) c = pk S (fun _ => 1) N * c from rfl, pk_mul]; simp
  have ex : Nat.xor (pk S τ0 N) (pk S τ1 N) = pk S (fun i => τ0 i ^^^ τ1 i) N :=
    pk_xor pos (fun i => (b0 i).trans p48') (fun i => (b1 i).trans p48') _
  have ei : (⟨pk S (fun _ => 1) N, 0, 0, 0, 0, 0⟩ : St) = pkS S N fun _ => init1 := by simp only [pkS, init1, pk_zero]
  have efull : Nat.sub (Nat.shiftLeft 1 S) 1 = 2^S - 1 := congrArg (· - 1) (Nat.one_shiftLeft S)
  have efull1 : Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1 = 2^(S-1) - 1 := congrArg (· - 1) (Nat.one_shiftLeft (S-1))
  rw [ones_eq pos, ex, em, em, em, efull, ei] at g5
  set F := step (2^S-1) (pk S τ0 N) (pk S (fun i => τ0 i ^^^ τ1 i) N) (pk S (fun _ => 1) N)
    (pk S (fun _ => 0x7df7df7df7df) N) (pk S (fun _ => 0x1041041) N) (pk S (fun _ => 31) N) with hF
  set g := get (hist F T (pkS S N fun _ => init1) []) with hgdef
  have hg : ∀ D ≤ T, g D = pkS S N fun i => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T-D] init1 := by
    intro D h
    rw [hgdef, get_hist F T D h, hF, iter_pk hS b0 bx _ (by omega)]
  obtain ⟨l1, l2⟩ := loops_pk hS hT hS' τ0 (fun i => τ0 i ^^^ τ1 i) Ds hD hg
  rw [efull1, show Nat.sub S 1 = S - 1 from rfl, l1] at g5
  set z : ℕ → St := fun i => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T] init1 with hz
  have bz : ∀ i, Bd T (z i) := fun i => run_bd T hT.le
  rw [hg 0 (Nat.zero_le _)] at g5
  simp only [Nat.sub_zero] at g5
  have w84 : ∀ x : ℕ, x % 0x1000000000000000000000 % 0x40000000000 = x % 0x40000000000 := fun x => by omega
  have t0 : τ0 i = hwm tb none 0 := by
    rw [hwm_none, ← (enc_low tb).1, code]
    exact (w84 _).symm
  have t1 : τ1 i = hwm tb none 1 := by
    rw [hwm_none, ← (enc_low tb).2, code]
    change (a >>> (96*(off+i) + 42)) % 0x40000000000 = (a >>> (96*(off+i))) % 0x1000000000000000000000 / 2^42
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 42]
    omega
  have e := congrArg (fun x => Nat.testBit x (S*i)) (beq_eq g5)
  have o1 : (pk S (fun _ => 1) N).testBit (S*i) = true := by rw [lane_bit pos (fun _ => oneS)]; simp [hi]
  let al : ℕ → ℕ := fun j => (((z j).K + 31) >>> 5) &&& 1
  have eal : bitAt (pk S (fun _ => 1) N) (Nat.add (pkS S N z).K (pk S (fun _ => 31) N)) 5 = pk S al N := by
    change ((pk S (fun j => (z j).K) N + pk S (fun _ => 31) N) >>> 5) &&& _ = _
    rw [pk_add, pk_shr_land (by omega) (fun j => by have := (bz j).K; omega) (fun _ => Nat.one_lt_two_pow (by omega))]
  have bal : ∀ j, al j ≤ 1 := fun j => Nat.and_le_right
  have alive : (al i).testBit 0 = true → (z i).K ≠ 0 := by
    intro h k
    simp only [al, k] at h
    exact absurd h (by decide)
  have dead : (1 - al i).testBit 0 = true → (z i).K = 0 := by
    intro h
    by_contra k
    have : al i = 1 := by
      have := (bz i).K
      change (((z i).K + 31) >>> 5) &&& 1 = 1
      rw [Nat.shiftRight_eq_div_pow, show ((z i).K + 31) / 2^5 = 1 by omega]
      rfl
    rw [this] at h
    exact absurd h (by decide)
  simp only [o1] at e
  rw [eal] at e
  have good : ∀ h : (Nat.land (pk S al N) (pk S (fun i => loops (S-1) (2^(S-1)-1) 1
      (fun D => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T-D] init1) ((lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T] init1) Ds) N)).testBit (S*i) = true,
      TB tb := by
    intro h
    rw [show ∀ x y : ℕ, Nat.land x y = x &&& y from fun _ _ => rfl, Nat.testBit_and, lane_bit pos (fun j => by have := bal j; omega),
      lane_bit pos (fun j => by have := l2 j; omega)] at h
    simp only [Bool.and_eq_true] at h
    have k1 := alive h.1.2
    have k2 := h.2.2
    simp only [hz, t0, t1] at k1 k2
    refine alive_lane hS hS' hT hD k1 fun k => ?_
    rw [k] at k2
    simp at k2
  cases last with
  | false => exact good e
  | true =>
    simp only [cond_true, show ∀ x y : ℕ, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, Bool.or_eq_true] at e
    rcases e with e | e
    · exact good e
    · rw [show Nat.sub (pk S (fun _ => 1) N) (pk S al N) = pk S (fun j => 1 - al j) N from pk_sub _ _ _ (fun j _ => bal j),
        lane_bit pos (fun j => by omega)] at e
      have k := dead (Bool.and_eq_true_iff.mp e).2
      simp only [hz, t0, t1] at k
      exact stuck_lane hT hS' (le_trans card (hlast rfl)) k

/-! ### Data for the second pass -/

end BB5.Engine

/-! One kernel check for many finite-automaton certificates: lane `i` (bit `i` of every number) is one table.
`Mis q a`, `L q a t b`, `R q a t b` are the lanes whose entry `(q, a)` is missing, or goes to state `t`, writes `b` and
moves left or right; `F a l l'` are the lanes whose left automaton goes from `l` to `l'` on `a`. The relation on the
right half tape is computed by iteration; only the final closure test has to be trusted, and `lane_sound` proves it. -/

namespace RegLane

open Turing Turing.BusyBeaver BeaverBound

section Ops

noncomputable def nth {α : Type} (d : α) (l : List α) (i : ℕ) : α :=
  @List.rec α (fun _ => ℕ → α) (fun _ => d) (fun x _ ih i => @Nat.rec (fun _ => α) x (fun j _ => ih j) i) l i

noncomputable def orL {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  @List.rec α (fun _ => ℕ) 0 (fun x _ ih => Nat.lor (f x) ih) l

noncomputable def fold {α β : Type} (f : α → β → β) (l : List α) (b : β) : β :=
  @List.rec α (fun _ => β → β) (fun b => b) (fun x _ ih b => ih (f x b)) l b

/-- `acc ||| (m &&& row)`, elementwise -/
noncomputable def orAnd (m : ℕ) (row : List ℕ) : List ℕ → List ℕ :=
  @List.rec ℕ (fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun x _ ih acc => @List.rec ℕ (fun _ => List ℕ) [] (fun y ys _ => Nat.lor y (Nat.land m x) :: ih ys) acc) row

/-- row vector times matrix, added to `z` -/
noncomputable def mulRow (z r : List ℕ) (M : List (List ℕ)) : List ℕ :=
  @List.rec ℕ (fun _ => List (List ℕ) → List ℕ → List ℕ) (fun _ acc => acc)
    (fun x _ ih M acc => @List.rec (List ℕ) (fun _ => List ℕ) acc
      (fun row rows _ => ih rows (bif Nat.beq x 0 then acc else orAnd x row acc)) M) r M z

/-- lanes of `m` where some entry of `x` is set and the same entry of `y` is not -/
noncomputable def miss (m : ℕ) (x y : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun a _ ih y => @List.rec ℕ (fun _ => ℕ) (Nat.lor (Nat.land m a) (ih []))
      (fun b bs _ => Nat.lor (Nat.xor (Nat.land m a) (Nat.land (Nat.land m a) b)) (ih bs)) y) x y

noncomputable def lacks (m y : ℕ) : ℕ := Nat.xor m (Nat.land m y)

variable {α : Type}

theorem nth_eq (d : α) (l : List α) (i : ℕ) : nth d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [nth]
  | cons x l ih => cases i with
    | zero => simp [nth]
    | succ i => simpa [nth] using ih i

theorem orL_false {l : List α} {f : α → ℕ} {i : ℕ} (h : (orL l f).testBit i = false) :
    ∀ x ∈ l, (f x).testBit i = false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h' : (f x ||| orL l f).testBit i = false := h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h'
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h'.1
    · exact ih h'.2 y hy

theorem orAnd_cons (m x y : ℕ) (row ys : List ℕ) :
    orAnd m (x :: row) (y :: ys) = (y ||| (m &&& x)) :: orAnd m row ys := rfl

theorem orAnd_length (m : ℕ) (row acc : List ℕ) : (orAnd m row acc).length = acc.length := by
  induction row generalizing acc with
  | nil => rfl
  | cons x row ih => cases acc with
    | nil => rfl
    | cons y ys => rw [orAnd_cons, List.length_cons, ih, List.length_cons]

theorem orAnd_left {m i u : ℕ} {row acc : List ℕ} (h : (acc.getD u 0).testBit i = true) :
    ((orAnd m row acc).getD u 0).testBit i = true := by
  induction row generalizing acc u with
  | nil => exact h
  | cons x row ih => cases acc with
    | nil => simp at h
    | cons y ys => cases u with
      | zero => rw [orAnd_cons]; simp only [List.getD_cons_zero] at h ⊢; rw [Nat.testBit_or, h, Bool.true_or]
      | succ u => rw [orAnd_cons]; simp only [List.getD_cons_succ] at h ⊢; exact ih h

theorem orAnd_right {m i u : ℕ} {row acc : List ℕ} (hu : u < acc.length) (hm : m.testBit i = true)
    (h : (row.getD u 0).testBit i = true) : ((orAnd m row acc).getD u 0).testBit i = true := by
  induction row generalizing acc u with
  | nil => simp at h
  | cons x row ih => cases acc with
    | nil => simp at hu
    | cons y ys => cases u with
      | zero =>
        rw [orAnd_cons]; simp only [List.getD_cons_zero] at h ⊢
        rw [Nat.testBit_or, Nat.testBit_and, hm, h, Bool.and_true, Bool.or_true]
      | succ u => rw [orAnd_cons]; simp only [List.getD_cons_succ] at h ⊢; exact ih (by simpa using hu) h

theorem lacks_false {m y i : ℕ} (h : (lacks m y).testBit i = false) (hm : m.testBit i = true) :
    y.testBit i = true := by
  have h' : (m ^^^ (m &&& y)).testBit i = false := h
  rw [Nat.testBit_xor, Nat.testBit_and, hm, Bool.true_and] at h'
  simpa using h'

end Ops

/-- A batch of tables and of left automata with `D` states. -/
structure Batch where
  D : ℕ
  DS : List ℕ
  z : List ℕ
  all : ℕ
  Mis : List (List ℕ)
  L : List (List (List (List ℕ)))
  R : List (List (List (List ℕ)))
  F : List (List (List ℕ))

namespace Batch

variable (β : Batch)

noncomputable def mis (q a : ℕ) : ℕ := nth 0 (nth [] β.Mis q) a
noncomputable def lft (q a t b : ℕ) : ℕ := nth 0 (nth [] (nth [] (nth [] β.L q) a) t) b
noncomputable def rgt (q a t b : ℕ) : ℕ := nth 0 (nth [] (nth [] (nth [] β.R q) a) t) b
noncomputable def nxt (a l l' : ℕ) : ℕ := nth 0 (nth [] (nth [] β.F a) l) l'
noncomputable def node (q l : ℕ) : ℕ := Nat.succ (Nat.add (Nat.mul q β.D) l)
noncomputable def sel (a : ℕ) (E G : List (List ℕ)) : List (List ℕ) := @Nat.rec (fun _ => List (List ℕ)) E (fun _ _ => G) a
/-- read `a₁` in state `(t, l₁)`, then `b` -/
noncomputable def two (E G : List (List ℕ)) (t l₁ a₁ b : ℕ) : List ℕ :=
  mulRow β.z (nth [] (sel a₁ E G) (β.node t l₁)) (sel b E G)

/-- Lanes where `E` (symbol 0), `G` (symbol 1) or `B` (nodes met on blanks) violates a condition. -/
noncomputable def bad (E G : List (List ℕ)) (B : List ℕ) : ℕ :=
  Nat.lor (nth 0 B 0) (Nat.lor (lacks β.all (nth 0 B (β.node 0 0)))
  (Nat.lor (miss β.all (mulRow β.z B E) B)
  (orL [0, 1] fun a => Nat.lor (lacks β.all (nth 0 (nth [] (sel a E G) 0) 0))
    (orL [0, 1, 2, 3, 4] fun q => orL β.DS fun l =>
      Nat.lor (lacks (β.mis q a) (nth 0 (nth [] (sel a E G) (β.node q l)) 0))
      (orL [0, 1, 2, 3, 4] fun t => orL [0, 1] fun b =>
        Nat.lor (orL β.DS fun l' => lacks (Nat.land (β.rgt q a t b) (β.nxt b l l'))
            (nth 0 (nth [] (sel a E G) (β.node q l)) (β.node t l')))
          (orL β.DS fun l₁ => orL [0, 1] fun a₁ =>
            bif Nat.beq (Nat.land (β.lft q a t b) (β.nxt a₁ l₁ l)) 0 then 0 else
              miss (Nat.land (β.lft q a t b) (β.nxt a₁ l₁ l)) (β.two E G t l₁ a₁ b)
                (nth [] (sel a E G) (β.node q l))))))))

/-- Lane `i` holds the table `tb` and the automaton `next`. -/
structure Holds (i : ℕ) (tb : Program 5) (next : Fin 2 → Fin β.D → Fin β.D) : Prop where
  all : β.all.testBit i = true
  mis : ∀ (q : Fin 5) (a : Fin 2), tb.get (q, a) = none → (β.mis q.val a.val).testBit i = true
  lft : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m → m.left = true →
    (β.lft q.val a.val m.state.val m.write.val).testBit i = true
  rgt : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m → m.left = false →
    (β.rgt q.val a.val m.state.val m.write.val).testBit i = true
  nxt : ∀ (a : Fin 2) (l : Fin β.D), (β.nxt a.val l.val (next a l).val).testBit i = true

end Batch

/-- The subset construction for any relation that satisfies the conditions of a certificate. -/
theorem tabReg_of_rel {D : ℕ} (tb : Program 5) (next : Fin 2 → Fin D → Fin D) (l₀ : Fin D) (h₀ : next 0 l₀ = l₀)
    (edge : Option (Fin 5 × Fin D) → Fin 2 → Option (Fin 5 × Fin D) → Prop) (blank : Option (Fin 5 × Fin D) → Prop)
    (edge_none : ∀ a q, edge none a q ↔ q = none) (hstart : blank (some (0, l₀))) (hsink : ¬ blank none)
    (hclosed : ∀ p q, blank p → edge p 0 q → blank q)
    (hmis : ∀ q a l, tb.get (q, a) = none → edge (some (q, l)) a none)
    (hright : ∀ q a l m, tb.get (q, a) = some m → m.left = false → edge (some (q, l)) a (some (m.state, next m.write l)))
    (hleft : ∀ q a m, tb.get (q, a) = some m → m.left = true → ∀ l' a' s t, edge (some (m.state, l')) a' s →
      edge s m.write t → edge (some (q, next a' l')) a t) : TabReg tb := by
  classical
  let N := Option (Fin 5 × Fin D)
  let g : Fin 2 → Set N → Set N := fun a X => {p | ∃ q, edge p a q ∧ q ∈ X}
  let B : Set N := {p | ∃ k, (g 0)^[k] {none} p}
  have hB : g 0 B = B := by
    ext p
    constructor
    · rintro ⟨q, hq, k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨q, hq, hk⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        obtain rfl : p = none := hk
        exact ⟨none, (edge_none 0 none).mpr rfl, 0, rfl⟩
      | succ k =>
        rw [Function.iterate_succ_apply'] at hk
        obtain ⟨q, hq, hk⟩ := hk
        exact ⟨q, hq, k, hk⟩
  have safe : ∀ p : N, blank p → p ∉ B := by
    rintro p hp ⟨k, hk⟩
    induction k generalizing p with
    | zero =>
      obtain rfl : p = none := hk
      exact hsink hp
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk
      obtain ⟨q, hq, hk⟩ := hk
      exact ih q (hclosed p q hp hq) hk
  refine ⟨Fin D, Set N, inferInstance, inferInstance, l₀, B, next, g,
    fun q a l X => none ∈ X ∧ some (q, l) ∉ g a X, h₀, hB, ⟨⟨0, rfl⟩, ?_⟩, ?_⟩
  · rw [hB]
    exact safe _ hstart
  rintro q a l X ⟨hX, hq⟩
  have sink_mem : ∀ a, none ∈ g a X := fun a => ⟨none, (edge_none a none).mpr rfl, hX⟩
  cases hget : tb.get (q, a) with
  | none => exact (hq ⟨none, hmis q a l hget, hX⟩).elim
  | some m =>
    refine ⟨m, rfl, ?_⟩
    cases hdir : m.left with
    | false =>
      refine Or.inl ⟨rfl, fun a' X' hX' => ⟨?_, ?_⟩⟩
      · rw [← hX'] at hX
        obtain ⟨p, hp, hmem⟩ := hX
        rwa [(edge_none a' p).mp hp] at hmem
      · rw [hX']
        exact fun h => hq ⟨_, hright q a l m hget hdir, h⟩
    | true =>
      refine Or.inr ⟨rfl, fun a' l' hl' => ⟨sink_mem _, ?_⟩⟩
      rintro ⟨s, hs, t, ht, hmem⟩
      exact hq ⟨t, hl' ▸ hleft q a m hget hdir l' a' s t hs ht, hmem⟩

/-! Finding the relation: iterate from the forced edges. Nothing about this part has to be proved. -/

namespace Batch

variable (β : Batch)

noncomputable def ok (l : List ℕ) : Bool := @List.rec ℕ (fun _ => Bool) true (fun x _ ih => bif Nat.ble x x then ih else false) l
noncomputable def okM (l : List (List ℕ)) : Bool := @List.rec _ (fun _ => Bool) true (fun x _ ih => bif ok x then ih else false) l

/-- the row of the halting node, then the rows `(q, l)` -/
noncomputable def rows (f : ℕ → ℕ → List ℕ) : List (List ℕ) :=
  (β.all :: (@List.rec ℕ (fun _ => List ℕ) [] (fun _ t _ => t) β.z)) ::
    @List.rec ℕ (fun _ => List (List ℕ)) [] (fun q _ ih => @List.rec ℕ (fun _ => List (List ℕ)) ih (fun l _ ih2 => f q l :: ih2) β.DS)
      [0, 1, 2, 3, 4]

noncomputable def init (a : ℕ) : List (List ℕ) :=
  β.rows fun q l => β.mis q a :: @List.rec ℕ (fun _ => List ℕ) []
    (fun t _ ih => @List.rec ℕ (fun _ => List ℕ) ih
      (fun l2 _ ih2 => Nat.lor (Nat.land (β.rgt q a t 0) (β.nxt 0 l l2)) (Nat.land (β.rgt q a t 1) (β.nxt 1 l l2)) :: ih2) β.DS)
    [0, 1, 2, 3, 4]

noncomputable def stepRow (E G : List (List ℕ)) (a q l : ℕ) (old : List ℕ) : List ℕ :=
  fold (fun t acc => fold (fun b acc => bif Nat.beq (β.lft q a t b) 0 then acc else
    fold (fun l₁ acc => fold (fun a₁ acc => bif Nat.beq (Nat.land (β.lft q a t b) (β.nxt a₁ l₁ l)) 0 then acc else
      orAnd (Nat.land (β.lft q a t b) (β.nxt a₁ l₁ l)) (β.two E G t l₁ a₁ b) acc) [0, 1] acc) β.DS acc) [0, 1] acc)
    [0, 1, 2, 3, 4] old

noncomputable def step (E G : List (List ℕ)) (a : ℕ) : List (List ℕ) :=
  β.rows fun q l => β.stepRow E G a q l (nth [] (sel a E G) (β.node q l))

noncomputable def iter (k : ℕ) : List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → Bool) → Bool :=
  @Nat.rec (fun _ => List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → Bool) → Bool) (fun E G c => c E G)
    (fun _ ih E G c => bif okM E && okM G then ih (β.step E G 0) (β.step E G 1) c else false) k

noncomputable def iterB (E : List (List ℕ)) (k : ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  @Nat.rec (fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun B c => c B)
    (fun _ ih B c => bif ok B then ih (mulRow B B E) c else false) k

/-- the node `(0, 0)` -/
noncomputable def B₀ : List ℕ :=
  0 :: β.all :: (@List.rec ℕ (fun _ => List ℕ) [] (fun _ t _ => t) (@List.rec ℕ (fun _ => List ℕ) [] (fun _ t _ => t) β.z))

/-- `k` rounds for the relation, `kb` rounds for the nodes met on blanks, then the closure test for all lanes. -/
noncomputable def check (k kb : ℕ) : Bool :=
  β.iter k (β.init 0) (β.init 1) fun E G => iterB E kb β.B₀ fun B => Nat.beq (β.bad E G B) 0

end Batch

end RegLane


/-! Two fixed automata, one per half tape: a finite certificate is a set of classes (state, symbol, left class, right
class) closed under one step. All tables of a batch are checked together, one bit per table. Only `Pair.bad` is trusted. -/

namespace PairLane

open Turing Turing.BusyBeaver BeaverBound

/-- `n` lanes: lane `i` (bit `i` of every number) is one table. `N q a t`: next state is `t`; `W q a`: writes 1;
`V q a`: moves left. `f`, `g`: the two automata, digit `2 l + a`. -/
structure Pair where
  LS : List ℕ
  RS : List ℕ
  f : List ℕ
  g : List ℕ
  all : ℕ
  N : List (List (List ℕ))
  W : List (List ℕ)
  V : List (List ℕ)

noncomputable def nth {α : Type} (d : α) (l : List α) (i : ℕ) : α :=
  @List.rec α (fun _ => Nat → α) (fun _ => d) (fun x _ ih i => @Nat.rec (fun _ => α) x (fun j _ => ih j) i) l i
noncomputable def orL {α : Type} (l : List α) (f : α → Nat) : ℕ := @List.rec α (fun _ => Nat) 0 (fun x _ ih => Nat.lor (f x) ih) l
noncomputable def fold {α β : Type} (f : α → β → β) (l : List α) (b : β) : β :=
  @List.rec α (fun _ => β → β) (fun b => b) (fun x _ ih b => ih (f x b)) l b
noncomputable def mp {α β : Type} (f : α → β) (l : List α) : List β := @List.rec α (fun _ => List β) [] (fun x _ ih => f x :: ih) l
/-- `acc ||| (m &&& row)`, elementwise -/
noncomputable def orAnd (m : ℕ) (row : List ℕ) : List ℕ → List ℕ :=
  @List.rec Nat (fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun x _ ih acc => @List.rec Nat (fun _ => List ℕ) [] (fun y ys _ => Nat.lor y (Nat.land m x) :: ih ys) acc) row
noncomputable def lacks (m y : ℕ) : ℕ := Nat.xor m (Nat.land m y)
noncomputable def ok (l : List ℕ) : Bool := @List.rec Nat (fun _ => Bool) true (fun x _ ih => bif Nat.ble x x then ih else false) l
noncomputable def okM (l : List (List ℕ)) : Bool := @List.rec _ (fun _ => Bool) true (fun x _ ih => bif ok x then ih else false) l
noncomputable def okS (l : List (List (List ℕ))) : Bool := @List.rec _ (fun _ => Bool) true (fun x _ ih => bif okM x then ih else false) l

namespace Pair
variable (β : Pair)

noncomputable def nx (q a t : ℕ) : ℕ := nth 0 (nth [] (nth [] β.N q) a) t
noncomputable def wr (q a : ℕ) : ℕ := nth 0 (nth [] β.W q) a
noncomputable def lf (q a : ℕ) : ℕ := nth 0 (nth [] β.V q) a
/-- lanes whose entry `(q, a)` is: next state `t`, write `b`, move left (`d = 1`) or right (`d = 0`) -/
noncomputable def ins (q a t b d : ℕ) : ℕ :=
  Nat.land (Nat.land (β.nx q a t) (@Nat.rec (fun _ => Nat) (Nat.xor β.all (β.wr q a)) (fun _ _ => β.wr q a) b))
    (@Nat.rec (fun _ => Nat) (Nat.xor β.all (β.lf q a)) (fun _ _ => β.lf q a) d)
noncomputable def mis (q a : ℕ) : ℕ := Nat.xor β.all (orL [0, 1, 2, 3, 4] fun t => β.nx q a t)
noncomputable def fn (a l : ℕ) : ℕ := nth 0 β.f (Nat.add (Nat.mul 2 l) a)
noncomputable def gn (a r : ℕ) : ℕ := nth 0 β.g (Nat.add (Nat.mul 2 r) a)
noncomputable def row (S : List (List (List ℕ))) (q a l : ℕ) : List ℕ := nth [] (nth [] S (Nat.add (Nat.mul 2 q) a)) l
/-- all classes met by an instruction `(t, b, d)` with left class `l`, listed by right class -/
noncomputable def met (S : List (List (List ℕ))) (t b d l : ℕ) : List ℕ :=
  fold (fun q acc => fold (fun a acc => bif Nat.beq (β.ins q a t b d) 0 then acc else
    orAnd (β.ins q a t b d) (row S q a l) acc) [0, 1] acc) [0, 1, 2, 3, 4] (mp (fun _ => 0) β.RS)

noncomputable def step (S : List (List (List ℕ))) : List (List (List ℕ)) :=
  @List.rec Nat (fun _ => List (List (List ℕ))) [] (fun t _ ih => @List.rec Nat (fun _ => List (List (List ℕ))) ih (fun a _ ih2 =>
    mp (fun l => mp (fun r => Nat.lor (nth 0 (row S t a l) r) (orL [0, 1] fun b => Nat.lor
      (orL β.LS fun l₀ => bif Nat.beq (β.fn b l₀) l then nth 0 (β.met S t b 0 l₀) (β.gn a r) else 0)
      (orL β.RS fun r₀ => bif Nat.beq (β.gn b r₀) r then nth 0 (β.met S t b 1 (β.fn a l)) r₀ else 0))) β.RS) β.LS :: ih2) [0, 1]) [0, 1, 2, 3, 4]

noncomputable def iter (k : ℕ) : List (List (List ℕ)) → (List (List (List ℕ)) → Bool) → Bool :=
  @Nat.rec (fun _ => List (List (List ℕ)) → (List (List (List ℕ)) → Bool) → Bool) (fun S c => c S)
    (fun _ ih S c => bif okS S then ih (β.step S) c else false) k

noncomputable def init : List (List (List ℕ)) :=
  mp (fun i => mp (fun l => mp (fun r => bif Nat.beq (Nat.add i (Nat.add l r)) 0 then β.all else 0) β.RS) β.LS) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- lanes where `S` misses the start, is not closed, or meets a missing entry -/
noncomputable def bad (S : List (List (List ℕ))) : ℕ :=
  Nat.lor (lacks β.all (nth 0 (row S 0 0 0) 0)) (Nat.lor
    (orL [0, 1, 2, 3, 4] fun q => orL [0, 1] fun a => orL β.LS fun l => orL β.RS fun r =>
      Nat.land (β.mis q a) (nth 0 (row S q a l) r))
    (orL [0, 1, 2, 3, 4] fun t => orL [0, 1] fun b => orL [0, 1] fun a => orL β.LS fun l => orL β.RS fun r => Nat.lor
      (lacks (nth 0 (β.met S t b 0 l) (β.gn a r)) (nth 0 (row S t a (β.fn b l)) r))
      (lacks (nth 0 (β.met S t b 1 (β.fn a l)) r) (nth 0 (row S t a l) (β.gn b r)))))

noncomputable def check (k : ℕ) : Bool := β.iter k β.init fun S => Nat.beq (β.bad S) 0
end Pair

theorem nth_eq {α : Type} (d : α) (l : List α) (i : ℕ) : nth d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [nth]
  | cons x l ih => cases i with
    | zero => simp [nth]
    | succ i => simpa [nth] using ih i

theorem orL_false {α : Type} {l : List α} {f : α → ℕ} {i : ℕ} (h : (orL l f).testBit i = false) :
    ∀ x ∈ l, (f x).testBit i = false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h' : (f x ||| orL l f).testBit i = false := h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h'
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h'.1
    · exact ih h'.2 y hy

theorem orL_true {α : Type} {l : List α} {f : α → ℕ} {i : ℕ} (h : (orL l f).testBit i = true) :
    ∃ x ∈ l, (f x).testBit i = true := by
  by_contra hn
  push Not at hn
  have : ∀ l' : List α, (∀ x ∈ l', x ∈ l) → (orL l' f).testBit i = false := by
    intro l'
    induction l' with
    | nil => intro _; exact Nat.zero_testBit i
    | cons x l' ih =>
      intro hx
      change (f x ||| orL l' f).testBit i = false
      rw [Nat.testBit_or, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)), Bool.or_false]
      simpa using hn x (hx x (by simp))
  rw [this l (fun _ hx => hx)] at h
  cases h

theorem orAnd_cons (m x y : ℕ) (row ys : List ℕ) :
    orAnd m (x :: row) (y :: ys) = (y ||| (m &&& x)) :: orAnd m row ys := rfl

theorem orAnd_length (m : ℕ) (row acc : List ℕ) : (orAnd m row acc).length = acc.length := by
  induction row generalizing acc with
  | nil => rfl
  | cons x row ih => cases acc with
    | nil => rfl
    | cons y ys => rw [orAnd_cons, List.length_cons, ih, List.length_cons]

theorem orAnd_left {m i u : ℕ} {row acc : List ℕ} (h : (acc.getD u 0).testBit i = true) :
    ((orAnd m row acc).getD u 0).testBit i = true := by
  induction row generalizing acc u with
  | nil => exact h
  | cons x row ih => cases acc with
    | nil => simp at h
    | cons y ys => cases u with
      | zero => rw [orAnd_cons]; simp only [List.getD_cons_zero] at h ⊢; rw [Nat.testBit_or, h, Bool.true_or]
      | succ u => rw [orAnd_cons]; simp only [List.getD_cons_succ] at h ⊢; exact ih h

theorem orAnd_right {m i u : ℕ} {row acc : List ℕ} (hu : u < acc.length) (hm : m.testBit i = true)
    (h : (row.getD u 0).testBit i = true) : ((orAnd m row acc).getD u 0).testBit i = true := by
  induction row generalizing acc u with
  | nil => simp at h
  | cons x row ih => cases acc with
    | nil => simp at hu
    | cons y ys => cases u with
      | zero =>
        rw [orAnd_cons]; simp only [List.getD_cons_zero] at h ⊢
        rw [Nat.testBit_or, Nat.testBit_and, hm, h, Bool.and_true, Bool.or_true]
      | succ u => rw [orAnd_cons]; simp only [List.getD_cons_succ] at h ⊢; exact ih (by simpa using hu) h

/-- What a step keeps, and what the step of one chosen element adds, holds after the whole fold. -/
theorem fold_ge {α β : Type} {f : α → β → β} {l : List α} {x₀ : α} (hx : x₀ ∈ l) (I P : β → Prop)
    (hI : ∀ x b, I b → I (f x b)) (hP : ∀ x b, P b → P (f x b)) (h : ∀ b, I b → P (f x₀ b)) (b : β) (hb : I b) :
    P (fold f l b) := by
  have keep : ∀ (l : List α) b, P b → P (fold f l b) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun b h => ih _ (hP x b h)
  induction l generalizing b with
  | nil => simp at hx
  | cons x l ih =>
    change P (fold f l (f x b))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact keep l _ (h b hb)
    · exact ih hx _ (hI x b hb)

theorem fold_inv {α β : Type} {f : α → β → β} (l : List α) (I : β → Prop) (hI : ∀ x b, I b → I (f x b)) (b : β) (hb : I b) :
    I (fold f l b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x l ih => exact ih _ (hI x b hb)

theorem lacks_false {m y i : ℕ} (h : (lacks m y).testBit i = false) (hm : m.testBit i = true) :
    y.testBit i = true := by
  have h' : (m ^^^ (m &&& y)).testBit i = false := h
  rw [Nat.testBit_xor, Nat.testBit_and, hm, Bool.true_and] at h'
  simpa using h'

theorem mp_length {α β : Type} (f : α → β) (l : List α) : (mp f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg Nat.succ ih

namespace Pair

/-- Lane `i` holds the table `tb`. -/
structure Holds (β : Pair) (i : ℕ) (tb : Program 5) : Prop where
  all : β.all.testBit i = true
  none : ∀ (q : Fin 5) (a : Fin 2), tb.get (q, a) = none → ∀ t < 5, (β.nx q.val a.val t).testBit i = false
  next : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m → (β.nx q.val a.val m.state.val).testBit i = true
  write : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m →
    (β.wr q.val a.val).testBit i = decide (m.write.val = 1)
  left : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m → (β.lf q.val a.val).testBit i = m.left

theorem ins_bit {β : Pair} {i : ℕ} {tb : Program 5} (h : β.Holds i tb) {q : Fin 5} {a : Fin 2} {m : Move 5}
    (hm : tb.get (q, a) = some m) :
    (β.ins q.val a.val m.state.val m.write.val (if m.left then 1 else 0)).testBit i = true := by
  have hw := h.write q a m hm
  have hl := h.left q a m hm
  have hn := h.next q a m hm
  have ha := h.all
  rcases m with ⟨t, b, left⟩
  have e1 : (@Nat.rec (fun _ => ℕ) (Nat.xor β.all (β.wr q.val a.val)) (fun _ _ => β.wr q.val a.val) b.val).testBit i = true := by
    fin_cases b
    · change (β.all ^^^ β.wr q.val a.val).testBit i = true
      rw [Nat.testBit_xor, ha, hw]; rfl
    · change (β.wr q.val a.val).testBit i = true
      rw [hw]; rfl
  have e2 : (@Nat.rec (fun _ => ℕ) (Nat.xor β.all (β.lf q.val a.val)) (fun _ _ => β.lf q.val a.val)
      (if left then 1 else 0)).testBit i = true := by
    cases left
    · change (β.all ^^^ β.lf q.val a.val).testBit i = true
      rw [Nat.testBit_xor, ha, hl]; rfl
    · exact hl
  change ((β.nx q.val a.val t.val &&& _) &&& _).testBit i = true
  rw [Nat.testBit_and, Nat.testBit_and, hn, e1, e2]; rfl

theorem met_ge (β : Pair) (S : List (List (List ℕ))) {i t b d l r : ℕ} (q : Fin 5) (a : Fin 2) (hr : r < β.RS.length)
    (hi : (β.ins q.val a.val t b d).testBit i = true) (hS : ((row S q.val a.val l).getD r 0).testBit i = true) :
    ((β.met S t b d l).getD r 0).testBit i = true := by
  have st : ∀ q : Fin 5, q.val ∈ [0, 1, 2, 3, 4] := by decide
  have sy : ∀ a : Fin 2, a.val ∈ [0, 1] := by decide
  have hne : Nat.beq (β.ins q.val a.val t b d) 0 = false := by
    cases hb : Nat.beq (β.ins q.val a.val t b d) 0 with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true hb, Nat.zero_testBit] at hi; cases hi
  have len : ∀ q a (acc : List ℕ), acc.length = β.RS.length →
      (bif Nat.beq (β.ins q a t b d) 0 then acc else orAnd (β.ins q a t b d) (row S q a l) acc).length = β.RS.length := by
    intro q a acc h
    cases Nat.beq (β.ins q a t b d) 0
    · exact (orAnd_length _ _ _).trans h
    · exact h
  have keep : ∀ q a (acc : List ℕ), (acc.getD r 0).testBit i = true →
      ((bif Nat.beq (β.ins q a t b d) 0 then acc else orAnd (β.ins q a t b d) (row S q a l) acc).getD r 0).testBit i = true := by
    intro q a acc h
    cases Nat.beq (β.ins q a t b d) 0
    · exact orAnd_left h
    · exact h
  refine fold_ge (st q) (fun acc => acc.length = β.RS.length) (fun acc => (acc.getD r 0).testBit i = true)
    (fun q acc h => fold_inv _ (fun acc => acc.length = β.RS.length) (fun a acc h => len q a acc h) acc h)
    (fun q acc h => fold_inv _ (fun acc => (acc.getD r 0).testBit i = true) (fun a acc h => keep q a acc h) acc h)
    (fun acc h => ?_) _ (mp_length _ _)
  refine fold_ge (sy a) (fun acc => acc.length = β.RS.length) (fun acc => (acc.getD r 0).testBit i = true)
    (fun a acc h => len _ a acc h) (fun a acc h => keep _ a acc h) (fun acc h => ?_) acc h
  change ((bif Nat.beq (β.ins q.val a.val t b d) 0 then acc else orAnd (β.ins q.val a.val t b d) (row S q.val a.val l) acc).getD r 0).testBit i = true
  rw [hne]
  exact orAnd_right (by rw [h]; exact hr) hi hS

/-- Lanes that are not in `bad` hold a table with a finite certificate. -/
theorem sound (β : Pair) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (hLS : ∀ l < A, l ∈ β.LS) (hRS : ∀ r < B, r ∈ β.RS)
    (hlen : β.RS.length = B) (hf : ∀ a < 2, ∀ l < A, β.fn a l < A) (hg : ∀ a < 2, ∀ r < B, β.gn a r < B)
    (hf₀ : β.fn 0 0 = 0) (hg₀ : β.gn 0 0 = 0) (S : List (List (List ℕ))) {i : ℕ}
    (hbad : (β.bad S).testBit i = false) {tb : Program 5} (h : β.Holds i tb) : TabReg tb := by
  have or2 : ∀ {x y : ℕ}, (Nat.lor x y).testBit i = false → x.testBit i = false ∧ y.testBit i = false := by
    intro x y hxy
    have h' : (x ||| y).testBit i = false := hxy
    rwa [Nat.testBit_or, Bool.or_eq_false_iff] at h'
  have st : ∀ q : Fin 5, q.val ∈ [0, 1, 2, 3, 4] := by decide
  have sy : ∀ a : Fin 2, a.val ∈ [0, 1] := by decide
  unfold bad at hbad
  obtain ⟨h1, hbad⟩ := or2 hbad
  obtain ⟨h2, h3⟩ := or2 hbad
  refine ⟨Fin A, Fin B, inferInstance, inferInstance, ⟨0, hA⟩, ⟨0, hB⟩, fun a l => ⟨β.fn a.val l.val, hf _ a.isLt _ l.isLt⟩,
    fun a r => ⟨β.gn a.val r.val, hg _ a.isLt _ r.isLt⟩,
    fun q a l r => ((row S q.val a.val l.val).getD r.val 0).testBit i = true,
    Fin.ext hf₀, Fin.ext hg₀, ?_, ?_⟩
  · have := lacks_false h1 h.all
    rwa [nth_eq] at this
  intro q a l r hS
  cases hget : tb.get (q, a) with
  | none =>
    exfalso
    have h4 := orL_false (orL_false (orL_false (orL_false h2 _ (st q)) _ (sy a)) _ (hLS _ l.isLt)) _ (hRS _ r.isLt)
    have hmis : (β.mis q.val a.val).testBit i = true := by
      change (β.all ^^^ orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i = true
      rw [Nat.testBit_xor, h.all]
      cases ho : (orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i with
      | false => rfl
      | true =>
        obtain ⟨t, ht, hb⟩ := orL_true ho
        have ht5 : t < 5 := by simp at ht; omega
        rw [h.none q a hget t ht5] at hb
        cases hb
    have h5 : (β.mis q.val a.val &&& nth 0 (row S q.val a.val l.val) r.val).testBit i = false := h4
    rw [Nat.testBit_and, hmis, nth_eq, hS] at h5
    cases h5
  | some m =>
    refine ⟨m, rfl, ?_⟩
    have hins := ins_bit h hget
    have cell := fun (a' : Fin 2) (l' : Fin A) (r' : Fin B) => or2 (orL_false (orL_false (orL_false (orL_false
      (orL_false h3 _ (st m.state)) _ (sy m.write)) _ (sy a')) _ (hLS _ l'.isLt)) _ (hRS _ r'.isLt))
    cases hdir : m.left with
    | false =>
      refine Or.inl ⟨rfl, fun a' r' hr' => ?_⟩
      rw [hdir] at hins
      have hr₂ : β.gn a'.val r'.val = r.val := congrArg Fin.val hr'
      have h4 := (cell a' l r').1
      rw [hr₂, nth_eq, nth_eq] at h4
      exact lacks_false h4 (β.met_ge S q a (by rw [hlen]; exact r.isLt) hins hS)
    | true =>
      refine Or.inr ⟨rfl, fun a' l' hl' => ?_⟩
      rw [hdir] at hins
      have hl₂ : β.fn a'.val l'.val = l.val := congrArg Fin.val hl'
      have h4 := (cell a' l' r).2
      rw [hl₂, nth_eq, nth_eq] at h4
      exact lacks_false h4 (β.met_ge S q a (by rw [hlen]; exact r.isLt) hins hS)

end Pair

end PairLane


/-! Hints for `RegLane.lane_sound`, computed while the file is read; the kernel only does the closure test. Nothing here needs a proof. -/

namespace RegLane.Hint

/-- `d`: digits of the automaton. `nx q a t`, `w q a`, `v q a`: lanes by next state, written 1, left move. -/
structure Src where
  D : ℕ
  d : Array ℕ
  all : ℕ
  nx : Array (Array (Array ℕ))
  w : Array (Array ℕ)
  v : Array (Array ℕ)

def Src.ins (s : Src) (left : Bool) (q a t b : ℕ) : ℕ :=
  ((s.nx.getD q #[]).getD a #[]).getD t 0 &&& (if b = 1 then (s.w.getD q #[]).getD a 0 else s.all ^^^ (s.w.getD q #[]).getD a 0) &&& (if left then (s.v.getD q #[]).getD a 0 else s.all ^^^ (s.v.getD q #[]).getD a 0)
def Src.mis (s : Src) : List (List ℕ) :=
  (List.range 5).map fun q => (List.range 2).map fun a => s.all ^^^ ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0
def Src.tab (s : Src) (left : Bool) : List (List (List (List ℕ))) :=
  (List.range 5).map fun q => (List.range 2).map fun a => (List.range 5).map fun t => (List.range 2).map fun b => s.ins left q a t b
def Src.F (s : Src) : List (List (List ℕ)) :=
  (List.range 2).map fun a => (List.range s.D).map fun l => (List.range s.D).map fun l' => if s.d[2*l+a]! = l' then s.all else 0

/-- Least closed relation: rows by symbol and node, updated in place. -/
def Src.close (s : Src) : List (List ℕ) × List (List ℕ) × List ℕ := Id.run do
  let D := s.D
  let N := 5*D+1
  let nd := fun (q l : ℕ) => 1 + q*D + l
  let zero : Array ℕ := Array.replicate N 0
  let mut M : Array (Array ℕ) := Array.replicate (2*N) zero   -- row a*N+p
  let mut mv : Array (ℕ × ℕ × ℕ × ℕ × ℕ) := #[]
  for a in [0:2] do
    M := M.set! (a*N) (zero.set! 0 s.all)
    for q in [0:5] do
      let ms := s.all ^^^ ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0
      for l in [0:D] do M := M.set! (a*N + nd q l) (zero.set! 0 ms)
      for t in [0:5] do
        for b in [0:2] do
          let r := s.ins false q a t b
          if r ≠ 0 then
            for l in [0:D] do
              let k := a*N + nd q l
              M := M.modify k fun row => row.modify (nd t s.d[2*l+b]!) (· ||| r)
          let m := s.ins true q a t b
          if m ≠ 0 then mv := mv.push (q, a, t, b, m)
  let mut go := true
  while go do
    go := false
    for l1 in [0:D] do
      for a1 in [0:2] do
        let l := s.d[2*l1+a1]!
        for (q, a, t, b, m) in mv do
          let k := a*N + nd q l
          let r := M[a1*N + nd t l1]!
          let mut tgt := M[k]!
          let mut ch := false
          for h : i in [0:N] do
            let x := r[i]! &&& m
            if x ≠ 0 then
              let rb := M[b*N + i]!
              for u in [0:N] do
                let y := x &&& rb[u]!
                if y ≠ 0 then
                  let old := tgt[u]!
                  let new := old ||| y
                  if new ≠ old then
                    tgt := tgt.set! u new
                    ch := true
          if ch then
            M := M.set! k tgt
            go := true
  let mut B := zero.set! 1 s.all
  let mut g2 := true
  while g2 do
    g2 := false
    for p in [0:N] do
      if B[p]! ≠ 0 then
        for u in [0:N] do
          let new := B[u]! ||| (B[p]! &&& (M.getD p #[]).getD u 0)
          if new ≠ B[u]! then
            B := B.set! u new
            g2 := true
  let rows := M.map Array.toList
  return ((rows.extract 0 N).toList, (rows.extract N (2*N)).toList, B.toList)

end RegLane.Hint


/-! Hints for `PairLane.Pair.sound`, computed while the file is read. Nothing here needs a proof. -/

namespace PairLane.Hint
open RegLane.Hint

end PairLane.Hint


/-! The matrix certificate of `RegLane` with packed rows: `P a p` is one number with `5 D + 1` fields of `n` bits; field `u`
holds the lanes whose relation has the edge from node `p` to node `u` on symbol `a`. One left automaton `f` for all lanes. -/

namespace FarPack

open BeaverBound PairLane

/-- `1 + 2^n + ... `, `w` terms -/
noncomputable def rep (n w : ℕ) : ℕ := @Nat.rec (fun _ => ℕ) 0 (fun _ ih => Nat.add (Nat.mul (Nat.pow 2 n) ih) 1) w

theorem rep_bit {n i y : ℕ} (hi : i < n) (hy : y < 2 ^ n) (hb : y.testBit i = true) :
    ∀ w u, u < w → (y * rep n w).testBit (u * n + i) = true := by
  intro w
  induction w with
  | zero => intro u hu; omega
  | succ w ih =>
    intro u hu
    have e : y * rep n (w + 1) = 2 ^ n * (y * rep n w) + y := by
      change y * (2 ^ n * rep n w + 1) = _
      ring
    rw [e, Nat.testBit_two_pow_mul_add _ hy]
    cases u with
    | zero => rw [if_pos (by omega)]; simpa using hb
    | succ u =>
      have h1 : (u + 1) * n + i = u * n + i + n := by ring
      rw [if_neg (by omega), h1, Nat.add_sub_cancel]
      exact ih u (by omega)

structure Far where
  n : ℕ
  D : ℕ
  W : ℕ
  Rep : ℕ
  /-- node numbers `0 .. 5 D` -/
  NS : List ℕ
  P : List (List ℕ)
  B : ℕ

variable (β : Pair) (φ : Far)

noncomputable def Far.row (a p : ℕ) : ℕ := nth 0 (nth [] φ.P a) p
noncomputable def Far.node (q l : ℕ) : ℕ := Nat.succ (Nat.add (Nat.mul q φ.D) l)
/-- field `s` of `x`, copied to all fields -/
noncomputable def Far.spread (x s : ℕ) : ℕ := Nat.mul (Nat.land β.all (Nat.shiftRight x (Nat.mul s φ.n))) φ.Rep
/-- read `a₁` in state `(t, l₁)`, then `b` -/
noncomputable def Far.two (t l₁ a₁ b : ℕ) : ℕ :=
  orL φ.NS fun s => Nat.land (φ.spread β (φ.row a₁ (φ.node t l₁)) s) (φ.row b s)

noncomputable def Far.bad : ℕ :=
  Nat.lor (Nat.land β.all φ.B) (Nat.lor (lacks (Nat.shiftLeft β.all φ.n) φ.B)
  (Nat.lor (orL φ.NS fun p => lacks (Nat.land (φ.spread β φ.B p) (φ.row 0 p)) φ.B)
  (orL [0, 1] fun a => Nat.lor (lacks β.all (φ.row a 0))
    (orL [0, 1, 2, 3, 4] fun q => Nat.lor (orL β.LS fun l => lacks (β.mis q a) (φ.row a (φ.node q l)))
      (orL [0, 1, 2, 3, 4] fun t => orL [0, 1] fun b => Nat.lor
        (bif Nat.beq (β.ins q a t b 0) 0 then 0 else
          orL β.LS fun l => lacks (Nat.shiftLeft (β.ins q a t b 0) (Nat.mul (φ.node t (β.fn b l)) φ.n)) (φ.row a (φ.node q l)))
        (bif Nat.beq (β.ins q a t b 1) 0 then 0 else orL β.LS fun l₁ => orL [0, 1] fun a₁ =>
          lacks (Nat.land (Nat.mul (Nat.land β.all (β.ins q a t b 1)) φ.Rep) (φ.two β t l₁ a₁ b)) (φ.row a (φ.node q (β.fn a₁ l₁)))))))))

theorem orL_zero {α : Type} {l : List α} {f : α → ℕ} (h : orL l f = 0) : ∀ x ∈ l, f x = 0 := by
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  exact orL_false (by rw [h, Nat.zero_testBit]) x hx

theorem orL_ge {α : Type} {l : List α} {f : α → ℕ} {j : ℕ} {x : α} (hx : x ∈ l) (h : (f x).testBit j = true) :
    (orL l f).testBit j = true := by
  cases ho : (orL l f).testBit j with
  | true => rfl
  | false => rw [orL_false ho x hx] at h; cases h

theorem lacks_zero {m y j : ℕ} (h : lacks m y = 0) (hm : m.testBit j = true) : y.testBit j = true :=
  lacks_false (by rw [h, Nat.zero_testBit]) hm

theorem or_zero {x y : ℕ} (h : Nat.lor x y = 0) : x = 0 ∧ y = 0 := Nat.or_eq_zero_iff.mp h

theorem skip_zero {x y : ℕ} {i : ℕ} (hx : x.testBit i = true) (h : (bif Nat.beq x 0 then 0 else y) = 0) : y = 0 := by
  cases hb : Nat.beq x 0 with
  | true => rw [Nat.eq_of_beq_eq_true hb, Nat.zero_testBit] at hx; cases hx
  | false => rw [hb] at h; exact h

theorem shiftLeft_bit {x k i : ℕ} (h : x.testBit i = true) : (Nat.shiftLeft x k).testBit (k + i) = true := by
  change (x <<< k).testBit (k + i) = true
  rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, h]
  simp

theorem sound (hD : 0 < φ.D) (hW : φ.W = 5 * φ.D + 1) (hRep : φ.Rep = rep φ.n φ.W) (hall : β.all < 2 ^ φ.n)
    (hNS : ∀ s < φ.W, s ∈ φ.NS) (hLS : ∀ l < φ.D, l ∈ β.LS) (hf : ∀ a < 2, ∀ l < φ.D, β.fn a l < φ.D) (hf₀ : β.fn 0 0 = 0)
    (hbad : φ.bad β = 0) {i : ℕ} (hi : i < φ.n) {tb : Program 5} (h : β.Holds i tb) : TabReg tb := by
  have st : ∀ q : Fin 5, q.val ∈ [0, 1, 2, 3, 4] := by decide
  have sy : ∀ a : Fin 2, a.val ∈ [0, 1] := by decide
  let idx : Option (Fin 5 × Fin φ.D) → ℕ := fun p => match p with
    | none => 0
    | some (q, l) => φ.node q.val l.val
  have idx_lt : ∀ p, idx p < φ.W := by
    intro p
    rw [hW]
    rcases p with _ | ⟨q, l⟩
    · exact Nat.succ_pos _
    · change (q.val * φ.D + l.val) + 1 < 5 * φ.D + 1
      have h1 : (q.val + 1) * φ.D ≤ 5 * φ.D := Nat.mul_le_mul_right _ q.isLt
      have h2 := l.isLt
      rw [Nat.add_mul, one_mul] at h1
      omega
  have spread_bit : ∀ (x s u : ℕ), u < φ.W → x.testBit (s * φ.n + i) = true →
      (φ.spread β x s).testBit (u * φ.n + i) = true := by
    intro x s u hu hx
    change (((β.all &&& (x >>> (s * φ.n))) * φ.Rep)).testBit _ = true
    rw [hRep]
    refine rep_bit hi (lt_of_le_of_lt Nat.and_le_left hall) ?_ _ _ hu
    rw [Nat.testBit_and, h.all, Nat.testBit_shiftRight, hx]; rfl
  have and2 : ∀ {x y j : ℕ}, x.testBit j = true → y.testBit j = true → (Nat.land x y).testBit j = true := by
    intro x y j hx hy
    change (x &&& y).testBit j = true
    rw [Nat.testBit_and, hx, hy]; rfl
  unfold Far.bad at hbad
  obtain ⟨h1, hbad⟩ := or_zero hbad
  obtain ⟨h2, hbad⟩ := or_zero hbad
  obtain ⟨h3, hbad⟩ := or_zero hbad
  have hsym := fun a : Fin 2 => or_zero (orL_zero hbad a.val (sy a))
  have hst := fun (a : Fin 2) (q : Fin 5) => or_zero (orL_zero (hsym a).2 q.val (st q))
  have hmove := fun (a : Fin 2) (q t : Fin 5) (b : Fin 2) =>
    or_zero (orL_zero (orL_zero (hst a q).2 t.val (st t)) b.val (sy b))
  let edge : Option (Fin 5 × Fin φ.D) → Fin 2 → Option (Fin 5 × Fin φ.D) → Prop := fun p a q =>
    match p with
    | none => q = none
    | some _ => (φ.row a.val (idx p)).testBit (idx q * φ.n + i) = true
  have row : ∀ (p : Option (Fin 5 × Fin φ.D)) (a : Fin 2) (q), edge p a q →
      (φ.row a.val (idx p)).testBit (idx q * φ.n + i) = true := by
    intro p a q hpq
    cases p with
    | some p => exact hpq
    | none =>
      obtain rfl : q = none := hpq
      have := lacks_zero (hsym a).1 h.all
      simpa [idx] using this
  refine RegLane.tabReg_of_rel tb (fun a l => ⟨β.fn a.val l.val, hf _ a.isLt _ l.isLt⟩) ⟨0, hD⟩ (Fin.ext hf₀) edge
    (fun p => φ.B.testBit (idx p * φ.n + i) = true) (fun a q => Iff.rfl) ?_ ?_ ?_ ?_ ?_ ?_
  · have h4 := lacks_zero h2 (shiftLeft_bit (k := φ.n) h.all)
    have e : idx (some (0, ⟨0, hD⟩)) = 1 := by change (0 * φ.D + 0) + 1 = 1; omega
    rw [e, one_mul]
    exact h4
  · intro hb
    have hb' : φ.B.testBit i = true := by simpa [idx] using hb
    have h4 := and2 h.all hb'
    rw [h1, Nat.zero_testBit] at h4
    cases h4
  · intro p q hp hpq
    exact lacks_zero (orL_zero h3 (idx p) (hNS _ (idx_lt p))) (and2 (spread_bit _ _ _ (idx_lt q) hp) (row p 0 q hpq))
  · intro q a l hget
    have h4 := orL_zero (hst a q).1 l.val (hLS _ l.isLt)
    have hmis : (β.mis q.val a.val).testBit i = true := by
      change (β.all ^^^ orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i = true
      rw [Nat.testBit_xor, h.all]
      cases ho : (orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i with
      | false => rfl
      | true =>
        obtain ⟨t, ht, hb⟩ := orL_true ho
        have ht5 : t < 5 := by simp at ht; omega
        rw [h.none q a hget t ht5] at hb
        cases hb
    have h5 := lacks_zero h4 hmis
    change (φ.row a.val (φ.node q.val l.val)).testBit (0 * φ.n + i) = true
    simpa using h5
  · intro q a l m hget hdir
    have hins := Pair.ins_bit h hget
    rw [hdir] at hins
    have h4 := orL_zero (skip_zero hins (hmove a q m.state m.write).1) l.val (hLS _ l.isLt)
    exact lacks_zero h4 (shiftLeft_bit hins)
  · intro q a m hget hdir l' a' s t hs ht
    have hins := Pair.ins_bit h hget
    rw [hdir] at hins
    have h4 := orL_zero (orL_zero (skip_zero hins (hmove a q m.state m.write).2) l'.val (hLS _ l'.isLt)) a'.val (sy a')
    refine lacks_zero h4 (and2 ?_ (orL_ge (hNS _ (idx_lt s)) (and2 (spread_bit _ _ _ (idx_lt t) (row (some (m.state, l')) a' s hs)) (row s m.write t ht))))
    change ((β.all &&& β.ins q.val a.val m.state.val m.write.val 1) * φ.Rep).testBit _ = true
    rw [hRep]
    refine rep_bit hi (lt_of_le_of_lt Nat.and_le_left hall) ?_ _ _ (idx_lt t)
    exact and2 h.all hins

/-- Untrusted: the packed relation from the hint builder. -/
def packRow (n : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x acc => (acc <<< n) ||| x) 0
def hint (s : RegLane.Hint.Src) (n : ℕ) : List (List ℕ) × ℕ :=
  let r := s.close
  ([r.1.map (packRow n), r.2.1.map (packRow n)], packRow n r.2.2)

end FarPack


/-! The packed matrix check with an automaton per table: `F a l l'` holds the lanes whose left automaton goes from `l` to
`l'` on `a`. For automata that serve only a few tables. -/

namespace FarMix

open BeaverBound PairLane FarPack

variable (β : Pair) (φ : Far) (F : List (List (List ℕ)))

noncomputable def fm (a l l' : ℕ) : ℕ := nth 0 (nth [] (nth [] F a) l) l'

noncomputable def bad : ℕ :=
  Nat.lor (Nat.land β.all φ.B) (Nat.lor (lacks (Nat.shiftLeft β.all φ.n) φ.B)
  (Nat.lor (orL φ.NS fun p => lacks (Nat.land (φ.spread β φ.B p) (φ.row 0 p)) φ.B)
  (Nat.lor (lacks β.all (fm F 0 0 0))
  (Nat.lor (orL [0, 1] fun a => orL β.LS fun l => lacks β.all (orL β.LS fun l' => fm F a l l'))
  (orL [0, 1] fun a => Nat.lor (lacks β.all (φ.row a 0))
    (orL [0, 1, 2, 3, 4] fun q => Nat.lor (orL β.LS fun l => lacks (β.mis q a) (φ.row a (φ.node q l)))
      (orL [0, 1, 2, 3, 4] fun t => orL [0, 1] fun b => Nat.lor
        (bif Nat.beq (β.ins q a t b 0) 0 then 0 else orL β.LS fun l => orL β.LS fun l₂ =>
          bif Nat.beq (Nat.land (β.ins q a t b 0) (fm F b l l₂)) 0 then 0 else
            lacks (Nat.shiftLeft (Nat.land (β.ins q a t b 0) (fm F b l l₂)) (Nat.mul (φ.node t l₂) φ.n)) (φ.row a (φ.node q l)))
        (bif Nat.beq (β.ins q a t b 1) 0 then 0 else orL β.LS fun l₁ => orL [0, 1] fun a₁ => orL β.LS fun l =>
          bif Nat.beq (Nat.land (β.ins q a t b 1) (fm F a₁ l₁ l)) 0 then 0 else
            lacks (Nat.land (Nat.mul (Nat.land β.all (Nat.land (β.ins q a t b 1) (fm F a₁ l₁ l))) φ.Rep) (φ.two β t l₁ a₁ b))
              (φ.row a (φ.node q l))))))))))

theorem sound (hD : 0 < φ.D) (hW : φ.W = 5 * φ.D + 1) (hRep : φ.Rep = rep φ.n φ.W) (hall : β.all < 2 ^ φ.n)
    (hNS : ∀ s < φ.W, s ∈ φ.NS) (hLS : ∀ l < φ.D, l ∈ β.LS) (hLS' : ∀ l ∈ β.LS, l < φ.D)
    (hbad : bad β φ F = 0) {i : ℕ} (hi : i < φ.n) {tb : Program 5} (h : β.Holds i tb) : TabReg tb := by
  have st : ∀ q : Fin 5, q.val ∈ [0, 1, 2, 3, 4] := by decide
  have sy : ∀ a : Fin 2, a.val ∈ [0, 1] := by decide
  let idx : Option (Fin 5 × Fin φ.D) → ℕ := fun p => match p with
    | none => 0
    | some (q, l) => φ.node q.val l.val
  have idx_lt : ∀ p, idx p < φ.W := by
    intro p
    rw [hW]
    rcases p with _ | ⟨q, l⟩
    · exact Nat.succ_pos _
    · change (q.val * φ.D + l.val) + 1 < 5 * φ.D + 1
      have h1 : (q.val + 1) * φ.D ≤ 5 * φ.D := Nat.mul_le_mul_right _ q.isLt
      have h2 := l.isLt
      rw [Nat.add_mul, one_mul] at h1
      omega
  have spread_bit : ∀ (x s u : ℕ), u < φ.W → x.testBit (s * φ.n + i) = true →
      (φ.spread β x s).testBit (u * φ.n + i) = true := by
    intro x s u hu hx
    change (((β.all &&& (x >>> (s * φ.n))) * φ.Rep)).testBit _ = true
    rw [hRep]
    refine rep_bit hi (lt_of_le_of_lt Nat.and_le_left hall) ?_ _ _ hu
    rw [Nat.testBit_and, h.all, Nat.testBit_shiftRight, hx]; rfl
  have and2 : ∀ {x y j : ℕ}, x.testBit j = true → y.testBit j = true → (Nat.land x y).testBit j = true := by
    intro x y j hx hy
    change (x &&& y).testBit j = true
    rw [Nat.testBit_and, hx, hy]; rfl
  unfold bad at hbad
  obtain ⟨h1, hbad⟩ := or_zero hbad
  obtain ⟨h2, hbad⟩ := or_zero hbad
  obtain ⟨h3, hbad⟩ := or_zero hbad
  obtain ⟨h0, hbad⟩ := or_zero hbad
  obtain ⟨hF, hbad⟩ := or_zero hbad
  have ex : ∀ (a : Fin 2) (l : Fin φ.D), ∃ l' : Fin φ.D, (fm F a.val l.val l'.val).testBit i = true ∧
      (a = 0 ∧ l = ⟨0, hD⟩ → l' = ⟨0, hD⟩) := by
    intro a l
    by_cases h' : a = 0 ∧ l = ⟨0, hD⟩
    · exact ⟨⟨0, hD⟩, by rw [h'.1, h'.2]; exact lacks_zero h0 h.all, fun _ => rfl⟩
    · obtain ⟨l', hl', hb⟩ := orL_true (lacks_zero (orL_zero (orL_zero hF a.val (sy a)) l.val (hLS _ l.isLt)) h.all)
      exact ⟨⟨l', hLS' _ hl'⟩, hb, fun h'' => absurd h'' h'⟩
  choose next hnext hnext₀ using ex
  have hsym := fun a : Fin 2 => or_zero (orL_zero hbad a.val (sy a))
  have hst := fun (a : Fin 2) (q : Fin 5) => or_zero (orL_zero (hsym a).2 q.val (st q))
  have hmove := fun (a : Fin 2) (q t : Fin 5) (b : Fin 2) =>
    or_zero (orL_zero (orL_zero (hst a q).2 t.val (st t)) b.val (sy b))
  let edge : Option (Fin 5 × Fin φ.D) → Fin 2 → Option (Fin 5 × Fin φ.D) → Prop := fun p a q =>
    match p with
    | none => q = none
    | some _ => (φ.row a.val (idx p)).testBit (idx q * φ.n + i) = true
  have row : ∀ (p : Option (Fin 5 × Fin φ.D)) (a : Fin 2) (q), edge p a q →
      (φ.row a.val (idx p)).testBit (idx q * φ.n + i) = true := by
    intro p a q hpq
    cases p with
    | some p => exact hpq
    | none =>
      obtain rfl : q = none := hpq
      have := lacks_zero (hsym a).1 h.all
      simpa [idx] using this
  refine RegLane.tabReg_of_rel tb next ⟨0, hD⟩ (hnext₀ 0 _ ⟨rfl, rfl⟩) edge
    (fun p => φ.B.testBit (idx p * φ.n + i) = true) (fun a q => Iff.rfl) ?_ ?_ ?_ ?_ ?_ ?_
  · have h4 := lacks_zero h2 (shiftLeft_bit (k := φ.n) h.all)
    have e : idx (some (0, ⟨0, hD⟩)) = 1 := by change (0 * φ.D + 0) + 1 = 1; omega
    rw [e, one_mul]
    exact h4
  · intro hb
    have hb' : φ.B.testBit i = true := by simpa [idx] using hb
    have h4 := and2 h.all hb'
    rw [h1, Nat.zero_testBit] at h4
    cases h4
  · intro p q hp hpq
    exact lacks_zero (orL_zero h3 (idx p) (hNS _ (idx_lt p))) (and2 (spread_bit _ _ _ (idx_lt q) hp) (row p 0 q hpq))
  · intro q a l hget
    have h4 := orL_zero (hst a q).1 l.val (hLS _ l.isLt)
    have hmis : (β.mis q.val a.val).testBit i = true := by
      change (β.all ^^^ orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i = true
      rw [Nat.testBit_xor, h.all]
      cases ho : (orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i with
      | false => rfl
      | true =>
        obtain ⟨t, ht, hb⟩ := orL_true ho
        have ht5 : t < 5 := by simp at ht; omega
        rw [h.none q a hget t ht5] at hb
        cases hb
    have h5 := lacks_zero h4 hmis
    change (φ.row a.val (φ.node q.val l.val)).testBit (0 * φ.n + i) = true
    simpa using h5
  · intro q a l m hget hdir
    have hins := Pair.ins_bit h hget
    rw [hdir] at hins
    have h4 := orL_zero (orL_zero (skip_zero hins (hmove a q m.state m.write).1) l.val (hLS _ l.isLt))
      (next m.write l).val (hLS _ (next m.write l).isLt)
    have h5 := and2 hins (hnext m.write l)
    exact lacks_zero (skip_zero h5 h4) (shiftLeft_bit h5)
  · intro q a m hget hdir l' a' s t hs ht
    have hins := Pair.ins_bit h hget
    rw [hdir] at hins
    have h4 := orL_zero (orL_zero (orL_zero (skip_zero hins (hmove a q m.state m.write).2) l'.val (hLS _ l'.isLt)) a'.val (sy a'))
      (next a' l').val (hLS _ (next a' l').isLt)
    have h5 := and2 hins (hnext a' l')
    refine lacks_zero (skip_zero h5 h4) (and2 ?_ (orL_ge (hNS _ (idx_lt s)) (and2 (spread_bit _ _ _ (idx_lt t) (row (some (m.state, l')) a' s hs)) (row s m.write t ht))))
    change ((β.all &&& _) * φ.Rep).testBit _ = true
    rw [hRep]
    refine rep_bit hi (lt_of_le_of_lt Nat.and_le_left hall) ?_ _ _ (idx_lt t)
    exact and2 h.all h5


/-- Untrusted: masks of the automata, digits `2 l + a` per lane; lanes without a table get the first automaton. -/
def masks (D lanes : ℕ) (at' : ℕ → ℕ) (lib : Array (Array ℕ)) (n : ℕ) (pick : Array ℕ) : List (List (List ℕ)) := Id.run do
  let mut out : Array ℕ := Array.replicate (2*D*D) 0
  let mut used := 0
  for i in [0:n] do
    let d := lib.getD (pick.getD i 0) #[]
    let bit := 1 <<< at' i
    used := used ||| bit
    for l in [0:D] do
      for a in [0:2] do
        out := out.modify ((a*D + l)*D + d.getD (2*l + a) l) (· ||| bit)
  let _ := lanes
  return (List.range 2).map fun a => (List.range D).map fun l => (List.range D).map fun l' => out.getD ((a*D + l)*D + l') 0

/-- Untrusted: least closed relation with an automaton per lane. -/
def close (s : RegLane.Hint.Src) (F : Array (Array (Array ℕ))) : List (List ℕ) × List (List ℕ) × List ℕ := Id.run do
  let D := s.D
  let N := 5*D+1
  let nd := fun (q l : ℕ) => 1 + q*D + l
  let f := fun (a l l' : ℕ) => ((F.getD a #[]).getD l #[]).getD l' 0
  let zero : Array ℕ := Array.replicate N 0
  let mut M : Array (Array ℕ) := Array.replicate (2*N) zero
  let mut mv : Array (ℕ × ℕ × ℕ × ℕ × ℕ) := #[]
  for a in [0:2] do
    M := M.set! (a*N) (zero.set! 0 s.all)
    for q in [0:5] do
      let ms := s.all ^^^ ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0
      for l in [0:D] do M := M.set! (a*N + nd q l) (zero.set! 0 ms)
      for t in [0:5] do
        for b in [0:2] do
          let r := s.ins false q a t b
          if r ≠ 0 then
            for l in [0:D] do
              for l2 in [0:D] do
                let x := r &&& f b l l2
                if x ≠ 0 then M := M.modify (a*N + nd q l) fun row => row.modify (nd t l2) (· ||| x)
          let m := s.ins true q a t b
          if m ≠ 0 then mv := mv.push (q, a, t, b, m)
  let mut go := true
  while go do
    go := false
    for l1 in [0:D] do
      for a1 in [0:2] do
        for (q, a, t, b, m) in mv do
          let r := M[a1*N + nd t l1]!
          -- product of the row with the matrix, restricted to the lanes of this move
          let mut prod := zero
          for i in [0:N] do
            let x := r[i]! &&& m
            if x ≠ 0 then
              let rb := M[b*N + i]!
              for u in [0:N] do
                let y := x &&& rb[u]!
                if y ≠ 0 then prod := prod.modify u (· ||| y)
          for l in [0:D] do
            let k := m &&& f a1 l1 l
            if k ≠ 0 then
              let mut tgt := M[a*N + nd q l]!
              let mut ch := false
              for u in [0:N] do
                let y := k &&& prod[u]!
                if y ≠ 0 then
                  let old := tgt[u]!
                  if old ||| y ≠ old then
                    tgt := tgt.set! u (old ||| y)
                    ch := true
              if ch then
                M := M.set! (a*N + nd q l) tgt
                go := true
  let mut B := zero.set! 1 s.all
  let mut g2 := true
  while g2 do
    g2 := false
    for p in [0:N] do
      if B[p]! ≠ 0 then
        for u in [0:N] do
          let new := B[u]! ||| (B[p]! &&& (M.getD p #[]).getD u 0)
          if new ≠ B[u]! then
            B := B.set! u new
            g2 := true
  let rows := M.map Array.toList
  return ((rows.extract 0 N).toList, (rows.extract N (2*N)).toList, B.toList)

def hint (s : RegLane.Hint.Src) (F : List (List (List ℕ))) (n : ℕ) : List (List ℕ) × ℕ :=
  let r := close s ((F.map fun x => (x.map List.toArray).toArray).toArray)
  ([r.1.map (packRow n), r.2.1.map (packRow n)], packRow n r.2.2)


end FarMix


/-! From a packed array of undecided tables (96 bits per table, code as in `BB5.Engine.enc`) to the lane masks of `Pair`:
table `m c + j` (`j < m`, `c < C ≤ 96`) goes to lane `96 j + c`. -/

namespace ArrHard

open BeaverBound PairLane FarPack BB5.Engine BB5.Lane

theorem rep_testBit {n : ℕ} (hn : 0 < n) : ∀ w p, (rep n w).testBit p = decide (p % n = 0 ∧ p / n < w) := by
  intro w
  induction w with
  | zero => intro p; simp [rep]
  | succ w ih =>
    intro p
    change (2 ^ n * rep n w + 1).testBit p = _
    rw [Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
      cases p with
      | zero => simp
      | succ p => simp [Nat.testBit_succ]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [ih, Nat.add_sub_cancel_left, Nat.add_mod_left, Nat.add_div_left _ hn]
      simp

/-- bit `k` of all codes, one lane per table -/
noncomputable def plane (x m C k : ℕ) : ℕ := orL (List.range C) fun c =>
  Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.mod (Nat.shiftRight x (Nat.mul (Nat.mul 96 m) c)) (Nat.pow 2 (Nat.mul 96 m))) k) (rep 96 m)) c
/-- lanes that hold one of the `n` tables -/
noncomputable def lanes (m C n : ℕ) : ℕ := orL (List.range C) fun c => Nat.shiftLeft (rep 96 (min m (n - m * c))) c

theorem orL_bit {l : List ℕ} {f : ℕ → ℕ} {p c : ℕ} (hc : c ∈ l) (h : ∀ c' ∈ l, (f c').testBit p = true → c' = c) :
    (orL l f).testBit p = (f c).testBit p := by
  cases hb : (f c).testBit p with
  | true => exact orL_ge hc hb
  | false =>
    cases ho : (orL l f).testBit p with
    | false => rfl
    | true =>
      obtain ⟨c', hc', h'⟩ := orL_true ho
      rw [h c' hc' h', hb] at h'
      cases h'

theorem shl_bit (y c p : ℕ) : (Nat.shiftLeft y c).testBit p = (decide (c ≤ p) && y.testBit (p - c)) := by
  change (y <<< c).testBit p = _
  rw [Nat.testBit_shiftLeft]

theorem plane_bit {x m C k j c : ℕ} (hC : C ≤ 96) (hc : c < C) (hj : j < m) (hk : k < 96) :
    (plane x m C k).testBit (96 * j + c) = x.testBit (96 * (m * c + j) + k) := by
  unfold plane
  have term : ∀ c' p, (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.mod (Nat.shiftRight x (Nat.mul (Nat.mul 96 m) c'))
      (Nat.pow 2 (Nat.mul 96 m))) k) (rep 96 m)) c').testBit p =
      (decide (c' ≤ p) && ((((x >>> (96 * m * c')) % 2 ^ (96 * m)) >>> k).testBit (p - c') &&
        decide ((p - c') % 96 = 0 ∧ (p - c') / 96 < m))) := by
    intro c' p
    rw [shl_bit]
    congr 1
    change ((((x >>> (96 * m * c')) % 2 ^ (96 * m)) >>> k) &&& rep 96 m).testBit _ = _
    rw [Nat.testBit_and, rep_testBit (by decide)]
  rw [orL_bit (List.mem_range.mpr hc) (fun c' hc' h => ?_), term]
  · rw [show 96 * j + c - c = 96 * j by omega, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have e1 : decide (c ≤ 96 * j + c) = true := by simp
    have e2 : decide (96 * j % 96 = 0 ∧ 96 * j / 96 < m) = true := by simp [hj]
    have e3 : decide (k + 96 * j < 96 * m) = true := by simp; omega
    rw [e1, e2, e3, Bool.true_and, Bool.true_and, Bool.and_true]
    congr 1
    ring
  · rw [term] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := List.mem_range.mp hc'
    omega

theorem lanes_bit {m C n j c : ℕ} (hC : C ≤ 96) (hc : c < C) (hj : j < m) (hn : m * c + j < n) :
    (lanes m C n).testBit (96 * j + c) = true := by
  unfold lanes
  refine orL_ge (List.mem_range.mpr hc) ?_
  rw [shl_bit, show 96 * j + c - c = 96 * j by omega, rep_testBit (by decide)]
  have e2 : 96 * j % 96 = 0 ∧ 96 * j / 96 < min m (n - m * c) := by
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by decide)]
    omega
  rw [decide_eq_true e2]
  simp

/-- The batch of an array of `n` tables, read as it is or mirrored. -/
noncomputable def batchOf (x m C n : ℕ) (mirror : Bool) (LS RS f g : List ℕ) : Pair where
  LS := LS
  RS := RS
  f := f
  g := g
  all := lanes m C n
  N := mp (fun q => mp (fun a => mp (fun t => plane x m C (Nat.add (Nat.add (Nat.mul 42 a) (Nat.mul 6 (Nat.add 2 t))) q)) [0, 1, 2, 3, 4]) [0, 1]) [0, 1, 2, 3, 4]
  W := mp (fun q => mp (fun a => plane x m C (Nat.add (Nat.mul 42 a) q)) [0, 1]) [0, 1, 2, 3, 4]
  V := mp (fun q => mp (fun a => bif mirror then Nat.xor (lanes m C n) (plane x m C (Nat.add (Nat.add (Nat.mul 42 a) 6) q))
    else plane x m C (Nat.add (Nat.add (Nat.mul 42 a) 6) q)) [0, 1]) [0, 1, 2, 3, 4]

theorem bits5 : ∀ e0 e1 e2 e3 e4 : Fin 2, ∀ q : Fin 5,
    (e0.val + e1.val*2 + e2.val*4 + e3.val*8 + e4.val*16).testBit q.val =
      decide ((match q with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 : Fin 2).val = 1) := by decide +kernel

theorem rowv_bit (tb : Program 5) (a : Fin 2) (c : ℕ) (q : Fin 5) :
    (rowv tb none a c).testBit q.val = decide (eb false (tb.get (q, a)) c = 1) := by
  have f : ∀ e, eb false e c < 2 := fun e => Nat.lt_succ_of_le (eb_le false e c)
  have := bits5 ⟨_, f (tb.get (0, a))⟩ ⟨_, f (tb.get (1, a))⟩ ⟨_, f (tb.get (2, a))⟩ ⟨_, f (tb.get (3, a))⟩ ⟨_, f (tb.get (4, a))⟩ q
  unfold rowv
  simp only [reduceCtorEq, decide_false]
  rw [this]
  fin_cases q <;> rfl

theorem enc_bit (tb : Program 5) (q : Fin 5) (a : Fin 2) (c : ℕ) (hc : c < 7) :
    (enc tb).testBit (42 * a.val + 6 * c + q.val) = decide (eb false (tb.get (q, a)) c = 1) := by
  have lt : ∀ a c, rowv tb none a c < 2 ^ 6 := fun a c => (rowv_lt tb none a c).trans (by decide)
  have hq := q.isLt
  have row : ∀ a : Fin 2, (pk 6 (rowv tb none a) 7).testBit (6 * c + q.val) = decide (eb false (tb.get (q, a)) c = 1) := by
    intro a
    rw [testBit_pk (by decide) (lt a), show (6 * c + q.val) / 6 = c by omega, show (6 * c + q.val) % 6 = q.val by omega, rowv_bit]
    simp [hc]
  have b0 : pk 6 (rowv tb none 0) 7 < 2 ^ 42 := pk_lt (S := 6) (lt 0) 7
  unfold enc
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ b0]
  fin_cases a
  · rw [if_pos (by simp only; omega)]
    simpa using row 0
  · rw [if_neg (by simp only; omega)]
    have := row 1
    simpa [Nat.add_assoc] using this

theorem holds {x m C n : ℕ} {mirror : Bool} {LS RS f g : List ℕ} (hC : C ≤ 96) {j c : ℕ} (hc : c < C) (hj : j < m)
    (hn : m * c + j < n) {tb : Program 5} (htb : enc tb = lane 96 x (m * c + j) % 2 ^ 84) :
    (batchOf x m C n mirror LS RS f g).Holds (96 * j + c) (if mirror then tb.flip else tb) := by
  have key : ∀ (q : Fin 5) (a : Fin 2) (e : ℕ), e < 7 →
      (plane x m C (42 * a.val + 6 * e + q.val)).testBit (96 * j + c) = decide (eb false (tb.get (q, a)) e = 1) := by
    intro q a e he
    have hq := q.isLt
    have ha := a.isLt
    rw [plane_bit hC hc hj (by omega), ← enc_bit tb q a e he, htb, lane, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    have h1 : decide (42 * a.val + 6 * e + q.val < 84) = true := by simp; omega
    have h2 : decide (42 * a.val + 6 * e + q.val < 96) = true := by simp; omega
    rw [h1, h2, Bool.true_and, Bool.true_and]
  have hall := lanes_bit hC hc hj hn
  have nx : ∀ (q : Fin 5) (a : Fin 2) (t : Fin 5), (batchOf x m C n mirror LS RS f g).nx q.val a.val t.val =
      plane x m C (42 * a.val + 6 * (2 + t.val) + q.val) := by
    intro q a t; fin_cases q <;> fin_cases a <;> fin_cases t <;> rfl
  have wr : ∀ (q : Fin 5) (a : Fin 2), (batchOf x m C n mirror LS RS f g).wr q.val a.val = plane x m C (42 * a.val + 6 * 0 + q.val) := by
    intro q a; fin_cases q <;> fin_cases a <;> rfl
  have lf : ∀ (q : Fin 5) (a : Fin 2), (batchOf x m C n mirror LS RS f g).lf q.val a.val =
      bif mirror then Nat.xor (lanes m C n) (plane x m C (42 * a.val + 6 * 1 + q.val)) else plane x m C (42 * a.val + 6 * 1 + q.val) := by
    intro q a; fin_cases q <;> fin_cases a <;> rfl
  have get : ∀ k, (if mirror then tb.flip else tb).get k = (tb.get k).map fun m => if mirror then m.flip else m := by
    intro k
    cases mirror
    · simp
    · simpa using get_flip tb k
  refine ⟨hall, ?_, ?_, ?_, ?_⟩
  · intro q a h t ht
    rw [get, Option.map_eq_none_iff] at h
    rw [nx q a ⟨t, ht⟩, key q a _ (by simp only; omega), h]
    simp [eb]
  · intro q a m' h
    rw [get] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have e : (if mirror then m.flip else m).state = m.state := by cases mirror <;> rfl
    rw [e, nx q a m.state, key q a _ (by have := m.state.isLt; omega), hm]
    have := m.state.isLt
    simp only [eb]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · intro q a m' h
    rw [get] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have e : (if mirror then m.flip else m).write = m.write := by cases mirror <;> rfl
    rw [e, wr, key q a 0 (by decide), hm]
    rfl
  · intro q a m' h
    rw [get] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := key q a 1 (by decide)
    rw [hm] at h1
    have h2 : decide (eb false (some m) 1 = 1) = m.left := by cases hl : m.left <;> simp [eb, hl]
    rw [h2] at h1
    rw [lf]
    cases mirror
    · exact h1
    · change (_ ^^^ _ : ℕ).testBit _ = !m.left
      rw [Nat.testBit_xor, hall, h1]; simp

/-- What the engine needs for an array of undecided tables, with a certificate instead of `TB`. -/
def Covered (x n : ℕ) : Prop := ∀ i < n, ∀ tb : Program 5, enc tb = lane 96 x i % 2 ^ 84 → TabReg tb

theorem covered_of {x m C n : ℕ} {mirror : Bool} {LS RS f g : List ℕ} (hm : 0 < m) (hC : C ≤ 96) (hn : n ≤ m * C)
    (h : ∀ i < 96 * m, ∀ tb : Program 5, (batchOf x m C n mirror LS RS f g).Holds i tb → TabReg tb) : Covered x n := by
  intro i hi tb htb
  have e : m * (i / m) + i % m = i := Nat.div_add_mod i m
  have hc : i / m < C := Nat.div_lt_of_lt_mul (by omega)
  have hj := Nat.mod_lt i hm
  have h1 := holds (mirror := mirror) (LS := LS) (RS := RS) (f := f) (g := g) (n := n) hC hc hj (by rw [e]; exact hi) (by rw [e]; exact htb)
  have h2 := h _ (by omega) _ h1
  cases mirror
  · simpa using h2
  · exact tabReg_flip (by simpa using h2)

/-! Untrusted: the same masks, computed while the file is read, as input for the hint builders. -/

def repC (n w : ℕ) : ℕ := (List.range w).foldl (fun acc _ => (acc <<< n) + 1) 0
def lanesC (m C n : ℕ) : ℕ := Id.run do
  let mut out := 0
  for c in [0:C] do out := out ||| (repC 96 (min m (n - m*c)) <<< c)
  return out
end ArrHard

/-! The leaf: left-over tables are looked up in class arrays, and every class array has its own check. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

theorem okA_of_covered {x n : ℕ} (h : ArrHard.Covered x n) : okA (10, n, x) :=
  fun i hi tb code _ => treeR_of_tab (h i hi tb code)

/-- Part of a class array: class number, first position, length. -/
def slA (Cs : List AD) (s : ℕ × ℕ × ℕ) : AD :=
  ((nthR s.1 Cs).1, s.2.2, Nat.mod (Nat.shiftRight (nthR s.1 Cs).2.2 (Nat.mul 96 s.2.1)) (Nat.shiftLeft 1 (Nat.mul 96 s.2.2)))

theorem slA_ok {Cs : List AD} (h : ∀ x ∈ Cs, okA x) {s : ℕ × ℕ × ℕ} (fit : s.2.1 + s.2.2 ≤ (nthR s.1 Cs).2.1) :
    okA (slA Cs s) := by
  intro i hi
  have hi : i < s.2.2 := hi
  have g : Good (nthR s.1 Cs).1 (lane 96 (nthR s.1 Cs).2.2 (s.2.1 + i)) := nthR_ok h s.1 (s.2.1 + i) (by change _ < (nthR s.1 Cs).2.1; omega)
  have e : lane 96 (slA Cs s).2.2 i = lane 96 (nthR s.1 Cs).2.2 (s.2.1 + i) := by
    change ((((nthR s.1 Cs).2.2 >>> (96 * s.2.1)) % (1 <<< (96 * s.2.2))) >>> (96 * i)) % 2^96 =
      ((nthR s.1 Cs).2.2 >>> (96 * (s.2.1 + i))) % 2^96
    rw [Nat.one_shiftLeft]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < 96
    · have : 96 * i + j < 96 * s.2.2 := by omega
      simp only [hj, this, decide_true, Bool.true_and]
      congr 1
      ring
    · simp [hj]
  change Good (nthR s.1 Cs).1 (lane 96 (slA Cs s).2.2 i)
  rw [e]
  exact g

/-- Go on with a literal. -/
def forceB (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x
theorem forceB_eq (x : ℕ) (f : ℕ → Bool) : forceB x f = f x := by cases x <;> rfl

def digit (h i : ℕ) : ℕ := Nat.mod (Nat.shiftRight h (Nat.mul 20 i)) 0x100000

/-- Every table of `x` is found in one of the parts `Ys`; the hint gives part and position, 20 bits per table. -/
def splitA (x : AD) (Ys : List AD) (h n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih i g => forceB (Nat.div (digit h g) 0x2000) fun s => both (Nat.ble x.1 (nthR s Ys).1)
      (both (Nat.ble (Nat.succ (Nat.mod (digit h g) 0x2000)) (nthR s Ys).2.1)
        (both (Nat.beq (wcode x.2.2 i) (wcode (nthR s Ys).2.2 (Nat.mod (digit h g) 0x2000))) (ih (Nat.succ i) (Nat.succ g))))) n

theorem splitA_succ (x : AD) (Ys : List AD) (h n i g : ℕ) : splitA x Ys h (n+1) i g =
    forceB (Nat.div (digit h g) 0x2000) fun s => both (Nat.ble x.1 (nthR s Ys).1)
      (both (Nat.ble (Nat.succ (Nat.mod (digit h g) 0x2000)) (nthR s Ys).2.1)
        (both (Nat.beq (wcode x.2.2 i) (wcode (nthR s Ys).2.2 (Nat.mod (digit h g) 0x2000)))
          (splitA x Ys h n (Nat.succ i) (Nat.succ g)))) := rfl

theorem splitA_ok {x : AD} {Ys : List AD} {h n i g : ℕ} (ok : splitA x Ys h n i g = true) (hY : ∀ y ∈ Ys, okA y) :
    ∀ k, k < n → Good x.1 (lane 96 x.2.2 (i + k)) := by
  induction n generalizing i g with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [splitA_succ, forceB_eq] at ok
    obtain ⟨o1, ok⟩ := both_true ok
    obtain ⟨o2, ok⟩ := both_true ok
    obtain ⟨o3, o4⟩ := both_true ok
    intro k hk
    cases k with
    | zero =>
      intro tb code card
      refine nthR_ok hY _ _ (Nat.le_of_ble_eq_true o2) tb ?_ (card.trans (Nat.le_of_ble_eq_true o1))
      have e1 : ∀ a j : ℕ, lane 96 a j % 2^84 = wcode a j := fun a j =>
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))
      rw [code, Nat.add_zero, e1, beq_eq o3]
      exact (e1 _ _).symm
    | succ k =>
      have := ih (i := i+1) o4 k (by omega)
      rwa [show i + 1 + k = i + (k+1) by omega] at this

def splitG (Ys : List AD) (h : ℕ) : List AD → ℕ → Bool
  | [], _ => true
  | x :: xs, g => both (splitA x Ys h x.2.1 0 g) (splitG Ys h xs (Nat.add g x.2.1))

def slOK (Cs : List AD) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | s :: ss => both (Nat.ble (Nat.add s.2.1 s.2.2) (nthR s.1 Cs).2.1) (slOK Cs ss)

/-- Parts of class arrays and positions for the left-over tables of one group. -/
abbrev Where := List (ℕ × ℕ × ℕ) × ℕ

def DecC (Cs R : List AD) (w : Where) : Prop := both (slOK Cs w.1) (splitG (w.1.map (slA Cs)) w.2 R 0) = true

theorem splitG_ok {Ys : List AD} {h : ℕ} (hY : ∀ y ∈ Ys, okA y) {R : List AD} {g : ℕ} (ok : splitG Ys h R g = true) :
    ∀ x ∈ R, okA x := by
  induction R generalizing g with
  | nil => intro x hx; cases hx
  | cons r R ih =>
    obtain ⟨a, b⟩ := both_true ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro i hi
      have := splitA_ok a hY i hi
      rwa [Nat.zero_add] at this
    · exact ih b x hx

theorem slOK_mem {Cs : List AD} {ss : List (ℕ × ℕ × ℕ)} (h : slOK Cs ss = true) :
    ∀ s ∈ ss, s.2.1 + s.2.2 ≤ (nthR s.1 Cs).2.1 := by
  induction ss with
  | nil => intro s hs; cases hs
  | cons t ts ih =>
    obtain ⟨a, b⟩ := both_true h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Nat.le_of_ble_eq_true a
    · exact ih b s hs

theorem decC_ok {Cs R : List AD} {w : Where} (h : DecC Cs R w) (hC : ∀ x ∈ Cs, okA x) : ∀ x ∈ R, okA x := by
  obtain ⟨h1, h2⟩ := both_true h
  refine splitG_ok (fun y hy => ?_) h2
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
  exact slA_ok hC (slOK_mem h1 s hs)

/-- Lane batches of the given sizes decide the tables from position `p` on. -/
def chunksQ (S T : ℕ) (last : Bool) (Ds : List ℕ) (D nd : ℕ) : List ℕ → ℕ → Bool
  | [], p => Nat.ble nd p
  | n :: ns, p => both (chkD S T n p last Ds D) (chunksQ S T last Ds D nd ns (Nat.add p n))

theorem chunksQ_ok {S T c : ℕ} {last : Bool} {Ds : List ℕ} {D nd : ℕ} {ns : List ℕ} (hl : last = true → c ≤ 1) {p : ℕ}
    (ok : chunksQ S T last Ds D nd ns p = true) :
    ∀ j, p ≤ j → j < nd → Good c (lane 96 D j) := by
  induction ns generalizing p with
  | nil => intro j h1 h2; have := Nat.le_of_ble_eq_true ok; omega
  | cons n ns ih =>
    obtain ⟨o1, o2⟩ := both_true ok
    intro j h1 h2
    by_cases h : j < p + n
    · intro tb code card
      refine chkD_sound (c := c) o1 hl (i := j - p) (by omega) ?_ card
      rw [show p + (j - p) = j by omega, code]
      exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))
    · exact ih o2 j (by change p + n ≤ j; omega) h2

theorem lanes_ok {S T c : ℕ} {last : Bool} {Ds : List ℕ} {x : AD} {ns : List ℕ} (hl : last = true → c ≤ 1) (hc : x.1 = c)
    (ok : chunksQ S T last Ds x.2.2 x.2.1 ns 0 = true) : okA x := by
  subst hc
  exact fun j hj => chunksQ_ok hl ok j (Nat.zero_le j) hj

end BB5.Engine

/-! Data for the leaf, computed while the file is read; the kernel checks the result. -/

namespace BB5.Engine
open BB5.Lane

def at2 {α : Type} [Inhabited α] (a : Array (Array α)) (g i : ℕ) : α := (a.getD g #[]).getD i default

/-- Join many small numbers, `W` bits each, by halves. -/
def joinW (W : ℕ) (f : ℕ → ℕ) (lo n : ℕ) : ℕ → ℕ
  | 0 => (List.range n).foldr (fun i acc => (acc <<< W) ||| f (lo + i)) 0
  | k+1 => if n ≤ 16 then (List.range n).foldr (fun i acc => (acc <<< W) ||| f (lo + i)) 0 else
      let h := n / 2
      joinW W f lo h k ||| (joinW W f (lo + h) (n - h) k <<< (W * h))

def pack96 (xs : Array ℕ) : ℕ := joinW 96 (fun i => xs.getD i 0) 0 xs.size 40

/-- Positions of the bits of a long mask with `n` bits. -/
def bitsOf (mask n : ℕ) : Array ℕ := Id.run do
  let mut out := #[]
  for k in [0:n/4096+1] do
    let b := (mask >>> (4096*k)) % 2^4096
    if b ≠ 0 then
      for j in [0:64] do
        let mut w := (b >>> (64*j)) % 2^64
        while w ≠ 0 do
          let z := Nat.log2 w
          out := out.push (4096*k + 64*j + z)
          w := w ^^^ (1 <<< z)
  return out

/-- Bit masks of the table entries, one bit per table. -/
def planes (cs : Array ℕ) : RegLane.Hint.Src :=
  let lo := cs.map (· % 2^42)
  let hi := cs.map fun c => (c >>> 42) % 2^42
  let pl := fun (a b : ℕ) => joinW 32 (fun k => Id.run do
    let mut w := 0
    for i in [0:32] do
      if ((if a = 0 then lo else hi).getD (32*k+i) 0).testBit b then w := w ||| (1 <<< i)
    return w) 0 (cs.size/32+1) 40
  let tab := fun (h : ℕ → ℕ → ℕ) => (Array.range 5).map fun q => (Array.range 2).map fun a => h q a
  ⟨0, #[], 2^cs.size - 1, (Array.range 5).map fun q => (Array.range 2).map fun a => (Array.range 5).map fun t => pl a (6*(2+t)+q),
    tab fun q a => pl a q, tab fun q a => pl a (6+q)⟩

/-- `PairLane.Hint.closeS` with a worklist: only new lanes of a class are passed on. Classes `((2 q + a) A + l) B + r`. -/
def closeW (s : RegLane.Hint.Src) (B : ℕ) (g : Array ℕ) : Array ℕ := Id.run do
  let A := s.D
  let pre := fun (d : Array ℕ) (D : ℕ) => Id.run do
    let mut out : Array (Array (ℕ × ℕ)) := Array.replicate D #[]
    for l in [0:D] do
      for a in [0:2] do out := out.modify d[2*l+a]! (·.push (a, l))
    return out
  let pL := pre s.d A
  let pR := pre g B
  let mut mv : Array (Array (ℕ × ℕ × ℕ × Bool)) := Array.replicate 10 #[]
  for q in [0:5] do
    for a in [0:2] do
      for t in [0:5] do
        for b in [0:2] do
          for left in [false, true] do
            let m := s.ins left q a t b
            if m ≠ 0 then mv := mv.modify (2*q+a) (·.push (t, b, m, left))
  let mut S : Array ℕ := (Array.replicate (10*A*B) 0).set! 0 s.all
  let mut N := S
  let mut todo : Array ℕ := #[0]
  let mut hd := 0
  while hd < todo.size do
    let v := todo[hd]!
    hd := hd + 1
    let x := N[v]!
    N := N.set! v 0
    let r := v % B
    let l := v / B % A
    for (t, b, m, left) in mv[v / (A*B)]! do
      let y := x &&& m
      if y ≠ 0 then
        for (a', p) in (if left then pL[l]! else pR[r]!) do
          let k := if left then ((2*t+a')*A + p)*B + g[2*r+b]! else ((2*t+a')*A + s.d[2*l+b]!)*B + p
          let z := S[k]!
          let n := z ||| y
          if n ≠ z then
            S := S.set! k n
            if N[k]! = 0 then todo := todo.push k
            N := N.modify k (· ||| (y ^^^ (y &&& z)))
  return S

/-- Tables of `s` that the automaton pair certifies: the closure of `closeW`, but a table is dropped as soon as it meets a missing entry. -/
def pairMask (s : RegLane.Hint.Src) (A : ℕ) (f : Array ℕ) (B : ℕ) (g : Array ℕ) : ℕ := Id.run do
  let pre := fun (d : Array ℕ) (D : ℕ) => Id.run do
    let mut out : Array (Array (ℕ × ℕ)) := Array.replicate D #[]
    for l in [0:D] do
      for a in [0:2] do out := out.modify d[2*l+a]! (·.push (a, l))
    return out
  let pL := pre f A
  let pR := pre g B
  let mut mv : Array (Array (ℕ × ℕ × ℕ × Bool)) := Array.replicate 10 #[]
  let mut mis : Array ℕ := #[]
  for q in [0:5] do
    for a in [0:2] do
      mis := mis.push (s.all ^^^ (s.all &&& ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0))
      for t in [0:5] do
        for b in [0:2] do
          for left in [false, true] do
            let m := s.ins left q a t b
            if m ≠ 0 then mv := mv.modify (2*q+a) (·.push (t, b, m, left))
  let mut S : Array ℕ := (Array.replicate (10*A*B) 0).set! 0 s.all
  let mut N := S
  let mut todo : Array ℕ := #[0]
  let mut hd := 0
  let mut live := s.all
  while hd < todo.size do
    let v := todo[hd]!
    hd := hd + 1
    let x0 := N[v]! &&& live
    N := N.set! v 0
    if x0 ≠ 0 then
      let bad := x0 &&& mis[v / (A*B)]!
      let x := x0 ^^^ bad
      live := live ^^^ bad
      if x ≠ 0 then
        let r := v % B
        let l := v / B % A
        for (t, b, m, left) in mv[v / (A*B)]! do
          let y := x &&& m
          if y ≠ 0 then
            for (a', p) in (if left then pL[l]! else pR[r]!) do
              let k := if left then ((2*t+a')*A + p)*B + g[2*r+b]! else ((2*t+a')*A + f[2*l+b]!)*B + p
              let z := S[k]!
              let n := z ||| y
              if n ≠ z then
                S := S.set! k n
                if N[k]! = 0 then todo := todo.push k
                N := N.modify k (· ||| (y ^^^ (y &&& z)))
  return live

/-- Long lanes: 1 = repeats, 2 = stuck, 0 = neither. -/
def laneKind (S T : ℕ) (Ds : List ℕ) (cs : Array ℕ) : Array ℕ := Id.run do
  let mut out := #[]
  for k in [0:(cs.size+31)/32] do
    let ws := cs.extract (32*k) (32*k+32)
    let N := ws.size
    let o := ones S N
    let T0 := packW S (ws.map (· % 2^42))
    let T1 := packW S (ws.map fun w => (w >>> 42) % 2^42)
    let H := hist (step (2^S-1) T0 (T0 ^^^ T1) o (o * 0x7df7df7df7df) (o * 0x1041041) (o * 31)) T ⟨o, 0, 0, 0, 0, 0⟩ []
    let z := get H 0
    let al := bitAt o (z.K + o * 31) 5
    let lp := al &&& loops (S-1) (2^(S-1)-1) o (get H) z Ds
    for i in [0:N] do
      out := out.push (if (lp >>> (S*i)) % 2 = 1 then 1 else if (al >>> (S*i)) % 2 = 0 then 2 else 0)
  return out

/-- Bit masks of many tables with few operations on long numbers; table `i` of `n` sits in lane `96 (i % m) + i / m`, `m = (n + 95) / 96`. -/
def srcR (rows : Array ℕ) (m n : ℕ) (mirror : Bool) (D : ℕ) (d : Array ℕ) : RegLane.Hint.Src := Id.run do
  let r := ArrHard.repC 96 m
  let mut all := 0
  for c in [0:rows.size] do all := all ||| ((if n - m*c ≥ m then r else ArrHard.repC 96 (n - m*c)) <<< c)
  let pl := fun k => Id.run do
    let mut out := 0
    for c in [0:rows.size] do out := out ||| (((rows[c]! >>> k) &&& r) <<< c)
    return out
  let tab := fun (h : ℕ → ℕ → ℕ) => (Array.range 5).map fun q => (Array.range 2).map fun a => h q a
  return ⟨D, d, all, (Array.range 5).map fun q => (Array.range 2).map fun a => (Array.range 5).map fun t => pl (42*a + 6*(2+t) + q),
    tab fun q a => pl (42*a + q), tab fun q a => if mirror then all ^^^ pl (42*a + 6 + q) else pl (42*a + 6 + q)⟩
def planesB (cs : Array ℕ) : RegLane.Hint.Src :=
  let m := (cs.size+95)/96
  srcR ((Array.range 96).map fun c => pack96 (cs.extract (m*c) (m*c+m))) m cs.size false 0 #[]

/-- First pair that certifies each table, 99 for none; only the tables that are left are packed again. -/
def pairBlock (lib : Array (ℕ × Array ℕ)) (prs : Array (ℕ × ℕ)) (cs : Array ℕ) : Array ℕ := Id.run do
  let mut cl := Array.replicate cs.size 99
  let mut ix := Array.range cs.size
  let mut s := planesB cs
  let mut rem := s.all
  let mut left := cs.size
  for p in [0:prs.size] do
    if rem ≠ 0 then
      let (f, g) := prs[p]!
      let (A, fd) := lib[f]!
      let (B, gd) := lib[g]!
      let m := rem &&& pairMask s A fd B gd
      if m ≠ 0 then
        let w := (ix.size + 95) / 96
        for b in bitsOf m (96*w) do
          cl := cl.set! ix[w*(b%96) + b/96]! p
          left := left - 1
        rem := rem ^^^ m
        if 4 * left < 3 * ix.size then
          ix := ix.filter fun i => cl[i]! = 99
          s := planesB (ix.map fun i => cs[i]!)
          rem := s.all
  return cl

/-- Classes: 0-40 pairs, 50 loops by step 127, 51 stuck by 127, 52 and 53 the same for 255, 98 and 100 stuck with two or three open entries,
99 not decided yet. `pool` holds the allowed open entries and the code. -/
def classify (lib : Array (ℕ × Array ℕ)) (prs : Array (ℕ × ℕ)) (ds127 ds255 : List ℕ) (pool : Array (ℕ × ℕ)) : Array ℕ := Id.run do
  let cs := pool.map Prod.snd
  let mut cl := Array.mkEmpty cs.size
  for b in [0:(cs.size+131071)/131072] do cl := cl ++ pairBlock lib prs (cs.extract (131072*b) (131072*b+131072))
  for (S, T, Ds, k) in [(128, 127, ds127, 50), (256, 255, ds255, 52)] do
    let ix := (Array.range cs.size).filter fun i => cl[i]! = 99
    let r := laneKind S T Ds (ix.map fun i => cs[i]!)
    for j in [0:ix.size] do
      let i := ix[j]!
      if r[j]! = 1 then cl := cl.set! i k
      else if r[j]! = 2 then cl := cl.set! i (if pool[i]!.1 ≤ 1 then k+1 else if pool[i]!.1 = 2 then 98 else 100)
  return cl

/-- Join parts of 1200 tables: long literals are slow to compile, so class arrays are stored in parts. -/
def joinP (xs : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.lor x (Nat.shiftLeft ih 115200)) xs
def joinPs (xs : List (ℕ × ℕ × List ℕ)) : List AD := xs.map fun p => (p.1, p.2.1, joinP p.2.2)

def poolOf (R : List AD) : Array (ℕ × ℕ) := R.foldl (fun acc x => acc ++ (codes x).map fun w => (x.1, w % 2^84)) #[]

/-- Class of a table with automaton number or mark `a`: 1023 open, 1022 and 1021 lanes with 1023 steps, 1020 and 1019 with 4095 steps,
1018 and 1017 with 8191 steps (each time: stuck, or repeats), 1016 own certificate, otherwise an automaton. -/
def kindOf (a : ℕ) (batch : Array ℕ) : ℕ :=
  if a = 1023 then 97 else if a = 1022 then 55 else if a = 1021 then 54 else if a = 1020 then 57 else if a = 1019 then 56 else
  if a = 1018 then 59 else if a = 1017 then 58 else if a = 1016 then 96 else 60 + batch.getD a 0

/-- Largest number of tables in a piece. Classes 98, 100 and 102 are split once more. -/
def capOf (k : ℕ) : ℕ := if k < 50 then 38400 else if k < 52 then 4096 else if k < 54 then 1024 else if k < 56 then 128 else if k < 60 then 8 else if k < 96 then 2400 else if k < 98 then 4096 else 16

/-- Decode `n` numbers from `x`; number `s` takes `fr[s]` of the 4096 slots (asymmetric numeral system, one big number). -/
def unpick (fr : Array ℕ) (n x : ℕ) : Array ℕ := Id.run do
  let mut slot : Array ℕ := #[]
  let mut start : Array ℕ := #[]
  for s in [0:fr.size] do
    start := start.push slot.size
    slot := slot ++ Array.replicate fr[s]! s
  let mut x := x
  let mut out := #[]
  for _ in [0:n] do
    let r := x % 4096
    let s := slot[r]!
    out := out.push s
    x := fr[s]! * (x >>> 12) + (r - start[s]!)
  return out

/-- A piece of the class arrays: class, allowed open entries, codes; and the automata of its tables (classes from 60 to 95). -/
abbrev PieceR := ℕ × ℕ × Array ℕ × Array ℕ
/-- Left-over arrays per group, already classified. `pick`: automaton number or mark for the sorted tables of class 99;
`batch`: far batch per automaton. The tables of classes 96 and 97 are kept in the order of their codes. -/
def mkPlan (pools : Array (Array (ℕ × ℕ))) (cls : Array (Array ℕ)) (pick : Array ℕ) (batch : Array ℕ) : Array PieceR × Array Where := Id.run do
  let mut r99 := #[]
  for g in [0:pools.size] do
    for i in [0:pools[g]!.size] do
      if at2 cls g i = 99 then r99 := r99.push (at2 pools g i).2
  let sorted := r99.qsort (· < ·)
  let mut content : Array (Array ℕ) := Array.replicate 103 #[]
  let mut rank : Std.HashMap ℕ (ℕ × ℕ) := ∅
  for i in [0:sorted.size] do
    let a := pick.getD i 1023
    let k := kindOf a batch
    rank := rank.insert sorted[i]! (a, content[k]!.size)
    if k = 96 ∨ k = 97 then content := content.modify k (·.push sorted[i]!)
  let mut cmax : Array ℕ := Array.replicate 103 10
  for k in [51, 53, 55, 57, 59] do cmax := cmax.set! k 1
  cmax := ((cmax.set! 98 2).set! 100 3).set! 102 2
  let mut pks : Array (Array ℕ) := Array.replicate 103 #[]
  let mut pos : Array (Array (ℕ × ℕ)) := #[]
  for g in [0:pools.size] do
    let mut ps := #[]
    for i in [0:pools[g]!.size] do
      let code := (at2 pools g i).2
      let mut k := at2 cls g i
      let mut p := 0
      if k = 99 then
        let (a, r) := rank.getD code (1023, 0)
        k := kindOf a batch
        p := r
        if k ≥ 60 ∧ k < 96 then pks := pks.modify k (·.push a)
      if k < 96 ∨ k ≥ 98 then
        p := content[k]!.size
        content := content.modify k (·.push (if k ≥ 98 then code + 2^(84 + (scan code 1100).getD 0) else code))
      ps := ps.push (k, p)
    pos := pos.push ps
  let mut base : Array ℕ := Array.replicate 104 0
  let mut pieces : Array PieceR := #[]
  for k in [0:103] do
    base := base.set! k pieces.size
    let xs := content[k]!
    for j in [0:(xs.size + capOf k - 1) / capOf k] do
      let lo := capOf k * j
      pieces := pieces.push (k, cmax[k]!, xs.extract lo (lo + capOf k), pks[k]!.extract lo (lo + capOf k))
  let mut wh := #[]
  for g in [0:pools.size] do
    let mut sl : Array (ℕ × ℕ × ℕ) := #[]
    let mut ds := #[]
    let mut last : Std.HashMap ℕ ℕ := ∅
    for (k, p) in (pos[g]!) do
      let t := base[k]! + p / capOf k
      let o := p % capOf k
      let s ← match last[t]? with
        | some s => pure s
        | none =>
          last := last.insert t sl.size
          sl := sl.push (t, if k = 96 ∨ k = 97 then 0 else o, 0)
          pure (sl.size - 1)
      sl := sl.modify s fun (t, a, l) => (t, a, max l (o - a + 1))
      ds := ds.push (s * 0x2000 + (o - (sl[s]!).2.1))
    wh := wh.push (sl.toList, joinW 20 (fun i => ds.getD i 0) 0 ds.size 40)
  return (pieces, wh)

/-- The checked top below each start table (open entries, code), and its number of arrays with three open entries. -/
abbrev Top := Group × ℕ
/-- A start table that repeats at once has no batches and goes to the class arrays. -/
def topG (ds : List ℕ) (s : ℕ × ℕ) : Top :=
  if (scan s.2 63).isNone then (([(s.1, 1, s.2)], []), 0) else
  let b := build 64 63 64 ds s.1 3 #[s.2]
  (conv b, (b.2.2 + 63) / 64)
/-- Arrays with three open entries, for the groups; and the other tables that the tops leave over. -/
def frL (ts : List Top) : List AD := ts.flatMap fun t => (rest t.1).take t.2
def haL (ts : List Top) : List AD := ts.flatMap fun t => (rest t.1).drop t.2

/-- A group with its passed successors packed in one number per batch part: parent (6 bits), count (5 bits), successors (5 bits each). -/
abbrev GroupP := List AD × List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ))
def packPL (xs : PL) : ℕ := xs.foldr (fun p acc => p.1 + 64 * (p.2.length + 32 * p.2.foldr (fun m a => m + 32 * a) acc)) 0
def packG (g : Group) : GroupP := (g.1, g.2.map fun b => (b.1, b.2.1, b.2.2.map fun p => (p.1.length, packPL p.1, p.2.1, p.2.2)))
def unMs (k : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih x => Nat.mod x 32 :: ih (Nat.div x 32)) k
def unPL (n : ℕ) : ℕ → PL :=
  Nat.rec (motive := fun _ => ℕ → PL) (fun _ => []) (fun _ ih x =>
    (Nat.mod x 64, unMs (Nat.mod (Nat.div x 64) 32) (Nat.div x 2048)) ::
      ih (Nat.shiftRight x (Nat.add 11 (Nat.mul 5 (Nat.mod (Nat.div x 64) 32))))) n
/-- Unpack; the check runs on this, so nothing about the packing has to be proved. -/
def unG (g : GroupP) : Group := (g.1, g.2.map fun b => (b.1, b.2.1, b.2.2.map fun p => (unPL p.1 p.2.1, p.2.2.1, p.2.2.2)))

def packT (ts : List Top) : List (GroupP × ℕ) := ts.map fun t => (packG t.1, t.2)
def unT (ts : List (GroupP × ℕ)) : List Top := ts.map fun t => (unG t.1, t.2)

/-- `FarMix.close` with whole rows as one number (`n` bits per entry): the product of a row with the matrix of a symbol is needed once for all moves. -/
def closeM (s : RegLane.Hint.Src) (F : Array (Array (Array ℕ))) (n : ℕ) : List (List ℕ) × ℕ := Id.run do
  let D := s.D
  let N := 5*D+1
  let nd := fun (q l : ℕ) => 1 + q*D + l
  let one := (List.range N).foldl (fun x i => x + (1 <<< (n*i))) 0
  let full := 2^n - 1
  let fr := F.map fun x => x.map fun y => y.map (· * one)
  let f := fun (a l l' : ℕ) => ((F.getD a #[]).getD l #[]).getD l' 0
  let mut M : Array ℕ := Array.replicate (2*N) s.all
  -- left moves by next state and scanned symbol there
  let mut mv : Array (Array (ℕ × ℕ × ℕ)) := Array.replicate 10 #[]
  for a in [0:2] do
    for q in [0:5] do
      let ms := s.all ^^^ ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0
      for l in [0:D] do M := M.set! (a*N + nd q l) ms
      for t in [0:5] do
        for b in [0:2] do
          let r := s.ins false q a t b
          if r ≠ 0 then
            for l in [0:D] do
              for l2 in [0:D] do
                let x := r &&& f b l l2
                if x ≠ 0 then M := M.modify (a*N + nd q l) (· ||| (x <<< (n * nd t l2)))
          let m := s.ins true q a t b
          if m ≠ 0 then mv := mv.modify (2*t+b) (·.push (q, a, m * one))
  let mut now := 1
  let mut row : Array ℕ := Array.replicate (2*N) 1 -- last change of a row, and of the rows of a symbol
  let mut sym : Array ℕ := #[1, 1]
  let mut seen : Array ℕ := Array.replicate (4*N) 0
  let mut old : Array ℕ := Array.replicate (4*N) 0
  let mut ex : Array (ℕ × Array ℕ) := Array.replicate (2*N) (0, #[])
  let mut go := true
  while go do
    go := false
    for a1 in [0:2] do
      for t in [0:5] do
        for l1 in [0:D] do
          let R := a1*N + nd t l1
          for b in [0:2] do
            if row[R]! > seen[2*R+b]! ∨ sym[b]! > seen[2*R+b]! then
              seen := seen.set! (2*R+b) now
              if (ex[R]!).1 < row[R]! then
                let w := M[R]!
                ex := ex.set! R (row[R]!, (Array.range N).map fun i => ((w >>> (n*i)) &&& full) * one)
              let e := (ex[R]!).2
              let mut Q := 0
              for i in [0:N] do
                if e[i]! ≠ 0 then Q := Q ||| (e[i]! &&& M[b*N+i]!)
              if Q ≠ old[2*R+b]! then
                old := old.set! (2*R+b) Q
                for (q, a, m) in mv[2*t+b]! do
                  let z := Q &&& m
                  if z ≠ 0 then
                    let fl := (fr.getD a1 #[]).getD l1 #[]
                    for l in [0:D] do
                      let k := a*N + nd q l
                      let x := M[k]!
                      let y := x ||| (z &&& fl[l]!)
                      if y ≠ x then
                        now := now + 1
                        M := M.set! k y
                        row := row.set! k now
                        sym := sym.set! a now
                        go := true
  let mut B := s.all <<< n
  let mut g2 := true
  while g2 do
    g2 := false
    for p in [0:N] do
      let x := (B >>> (n*p)) &&& full
      if x ≠ 0 then
        let y := B ||| ((x * one) &&& M[p]!)
        if y ≠ B then
          B := y
          g2 := true
  return ([(M.extract 0 N).toList, (M.extract N (2*N)).toList], B)

def hintM (s : RegLane.Hint.Src) (F : List (List (List ℕ))) (n : ℕ) : List (List ℕ) × ℕ :=
  closeM s ((F.map fun x => (x.map List.toArray).toArray).toArray) n

end BB5.Engine

/-! Block closures: a finite graph whose edges carry blocks of `l` cells describes both half tapes; macro nodes
(state, side of entry, popped node, kept node) are closed under running the table through one block.
Such a closure gives `TabReg`. No set theory. -/

namespace BlkClo
open BeaverBound

section
variable (D : ℕ → ℕ → ℕ) (E : ℕ → ℕ → ℕ → Prop) (ND : ℕ → ℕ → ℕ → ℕ → Prop)

/-- State `q` on symbol `a` inside a block, `k` cells `u` to the left, `m` cells `v` to the right (nearest cell lowest),
between graph nodes `x` and `y`: the run leaves the block and arrives at a macro node. -/
inductive Good (x y : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | ri {q a k u m v z} : D q a = z + 1 → z % 2 = 1 → Good x y (z/4) (v%2) (k+1) (2*u + z/2%2) m (v/2) → Good x y q a k u (m+1) v
  | ro {q a k u v z x'} : D q a = z + 1 → z % 2 = 1 → E x (2*u + z/2%2) x' → ND (z/4) 0 y x' → Good x y q a k u 0 v
  | li {q a k u m v z} : D q a = z + 1 → z % 2 = 0 → Good x y (z/4) (u%2) k (u/2) (m+1) (2*v + z/2%2) → Good x y q a (k+1) u m v
  | lo {q a u m v z y'} : D q a = z + 1 → z % 2 = 0 → E y (2*v + z/2%2) y' → ND (z/4) 1 x y' → Good x y q a 0 u m v
end

variable {D : ℕ → ℕ → ℕ} {E : ℕ → ℕ → ℕ → Prop} {ND : ℕ → ℕ → ℕ → ℕ → Prop}

abbrev Cell (N l : ℕ) := Fin N × Fin l × Fin (2^l)

/-- cell by cell version of the graph -/
def Ce (E : ℕ → ℕ → ℕ → Prop) {N l : ℕ} (b : ℕ) (n n' : Cell N l) : Prop :=
  (n'.2.1.val = n.2.1.val + 1 ∧ n'.1 = n.1 ∧ n'.2.2.val = 2 * n.2.2.val + b) ∨
  (n.2.1.val + 1 = l ∧ n'.2.1.val = 0 ∧ n'.2.2.val = 0 ∧ E n.1 (2 * n.2.2.val + b) n'.1)

def st (E : ℕ → ℕ → ℕ → Prop) {N l : ℕ} (b : Fin 2) (X : Set (Cell N l)) : Set (Cell N l) := {n' | ∃ n ∈ X, Ce E b.val n n'}

def Z {N l : ℕ} (r : ℕ) : Set (Cell N l) := {n | n.1.val = r ∧ n.2.2.val = 0}
def far (E : ℕ → ℕ → ℕ → Prop) {N l : ℕ} (r : ℕ) : Set (Cell N l) := {n | ∃ i, n ∈ (st E 0)^[i] (Z r)}

theorem far_fix {N l r : ℕ} (hr : E r 0 r) : st E 0 (far E r) = (far E r : Set (Cell N l)) := by
  ext n
  constructor
  · rintro ⟨n0, ⟨i, hi⟩, hn⟩
    exact ⟨i + 1, by rw [Function.iterate_succ_apply']; exact ⟨n0, hi, hn⟩⟩
  · rintro ⟨i, hi⟩
    cases i with
    | succ i => rw [Function.iterate_succ_apply'] at hi; obtain ⟨n0, h0, h1⟩ := hi; exact ⟨n0, ⟨i, h0⟩, h1⟩
    | zero =>
      obtain ⟨⟨x, hx⟩, ⟨k, hk⟩, ⟨u, hu⟩⟩ := n
      obtain ⟨rfl, rfl⟩ : x = r ∧ u = 0 := hi
      cases k with
      | succ k => exact ⟨(⟨x, hx⟩, ⟨k, by omega⟩, ⟨0, hu⟩), ⟨0, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | zero => exact ⟨(⟨x, hx⟩, ⟨l - 1, by omega⟩, ⟨0, hu⟩), ⟨0, rfl, rfl⟩, Or.inr ⟨by simp only; omega, rfl, rfl, by simpa using hr⟩⟩

theorem tabReg_of_blocks {tb : Program 5}
    (hD : ∀ (q : Fin 5) (a : Fin 2) z, D q.val a.val = z + 1 → ∃ m, tb.get (q, a) = some m ∧ m.state.val = z / 4 ∧ m.write.val = z/2%2 ∧ m.left = decide (z % 2 = 0))
    {l N p rl rr : ℕ} (hE : ∀ x w y, E x w y → x < N ∧ y < N ∧ w < 2^l) (hp : p < l) (hl0 : E rl 0 rl) (hr0 : E rr 0 rr)
    (h0 : Good D E ND rl rr 0 0 p 0 (l - 1 - p) 0)
    (h1 : ∀ q P K z w, ND q 0 P K → E z w P → Good D E ND K z q (w%2) 0 0 (l-1) (w/2))
    (h2 : ∀ q P K z w, ND q 1 P K → E z w P → Good D E ND z K q (w%2) (l-1) (w/2) 0 0) : TabReg tb := by
  classical
  have two : (0:ℕ) < 2^l := Nat.two_pow_pos l
  have hN1 := (hE _ _ _ hl0).1
  have hN2 := (hE _ _ _ hr0).1
  refine ⟨Set (Cell N l), Set (Cell N l), inferInstance, inferInstance, far E rl, far E rr, st E, st E,
    fun q a X Y => ∃ n ∈ X, ∃ n' ∈ Y, n.2.1.val + 1 + n'.2.1.val = l ∧ n.2.2.val < 2^n.2.1.val ∧ n'.2.2.val < 2^n'.2.1.val ∧
      Good D E ND n.1 n'.1 q.val a.val n.2.1 n.2.2 n'.2.1 n'.2.2, far_fix hl0, far_fix hr0, ?_, ?_⟩
  · exact ⟨(⟨rl, hN1⟩, ⟨p, hp⟩, ⟨0, two⟩), ⟨0, rfl, rfl⟩, (⟨rr, hN2⟩, ⟨l-1-p, by omega⟩, ⟨0, two⟩), ⟨0, rfl, rfl⟩,
      by simp only; omega, Nat.two_pow_pos _, Nat.two_pow_pos _, h0⟩
  rintro q a X Y ⟨⟨⟨x, hx⟩, ⟨k, hk⟩, ⟨u, hu⟩⟩, hX, ⟨⟨y, hy⟩, ⟨m, hm⟩, ⟨v, hv⟩⟩, hY, hkm, hu', hv', hG⟩
  simp only at hkm hu' hv' hG
  -- the two ways to read one more cell off a half tape
  have mod2 : ∀ (b : Fin 2) n, (2 * n + b.val) % 2 = b.val := fun b n => by have := b.isLt; omega
  have div2 : ∀ (b : Fin 2) n, (2 * n + b.val) / 2 = n := fun b n => by have := b.isLt; omega
  have pw : ∀ i n t, n < 2^i → t < 2 → 2 * n + t < 2^(i+1) := fun i n t h h' => by rw [Nat.pow_succ]; omega
  have ple : ∀ i j, i ≤ j → 2^i ≤ 2^j := fun i j h => Nat.pow_le_pow_right (by decide) h
  have fin2 : ∀ (b : Fin 2) t, b.val = t % 2 → ∀ c : Fin 2, c.val = t % 2 → c = b := fun b t h c h' => Fin.ext (h'.trans h.symm)
  generalize hqv : q.val = qv at hG
  generalize hav : a.val = av at hG
  cases hG with
  | @ri _ _ _ _ m _ z hz hd h =>
    subst hqv hav
    obtain ⟨M, hM, hs, hw, hle⟩ := hD q a z hz
    refine ⟨M, hM, Or.inl ⟨by rw [hle]; simp [hd], ?_⟩⟩
    rintro a' Y' rfl
    obtain ⟨⟨⟨y1, hy1⟩, ⟨m1, hm1⟩, ⟨v1, hv1⟩⟩, hY1, hc⟩ := hY
    rcases hc with ⟨e1, e2, e3⟩ | ⟨_, e2, _⟩
    · simp only [Fin.mk.injEq] at e1 e2 e3
      subst e2 e3
      have hb : 2 * u + z/2%2 < 2^(k+1) := pw _ _ _ hu' (Nat.mod_lt _ (by decide))
      refine ⟨(⟨x, hx⟩, ⟨k+1, by omega⟩, ⟨2*u + z/2%2, hb.trans_le (ple _ _ (by omega))⟩), ⟨_, hX, Or.inl ⟨rfl, rfl, by simp [hw]⟩⟩,
        _, hY1, by simp only; omega, hb, ?_, ?_⟩
      · simp only; rw [show m1 = m by omega]; rw [Nat.pow_succ] at hv'; omega
      · simp only [hs]; rw [mod2, div2] at h; rw [show m1 = m by omega]; exact h
    · simp only at e2; omega
  | @ro _ _ _ _ _ z x' hz hd he hn =>
    subst hqv hav
    obtain ⟨M, hM, hs, hw, hle⟩ := hD q a z hz
    refine ⟨M, hM, Or.inl ⟨by rw [hle]; simp [hd], ?_⟩⟩
    rintro a' Y' rfl
    obtain ⟨⟨⟨y1, hy1⟩, ⟨m1, hm1⟩, ⟨v1, hv1⟩⟩, hY1, hc⟩ := hY
    rcases hc with ⟨e1, _, _⟩ | ⟨e0, _, _, e⟩
    · simp only at e1; omega
    · simp only at e0 e
      have hw' := (hE _ _ _ e).2.2
      have := h1 _ _ _ _ _ hn e
      rw [mod2, div2] at this
      refine ⟨(⟨x', (hE _ _ _ he).2.1⟩, ⟨0, by omega⟩, ⟨0, two⟩), ⟨_, hX, Or.inr ⟨by simp only; omega, rfl, rfl, by simpa [hw] using he⟩⟩,
        _, hY1, by simp only; omega, Nat.two_pow_pos _, ?_, ?_⟩
      · simp only
        have : l = m1 + 1 := e0.symm
        rw [this, Nat.pow_succ] at hw'; omega
      · simp only [hs]; rw [show m1 = l - 1 by omega]; exact this
  | @li _ _ k _ _ _ z hz hd h =>
    subst hqv hav
    obtain ⟨M, hM, hs, hw, hle⟩ := hD q a z hz
    refine ⟨M, hM, Or.inr ⟨by rw [hle]; simp [hd], ?_⟩⟩
    rintro a' X' rfl
    obtain ⟨⟨⟨x1, hx1⟩, ⟨k1, hk1⟩, ⟨u1, hu1⟩⟩, hX1, hc⟩ := hX
    rcases hc with ⟨e1, e2, e3⟩ | ⟨_, e2, _⟩
    · simp only [Fin.mk.injEq] at e1 e2 e3
      subst e2 e3
      have hb : 2 * v + z/2%2 < 2^(m+1) := pw _ _ _ hv' (Nat.mod_lt _ (by decide))
      refine ⟨_, hX1, (⟨y, hy⟩, ⟨m+1, by omega⟩, ⟨2*v + z/2%2, hb.trans_le (ple _ _ (by omega))⟩), ⟨_, hY, Or.inl ⟨rfl, rfl, by simp [hw]⟩⟩,
        by simp only; omega, ?_, hb, ?_⟩
      · simp only; rw [show k1 = k by omega]; rw [Nat.pow_succ] at hu'; omega
      · simp only [hs]; rw [mod2, div2] at h; rw [show k1 = k by omega]; exact h
    · simp only at e2; omega
  | @lo _ _ _ _ _ z y' hz hd he hn =>
    subst hqv hav
    obtain ⟨M, hM, hs, hw, hle⟩ := hD q a z hz
    refine ⟨M, hM, Or.inr ⟨by rw [hle]; simp [hd], ?_⟩⟩
    rintro a' X' rfl
    obtain ⟨⟨⟨x1, hx1⟩, ⟨k1, hk1⟩, ⟨u1, hu1⟩⟩, hX1, hc⟩ := hX
    rcases hc with ⟨e1, _, _⟩ | ⟨e0, _, _, e⟩
    · simp only at e1; omega
    · simp only at e0 e
      have hw' := (hE _ _ _ e).2.2
      have := h2 _ _ _ _ _ hn e
      rw [mod2, div2] at this
      refine ⟨_, hX1, (⟨y', (hE _ _ _ he).2.1⟩, ⟨0, by omega⟩, ⟨0, two⟩), ⟨_, hY, Or.inr ⟨by simp only; omega, rfl, rfl, by simpa [hw] using he⟩⟩,
        by simp only; omega, ?_, Nat.two_pow_pos _, ?_⟩
      · simp only
        have : l = k1 + 1 := e0.symm
        rw [this, Nat.pow_succ] at hw'; omega
      · simp only [hs]; rw [show k1 = l - 1 by omega]; exact this

end BlkClo

/-! The kernel check for block closures on packed numbers, and its soundness. -/

namespace BlkClo
open BeaverBound

/-- evaluate `x` before it is used -/
noncomputable def frc {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

/-- entry `i` of an array of `W`-bit numbers -/
theorem frc_eq {α : Type} (x : ℕ) (f : ℕ → α) : frc x f = f x := by cases x <;> rfl

/-- 64 entries of a packed array; the kernel computes each row once -/
def rowA (A W r : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul (Nat.mul 64 W) r)) (Nat.sub (Nat.pow 2 (Nat.mul 64 W)) 1)
noncomputable def fld (A W i : ℕ) : ℕ := frc (Nat.div i 64) fun r => frc (Nat.mod i 64) fun k =>
  Nat.land (Nat.shiftRight (rowA A W r) (Nat.mul W k)) (Nat.sub (Nat.pow 2 W) 1)

theorem fld_lt (A W i : ℕ) : fld A W i < 2^W := by
  unfold fld
  rw [frc_eq, frc_eq]
  have h : ∀ x, Nat.land x (Nat.sub (Nat.pow 2 W) 1) < 2^W := by
    intro x
    have h : Nat.land x (Nat.sub (Nat.pow 2 W) 1) = x &&& (2^W - 1) := rfl
    rw [h, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  exact h _

/-- digit of a table: 0 = missing, else 1 + 4 * next + 2 * write + (1 = right) -/
def dg (c q a : ℕ) : ℕ := Nat.mod (Nat.div c (Nat.pow 21 (Nat.add (Nat.mul 2 q) a))) 21

/-- run inside a block; result 16 * block + 2 * state + side, or 15 -/
noncomputable def run (c F : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ _ _ _ _ => 15) (fun _ ih q a k u m v =>
    Nat.rec 15 (fun z _ => bif Nat.beq (Nat.mod z 2) 1
      then Nat.rec (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 2 u) (Nat.mod (Nat.div z 2) 2))) (Nat.mul 2 (Nat.div z 4)))
        (fun m' _ => frc (Nat.div z 4) fun q' => frc (Nat.mod v 2) fun a' => frc (Nat.add (Nat.mul 2 u) (Nat.mod (Nat.div z 2) 2)) fun u' =>
          frc (Nat.div v 2) fun v' => ih q' a' (Nat.succ k) u' m' v') m
      else Nat.rec (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 2 v) (Nat.mod (Nat.div z 2) 2))) (Nat.succ (Nat.mul 2 (Nat.div z 4))))
        (fun k' _ => frc (Nat.div z 4) fun q' => frc (Nat.mod u 2) fun a' => frc (Nat.add (Nat.mul 2 v) (Nat.mod (Nat.div z 2) 2)) fun v' =>
          frc (Nat.div u 2) fun u' => ih q' a' k' u' (Nat.succ m) v') k) (dg c q a)) F

structure Dat where
  /-- block length minus 1, start cell -/
  l1 : ℕ
  p : ℕ
  /-- bits per node number, bits per hint -/
  B : ℕ
  H : ℕ
  /-- edges: target + 2^B * (source + 2^B * block), `2B + l` bits each; a node is the number of its first edge -/
  E : ℕ
  nE : ℕ
  /-- macro nodes: 2 * state + side + 16 * (popped + 2^B * kept) -/
  N : ℕ
  nN : ℕ
  /-- right root, start hint, fuel -/
  rr : ℕ
  s0 : ℕ
  fu : ℕ
  hs : List (List ℕ)

noncomputable def Dat.ed (d : Dat) (e : ℕ) : ℕ := fld d.E (Nat.add (Nat.mul 2 d.B) (Nat.succ d.l1)) e
noncomputable def Dat.nd (d : Dat) (j : ℕ) : ℕ := fld d.N (Nat.add 4 (Nat.mul 2 d.B)) j

/-- target, source and block of edge `e`; values that the kernel computes once per literal -/
noncomputable def tgv (d : Dat) (e : ℕ) : ℕ := Nat.mod (d.ed e) (Nat.pow 2 d.B)
noncomputable def srv (d : Dat) (e : ℕ) : ℕ := Nat.mod (Nat.div (d.ed e) (Nat.pow 2 d.B)) (Nat.pow 2 d.B)
noncomputable def lbv (d : Dat) (e : ℕ) : ℕ := Nat.div (Nat.div (d.ed e) (Nat.pow 2 d.B)) (Nat.pow 2 d.B)

noncomputable def ent (c : ℕ) (d : Dat) (cs w : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod cs 2) 0 then frc (Nat.div cs 2) fun q => run c d.fu q (Nat.mod w 2) 0 0 d.l1 (Nat.div w 2)
  else frc (Nat.div cs 2) fun q => run c d.fu q (Nat.mod w 2) d.l1 (Nat.div w 2) 0 0
/-- result of the run for the pair (`cs` = 2 * state + side, edge `e`) -/
noncomputable def rsv (c : ℕ) (d : Dat) (cs e : ℕ) : ℕ := frc (lbv d e) (ent c d cs)
noncomputable def smv (c : ℕ) (d : Dat) (cs e : ℕ) : Bool := Nat.beq (Nat.mod (rsv c d cs e) 2) (Nat.mod cs 2)

/-- push along edge `e` from node `x` with the block of `r`; the macro node is number `j` -/
noncomputable def psh (d : Dat) (r x P j e : ℕ) : Bool :=
  bif Nat.beq (srv d e) x then bif Nat.beq (lbv d e) (Nat.div r 16) then
    bif Nat.beq (d.nd j) (Nat.add (Nat.mod r 16) (Nat.mul 16 (Nat.add P (Nat.mul (Nat.pow 2 d.B) (tgv d e)))))
      then bif Nat.ble (Nat.succ e) d.nE then Nat.ble (Nat.succ j) d.nN else false else false else false else false

noncomputable def pop (c : ℕ) (d : Dat) (cs P K F : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih e h => bif Nat.beq (tgv d e) P then
    bif frc (Nat.mod h (Nat.pow 2 d.H)) (psh d (rsv c d cs e) (bif smv c d cs e then K else srv d e) (bif smv c d cs e then srv d e else K)
        (Nat.mod (Nat.div h (Nat.pow 2 d.H)) (Nat.pow 2 d.H)))
      then frc (Nat.succ e) fun e' => frc (Nat.div h (Nat.pow 2 (Nat.mul 2 d.H))) fun h' => ih e' h' else false
    else true) F

noncomputable def nodeOk (c : ℕ) (d : Dat) (j h : ℕ) : Bool :=
  frc (Nat.mod (d.nd j) 16) fun cs => bif Nat.ble (Nat.succ cs) 10 then
    frc (Nat.mod (Nat.div (d.nd j) 16) (Nat.pow 2 d.B)) fun P => pop c d cs P (Nat.div (Nat.div (d.nd j) 16) (Nat.pow 2 d.B)) d.nE P h else false

noncomputable def row (c : ℕ) (d : Dat) (k : ℕ → Bool) (hs : List ℕ) : ℕ → Bool :=
  List.rec (fun j => k j) (fun h _ ih j => bif nodeOk c d j h then frc (Nat.succ j) ih else false) hs
noncomputable def rows (c : ℕ) (d : Dat) (stop : ℕ) (hs : List (List ℕ)) : ℕ → Bool :=
  List.rec (fun j => Nat.ble stop j) (fun h _ ih j => row c d ih h j) hs

/-- the edges into one node stand together, and the first one has the number of the node -/
noncomputable def ctg (d : Dat) (n : ℕ) : Bool :=
  Nat.rec true (fun e ih => bif frc (tgv d e) fun y => bif Nat.beq y e then true else
    bif Nat.ble 1 e then Nat.beq (tgv d (Nat.sub e 1)) y else false then ih else false) n

/-- everything except the macro nodes -/
noncomputable def hdr (c : ℕ) (d : Dat) : Bool :=
  bif Nat.ble d.p d.l1 then bif Nat.ble 1 d.nE then bif Nat.beq (d.ed 0) 0 then
  bif Nat.ble (Nat.succ d.rr) d.nE then bif Nat.ble (Nat.succ d.rr) (Nat.pow 2 d.B) then bif Nat.beq (d.ed d.rr) (Nat.add d.rr (Nat.mul (Nat.pow 2 d.B) d.rr)) then
  bif ctg d d.nE then
  bif frc (run c d.fu 0 0 d.p 0 (Nat.sub d.l1 d.p) 0) fun r => bif Nat.ble (Nat.succ (Nat.mod r 16)) 10 then
      bif Nat.beq (Nat.mod r 2) 0 then psh d r 0 d.rr (Nat.div d.s0 (Nat.pow 2 d.H)) (Nat.mod d.s0 (Nat.pow 2 d.H))
      else psh d r d.rr 0 (Nat.div d.s0 (Nat.pow 2 d.H)) (Nat.mod d.s0 (Nat.pow 2 d.H)) else false
  then true else false else false else false else false else false else false else false else false


noncomputable def chk (c : ℕ) (d : Dat) : Bool := bif hdr c d then rows c d d.nN d.hs 0 else false

/- Soundness -/

section
variable {c : ℕ} {d : Dat}

def Dat.Ed (d : Dat) (x w y : ℕ) : Prop := ∃ e < d.nE, y = tgv d e ∧ x = srv d e ∧ w = lbv d e
def Dat.Nd (d : Dat) (q s P K : ℕ) : Prop :=
  ∃ j < d.nN, q = d.nd j % 16 / 2 ∧ s = d.nd j % 2 ∧ P = d.nd j / 16 % 2^d.B ∧ K = d.nd j / 16 / 2^d.B

theorem run_sound {x y : ℕ} : ∀ F q a k u m v r, run c F q a k u m v = r → r % 16 < 10 →
    (r % 2 = 0 → ∃ x', d.Ed x (r/16) x' ∧ d.Nd (r%16/2) 0 y x') → (r % 2 = 1 → ∃ y', d.Ed y (r/16) y' ∧ d.Nd (r%16/2) 1 x y') →
    Good (dg c) d.Ed d.Nd x y q a k u m v := by
  intro F
  induction F with
  | zero => intro q a k u m v r h hr; have h : 15 = r := h; omega
  | succ F ih =>
    intro q a k u m v r h hr h0 h1
    cases hz : dg c q a with
    | zero =>
      have h : Nat.rec 15 _ (dg c q a) = r := h
      rw [hz] at h; have h : 15 = r := h; omega
    | succ z =>
      have hz20 : z < 20 := by have : dg c q a < 21 := Nat.mod_lt _ (by decide); omega
      have h : Nat.rec 15 _ (dg c q a) = r := h
      rw [hz] at h
      have h : (bif Nat.beq (z % 2) 1 then _ else _) = r := h
      by_cases hd : z % 2 = 1
      · rw [show Nat.beq (z % 2) 1 = true by rw [hd]; rfl] at h
        simp only [cond_true] at h
        cases m with
        | zero =>
          have h : 16 * (2*u + z/2%2) + 2 * (z/4) = r := h
          obtain ⟨x', e, n⟩ := h0 (by omega)
          rw [show r / 16 = 2*u + z/2%2 by omega] at e
          rw [show r % 16 / 2 = z / 4 by omega] at n
          exact Good.ro hz hd e n
        | succ m =>
          have h : (frc (z/4) fun q' => frc (v%2) fun a' => frc (2*u + z/2%2) fun u' => frc (v/2) fun v' => run c F q' a' (k+1) u' m v') = r := h
          rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
          exact Good.ri hz hd (ih _ _ _ _ _ _ r h hr h0 h1)
      · have hd : z % 2 = 0 := by omega
        rw [show Nat.beq (z % 2) 1 = false by rw [hd]; rfl] at h
        simp only [cond_false] at h
        cases k with
        | zero =>
          have h : 16 * (2*v + z/2%2) + (2 * (z/4) + 1) = r := h
          obtain ⟨x', e, n⟩ := h1 (by omega)
          rw [show r / 16 = 2*v + z/2%2 by omega] at e
          rw [show r % 16 / 2 = z / 4 by omega] at n
          exact Good.lo hz hd e n
        | succ k =>
          have h : (frc (z/4) fun q' => frc (u%2) fun a' => frc (2*v + z/2%2) fun v' => frc (u/2) fun u' => run c F q' a' k u' (m+1) v') = r := h
          rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
          exact Good.li hz hd (ih _ _ _ _ _ _ r h hr h0 h1)

theorem ite2 {a b : Bool} (h : (bif a then b else false) = true) : a = true ∧ b = true := by cases a <;> simp_all

theorem psh_sound {r x P j e : ℕ} (hP : P < 2^d.B) (h : psh d r x P j e = true) :
    ∃ y, d.Ed x (r/16) y ∧ d.Nd (r%16/2) (r%2) P y ∧ ∃ j < d.nN, r % 16 = d.nd j % 16 := by
  unfold psh at h
  obtain ⟨h0, h⟩ := ite2 h
  obtain ⟨h1, h⟩ := ite2 h
  obtain ⟨h2, h⟩ := ite2 h
  obtain ⟨h3, h4⟩ := ite2 h
  have h0 : srv d e = x := Nat.eq_of_beq_eq_true h0
  have h1 : lbv d e = r / 16 := Nat.eq_of_beq_eq_true h1
  have h2 : d.nd j = r % 16 + 16 * (P + 2^d.B * tgv d e) := Nat.eq_of_beq_eq_true h2
  have h3 : e < d.nE := Nat.le_of_ble_eq_true h3
  have h4 : j < d.nN := Nat.le_of_ble_eq_true h4
  have pB := Nat.two_pow_pos d.B
  have k1 : d.nd j % 16 = r % 16 := by omega
  have k2 : d.nd j / 16 = P + 2^d.B * tgv d e := by omega
  refine ⟨tgv d e, ⟨e, h3, rfl, h0.symm, h1.symm⟩, ⟨j, h4, by rw [k1], by omega, ?_, ?_⟩, j, h4, k1.symm⟩
  · rw [k2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP]
  · rw [k2, Nat.add_mul_div_left _ _ pB, Nat.div_eq_of_lt hP, Nat.zero_add]

theorem ctg_spec : ∀ n, ctg d n = true → ∀ e < n, tgv d e ≤ e ∧ ∀ i, tgv d e ≤ i → i ≤ e → tgv d i = tgv d e := by
  intro n
  induction n with
  | zero => intro _ e he; omega
  | succ n ih =>
    intro h
    obtain ⟨h1, h2⟩ := ite2 (show (bif _ then ctg d n else false) = true from h)
    rw [frc_eq] at h1
    have ih := ih h2
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact ih e he
    · have h1 : (bif Nat.beq (tgv d e) e then true else bif Nat.ble 1 e then Nat.beq (tgv d (e-1)) (tgv d e) else false) = true := h1
      cases hb : Nat.beq (tgv d e) e with
      | true =>
        have hb := Nat.eq_of_beq_eq_true hb
        exact ⟨hb.le, fun i h1 h2 => by rw [show i = e by omega]⟩
      | false =>
        rw [hb] at h1
        obtain ⟨h3, h4⟩ := ite2 h1
        have h3 : 1 ≤ e := Nat.le_of_ble_eq_true h3
        have h4 := Nat.eq_of_beq_eq_true h4
        obtain ⟨a1, a2⟩ := ih (e-1) (by omega)
        rw [h4] at a1 a2
        refine ⟨by omega, fun i h1 h2 => ?_⟩
        rcases Nat.lt_or_ge i e with h | h
        · exact a2 i h1 (by omega)
        · rw [show i = e by omega]

theorem pop_succ (cs P K F e h : ℕ) : pop c d cs P K (F+1) e h = bif Nat.beq (tgv d e) P then
    bif frc (Nat.mod h (Nat.pow 2 d.H)) (psh d (rsv c d cs e) (bif smv c d cs e then K else srv d e) (bif smv c d cs e then srv d e else K)
        (Nat.mod (Nat.div h (Nat.pow 2 d.H)) (Nat.pow 2 d.H)))
      then frc (Nat.succ e) fun e' => frc (Nat.div h (Nat.pow 2 (Nat.mul 2 d.H))) fun h' => pop c d cs P K F e' h' else false
    else true := rfl

theorem pop_sound {cs P K : ℕ} : ∀ F e h, pop c d cs P K F e h = true → ∀ e', e ≤ e' → (∀ i, e ≤ i → i ≤ e' → tgv d i = P) →
    ∃ j1 e1, psh d (rsv c d cs e') (bif smv c d cs e' then K else srv d e') (bif smv c d cs e' then srv d e' else K) j1 e1 = true := by
  intro F
  induction F with
  | zero => intro e h H; exact absurd (show false = true from H) (by decide)
  | succ F ih =>
    intro e h H e' he hi
    rw [pop_succ, show Nat.beq (tgv d e) P = true by rw [hi e le_rfl he]; exact Nat.beq_refl P] at H
    obtain ⟨h1, h2⟩ := ite2 (show (bif _ then _ else false) = true from H)
    rw [frc_eq] at h1
    rw [frc_eq, frc_eq] at h2
    rcases Nat.eq_or_lt_of_le he with rfl | hlt
    · exact ⟨_, _, h1⟩
    · exact ih _ _ h2 e' hlt fun i h3 h4 => hi i (Nat.le_of_succ_le h3) h4

theorem row_spec {k : ℕ → Bool} : ∀ hs j, row c d k hs j = true → ∃ j', j ≤ j' ∧ k j' = true ∧ ∀ i, j ≤ i → i < j' → ∃ h, nodeOk c d i h = true := by
  intro hs
  induction hs with
  | nil => intro j h; exact ⟨j, le_rfl, h, fun i _ _ => by omega⟩
  | cons h hs ih =>
    intro j H
    obtain ⟨h1, h2⟩ := ite2 (show (bif nodeOk c d j h then frc (Nat.succ j) (row c d k hs) else false) = true from H)
    rw [frc_eq] at h2
    obtain ⟨j', a1, a2, a3⟩ := ih _ h2
    refine ⟨j', by omega, a2, fun i h3 h4 => ?_⟩
    rcases Nat.eq_or_lt_of_le h3 with rfl | h5
    · exact ⟨h, h1⟩
    · exact a3 i h5 h4

theorem rows_spec {stop : ℕ} : ∀ hs j, rows c d stop hs j = true → ∀ i, j ≤ i → i < stop → ∃ h, nodeOk c d i h = true := by
  intro hs
  induction hs with
  | nil => intro j h i h1 h2; have : stop ≤ j := Nat.le_of_ble_eq_true h; omega
  | cons h hs ih =>
    intro j H i h1 h2
    obtain ⟨j', a1, a2, a3⟩ := row_spec h j (show row c d (rows c d stop hs) h j = true from H)
    rcases Nat.lt_or_ge i j' with h3 | h3
    · exact a3 i h1 h3
    · exact ih _ a2 i h3 h2

theorem nd_lt (j : ℕ) : d.nd j / 16 / 2^d.B < 2^d.B := by
  have h : d.nd j < 2^(4 + 2*d.B) := fld_lt _ _ _
  rw [show 4 + 2*d.B = 4 + (d.B + d.B) by omega, Nat.pow_add, Nat.pow_add] at h
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_assoc]; exact h)

theorem ent_eq {q s w cs : ℕ} (hq : q = cs / 2) (hs : s = cs % 2) :
    (s = 0 → run c d.fu q (w%2) 0 0 d.l1 (w/2) = ent c d cs w) ∧ (s = 1 → run c d.fu q (w%2) d.l1 (w/2) 0 0 = ent c d cs w) := by
  subst hq hs
  constructor
  · intro h
    have e : ent c d cs w = bif Nat.beq (cs % 2) 0 then _ else _ := rfl
    rw [e, h, frc_eq, frc_eq]; rfl
  · intro h
    have e : ent c d cs w = bif Nat.beq (cs % 2) 0 then _ else _ := rfl
    rw [e, h, frc_eq, frc_eq]; rfl

theorem nodeOk_sound (H : ∀ i < d.nN, ∃ h, nodeOk c d i h = true) (hC : ctg d d.nE = true) {q s P K z w : ℕ} (hn : d.Nd q s P K)
    (he : d.Ed z w P) : ∃ r, (s = 0 → run c d.fu q (w%2) 0 0 d.l1 (w/2) = r) ∧ (s = 1 → run c d.fu q (w%2) d.l1 (w/2) 0 0 = r) ∧ r % 16 < 10 ∧
      if r % 2 = s then (∃ y, d.Ed K (r/16) y ∧ d.Nd (r%16/2) (r%2) z y) else ∃ y, d.Ed z (r/16) y ∧ d.Nd (r%16/2) (r%2) K y := by
  obtain ⟨j, hj, rfl, rfl, rfl, rfl⟩ := hn
  obtain ⟨e, he, hP, rfl, rfl⟩ := he
  have low : ∀ i < d.nN, d.nd i % 16 < 10 := by
    intro i hi
    obtain ⟨h, h0⟩ := H i hi
    unfold nodeOk at h0
    rw [frc_eq] at h0
    exact Nat.le_of_ble_eq_true (ite2 h0).1
  obtain ⟨h, h0⟩ := H j hj
  unfold nodeOk at h0
  rw [frc_eq] at h0
  have h1 := (ite2 h0).2
  rw [frc_eq] at h1
  obtain ⟨a1, a2⟩ := ctg_spec _ hC e he
  rw [← hP] at a1 a2
  obtain ⟨j1, e1, h2⟩ := pop_sound _ _ _ h1 e a1 a2
  have pB := Nat.two_pow_pos d.B
  have b1 : srv d e < 2^d.B := Nat.mod_lt _ pB
  have b2 := nd_lt (d := d) j
  have hr : rsv c d (Nat.mod (d.nd j) 16) e = ent c d (d.nd j % 16) (lbv d e) := frc_eq _ _
  obtain ⟨g1, g2⟩ := ent_eq (c := c) (d := d) (w := lbv d e) (cs := d.nd j % 16) (s := d.nd j % 2) rfl (by omega)
  refine ⟨_, g1, g2, ?_⟩
  have hs : smv c d (Nat.mod (d.nd j) 16) e = Nat.beq (ent c d (d.nd j % 16) (lbv d e) % 2) (d.nd j % 2) := by
    unfold smv
    rw [hr]
    have : Nat.mod (Nat.mod (d.nd j) 16) 2 = d.nd j % 2 := by change d.nd j % 16 % 2 = _; omega
    rw [this]; rfl
  rw [hs, hr] at h2
  generalize ent c d (d.nd j % 16) (lbv d e) = r at h2 ⊢
  by_cases hs : r % 2 = d.nd j % 2
  · rw [show Nat.beq (r % 2) (d.nd j % 2) = true by rw [hs]; exact Nat.beq_refl _] at h2
    obtain ⟨y, y1, y2, i, y3, y4⟩ := psh_sound b1 h2
    rw [if_pos hs]
    exact ⟨by rw [y4]; exact low i y3, y, y1, y2⟩
  · rw [show Nat.beq (r % 2) (d.nd j % 2) = false from Bool.eq_false_iff.mpr fun h => hs (Nat.eq_of_beq_eq_true h)] at h2
    obtain ⟨y, y1, y2, i, y3, y4⟩ := psh_sound b2 h2
    rw [if_neg hs]
    exact ⟨by rw [y4]; exact low i y3, y, y1, y2⟩

end

/-- the table `tb` has at least the entries of the code `c` -/
def Fits (c : ℕ) (tb : Program 5) : Prop := ∀ (q : Fin 5) (a : Fin 2) z, dg c q.val a.val = z + 1 →
  ∃ m, tb.get (q, a) = some m ∧ m.state.val = z / 4 ∧ m.write.val = z/2%2 ∧ m.left = decide (z % 2 = 0)

theorem hdr_sound {c : ℕ} {d : Dat} (h : hdr c d = true) (H : ∀ i < d.nN, ∃ h, nodeOk c d i h = true) {tb : Program 5} (hc : Fits c tb) :
    TabReg tb := by
  unfold hdr at h
  obtain ⟨h1, h⟩ := ite2 h
  obtain ⟨h2, h⟩ := ite2 h
  obtain ⟨h3, h⟩ := ite2 h
  obtain ⟨h4, h⟩ := ite2 h
  obtain ⟨h9, h⟩ := ite2 h
  obtain ⟨h5, h⟩ := ite2 h
  obtain ⟨h6, h⟩ := ite2 h
  obtain ⟨h7, _⟩ := ite2 h
  have h1 : d.p ≤ d.l1 := Nat.le_of_ble_eq_true h1
  have h2 : 0 < d.nE := Nat.le_of_ble_eq_true h2
  have h3 : d.ed 0 = 0 := Nat.eq_of_beq_eq_true h3
  have h4 : d.rr < d.nE := Nat.le_of_ble_eq_true h4
  have h5 : d.ed d.rr = d.rr + 2^d.B * d.rr := Nat.eq_of_beq_eq_true h5
  have pB := Nat.two_pow_pos d.B
  have hr : d.rr < 2^d.B := Nat.le_of_ble_eq_true h9
  rw [frc_eq] at h7
  obtain ⟨g1, g2⟩ := ite2 h7
  have g1 : run c d.fu 0 0 d.p 0 (d.l1 - d.p) 0 % 16 < 10 := Nat.le_of_ble_eq_true g1
  have g2 : (bif Nat.beq (run c d.fu 0 0 d.p 0 (d.l1 - d.p) 0 % 2) 0
    then psh d (run c d.fu 0 0 d.p 0 (d.l1 - d.p) 0) 0 d.rr (d.s0 / 2^d.H) (d.s0 % 2^d.H)
    else psh d (run c d.fu 0 0 d.p 0 (d.l1 - d.p) 0) d.rr 0 (d.s0 / 2^d.H) (d.s0 % 2^d.H)) = true := g2
  refine tabReg_of_blocks (D := dg c) (E := d.Ed) (ND := d.Nd) (l := d.l1 + 1) (N := 2^d.B) (p := d.p) (rl := 0) (rr := d.rr) hc ?_ (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro x w y ⟨e, _, rfl, rfl, rfl⟩
    refine ⟨Nat.mod_lt _ pB, Nat.mod_lt _ pB, ?_⟩
    have h : d.ed e < 2^(2*d.B + (d.l1+1)) := fld_lt _ _ _
    rw [show 2*d.B + (d.l1+1) = d.B + d.B + (d.l1+1) by omega, Nat.pow_add, Nat.pow_add] at h
    change d.ed e / 2^d.B / 2^d.B < _
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul h
  · exact ⟨0, h2, by unfold tgv; rw [h3]; exact (Nat.zero_mod _).symm, by unfold srv; rw [h3]; exact ((congrArg (· % _) (Nat.zero_div _)).trans (Nat.zero_mod _)).symm,
      by unfold lbv; rw [h3]; exact ((congrArg (· / _) (Nat.zero_div _)).trans (Nat.zero_div _)).symm⟩
  · refine ⟨d.rr, h4, ?_, ?_, ?_⟩
    · change _ = d.ed d.rr % 2^d.B
      rw [h5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · change _ = d.ed d.rr / 2^d.B % 2^d.B
      rw [h5, Nat.add_mul_div_left _ _ pB, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.mod_eq_of_lt hr]
    · change _ = d.ed d.rr / 2^d.B / 2^d.B
      rw [h5, Nat.add_mul_div_left _ _ pB, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.div_eq_of_lt hr]
  · rw [show d.l1 + 1 - 1 - d.p = d.l1 - d.p by omega]
    refine run_sound _ _ _ _ _ _ _ _ rfl g1 ?_ ?_
    · intro h
      rw [h] at g2
      obtain ⟨y, y1, y2, _⟩ := psh_sound hr (show psh d _ 0 d.rr _ _ = true from g2)
      rw [h] at y2
      exact ⟨y, y1, y2⟩
    · intro h
      rw [h] at g2
      obtain ⟨y, y1, y2, _⟩ := psh_sound pB (show psh d _ d.rr 0 _ _ = true from g2)
      rw [h] at y2
      exact ⟨y, y1, y2⟩
  · intro q P K z w hn he
    obtain ⟨r, r0, r1, r2, r3⟩ := nodeOk_sound H h6 hn he
    refine run_sound _ _ _ _ _ _ _ r (r0 rfl) r2 (fun h => ?_) (fun h => ?_)
    · rw [if_pos h, h] at r3; exact r3
    · rw [if_neg (by omega), h] at r3; exact r3
  · intro q P K z w hn he
    obtain ⟨r, r0, r1, r2, r3⟩ := nodeOk_sound H h6 hn he
    refine run_sound _ _ _ _ _ _ _ r (r1 rfl) r2 (fun h => ?_) (fun h => ?_)
    · rw [if_neg (by omega), h] at r3; exact r3
    · rw [if_pos h, h] at r3; exact r3

theorem chk_sound {c : ℕ} {d : Dat} (h : chk c d = true) {tb : Program 5} (hc : Fits c tb) : TabReg tb := by
  obtain ⟨h1, h2⟩ := ite2 (show (bif hdr c d then rows c d d.nN d.hs 0 else false) = true from h)
  exact hdr_sound h1 (fun i hi => rows_spec _ _ h2 i (Nat.zero_le _) hi) hc

end BlkClo

/-! Builds the closure data while the file is read. Nothing here needs a proof: `chk` tests the result. -/

namespace BlkClo.Hint

abbrev Tup := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (List ℕ)

structure S where
  /-- hash-consed block words: parent, block, count, depth -/
  ids : Std.HashMap (ℕ × ℕ × ℕ) ℕ
  ls : Array (ℕ × ℕ × ℕ × ℕ)
  memo : Std.HashMap (ℕ × ℕ) (ℕ × ℕ × ℕ)
  /-- edges (side, source, block) -> target, and the edges into a node -/
  ed : Std.HashMap (ℕ × ℕ) ℕ
  inn : Std.HashMap ℕ (Array (ℕ × ℕ))
  nds : Array (ℕ × ℕ × ℕ × ℕ)
  ndi : Std.HashMap (ℕ × ℕ × ℕ) ℕ
  /-- macro nodes that pop a given node -/
  by_ : Std.HashMap ℕ (Array ℕ)
  wk : Array (ℕ × ℕ × ℕ)
  bad : Bool

def rn (tb : Array ℕ) (l : ℕ) (q p w : ℕ) : ℕ × ℕ × ℕ := Id.run do
  -- block as a number, cell p from the left is bit p
  let mut q := q; let mut p := p; let mut w := w
  for _ in [0:200000] do
    let a := (w >>> p) % 2
    let x := tb[2*q+a]!
    if x = 0 then return (0, 0, 2)
    let z := x - 1
    if a ≠ z/2%2 then w := w ^^^ (1 <<< p)
    q := z/4
    if z % 2 = 1 then
      if p + 1 = l then return (q, w, 0)
      p := p + 1
    else
      if p = 0 then return (q, w, 1)
      p := p - 1
  return (0, 0, 2)

def mk (s : S) (p w n : ℕ) : S × ℕ :=
  match s.ids[(p, w, n)]? with
  | some i => (s, i)
  | none => ({ s with ids := s.ids.insert (p, w, n) s.ls.size, ls := s.ls.push (p, w, n, (s.ls[p]!).2.2.2 + 1) }, s.ls.size)

def cut (s : S) (K x : ℕ) : S × ℕ := Id.run do
  if (s.ls[x]!).2.2.2 ≤ K then return (s, x)
  let mut r : List (ℕ × ℕ) := []
  let mut y := x
  for _ in [0:K] do
    let (p, w, n, _) := s.ls[y]!
    r := (w, n) :: r
    y := p
  let mut s := s
  y := 1
  for (w, n) in r do
    let (s', y') := mk s y w n
    s := s'; y := y'
  return (s, y)

/-- mode 1: the last `K` blocks; mode 0: runs of equal blocks, counted up to `T` and then with period `P`, the last `K` runs (0 = all) -/
def push (mode T K P : ℕ) (s : S) (x w : ℕ) : S × ℕ :=
  if x = 0 && w = 0 then (s, 0) else
  if mode = 1 then let (s, r) := mk s x w 1; cut s K r else
  let (p, w', n, _) := s.ls[x]!
  if x > 1 && w' = w then mk s p w (if n + 1 ≥ T + P then T else n + 1) else
  let (s, r) := mk s x w 1; if K = 0 then (s, r) else cut s K r

def addE (s : S) (sd x w y : ℕ) : S :=
  if s.ed.contains (2*x+sd, w) then s else
  let k := 2*y+sd
  let ws := (s.by_.getD k #[]).foldl (fun a n => a.push (n, x, w)) s.wk
  { s with ed := s.ed.insert (2*x+sd, w) y, inn := s.inn.insert k ((s.inn.getD k #[]).push (x, w)), wk := ws }

def addN (s : S) (q sd a b : ℕ) : S :=
  if s.ndi.contains (2*q+sd, a, b) then s else
  let k := if sd = 0 then 2*b+1 else 2*a
  let n := s.nds.size
  let ws := (s.inn.getD k #[]).foldl (fun r (x, w) => r.push (n, x, w)) s.wk
  { s with nds := s.nds.push (q, sd, a, b), ndi := s.ndi.insert (2*q+sd, a, b) n, by_ := s.by_.insert k ((s.by_.getD k #[]).push n), wk := ws }

def ent (tb : Array ℕ) (l : ℕ) (s : S) (q sd w : ℕ) : S × ℕ × ℕ × ℕ :=
  match s.memo[(2*q+sd, w)]? with
  | some r => (s, r)
  | none => let r := rn tb l q (if sd = 0 then 0 else l-1) w; ({ s with memo := s.memo.insert (2*q+sd, w) r }, r)

/-- the push of one transition: side, source node, block; and the macro node that follows for a given target -/
def out (s : S) (n x w : ℕ) (r : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let (_, sd, a, b) := s.nds[n]!
  let (a, b) := if sd = 0 then (a, x) else (x, b)
  let _ := w
  if r.2.2 = 0 then (a, b) else (b, a)

def rev (l w : ℕ) : ℕ := Id.run do
  let mut r := 0
  for i in [0:l] do r := 2*r + (w >>> i) % 2
  return r

def build (c par : ℕ) : Tup := Id.run do
  let st := par % 100; let P := par / 100 % 10 + 1
  let mode := par / 1000 % 10; let K := par / 10000 % 100; let T := par / 1000000 % 10; let l := par / 10000000
  let tb : Array ℕ := (Array.range 10).map fun i => c / 21^i % 21
  let fail : Tup := (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [])
  let mut s : S := ⟨{}, #[(0, 0, 0, 0), (1, 0, 0, 0)], {}, {}, {}, #[], {}, {}, #[], false⟩
  s := addE (addE s 0 0 0 0) 1 0 0 0
  let r0 := rn tb l 0 st 0
  if r0.2.2 = 2 then return fail
  let (s1, y0) := push mode T K P s 0 r0.2.1
  s := addE s1 r0.2.2 0 r0.2.1 y0
  s := if r0.2.2 = 0 then addN s r0.1 0 y0 0 else addN s r0.1 1 0 y0
  let mut i := 0
  while i < s.wk.size && i < 400000 do
    let (n, x, w) := s.wk[i]!
    i := i + 1
    let (q, sd, _, _) := s.nds[n]!
    let (s1, r) := ent tb l s q sd w
    if r.2.2 = 2 then return fail
    let (src, ot) := out s1 n x w r
    let (s2, y) := push mode T K P s1 src r.2.1
    s := addE s2 r.2.2 src r.2.1 y
    s := if r.2.2 = 0 then addN s r.1 0 y ot else addN s r.1 1 ot y
  -- numbering: the node (side, word) gets the number of its first edge
  let mut num : Std.HashMap ℕ ℕ := {}
  let mut es : Array (ℕ × ℕ × ℕ × ℕ) := #[]
  let mut pos : Std.HashMap (ℕ × ℕ) ℕ := {}
  for y in [0:s.ls.size] do
    for sd in [0:2] do
      match s.inn[2*y+sd]? with
      | none => pure ()
      | some a =>
        num := num.insert (2*y+sd) es.size
        for (x, w) in a do
          pos := pos.insert (2*x+sd, w) es.size
          es := es.push (y, sd, x, w)
  let nE := es.size
  let nN := s.nds.size
  let B := Nat.log2 nE + 1
  let H := max B (Nat.log2 nN + 1)
  let nu := fun k => num.getD k 0
  -- the left half reads a block with cell l-1 nearest, the right half with cell 0 nearest
  let lab := fun sd w => if sd = 0 then rev l w else w
  let W := 2*B + l
  let mut E := 0
  for e in [0:nE] do
    let (y, sd, x, w) := es[nE-1-e]!
    E := (E <<< W) + (nu (2*y+sd) + ((nu (2*x+sd) + (lab sd w <<< B)) <<< B))
  let mut N := 0
  for j in [0:nN] do
    let (q, sd, a, b) := s.nds[nN-1-j]!
    let (P, k) := if sd = 0 then (nu (2*b+1), nu (2*a)) else (nu (2*a), nu (2*b+1))
    N := (N <<< (4+2*B)) + (2*q + sd + 16 * (P + (k <<< B)))
  let hint := fun (s : S) (r : ℕ × ℕ × ℕ) (src ot : ℕ) =>
    let y := s.ed.getD (2*src+r.2.2, r.2.1) 0
    pos.getD (2*src+r.2.2, r.2.1) 0 + (s.ndi.getD (if r.2.2 = 0 then (2*r.1, y, ot) else (2*r.1+1, ot, y)) 0 <<< H)
  let mut hs : Array (List ℕ) := #[]
  let mut cur : Array ℕ := #[]
  for j in [0:nN] do
    let (q, sd, a, b) := s.nds[j]!
    let mut h := 0
    let mut sh := 0
    for (x, w) in s.inn.getD (if sd = 0 then 2*b+1 else 2*a) #[] do
      let (_, r) := ent tb l s q sd w
      let (src, ot) := out s j x w r
      h := h + (hint s r src ot <<< sh)
      sh := sh + 2*H
    cur := cur.push h
    if cur.size = 64 then
      hs := hs.push cur.toList
      cur := #[]
  hs := hs.push cur.toList
  return (l-1, st, B, H, E, nE, N, nN, nu 1, hint s r0 0 0, hs.toList)

def _root_.BlkClo.Dat.of (t : Tup) : Dat :=
  let (l1, p, B, H, E, nE, N, nN, rr, s0, hs) := t
  ⟨l1, p, B, H, E, nE, N, nN, rr, s0, 100000, hs⟩

end BlkClo.Hint

/-! Checks in one Boolean each: the side conditions are part of the check, so the generated text stays short. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

theorem okA_of_eq {x : AD} {c n : ℕ} (h1 : Nat.beq x.1 c = true) (h2 : Nat.beq x.2.1 n = true) (h : okA (c, n, x.2.2)) : okA x := by
  have e : x = (c, n, x.2.2) := Prod.ext (beq_eq h1) (Prod.ext (beq_eq h2) rfl)
  rw [e]; exact h

theorem lt_more {p : ℕ → Prop} {n : ℕ} (h : ∀ t < n, p t) (hn : p n) : ∀ t < n + 1, p t := by
  intro t ht
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h' | rfl
  · exact h t h'
  · exact hn

/-- All side conditions of the pair check that concern the two automata. -/
noncomputable def pairS (A B : ℕ) (f g : List ℕ) : Bool :=
  let β := ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g
  decide (0 < A) && decide (0 < B) && ((List.range 2).all fun a => (List.range A).all fun l => decide (β.fn a l < A)) &&
  ((List.range 2).all fun a => (List.range B).all fun r => decide (β.gn a r < B)) && decide (β.fn 0 0 = 0) && decide (β.gn 0 0 = 0)

theorem pairS_ok {A B : ℕ} {f g : List ℕ} (h : pairS A B f g = true) :
    0 < A ∧ 0 < B ∧ (∀ a < 2, ∀ l < A, (ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g).fn a l < A) ∧
    (∀ a < 2, ∀ r < B, (ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g).gn a r < B) ∧
    (ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g).fn 0 0 = 0 ∧
    (ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g).gn 0 0 = 0 := by
  unfold pairS at h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2,
    fun a ha l hl => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h3 a (List.mem_range.mpr ha)) l (List.mem_range.mpr hl)),
    fun a ha l hl => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h4 a (List.mem_range.mpr ha)) l (List.mem_range.mpr hl)),
    of_decide_eq_true h5, of_decide_eq_true h6⟩

/-- The pair check for one class array. -/
noncomputable def pairB (x : AD) (m C n A B : ℕ) (LS RS f g : List ℕ) (S : List (List (List ℕ))) : Bool :=
  both (both (Nat.beq x.1 10) (Nat.beq x.2.1 n)) (both (both (Nat.ble 1 m) (both (Nat.ble C 96) (Nat.ble n (Nat.mul m C))))
    (both (both (decide (LS = List.range A)) (both (decide (RS = List.range B)) (pairS A B f g)))
      (Nat.beq ((ArrHard.batchOf x.2.2 m C n false LS RS f g).bad S) 0)))

open ArrHard PairLane FarPack in
theorem pairB_ok {x : AD} {m C n A B : ℕ} {LS RS f g : List ℕ} {S : List (List (List ℕ))} (h : pairB x m C n A B LS RS f g S = true) : okA x := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨hc, hn⟩ := both_true h1
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨m1, h1⟩ := both_true h1
  obtain ⟨m2, m3⟩ := both_true h1
  obtain ⟨h1, hbad⟩ := both_true h
  obtain ⟨l1, h1⟩ := both_true h1
  obtain ⟨l2, h2⟩ := both_true h1
  obtain rfl := of_decide_eq_true l1
  obtain rfl := of_decide_eq_true l2
  obtain ⟨hA, hB, hf, hg, hf₀, hg₀⟩ := pairS_ok h2
  refine okA_of_eq hc hn (okA_of_covered (covered_of (Nat.le_of_ble_eq_true m1) (Nat.le_of_ble_eq_true m2) (Nat.le_of_ble_eq_true m3) fun _ _ _ h =>
    Pair.sound (batchOf x.2.2 m C n false (List.range A) (List.range B) f g) hA hB (fun l hl => List.mem_range.mpr hl)
      (fun l hl => List.mem_range.mpr hl) List.length_range hf hg hf₀ hg₀ S
      (by rw [Nat.eq_of_beq_eq_true hbad, Nat.zero_testBit]) h))

/-- The check with an automaton per table for one class array. -/
noncomputable def mixB (x : AD) (m C n D W : ℕ) (mirror : Bool) (LS NS : List ℕ) (P : List (List ℕ) × ℕ) (F : List (List (List ℕ))) : Bool :=
  both (both (Nat.beq x.1 10) (Nat.beq x.2.1 n)) (both (both (Nat.ble 1 m) (both (Nat.ble C 96) (Nat.ble n (Nat.mul m C))))
    (both (both (Nat.ble 1 D) (both (Nat.beq W (Nat.add (Nat.mul 5 D) 1)) (both (decide (LS = List.range D)) (decide (NS = List.range W)))))
      (both (Nat.blt (ArrHard.lanes m C n) (Nat.pow 2 (Nat.mul 96 m)))
        (Nat.beq (FarMix.bad (ArrHard.batchOf x.2.2 m C n mirror LS [] [] []) ⟨Nat.mul 96 m, D, W, FarPack.rep (Nat.mul 96 m) W, NS, P.1, P.2⟩ F) 0))))

open ArrHard PairLane FarPack in
theorem mixB_ok {x : AD} {m C n D W : ℕ} {mirror : Bool} {LS NS : List ℕ} {P : List (List ℕ) × ℕ} {F : List (List (List ℕ))}
    (h : mixB x m C n D W mirror LS NS P F = true) : okA x := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨hc, hn⟩ := both_true h1
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨m1, h1⟩ := both_true h1
  obtain ⟨m2, m3⟩ := both_true h1
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨hD, h1⟩ := both_true h1
  obtain ⟨hW, h1⟩ := both_true h1
  obtain ⟨l1, l2⟩ := both_true h1
  obtain ⟨hall, hbad⟩ := both_true h
  obtain rfl := of_decide_eq_true l1
  obtain rfl := of_decide_eq_true l2
  rw [Nat.blt_eq] at hall
  exact okA_of_eq hc hn (okA_of_covered (covered_of (Nat.le_of_ble_eq_true m1) (Nat.le_of_ble_eq_true m2) (Nat.le_of_ble_eq_true m3) fun _ hi _ h =>
    FarMix.sound (batchOf x.2.2 m C n mirror (List.range D) [] [] []) ⟨96 * m, D, W, rep (96 * m) W, List.range W, P.1, P.2⟩ F
      (Nat.le_of_ble_eq_true hD) (beq_eq hW) rfl hall (fun l hl => List.mem_range.mpr hl) (fun l hl => List.mem_range.mpr hl)
      (fun l hl => List.mem_range.mp hl) (Nat.eq_of_beq_eq_true hbad) hi h))

/-- Lane batches for one class array: tables that repeat, or (with `last`) get stuck at their only open entry. -/
def laneB (S T : ℕ) (last : Bool) (Ds : List ℕ) (x : AD) (ns : List ℕ) : Bool :=
  both (bif last then Nat.ble x.1 1 else true) (chunksQ S T last Ds x.2.2 x.2.1 ns 0)
theorem laneB_ok {S T : ℕ} {last : Bool} {Ds : List ℕ} {x : AD} {ns : List ℕ} (h : laneB S T last Ds x ns = true) : okA x := by
  obtain ⟨h1, h⟩ := both_true h
  exact lanes_ok (c := x.1) (fun hl => by subst hl; exact Nat.le_of_ble_eq_true h1) rfl h

/-! ### Tops, groups and the class arrays -/

def topsC (ds : List ℕ) : List Top → List (ℕ × ℕ) → Bool
  | [], [] => true
  | t :: ts, s :: ss => both (startsW [(s.1, 1, s.2)] t.1.1) (both (chkW 64 63 ds t.1.1 t.1.2 0) (topsC ds ts ss))
  | _, _ => false

theorem topsC_ok {ds : List ℕ} {ts : List Top} {ss : List (ℕ × ℕ)} (h : topsC ds ts ss = true) (hf : ∀ x ∈ frL ts, okA x)
    (hh : ∀ x ∈ haL ts, okA x) : ∀ s ∈ ss, okA (s.1, 1, s.2) := by
  induction ts generalizing ss with
  | nil => cases ss with
    | nil => intro s hs; cases hs
    | cons s ss => cases h
  | cons t ts ih => cases ss with
    | nil => cases h
    | cons s ss =>
      obtain ⟨h1, h⟩ := both_true h
      obtain ⟨h2, h3⟩ := both_true h
      have ih := ih h3 (fun x hx => hf x (by rw [frL, List.flatMap_cons]; exact List.mem_append_right _ hx))
        (fun x hx => hh x (by rw [haL, List.flatMap_cons]; exact List.mem_append_right _ hx))
      intro s' hs
      rcases List.mem_cons.mp hs with rfl | hs
      · refine decW_ok (S := 64) (T := 63) (Ds := ds) (g := t.1) (xs := [(s'.1, 1, s'.2)]) ?_ (fun y hy => ?_) _ List.mem_cons_self
        · change both _ _ = true
          rw [both_eq, h1, h2]; rfl
        · rw [← List.take_append_drop t.2 (rest t.1)] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hf y (by rw [frL, List.flatMap_cons]; exact List.mem_append_left _ hy)
          · exact hh y (by rw [haL, List.flatMap_cons]; exact List.mem_append_left _ hy)
      · exact ih s' hs

theorem chkW_cat {S T : ℕ} {ds : List ℕ} {E : List AD} (as bs : List BD) (j : ℕ) :
    chkW S T ds E (as ++ bs) j = both (chkW S T ds E as j) (chkW S T ds E bs (j + as.length)) := by
  induction as generalizing j with
  | nil => rfl
  | cons a as ih =>
    change both _ (chkW S T ds E (as ++ bs) (j+1)) = both (both _ (chkW S T ds E as (j+1))) _
    rw [ih, List.length_cons, show j + 1 + as.length = j + (as.length + 1) by omega]
    simp only [both_eq, Bool.and_assoc]

def nthT : List Top → ℕ → Top
  | [], _ => (([], []), 0)
  | x :: _, 0 => x
  | _ :: xs, n+1 => nthT xs n
/-- Batches `j` to `j + l` of top number `i`. -/
def SegC (ds : List ℕ) (ts : List Top) (i j l : ℕ) : Bool := chkW 64 63 ds (nthT ts i).1.1 (((nthT ts i).1.2.drop j).take l) j
def TopD (ds : List ℕ) (ts : List Top) (i : ℕ) : Prop := chkW 64 63 ds (nthT ts i).1.1 (nthT ts i).1.2 0 = true

theorem topD_of {ds : List ℕ} {ts : List Top} {i n : ℕ} (hn : Nat.ble (nthT ts i).1.2.length (20 * n) = true)
    (h : ∀ j < n, SegC ds ts i (20 * j) 20 = true) : TopD ds ts i := by
  have key : ∀ m ≤ n, chkW 64 63 ds (nthT ts i).1.1 ((nthT ts i).1.2.take (20 * m)) 0 = true := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.mul_zero, List.take_zero]; rfl
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h m (by omega)
      rw [show 20 * (m+1) = 20 * m + 20 by ring, List.take_add, chkW_cat, h1, both_eq, Bool.true_and, Nat.zero_add]
      by_cases hl : 20 * m ≤ (nthT ts i).1.2.length
      · rw [List.length_take_of_le hl]; exact h2
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  have := key n le_rfl
  rwa [List.take_of_length_le (Nat.le_of_ble_eq_true hn)] at this

def headsC : List Top → List (ℕ × ℕ) → Bool
  | [], [] => true
  | t :: ts, s :: ss => both (startsW [(s.1, 1, s.2)] t.1.1) (headsC ts ss)
  | _, _ => false

theorem topsD_ok {ds : List ℕ} {ts : List Top} {ss : List (ℕ × ℕ)} {n : ℕ} (hd : ∀ i < n, TopD ds ts i) (hn : Nat.ble ts.length n = true)
    (h : headsC ts ss = true) (hf : ∀ x ∈ frL ts, okA x) (hh : ∀ x ∈ haL ts, okA x) : ∀ s ∈ ss, okA (s.1, 1, s.2) := by
  refine topsC_ok (ds := ds) (ts := ts) ?_ hf hh
  replace hd : ∀ i < ts.length, TopD ds ts i := fun i hi => hd i (lt_of_lt_of_le hi (Nat.le_of_ble_eq_true hn))
  clear hn hf hh
  induction ts generalizing ss with
  | nil => cases ss with
    | nil => rfl
    | cons s ss => cases h
  | cons t ts ih => cases ss with
    | nil => cases h
    | cons s ss =>
      obtain ⟨h1, h2⟩ := both_true h
      have h3 : chkW 64 63 ds t.1.1 t.1.2 0 = true := hd 0 (by simp)
      have h4 := ih h2 fun i hi => hd (i+1) (by simpa using hi)
      change both _ (both _ _) = true
      simp only [both_eq, h1, h3, h4, Bool.and_self]

/-- One group: its four arrays are decided as soon as the class arrays are. -/
abbrev GrpC (ds : List ℕ) (Cs xs : List AD) (g : Group) (w : Where) : Prop :=
  both (both (startsW xs g.1) (chkW 64 63 ds g.1 g.2 0)) (both (slOK Cs w.1) (splitG (w.1.map (slA Cs)) w.2 (rest g) 0)) = true
theorem grpC_ok {ds : List ℕ} {Cs xs : List AD} {g : Group} {w : Where} (h : GrpC ds Cs xs g w) (hC : ∀ x ∈ Cs, okA x) : ∀ x ∈ xs, okA x := by
  obtain ⟨h1, h2⟩ := both_true h
  exact decW_ok h1 (decC_ok h2 hC)

/-- The same in two halves, so that the kernel holds less at a time: the first `j` batches, then the others and the left-over tables. -/
abbrev GrpA (ds : List ℕ) (xs : List AD) (g : Group) (j : ℕ) : Prop := both (startsW xs g.1) (chkW 64 63 ds g.1 (g.2.take j) 0) = true
abbrev GrpB (ds : List ℕ) (Cs : List AD) (g : Group) (w : Where) (j : ℕ) : Prop :=
  both (chkW 64 63 ds g.1 (g.2.drop j) j) (both (slOK Cs w.1) (splitG (w.1.map (slA Cs)) w.2 (rest g) 0)) = true
theorem grpAB_ok {ds : List ℕ} {Cs xs : List AD} {g : Group} {w : Where} {j : ℕ} (h1 : GrpA ds xs g j) (h2 : GrpB ds Cs g w j)
    (hC : ∀ x ∈ Cs, okA x) : ∀ x ∈ xs, okA x := by
  obtain ⟨a1, a2⟩ := both_true h1
  obtain ⟨b1, b2⟩ := both_true h2
  refine grpC_ok (ds := ds) (Cs := Cs) (g := g) (w := w) ?_ hC
  have e : chkW 64 63 ds g.1 g.2 0 = true := by
    rw [← List.take_append_drop j g.2, chkW_cat, a2, both_eq, Bool.true_and, Nat.zero_add]
    by_cases hl : j ≤ g.2.length
    · rw [List.length_take_of_le hl]; exact b1
    · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  change both (both _ _) _ = true
  rw [a1, e, b2]; rfl

theorem okA_all {xs : List AD} {n : ℕ} (h : ∀ t < n, okA (nthR t xs)) (hn : Nat.ble xs.length n = true) : ∀ x ∈ xs, okA x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have e : ∀ (ys : List AD) (i : ℕ) (hi : i < ys.length), nthR i ys = ys[i] := by
    intro ys
    induction ys with
    | nil => intro i hi; simp at hi
    | cons y ys ih => intro i hi; cases i with
      | zero => rfl
      | succ i => exact ih i (by simpa using hi)
  rw [← e xs i hi]
  exact h i (lt_of_lt_of_le hi (Nat.le_of_ble_eq_true hn))
theorem nthR_take (m : ℕ) (xs : List AD) (t : ℕ) (h : t < m) : nthR t (xs.take m) = nthR t xs := by
  induction xs generalizing m t with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    rw [List.take_succ_cons]
    cases t with
    | zero => rfl
    | succ t => exact ih m t (by omega)
theorem okA_take {xs : List AD} {n : ℕ} (h : ∀ t < n, okA (nthR t xs)) : ∀ x ∈ xs.take n, okA x := by
  refine okA_all (n := n) (fun t ht => ?_) ?_
  · rw [nthR_take _ _ _ ht]; exact h t ht
  · exact Nat.ble_eq_true_of_le (List.length_take_le _ _)

/-- A class array of tables with several late open entries; its own group splits them, using only the arrays before it. -/
abbrev LastC (S T : ℕ) (ds : List ℕ) (Cs : List AD) (n : ℕ) (g : Group) (w : Where) : Prop :=
  both (both (startsW [nthR n Cs] g.1) (chkW S T ds g.1 g.2 0))
    (both (slOK (Cs.take n) w.1) (splitG (w.1.map (slA (Cs.take n))) w.2 (rest g) 0)) = true
theorem lastC_ok {S T : ℕ} {ds : List ℕ} {Cs : List AD} {n : ℕ} {g : Group} {w : Where} (hC : ∀ x ∈ Cs.take n, okA x)
    (h : LastC S T ds Cs n g w) : ∀ x ∈ Cs.take (n+1), okA x := by
  obtain ⟨h2, h3⟩ := both_true h
  refine okA_take (lt_more (fun t ht => ?_) ?_)
  · rw [← nthR_take n Cs t ht]; exact nthR_ok hC t
  · exact decW_ok h2 (decC_ok h3 hC) _ List.mem_cons_self
theorem all_of_take {Cs : List AD} {n : ℕ} (h : ∀ x ∈ Cs.take n, okA x) (hn : Nat.ble Cs.length n = true) : ∀ x ∈ Cs, okA x := by
  rwa [List.take_of_length_le (Nat.le_of_ble_eq_true hn)] at h

/-- The tables that the tops leave over. -/
abbrev HighC (Cs R : List AD) (w : Where) : Prop := both (slOK Cs w.1) (splitG (w.1.map (slA Cs)) w.2 R 0) = true
theorem highC_ok {Cs R : List AD} {w : Where} (h : HighC Cs R w) (hC : ∀ x ∈ Cs, okA x) : ∀ x ∈ R, okA x := decC_ok h hC

/-- Part `k` of a list that is cut into parts of the lengths `cs`. -/
def partA {α : Type} (cs : List ℕ) (k : ℕ) (R : List α) : List α := (R.drop (cs.take k).sum).take (cs.getD k 0)
theorem part_all {α : Type} {p : α → Prop} {cs : List ℕ} {R : List α} (hn : Nat.ble R.length cs.sum = true)
    (h : ∀ k < cs.length, ∀ x ∈ partA cs k R, p x) : ∀ x ∈ R, p x := by
  replace hn := Nat.le_of_ble_eq_true hn
  induction cs generalizing R with
  | nil =>
    intro x hx
    rw [List.sum_nil] at hn
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)] at hx
    cases hx
  | cons n ns ih =>
    intro x hx
    rw [← List.take_append_drop n R] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h 0 (by simp) x (by simpa [partA] using hx)
    · refine ih (R := R.drop n) (fun k hk y hy => h (k+1) (by simpa using hk) y ?_) (by rw [List.length_drop]; rw [List.sum_cons] at hn; omega) x hx
      simpa [partA, List.drop_drop] using hy

/-! ### Open tables -/

/-- The 84-bit code `w` and the base-21 code `c` give the same entries. -/
def openChk (w c : ℕ) : Bool := (List.finRange 5).all fun q => (List.finRange 2).all fun a =>
  let d := c / 21 ^ (2 * q.val + a.val) % 21
  Nat.beq d 0 || (w.testBit (42 * a.val + 6 * (2 + (d-1) / 4 % 5) + q.val) && (w.testBit (42 * a.val + 6 * 0 + q.val) == Nat.beq ((d-1) / 2 % 2) 1) &&
    (w.testBit (42 * a.val + 6 * 1 + q.val) == Nat.beq ((d-1) % 2) 0))

theorem get_of_chk {c : ℕ} {tb : Program 5} (h : openChk (enc tb) c = true) (q : Fin 5) (a : Fin 2) (x : ℕ)
    (hx : c / 21 ^ (2 * q.val + a.val) % 21 = x + 1) :
    ∃ m, tb.get (q, a) = some m ∧ m.state.val = x / 4 % 5 ∧ m.write.val = x / 2 % 2 ∧ m.left = decide (x % 2 = 0) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) a (List.mem_finRange a)
  simp only [hx, Nat.add_sub_cancel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd (beq_eq h1) (Nat.succ_ne_zero x)
  rw [ArrHard.enc_bit tb q a _ (by omega)] at h1
  rw [ArrHard.enc_bit tb q a 0 (by decide)] at h2
  rw [ArrHard.enc_bit tb q a 1 (by decide)] at h3
  have beq0 : ∀ m k : ℕ, Nat.beq m k = decide (m = k) := fun m k => by
    cases h5 : Nat.beq m k with
    | true => exact (decide_eq_true (beq_eq h5)).symm
    | false => exact (decide_eq_false fun e => by rw [e, Nat.beq_refl] at h5; cases h5).symm
  rw [beq0] at h2 h3
  cases hg : tb.get (q, a) with
  | none => rw [hg] at h1; simp [eb] at h1
  | some m =>
    rw [hg] at h1 h2 h3
    obtain ⟨t, b, l⟩ := m
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [eb] at h1
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1
      by_contra hne
      change ¬ t.val = _ at hne
      rw [if_neg (by omega)] at h1
      simp at h1
    · have hbl := b.isLt
      have h2 := decide_eq_decide.mp h2
      simp only [eb] at h2
      rw [if_neg (by decide), if_pos trivial] at h2
      change b.val = _
      omega
    · have h3 := decide_eq_decide.mp h3
      simp only [eb] at h3
      rw [if_neg (by decide), if_neg (by decide), if_pos trivial] at h3
      change l = _
      cases l with
      | false => rw [eq_comm, decide_eq_false_iff_not]; intro h; have := h3.mpr h; simp at this
      | true => rw [eq_comm, decide_eq_true_eq]; exact h3.mp (by simp)

theorem open_tab {c : ℕ} (hc : c ∈ openC) {tb : Program 5} (h : openChk (enc tb) c = true) : TB tb := by
  intro M hm
  refine Or.inr (Or.inr ⟨Equiv.refl _, rfl, c, hc, ?_⟩)
  have hr : reindex M (Equiv.refl _) false = M := by
    funext q a
    simp only [reindex, Equiv.refl_symm, Equiv.refl_apply]
    cases M q a with
    | none => rfl
    | some x => obtain ⟨u, b, d⟩ := x; cases u <;> cases d <;> rfl
  rw [hr]
  intro q a x hx
  obtain ⟨m, hg, ht, hb, hl⟩ := get_of_chk h q a x hx
  have hcm := ongoing_command M (q, a) m (hm _ _ hg)
  obtain ⟨t, b, l⟩ := m
  change M q a = _ at hcm
  have e1 : t = Fin.ofNat 5 (x / 4) := Fin.ext ht
  have e2 : b = Fin.ofNat 2 (x / 2) := Fin.ext hb
  change l = _ at hl
  rw [hcm, Move.command, ← e1, ← e2, hl]
  by_cases h4 : x % 2 = 0
  · simp [h4]
  · have h5 : x % 2 = 1 := by omega
    simp [h5]

/-- Every table of the array of open tables is on the list of exceptions. -/
def openB (x : AD) : Bool := (List.range x.2.1).all fun i => openC.any fun c => openChk (lane 96 x.2.2 i % 2^84) c
theorem openB_ok {x : AD} (h : openB x = true) : okA x := by
  intro i hi tb code _
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  refine open_tab hc ?_
  rw [code]; exact h

/-! ### Tables with a block closure of their own: base-21 code and search parameters -/

/-- Every table with code `c` has a finite certificate. -/
def RegC (c : ℕ) : Prop := ∀ tb : Program 5, BlkClo.Fits c tb → TabReg tb
def CertD (cs : List (ℕ × ℕ)) : Prop := ∀ c ∈ cs, RegC c.1
/-- The closures `ts` belong to the tables `cs`; the codes in `big` are checked elsewhere. -/
noncomputable def chkL (big : List ℕ) : List (ℕ × ℕ) → List BlkClo.Hint.Tup → Bool
  | [], _ => true
  | c :: cs, ts => bif big.any (Nat.beq c.1) then chkL big cs ts else match ts with
    | [] => false
    | t :: ts => both (BlkClo.chk c.1 (BlkClo.Dat.of t)) (chkL big cs ts)
theorem chkL_ok {big : List ℕ} (hb : ∀ c ∈ big, RegC c) {cs : List (ℕ × ℕ)} {ts : List BlkClo.Hint.Tup} (h : chkL big cs ts = true) :
    CertD cs := by
  induction cs generalizing ts with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    have key : RegC c.1 ∧ CertD cs := by
      cases e : big.any (Nat.beq c.1) with
      | true =>
        unfold chkL at h
        rw [e, cond_true] at h
        obtain ⟨b, hb1, hb2⟩ := List.any_eq_true.mp e
        exact ⟨(Nat.eq_of_beq_eq_true hb2) ▸ hb b hb1, ih h⟩
      | false =>
        cases ts with
        | nil => unfold chkL at h; rw [e, cond_false] at h; cases h
        | cons t ts =>
          unfold chkL at h
          rw [e, cond_false] at h
          obtain ⟨h1, h2⟩ := both_true h
          exact ⟨fun tb hf => BlkClo.chk_sound h1 hf, ih h2⟩
    intro c' hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact key.1
    · exact key.2 c' hc

def matchC (a : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | c :: cs, i => both (openChk (wcode a i) c.1) (matchC a cs (Nat.succ i))
theorem matchC_ok {a : ℕ} {cs : List (ℕ × ℕ)} {i : ℕ} (h : matchC a cs i = true) :
    ∀ (k : ℕ) (hk : k < cs.length), openChk (wcode a (i + k)) (cs[k]).1 = true := by
  induction cs generalizing i with
  | nil => intro k hk; simp at hk
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := both_true h
    intro k hk
    cases k with
    | zero => exact h1
    | succ k =>
      have := ih h2 k (by simpa using hk)
      rwa [show Nat.succ i + k = i + (k + 1) by omega] at this
/-- The class array holds the tables of the list, in this order. -/
def certB (x : AD) (cs : List (ℕ × ℕ)) : Bool := both (Nat.ble x.2.1 cs.length) (matchC x.2.2 cs 0)
theorem certB_ok {x : AD} {cs : List (ℕ × ℕ)} (h : certB x cs = true) (hd : CertD cs) : okA x := by
  obtain ⟨h1, h2⟩ := both_true h
  intro i hi tb code _
  have hl : i < cs.length := lt_of_lt_of_le hi (Nat.le_of_ble_eq_true h1)
  have h3 := matchC_ok h2 i hl
  rw [Nat.zero_add] at h3
  have e : wcode x.2.2 i = enc tb := by
    rw [code]; exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))).symm
  rw [e] at h3
  refine treeR_of_tab (hd _ (List.getElem_mem hl) tb ?_)
  intro q a z hz
  obtain ⟨m, k1, k2, k3, k4⟩ := get_of_chk h3 q a z hz
  have : z + 1 < 21 := by rw [← show BlkClo.dg _ _ _ = z + 1 from hz]; exact Nat.mod_lt _ (by decide)
  exact ⟨m, k1, by omega, k3, k4⟩

end BB5.Engine

/-! All data of a slice in one tuple, computed once while the file is read, and the checks by number. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- What the kernel needs for one class array: class, six numbers, four lists, hints. -/
abbrev Desc := ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) × List (List (List ℕ)) × List (List ℕ) × ℕ

/-- Tops, arrays with three open entries, group sizes, groups, class arrays, their descriptions, groups of the arrays that are split
once more (with their class), places of the left-over tables, block closures in parts, and the tables that have one (code and parameter). -/
abbrev DataP := List (GroupP × ℕ) × List AD × List ℕ × List GroupP × List (ℕ × ℕ × List ℕ) × List Desc × List (ℕ × GroupP) × List Where ×
  List (ℕ × List BlkClo.Hint.Tup) × List (ℕ × ℕ)

def zT (Z : DataP) : List Top := unT Z.1
def zF (Z : DataP) : List AD := Z.2.1
def zC (Z : DataP) : List ℕ := Z.2.2.1
def zG (Z : DataP) : List GroupP := Z.2.2.2.1
def zP (Z : DataP) : List AD := joinPs Z.2.2.2.2.1
def zD (Z : DataP) : List Desc := Z.2.2.2.2.2.1
def zL (Z : DataP) : List (ℕ × GroupP) := Z.2.2.2.2.2.2.1
def zW (Z : DataP) : List Where := Z.2.2.2.2.2.2.2.1
def zB (Z : DataP) : List (ℕ × List BlkClo.Hint.Tup) := Z.2.2.2.2.2.2.2.2.1
def zK (Z : DataP) : List (ℕ × ℕ) := Z.2.2.2.2.2.2.2.2.2

/-! ### Building the data. Nothing here needs a proof. -/

/-- States and digits of an automaton: four bits per digit, and a last digit 1, or 2 for the mirror image. -/
def libD (z : ℕ) : ℕ × ℕ × Array ℕ :=
  let D := Nat.log2 z / 8
  (z >>> (8*D) - 1, D, (Array.range (2*D)).map fun i => (z >>> (4*i)) % 16)
def batchD (l : ℕ × ℕ × Array ℕ) : ℕ := (if l.2.1 ≤ 5 then 0 else if l.2.1 = 6 then 2 else if l.2.1 ≤ 8 then 4 else 6) + l.1

/-- Entry masks of the tables `cs` for the kernel's order of lanes. -/
def srcA (cs : Array ℕ) (m C : ℕ) (mirror : Bool) (D : ℕ) (d : Array ℕ) : RegLane.Hint.Src :=
  let n := cs.size
  if n < 2000 then
    let ds := (Array.range (96*m)).map fun i => if i % 96 < C ∧ m*(i % 96) + i/96 < n then cs[m*(i % 96) + i/96]! % 2^84 else 0
    let all := ArrHard.lanesC m C n
    let s := planes ds
    { s with D := D, d := d, all := all, v := s.v.map fun r => r.map fun v => if mirror then all ^^^ v else v }
  else srcR ((Array.range C).map fun c => pack96 (cs.extract (m*c) (m*c+m))) m n mirror D d

/-- Sizes of the lane batches. -/
def szs (n N : ℕ) : List ℕ := (List.range ((n+N-1)/N)).map fun i => min N (n - N*i)

def descOf (lib : Array (ℕ × Array ℕ)) (prs : Array (ℕ × ℕ)) (lf : Array (ℕ × ℕ × Array ℕ)) (dsB dsC dsD dsE dsF : List ℕ) (p : PieceR) : Desc :=
  let (k, _, cs, pk) := p
  let n := cs.size
  let C := min 96 n
  let m := (n + C - 1) / C
  let no : List ℕ × List ℕ × List ℕ × List ℕ := ([], [], [], [])
  if k < 50 then
    let (a, b) := prs[k]!
    let (A, f) := lib[a]!
    let (B, g) := lib[b]!
    let S := closeW (srcA cs m C false A f) B g
    (k, (m, C, n, A, B, 0), (List.range A, List.range B, f.toList, g.toList),
      (List.range 10).map fun i => (List.range A).map fun l => (List.range B).map fun r => S[(i*A+l)*B+r]!, [], 0)
  else if k < 60 then
    let (S, ds, N) := if k < 52 then (128, dsB, 512) else if k < 54 then (256, dsC, 256) else if k < 56 then (1024, dsD, 64) else
      if k < 58 then (4096, dsE, 4) else (8192, dsF, 2)
    (k, (S, S-1, k % 2, 0, 0, 0), (ds, szs n N, [], []), [], [], 0)
  else if k < 96 then
    let D := (lf.filter fun l => batchD l = k - 60).foldl (fun x l => max x l.2.1) 0
    let r := (k - 60) % 2
    let F := FarMix.masks D (96*m) (fun i => 96 * (i % m) + i / m) (lf.map fun l => l.2.2) n pk
    let H := hintM (srcA cs m C (r = 1) D #[]) F (96*m)
    (k, (m, C, n, D, 5*D+1, r), (List.range D, List.range (5*D+1), [], []), F, H.1, H.2)
  else (k, (0, 0, 0, 0, 0, 0), no, [], [], 0)

/-- Block closures in parts of at most `lim` macro nodes. -/
def cloParts (lim : ℕ) (big : List ℕ) (cf : List (ℕ × ℕ)) : List (ℕ × List BlkClo.Hint.Tup) := Id.run do
  let mut out := #[]
  let mut cur := #[]
  let mut n := 0
  let mut w := 0
  for (c, p) in cf do
    if big.contains c then n := n + 1 else
      let t := BlkClo.Hint.build c p
      let v := t.2.2.2.2.2.2.2.1
      if w + v > lim ∧ cur.size > 0 then
        out := out.push (n, cur.toList)
        cur := #[]
        n := 0
        w := 0
      cur := cur.push t
      n := n + 1
      w := w + v
  return (out.push (n, cur.toList)).toList

/-- Base-21 code of a table from its 84-bit code. -/
def code21 (w : ℕ) : ℕ := (List.range 10).foldl (fun c i =>
  let q := i / 2
  let e := w >>> (42 * (i % 2) + q)
  match (List.range 5).find? fun t => e.testBit (6 * (2 + t)) with
  | none => c
  | some t => c + (1 + 4 * t + 2 * (e % 2) + (if e.testBit 6 then 0 else 1)) * 21 ^ i) 0

/-- Everything. `pars`: parameters of the tables with a block closure, in the order of their codes. `pick`: automaton numbers, and marks 1016 to 1023 stored right after them. `long`: tables with two open entries that are
reached only after 255 steps (84-bit codes). -/
def mkAll (dsA dsB dsC dsD dsE dsF : List ℕ) (starts : List (ℕ × ℕ)) (lib : Array (ℕ × Array ℕ)) (prs : Array (ℕ × ℕ))
    (libF : Array ℕ) (pick : Array ℕ) (pars : Array ℕ) (big long : List ℕ) : DataP := Id.run do
  let tops := starts.map (topG dsA)
  let fr := frL tops
  let cuts := tops.flatMap fun t => List.replicate (t.2/4) 4 ++ if t.2 % 4 = 0 then [] else [t.2 % 4]
  let mut gs := #[]
  let mut pools := #[]
  let mut at' := 0
  let fa := fr.toArray
  for n in cuts do
    let b := build 64 63 64 dsA 3 1 (codesL (fa.extract at' (at'+n)).toList)
    at' := at' + n
    gs := gs.push (packG (conv b))
    pools := pools.push (poolOf b.2.1)
  pools := pools.push (poolOf (haL tops))
  let all := pools.foldl (· ++ ·) #[]
  let mut cl := classify lib prs dsB dsC all
  if !long.isEmpty then
    for i in [0:cl.size] do
      if cl[i]! = 99 ∧ long.contains all[i]!.2 then cl := cl.set! i 102
  let late := fun k => ((Array.range all.size).filter fun i => cl[i]! = k).map fun i =>
    let c := (all[i]!).2
    c + 2^(84 + (scan c 1100).getD 0)
  let ex := ((chunks 16 (late 98)).map fun ch => (98, build 256 255 16 dsC 2 1 ch)) ++
    ((chunks 16 (late 100)).map fun ch => (100, build 256 255 16 dsC 3 1 ch)) ++
    (chunks 16 (late 102)).map fun ch => (102, build 1024 1023 16 dsD 2 1 ch)
  let exP := ex.map fun e => poolOf e.2.2.1
  let mut cls := #[]
  at' := 0
  for p in pools do
    cls := cls.push (cl.extract at' (at' + p.size))
    at' := at' + p.size
  let lf := libF.map libD
  let pk := pick.map fun a => if a < lf.size then a else a - lf.size + 1016
  let (ps, wh) := mkPlan (pools ++ exP) (cls ++ exP.map (classify lib prs dsB dsC)) pk (lf.map batchD)
  let cf := (((ps.filter fun p => p.1 = 96).map fun p => p.2.2.1.map code21).foldl (· ++ ·) #[]).zip pars
  return ((packT tops), fr, cuts, gs.toList, (ps.map fun p => (p.2.1, p.2.2.1.size, ((chunks 1200 p.2.2.1).map pack96).toList)).toList,
    ((ps.filter fun p => p.1 < 98).map (descOf lib prs lf dsB dsC dsD dsE dsF)).toList,
    (ex.map fun e => (e.1, packG (conv e.2))).toList, wh.toList, cloParts 6000 big cf.toList, cf.toList)

/-! ### The checks -/

def nthD {α : Type} (d : α) (n : ℕ) (l : List α) : α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d) (fun x _ ih n => Nat.rec (motive := fun _ => α) x (fun m _ => ih m) n) l n

def unB (b : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ))) : List BD :=
  b.map fun b => (b.1, b.2.1, b.2.2.map fun p => (unPL p.1 p.2.1, p.2.2.1, p.2.2.2))
/-- Group `k`, first half: it starts with its arrays, and its first 18 batches are right. -/
def grpK1 (ds : List ℕ) (Z : DataP) (k : ℕ) : Bool := match nthD ([], []) k (zG Z) with
  | (a, b) => both (startsW (partA (zC Z) k (zF Z)) a) (chkW 64 63 ds a ((unB b).take 18) 0)
/-- Second half: the other batches, and every left-over table is in a class array. -/
def grpK2 (ds : List ℕ) (Z : DataP) (k : ℕ) : Bool := match nthD ([], []) k (zG Z), nthD ([], 0) k (zW Z) with
  | (a, b), (s, w) => both (chkW 64 63 ds a ((unB b).drop 18) 18) (both (slOK (zP Z) s) (splitG (s.map (slA (zP Z))) w (a.drop (unB b).length) 0))

theorem grpK_ok {ds : List ℕ} {Z : DataP} {k : ℕ} (h1 : grpK1 ds Z k = true) (h2 : grpK2 ds Z k = true) (hC : ∀ x ∈ zP Z, okA x) :
    ∀ x ∈ partA (zC Z) k (zF Z), okA x := by
  unfold grpK1 at h1
  unfold grpK2 at h2
  generalize nthD ([], []) k (zG Z) = g at h1 h2
  generalize nthD ([], 0) k (zW Z) = w at h2
  obtain ⟨a, b⟩ := g
  obtain ⟨s, w⟩ := w
  exact grpAB_ok (g := unG (a, b)) (w := (s, w)) (j := 18) h1 h2 hC

/-- One class array against its description. -/
noncomputable def pieceK (cf : List (ℕ × ℕ)) (x : AD) : Desc → Bool
  | (k, (a, b, c, d, e, f), (l1, l2, l3, l4), H, Q, q) =>
    bif Nat.ble k 49 then pairB x a b c d e l1 l2 l3 l4 H else
    bif Nat.ble k 59 then Bool.rec (motive := fun _ => Bool) (laneB a b false l1 x l2) (laneB a b true l1 x l2) (Nat.beq c 1) else
    bif Nat.ble k 95 then Bool.rec (motive := fun _ => Bool) (mixB x a b c d e false l1 l2 (Q, q) H) (mixB x a b c d e true l1 l2 (Q, q) H) (Nat.beq f 1) else
    bif Nat.beq k 96 then certB x cf else openB x

theorem pieceK_ok {cf : List (ℕ × ℕ)} (hc : CertD cf) {x : AD} {d : Desc} (h : pieceK cf x d = true) : okA x := by
  obtain ⟨k, ⟨a, b, c, d, e, f⟩, ⟨l1, l2, l3, l4⟩, H, Q, q⟩ := d
  unfold pieceK at h
  dsimp only at h
  cases h1 : Nat.ble k 49 with
  | true => rw [h1, cond_true] at h; exact pairB_ok h
  | false =>
    rw [h1, cond_false] at h
    cases h2 : Nat.ble k 59 with
    | true =>
      rw [h2, cond_true] at h
      cases h3 : Nat.beq c 1 with
      | true => rw [h3] at h; exact laneB_ok h
      | false => rw [h3] at h; exact laneB_ok h
    | false =>
      rw [h2, cond_false] at h
      cases h3 : Nat.ble k 95 with
      | true =>
        rw [h3, cond_true] at h
        cases h4 : Nat.beq f 1 with
        | true => rw [h4] at h; exact mixB_ok h
        | false => rw [h4] at h; exact mixB_ok h
      | false =>
        rw [h3, cond_false] at h
        cases h4 : Nat.beq k 96 with
        | true => rw [h4, cond_true] at h; exact certB_ok h hc
        | false => rw [h4, cond_false] at h; exact openB_ok h

/-- Class array number `t`, if it has a description. -/
noncomputable def piK (cf : List (ℕ × ℕ)) (Z : DataP) (t : ℕ) : Bool :=
  bif Nat.ble (zD Z).length t then true else pieceK cf (nthR t (zP Z)) (nthD (97, (0, 0, 0, 0, 0, 0), ([], [], [], []), [], [], 0) t (zD Z))

/-- Array number `n1 + i` is split once more, by its own group, using only the arrays before it. -/
def tailB (S T : ℕ) (ds : List ℕ) (Cs : List AD) (n : ℕ) (g : GroupP) (w : Where) : Bool := match g, w with
  | (a, b), (s, w) => both (both (startsW [nthR n Cs] a) (chkW S T ds a (unB b) 0))
    (both (slOK (Cs.take n) s) (splitG (s.map (slA (Cs.take n))) w (a.drop (unB b).length) 0))
theorem tailB_ok {S T : ℕ} {ds : List ℕ} {Cs : List AD} {n : ℕ} {g : GroupP} {w : Where} (hC : ∀ x ∈ Cs.take n, okA x)
    (h : tailB S T ds Cs n g w = true) : ∀ x ∈ Cs.take (n+1), okA x := by
  obtain ⟨a, b⟩ := g
  obtain ⟨s, w⟩ := w
  exact lastC_ok (g := unG (a, b)) (w := (s, w)) hC h
def taK (dsC dsD : List ℕ) (Z : DataP) (i : ℕ) : Bool :=
  bif Nat.ble (zL Z).length i then true else match nthD (0, ([], [])) i (zL Z) with
    | (k, g) => bif Nat.ble k 100 then tailB 256 255 dsC (zP Z) ((zD Z).length + i) g (nthD ([], 0) ((zC Z).length + 1 + i) (zW Z))
      else tailB 1024 1023 dsD (zP Z) ((zD Z).length + i) g (nthD ([], 0) ((zC Z).length + 1 + i) (zW Z))

theorem pieces_ok {cf : List (ℕ × ℕ)} (hc : CertD cf) {dsC dsD : List ℕ} {Z : DataP} {N2 N3 : ℕ} (h2 : ∀ t < N2, piK cf Z t = true)
    (h3 : ∀ i < N3, taK dsC dsD Z i = true) (l2 : Nat.ble (zD Z).length N2 = true) (l3 : Nat.ble (zL Z).length N3 = true)
    (l : Nat.ble (zP Z).length ((zD Z).length + (zL Z).length) = true) : ∀ x ∈ zP Z, okA x := by
  replace l2 := Nat.le_of_ble_eq_true l2
  replace l3 := Nat.le_of_ble_eq_true l3
  have h0 : ∀ x ∈ (zP Z).take (zD Z).length, okA x := okA_take fun t ht => by
    have := h2 t (by omega)
    unfold piK at this
    rw [show Nat.ble (zD Z).length t = false from Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; omega, cond_false] at this
    exact pieceK_ok hc this
  have key : ∀ i ≤ (zL Z).length, ∀ x ∈ (zP Z).take ((zD Z).length + i), okA x := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have h := h3 i (by omega)
      unfold taK at h
      rw [show Nat.ble (zL Z).length i = false from Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; omega, cond_false] at h
      generalize nthD (0, ([], [])) i (zL Z) = g at h
      obtain ⟨k, g⟩ := g
      dsimp only at h
      cases h1 : Nat.ble k 100 with
      | true => rw [h1, cond_true] at h; exact tailB_ok (ih (by omega)) h
      | false => rw [h1, cond_false] at h; exact tailB_ok (ih (by omega)) h
  exact all_of_take (key _ le_rfl) l

/-- Part `j` of the block closures. -/
noncomputable def clK (big : List ℕ) (cf : List (ℕ × ℕ)) (Z : DataP) (j : ℕ) : Bool :=
  chkL big (partA ((zB Z).map Prod.fst) j cf) (nthD (0, []) j (zB Z)).2
theorem clK_ok {big : List ℕ} (hb : ∀ c ∈ big, RegC c) {cf : List (ℕ × ℕ)} {Z : DataP} {N : ℕ} (h : ∀ j < N, clK big cf Z j = true)
    (l1 : Nat.ble (zB Z).length N = true) (l2 : Nat.ble cf.length ((zB Z).map Prod.fst).sum = true) : CertD cf := by
  refine part_all l2 fun k hk => ?_
  rw [List.length_map] at hk
  exact chkL_ok hb (h k (lt_of_lt_of_le hk (Nat.le_of_ble_eq_true l1)))

/-- Everything together: the start tables are decided. -/
theorem starts_of {ds dsC dsD : List ℕ} {Z : DataP} (hc : CertD (zK Z)) {ss : List (ℕ × ℕ)} {N1 N2 N3 N4 N5 : ℕ}
    (h1 : ∀ k < N1, grpK1 ds Z k = true ∧ grpK2 ds Z k = true) (h2 : ∀ t < N2, piK (zK Z) Z t = true) (h3 : ∀ i < N3, taK dsC dsD Z i = true)
    (h4 : ∀ i < N4, ∀ j < N5, SegC ds (zT Z) i (20 * j) 20 = true)
    (hh : HighC (zP Z) (haL (zT Z)) (nthD ([], 0) (zC Z).length (zW Z))) (hf : frL (zT Z) = zF Z) (ht : headsC (zT Z) ss = true)
    (l1 : Nat.ble (zC Z).length N1 = true) (l2 : Nat.ble (zD Z).length N2 = true) (l3 : Nat.ble (zL Z).length N3 = true)
    (l4 : Nat.ble (zT Z).length N4 = true) (l5 : (zT Z).all (fun t => Nat.ble t.1.2.length (20 * N5)) = true)
    (l : Nat.ble (zP Z).length ((zD Z).length + (zL Z).length) = true) (lc : Nat.ble (zF Z).length (zC Z).sum = true) :
    ∀ s ∈ ss, okA (s.1, 1, s.2) := by
  have hC := pieces_ok hc h2 h3 l2 l3 l
  have nth_len : ∀ (ts : List Top) (i : ℕ), ts.all (fun t => Nat.ble t.1.2.length (20 * N5)) = true →
      Nat.ble (nthT ts i).1.2.length (20 * N5) = true := by
    intro ts
    induction ts with
    | nil => intro i _; exact Nat.ble_eq_true_of_le (Nat.zero_le _)
    | cons t ts ih =>
      intro i h
      rw [List.all_cons, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih i h.2
  have hF : ∀ x ∈ zF Z, okA x := part_all lc fun k hk => by
    have h := h1 k (lt_of_lt_of_le hk (Nat.le_of_ble_eq_true l1))
    exact grpK_ok h.1 h.2 hC
  exact topsD_ok (fun i hi => topD_of (nth_len _ i l5) (h4 i hi)) l4 ht (hf ▸ hF) (highC_ok hh hC)

/-! ### Fixed data: periods, and the pairs of small automata -/

/-- Periods that are tried in the lane passes with 63, 127 and 255 steps. -/
def dsA : List ℕ := [12, 10, 9, 16, 14, 11, 13, 15, 7, 17, 18, 19, 20, 21, 22]
def dsB : List ℕ := [24, 30, 18, 14, 11, 13, 16, 17, 20, 19, 15, 21, 22, 23, 25, 26, 28, 27, 29, 31, 33, 34, 32, 36]
def dsC : List ℕ := [22, 19, 26, 17, 24, 30, 21, 28, 27, 23, 31, 40, 35, 32, 29, 37, 33, 34, 36, 25, 38, 39, 42, 41, 43, 46, 48, 44, 47, 45, 20, 49, 50, 56, 54]
/-- Small automata for the pairs, and the pairs. -/
def libP : Array (ℕ × Array ℕ) := #[(6, #[0, 1, 2, 3, 0, 1, 4, 5, 0, 1, 2, 3]), (6, #[0, 1, 2, 3, 4, 1, 5, 3, 4, 4, 4, 4]), (6, #[0, 1, 2, 3, 2, 2, 0, 4, 2, 5, 0, 4]), (5, #[0, 1, 2, 3, 2, 4, 4, 3, 4, 4]), (7, #[0, 1, 2, 3, 4, 4, 5, 6, 4, 4, 4, 4, 0, 1]), (5, #[0, 1, 2, 3, 2, 1, 4, 4, 4, 4]), (6, #[0, 1, 2, 3, 4, 5, 4, 4, 4, 4, 2, 3]), (2, #[0, 1, 0, 1]), (4, #[0, 1, 2, 3, 0, 1, 2, 3]), (8, #[0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]), (3, #[0, 1, 0, 2, 0, 1]), (4, #[0, 1, 0, 2, 0, 3, 0, 3]), (6, #[0, 1, 2, 3, 4, 5, 2, 3, 2, 1, 5, 5]), (7, #[0, 1, 2, 3, 2, 2, 4, 5, 2, 6, 2, 3, 2, 2]), (7, #[0, 1, 2, 3, 4, 1, 5, 5, 5, 5, 6, 6, 6, 6]), (6, #[0, 1, 2, 3, 4, 5, 2, 3, 4, 4, 4, 4]), (6, #[0, 1, 2, 1, 3, 4, 4, 5, 4, 4, 4, 4]), (7, #[0, 1, 2, 3, 2, 2, 4, 5, 6, 2, 4, 1, 2, 2]), (6, #[0, 1, 2, 3, 4, 5, 3, 3, 0, 1, 3, 3]), (5, #[0, 1, 2, 3, 4, 1, 2, 1, 2, 1]), (6, #[0, 1, 2, 3, 4, 3, 2, 5, 4, 4, 4, 4]), (6, #[0, 1, 2, 3, 4, 5, 3, 3, 3, 1, 3, 3]), (7, #[0, 1, 2, 3, 4, 5, 4, 5, 4, 4, 6, 3, 4, 5]), (6, #[0, 1, 2, 3, 4, 4, 4, 5, 4, 4, 4, 1]), (7, #[0, 1, 2, 3, 4, 5, 6, 6, 2, 3, 2, 3, 6, 6]), (6, #[0, 1, 2, 3, 4, 4, 5, 1, 4, 4, 4, 4]), (5, #[0, 1, 2, 3, 4, 1, 2, 1, 4, 4]), (7, #[0, 1, 2, 3, 4, 5, 0, 6, 4, 4, 4, 4, 2, 3]), (7, #[0, 1, 2, 3, 4, 1, 5, 4, 6, 6, 6, 1, 6, 6]), (6, #[0, 1, 2, 2, 3, 4, 5, 5, 2, 2, 5, 5]), (6, #[0, 1, 2, 3, 4, 5, 4, 1, 4, 4, 4, 2]), (6, #[0, 1, 2, 3, 4, 5, 4, 4, 4, 4, 0, 1]), (6, #[0, 1, 2, 3, 0, 1, 4, 5, 4, 4, 4, 4]), (7, #[0, 1, 2, 3, 4, 1, 5, 6, 2, 5, 5, 5, 5, 5])]
def prsP : Array (ℕ × ℕ) := #[(7, 7), (7, 15), (15, 7), (8, 8), (7, 14), (14, 7), (7, 5), (6, 7), (32, 7), (7, 28), (20, 7), (7, 18), (8, 26), (27, 10), (16, 8), (1, 8), (11, 25), (3, 15), (15, 3), (9, 11), (25, 25), (25, 6), (6, 6), (6, 25), (30, 2), (15, 12), (32, 2), (31, 21), (24, 25), (19, 13), (26, 14), (23, 17), (29, 33), (33, 29), (14, 20), (0, 24), (13, 25), (22, 13), (14, 14), (4, 4), (27, 22)]

end BB5.Engine

/-! From the checked tables to the wording of the reduction step. -/

namespace BB5.Late
open Turing Turing.BusyBeaver

/-- The survival hypothesis of the step, word for word. -/
def Alive (P : Machine (Fin 2) (Fin 5)) : Prop :=
  (∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)

end BB5.Late

namespace BB5.Final
open Turing Turing.BusyBeaver BeaverBound

/-- Entry `x` of a table, as in the codes. -/
def mvC (x : ℕ) : Move 5 := ⟨Fin.ofNat 5 (x / 4), Fin.ofNat 2 (x / 2), Nat.beq (x % 2) 0⟩
def digC (c : ℕ) (k : Key 5) : ℕ := c / 21 ^ (2 * k.1.val + k.2.val) % 21
/-- The table with base-21 code `c`. -/
def tabC (c : ℕ) : Program 5 :=
  ([(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)] : List (Key 5)).filterMap fun k =>
    if digC c k = 0 then none else some (k, mvC (digC c k - 1))

theorem matches_tabC {c : ℕ} {M : MachineOf 5} (h : FitsC c M) : Matches M (tabC c) := by
  have key : ∀ (ks : List (Key 5)) (k : Key 5) (m : Move 5),
      Program.get (ks.filterMap fun k => if digC c k = 0 then none else some (k, mvC (digC c k - 1))) k = some m →
      digC c k ≠ 0 ∧ m = mvC (digC c k - 1) := by
    intro ks
    induction ks with
    | nil => intro k m h; cases h
    | cons x xs ih =>
      intro k m h
      by_cases h0 : digC c x = 0
      · rw [List.filterMap_cons, if_pos h0] at h
        exact ih k m h
      · rw [List.filterMap_cons, if_neg h0] at h
        by_cases hk : k = x
        · subst hk
          rw [Program.get, if_pos rfl] at h
          exact ⟨h0, (Option.some.inj h).symm⟩
        · rw [Program.get, if_neg hk] at h
          exact ih k m h
  intro k m hm
  obtain ⟨h0, rfl⟩ := key _ _ _ hm
  have h1 := h k.1 k.2 (digC c k - 1) (by change digC c k = _; omega)
  unfold ongoing
  rw [h1]
  unfold mvC
  rcases Nat.mod_two_eq_zero_or_one (digC c k - 1) with e | e
  · rw [e]; rfl
  · rw [e]; rfl

theorem multi_add (P : Machine (Fin 2) (Fin 5)) (c : Cfg (Fin 2) (Fin 5)) (i j : ℕ) :
    P.multiStep c (i + j) = (P.multiStep c i).bind fun c' => P.multiStep c' j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Machine.multiStep_succ, ih]
    cases P.multiStep c i with
    | none => rfl
    | some c' => simp [Machine.multiStep_succ]

theorem alive_mono {P : Machine (Fin 2) (Fin 5)} {c : Cfg (Fin 2) (Fin 5)} {i j : ℕ} (hij : i ≤ j)
    (h : ∃ q T, P.multiStep c j = some ⟨some q, T⟩) : ∃ q T, P.multiStep c i = some ⟨some q, T⟩ := by
  obtain ⟨q, T, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [multi_add] at h
  cases hi : P.multiStep c i with
  | none => rw [hi] at h; cases h
  | some c' =>
    obtain ⟨u, U⟩ := c'
    cases u with
    | some u => exact ⟨u, U, rfl⟩
    | none =>
      rw [hi] at h
      cases k with
      | zero => simp at h
      | succ k =>
        have h1 : P.multiStep (⟨none, U⟩ : Cfg (Fin 2) (Fin 5)) 1 = none := rfl
        have h2 := Machine.multiStep_eq_none_mono h1 (show 1 ≤ k + 1 by omega)
        change P.multiStep _ (k + 1) = _ at h
        rw [h2] at h
        cases h

/-- The machine that stops at every missing entry of the table. -/
def macC (c : ℕ) : Machine (Fin 2) (Fin 5) := fun q a =>
  if c / 21 ^ (2 * q.val + a.val) % 21 = 0 then none else
    some (some (Fin.ofNat 5 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 4)),
      Stmt.write (Fin.ofNat 2 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 2))
        (if (c / 21 ^ (2 * q.val + a.val) % 21 - 1) % 2 = 1 then Dir.right else Dir.left))

theorem follow {c : ℕ} {P : MachineOf 5} (hf : FitsC c P) (j : ℕ) (s : Cfg (Fin 2) (Fin 5))
    (h : (macC c).multiStep (Machine.init []) j = some s) : P.multiStep (Machine.init []) j = some s := by
  have hsub : ∀ q a out, macC c q a = some out → P q a = some out := by
    intro q a out h
    unfold macC at h
    by_cases h1 : c / 21 ^ (2 * q.val + a.val) % 21 = 0
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      rw [← h]
      exact hf q a (c / 21 ^ (2 * q.val + a.val) % 21 - 1) (by omega)
  induction j generalizing s with
  | zero => exact h
  | succ j ih =>
    rw [Machine.multiStep_succ] at h
    obtain ⟨⟨q, T⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [Machine.multiStep_succ, ih _ h1, Option.bind_some]
    cases q with
    | none => cases h2
    | some q =>
      change (macC c q T.head).map _ = _ at h2
      change (P q T.head).map _ = _
      cases hm : macC c q T.head with
      | none => rw [hm] at h2; cases h2
      | some out => rw [hm] at h2; rw [hsub _ _ _ hm]; exact h2

/-- State of the table's run after `j` steps; 5 if it has stopped. -/
def staC (c j : ℕ) : ℕ := match (macC c).multiStep (Machine.init []) j with
  | some ⟨some q, _⟩ => q.val
  | _ => 5

theorem staC_run {c j : ℕ} {P : MachineOf 5} (hf : FitsC c P) (h : staC c j < 5) :
    ∃ q T, P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ q.val = staC c j := by
  unfold staC at h ⊢
  split at h
  · rename_i q T e
    exact ⟨q, T, follow hf j _ e, rfl⟩
  · omega

/-- At step `t` the run of the table is in state `k` for the first time, and before it only in smaller states. -/
def firstC (c k t : ℕ) : Bool := Nat.beq (staC c t) k && (List.range t).all fun i => Nat.blt (staC c i) k
/-- The states 1, 2 and 3 are met in this order within 100 steps. -/
def orderC (c : ℕ) : Bool := [1, 2, 3].all fun k => (List.range 100).any (firstC c k)

theorem name_eq {P : MachineOf 5} {e : Fin 5 ≃ Fin 5} {c : ℕ} (h0 : e 0 = 0) (hf : FitsC c (reindex P e false)) (hc : orderC c = true)
    (order : ∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
      ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) : e = Equiv.refl _ := by
  -- the renamed run is the run of the table
  have link : ∀ j q T, P.multiStep (Machine.init []) j = some ⟨some q, T⟩ → staC c j < 5 → (e q).val = staC c j := by
    intro j q T h hs
    obtain ⟨q', T', h1, h2⟩ := staC_run hf hs
    have h3 := reindex_multi P e false (Machine.init []) j
    rw [reindex_init e h0 false, h, h1] at h3
    simp only [Option.map_some, orientCfg, Option.some.injEq, Cfg.mk.injEq] at h3
    rw [← h2, h3.1]
  have one : ∀ k : Fin 5, 0 < k.val → k.val < 4 → (∀ m < k, e m = m) → e k = k := by
    intro k k0 k4 hm
    have h1 := List.all_eq_true.mp hc k.val (by simp; omega)
    obtain ⟨t, ht, h1⟩ := List.any_eq_true.mp h1
    have ht := List.mem_range.mp ht
    simp only [firstC, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1
    obtain ⟨h1, h2⟩ := h1
    have h1 := Nat.eq_of_beq_eq_true h1
    obtain ⟨q, T, h3, h4⟩ := staC_run hf (show staC c t < 5 by omega)
    -- the state of `P` at step `t`
    have h5 := reindex_multi P e false (Machine.init []) t
    rw [reindex_init e h0 false, h3] at h5
    obtain ⟨⟨r, U⟩, h6, h7⟩ := Option.map_eq_some_iff.mp h5.symm
    simp only [orientCfg, Cfg.mk.injEq] at h7
    cases r with
    | none => cases h7.1
    | some r =>
      have hr : e r = k := by
        have : e r = q := by simpa using h7.1
        rw [this]; exact Fin.ext (h4.trans h1)
      have hkr : k ≤ r := by
        by_contra hlt
        have := hm r (not_le.mp hlt)
        rw [this] at hr
        exact hlt (le_of_eq hr.symm)
      rcases eq_or_lt_of_le hkr with rfl | hlt
      · exact hr
      · obtain ⟨i, hi, V, hV⟩ := order t (by omega) r U h6 k hlt
        have h8 := h2 i hi
        rw [Nat.blt_eq] at h8
        have h9 := link i k V hV (by omega)
        have h10 := hm (e k) (by rw [Fin.lt_def]; omega)
        exact absurd (e.injective h10) (by intro h; rw [h] at h9; omega)
  have e1 : e 1 = 1 := one 1 (by decide) (by decide) (by intro m hm; obtain rfl : m = 0 := by omega
                                                         exact h0)
  have e2 : e 2 = 2 := one 2 (by decide) (by decide) (by intro m hm; obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
                                                         exacts [h0, e1])
  have e3 : e 3 = 3 := one 3 (by decide) (by decide) (by intro m hm; obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
                                                         exacts [h0, e1, e2])
  have e4 : e 4 = 4 := by
    have h := e.injective.ne (show (4 : Fin 5) ≠ 0 by decide)
    have h' := e.injective.ne (show (4 : Fin 5) ≠ 1 by decide)
    have h'' := e.injective.ne (show (4 : Fin 5) ≠ 2 by decide)
    have h''' := e.injective.ne (show (4 : Fin 5) ≠ 3 by decide)
    rw [h0] at h; rw [e1] at h'; rw [e2] at h''; rw [e3] at h'''
    omega
  ext q
  fin_cases q
  · simp [h0]
  · simp [e1]
  · simp [e2]
  · simp [e3]
  · simp [e4]

/-- The form of a slice hypothesis. -/
theorem step_of {cs : List ℕ} (tree : ∀ c ∈ cs, TreeR (n := 5) 47176865 (tabC c)) (ho : openC.all orderC = true)
    {P : Machine (Fin 2) (Fin 5)} (start : ∃ c ∈ cs, FitsC c P)
    (alive : (∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
      (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧ ∃ q d, P q 0 = some (some 0, Stmt.write 0 d))
    (order : ∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
      ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩)
    (hx : ∀ c ∈ openC, FitsC c P → RegCert P) : RegCert P := by
  have live : ∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩ := by
    rcases alive with h | h
    · exact alive_mono (by decide) h
    · exact h.1
  obtain ⟨c, hc, hf⟩ := start
  rcases tree c hc P (matches_tabC hf) with h | h | ⟨e, h0, d, hd, he⟩
  · obtain ⟨q, T, h'⟩ := live
    have h : P.multiStep (Machine.init []) 47176866 = none := h
    rw [h] at h'
    cases h'
  · exact h
  · refine hx d hd ?_
    obtain rfl := name_eq h0 he (List.all_eq_true.mp ho d hd) order
    have hr : reindex P (Equiv.refl _) false = P := by
      funext q a
      simp only [reindex, Equiv.refl_symm, Equiv.refl_apply]
      cases P q a with
      | none => rfl
      | some x => obtain ⟨u, b, d⟩ := x; cases u <;> cases d <;> rfl
    rwa [hr] at he

/-- Start tables: open entries, lane code and base-21 code belong together. -/
theorem tree_of {ss : List (ℕ × ℕ)} (h : ∀ s ∈ ss, BB5.Engine.okA (s.1, 1, s.2)) {cs : List ℕ}
    (hc : ∀ c ∈ cs, ∃ s ∈ ss, BB5.Engine.enc (tabC c) = BB5.Lane.lane 96 s.2 0 % 2 ^ 84 ∧ (holes (tabC c)).card ≤ s.1) :
    ∀ c ∈ cs, TreeR (n := 5) 47176865 (tabC c) := by
  intro c hcs
  obtain ⟨s, hs, h1, h2⟩ := hc c hcs
  exact h s hs 0 Nat.one_pos _ h1 h2

end BB5.Final

/-! Accelerated runs of a partial table: directed configurations, blocks of cells, run-length half tapes.
A sweep over a run of equal blocks is one step of the checker. Step counts are exact. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

abbrev HT := ListBlank Symbol

/-- Directed configuration: the head reads the first cell of `a` (ahead), `o` is the half tape behind it.
`d = true`: the machine faces left. -/
structure DC where
  d : Bool
  q : Fin 5
  a : HT
  o : HT

def DC.view (c : DC) : Cfg Symbol (Fin 5) :=
  if c.d then ⟨some c.q, ⟨c.a.head, c.a.tail, c.o⟩⟩ else ⟨some c.q, ⟨c.a.head, c.o, c.a.tail⟩⟩

theorem view_turn (d : Bool) (q : Fin 5) (x : Symbol) (a o : HT) :
    (DC.mk (!d) q (a.cons x) o).view = (DC.mk d q (o.cons x) a).view := by
  cases d <;> simp [DC.view]

/-- `n` steps lead from `c` to `c'`, for every machine that extends the table. -/
def Go (tb : Program 5) (n : ℕ) (c c' : DC) : Prop :=
  ∀ M : MachineOf 5, Matches M tb → M.multiStep c.view n = some c'.view

theorem multi_add (M : MachineOf 5) (c : Cfg Symbol (Fin 5)) (i j : ℕ) :
    M.multiStep c (i + j) = (M.multiStep c i).bind fun c' => M.multiStep c' j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Machine.multiStep_succ, ih]
    cases M.multiStep c i with
    | none => rfl
    | some c' => simp [Machine.multiStep_succ]

variable {tb : Program 5}

theorem Go.refl (c : DC) : Go tb 0 c c := fun _ _ => rfl

theorem Go.trans {n m : ℕ} {c c' c'' : DC} (h : Go tb n c c') (h' : Go tb m c' c'') : Go tb (n + m) c c'' := by
  intro M hM
  rw [multi_add, h M hM, Option.bind_some, h' M hM]

theorem Go.of_view {n : ℕ} {c c' d d' : DC} (h : Go tb n c c') (e : d.view = c.view) (e' : d'.view = c'.view) :
    Go tb n d d' := by
  intro M hM
  rw [e, e', h M hM]

theorem go_one {d : Bool} {q : Fin 5} {a o : HT} {m : Move 5} (h : tb.get (q, a.head) = some m) :
    Go tb 1 ⟨d, q, a, o⟩ (if m.left = d then ⟨d, m.state, a.tail, o.cons m.write⟩
      else ⟨!d, m.state, o, a.tail.cons m.write⟩) := by
  intro M hM
  have he : M q a.head = m.command := ongoing_command M (q, a.head) m (hM _ _ h)
  rw [Machine.multiStep_one]
  obtain ⟨q', b, l⟩ := m
  cases d <;> cases l <;>
    simp [DC.view, Machine.step, he, Move.command, Tape.write, Tape.move]

/- ### One block -/

abbrev app (u : List Symbol) (X : HT) : HT := ListBlank.append u X

inductive Out
  | stop (q : Fin 5) (x : Symbol) (s : ℕ)
  | go (t : Bool) (q : Fin 5) (u : List Symbol) (s : ℕ)
  | bad

/-- Entry `d - 1` as a move; `0` is a missing entry. -/
def mvOf (d : ℕ) : Option (Move 5) :=
  Nat.rec none (fun e _ => some ⟨Fin.ofNat 5 (Nat.div e 4), Fin.ofNat 2 (Nat.div e 2), Nat.beq (Nat.mod e 2) 0⟩) d

/-- Table from its code: base 21, digit `2 q + a` is 0 (missing) or 1 + 4 next + 2 write + (1 = right). -/
def look (T : ℕ) (q : Fin 5) (x : Symbol) : Option (Move 5) :=
  mvOf (Nat.mod (Nat.div T (Nat.pow 21 (Nat.add (Nat.mul 2 q.val) x.val))) 21)

/-- `T` is the code of `tb`. -/
def Code (tb : Program 5) (T : ℕ) : Prop := ∀ q x, tb.get (q, x) = look T q x

def same (d l : Bool) : Bool := match d with | true => l | false => !l

theorem same_iff {d l : Bool} : same d l = true ↔ l = d := by cases d <;> cases l <;> simp [same]

/-- The run inside one block: `near` is the visited part (nearest first), `far` begins at the head. -/
def mic (T : ℕ) (d : Bool) : ℕ → Fin 5 → List Symbol → List Symbol → ℕ → Out
  | 0, _, _, _, _ => .bad
  | _ + 1, q, near, [], s => .go true q near s
  | f + 1, q, near, x :: far, s =>
    match look T q x with
    | none => .stop q x s
    | some m =>
      bif same d m.left then mic T d f m.state (m.write :: near) far (Nat.succ s)
      else match near with
        | [] => .go false m.state (m.write :: far) (Nat.succ s)
        | y :: near => mic T d f m.state near (y :: m.write :: far) (Nat.succ s)

/-- What the block run says about the tape. -/
def Good (tb : Program 5) (d : Bool) (q : Fin 5) (near far : List Symbol) (s : ℕ) : Out → Prop
  | .bad => True
  | .stop q' x s' => ∃ n, s' = s + n ∧ ∀ X Y, ∃ c, Go tb n ⟨d, q, app far X, app near Y⟩ c ∧
      c.q = q' ∧ c.a.head = x ∧ tb.get (q', x) = none
  | .go true q' u s' => u.length = near.length + far.length ∧ ∃ n, s' = s + n ∧
      ∀ X Y, Go tb n ⟨d, q, app far X, app near Y⟩ ⟨d, q', X, app u Y⟩
  | .go false q' u s' => u.length = near.length + far.length ∧ ∃ n, s' = s + n ∧
      ∀ X Y, Go tb n ⟨d, q, app far X, app near Y⟩ ⟨!d, q', Y, app u X⟩

theorem Good.step {d : Bool} {q q' : Fin 5} {near far near' far' : List Symbol} {s : ℕ} {r : Out}
    (hl : near'.length + far'.length = near.length + far.length)
    (h1 : ∀ X Y, Go tb 1 ⟨d, q, app far X, app near Y⟩ ⟨d, q', app far' X, app near' Y⟩)
    (h : Good tb d q' near' far' (Nat.succ s) r) : Good tb d q near far s r := by
  rcases r with ⟨p, x, s'⟩ | ⟨t, p, u, s'⟩ | _
  · obtain ⟨n, rfl, hn⟩ := h
    refine ⟨1 + n, by omega, fun X Y => ?_⟩
    obtain ⟨c, hc, hr⟩ := hn X Y
    exact ⟨c, (h1 X Y).trans hc, hr⟩
  · cases t
    · obtain ⟨hu, n, rfl, hn⟩ := h
      exact ⟨hu.trans hl, 1 + n, by omega, fun X Y => (h1 X Y).trans (hn X Y)⟩
    · obtain ⟨hu, n, rfl, hn⟩ := h
      exact ⟨hu.trans hl, 1 + n, by omega, fun X Y => (h1 X Y).trans (hn X Y)⟩
  · trivial

theorem mic_good {T : ℕ} (hT : Code tb T) (d : Bool) : ∀ (f : ℕ) (q : Fin 5) (near far : List Symbol) (s : ℕ),
    Good tb d q near far s (mic T d f q near far s) := by
  intro f
  induction f with
  | zero => intros; trivial
  | succ f ih =>
    intro q near far s
    cases far with
    | nil => exact ⟨by simp, 0, rfl, fun X Y => Go.refl _⟩
    | cons x far =>
      unfold mic
      rw [← hT q x]
      cases hget : tb.get (q, x) with
      | none => exact ⟨0, rfl, fun X Y => ⟨_, Go.refl _, rfl, by simp [app, ListBlank.append], hget⟩⟩
      | some m =>
        have one : ∀ X Y, Go tb 1 ⟨d, q, app (x :: far) X, app near Y⟩ (if m.left = d then ⟨d, m.state, app far X,
            app (m.write :: near) Y⟩ else ⟨!d, m.state, app near Y, app (m.write :: far) X⟩) := by
          intro X Y
          have := go_one (tb := tb) (d := d) (q := q) (a := app (x :: far) X) (o := app near Y) (m := m)
            (by simpa [app, ListBlank.append] using hget)
          simpa [app, ListBlank.append] using this
        dsimp only
        by_cases hd : m.left = d
        · rw [show same d m.left = true from same_iff.mpr hd, cond_true]
          refine Good.step (by simp; omega) (fun X Y => ?_) (ih _ _ _ _)
          simpa only [hd, if_true] using one X Y
        · rw [show same d m.left = false from Bool.eq_false_iff.mpr fun h => hd (same_iff.mp h), cond_false]
          cases near with
          | nil =>
            refine ⟨by simp, 1, rfl, fun X Y => ?_⟩
            have := one X Y
            simp only [hd, if_false] at this
            exact this
          | cons y near =>
            refine Good.step (by simp; omega) (fun X Y => ?_) (ih _ _ _ _)
            have := one X Y
            simp only [hd, if_false] at this
            refine this.of_view rfl ?_
            exact (view_turn d m.state y (app near Y) (app (m.write :: far) X)).symm

/- ### Run-length half tapes -/

def bits : ℕ → ℕ → List Symbol
  | 0, _ => []
  | b + 1, w => ⟨w % 2, Nat.mod_lt _ (by decide)⟩ :: bits b (w / 2)

def enc : List Symbol → ℕ
  | [] => 0
  | x :: u => Nat.add (Nat.mul 2 (enc u)) x.val

theorem bits_enc : ∀ u : List Symbol, bits u.length (enc u) = u := by
  intro u
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hx := x.isLt
    have h1 : (enc (x :: u)) % 2 = x.val := by simp only [enc, Nat.add_eq, Nat.mul_eq]; omega
    have h2 : (enc (x :: u)) / 2 = enc u := by simp only [enc, Nat.add_eq, Nat.mul_eq]; omega
    simp only [List.length_cons, bits, h2, ih]
    congr 1
    exact Fin.ext h1

/-- `n` copies of `u` in front of `X`. -/
def rep (u : List Symbol) : ℕ → HT → HT
  | 0, X => X
  | n + 1, X => app u (rep u n X)

theorem rep_add (u : List Symbol) (n m : ℕ) (X : HT) : rep u (n + m) X = rep u n (rep u m X) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [show n + 1 + m = (n + m) + 1 by omega, rep, ih, rep]

theorem rep_blank (b n : ℕ) : rep (bits b 0) n (ListBlank.mk []) = ListBlank.mk [] := by
  have h1 : ∀ b, app (bits b 0) (ListBlank.mk []) = ListBlank.mk ([] : List Symbol) := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      simp only [bits, app, ListBlank.append] at ih ⊢
      rw [show (0 : ℕ) / 2 = 0 from rfl, ih]
      exact ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))
  induction n with
  | zero => rfl
  | succ n ih => rw [rep, ih, h1]

/-- A half tape: runs of `c + z v` equal blocks `w`; the end is blank or unknown. -/
inductive Run
  | blank
  | rest
  | cons (w c v : ℕ) (t : Run)

def Run.dec (b : ℕ) (z : ℕ → ℕ) (e : HT) : Run → HT
  | .blank => ListBlank.mk []
  | .rest => e
  | .cons w c v t => rep (bits b w) (c + z v) (t.dec b z e)

def push (w c v : ℕ) : Run → Run
  | .blank => bif Nat.beq w 0 then .blank else .cons w c v .blank
  | .rest => .cons w c v .rest
  | .cons w' c' v' t => bif Nat.beq w w' then
      (bif Nat.beq v 0 then .cons w (Nat.add c c') v' t
       else bif Nat.beq v' 0 then .cons w (Nat.add c c') v t else .cons w c v (.cons w' c' v' t))
    else .cons w c v (.cons w' c' v' t)

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by simp

theorem dec_push (b : ℕ) (z : ℕ → ℕ) (hz : z 0 = 0) (e : HT) (w c v : ℕ) (t : Run) :
    (push w c v t).dec b z e = rep (bits b w) (c + z v) (t.dec b z e) := by
  cases t with
  | blank =>
    cases h : Nat.beq w 0
    · simp only [push, h, cond_false]
      rfl
    · simp only [push, h, cond_true]
      obtain rfl := beq_iff.mp h
      exact (rep_blank b _).symm
  | rest => rfl
  | cons w' c' v' t =>
    cases h : Nat.beq w w'
    · simp only [push, h, cond_false]
      rfl
    · obtain rfl := beq_iff.mp h
      cases h1 : Nat.beq v 0
      · cases h2 : Nat.beq v' 0
        · simp only [push, h, h1, h2, cond_true, cond_false]
          rfl
        · obtain rfl := beq_iff.mp h2
          simp only [push, h, h1, h2, cond_true, cond_false, Run.dec, Nat.add_eq, hz, ← rep_add]
          congr 1
          omega
      · obtain rfl := beq_iff.mp h1
        simp only [push, h, h1, cond_true, Run.dec, Nat.add_eq, hz, ← rep_add]
        congr 1
        omega

end BB5.Late

/-! The accelerated run: macro steps, sweeps, verified shift rules, and the theorem for late halters. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/-! Evaluation helpers for the kernel: each equals plain application. -/

def frc {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

theorem frc_eq {α : Type} (x : ℕ) (f : ℕ → α) : frc x f = f x := by cases x <;> rfl

def frb {α : Type} (d : Bool) (f : Bool → α) : α := match d with | true => f true | false => f false

theorem frb_eq {α : Type} (d : Bool) (f : Bool → α) : frb d f = f d := by cases d <;> rfl

def frq {α : Type} (q : Fin 5) (f : Fin 5 → α) : α := frc q.val fun n => f (Fin.ofNat 5 n)

theorem frq_eq {α : Type} (q : Fin 5) (f : Fin 5 → α) : frq q f = f q := by
  rw [frq, frc_eq]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt q.isLt)

/-- Evaluate the first run. -/
def frr {α : Type} (A : Run) (f : Run → α) : α :=
  match A with
  | .blank => f .blank
  | .rest => f .rest
  | .cons w c v t => frc w fun w => frc c fun c => f (.cons w c v t)

theorem frr_eq {α : Type} (A : Run) (f : Run → α) : frr A f = f A := by
  cases A <;> simp only [frr, frc_eq]

/-- Evaluate all runs. -/
def deep {α : Type} : Run → (Run → α) → α
  | .blank, f => f .blank
  | .rest, f => f .rest
  | .cons w c v t, f => frc w fun w => frc c fun c => deep t fun t => f (.cons w c v t)

theorem deep_eq {α : Type} (A : Run) (f : Run → α) : deep A f = f A := by
  induction A generalizing f with
  | blank => rfl
  | rest => rfl
  | cons w c v t ih => simp only [deep, frc_eq, ih]

/-! Macro steps -/

abbrev Log := List (ℕ × ℕ)

inductive Res
  | stop (q : Fin 5) (x : Symbol) (st : ℕ) (log : Log)
  | run (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log)
  | bad

def logSum (z : ℕ → ℕ) : Log → ℕ
  | [] => 0
  | (s, v) :: l => s * z v + logSum z l

def dcOf (b : ℕ) (z : ℕ → ℕ) (E : Bool → HT) (d : Bool) (q : Fin 5) (A O : Run) : DC :=
  ⟨d, q, A.dec b z (E d), O.dec b z (E !d)⟩

def Res.Ok (tb : Program 5) (b : ℕ) (z : ℕ → ℕ) (E : Bool → HT) (c : DC) (st : ℕ) (log : Log) : Res → Prop
  | .bad => True
  | .stop q x st' log' => ∃ n c', st' + logSum z log' = st + logSum z log + n ∧ Go tb n c c' ∧ c'.q = q ∧
      c'.a.head = x ∧ tb.get (q, x) = none
  | .run d q A O st' log' => ∃ n, st' + logSum z log' = st + logSum z log + n ∧ Go tb n c (dcOf b z E d q A O)

def pop (w c v : ℕ) (t : Run) : Run :=
  bif Nat.beq c 1 && Nat.beq v 0 then t else .cons w (Nat.pred c) v t

def mstep (T b F : ℕ) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log) : Res :=
  match A with
  | .rest => .bad
  | .blank =>
    match mic T d F q [] (bits b 0) 0 with
    | .bad => .bad
    | .stop q x s => .stop q x (Nat.add st s) log
    | .go true q' u s => .run d q' .blank (push (enc u) 1 0 O) (Nat.add st s) log
    | .go false q' u s => .run (!d) q' O (push (enc u) 1 0 .blank) (Nat.add st s) log
  | .cons w c v t =>
    match mic T d F q [] (bits b w) 0 with
    | .bad => .bad
    | .stop q x s => bif Nat.beq c 0 then .bad else .stop q x (Nat.add st s) log
    | .go true q' u s =>
      bif Nat.beq q'.val q.val then
        .run d q t (push (enc u) c v O) (Nat.add st (Nat.mul s c)) (bif Nat.beq v 0 then log else (s, v) :: log)
      else bif Nat.beq c 0 then .bad else .run d q' (pop w c v t) (push (enc u) 1 0 O) (Nat.add st s) log
    | .go false q' u s =>
      bif Nat.beq c 0 then .bad else .run (!d) q' O (push (enc u) 1 0 (pop w c v t)) (Nat.add st s) log

section Sound

variable {tb : Program 5} {T : ℕ}

theorem bits_length : ∀ b w, (bits b w).length = b := by
  intro b
  induction b with
  | zero => intro; rfl
  | succ b ih => intro w; simp [bits, ih]

theorem app_nil (X : HT) : app [] X = X := rfl

theorem dec_pop {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) {e : HT} {w c v : ℕ} {t : Run} (hc : c ≠ 0) :
    (Run.cons w c v t).dec b z e = app (bits b w) ((pop w c v t).dec b z e) := by
  unfold pop
  cases h : (Nat.beq c 1 && Nat.beq v 0)
  · rw [cond_false]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
    simp only [Run.dec, Nat.pred_succ]
    rw [show c.succ + z v = (c + z v) + 1 by omega, rep]
  · rw [cond_true]
    rw [Bool.and_eq_true] at h
    obtain rfl := beq_iff.mp h.1
    obtain rfl := beq_iff.mp h.2
    simp only [Run.dec, hz, rep]

theorem rep_one (u : List Symbol) (X : HT) : rep u 1 X = app u X := rfl

/-- a sweep -/
theorem go_sweep {d : Bool} {q : Fin 5} {w u : List Symbol} {s : ℕ}
    (h : ∀ X Y, Go tb s ⟨d, q, app w X, Y⟩ ⟨d, q, X, app u Y⟩) : ∀ (n : ℕ) (X Y : HT),
    Go tb (s * n) ⟨d, q, rep w n X, Y⟩ ⟨d, q, X, rep u n Y⟩ := by
  intro n
  induction n with
  | zero => intro X Y; exact Go.refl _
  | succ n ih =>
    intro X Y
    have h1 := (h (rep w n X) Y).trans (ih X (app u Y))
    rw [show s * (n + 1) = s + s * n by ring]
    refine h1.of_view rfl ?_
    rw [show rep u (n + 1) Y = rep u n (app u Y) by rw [rep_add, rep_one]]

theorem mic_go (hT : Code tb T) {d : Bool} {F : ℕ} {q q' : Fin 5} {b w : ℕ} {t : Bool} {u : List Symbol} {s : ℕ}
    (h : mic T d F q [] (bits b w) 0 = .go t q' u s) : bits b (enc u) = u ∧
    ∀ X Y, Go tb s ⟨d, q, app (bits b w) X, Y⟩ (if t then ⟨d, q', X, app u Y⟩ else ⟨!d, q', Y, app u X⟩) := by
  have hg := mic_good hT d F q [] (bits b w) 0
  rw [h] at hg
  have hb : u.length = b → bits b (enc u) = u := fun e => by subst e; exact bits_enc u
  cases t
  · obtain ⟨hl, n, rfl, hn⟩ := hg
    rw [bits_length, List.length_nil, Nat.zero_add] at hl
    exact ⟨hb hl, fun X Y => by simpa [app_nil] using hn X Y⟩
  · obtain ⟨hl, n, rfl, hn⟩ := hg
    rw [bits_length, List.length_nil, Nat.zero_add] at hl
    exact ⟨hb hl, fun X Y => by simpa [app_nil] using hn X Y⟩

theorem mic_stop (hT : Code tb T) {d : Bool} {F : ℕ} {q q' : Fin 5} {b w : ℕ} {x : Symbol} {s : ℕ}
    (h : mic T d F q [] (bits b w) 0 = .stop q' x s) :
    ∀ X Y, ∃ c, Go tb s ⟨d, q, app (bits b w) X, Y⟩ c ∧ c.q = q' ∧ c.a.head = x ∧ tb.get (q', x) = none := by
  have hg := mic_good hT d F q [] (bits b w) 0
  rw [h] at hg
  obtain ⟨n, rfl, hn⟩ := hg
  exact fun X Y => by simpa [app_nil] using hn X Y

theorem mstep_ok (hT : Code tb T) {b F : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ)
    (log : Log) : (mstep T b F d q A O st log).Ok tb b z E (dcOf b z E d q A O) st log := by
  cases A with
  | rest => trivial
  | blank =>
    have hbl : (Run.blank).dec b z (E d) = app (bits b 0) ((Run.blank).dec b z (E d)) := (rep_blank b 1).symm
    unfold mstep
    dsimp only
    cases h : mic T d F q [] (bits b 0) 0 with
    | bad => trivial
    | stop q' x s =>
      obtain ⟨c, hc, hr⟩ := mic_stop hT h ((Run.blank).dec b z (E d)) (O.dec b z (E !d))
      refine ⟨s, c, by simp only [Nat.add_eq]; omega, ?_, hr⟩
      rw [dcOf, hbl]
      exact hc
    | go t q' u s =>
      obtain ⟨hu, hg⟩ := mic_go hT h
      have hg := hg ((Run.blank).dec b z (E d)) (O.dec b z (E !d))
      rw [← hbl] at hg
      cases t
      · refine ⟨s, by simp only [Nat.add_eq]; omega, hg.of_view rfl ?_⟩
        simp only [dcOf, dec_push b z hz, hu, hz, Nat.add_zero, rep_one, Bool.not_not, Bool.false_eq_true, if_false]
      · refine ⟨s, by simp only [Nat.add_eq]; omega, hg.of_view rfl ?_⟩
        simp only [dcOf, dec_push b z hz, hu, hz, Nat.add_zero, rep_one, if_true]
  | cons w c v t =>
    unfold mstep
    dsimp only
    cases h : mic T d F q [] (bits b w) 0 with
    | bad => trivial
    | stop q' x s =>
      dsimp only
      cases h0 : Nat.beq c 0
      · have hc0 : c ≠ 0 := fun e => by simp [beq_iff.mpr e] at h0
        rw [cond_false]
        obtain ⟨c', hc, hr⟩ := mic_stop hT h ((pop w c v t).dec b z (E d)) (O.dec b z (E !d))
        refine ⟨s, c', by simp only [Nat.add_eq]; omega, ?_, hr⟩
        rw [dcOf, dec_pop hz hc0]
        exact hc
      · trivial
    | go p q' u s =>
      obtain ⟨hu, hg⟩ := mic_go hT h
      cases p
      · dsimp only
        cases h0 : Nat.beq c 0
        · have hc0 : c ≠ 0 := fun e => by simp [beq_iff.mpr e] at h0
          rw [cond_false]
          have hg := hg ((pop w c v t).dec b z (E d)) (O.dec b z (E !d))
          rw [← dec_pop hz hc0] at hg
          refine ⟨s, by simp only [Nat.add_eq]; omega, hg.of_view rfl ?_⟩
          simp only [dcOf, dec_push b z hz, hu, hz, Nat.add_zero, rep_one, Bool.not_not, Bool.false_eq_true, if_false]
        · trivial
      · dsimp only
        cases hq : Nat.beq q'.val q.val
        · rw [cond_false]
          cases h0 : Nat.beq c 0
          · have hc0 : c ≠ 0 := fun e => by simp [beq_iff.mpr e] at h0
            rw [cond_false]
            have hg := hg ((pop w c v t).dec b z (E d)) (O.dec b z (E !d))
            rw [← dec_pop hz hc0] at hg
            refine ⟨s, by simp only [Nat.add_eq]; omega, hg.of_view rfl ?_⟩
            simp only [dcOf, dec_push b z hz, hu, hz, Nat.add_zero, rep_one, if_true]
          · trivial
        · rw [cond_true]
          obtain rfl : q' = q := Fin.ext (beq_iff.mp hq)
          have hs := go_sweep (fun X Y => by simpa only [if_true] using hg X Y) (c + z v) (t.dec b z (E d))
            (O.dec b z (E !d))
          refine ⟨s * (c + z v), ?_, hs.of_view rfl ?_⟩
          · cases hv : Nat.beq v 0
            · simp only [cond_false, logSum, Nat.add_eq, Nat.mul_eq]
              ring
            · obtain rfl := beq_iff.mp hv
              simp only [cond_true, Nat.add_eq, Nat.mul_eq, hz]
              ring
          · simp only [dcOf, dec_push b z hz, hu]

/-- Drop empty runs, merge equal neighbours. -/
def norm : Run → Run
  | .blank => .blank
  | .rest => .rest
  | .cons w c v t => bif Nat.beq c 0 && Nat.beq v 0 then norm t else push w c v (norm t)

theorem dec_norm {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) {e : HT} (A : Run) : (norm A).dec b z e = A.dec b z e := by
  induction A with
  | blank => rfl
  | rest => rfl
  | cons w c v t ih =>
    unfold norm
    cases h : (Nat.beq c 0 && Nat.beq v 0)
    · rw [cond_false, dec_push b z hz, ih]; rfl
    · rw [cond_true, ih]
      rw [Bool.and_eq_true] at h
      obtain rfl := beq_iff.mp h.1
      obtain rfl := beq_iff.mp h.2
      simp only [Run.dec, hz, rep]

/-! Shift rules -/

def getN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n + 1 => getN l n

/-- `(d, q, A, O)` with counts `p v + z v` turns into the same shape with counts `r v + z v`, for all `z`;
runs without a variable (`v = 0`) keep their count. -/
structure Rule where
  d : Bool
  q : Fin 5
  A : Run
  O : Run
  p : List ℕ
  r : List ℕ
  st : ℕ
  log : Log
  fuel : ℕ

def Run.sub (f : ℕ → ℕ) : Run → Run
  | .blank => .blank
  | .rest => .rest
  | .cons w c v t => .cons w (bif Nat.beq v 0 then c else f v) v (t.sub f)

def Run.conc (f : ℕ → ℕ) : Run → Run
  | .blank => .blank
  | .rest => .rest
  | .cons w c v t => .cons w (bif Nat.beq v 0 then c else f v) 0 (t.conc f)

def Run.plug : Run → Run → Run
  | .blank, _ => .blank
  | .rest, X => X
  | .cons w c v t, X => .cons w c v (t.plug X)

def Run.eqb : Run → Run → Bool
  | .blank, .blank => true
  | .rest, .rest => true
  | .cons w c v t, .cons w' c' v' t' => Nat.beq w w' && Nat.beq c c' && Nat.beq v v' && t.eqb t'
  | _, _ => false

def Log.eqb : Log → Log → Bool
  | [], [] => true
  | (s, v) :: l, (s', v') :: l' => Nat.beq s s' && Nat.beq v v' && Log.eqb l l'
  | _, _ => false

theorem Run.eqb_eq : ∀ {A B : Run}, A.eqb B = true → A = B := by
  intro A
  induction A with
  | blank => intro B h; cases B <;> simp_all [Run.eqb]
  | rest => intro B h; cases B <;> simp_all [Run.eqb]
  | cons w c v t ih =>
    intro B h
    cases B with
    | blank => simp [Run.eqb] at h
    | rest => simp [Run.eqb] at h
    | cons w' c' v' t' =>
      simp only [Run.eqb, Bool.and_eq_true, beq_iff] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      rw [ih h]

theorem Log.eqb_eq : ∀ {A B : Log}, Log.eqb A B = true → A = B := by
  intro A
  induction A with
  | nil => intro B h; cases B <;> simp_all [Log.eqb]
  | cons x t ih =>
    intro B h
    cases B with
    | nil => simp [Log.eqb] at h
    | cons y t' =>
      simp only [Log.eqb, Bool.and_eq_true, beq_iff] at h
      obtain ⟨⟨h1, h2⟩, h⟩ := h
      rw [ih h, show x = y from Prod.ext h1 h2]

/-- Remainder of `N` after the shape `S` with counts `g`. -/
def mat (g : ℕ → ℕ) : Run → Run → Option Run
  | .blank, .blank => some .blank
  | .rest, N => some N
  | .cons w c v t, .cons w' c' v' t' =>
    bif Nat.beq w w' && Nat.beq v' 0 && Nat.beq c' (bif Nat.beq v 0 then c else g v) then mat g t t' else none
  | _, _ => none

theorem mat_dec {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) {g : ℕ → ℕ} {e : HT} : ∀ {S N X : Run}, mat g S N = some X →
    N.dec b z e = (S.conc g).dec b z (X.dec b z e) := by
  intro S
  induction S with
  | blank =>
    intro N X h
    cases N with
    | blank => rfl
    | rest => simp [mat] at h
    | cons w' c' v' t' => simp [mat] at h
  | rest =>
    intro N X h
    have : N = X := by cases N <;> simpa [mat] using h
    rw [this]; rfl
  | cons w c v t ih =>
    intro N X h
    cases N with
    | blank => simp [mat] at h
    | rest => simp [mat] at h
    | cons w' c' v' t' =>
      unfold mat at h
      cases hc : (Nat.beq w w' && Nat.beq v' 0 && Nat.beq c' (bif Nat.beq v 0 then c else g v))
      · rw [hc] at h; cases h
      · rw [hc, cond_true] at h
        simp only [Bool.and_eq_true, beq_iff] at hc
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
        simp only [Run.dec, Run.conc, ih h, hz]

theorem plug_dec {b : ℕ} {z : ℕ → ℕ} {e : HT} {X S : Run} :
    (Run.plug S X).dec b z e = S.dec b z (X.dec b z e) := by
  induction S with
  | blank => rfl
  | rest => rfl
  | cons w c v t ih => simp only [Run.plug, Run.dec, ih]

theorem sub_conc {b : ℕ} {z z' f g : ℕ → ℕ} (hz : z 0 = 0) (hz' : z' 0 = 0) (h : ∀ v, f v + z v = g v) {e : HT}
    {S : Run} : (S.sub f).dec b z e = (S.conc g).dec b z' e := by
  induction S with
  | blank => rfl
  | rest => rfl
  | cons w c v t ih =>
    simp only [Run.sub, Run.conc, Run.dec, ih, hz']
    congr 1
    cases hv : Nat.beq v 0
    · simp only [cond_false]
      have := h v
      omega
    · obtain rfl := beq_iff.mp hv
      simp only [cond_true, hz]

def Rule.Valid (tb : Program 5) (b : ℕ) (R : Rule) : Prop :=
  getN R.p 0 = 0 ∧ getN R.r 0 = 0 ∧ ∀ z : ℕ → ℕ, z 0 = 0 → ∀ E : Bool → HT, Go tb (R.st + logSum z R.log)
    (dcOf b z E R.d R.q (R.A.sub (getN R.p)) (R.O.sub (getN R.p)))
    (dcOf b z E R.d R.q (R.A.sub (getN R.r)) (R.O.sub (getN R.r)))

def tri (k : ℕ) : ℕ := k * (k - 1) / 2

theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + k := by
  unfold tri
  cases k with
  | zero => rfl
  | succ k =>
    rw [show (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) by
      simp only [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ (by decide)]

theorem tri_le (k : ℕ) : tri k ≤ k * (k - 1) := Nat.div_le_self _ _

/-- Total of `g v - p v` over `k` rounds. -/
def tot (k p r g : ℕ) : ℕ :=
  bif Nat.ble p r then Nat.add (Nat.mul k (Nat.sub g p)) (Nat.mul (tri k) (Nat.sub r p))
  else Nat.sub (Nat.mul k (Nat.sub g p)) (Nat.mul (tri k) (Nat.sub p r))

theorem tot_succ {k p r g : ℕ} (h1 : p ≤ g) (h2 : (k + 1) * p ≤ g + k * r) :
    tot (k + 1) p r g = (g - p) + tot k p r (r + g - p) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h1
  unfold tot
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, tri_succ]
  rcases Nat.le_total p r with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have : Nat.ble p (p + e) = true := Nat.ble_eq.mpr h
    rw [this, cond_true, cond_true, show p + y - p = y by omega, show p + e - p = e by omega,
      show p + e + (p + y) - p - p = e + y by omega]
    ring
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases Nat.eq_zero_or_pos e with rfl | he
    · have : Nat.ble (r + 0) r = true := Nat.ble_eq.mpr (by omega)
      rw [this, cond_true, cond_true]
      simp only [Nat.add_zero, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel_left]
      ring
    · have : Nat.ble (r + e) r = false := by
        rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
      rw [this, cond_false, cond_false, show r + e + y - (r + e) = y by omega, show r + e - r = e by omega,
        show r + (r + e + y) - (r + e) - (r + e) = y - e by omega]
      have hy : k * e ≤ y := by nlinarith
      cases k with
      | zero => simp [tri]
      | succ k =>
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hy
        have ht := tri_le (k + 1)
        simp only [Nat.add_sub_cancel] at ht
        have hx : (k + 1) * e + x - e = k * e + x := by
          rw [show (k + 1) * e + x = k * e + x + e by ring]; omega
        rw [hx]
        have h3 : tri (k + 1) * e ≤ (k + 1) * (k * e + x) := by nlinarith [Nat.mul_le_mul_right e ht]
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h3
        rw [hu, Nat.add_sub_cancel_left]
        rw [show (k + 1 + 1) * ((k + 1) * e + x) = (tri (k + 1) + (k + 1)) * e + ((k + 1) * e + x + u) by
          have : (k + 1 + 1) * ((k + 1) * e + x) = (k + 1) * (k * e + x) + (k + 1) * e + ((k + 1) * e + x) := by ring
          rw [this, hu]; ring]
        rw [Nat.add_sub_cancel_left]

theorem logSum_add (f g h : ℕ → ℕ) (e : ∀ v, h v = f v + g v) (l : Log) :
    logSum h l = logSum f l + logSum g l := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨s, v⟩ := x; simp only [logSum, ih, e]; ring

theorem logSum_zero (f : ℕ → ℕ) (e : ∀ v, f v = 0) (l : Log) : logSum f l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨s, v⟩ := x; simp [logSum, ih, e]

theorem Rule.iter {b : ℕ} {R : Rule} (hR : R.Valid tb b) (z : ℕ → ℕ) (hz : z 0 = 0) (E : Bool → HT) :
    ∀ (k : ℕ) (g : ℕ → ℕ), g 0 = 0 →
    (∀ v, k = 0 ∨ getN R.p v ≤ g v ∧ k * getN R.p v ≤ g v + (k - 1) * getN R.r v) →
    Go tb (k * R.st + logSum (fun v => tot k (getN R.p v) (getN R.r v) (g v)) R.log)
      (dcOf b z E R.d R.q (R.A.conc g) (R.O.conc g))
      (dcOf b z E R.d R.q (R.A.conc fun v => g v + k * getN R.r v - k * getN R.p v)
        (R.O.conc fun v => g v + k * getN R.r v - k * getN R.p v)) := by
  obtain ⟨hp0, hr0, hR⟩ := hR
  intro k
  induction k with
  | zero =>
    intro g _ _
    rw [logSum_zero _ (fun v => by simp [tot, tri]), Nat.zero_mul]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    exact Go.refl _
  | succ k ih =>
    intro g hg h
    have h' : ∀ v, getN R.p v ≤ g v ∧ (k + 1) * getN R.p v ≤ g v + k * getN R.r v := fun v => by
      rcases h v with h | h
      · omega
      · exact h
    let y : ℕ → ℕ := fun v => g v - getN R.p v
    have hy : y 0 = 0 := by simp [y, hg]
    have one := hR y hy E
    unfold dcOf at one
    rw [sub_conc (z' := z) (g := g) hy hz (fun v => by have := (h' v).1; simp only [y]; omega),
      sub_conc (z' := z) (g := g) hy hz (fun v => by have := (h' v).1; simp only [y]; omega),
      sub_conc (z' := z) (g := fun v => getN R.r v + g v - getN R.p v) hy hz
        (fun v => by have := (h' v).1; simp only [y]; omega),
      sub_conc (z' := z) (g := fun v => getN R.r v + g v - getN R.p v) hy hz
        (fun v => by have := (h' v).1; simp only [y]; omega)] at one
    have more := ih (fun v => getN R.r v + g v - getN R.p v) (by simp [hg, hp0, hr0]) (fun v => by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exact Or.inl hk
      · right
        obtain ⟨h1, h2⟩ := h' v
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        generalize getN R.p v = p at *
        generalize getN R.r v = r at *
        generalize g v = c at *
        simp only [Nat.add_sub_cancel]
        have e1 : (j + 1 + 1) * p = j * p + p + p := by ring
        have e2 : (j + 1) * r = j * r + r := by ring
        have e3 : (j + 1) * p = j * p + p := by ring
        rw [e1, e2] at h2
        rw [e3]
        refine ⟨?_, by omega⟩
        rcases Nat.le_total p r with h | h
        · omega
        · have := Nat.mul_le_mul_left j h
          omega)
    have all := Go.trans one more
    have e : R.st + logSum y R.log + (k * R.st + logSum (fun v => tot k (getN R.p v) (getN R.r v)
        (getN R.r v + g v - getN R.p v)) R.log) =
        (k + 1) * R.st + logSum (fun v => tot (k + 1) (getN R.p v) (getN R.r v) (g v)) R.log := by
      rw [logSum_add y (fun v => tot k (getN R.p v) (getN R.r v) (getN R.r v + g v - getN R.p v))
        (fun v => tot (k + 1) (getN R.p v) (getN R.r v) (g v)) (fun v => tot_succ (h' v).1 (h' v).2)]
      ring
    rw [e] at all
    refine all.of_view rfl ?_
    have ef : (fun v => g v + (k + 1) * getN R.r v - (k + 1) * getN R.p v) =
        fun v => getN R.r v + g v - getN R.p v + k * getN R.r v - k * getN R.p v := by
      funext v
      obtain ⟨h1, h2⟩ := h' v
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
    rw [ef]

end Sound

end BB5.Late

/-! The loop with rules, the certificate check, and what it says about a table with one missing entry. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/-- Counts of the variable runs of the shape `S` in `N`, followed by `tl`; empty if the words differ. -/
def gath : Run → Run → List ℕ → List ℕ
  | .cons w _ v t, .cons w' c' _ t', tl =>
    bif Nat.beq w w' then (bif Nat.beq v 0 then gath t t' tl else c' :: gath t t' tl) else []
  | _, _, tl => tl

/-- How often the rule fits; `K` is the value so far. -/
def kOf : List ℕ → List ℕ → List ℕ → ℕ → ℕ
  | p :: ps, r :: rs, g :: gs, K => kOf ps rs gs (bif Nat.ble p r then K else
      bif Nat.ble p g then Nat.min K (Nat.succ (Nat.div (Nat.sub g p) (Nat.sub p r))) else 0)
  | _, _, _, K => K

def fit (k : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | p :: ps, r :: rs, g :: gs => Nat.ble p g && Nat.ble (Nat.mul k p) (Nat.add g (Nat.mul (Nat.pred k) r)) && fit k ps rs gs
  | _, _, _ => false

def nxt (k : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | p :: ps, r :: rs, g :: gs => Nat.sub (Nat.add g (Nat.mul k r)) (Nat.mul k p) :: nxt k ps rs gs
  | _, _, _ => []

def totN (k : ℕ) (p r g : List ℕ) (log : Log) : ℕ :=
  logSum (fun v => tot k (getN p v) (getN r v) (getN g v)) log

def big : ℕ := 10 ^ 60

/-- Use the rule `R` as often as it fits. -/
def use (R : Rule) (A O : Run) (st : ℕ) (log : Log) (gs : List ℕ) (k : ℕ) : Option Res :=
  bif Nat.ble 1 k && Nat.ble (Nat.succ k) big && fit k R.p R.r gs then
    match mat (getN gs) R.A A, mat (getN gs) R.O O with
    | some X, some Y =>
      deep (norm ((R.A.conc (getN (nxt k R.p R.r gs))).plug X)) fun A' =>
      deep (norm ((R.O.conc (getN (nxt k R.p R.r gs))).plug Y)) fun O' =>
      some (.run R.d R.q A' O' (Nat.add st (Nat.add (Nat.mul k R.st) (totN k R.p R.r gs R.log))) log)
    | _, _ => none
  else none

/-- quick test on the first words -/
def topw : Run → Run → Bool
  | .cons w _ _ _, .cons w' _ _ _ => Nat.beq w w'
  | .blank, .blank => true
  | .rest, _ => true
  | _, _ => false

def tryR (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log) : List Rule → Option Res
  | [] => none
  | R :: Rs =>
    bif Nat.beq R.q.val q.val && (R.d == d) && (topw R.A A && topw R.O O) then
      match use R A O st log (0 :: gath R.A A (gath R.O O [])) (kOf R.p R.r (0 :: gath R.A A (gath R.O O [])) big) with
      | some r => some r
      | none => tryR d q A O st log Rs
    else tryR d q A O st log Rs

/-- One round: a rule if one fits, else a macro step. -/
def round (T b F : ℕ) (Rs : List Rule) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log) : Res :=
  match tryR d q A O st log Rs with
  | some r => r
  | none => mstep T b F d q A O st log

def loop (T b F : ℕ) (Rs : List Rule) (f : ℕ) : Bool → Fin 5 → Run → Run → ℕ → Log → Res :=
  Nat.rec (fun d q A O st log => .run d q A O st log)
    (fun _ ih d q A O st log =>
      match round T b F Rs d q A O st log with
      | .run d q A O st log => frb d fun d => frq q fun q => frr A fun A => frr O fun O => frc st fun st => ih d q A O st log
      | .stop q x st log => .stop q x st log
      | .bad => .bad) f

theorem loop_succ (T b F : ℕ) (Rs : List Rule) (f : ℕ) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ)
    (log : Log) : loop T b F Rs (f + 1) d q A O st log = match round T b F Rs d q A O st log with
      | .run d q A O st log => loop T b F Rs f d q A O st log
      | .stop q x st log => .stop q x st log
      | .bad => .bad := by
  change (match round T b F Rs d q A O st log with
      | .run d q A O st log => frb d fun d => frq q fun q => frr A fun A => frr O fun O => frc st fun st =>
          loop T b F Rs f d q A O st log
      | .stop q x st log => .stop q x st log
      | .bad => .bad) = _
  simp only [frb_eq, frq_eq, frr_eq, frc_eq]

def Rule.chk (T b F : ℕ) (Rs : List Rule) (R : Rule) : Bool :=
  Nat.beq (getN R.p 0) 0 && Nat.beq (getN R.r 0) 0 &&
  match loop T b F Rs R.fuel R.d R.q (R.A.sub (getN R.p)) (R.O.sub (getN R.p)) 0 [] with
  | .run d q A O st log => d == R.d && Nat.beq q.val R.q.val && A.eqb (R.A.sub (getN R.r)) &&
      O.eqb (R.O.sub (getN R.r)) && Nat.beq st R.st && Log.eqb log R.log
  | _ => false

def chkAll (T b F : ℕ) : List Rule → Bool
  | [] => true
  | R :: Rs => chkAll T b F Rs && R.chk T b F []

/-- All entries but `k` are present. -/
def fullBut (tb : Program 5) (k : Key 5) : Bool :=
  (List.finRange 5).all fun q => (List.finRange 2).all fun a =>
    (Nat.beq q.val k.1.val && Nat.beq a.val k.2.val) || (tb.get (q, a)).isSome

def codeOk (tb : Program 5) (T : ℕ) : Bool :=
  (List.finRange 5).all fun q => (List.finRange 2).all fun a => decide (tb.get (q, a) = look T q a)

/-- The certificate check for a table that halts late: the run meets the only missing entry after `n` steps. -/
def late (tb : Program 5) (T b F f : ℕ) (Rs : List Rule) (n : ℕ) : Bool :=
  codeOk tb T && chkAll T b F Rs && match loop T b F Rs f false 0 .blank .blank 0 [] with
    | .stop q x st _ => Nat.beq st n && fullBut tb (q, x)
    | _ => false

section Sound

variable {tb : Program 5} {T : ℕ}

theorem codeOk_ok (h : codeOk tb T = true) : Code tb T := fun q x =>
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h q (by simp)) x (by simp))

theorem fit_ok {k : ℕ} : ∀ {p r g : List ℕ}, fit k p r g = true → ∀ v,
    (getN p v ≤ getN g v ∧ k * getN p v ≤ getN g v + (k - 1) * getN r v) ∧
    getN (nxt k p r g) v = getN g v + k * getN r v - k * getN p v := by
  intro p
  induction p with
  | nil =>
    intro r g h v
    cases r <;> cases g <;> simp_all [fit, getN, nxt]
  | cons x p ih =>
    intro r g h v
    cases r with
    | nil => simp [fit] at h
    | cons y r =>
      cases g with
      | nil => simp [fit] at h
      | cons u g =>
        simp only [fit, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.pred_eq_sub_one] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        cases v with
        | zero => exact ⟨⟨h1, h2⟩, rfl⟩
        | succ v => exact ih h3 v

theorem use_ok {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) {R : Rule} (hR : R.Valid tb b) {A O : Run} {st : ℕ}
    {log : Log} {gs : List ℕ} {k : ℕ} {res : Res} (h0 : getN gs 0 = 0) (h : use R A O st log gs k = some res) :
    res.Ok tb b z E (dcOf b z E R.d R.q A O) st log := by
  unfold use at h
  cases hc : (Nat.ble 1 k && Nat.ble (Nat.succ k) big && fit k R.p R.r gs)
  · rw [hc] at h; cases h
  · rw [hc, cond_true] at h
    simp only [Bool.and_eq_true] at hc
    have hf := fit_ok hc.2
    cases hX : mat (getN gs) R.A A with
    | none => rw [hX] at h; cases h
    | some X =>
      cases hY : mat (getN gs) R.O O with
      | none => rw [hX, hY] at h; cases h
      | some Y =>
        rw [hX, hY] at h
        simp only [deep_eq, Option.some.injEq] at h
        subst h
        let E' : Bool → HT := fun d => if d = R.d then X.dec b z (E R.d) else Y.dec b z (E !R.d)
        have it := Rule.iter hR z hz E' k (getN gs) h0 (fun v => Or.inr (hf v).1)
        have hfun : (fun v => getN gs v + k * getN R.r v - k * getN R.p v) = getN (nxt k R.p R.r gs) :=
          funext fun v => (hf v).2.symm
        rw [hfun] at it
        have e1 : E' R.d = X.dec b z (E R.d) := by simp [E']
        have e2 : E' (!R.d) = Y.dec b z (E !R.d) := by simp [E']
        unfold dcOf at it
        rw [e1, e2, ← mat_dec hz hX, ← mat_dec hz hY, ← plug_dec, ← plug_dec] at it
        refine ⟨k * R.st + logSum (fun v => tot k (getN R.p v) (getN R.r v) (getN gs v)) R.log,
          by simp only [Nat.add_eq, Nat.mul_eq, totN]; omega, ?_⟩
        unfold dcOf
        rw [dec_norm hz, dec_norm hz]
        exact it

theorem tryR_ok {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) {d : Bool} {q : Fin 5} {A O : Run} {st : ℕ}
    {log : Log} : ∀ {Rs : List Rule}, (∀ R ∈ Rs, R.Valid tb b) → ∀ {res : Res}, tryR d q A O st log Rs = some res →
    res.Ok tb b z E (dcOf b z E d q A O) st log := by
  intro Rs
  induction Rs with
  | nil => intro _ res h; cases h
  | cons R Rs ih =>
    intro hR res h
    have ih := @ih (fun R' h' => hR R' (List.mem_cons_of_mem _ h')) res
    unfold tryR at h
    cases hc : (Nat.beq R.q.val q.val && (R.d == d) && (topw R.A A && topw R.O O))
    · rw [hc] at h
      exact ih h
    · rw [hc, cond_true] at h
      simp only [Bool.and_eq_true, beq_iff_eq, beq_iff] at hc
      obtain ⟨⟨hq, rfl⟩, _⟩ := hc
      obtain rfl := Fin.ext hq
      split at h
      · rename_i r hu
        obtain rfl := Option.some.inj h
        exact use_ok hz E (hR R (by simp)) rfl hu
      · exact ih h

theorem round_ok (hT : Code tb T) {b F : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) {Rs : List Rule} (hR : ∀ R ∈ Rs, R.Valid tb b)
    (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log) :
    (round T b F Rs d q A O st log).Ok tb b z E (dcOf b z E d q A O) st log := by
  unfold round
  cases h : tryR d q A O st log Rs with
  | none => exact mstep_ok hT hz E d q A O st log
  | some r => exact tryR_ok hz E hR h

theorem loop_ok (hT : Code tb T) {b F : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) {Rs : List Rule} (hR : ∀ R ∈ Rs, R.Valid tb b) :
    ∀ (f : ℕ) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log),
    (loop T b F Rs f d q A O st log).Ok tb b z E (dcOf b z E d q A O) st log := by
  intro f
  induction f with
  | zero => intro d q A O st log; exact ⟨0, rfl, Go.refl _⟩
  | succ f ih =>
    intro d q A O st log
    have h1 := round_ok hT (F := F) hz E hR d q A O st log
    rw [loop_succ]
    cases h : round T b F Rs d q A O st log with
    | bad => trivial
    | stop q x st' log' => rw [h] at h1; exact h1
    | run d' q' A' O' st' log' =>
      rw [h] at h1
      dsimp only
      obtain ⟨n, e, hn⟩ := h1
      have h2 := ih d' q' A' O' st' log'
      cases h3 : loop T b F Rs f d' q' A' O' st' log' with
      | bad => trivial
      | stop q x st'' log'' =>
        rw [h3] at h2
        obtain ⟨m, c, e', hm, hr⟩ := h2
        exact ⟨n + m, c, by omega, hn.trans hm, hr⟩
      | run _ _ _ _ _ _ =>
        rw [h3] at h2
        obtain ⟨m, e', hm⟩ := h2
        exact ⟨n + m, by omega, hn.trans hm⟩

theorem chk_ok (hT : Code tb T) {b F : ℕ} {Rs : List Rule} (hR : ∀ R ∈ Rs, R.Valid tb b) {R : Rule} (h : R.chk T b F Rs = true) :
    R.Valid tb b := by
  unfold Rule.chk at h
  simp only [Bool.and_eq_true, beq_iff] at h
  obtain ⟨⟨hp, hr⟩, h⟩ := h
  refine ⟨hp, hr, fun z hz E => ?_⟩
  have hl := loop_ok hT (F := F) hz E hR R.fuel R.d R.q (R.A.sub (getN R.p)) (R.O.sub (getN R.p)) 0 []
  split at h
  · rename_i d q A O st log hh
    rw [hh] at hl
    simp only [Bool.and_eq_true, beq_iff_eq, beq_iff] at h
    obtain ⟨⟨⟨⟨⟨rfl, hq⟩, hA⟩, hO⟩, hst⟩, hlog⟩ := h
    obtain rfl := Fin.ext hq
    obtain ⟨n, e, hn⟩ := hl
    rw [Run.eqb_eq hA, Run.eqb_eq hO] at hn
    rw [← hst, ← Log.eqb_eq hlog, show st + logSum z log = n by simpa [logSum] using e]
    exact hn
  · cases h

theorem chkAll_ok (hT : Code tb T) {b F : ℕ} : ∀ {Rs : List Rule}, chkAll T b F Rs = true → ∀ R ∈ Rs, R.Valid tb b := by
  intro Rs
  induction Rs with
  | nil => intro _ R h; cases h
  | cons R Rs ih =>
    intro h R' h'
    simp only [chkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact chk_ok hT (fun _ h => by cases h) h.2
    · exact ih h.1 R' h'

theorem full_reg {M : MachineOf 5} (hM : Matches M tb) {k : Key 5} (hf : fullBut tb k = true) {m : Move 5}
    (h : ongoing M k = some m) : RegCert M := by
  refine regCert_of_tab (matches_add hM h) (tabReg_full ?_)
  rw [Finset.card_eq_zero, holes, Finset.filter_eq_empty_iff]
  rintro ⟨q, a⟩ _ hn
  rw [Program.get] at hn
  split at hn
  · cases hn
  · rename_i hk
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hf q (by simp)) a (by simp)
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff, beq_iff] at h1
    rcases h1 with h1 | h1
    · exact hk (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
    · rw [hn] at h1; cases h1

end Sound

/-- half tape with blank end, or with unknown end -/
def rn : List (ℕ × ℕ × ℕ) → Run
  | [] => .blank
  | (w, c, v) :: l => .cons w c v (rn l)

def rr : List (ℕ × ℕ × ℕ) → Run
  | [] => .rest
  | (w, c, v) :: l => .cons w c v (rr l)

end BB5.Late

/-! From the run to the slice hypothesis of the reduction, the last four steps included. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/-- No blank entry of the table writes a blank and goes to the start state. -/
def noBack (tb : Program 5) : Bool := (List.finRange 5).all fun q =>
  match tb.get (q, 0) with
  | none => true
  | some m => !(Nat.beq m.state.val 0 && Nat.beq m.write.val 0)

variable {tb : Program 5} {T : ℕ}

theorem dead (M : MachineOf 5) (c : DC) (h : ongoing M (c.q, c.a.head) = none) (j : ℕ) (q : Fin 5) (T : Tape Symbol) :
    M.multiStep c.view (j + 1) ≠ some ⟨some q, T⟩ := by
  have hv : ∃ T : Tape Symbol, c.view = ⟨some c.q, T⟩ ∧ T.head = c.a.head := by
    unfold DC.view
    split <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨U, hU, hh⟩ := hv
  rw [← hh] at h
  rw [hU, multi_succ_front]
  unfold ongoing at h
  dsimp only at h
  have none_stays : ∀ (j : ℕ) (V : Tape Symbol), M.multiStep ⟨none, V⟩ j ≠ some ⟨some q, T⟩ := by
    intro j V
    cases j with
    | zero => simp
    | succ j => rw [multi_succ_front]; simp [Machine.step]
  cases hc : M c.q U.head with
  | none => simp [Machine.step, hc]
  | some pair =>
    obtain ⟨p, b, d⟩ := pair
    cases p with
    | none => simpa [Machine.step, hc] using none_stays j _
    | some p => cases d <;> simp_all

/-- `late_exact` with the exact moment of the stop. -/
theorem late_dead {b F f n : ℕ} {Rs : List Rule} (h : late tb T b F f Rs n = true) :
    ∃ k : Key 5, tb.get k = none ∧ fullBut tb k = true ∧ ∀ M : MachineOf 5, Matches M tb →
      (ongoing M k = none ∧ ∀ j > n, ∀ q T, M.multiStep (Machine.init []) j ≠ some ⟨some q, T⟩) ∨ RegCert M := by
  unfold late at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hR⟩, h⟩ := h
  have hc := codeOk_ok hc
  have hl := loop_ok hc (F := F) (z := fun _ => 0) rfl (fun _ => ListBlank.mk []) (chkAll_ok hc hR) f false 0 .blank .blank 0 []
  split at h
  · rename_i q x st log hh
    rw [hh] at hl
    rw [Bool.and_eq_true, beq_iff] at h
    obtain ⟨rfl, hf⟩ := h
    obtain ⟨n, c, e, hn, rfl, rfl, hnone⟩ := hl
    have hst : st = n := by
      have : ∀ l : Log, logSum (fun _ => 0) l = 0 := fun l => logSum_zero _ (fun _ => rfl) l
      simpa [this] using e
    subst hst
    refine ⟨_, hnone, hf, fun M hM => ?_⟩
    cases ho : ongoing M (c.q, c.a.head) with
    | none =>
      refine Or.inl ⟨rfl, fun j hj q T => ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
      have hi : Machine.init ([] : List Symbol) = (dcOf b (fun _ => 0) (fun _ => ListBlank.mk []) false 0 .blank .blank).view :=
        (view_start 5).symm.trans rfl
      rw [hi, show st + i + 1 = st + (i + 1) by omega, multi_add, hn M hM, Option.bind_some]
      exact dead M c ho i q T
    | some m => exact Or.inr (full_reg hM hf ho)
  · cases h

/-- The run of the table stops after `n` steps at its only missing entry. -/
def Dead (tb : Program 5) (n : ℕ) : Prop := ∃ k : Key 5, tb.get k = none ∧ fullBut tb k = true ∧ ∀ M : MachineOf 5, Matches M tb →
  (ongoing M k = none ∧ ∀ j > n, ∀ q T, M.multiStep (Machine.init []) j ≠ some ⟨some q, T⟩) ∨ RegCert M

/-- A table whose run stops after `n` steps satisfies the slice hypothesis. The last four steps only matter when
`n ≥ 47176866`, and then no blank entry may lead back to the start state. -/
theorem dead_alive {n : ℕ} (h : Dead tb n)
    (hn : (Nat.ble (n + 1) 47176866 || (Nat.ble n 47176869 && noBack tb)) = true) :
    ∀ M : MachineOf 5, Matches M tb → Alive M → RegCert M := by
  intro M hM ha
  obtain ⟨k, _, hf, hk⟩ := h
  rcases hk M hM with ⟨ho, hd⟩ | h
  swap; · exact h
  exfalso
  rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hn
  rcases ha with ⟨q, T, h1⟩ | ⟨⟨q, T, h1⟩, q', d, h2⟩
  · exact hd _ (by omega) q T h1
  · rcases hn with hn | ⟨hn, hb⟩
    · exact hd _ (by omega) q T h1
    · have h3 := List.all_eq_true.mp (List.all_eq_true.mp hf q' (by simp)) 0 (by simp)
      have h4 := List.all_eq_true.mp hb q' (by simp)
      have hon : ∃ m : Move 5, ongoing M (q', 0) = some m ∧ m.state = 0 ∧ m.write = 0 := by
        cases d
        · exact ⟨⟨0, 0, true⟩, by simp [ongoing, h2], rfl, rfl⟩
        · exact ⟨⟨0, 0, false⟩, by simp [ongoing, h2], rfl, rfl⟩
      obtain ⟨m, hm, hs, hw⟩ := hon
      cases ht : tb.get (q', 0) with
      | none =>
        rw [ht, Bool.or_eq_true, Bool.and_eq_true, beq_iff, beq_iff] at h3
        rcases h3 with h3 | h3
        · have : k = (q', 0) := (Prod.ext (Fin.ext h3.1) (Fin.ext h3.2)).symm
          rw [this, hm] at ho
          cases ho
        · cases h3
      | some m' =>
        rw [hM _ _ ht] at hm
        obtain rfl := Option.some.inj hm
        rw [ht] at h4
        simp [hs, hw] at h4

end BB5.Late

/-! Long runs cut at checkpoints, so that the kernel can free its memory in between. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/-- state at a checkpoint: direction, state, both half tapes, steps so far -/
structure CP where
  d : Bool
  q : Fin 5
  A : Run
  O : Run
  st : ℕ

def cp0 : CP := ⟨false, 0, .blank, .blank, 0⟩

def part (T b F f : ℕ) (Rs : List Rule) (S S' : CP) : Bool :=
  match loop T b F Rs f S.d S.q S.A S.O S.st [] with
  | .run d q A O st log => d == S'.d && Nat.beq q.val S'.q.val && A.eqb S'.A && O.eqb S'.O && Nat.beq st S'.st && Log.eqb log []
  | _ => false

def last (tb : Program 5) (T b F f : ℕ) (Rs : List Rule) (S : CP) (n : ℕ) : Bool :=
  match loop T b F Rs f S.d S.q S.A S.O S.st [] with
  | .stop q x st _ => Nat.beq st n && fullBut tb (q, x)
  | _ => false

/-- the checkpoint is reached after `S.st` steps -/
def At (tb : Program 5) (b : ℕ) (S : CP) : Prop :=
  Go tb S.st (dcOf b (fun _ => 0) (fun _ => ListBlank.mk []) false 0 .blank .blank)
    (dcOf b (fun _ => 0) (fun _ => ListBlank.mk []) S.d S.q S.A S.O)

variable {tb : Program 5} {T : ℕ}

theorem at_start (b : ℕ) : At tb b cp0 := Go.refl _

theorem at_next {b F f : ℕ} {Rs : List Rule} {S S' : CP} (hc : codeOk tb T = true) (hR : chkAll T b F Rs = true)
    (h : At tb b S) (hp : part T b F f Rs S S' = true) : At tb b S' := by
  have hc := codeOk_ok hc
  have hl := loop_ok hc (F := F) (z := fun _ => 0) rfl (fun _ => ListBlank.mk []) (chkAll_ok hc hR) f S.d S.q S.A S.O S.st []
  unfold part at hp
  split at hp
  · rename_i d q A O st log hh
    rw [hh] at hl
    simp only [Bool.and_eq_true, beq_iff_eq, beq_iff] at hp
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp
    obtain ⟨n, e, hn⟩ := hl
    have h6 := Log.eqb_eq h6
    subst h6
    have hS : S'.st = S.st + n := by
      rw [← h5]
      simpa [logSum] using e
    unfold At
    rw [hS, ← h1, ← Run.eqb_eq h3, ← Run.eqb_eq h4, ← Fin.ext h2]
    exact Go.trans h hn
  · cases hp

/-- as `late_dead`, from a checkpoint -/
theorem last_dead {b F f n : ℕ} {Rs : List Rule} {S : CP} (hc : codeOk tb T = true) (hR : chkAll T b F Rs = true)
    (h : At tb b S) (hp : last tb T b F f Rs S n = true) :
    ∃ k : Key 5, tb.get k = none ∧ fullBut tb k = true ∧ ∀ M : MachineOf 5, Matches M tb →
      (ongoing M k = none ∧ ∀ j > n, ∀ q T, M.multiStep (Machine.init []) j ≠ some ⟨some q, T⟩) ∨ RegCert M := by
  have hc := codeOk_ok hc
  have hl := loop_ok hc (F := F) (z := fun _ => 0) rfl (fun _ => ListBlank.mk []) (chkAll_ok hc hR) f S.d S.q S.A S.O S.st []
  unfold last at hp
  split at hp
  · rename_i q x st log hh
    rw [hh] at hl
    rw [Bool.and_eq_true, beq_iff] at hp
    obtain ⟨rfl, hf⟩ := hp
    obtain ⟨m, c, e, hn, rfl, rfl, hnone⟩ := hl
    have hst : st = S.st + m := by
      have : ∀ l : Log, logSum (fun _ => 0) l = 0 := fun l => logSum_zero _ (fun _ => rfl) l
      simpa [this] using e
    subst hst
    have hn := Go.trans h hn
    refine ⟨_, hnone, hf, fun M hM => ?_⟩
    cases ho : ongoing M (c.q, c.a.head) with
    | none =>
      refine Or.inl ⟨rfl, fun j hj q T => ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
      have hi : Machine.init ([] : List Symbol) = (dcOf b (fun _ => 0) (fun _ => ListBlank.mk []) false 0 .blank .blank).view :=
        (view_start 5).symm.trans rfl
      rw [hi, show S.st + m + i + 1 = S.st + m + (i + 1) by omega, multi_add, hn M hM, Option.bind_some]
      exact dead M c ho i q T
    | some m => exact Or.inr (full_reg hM hf ho)
  · cases hp

end BB5.Late

/-! The late halters of a slice: code, block length, rounds, rules, steps. -/

namespace BB5.Final
open Turing Turing.BusyBeaver BeaverBound BB5.Late

abbrev LateP := ℕ × ℕ × ℕ × List Rule × ℕ

/-- One late halter: the accelerated run ends after `n` steps, early enough for the survival hypothesis. -/
def lateK : LateP → Bool
  | (c, b, f, Rs, n) => late (tabC c) c b 1000 f Rs n && (Nat.ble (n + 1) 47176866 || (Nat.ble n 47176869 && noBack (tabC c)))

theorem lateK_ok {p : LateP} (h : lateK p = true) : ∀ P : MachineOf 5, FitsC p.1 P → Alive P → RegCert P := by
  obtain ⟨c, b, f, Rs, n⟩ := p
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact fun P hf ha => dead_alive (late_dead h1) h2 P (matches_tabC hf) ha

/-- Entry `i` of the list, if there is one. -/
def lateI (L : List LateP) (i : ℕ) : Bool := match L.drop i with
  | [] => true
  | p :: _ => lateK p

theorem late_all {L : List LateP} {N : ℕ} (h : ∀ i < N, lateI L i = true) (hn : Nat.ble L.length N = true) :
    ∀ p ∈ L, ∀ P : MachineOf 5, FitsC p.1 P → Alive P → RegCert P := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have h1 := h i (lt_of_lt_of_le hi (Nat.le_of_ble_eq_true hn))
  unfold lateI at h1
  rw [List.drop_eq_getElem_cons hi] at h1
  exact lateK_ok h1

end BB5.Final
/-! Data of this slice. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Periods that are tried in the lane passes with 1,023, 4,095 and 8,191 steps. -/
def dsD : List ℕ := [102, 75, 54, 58, 46, 96, 84, 44, 76, 60, 62, 72, 52, 80, 86, 74, 39, 106, 41, 50, 98, 55, 56, 33, 57, 94, 45, 64, 35, 63, 59, 61, 66, 65, 68, 67, 70, 73, 69, 83, 37, 48, 78, 71, 79, 82, 77, 43, 31, 85, 81, 90, 91, 88, 53, 101, 97, 92, 87, 47, 95, 122, 89, 110, 93, 118, 99, 104, 105, 107, 100, 116, 121, 114, 113, 127, 42, 115, 124, 108]
def dsE : List ℕ := [148, 172, 100, 204, 140, 164, 112, 300, 98, 124, 114, 144, 234, 208, 162, 132, 154, 110, 218, 94, 152, 158, 106, 156, 178, 180, 128, 120, 122, 246, 130, 146, 170, 92, 210, 294, 232, 134, 200, 176, 206, 321, 166, 126, 80, 186, 198, 354, 284, 113, 87, 96, 153, 268, 133, 250, 67, 168, 322, 216, 184, 165, 524, 329, 326, 136, 274, 169, 453, 318, 236, 139, 228, 555, 190, 188, 248, 91, 458, 315]
def dsF : List ℕ := [194, 282, 1518, 411, 238, 228, 264, 320, 254, 292, 324, 216, 274, 125, 148, 318, 334, 129, 344, 257, 293, 801, 675, 513, 180, 290, 484, 170, 172, 390, 924, 65, 276, 410, 283, 209, 345, 234, 266, 226]
/-- The pairs of small automata that are used here. -/
def prU : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37]
/-- Automata for the rare tables: four bits per digit; the first digit is 1, or 2 for the mirror image. -/
def libF : Array ℕ := #[0x13242103210, 0x23242103210, 0x11042103210, 0x24412443210, 0x13242223210, 0x14444143210, 0x21242223210, 0x14410443210, 0x14444103210, 0x13333431210, 0x11224223210, 0x24410443210, 0x10010432010, 0x11242223210, 0x23242223210, 0x13233143210, 0x14310432010, 0x14442343210, 0x14444132210, 0x21042223210, 0x14404443210, 0x14232403210, 0x24444113210, 0x13240103210, 0x20242223210, 0x11333343210, 0x24414143210, 0x13222423210, 0x11333433210, 0x24310432010, 0x12214223210, 0x12240223210, 0x23234103210, 0x14442143210, 0x24444143210, 0x10242223210, 0x24444323210, 0x23333431210, 0x11042223210, 0x22214223210, 0x13333403210, 0x14414143210, 0x14212403210, 0x22233431210, 0x23233143210, 0x13033433210, 0x14414431210, 0x12204223210, 0x22314223210, 0x13333432010, 0x24432443210, 0x12333433210, 0x21010432010, 0x24444103210, 0x13234103210, 0x24414443210, 0x24040223210, 0x13240223210, 0x21033433210, 0x24444431210, 0x24444132210, 0x13232403210, 0x12042223210, 0x12010432010, 0x23232403210, 0x21224223210, 0x14444043210, 0x24404443210, 0x13333143210, 0x11244223210, 0x23240223210, 0x14242103210, 0x11040103210, 0x21133343210, 0x10040103210, 0x13244223210, 0x24412431210, 0x22204223210, 0x14440443210, 0x12314223210, 0x14442103210, 0x24333433210, 0x12333432010, 0x14424143210, 0x21014223210, 0x23333430210, 0x14432143210, 0x22142223210, 0x11214223210, 0x11033433210, 0x14412431210, 0x13233403210, 0x23241223210, 0x12242103210, 0x13133431210, 0x22242103210, 0x12333431210, 0x14430443210, 0x14444303210, 0x13242403210, 0x23240103210, 0x22240223210, 0x13222403210, 0x14412432010, 0x14424432010, 0x14414302210, 0x11244431210, 0x14234223210, 0x1133533433210, 0x24432143210, 0x14444431210, 0x11033432010, 0x11014103210, 0x2125242223210, 0x1325242223210, 0x13333430210, 0x14420343210, 0x2133533433210, 0x2444415443210, 0x1125242223210, 0x1322254223210, 0x1335333431210, 0x21333343210, 0x24242103210, 0x1144444543210, 0x1325042223210, 0x1324444543210, 0x2124454443210, 0x2331533433210, 0x1122254223210, 0x21044103210, 0x14042223210, 0x1331333543210, 0x2044454443210, 0x1221542223210, 0x1444415443210, 0x2324444543210, 0x1331533433210, 0x1523252403210, 0x1224432543210, 0x1444454143210, 0x1444432543210, 0x24042223210, 0x24414343210, 0x1044454443210, 0x1555514143210, 0x1404444543210, 0x1344442543210, 0x1345333143210, 0x2222514223210, 0x1124252403210, 0x1555555403210, 0x1344445143210, 0x2325242223210, 0x2122254223210, 0x1323254223210, 0x1104444543210, 0x2104444543210, 0x1144454443210, 0x2325042223210, 0x1525232403210, 0x12333432210, 0x12024223210, 0x1325333343210, 0x2321533143210, 0x2224454543210, 0x1431533431210, 0x1424444543210, 0x2135533432210, 0x1104425443210, 0x1553554343210, 0x2104415443210, 0x2555555403210, 0x2323333543210, 0x2124454123210, 0x2444432543210, 0x2144454443210, 0x1555515431210, 0x1121254223210, 0x1105333432010, 0x24430443210, 0x21244223210, 0x11324223210, 0x21234223210, 0x10211430210, 0x2324454443210, 0x1331533343210, 0x1434415431210, 0x2555255143210, 0x2444445431210, 0x1122524223210, 0x1425242223210, 0x2541054103210, 0x1444404543210, 0x1444435443210, 0x1222514223210, 0x1321022543210, 0x12040232010, 0x21242331210, 0x21032143210, 0x24441443210, 0x12043332010, 0x1144445343210, 0x1444445143210, 0x1103333543210, 0x1444454043210, 0x2022254223210, 0x2555555431210, 0x2505240103210, 0x1022254223210, 0x2224432543210, 0x1333533143210, 0x1344455143210, 0x2101542223210, 0x1143533433210, 0x1225240223210, 0x1124454431210, 0x2553255413210, 0x1324415443210, 0x1225214223210, 0x2244412543210, 0x1555555431210, 0x2235333433210, 0x2523252403210, 0x1123542223210, 0x1555255143210, 0x1525242103210, 0x1323250403210, 0x1553540403210, 0x1424415143210, 0x2551555543210, 0x2144445443210, 0x2322254223210, 0x2444404543210, 0x1221054223210, 0x2220542223210, 0x2335333432010, 0x2551555423210, 0x13233343210, 0x2331333543210, 0x2444435143210, 0x2221054223210, 0x1323333543210, 0x2553552443210, 0x1144445443210, 0x1324454443210, 0x2425242223210, 0x1135333433210, 0x1241254223210, 0x1121250431210, 0x1325042103210, 0x1142542223210, 0x2444415431210, 0x1525234223210, 0x1344454343210, 0x1303542301210, 0x1101054302010, 0x2433533431210, 0x2101054103210, 0x1541054103210, 0x2444414543210, 0x2241542223210, 0x1444414543210, 0x1133533431210, 0x1444445043210, 0x1325054223210, 0x1553555403210, 0x2552255432210, 0x2525232403210, 0x2425214223210, 0x1321533143210, 0x1144452443210, 0x1124444543210, 0x2131533343210, 0x2504454143210, 0x2123542223210, 0x2331033543210, 0x2245241223210, 0x1125214431210, 0x2232254223210, 0x1325033343210, 0x2231542223210, 0x2555512431210, 0x1425214223210, 0x1444454131210, 0x1524414543210, 0x2555225143210, 0x2405240103210, 0x110444465443210, 0x13266667666543210, 0x12333430210, 0x24442132210, 0x14444430210, 0x11010432010, 0x13133433210, 0x232444460543210, 0x14414764444543210, 0x135555265143210, 0x142625234223210, 0x14474444416543210, 0x11447444465443210, 0x132625242223210, 0x212265242223210, 0x102625242223210, 0x210444465443210, 0x243556555431210, 0x24454744436543210, 0x24414764444543210, 0x232605242223210, 0x22212762254223210, 0x213365333433210, 0x16666176666543210, 0x135556265403210, 0x235555265143210, 0x222621254223210, 0x166323266543210, 0x1524452443210, 0x1044444543210, 0x1424455143210, 0x2553255443210, 0x2143533143210, 0x1555532543210, 0x2551232543210, 0x2331133543210, 0x2404533433210, 0x1444454432010, 0x2555514543210, 0x1325333431210, 0x2215242223210, 0x1205040223210, 0x1555525432010, 0x1403533433210, 0x2222534223210, 0x2245234223210, 0x1555515430210, 0x1525242301210, 0x1344424543210, 0x1225233433210, 0x1144415443210, 0x1551055143210, 0x132226254223210, 0x122321062543210, 0x144164445443210, 0x11333376333543210, 0x11227625224223210, 0x143635333431210, 0x210104465443210, 0x27777377762543210, 0x266266610543210, 0x110622254223210, 0x232555565543210, 0x134164454443210, 0x210621054103210, 0x132604454443210, 0x16373633333543210, 0x222142654223210, 0x212226542223210, 0x202625242223210, 0x154226254223210, 0x134644454143210, 0x232604454443210, 0x15466176666543210, 0x21333376333543210, 0x22241223210, 0x23333043210, 0x24410343210, 0x21034302010, 0x214262542223210, 0x222321654223210, 0x211634533432010, 0x21337336333543210, 0x135555265403210, 0x144044446543210, 0x154621054223210, 0x155556255403210, 0x166665555143210, 0x132555565543210, 0x144556524243210, 0x154364454543210, 0x150624454443210, 0x110601054103210, 0x212226254223210, 0x152556255403210, 0x253631133543210, 0x244104464543210, 0x24474444416543210, 0x235124465443210, 0x122126254223210, 0x14454744436543210, 0x112365042223210, 0x25466376666543210, 0x133306333543210, 0x2555514143210, 0x1225042223210, 0x1553544143210, 0x1143533143210, 0x2524452443210, 0x1553552403210, 0x1001050143210, 0x2324432543210, 0x1555554303210, 0x1005010432010, 0x1144435443210, 0x1005040103210, 0x2325033433210, 0x2225242103210, 0x1555244143210, 0x1325333143210, 0x1422540223210, 0x1114454143210, 0x1333533043210, 0x2344450343210, 0x2334454443210, 0x1555315432010, 0x2541054223210, 0x2434510432210, 0x2132540232010, 0x2551515543210, 0x2223540223210, 0x1335033343210, 0x2555214543210, 0x1344450343210, 0x2335242223210, 0x2414445432210, 0x1524450443210, 0x1525240431210, 0x2551354103210, 0x1304215403210, 0x2131333543210, 0x1321035543210, 0x2444452143210, 0x2331533143210, 0x1144455143210, 0x2345234103210, 0x2025242223210, 0x232226254223210, 0x132556655543210, 0x113365333433210, 0x114144456543210, 0x225163542223210, 0x134444465443210, 0x110363333543210, 0x122226054223210, 0x210664454443210, 0x232603133543210, 0x266366254433210, 0x143556255431210, 0x166166650403210, 0x252565214103210, 0x24353373633543210, 0x13337163533433210, 0x150324436543210, 0x154625014103210, 0x254621054223210, 0x152526252403210, 0x132444460543210, 0x155624455443210, 0x166661654543210, 0x112226542223210, 0x155556055433210, 0x114564444543210, 0x155551265543210, 0x122165224223210, 0x225165242223210, 0x254226254223210, 0x132605224223210, 0x110664454443210, 0x212124465431210, 0x112644454431210, 0x155556510432010, 0x122326254223210, 0x132605242223210, 0x255553265543210, 0x266333265143210, 0x122621254223210, 0x110561054103210, 0x143635333433210, 0x122165242223210, 0x131644445343210, 0x114126542223210, 0x132365333431210, 0x210206050432010, 0x154553632543210, 0x210555565543210, 0x114644462543210, 0x150565044302010, 0x155553265403210, 0x166665332143210, 0x145556245403210, 0x12212762254223210, 0x213424446543210, 0x114564442543210, 0x140403665403210, 0x154644445543210, 0x120605030403210, 0x152622524322210, 0x155556515431210, 0x222615233413210, 0x110463235403210, 0x232556542423210, 0x140326250403210, 0x14320432010, 0x22333432210, 0x12333443210, 0x14404043210, 0x21233433210, 0x24444302010, 0x14440343210, 0x14414332210, 0x111232010, 0x13233431210, 0x21033432210, 0x12014302210, 0x22243223210, 0x14434423210, 0x24432243210, 0x24222423210, 0x10242143210, 0x24040432010, 0x24434321210, 0x11112343210, 0x2555a551958555576543210, 0x23244a94487444465443210, 0x2328272625242223210, 0x17644b2a45498444476543210, 0x188888888a8329876543210, 0x188b488887a98888876543210, 0x144444b3a9487444465443210, 0x14432a49874444464543210, 0x122122ba98222722654223210, 0x144a4449874444436543210, 0x244544b443a94484476543210, 0x1324484764444543210, 0x288888888a8329876543210, 0x2505042223210, 0x2434415443210, 0x1144424543210, 0x1434415443210, 0x1142514223210, 0x2555515431210, 0x2323254223210, 0x1552255432210, 0x1555510343210, 0x2325333431210, 0x1344422543210, 0x1553522443210, 0x1444454303210, 0x1504454143210, 0x1551232543210, 0x1001054302010, 0x2101533433210, 0x1205033432010, 0x1444454431210, 0x2102542223210, 0x1244414543210, 0x1144414543210, 0x2552555443210, 0x2144415443210, 0x1341533433210, 0x1232254223210, 0x1102542223210, 0x1223533432210, 0x1434454543210, 0x2525242223210, 0x2405140223210, 0x1551354132210, 0x1322333543210, 0x2022542223210, 0x1555114131210, 0x1133254313210, 0x1221533432210, 0x2424435443210, 0x2444454320210, 0x1325035543210, 0x2123540223210, 0x1551555143210, 0x2245034302010, 0x1245254223210, 0x1234050432010, 0x2425212423210, 0x1555214332210, 0x1232254322210, 0x1224402543210, 0x2525212403210, 0x1004452143210, 0x1025242223210, 0x1321050143210, 0x1100015432010, 0x1101514302010, 0x1321533433210, 0x1104415043210, 0x1123540223210, 0x1124454331210, 0x2011054132210, 0x2232540132210, 0x1144514232010, 0x1325034103210, 0x2335433343210, 0x1525214223210, 0x1101550431210, 0x1525012343210, 0x1331533432210, 0x1435333432010, 0x2435333433210, 0x2125532143210, 0x1321254223210, 0x2344424543210, 0x1425232403210, 0x2105142301210, 0x2144545443210, 0x1244454343210, 0x1301542303210, 0x1525124322210, 0x1525212403210, 0x1132533433210, 0x2225111433210, 0x1325242323210, 0x1121052143210, 0x1244432543210, 0x1323252403210, 0x1321533543210, 0x2325244223210, 0x2514414543210, 0x27644b2a45498444476543210, 0x244a4441984444476543210, 0x184b43a944444874464543210, 0x155559587555536543210, 0x155555559551876543210, 0x133331a3393387633543210, 0x144441ba94487444465443210, 0x144a4441984444476543210, 0x244944814444476543210, 0x1551b5a555958555576543210, 0x2324444b4a444984476543210, 0x14432b4a94874444446543210, 0x1122282726254223210, 0x14476b444a294844476543210, 0x22242b2a29222876542223210, 0x244441ba94487444465443210, 0x24432a49874444464543210, 0x1323383763533343210, 0x274a2928474444462543210, 0x192b2a2922287262254223210, 0x188888876a4889876543210, 0x2555b55587a59555876543210, 0x154553b5a9587555556543210, 0x16444a98474464454443210, 0x116669666876366543210, 0x2337a543954387633543210, 0x232449487444464543210, 0x1227a549254827654223210, 0x2a7b7775777a9877716543210, 0x14414a98444744465443210, 0x12422b2a29222876524223210, 0x18666b4a26966867666543210, 0x19999999a3b9a987632543210, 0x114449484744464543210, 0x186b266a69266866676543210, 0x164649874644435443210, 0x1333233387633543210, 0x24464b2a49487444464543210, 0x266546666329876543210, 0x142625042223210, 0x133635033432010, 0x132604460543210, 0x210363333543210, 0x214464454143210, 0x232336533433210, 0x255556565423210, 0x266106654103210, 0x166106654103210, 0x142556532403210, 0x232161533343210, 0x166326615143210, 0x142625242223210, 0x255624455443210, 0x262226254223210, 0x252526252403210, 0x112124465431210, 0x155553265543210, 0x166266665143210, 0x214624454143210, 0x234444465143210, 0x232344465143210, 0x110164415423210, 0x166661052403210, 0x132336533443210, 0x166626654103210, 0x234604460543210, 0x210061054302010, 0x266506450443210, 0x212624415431210, 0x210144465443210, 0x244464454113210, 0x215464415431210, 0x144551565443210, 0x152605254223210, 0x232601054223210, 0x200601054103210, 0x265625542103210, 0x25422726254223210, 0x133265333343210, 0x132326054223210, 0x166666245143210, 0x266325652403210, 0x166366254433210, 0x152605240223210, 0x155555365432010, 0x125626554223210, 0x222465542223210, 0x104363533043210, 0x101600005043210, 0x112626054223210, 0x132604444543210, 0x266366354103210, 0x153436533431210, 0x266635334123210, 0x26666167666543210, 0x111226054223210, 0x124326254223210, 0x11666676666543210, 0x112551265543210, 0x143556555543210, 0x134605333543210, 0x232556555143210, 0x266666245143210, 0x234326452143210, 0x140364454403210, 0x222625111433210, 0x111634533432010, 0x162624432543210, 0x210164452443210, 0x110221654223210, 0x266662215432010, 0x233424464543210, 0x124265224223210, 0x166322256543210, 0x142444460543210, 0x166166652403210, 0x160551260543210, 0x144194487444465443210, 0x2b2b2a2924448744462543210, 0x144944814444476543210, 0x1a9b8888832a9288876543210, 0x122a2129872226542223210, 0x2444a444498174465443210, 0x25422b222a292827654223210, 0x1ba49106540ba498765403210, 0x244a4449874444436543210, 0x144544b3a9487464444543210, 0x1144a494484474465443210, 0x222222ba23298765242223210, 0x1723228627654223210, 0x2667666a666928676543210, 0x266669266867666543210, 0x1a6b6a8944666686676543210, 0x283a3938274323633543210, 0x243333938736533433210, 0x277767793877635433210, 0x146941444874464543210, 0x2874487464454443210, 0x166669266867666543210, 0x23298a03298703265403210, 0x1448a944484444476543210, 0x244444b3a9487444465443210, 0x177547b7777773a9876543210, 0x2654b44a94487444465443210, 0x2324b44a94487444465443210, 0x122329287622254223210, 0x1331b3a339833763333543210, 0x222329482762254223210, 0x222b2a2221982726254223210, 0x28722b4a22292876254223210, 0x1338373323633543210, 0x16676b6366666a29876543210, 0x1344847644442543210, 0x18244b5a49482744465443210, 0x154777777391876543210, 0x134424a9484474446543210, 0x196a4963833763333543210, 0x274397757778776543210, 0x1668666176666543210, 0x144a4944418744464543210, 0x176a4944844764445443210, 0x2323a339837336333543210, 0x25444ba449484764444543210, 0x2983266b4a066985766543210, 0x277547b7777773a9876543210, 0x1222232a987625242223210, 0x15a6a965666865766543210, 0x122b2a2221982726254223210, 0x149b4a4943874444446543210, 0x144329482744462543210, 0x1325585557655543210, 0x177777754987736543210, 0x2343858337633543210, 0x144465b44a984744446543210, 0x2546654a666329876543210, 0x2227a298272222654223210, 0x23444b4a49484744465443210, 0x2221287226254223210, 0x1777a777779778716543210, 0x244947618444476543210, 0x1736833736533431210, 0x13222a98222722654223210, 0x176a2447690844476543210, 0x16566666666a98765343210, 0x244a4444494824476543210, 0x13866a93266387666543210, 0x222a2928247625242223210, 0x2322282762542223210, 0x144798474464454443210, 0x288888876a4889876543210, 0x2124468744462543210, 0x1551875555556543210, 0x292229872265242223210, 0x244544b3a9487464444543210, 0x24448a47698444476543210, 0x122a2922282327654223210, 0x277597778771632543210, 0x2874a924487444465443210, 0x183498444474465432210, 0x144b444a49874624444543210, 0x132449844744464543210, 0x2155555555876543210, 0x2654a449847444465443210, 0x244a5798572444465443210, 0x187a4323339876333543210, 0x222a2292282176542223210, 0x166b67a665966867666543210, 0x284944444874465443210, 0x2848484721064543210, 0x1331b333a9387363333543210, 0x1133837635333433210, 0x23422b4a98474644454443210, 0x1777a777777978765143210, 0x29244b4a49282474464543210, 0x22222a23229827654223210, 0x2a9b8888832a9288876543210, 0x1336a938373146533143210, 0x2a6b2a4544494844476543210, 0x2177787777765543210, 0x2221282272654223210, 0x1661a669666668766543210, 0x144a2449482744446543210, 0x1221872226254223210, 0x14564b2a49487444465443210, 0x1133338376533343210, 0x1441484744464543210, 0x1228272625214223210, 0x1444a444498174465443210, 0x2663266668766543210, 0x174a4948467444465443210, 0x14464b2a49487444464543210, 0x12222b2a92268726542223210, 0x144944418474465443210, 0x122222ba23298765242223210, 0x13277b77777a9877776543210, 0x1122282726542223210, 0x1144b4444a987464444543210, 0x166196666686676543210, 0x266b866a49866667666543210, 0x232a4449444844476543210, 0x176968666726266543210, 0x266169866667666543210, 0x177b877a97759787776543210, 0x133968473363333543210, 0x12722ba229287226254223210, 0x164a4958244744465443210, 0x2331833a918371633543210, 0x2325656a094568756543210, 0x1148474444464543210, 0x2888ba7888889885736543210, 0x132a3398333376333543210, 0x2948a469444874446543210, 0x243391383373633543210, 0x264666b4a5666986766543210, 0x133333a3987635233433210, 0x133498375633533433210, 0x24432b4a94874444446543210, 0x2448257644454443210, 0x122329282762542223210, 0x187446a4479874465443210, 0x122925428726254223210, 0x1546654a666329876543210, 0x2643a696666668766543210, 0x254a6666966867666543210, 0x222a22ba98227265242223210, 0x24432a49874644432543210, 0x13244a49847644444543210, 0x17a7a223279827654223210, 0x266383966383766543210, 0x124b4a4447984444476543210, 0x164a4944487464454443210, 0x233349838337633543210, 0x2a63b53a33933387633543210, 0x164a4494487644445443210, 0x222922287522654223210, 0x136b3a3933873365333433210, 0x163938373625333433210, 0x296a6626666968676543210, 0x1448a329487644444543210, 0x244948414744464543210, 0x282373b33a983373633543210, 0x133698373146533143210, 0x129227a8229827654223210, 0x238943333387633543210, 0x274993b3a7757779876543210, 0x256a6665666966876543210, 0x2228224726254223210, 0x273938337635333433210, 0x2766866766665143210, 0x293b3a3398373336333543210, 0x144a4149448744464543210, 0x1444b324a9844474465443210, 0x2444b324a9844474465443210, 0x1666566a866987665343210, 0x1441a944484764444543210, 0x12212a99228726254223210, 0x174948447444465443210, 0x1543874464464543210]
/-- How often each choice occurs (with repetitions), and the choices for the rare tables in the order of their codes. -/
def freF : List (ℕ × ℕ) := [(521, 1), (356, 1), (197, 1), (191, 1), (158, 1), (125, 1), (86, 1), (68, 1), (58, 1), (52, 1), (50, 1), (46, 1), (43, 1), (36, 1), (31, 1), (28, 1), (26, 1), (23, 1), (22, 2), (20, 1), (19, 1), (18, 1), (17, 1), (16, 1), (15, 1), (14, 1), (13, 2), (12, 2), (11, 1), (10, 3), (9, 2), (8, 1), (7, 6), (6, 4), (5, 4), (4, 12), (3, 12), (2, 32), (21, 1), (1, 4), (8, 1), (7, 1), (1, 2), (6, 1), (5, 4), (1, 2), (5, 2), (4, 2), (3, 2), (1, 2), (3, 8), (2, 2), (1, 2), (2, 17), (1, 2), (2, 8), (1, 117), (7, 1), (6, 1), (1, 5), (5, 2), (4, 2), (3, 3), (2, 11), (1, 208), (8, 2), (3, 3), (2, 8), (1, 387), (73, 1), (6, 1), (1, 1), (49, 1), (3, 1), (338, 1), (16, 1), (3, 1)]
def pickF : ℕ := 0x1f0a60382722b49026d0ccd85520c534ee41db476e15e450a5361fe7687c2cb1d24d52d2a64f909f0565d309a67ef3cd69f16c04652156e4123579e3b0a9e1e4f801dc71c9ea75b3b9cbf270cefb7f658017eb4686fe56a427fc635713d960888c6bc369bf8ec8f20707b6e4c0b73d97c5e0aa4e409f5285008574569798733aef37242f69f31f914dbf3cab4dd5031fd058c2eabb7a5639b62dc3e43a2ad81102e71453db601d722e0b3dedd2e5e6b4ac0d90b361889aec843dd27e65a7d7958dc2d6782dd00887745720344077c265fedfe93c102a86c17412c911a56a0fc29fb5672901baa961c06faba63862daf1d91ad8b34e44a61b76d54611dd0f7bea6ff09521d43eb2651c0857cd6ff12975c24757860aa7eed65ae001a05ada6e46f0e3a147e58751c7c0ff68c18fe1a14f7a56f9270f6a96b899102edb4d5a1dbb7bab40690665e4e1a896ee5b75eb521764f518bf1b13fe4742ded355e3c5659c2147930006a5778135cda56cefee9c372e2daa1b1a00c2a6470f7fdc0a943df2f490054e820875eb7e710df1df97fe2520fd063b275c579fd907b65bfa016e0c47ed2deb84aa9f4ac364634ac7910aa4c2e515890b1549ec53aeecfeaefafa6de74f808b5642be6136f5ecdf0c919e98681fcb6e2f41d1fd7cdcb5b6ba3e6ead14ea771457dd35fe03776cbcc29136d278279367287a3390935395c9d9a850ea072c30f60816cafc9e65ac14f4997e8bd83c66eb14eae20fe74bfbe76aa034fe1075398082bf01a9abd2686de586bcd94893480e544c94cde59122ba0d3b123d5a4b565ef939f83e6f9f1dba39a0b59d034582ce0052a7fdea1ba025a0ba3fe69c288c00852e1975508871f5b931e9948b01829d59c2090fb25c73bd605e62e72e94da52cafff0702ca759f34c0480b678f2cec02726da72bf961936a63288d899de15399a14581c08dd47961bf26dbd0941d9407cba3c2dca3350491da92cb4f5007064e7d254f0dd19081bc1367b012ed6f04f899de2ed9736bf619a0adf4bfc59fbdf5dd0d910a35b3a5819abcbd770a3faeab2484c02344dd4974cbb015b84b02eae3938ea4d154cb1b115bb1970a927f219890221b819cc69b3bc57f5d675c37eff4cb450e51a46503cf9ed5f19d6309f8510969f4ad3ebcccfe64d49ed8b226681d11de00c199242c13d9dd93610eb0096972de7605a7ef8e44929aec4dcbc273409a24cd3657911173eca2771156cd0514dc9e003b597ff7f509065dbc9c7392df733aa021303102c08da64a58ad25e94bb5bbe22b5406da41214ff68c2ecc08f28a6ba5a8545f884de683d9fa2db904e0938ff685a8a4c815c279651a18c7b75950baa4bbbd8c486ee9349d9d063f5a2068c1fe7bf2aee82aa6bab87e3c567d093b63ed09593943988737b770afa15f48b1880c67135ab83288bece0332d5a7dbcf40ecfec6f2f30ea588874b32c0fea12e18254b42471105f08960aa33cddab66babf8fd28194fd97059fb4210bd6291d00f79023eaf698558fd1f56fe6f6228be68ac2add4086f2b776511eb289f34b566336ba7ade9884c24960b05520d22ae6d7dfbedb08164421ae8ed1185861bcc18f92051ea10ffbff22c8d63cfc974ae2da0bc293e1f197f7170e8bee362141bd88db6f540e6333c4ffb9f984a5d6a1b26039e8686a8a0674e4801e61cb060903752037373c2aa6bb970d2424baee6a463b4830643e5133a3293223ce1b795754bfff13723c4bfc1f9749f726c727b2a897443e04caa100358275ad79b2cd8d37859cf0d9030ee50240fdbf952c0e64df8d191fb782edb6360b9f50af1ec970198a6b3a3257141be3ffd488815a01da419e05b3bf50aac0bca622bbc816e86b74c58786bb4a32d927cb9e2cd962dfa494dddc15c23cb3331539e49e2aa991f38af640d9a81a93864822e3348fd74f60fec332afd279730949d844d4cce3ab04cde7e6451502b69a1db2ab617014550802d1d00b748c3a97fe6647d9d7287a68ab8a18f83e9c4edd98a3df05d84924673b814f9dc8cba266994c3c81d04b95b0462e4a30485c9b8ca419815a27f089f1a92bf51ed5c6cef9273aa9761af93fa5aacaa25e2c27c9df8daedb9862c68f41631d086365e204d6aeba50068f23f2a5c7b36f955ba125ba4bf785050355a2fb9be8b956f28c1876f443d120e2ac3089315d559d231f3ba22e0b40629e4a60b93c4ccdfb8f7967999ff196d08ceac81b7e83a945a108b298cb6316b252dd1978f3012e47d0d92bb9a7767ee8b2c603200a9723c470ed5ee9a3cbbb09806ee3cc0d47fc28f87bb4e39c2a80949f23fb701f1cf9b529d041fb95aff6bb32d7015234b45a56eeb2e4a5a5838b98399cff278ffda895cd5d8e95ec4708ac016aa8bc302068e3768fe770a984c811f85e039742680deaf534f07789b97ed66e72df9dc15d22806998251a272ec1a622c56e3b30fa2468c7d3d2426ccb79c4d9fcaa118dce2b982fdf06856d9b5767909f84a84268c6f43e76d5b8bde6f3fb3f50340993a20357221faec0ea60dc03013ecb7ed01408e4b0c65d9e832a337c913fa7c1a2d4e549763766c2df7121e2e47ed9abb7cccf9ac49b0856cb092c3aed3db12f67fda06a2e87b352ab82077daa0435b24e581c06088c890f0f6aefce632add251bdce9f9d203995e3d672cb681218c809a85c28b8ff533fbd9a749cb47e53734d3e8ea1fb308a9a7a250e02f87ba440479c784191c49f519a87abc01baeddd8c14f98bfe9c00b2299cf86c1ebd2cc26bb5fa22642af6e90dbb9125d2dbf6fd4a45a046a69ed1299bf0e1de2b429d46fa7d989933d1333b1bddd56e144d5a0eb3bae132fc5ee28e4306968cc865797b2048ca57dbe734f1fbf3a2f11dda8a73df1a14453a68acf9d91768053d9c0fb261e5c901be4beff0e2bdf94803d4239c38aa87481b6d989d7990148204eb23fbed0cd8a1d9d53e46ea606428a94fcc56dc164a2f3b63612da2a4af96dbf487a2d67d8bd2703626dfcab0ef80f23709ec02977ef57861746055a23d9e4f110b97b01334c4076313e859dbb23709e2da5eff0ab9e7867266d88c21fd99a3a29c6f21c3995627e6136754aae0a2ac89657f7660583e94781ee0110b299bef110ae5150a6637cd3b206cde9e66f40a722c9e794426d768338e177d83c948961c1e30834fcfcc133dcecb0f5abacecda7be70666357a4b4f9efef575928e024c48afbcdafdcc6c0a159f1d7f38493b6319eaf78c44fdd419709f73a3d44586ec67e2d0f0f3953cec12fdeb029f050c9faa3297cda3945115bebff9f15a6210bffd4c2efd207680ce2e700c951167e85060c0d32a09c7df310a3a31799f1826fc8480a029ba19a32e79ec050d1c15f6e636380dbf7c112a15a8c8da8d73daee8cd1ea6b180a946ff14bf4a26ae2f3bfbe2065caf0080e24559eeb49ea9f2a187bb722aca2472148a2eb9ce7e2d5f7d05a0eca07792cbbeefcf0cb1ed5cb925259488b21b0eb09a9b83930807a0a0d481f3daa43ead57231b3fa70850595f178fefb542b6f31df240b05e440b089e33b97b0c75c3d9456b60a230860f5d4c3f46f670d296acbb856f4c8272e00e61efe6c2e21d5b2c9b07ec1660581472b8fd133e5b53ef3bc2c1ac303147d9c1c43d0a618c54b87f1871f569823d233f0fb1c389be5133437190057513302c72bb0a5e22c125f634a9c64bd201e61d2667460a4d3741aa5c65b49e786e44e502a18eebaa6ac4de6e6aab377343bebef339642afa0a1ae14bcd4730e0fe6b29be84b0ebe5ce91149b62615bd05f87350aaa26c0d3c1e6915600e3bff30cd82d1545d75b11cebc68b4a355b70cba2238ba7879e51ee796c7362ec432096c836b8fe2d95f2916d005398e5dd4b06babf9e29cdab2c1d53c486ecc2e5db7781bd28d094670a8b9a7a0c896fdd10f1c65382f966a79e942c43eb07b534885cb3302f940acd51b1bb8859c24eb4bd5d67d2478fb3c09246b1dd68356098e79268b78d939a4f82c1a4327007c516b4e6c43cfc9e63b2024af738034d3fba808b1fc161112555454cffa0582ee7a4debeb7ced585c348eb3c6984db67295447a485b58d722796a2b6cc8e7a7fcca20208ea3552e4e703f80e17fef5b83b141d01405cbe2aa44d5361f86f8eb806bba84136dd47fbb4fb62040aa686eddba18fc5389c6bf5b786fd9908b887d7d2cb61f46bf6b8ada0a11b5bac82c08ea9bdc79f1beb82766f41a3fadcdf26213c9413d6c663b36f6a2afccbe65dbb5b97775134ee2ae1dcfb69471081c15c70e53e0b9ace75f48b4a689635e2af2557d13167e7cfdf209020e5bdcfb384b8956bc9dc9f3a11f6d39ca96cb6bf1774f9c7edcec8a9f31ecaf02c0289744646dfc68febf0a479ad8e0c1c8e09d6c7ee55ef2dba1a84d97a258599abd895ebea8cde80b272e4bbe51a5b551699fe0be547aa75bfc62f7b65725702284ea14c05f5b826787cb6837ac1821da17e92c440ced2a2512d79f34c7894c8fcc9bdfa18f6ba865280568216fee85bfa2809356d9211014013f41acb894d135df9b6a85becf77b7aaaf5719421feb21be9889802c4a995da6e1ee26bc5fd8621b957a73cc1249f3873b741883345b29f535b562d667066398c37966c1b2bea37bc99cbc8aa9c222fd547662c3b9752074418a821aba1268df68b792a37d2b1fc84d66d8471ff1c9d1fd0765cf9b88eb806a59e28fa84c65e154c003604e756709b1d00397e8b1a5e21cd40f80580afdbce1154ad6c87f4e063fe002eadc666d704ec760a7e9f5a5aa80a1a9eaa1146f96e6c369e58fa38c7e7144315b1ff82a8905b051e3b46979fc071fe72a1875545a17d1e9927ccd14e3706fa388ae2064c37a10258f1372136938d7fef10a38b1d68a57dd46ca30af6548d3ecc3d31f425ad7ad42d83345d93b566066b6f8636f94e7d6dac22466f7ce6e5a1c18b9253d18e6ced429733815cf62c3aa965a6f80de42c83d49b808608fda69b656a5ecd220542035cda1fced9c2030d86bb50cd9f961761a509657afe9429158eb6a2ed272ed7e48f1bfaf98487a71d5ec6890d3b1e639a9451e6639d496d16190bef710c62714948294f5aac13a7ef3cafa4a2343bbb7b661731bb1fa84f4d82f79344fec8fce9fdd31101b8d3a30618a8f6079ad105252009d1a80e988ef455548cc7cbafca526b14e3d2b63ef28d61b34ab570abeeb7e42f0f470404bbc7f1bf6b47ed9186f8e3f56fd84f51a932cf6687558c6513790d75f50fff652f58d9c1f11c3e6a4d29f59edeb55f9f1d9af6da9206428e3dd309571b4299dc62129820564c1d4e22e3461ccad1421aa09a3fa498803cbcae6e76b4755bde03ad6a270aacf21137834787f89772afac5011bb37773897620af7988304065a887e12ef04aa23796af53164ca03de9f187073b00a3576824ef7228f29f57b886a16357cc03bf479deefbb55bc3a95ec429f494c00c99cf43708e101cd72760e886a2be59ef1fd2e735f409ea1805ce4ba24e260eace2f7b605af9423cd80dfd00a82f559974054d56c404c2277bb5fa8ac0f93344b24234b305e66711a824aa93e7e670457d7acabe95a025da346fe0973f04956ddfb6f718162d694fd5520675e3f85f1123107d39fb3c1999db307e2818112491ec7164a815f8402ff81e2bf0b91c8a470a6441a87924af9c112ffb3e08813dd45e9d70017d7a0a5e46286e37af469369d2f6b2d8bbc9c0de224dff626cf021b1cc924b08c897328c21bd65fd81c74c9d94ee85441d4abe96d3147510e2d911a3d67d32e3c5ef8b38e527e1b293d982c2fa23365bf52fac8af6de651bd59796edb42a0be32bf0d6d9ba68bfd73a4eac728276d8f2594bd42297f3cf47b5acfd4f8be1b55136d7120ab2f83e8044a90a7c1b673d35b26d2abb129464632482dfcd3f9556dbf3f139d3f9e2f53e1a3a6cc6d1f706ffe4f267a4ec74fdfc34a0bc713b131f6f5a0c325f7223802c7165858c02d15c8b06688e6f8d401517837c4acf9d57d70b9dba89a5e1062f56215d158860d90deb2308718b516172d58fb7925ce078738cc68c002553b8d6d1fe1d5a34534c8d081733508c904090653fe05d493d52f163d1c3352428dc75d47da1b33f1e0191ae8a33d94b97b1d4761a9d27aad96b4a58f40525eef38bbbb23ca78f774030e75cd943f7007a7e50b620a980d95f4cfc5d0351479a92585ae48d91615ba98fd9aae5826da4e130ac0b44dda087c3819038bced25a4cf07c153a3672d907ce272ce94e2faa60cf2384fe4f863c1dc4223ff8217f7b79c5f173844df5218d3fb1071d6a7742ffe7178ffabc9b5ee916573ddfdc053afd28b9e229b9be8cb8ea9336090a858e0945ed09db625450a683a4101a24b9e8c4fb6b095d78d5994104912a52e1488c07fccda277d45336b274b66bb398367856fc1b503e32c48bd4c09754cebb8dd6364a293337fe65507e91ff188c374fcd4131e7efbbdb0952190c2583901dac06cd3ab600156c646c52f1421da9a77ff1da8a8eeb3968de4c97f0474e3ff403695da3a5502d06bf9851c92b02c391e9f2fc0cf3432d5ae73dc88f59d5e3af8d69771976b612fd15979a001d9af1e4d79f808cb0cade69e34f8a2f88d9bc86f617715b9123e9fe29dddec107d358b6d4ddd0d5a18a1a0365d9442f8fc3d378e3fcad7628f8adf7c41c7ab15ece42c437eb931868afced7b019d684edd3dfea66786a0c1e8c83e897e53e2ce9901c88d34055059e2d4359146bdf5e434faadbe836b33f6d85779f4d702d632c24c8fd1bff0471423f513c0b75e5fc4e8b8634db9864eabe9dcf85e0d0532489ac2173e5f381f905f6b7c5383135529b8c0681d6da6230c19e71b2adc36e5bcb0a38b633a5ee850fe3bc44052e4c1d6103806e4f69e28433d32948255abd0135cfaa3eedeef755026f9e8a7e71cbc1330e25f074bca7fa377201b268ecacda7c6ae550587846b94cad00c51fb3702cfac7f09d89d3c01f9ec20c7075dd46ca7aaf6ca28a784dda9b85a7359b5aeba9660e8b91b20ef9e84519d1623aaa17edaed3edc747e05af0c56560bf61da0961c4d57c4a5d566087735a9d439af870ae72a77581b81fbd8d37ffd9e62b1b0e4a5bd034994acabf90d061c99bf61b3fd7e3709bf4baf842a290fc365e8cb5e329c0e3b615daa1e6a044ccd105c1734b47da0ce69ae906c63b5bcded69e7fb6d8d70ac2a9f78f4699ddd6f9e221fd4451479273f561983615313093ef7a96d79a828eeb603f2f839a126975966d58eb38e52fe7dcf737bf1e6c56dc64eb91275770b112fc78db5e24b9793f8bf153dcb806b09ce21b458486253e99e83ac225e38977bed836ecb2f5d59534f260dab120cac173f72331ae2a8e518fe14a2d16b40272fc2ee62bc734e6acca6e7a9246fe48fe8b64d4c226abc5d471adc32a6377f93b6cd3835972c0992201b8c76da555344c3b38ad92ab65bda37e2b707bfe4b8513f91d78b18de4abb5526f46d186904574ec4a0fcbc04c524bc7c2e10242cbdb796bd195984e4d6392a53025f3f58456c18fe4e207afdf9b1a075e3dd9a8be89226103c2439f8f77266a9c543a04edc543e9144986dd0d51c86e3fe52cfb45e5229d5816bfa45f2a854c094e33b4c4ff2811924ee850edab1016503b5480cff74a1509239b32e0cf5ac0361a09cc2a794d97d55e1ff52dc7bf046486cebdb0a78261f7754977053d815238e6c10f18f2c69df4fcd427a967540ce79a30d638c57e370b4945d65d4cbda5114ccf68eb779ee27ea035f666192bef76c438be3e1aad506913bb90a1b26ff6639229b368a4dc35fa02ae6ce72f8731daf2ff9d0ad22f43157d409ff47bd20004e046811b29d7dcab573895ae62735ac20c9e6f82d3145d06728437a66f35929b42d0e87e7a9aadbd9c690d7c78e51006c93062695a48372071440fa808f825fb14a28a7f4f60a50a65dd4c08063467fb7a9eb2f8ad198d065806eae6509a89462b87b98f4c3bfb7312e7f3a1958ce35774d355b522f8cb2b08a6078c58bfeaf714f660a469c5185d8691894f5d33811551b7cc8b6c88e1a5e89787e24dd2849f86491257dace254b625d0895fc27b3f8bcdbe8ce0a355cd5b161f911a46737ebf9508917831921e8c0717a971bb052430e26d528c01f4e52005a62c46508a8af3e783d868929a1f1993ffab14c822274842c4775252042150427cab7ca601b1e62bed0fafe065829b0bdc0a2a0d56869ea1de49c267522597a9554e226af366a5a00f5d349bdd0cabc4812d2c2763feaa8c204169e91e28d8d746eba0c57fa7017d0879ca5580bc6d21ea925f8bdf5fbdfe6af1b480e0ad3e60e1053283cf42974e859b4ec2af61b0494207533e0d207dd979cdf1de10e20ae0818a545bcd19db8ed302f3b8d15015616949a8137ab3ffbd9300cbe792527d419200b01879fca2303eea055d22a5e159fdd1c70d3a4e27c7ccb1d4418453524cf02bcbb239c377dd044a46191597adea1e2a6f755e2e1c400dc2677a1f8cadec52b4de7ffc3948ee3c3fffdf33b9d29e9fca4320e85da9564bae78ec8e7619b9818d6f659c4fb7699ab821f3c293799f4f9ac98619dd330de24c7aed2898229214ac3a0656b1553bab6c2e1337a23efc24cd5485ed5b987b5401cd6d0cf36ce96a42923081219e68dbbe68472461d59c1b7dbe6a6402125f036ec815b23afc7d854bee938bd9de4c4859912f591911953ccb6e8d13463fa18c5f90657b23e5f5bdbe60dfb15af80d66b7d8fd7ca9d8b5a3044a9d1a11b7f0452f20d7e81bfbf33b7d1816e37d677cc782c86da8a7c7680f397123d6b91f8b48742225f736627b7b5b5a7cd85211159cfe6399b511542ff563eb8109e91b26438b8433111ad6cb2b116213f9f22bee799fbb70587da196c8c7f4c7ff9f808e76433503883db5268d2bcfe5a0f1dc1a5c72c6025444553428c7d57c16c9b1f1179ff9c892862fe98cb39c4a47102e8a5ef5e5076591ee83253f39d7f9594d9c31dfc89f888b97bfce1f97f5c91bf2e7d9b54864088f604f848bf9e58a6624dcce3981e151ae790022285e4df680bc3bc30ea43c3015d8c2647ce9aca9bc2670bfad6e67e626881d76f77933eafc0976be4cc45b13aa8c558b6716ea171db87051d4b884b238a645e48f767865147290909f98d8e638874780633d006392393fc270a737ba2895e6a8a1eecc431ad1c7cacc8861bc88572175b11f91e6d3cb355d2504ea5eeaa155ef256e1478f882e406840ba8665705c76cb56efba578169c9fa3febcb32b4db008aac50042a2882ed3453980ebc2b39dacac9bd8f5271117a6437c6c1db80c2ead90c1281a4dc10f4ab731109ce9a1b5291b8a9976fe8ecb9f35963c0cb6f51e063a715aacd83fdcb6b48259319de2da18de6486819633d27fdf0da438b89beeecff78a4633dfceec6fdb6b1b0253cf3077103b5f6ca59a58d637de95e3c1b33367eaea8a1b658da89e261d012a3dfce67d155583c25c69911de272df06d280d60af83cf9fab47ca22f5a45ee3331c501e33ea37767afb1c291c0575a66e6a7d9f751aea8c21a778787eb4f24e8e47f231cdf471e48d931efa7f6432d6905f567cdb92df8640ab484ad769dd0beab40d8fac1a09f9e4a72e7337ded67c99af754aa3850b30391087419ab041b6abdeb774a8bbe4c6ac92f4fe5a570626c8576a183bfed2fe80114574b3247c0bebbf6270d6ccbfa64748286dc2dabcd003ec2fdbc914ce85a46de06891aed30a0263afb3e4fd107ec90e52bc4f33ec391677ca1abdede5a76872c25b817bbd2f893fab96cd0a9545adcb07ba22cb9e2319ae94077085fac15f9703bf1b07dfe02203aa6b05edd6277b40d8e0397db9e8356ad5801ac5bad16fba9e601ebed627bc4c13faf79f7f12f16687b725303649a133b7be765b750d0760a9b581e0b3d6343236cc7f1d56908bcc3258dab1fa8dfafc5c5ed6eb579af18285eec9421825ce916e7300a4fe84bf19d045937da26a3b09697499230573ad0b6f38dac5a3569aad363e184982219a3ce9eb3edb598b03ff260757ecc9ccebe352abf831d9eaa68d21061b306821a0006165d3a373b87920b504e8daab9febbc7448679c1cdec36bcf1711c030ddf2147ab45b047822a79d0fc67922d9df0f3264897157b14545773aff68220af8d98e3fa1111c981a52dd7b76ae673504ce1382597a886f592bcf577556bc4637460af645f3dee99affad8f3534df08ee0966dec07be795d0a67989224ae2ecd98d0b9057e3f898b7bc5de05fd6d0db6be1a4b567c4cc9c9ec885fcd97f1dfdbca99499c1e177708dadd1d3d9fa85d8cf38521305a10265732ada1ddf38925e3d776e82c87926dcb09b4673b8964d4e7ae28443a1dd96b341f70d1c2ab6b0589081f75a3c846c1c58c471ec0856da44857cc76ebb9db1e5a1981b22e17a068b900880c3e12543d1b000795a04c0f30f3cfed40671a47173a14a76fb8ec498bbadb32007674b5df47bc63d4b131ca69ee74da93ec41e7b9d775e4ffb95a4468a98b15365d77736a7b7ea6960c6a7864a48d77b8f145086a068ec4059233c5c8ba5c72d554a27922a2a7f85e3a1f216bd55ab1cbd507c7029941b923a6e60f7f28408bb9c47fa216d981ba8b76a89774def87947014c233c5ebb9f86f6cc1318bf6a76de4b8ef1c2609ffd717fa5f03739e71aa4a2a7f84b18ce75fa004d26a0ef282bdb2ac32b257e9b063837d46bcd7b41135cc2c3bc7c8e43bc30bd2f9941414970c886e403f65e8d2819932ba6aaf22ef14fe8c51c922e73cc63493fc8ce3db5947d1758f3a5c9338bf0939df7a106a03e9f1adf1585dd73a27e80c4017ac8cc4344385d47dc6b20a8309ce1b3ab5aeadf04e639d80bc3161fae63bf6ebb5c5add9c8efffb81db1e3bca2d33334a287bdf89c5c1073aab492e65e718ef106fa8dbbc424d14ef68d589d68e9a98fe56c9da77f576bb20e7b9f68209b49647347c8da27b7021f65bac33a57e84d55106f4c557d3864c76c49f06e0ea3f9df0a9b3119625ae602e808c4ce4f52276d61cd0318fd876753713052f143b93fb23fb07ab0d3a2f5ac71c5ad9c334097ce1b9e75c4ac623f9932e3d6826cdec01767ba680ddf7a6f158f4c49dc5207da2ded7063eaa7491020714b33fb03fc3b137e65f4efd166c63f9b97d0a785b93ed3e0e820a31b64b43225cfc4f8113793b3eea8a2d217559aebabd22db4cbb8ebdcb3b1a7c1877da72ab191a43184f8f7310b818f156ae376022b812aec975b11e927ed0ad5d3b9ca1dcaca027b0112ae4118a2ed874aafbe725657104198d58b687e718ddfe5fe80caf796a6cf9c1f7a4864078f0af63c2deb0e6c43e3e3374737e4b04d283886f31c26d4385907dcfba7f0b1749da1aa30473f9a967bccf3bd25a6b9ac5fcbcf4b4b819cf0f59f4fb2e140334ec08ea940a2f05653968bdc851b809caa23d07b7cdc3f85625fb67a37b99c769af0973352feae7f4d6d2513f154ea9a11f4f66dae858e4eecc4c40d1edd248d9f012a64188f2b4350078b715ffa5c16f412d571099d7b7ab2748aa46ceceb193671a3bd3012b994e49f9a1af6e0644059c49e7a69941bea58e07827c6e9ab2fdeb4ef232eea747e037b51468bcdf25d25803595af73b9b15cf5ebb82e456b5bde6192cdd8c0d316a286f2cd4772bb53e1b8c9e3d0309f3ef15a9a1a837106c61c53c90f4c424867f3a10062badc895af31acb7d499681ec1e57267df7e50c5919af8b8e4d2720dca4baf6ede7dbc9356cd6071ed92280e05c467b2afedfb3071a9efb21af4decd3f1674a1b2e2ba10e95d55a92645fcb8526923c6bd2a407c1a001f97cdf2c08c2846d1aef6a9bc6fef6e9e47cf8990fe4e3e8d9205036d7588672b547c0d990fdff639abc173f3c1dd09dc2c7005ab3edfbd64869a696efa456e43a50e6fb9853aae72d8b98c50dd0a7553310e1d245451abbade3e522386c61b13cad06fc37dd34694f1736c73636210989428c1ad6651828f77f81ef0f26ac98054cca421fb8a3d903322f1fd032f9ea4e29a6de0febe0699b7ef2ce960b41660e0b7a7a2a888d90bfd1a909e2da696e3ab3b206e677431d10d1ef71fc700f3215b4a53324cb13d7de32543815e76717dc236f4ea471c54526c5896af10922dff42a4ca67962bd9b8c11c2c922c437ab5c01a4c52be90600c0cf91519b66b6fa19f8f0ad57aaa5f184616188b714666773150ca7b267b84b38a6c02556a499927fa445b9a4db4f7ce2ed2ba2e7fe2fd8c4c72846e770e1b6ea7301df651e9e327fd0795c43db1e10a7ec88d4851b798f964742c192e79a2371a9c8d132293b439244004fbfa29aa648c61ed9f38fd079c90952e545d5ea352c7779c44c6875853e7bdd5f0ee4da7fc47b0f1830f39d81269263d84d5925d91abc6876a1e0215b56006fc95e119163dd8a2e3c0bc6273140e34556fda1801df0b5f69bae2257abf8e66dc155e8d7baa2e584840f53dc178d9656abfba0f0b8db6c26787f3b92d4a3722763963e5f0a823f4d78a86e361262fc3e09f67793531866147b622614cdf223f186a008b3dd58ae8e30495daf87389c131c10fcd6ae83df588a40d9150a3ad65a7e09dbd7d6567f9f706d1dd43dad8b72004e45dd252e638d7dad767b9d22de1ecef46223af2bbbfade3028fb44a3827cd7acf838076d1c7ea2f143081679cd198259c818711ed626d2c0a9e47c47f7e1d87f946c0ff6be73b17f62ec538c5426ca200a8289c75784022c76a3f476e4d56e1e27669127ac73b07a049beb55195a0e0c484ed85e83214ab38d44f581849096f5700e3587b43d57ee07d8f2e46cab7bf15dc1ef9a4a92d9c8cb7ac785482d2a4890df9eaa92ea3405dc1e4a93e6bcdfa273b0e6724f58ff1791f5bee5913320a0a3a36c17b0d3a61d2124eedd00840015def12c333b5d4d6552220ae4da6b05d540a1962654f86520358e0924fdfd30288602e68782f8fe6bf1d80036bb8a5c362c2f765ed23e382e96eb73c1f189b2c2b77b7dfec1b81b6f76f9abc75f04893abfbf3cc7f31a8885f3e7df4170a446b61e62cf4e91390ad29e52709e1b14bb1abe9bd43f4b90601262859defdc7edea3541dcb5dfda56ed84e94c3f9ac46f3fc1e2fbc0bf3ed5001904a7b24c50a6cc0ff763b30149c19b33950093a7d739d931d3b01117770a1c2e1557ec7ad0a98efba74138e83d20c2a0a9abeb0c3e6878c58a42e4578dbdb55e1ae3dba5ccebb85b2b5a69c3860ba209d67e9cbd71e61fdfce3d6fcc4432634bb0248743f92e21e44934dba2243e9df154f79b0f388da97c8b445a5b3aa52439ccef9524291a585ec5a638463a00905c1174a3277d44e16e90c66983973e0fa7b400a4345cf8352a4770c3d3339abb946dc1c8fd3412fa0786eea906876901978a2a764cbd11e1b816f48020ae11c707562bc9d3bb46966097a255a2b0e45679d32913a2b57f72a9f2819d2f8016f9a7c1a1e9159e3c1f0d7e6acbef1ac0e1b8df0c03a2013ba27bf58af836627f15562c937e4a9ef7ba19853b38c80f8538788ec8f95af578fe789238b2850d6652c66f925529b63885f7ff880212e0afdefbb9d84d6cd882ea1c5cfb9d8bc4ba48b14c67842eb7b0dbd6b996138126756dc07cf8ff0938b1273e14caf140d69fc8137c9b8c2286419d7a996160a4d2adc679cfda037bc702b7f4995a4620575aefd56700d896646dae0cbd5067fe14c4eba96eb92566e1e3188b88e4b4220961daf03b3417f150cae527d3d378b803eed2b51abd76823b19359f0a8075e1a259ae0eebd198dbe8297b17b6e5a7a59ca3eb631562264d23cc247a17b31bed3cfd00ad0e822738b218dfe08597cdb3a74faa6376919aef83625ea712098c02cc212f76ac5c0b3e9c9514a8732395d061256da6f893bc755492f27764cded3f6ff6c4f8b90838985ff529752ffd5ae4b64bafb8ae631819b6f01170e0b88094cbdcf46da4b4a7e68faac8ea5aebbdc0bf428802dc71bfce0d0dca99fb2702bcbb8408e05867d43d923ce49414e7ef1c1f4bd4a422d7f76bb1cc51e98f3e99c060787e20175db826fc727076b11728043fc48d83b54ca176931406a621537ddae90647a8bbc4724cae44d0e6d259136506f3ab1ea8ac282de983256c892ec06087188a2e6d794e82c73a88d8e4a3e7141f5608fa6c6e032088d06b9ee1725d0840644bfdee844254e64a1b93f5cfa121deb0495ee19eae9c61bc20016aac8a5f9e5cb89967abe78b796c1b21d991e4febf49cb335edc59988c2b02f3ac43680a833705302e84a4b4a526ab6926da91486dfd7bf591521a3e3e5b0b4c699f12056337bf1dc705e68a687c70a3d32de936bf8a16f21c9e4c615c7c2ae8799c1580bf8ee86237e3fe89d8ba60e93ce8b974c6eddd0beeac88c90b1cdd646124d708d43826c64bd5b3d5b595f5c138d9e3f67c2ec20141b4ddc6d78fb4e5cc74b44d1dba9f41df372febe869b61cc3bb369681bf4f7a8dde1fd915ac7abb630b863ffd0bc07167ed31d595f16c13cd31c78c8b5f7f6a1e968d999c6bcea7ea1be34f0134d47ee85f475d07343a4b285ea7175ea6e09c3312b7df4f0a907d7f0d978270bf4cb0b71ed28a6d7486e69fbc9f24c39728009b190e527cb6e5cec1231773efb671b552de3078bd734ec3ae7d1944d640185c811f14e763f578dbd6e80b47897f84b6794f5d71fd6b5b89b4f837c790bedb6e426be87712b9e44044c21c07bee72de3958915856063fcb66db0f4e88831c2a41d7928b5e591dc501edb4740f58bc151c0f53ccea45725fe3f675aa409ad9ffdbb18fc4e8c155d123bff3a8b4e7fcffb4b55bcc501769636670c78e9d8e2e9a9c5a7191b4533b494e9e13b250479f061704c59e032db4fc5c9e622008e61105ff79854706c8e71aab1cf9b1b28e5645c2bd7ead8b8ff427f8205020cf551e98e2f33f41048e40611ae7fc7cc6efe6b9695c0d5d80ce7c4be36d384f17abf129cc2aaac1a9116efe6879a7385b2979eb7859017beb95852801f59c714d7f0b365307af1bb5ba56101a9fac642e859405d61a5079c70481efd15602a9d0bf65516d8ebb47d57431b958122dab5102aa2a5fdc592929afe29f3d8204b3f8266979601c3f9176363b7e9f37322c87ba0b57f34b2d9627ba1b837e9be20a4240b3fa53993b1b768a56a1c7b9effebbbc1412d724c386bb0a47f137dc4584a9278324e4b1ecd005beb574325b03a65eda318f2960c498732843ac2b5043753fba00ebb0fa87dc149b2d8adf59ee6769c1055e0896fbd52eea046a177b01da575b19469ac33c2359cd5fcf4944896053c4cf1539e1e9809912c1f16c82339f4b27e071b97f9ff9a014ef0e6ae91b54cac7077f5771743222fa2989233c8b1e61c11b6d50c73729b849103bed8065ba8f4d7b9629450eb5209794f7a9d145f26d043a1eabfdeb548058f46df999db3fdb348f3e8fe5227c112d54c48a81ca5fef15e3b75fcc01425f4ea680fb69198f22f08c6fb947926e1964229457756cfc9d00cc249fe562cd8c92773ef8b040ab8b13fd14941640fba8586ec92f37be9c2394b98a0b8de2dc57ce2a799c9c998f2f8715cbee8d4c0424c631251b4d8da3e122b3e97c832cb3e0f61bfcf729eccc503589769681cbc7c154c9dd2db4a5e5f29257e53f77020fefabc1cc6f6eb1cb61f77f1084323037c6f41c4ec09f90d49be70acf58eae8345b34cd997ebe3b3b3e8f2ba892b24c492543e1df39d6a266b8bbeb246fbe0308334fc74297740437c7fa3c170973811af7d8a0bb5d1cfabe901b820a9d501121c62ff660ae9b41ce340a42b55e153301be29740f461cd28f507cb4906fa756140bbe00cb3103add98fedd46b162199ba285076e252543e3f8f22b2daf192b82dd12504f27bd7b6830ea1aceb56b411b6d20b650c8fbe793307883bcabaf25baa5d91d116bf51ac48ebaa614de7552ce079195207dcf699550744e21c320e24e7862df101f304bb79801e9e75089fe0154c3a94463decc7c007c18659b3e168bded6e39d22bea77efafca652c99e2546d0df0e882bb5d4c167e15d0b18430c7e1625c31846ef6c20d5f8d071f567632ebfa0709e3fea23f34fc25bf725c7bb32781344082072246307888ecf1ab4459178d287a77a7a3d9e2cbdd755cc481a717e761b5df557182ffcf0c6cdea09deeeaf49b79943fa9f58fa11b221e28d0cd4588b9616aa011ccc31ec6931c25ce588e0380be294fd1c8be246350e7e17ab7cbbc170ce91494ee85ebaef32ce18abadd30f0b4fed68bcd8c2287b05bdee7b17a213af58b1443486c61d7c9f59f2434eda7f44b3cff74e034c6fb0d046c9c2b1a696cbf8d891a504db1dad55533a3bf2eefdafedbe0862a2473bb368e072c85c865115839874634fc18951153c58332d6701f97fb4c040fb3ae65aaf4e0549d0c5ed09ee09943edb9cacc2e368b5b76681a980feb702bf24c54363f472ce638ec19ede692caa6addf7888b39c79e23e653601dfa5299585355c0c96c06d032d6fa375ca6c840ca83a3fb7a0ec772600e79abe19e243a86797553ed4cdd1c5383b2aa2b8b0bfbe605450bd95b26d9e7d16c834317250e009814f6558f37a74006f6518413ba726fc1f5987f3c7d07bd41eed6f3facb8aad871c4b2cc57a164f1d6509cf4e0249feecce75b3d2d41cde77cae30272506dc14069ce362cc1af550bdf63be34c91415a946d31f85bcafb91b54be63231805674553a63f150b94d2ca6088dddee96d267f14f247da9b2cced9e3ed56f24846d47b3565d5ec0a4fda107fbdd9f4968b786e4dd87a990528f0d5cce1b515cf824be06f2529f3c6376a894ebcd34b2a26ad2d952c1a88961aeca5abd2dd69297330352ab6e8d231097e9da75d8afea61459bc4dbdc5944c24f5c08fbc4b3c8d96ea7e7f7237ec80ec73d2d9c79c767bd958f4c27b58e0f90fb672b3c945980df8287a0127ef6d81d7dc0c26ceb653b7d935b4b8ffe600a1c8ce8895f4baf17985d7d0b85305c6cbcb0f59ed533dd6c277aac408bdd564f3aca351ed39c580ef2849d3aa9bfc7589e6d49d4e5180be8e2e6a35dee31d5dafc7bd91867fb570aa26990c936bc6ea8eeac77cb6c4f47c5662a62dd919be38b6c354cd7eb033edf9b34be2431729c035906f8043bfb21c594c993fbce3b66253032ddbf9eccfecd084c3ab39c4ba1a640fd6bf4fa96beb300af24e3c3b331f17a091973599e4f401cd675af8d6a8faa52059592d4755e661472a125640e3626786473bbe883bb4262ed0fc51deba55f904e0f4ace9b703400921381443c0c77067cb5a6cb325a56168a74f13ceaeb78a7c704d790de2f664b68765d37bdc096f0f7cdfb62e73701f7f59ace59c97d1707ad6931d4d9460dc15137516eb44200f72effb1a3e0a66e443e48daeac5ea9e55feac1488d672c268f227b0a5d706a8f2c915921f05d1fa5e30fb14e7860d4a1c7c5575c3f81f7ce38e611daa5199bc78f5094551398bf10733f48a773e63ebea8e880939d256533e74225fe299aff49ba67859872363af5a15beea1b7366e546c48e3186ae87005dc7ed07f9f0ff171c94aa1a67e5d7691505a1f1f32d4af083e61e8b8efe06d95448589b8dc892d0cdaf429ec2992fcc001b222ed86229a6e181a506560612b4e464bcb5625f4f8d02d65af4988fb974f34146b9fa249f578b518e40f83e65484ddeb3cae7a50adbd01a9dab1bca6d4f21697b22b5936f43b065b2e375f3fc712c1ac3b08703e11bf81ec4cf066a844904d9cde1b0ba27b50c1fa0954145063d83c360be5837afddd10d0021a8a221c2fb258d639c91f47994d75965a566dcca97d9c7e400e1ab48289a0f54f85546344fe50914e8fb58b7c7e9644b79e01c2e9d859efe09481759eb806df6d5663b1fac9271f762388cd3e5ce11d1b17e96df3e6a3652b71c8ed169eee35d314632db884aac9bebb60491c3fa1770cccc7b942b74a4a3f2292417fa427d49a101af7843984130f74ba28387b19d76b39f3844d10fd80dcf37759b2e0d261ee53447be419fc6e5ed4ea4548e3180e3a8eb44ee0b78d9594ec203811462e7c38645d7978b9d7640a813d72688f6626ec605f45311f66e437e1d32b447ee99bc2232ee8d6c53578a09788605ee97de8b869472c4bf0b30eb6d0b057f0fc74ee7089bddb91b9130e46d05e1e8e1bd2393fe61fbf08410ccf05f9fef1e24376826ea1cdd0edbb7b02729d68acca2428cd65e04b4ab5a976fcee154b40b0fc92fab747947b03f0495892a039dda853f374a7f67ce2e48ac26d8eeb1e14bb8563cb069a8ded7835205276eb03d4c254b1327dd493f17960d4e462af88c7cc8606b9ad20fc1ab7213480b3c448ba1f3eb455a266bb5869ee8e1d3375e08e359c18223ebbafc2f7e90d0dfc422e2018f8317cc0b2df9b2c48b50a32283ce029d82b6cff4f49a422d104e9594617c10e2b57575661ec1d289c3d4eaf90c422dabb4d50e9559f17bf98a9ab5bd0de2b8afa11ecb604f1d2b9b7612cfe2ccd852aead1ebba5d46d4ce1dbb952a45bc7f4a38a55b9d8b9b6d3cd319a1c2fb98b54e759de694a75d34b726a5be3aa869b1615b0360b655cdd653498eac2d09f27b050af6b5227db4d2866cf22c39692c94c2520269f2e7692ad6143f25a7a31036025515d44845367ffc039ea79ffcfb5668a53465dd37ad3aa74fdd93d857e50fa6aa374febfa976fb016f9fedbc36460c0b17f6fb18adcdf2695d9a6cc79856f28990aea4dd5db01b8b42544ead796eff9182a702fbdd22f208e9c9cd13ade2bce58ad73543dcffb42527c530ea362fed4f95a9aab2fd4efa127864ed226974046e19415f57e13730abfc10127231428f8efc23002eb3aec923d9af40d44496e1b5390f8ee2cae8b6b6d0eb8c2ad8c25c7645e7c7a97b61f8ffd05fc8efe30ec523f4e4bb0260e84787448315c7b5097caa383e314618c31aeaad4dad49ce55ff3bc8d0611a566d4684d65b858a8b3865b9eebedfa32cc4330de2d912cb03751ded5a524e2850ddc7be618f824aa3a4e076898c8e3bff59c3acc68f6123b690fec67f36f983cd3808082b62ab88fa24170619ff801ecd4854f80bad8292cc1ca86fd49f6f11a20cc6a11f928d2eafb15db47bfc072db0c501f03475139fcaf1f14d366369c7c134cb98dad818666f473d0b736e09773733e3d3079a4b3b9fb751455c4c711e24f6c18c9538abd1a79d1e7728f71e18076120b764381e9576adc50ace257764aff7d4cd59ca432405f1f55a52935ccad98633a3278fde193cdceb7c682c0942f0ac1609499f1ea31fa31aecd738531f1d134d336f9322e737011853232a9e1b60c7a191a67e23fbdd2417bea1cbe81803d1a3096bce63a025eb1be5646472a2728b3eb789c2ee76b4ce608c026711cfe7b82e2a7af5a546e26c5a60136fdb22dbcd24f950ff4c250b89da7ab79f227a9dc7340893e2e701a8d9c1c5be4b6f7a8084968ca96deea16e67726683f8e957e7d8b4bcd00716f6629023d35293fe07e4d8752093f66dc6a864a60681a29a3986e8c82c45fdb30865d44970101c4151bc29f407841aff73f462db8f0d889bb0c94203259215f8433272062a4fd34ea1cd956b3c8054a6185a47093f74b362a7e2f8e20ce0f0ae44a14aa7017570fbee6a2050e2a2514ef00b38a856c2c145e345d183d0c4e3a40fc74b36f52474666e493686662e6c8316879f118286f90daa9aaf504ad6e83d0359c2cce2213ee2441c67f69abb11bcc91144a97703811d58c41b652ef23e2ef67b697287dcb383e4b97c4f394afb353859662aa5ab5fb7992104021d9812cebb06565933d54e6af7b6fd5c7836e3dc18369e0ce14999d715c14ea3d2d71a9a8e9b43c1816a1b5621c93d88a5258e972d140994a0e8e385290e7db6ed41fc280156f0472f9bd170bf7a276f2bd3e9ebeb5d2ea5672ea6e32918f31348b5a52a647779f96ae93b091fee2f289700c615620d8e8b0cc085876db897f516dfca118d8aaae0eacf1257896cdc2dfb0e4ba48475441ca814444e41134d77897934e7f975fa340b217a2f005a6714b87b7b902ebc3209b840e5027f02fdf51436fd2e2efb757581ecb67700428b1cd61febd7f9ca424a34515c068ee2a8b16f236b0cc0855f2d45d21c2709ae7aaeb44f8557a08731e6efe9e1cad570ef3d769a9f78cafdf01f18fc09e0bd8f6bfaf52992b0a26dd2a581931c32f39267716164d44bcb1859fd7f03c0bee619d324a356243c9392a747749f5443cf0790bc84fbad5691fa638356d6172c9da95f8d3f5096e4c2f8c1240fcd590dd369fe40ebc92f723a1910088c72f6aeeafcd4f36fe7b711e1a8d0771c36da2fa3c3a358738ff620afaad71a143016795a8867d2c20853ed09fbc48386c25fece9e9894c14b1ed64668a4ecadc552b437e40a955e83111c46f902a53a9a4efc242ed62220474c8898af12694a740676dbf0fb6e6474fced25ea8e09b318aea18f7abac8d99d8a94097fbaf07a39502cf979608d903b8c1313d51c4778e45d753aadeac21a97d64368d1a9c23f745428fdcd7f16e64053c35dda0ac94f6dc1499618dcd94c624da8b77d644dd7ba12e121e1acd26bd2060d9893e0bbe3947b04ae03bc9ecbfaa2dcecfd7af75fb3eaeb767ca4bc934cd9e5e8ce48fbc6bcdb5e396318a8cc86510cba9488e1cd0da20e9af411a691281bc1a52fa704e46ec11a62cbb183d06f24bc89154e110aa0871ee9928de63af4c3881897a9adb55a4d555471e22020566662687c726536d664c26c3c15dc7924196ad5048cf0889ef1d1bdf62637c51cfb9763d9a34277e389a27765951a2cd28307fa0fbe94aae821eae38104e24678da4a92bf004a33b2115454927c57aa4f3f818d78ef649c740eac5bf39c8de4f4ea25ac6d59c2366642143c525330155f91d0b5f8cee2516d6f07e97104befb9fb0c6667ea83d6dc8cb42f047f54a58f5ebcb2d5befca2a47b95c26ecb74e60523acd86b0bca341d495485b9cf167f76cb8a9fdf83288db65a7b16ac1aaf6c43867207fa187a350b4e6fcc0a62cdac708a559350a43114b0d35c7d339ba6a43a0deed1d6a47dc050ba22fad4fafcb409e730b62c51b96bc3ecb488daed1ffc81c38b657d016d8b524c5a551006eb7c9746223a5d113c3665859f8857b5b0309fe61c0158968b518724cad60ffd4c90f7a02eb35b1206cfcd399120548c5e5b46167fd96b08f9a49c4ba635be8f70d5a71891023b99408e701e9e293c94f51c2038ff963b492a4239326cac974f77fe01fb75dfd75c7d8e3266131f2e62ffd24c61b7424be0b5180c77d4da03bf68daf293ea8444c3f765afb85c0526abcd3a4a6b8f4421339e8d7a84aa6fd57d73be16f4cf2ddd49514f3618090240fb21e0735e640d999fb5283aebe1300d07b3ec538c8d10b043d93b3c6232fe1e411716453946c7b561034b199effb7f28317b46b0a55fb14a08640f9a2d233650b3caa2fcd80d6761a8b50bb615739205fc54c045eefc9688478be9ba1247d29404b6798a9a5b56c2af57c05677a87d37dca42c1b38e2b324b813cf6bc9d4aafdd305bb68ff36113e1d4fcf044b403f6dfc7396d4df2a636988c01dac5cbbfa10afc637794449e3240479bb4a23ec0bee53b9c8f640bf7b2ac7df058573f8a05b352e12b80b39b585b75011137931a4f63a0afa23efe4a5b73921569f51da0cc01d9ec95a9834c4d4ac3f7df9ec8eb74ed6b0b2212e836746832aca0f49f91b59e5cca2333e036e8c633cd008ddca0351d6f971c41b2c885725921f07eabf07e2514d63c405e270d622263992788b511fbc4cfbc8053f2dc9227e268f5db42dfce7193b4cba6c315bdbc31c6affdccbf55687e108ed4a866d8044e4bb25f6c394eabf971d54b16c523646cc031f3a5c065e870c536abe437bd46893d9f3a0faa7f26bbca29b8ad6b0c0c387c299a62c0397d679d3fa13fc61750db88786625d80497fc00081de07f1c42e1184c25025ce255df8b52ec4fad7161fdadced2fe14d23e95f74c62dee3f418bc195af7fdc17221603abeccff9e3274446abab24395165ebd246e11c44b5a99707e049e83bfc99e3dc1e4904dc8a76b3ca57bd363ae7b0787ebd3a2aa6343d575d09ffa35160204ff1b99ffa0525af7a1979e0c0ac2bd7448bde232d6db3eca0ae987ea7802ba040d5c089a1e2e84314f25dcf6f6a03c25f650a079a1296387e59ff8eb9d6f395659f74518a26ab96573cbbd504a002459612ea502b62f1da4c5865f9022ed513c19f10a83a41457a4c9fcf95a404712772041989ce4b39b3c95b5e345b5976e989dcc2098877ab2868dd077b73d1281d1b6e8032eab12233c8814d5d0e23bb86565dd5e4ab450ac17d8329f777d7b9d408717fb2f5225910b7dba7efdd0490f9cdb8c0f43b19e954050d9cb13dd88fc860534d22d531db651fbb0e317d6adb35d78496afc7e0c76516139b3fda7dec1a0b7b0beaeda910c42306f4bdda4d398b94a669a104ba907224d0523a2eb2fc05236a2f6243039c8786c193867c0cadac2c4a349f9576499cec68e7146a7dffa8dd31515c3b31e23705f7978b2751a3df818500cecea5111bb72b672086d33993c6c0898eec3f8568e307ebbb9cacd00c605727341d75df731350a76987be4c0bf15dd670d287d5a4f253c3acaf360a9253d0b46994cd481939fbc9f3f1ce6ffb178baf9292db597fdd0218891a1db1d6c931052d345981e5ea5a8cd32861c9f732b32eb1c84f4cb4b9f655b4b0ab5c2fb054560fac7bff5881b3d8518f5b0a60f2dc063ac88a63edb20545686279bb38b327184c69faa6c8bd390277d2979b3283893f7fd72227227065a972f2ec73ecd354021ec27b6c3ae18ac9fcc3e2ec26d6a0ff72f66e4448c9fc9cdcfec72d2e77a71efec9a8a96eaad34ec7940ca7d9529f66509cd61470ae335dffec245bd08c2413d314f257f8cd5010b234c2fe9d039f18e92bebc9d06e9e2da77a4c95a7f5318c63f0b054a5098026b89e01d4b6404b58c1acc1f8400f3b471670d3fcc4711c9d6dcef815f925d242716143616d9a0203b358a5ed3bd8033d8a5745c4db56d490bdcd8660080223993064c3a042910bda5d7cb9c22e9f4ff29f581d3b6f3838e5af2cf52b1ae43a76ed2316738922f7582b6ef318b87edffd9ae81bca13d5bcff0895f8182cbdcfc44d00b2bbde20dcc15446c6d87ae856f30accff5c08e08139dcf094ad4b40f29d6e76c7b31944a904191647761dbe04e100b162e9b618e60a3f307cf23fcae9caa45f02795f18d36adc39f55a64b6b3a5e00f43b1754172d56062161f9150b1821b15c02358fd72000f6bfb81d17f7a5f7e107c27bfa8b6a21194924933c966de9465dcfc3ba0adb9f7d09b4fb5165cb8d99c4184d91abb22c0bafb6a8a78b3cb4cbbfbacd98ac9097f2a895496662f604b9ceed9f6917071fd6f756a443586fbe1c2d48b672c29f7207fbc7e1f73649329bf9513c539705672fa62fb411cc117d757ac6099c7b69d15a6b727f0f8d52ba19b001e3a4f46e607ba95cee4c4fbfaaba730ec3ee85d9f8799d082e5f1ad780e1a6850c8685e0bcc5b0f4bb42099917d71e00bb89c6c20b45269d8966acceb334c76a6196e5c582d0533606f61feb1f94d56a71eae1d29d211560aeb8d217619da1bcd2eec91b700c0c16eada94e59e6357161749c982423fe6a722b0485ffc95e7133c8a9a1971cef93daf4d2b01957def97bf32cb33afeafefd13f3ff99a0e093d41bb6269e50a97f53bb3bfcc5ac9e42e39c4ed8d4d1c864e1a49377eca90888079bd4201503f41389038fb0b52204529e694430d1bd63f15bd401d20fe31deff08024f5daea454bc50ab584cc9e38723fd32bea88a6a939fca8e220e6605d36770302dbada69e8c736aad648995b69acddbec55938d66669cbb924039ca848f1f1ba217ea481736dafcf943b6073c5809dfbbf20f5a0926077bfbdc1092b43f2ff9c403086fda49321b133b8b600f48f22d560f8d7f4934bc190cd9ae23f844bbadb934b6b2fc551bafd959b969872d3a78464dfaca5a2ce13b887f61ffbbe42754cb1e125e63e1004a3f1ede032276ec598f029412de8fdd2f7ead4c4d360d982826f437a12b9d97ad5b9eb0b51ce1fae78b9db6ffab62c6f85655b8d4be889f491b164deb33713421ddb62082cdbb5d46261121efd7e62723f7518eb4fd2e2286ea42c9acce1b9b38f3db2f178f89a2966871a3906b9a783d98771a366f787e0a5dc9d01a434af040e1cd4db2c7d4e23ced788017540d030fb5262a36f3541535cde698bfff17178a4f44a6e3ce77fa5c0437011291c33e25d48b57c5b6d7033decb81fb3fd4354a8c6a191311d916de5ca4cb91fc84bfb87fd6a09f7b3aefaf5e70d73ca4db4df84e853f702830ba6d8505b64a15207fd152a575fceb786e243ce4edbf90268a3656a010ca6c28818b29de4084beb76a702c59f6b6d25ec5f9cb27978423ac93d38777690296c76e34cafb3a7a97a078226205c43682f02aa3a71671f6d8fb51dad85d095c9618d5376e09585bd88542a3141bc6497dae37fd2b74041b294d0a9df41bf39a1917169238e421cbcdf9fa8c85cd52f4e71625a20ebbf41def98dbbccd7ecb85d374d0ce1da08354d334e9f83431f4439c56be0a57ce2822465d361223f49be37954bd96be2270fe0a1c5c16562f25dec82a90e69a1a7e550ad334b3f8d1ae7bd82e3e55d9c1de5ffe87dc5e26c9e165fa3660dfec4eaad6d0626a485ed3ebb9577085e9a851a1c8514da37574dbc46b3a6be718e73102346dff7863b49da181b71a88b8675734156d8ab06afba5bcc09e7b92b447ab106fae8aa6612f7b5dca2407b7a62cd270903b1591ca7e1a12de35feb43d15f14321f423643b8e3d849d5695ba14788eb67d49ca4892b0194da83449cfbb6b0edc03796f7413a2a01b7cacaa5f726fad31a68e6b46b3c27d7b4c56959eb159e9692b0d9c6a69dc14867306dc141ffe945bc02f3937f2630de464df61974f213b342dbf424a836f18ab9cafe12880869051957f0134c2e547ce0a81d271dd56bd848dd3fe39bad6494d28dce2da92756df3eb20f95e40c14bd783b3b6d7fbf4206d9484448cac4149166c96d87507e28d118536476e9b96af413712a6547509c5418aaeef87475057baaf05041074e579fbbb1331f8c34e3c61ff1ef1d90356b8e16104716fed10ba0c38dc11417a60496de2f4e7ce73866188fb94d916ee08ade2a7ef36fcb41f58a4dc14452ac91de93e89c0b9a16e8602ff10a51446ca45be40c57a160630b32a8a16e183339414cad51ccb610fee1d9687e8c336a7e5c506deab91d75819577cd2472614863fc139dd110daf278b7f4b9e319c008af8c009719c9e70eaf76dbc7068bcf93d37d2bb9c587fa386da3e0c7a4cd482755de2108ecd7502e6f904becb27a5de8508df07553a4349fcaf34fc8d61f4b9eb820c145f149d22d3b59a5ff5aa2b315a4f90c24834da8be22d1b5161c2808e124b48493ad31c8b07a648150f917acfbfedfbf4461da14bba34e1230ffc7054b8380c11c4bca2c035f89d3d669e9f05d9abd1acf548b32eed6f6b6da067a1b982e13c74f451f1c5dda767af2b87f732e714eda78b881e1d73c48ee3600fdad19b2c52ca9393513fc36cd8492d6b23ed974cccd30e41335d86000206b54247ce9eaae5afadc630166bd9e713bcf5dc787439d4c0132be1102bcf7209eb1608e0a5a9905d4312f7ea5edbb9f268958466709914931b0d81dc43b3b3423bd2e3370dbbdad7abfc3608b3c3a1edf5d29ae567cd73cbfd22e6f6a67bd57d276817923470c2c81e684a92e3e0af6dc27b1afb914888a70e19798d6e7f80544ac13401e4cfb3fe56e659642b807886596248a7d45ae1cb377146234061001c64113b5d0af4006d80463ccac9d63bc0024abccfc95998e8b03691a04a8fb464085e2a3f831db762496f8f48936c469a971e92777b00d23024f6393cdf869fa3ed89220fbde1fb20890d11253e3eb0e297699a52ddb3a4f792dbb458ef10f0cfee64bc5d750b200f9e80da5ff334f8875e7b027c2bea464d6fca82590e8954bf2d75dc0faa535a6596e822e125cabb8f2b74d8d281758405ae025745e37af5dc795b337fb9e6dc57a2671086f01ef2ada24caf98124270efe6afe0f9833d8f073d29ae6486d2ec6c9ee784a5055599a66ba27bfc471a7209b8c04bf926471ef95dbf814c5d484e1ae5f68e62d0c6728292920db0fb23d44194f3f941a6a98d63373c96239756566f90d0808412db92f25e0cecd0110b75e5c744f0b3c020fe444ea50226bbf7395dbabbf3b05a3b2183d8ee65346ccdbf92cd428f1b813ba833cbde25e87ef4f88a7e186db0255bde8e4059427bb75690be57f97316c4d1e7b9c91a91f0c3ade428b5699acfa430609363dc6eb42a204dcf2aa4edd5cb8bd16d56b9a75364636b33269a26f9c0af949f7694b82ffc60fc3c163e5ab68af54f506301164b076d5cb1907edde082fb313fc6db588669357b5b2c2959213310be09047fb048131ebdbc621a854e831263fe0bd0e3f29e51e2be83bfc264d700adc42c5514b575e87639d8e4acdb9ee34b765aa9dedd2ffe192f71ce52f49bfc112d9e09d7cdf6719fa6a9d47afc7c4036224dd6f85e9a0cafcb299e8d4dd1baa4b7cc84fb4541b2dc065d5ee5c4cba813bab6455aa6633d11765a19c080d8634470a6932ec74ebf95b6799f19d9e3b0ed90ca1348d160bd20f560933d2b2fb0e28ed832fe05d219ca1002028b2eedfe827534ee9a9ecc61af3a78a46c880ad9f402a0cca69dcaba95d43d5c9c65944bbff7c333af4bc2540710f00b816c50797052373de8739a99f617c6dc1e8f70f484fb484d97e2488222f4859a3d63a552b9b9b66c1dae2d18d55ef0347c0a4ef6f671a2279592279e7294fa0b0d60c7d466b2c4ce3e8a973b4688ae291ce3c964ec86cee1eeec0e20226768ace43190615fca45293003fbae87d32ee5454bf12a2077555d2a426b63e7624616d6b8c5df2552638ddf32d32c1f416af039a6980cce3d735b4d213ef8a4545bd96dbfa0ab7e4be8d972e433d5d0f9b5f63e1bb15d0ad1be5ba013eccd0f6a54f4778b0d47a26702a7c28a2b8778a1729b10ee19e6a5c075ae0fc13bc768bc2c279c201caec60e01dc9fb3e680623c3350375fbfa3fc6398a8a88a210cad55dd9d9a45fe8a7e9dfba3fbc4a685fac676af6d4edf81ae7f6c145db4b68df8273c44df27e56eb335b751a2a769d3a38846b0e946fa1ed361c7f31e73849f1ebb0dc178f4f7306001f5cb1e5dcad49a4c2fbc709156f087b88b0d0b79efb61cd17950f81e598122469782a109d7cfb60b37acc29fe0ac799669c5d64810280efa4511d62d48ea221e9bc0701697eb2758c4d1e5e02b222501f6b47bd6ce0d0d48db11a458b29ba70bbcb3c5540fa2fa4502e52e38cecdcc1a39415e1ac04610b93e3b12a9bd72917ee35d4781ece97f8fe088d4e4040e57ac1725af9087b10fd522d4525951d18e3a5e5d80b0191b12fa9e64b6b1b0998e3b903da114a08cc15704704dad742e9498b283a2e169545402fda060f1fc33dedf1f93e90143b77f345650faef52bf2f938698b1559e47fa6ae258eb6da45fb7cdf137149e4d09d5c3d46137797b3e5f898429fdd6e4d10e72beaa7b414f6b95c547e4af94c94cfadccc1cf0930b083d100db8a68e2dabd69df694a46adcf555ac342007c79107fa256cddc342e2b60e5936628f6a463d18b9c9105d671dc7111f3df157a6d35897527e44e5bcb439e19c394b2511df104e6d81cc6eb8dcc6e059e05ca8ba97ba1506a33ee3a340b7e8c86e9003171bf501b9ec6cf8ea445dd5015deaef4d540cf2e57d171657f93becbc86bb55c9a76db8d69700a05258160c63bbd46740c30191da934e6e83a3de96ce25fdcf817a271b348173a320cf46cf925502a7b30d71f7a983942ec01247292dab9c067fa872b64e0ede57da71186a09b09e28233c6db2fb1033ee5e569c64a2f03e22d02e07622f098c60343a4756edc6a33ed66830949fdabbb1f43405496b65ca0b292724defe307cdcfd5b0ddefb2e2f02cad04524c111395955250962cc5a9618727b6517d0b223f72ce27bbdadf23201b165b21362d56ae715ec499aca99fd6ac13a01b1c5a3140650bbeead529a03c6911cda299d9f50cac04413aebf8ef8dac449223e8f53bb259acd42d668c5d151b1ee7a4255c9d2c3bbab8a33d93dbc56d1a5f76680b322237bdaddc5ae61387fd605ad339b5bf00ade65214ff53dc8385cc43cf00f886f6514aaa84b77b6a6c4b8fd5c7a8a252abc61e20b58d23b11bb6b6e3e24c7fba11cd48a8f1c9f5a282530d0016222b3eee330dff760467021f91eb5f19799422811db682dc8cde07d68b5af28d1d2bade820458769a0671bd5a103fe187ae9e281879836b0c23d76c8fe97e7235b84a0bda31f3040b8fa39e03c5496d8be239a5e4877b78ec6ea7a614ab7e852c39847e78d160716c792d0201fad420e5729ae434eab0b48083c1583832fc010913a98cbb9c745f46424deccd1052d5060e0fc50eb751bb224678ee13256d7ab64a4a64d2a84caa1e30604b6198f64f59dfb0633adf1aa610f4032fbac05452b1a17348d50fa81a8364bf7e57b87c216242e0168a76273069cefec39a3aba150d19fed853a79cd68907b2dd5814310f9c2f2f20ed0a4c0c2594d236ebcb9804bb3e642f702c8472b3855c02c0c8b3859941de06c69fab410f3649cc1352fb6b54b7be4c8555c68908de0de329f334fb5d67e896de21d01c081d04e4c74288956ff8b3d9bc6fea0bad3e526fc2b95fa61a5f836c77b2d3bf6da33f6234f2588964443ca54f76f3dc56142ff14c8dc9925dc83dd82ca3afd39d710ddc06a6abcd101fb46dc9fa276414327e8f93e5b13a8589d61abe299f0fa862e8cfc5abd78b19598c239c1b70e357b963c5c24fb3ab7e23429c0469ebbd3089d1242afe74437e55a870f0e940832a206a34324a247303b24f5cb53848cd7d9732692ef1063dcbe5c8c4d335a82d5d99cad7f795ea506ef41786575987d323ebab5bd952fd134da5c877a555cad806ad0b6cea4caf55e1c1ec4627a0f23b86f86386314d7e34eb486d1716d255a7cb36b522e0fb1fedc403411cf3903dcf93ffe810d3edccd77605aeab1226a054bb58fc3f293612c4bfde7e0ff5a227b5095b92651ccc0bd1bd5d2af5bd05ac026781b1595ec69080bc57b05a8de00450e3703e46444de570e73eeeb8ac1c2bc8d7c18156486d5e9343b56d8a1cc5abe08ebeddf44248b87cd8f23898835fa4befec85d9207efd0d4650483e1c0812acd54aebda93e1d3af19eb29421e6fa025dcae46f593665714392a39894598fff915bd407ecd8b9285614ca6c0f6b62fb8e7e391947604852a3fc11769e9dc8665ed3cd0c09808b75818753aad9a41540285bde82da37256c4e6b772d019429c02d2bb1b86b4151832de3765382b49cf560d43da40ddcd3936542cf44aeb9b9d59c051779c3f192fd1c792733244d6027c9eb7ea70eb38291108c64e89dee5ceae658661c0ef2696c4efc79501061a2911585983c7100157bd2731f03d2197fce3a72a565a283d6f4d9646df8dc1d1fedb932e7b38503718f6f569c733218a838af580194534c54b10b3b95da68cc8a10f16e53c12f86a943e7874935503cc2abd6a98a5a12421f978069261e8d2572c5731031b03888a006c1aec8d72463e8d6afd7ec8c6ed11a668036d0be5c8dad32be2e96a2b25379183e611511355048e82401063e430ac79fa8fbbd3a4ab7c1bb2bacd8f37f1ac52bbe535cf034ad8247de5d5196ac5fb9441219e795feaf9df5b6a25a1ccf7eb59bcffccaa9d531285686e092460e992fc3dbbe3f9c9654cc1ca2ae92699781557bd2cfaf3960936a73b3996f3e134daeb21940423e5a2fe3d6f70c29048a6222d1c93cbb14de11d7766de9a288093b1d05e7e7a1ece311a2fccee8604814ff911df72cffefb05cce4dcc7d858a63be9ffa2865fb728e8dcec723e22904128c2fb40ea07579ac0fe024ec49553cb2e4a0bb8e3b3528e0ba79b294fbad31a39cb1864b068965c66233daeb9bfff60806237597569236c8d128f35a43ba4cf81dc4c9ea2aff7e9c4725ef5d26ea11ad5b644b3105bc09871118641e453d7a92bc80c44d01354cc84caf4de3936062620fe7f81339d2d7548e1ddb33c5e5c380dc6ec3bfdf107d63f7e0947074d753de2140adc7c99340a5cd259e1f61ccc24ee95066e559a077e205fe662c9998fe070d0d4b1e0e5b978d80a6aad380f9618354d82216cba04ca55b301473e5a4087cd9fccb8769ab095f31394d83d95c47ceaf5e3da3a1e5593ea3abf5aa1ef0ae77070992a7df12325c9a8d8c776320e8e1db351efa4a64a139a799cd19ea5f338ea7784df342756bf5cf3bcf945b2769aff24e6b510da48411f29f4bae1476c8f8b86b5b99e414f71d3ad8fdaf5b703936cf89a6edcf420d6edd4cdccd4b2ec6b709072d5661fe1d7d3b43829785744e00dbf742a355cf9eec55fdcfbeb404da52090627ae74d0e41bb8a8a25756f5d28e8942779b5e4cf081c965f02fd5dccdccd2be71458506567b2d108dd0f198877e9c06216566abca3b911a98c5061321742980418432b31c2eed6eca4c5c375d2b8a98611b6f502ae8713cec5626684027a8825e3ba37e70f3de8098c33940fb72e68eebd46cedd38fc2c3e22201251e3e794c4600c23dfea65902b5388bf72f9e68d7e4bb0edc45376e33a819df6365587894722869d7cb69dee9e192fd3de27663999c772406fef0606692c828f26f420b730148b8fe6b5d783e184b91e020c9ae70a6d3c2568174d351b31c2e10fdda72ba36411a8bb38b0138b0a295e9f83cb077eae1d99f3df3a0e3e6376f40508501e2f846ed66c52dbdc11a910b31859081a513c02c5aa05a43ee02c711946c9afeb144a74c6e22c26f7a6aa722fb3a27a6d4fefc2193545a2012ee5c5e1740ba3966be67ea33969ca3684ca6d69a6c57dad743c229af60253e617de85f2f28758d3f024d053199357c73ba98dc802248d6f5a9275f44e1ef7192e76d2a5605eb622cd645380c45db32b9327df9fc03af3677421ef3e629af83d436b4b9d6c285acc2d487013b5efd67fe5346d1ba4e22238232fd21d11ea987b2510156e2ce105d7432dd91e9a6cdb69c2321735e988e7c77ca48cd7356fc0f793288d7c8e949e9b04c5257550f80b3c5fe4a2e00645d03e67a087c9faf7abee7c161fa45a0e12216f1abc8d552677f640cda8b9f8569f6bac23d491040db87c1bf1c3f0adafc07efe7a50d490f93580b0d90f63a609a19683707e48cd7aba1941a480cda06271ae092f84092eb506ad96091a86ddf5466284f220a074b639f98945fc2146b2e052157198403581aa08f47460710fde77301e844e7c3594aaa32adb7c86f6834a6db2d74752313f5cbe1e36ad5cec16d36aabb2737471c634fe5311070fb59a286192518c350c271d86844142b3c0cc377263514319838d847d377130ed94e9073d17336cde3e90479c2e73a2b0494c6ef9e267c905c1c8e70eaafb0182fdc098f68161e48f5aaa114be19cf27ac58ade38dd4befd4230bd6ccb2ecfa528fcc7582b7bbe9a930d5459357da8680a3fe7e7fdc860402577f377afd05bef496fa0fc9a075fb7d5d2879c4a06742df1c751a938656cd1080f57be1848a523e680193649dfce367f02e11de9bb0d1e063e7ad9ffef9bd51d1c039cbf4c6ead4c2ade3a6f68aa2751e24b684bb5abe1480c45a6f121c65b100036076d021675018f04b98139d50e674d595c5ace57b371d244bd93b784e672da23838cdeb4e89e826f19029307f544d23d7e800786134ea092dd881747281acd0e57b039236933756622322f524ed0871da57d7f772a9a335932de34ba639f8b347bb586b5a470d2713086f81b3ed0e73bafc48fc3b711fae2f3bdabcf7d08e3c76b60d6b7960eb4afaca9d449f75e05c64ca55d3d774ccadf42a2649ce06d6c26093cc1f83a77ec68a2ec2a344ad4da8de41191be8d1d9ebe8d6b353a96e176d9e3a1d62492996e8ee4c02b783fac66499929255c930407783ef926f4d85b44e393dc0e257514ef3bf59712ea17112b712df0afb50052dc5076132e9635d16a94e2023f2b15f45731aa3477e7a2b060b3cf741bb7e0afcc982ae534697da902146440dac918457b436abfa930d26bd648ce904960931e7e7bc2ac9dd4929b897e9a49987f1258cfc12a534bb02afd29d71f09b3172737d633024ed81c1f0b6f7ba68f28c46b59e782bb39c28bc62b61ffa6564cea6ce337480eb8f60b6fa749837169cf29cbac4922ea9a35e7c1e7b05c8071fbd516255e471c5b6ba6d945ff5c6a3ac70b03f5202c49a4a6fc0040c21d6d27e4ddec1ec9b5797913201eb0d8b59211cb4be7d22833990496630ff56c576b3ad87b449ce98604ee65a7ed5153a0746ffa0e01d14d6b0c411face3690e441fed8541f80f2e7e6f8ef2f9b7bc170d71ebda2e5d6d645d43105b9986ea06e55fa68eece2e2faf41207a0492bc8b42a44342bca7763560d230e8eadadd88f88edbb2134ec1e9aabc80e1925f1e9358b30f8877773fce06b217b421e7659f6a41a53056b0a2dde45874fea1a92ae709f57cf2956a820947fd68686330025145c00fc01ad750ba562bcbb799faeb0ae0af3310f56c80e985dff708d5da79f4f8b5a03c2f67dfa2a18dc2f2e4e342dac673a7d08dd8303156aa8e1645e99900c951f50e0de6845c02c2453b3eeb3037d2fef212648afd9a5f7a5a756b911f6fc04466b4fc91732f789da1f7f588f000105291dad86a2d6911a8ebbcfd43ea195f41a2ed04d7fe768bacd3825dfeb6e36bec968891895ae46c584cf61e1c38344c647684a8f1decdd5c8c6b40dad296133914cd18bcf13d5cf0c1ea2caa6eb6e16caa69b82e2873b834a3e9a20bbb1d11b8af1ad663777e483e9e869c9cccb36a4d802be225101bffb902036b76c1591fd369fd040482317d93f38fbcfa3be225866ede2e03b25ddfdef393953a37157163bc8fdbc6bb91af4177f4bd2a190c1d5c560931d1ba92603fd22fca68ea005e80a3d241fb41fc17b11132ea4a7094605e8eef52166ca7f903093acb5e0826511dd521b5858fbc9ab1b4d481050ff9cbd40b2b95c835f2e939b8e138be289aa2b6bed21d832c4d653d6c9b4c0a0b14396ca0771b1c3581f0275d6529c5a9bb46d7a7993a3c6f9661ae88f5834714c325d2fa81c3c611169e25f087a0a97b73428cea5cc206ef7efe32385a046b4f674903441e3f49b4d2c95e3caf8c1ac34503cfbd36d55cab4c77f18c81db1588039fcb99d3b3f62c71f0c35565cf5bc7e61c2464778084336e51f8a4c22225b2a188ba3c9002ac8fbcb759072c2b483dd2c7d277f8b56edcdb435f65e9274b11746d90fbeea24f723d0b4f895800a6f61c9c5ba3607ed961bb180f3ab08a63de7ec39957f37390eea6e445abd8d94caf06f92bbdcb68fc98f1a7d2885e33522a4321406d93a4a318d90fd7e13f61e1d784dac35030fea6df8cfd16f3aa4e48afc43083775a3477943485a0c5870e9e5e4f0ac92baf646a2d81d0d28859d83accdcc1758f37488451a1f488a5047432fe05503645a12813413d80e5ea56409fd21ce591c38de64ee53f31191621cbd303f2f19ae6e55149a019dc1b53daf50f0a627ed4fe0c6bf9081ff27cc67c3cfd6b0da316eb2cb603fd649ea5695717a305c63820fd822b4e86c8b7df1eff8590f4efe9d5ad01140f27aecc3d2b151d582fd2c8da07cb2459d7fe0fc16b4b51a55a7aec5c8bcb3220a8e5e2532589b4c7652c09e6d4aff7f91ec10f1208e803f93a208a8697cb1fe60b8b720534918b01b4015fcb8bed98adcc9473a676297f524a9f50e6f5c6f59e9e9cffc738e7a5ea5a5643905f95dff3273640d0524891468717e8b176fc5449327217addf05859d629ad9656b01d5ae79f66ad13b30f43bf0b7de9bd740ebfc33199675f75b3a0c7d31cdd3becb4e226264ec6bba0e2f6c5dd52d8a1e3411faa0d0b66f5aa17334e51ad8b6cdb1fd5515c1de6490ed5f7020a5beb2696139b272f3457a63da959eda0ce82455c0722160713488538faa091f9f7b9c8c6e0647d6880dbfe46c2cf6c1f69f8ed150f95f4d876bf54bcfd6f0dcb7329c1f22feeb105675d0fcde7e2eed243d908e553fa193e50823a00ab179f5662ba6a4dbd3cdc8025c6a1d354e4313f6e20e0e86cc4d34761ec556a9c272bf5b3ab1d7b4599cbd17a3379820da28c4b03660c06a9cff823fc776cfa0849c7ccf830c51b0e645e44f2329ef8bb2de8dc737f6ea1de36e83a4521e69e54d3c82df4f9119b3a5e044f63103d5220ae6fabf406495cd541a0380a9d4f7a818053518de54b85470b9dbeaada5402b949e7cd3c68028c08842dbccec0e876fc9d7cca5cb321a78bfba1421b4bed09eda08e7192de055034c80d7403bbb80faa1bf5ae08a261fa500ee76c6e42cbd68d9de516afaa89d1abe36386e74c7629994fb9ebc4a79838805a69d2885a845b48bcf567008091faad0d9540a8af7a5a68cdef388de85c5a5b9071350b81659784ff00164d515be9ae7f1c51a34cb5d680fc94ba366149dcb0c07354f21c7e73d2814b8d5ca6b92669b8e85df0303009d2dbd0cc7cdce7c5ede5f277a8583b04511978e700c279cbd152cb859d07f536a35ed3d603b740c740eb43ef220a34038b7a2dcd6139b897b73aa3672631d53de013a96474fec88cbb7d6dee87b6f55fe5d106d1f9eb547c201f8d59754c8be657ca76baa53fbcbf4f99b722f80276b6c1c3e4fd34980e53809081baa084a69040228ab30f9b3216c3050884278d9e91627acc4d23be9feb04e37252ce9ae730b823f04a43783b49826d4b616c7ee59dcdec0a671cb26539a569451b91e8e96771fc7cbc5d79c30b4c41014d99554e51eeb7244aa24eba481983ae0de4fb56f3845803af8b38b6a80bff126dc031cd5b40559693270421c60389f5ed5abd19f2d0956eacfd3928627926c6ede17fb5f34836561f71c4711f8cefcd56d2f2873179babe09a5767b4a2fb50396e7008f54eb1
def rareN : ℕ := 34638
/-- Parameters of the block closures: values, how often each occurs, and the choices in the order of the codes. -/
def parV : List ℕ := [42000000, 62000000, 22000000, 21031000, 21021000, 41011000, 52000000, 21041000, 41021000, 61011000, 31021000, 31011000, 32000000, 21011000, 23000000, 51021000, 13000000, 31031000, 11051000, 71011000, 21051000, 22030000, 11041000, 41031000, 51031000, 51011000, 61021000, 22020000, 43030000, 21071000, 121011000, 122000000, 82000000, 11031000, 31020000, 51021002, 81021000, 62020000, 81011000, 152000000, 42030000, 21071001, 31041000, 21081000, 23020000, 44000000, 63000000, 222030000, 23030000, 32030000, 42020000, 22040000, 41041000, 11071000, 33000000]
def parQ : List (ℕ × ℕ) := [(542, 1), (425, 1), (378, 1), (365, 1), (252, 1), (193, 2), (186, 1), (153, 1), (146, 1), (133, 3), (93, 1), (80, 1), (46, 2), (40, 2), (33, 2), (27, 6), (20, 5), (13, 5), (7, 18)]
def parK : ℕ := 0x64ee0b0e2f23660305c438bbe472cf9f4a941f1b3f6711cc5fb93fb291443f0ae08dcf3624bc371dcfae32a338e626f7f90b2d9a4c487b202981883b6ea322ccb97315733d56a61a0c3a3662ee060b39a105abfd3084b864b00036d602d5e5d35f021c818dd20e25b352c7fa8d6f9e545a8d70d014c7a00d9824b3ed1934731a1bf1ed5b3a5bafb45e8dec5f34def4961395091d09d17bd197b184da23d6430a8b7ab78799ac952e96ab97b1d8622d65c722f6013c32a69eb0b235501c2b11f4d2a039ad71a27cd706b5295ddaba90e4184f21f4ff0bcd3f69df822c70ca91b0711f4884408d59cf92d181314cc8f957cfa7d5d92918e70f22ce6a17ef8637e6b8ab4aa9746adebe87ed3791378d4877458ff9f9a64bc0ddb398cf6e45fedae7015c330d8c51eb3c085b9f5ec730f28df3e227aece2fd767f83e78e6a8df64dea005e6a11378b8714f442859bbe9843835cb162ec30bb353ce3a50d1678cea831
def certN : ℕ := 617
def bigF : List ℕ := []
/-- Tables with two open entries that are reached after more than 255 steps. -/
def longF : List ℕ := []
/-- Start tables: number of open entries, code of the table with its first open entry. -/
def starts : List (ℕ × ℕ) := [(6, 154751954255333088207044739), (7, 77371257068165777735286915), (7, 1237940043897083885546373251), (7, 77371547604367346474680451), (7, 77371547603241446567837827), (6, 295149048671479546243), (6, 618970314791738808929108099), (6, 1237940334434428946378670471), (6, 618970314791738808929108103), (6, 295149048671480578435), (6, 1237940334434428946379702403), (6, 295149048671480578439)]
end BB5.Engine

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- All data of the slice, computed once while the file is read. The kernel checks them below. -/
noncomputable def dat : DataP := eval% mkAll dsA dsB dsC dsD dsE dsF starts libP (prU.map fun i => prsP[i]!).toArray libF (unpick (freF.flatMap fun p => List.replicate p.2 p.1).toArray rareN pickF) ((unpick (parQ.flatMap fun p => List.replicate p.2 p.1).toArray certN parK).map fun i => parV.getD i 0) bigF longF
theorem bigs_ok : ∀ c ∈ bigF, RegC c := by
  intro c hc; cases hc

/-! The checks, one kernel run per number. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cC : PLift (∀ k < 60, clK bigF (zK dat) dat k = true) := ⟨by intro k hk; interval_cases k <;> decide +kernel⟩
theorem cert_ok : CertD (zK dat) := clK_ok bigs_ok cC.down (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cP : PLift (∀ k < 300, piK (zK dat) dat k = true) := ⟨by intro k hk; interval_cases k <;> decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cT : PLift (∀ k < 24, taK dsC dsD dat k = true) := ⟨by intro k hk; interval_cases k <;> decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cG : PLift (∀ k < 150, grpK1 dsA dat k = true ∧ grpK2 dsA dat k = true) := ⟨by intro k hk; interval_cases k <;> exact ⟨by decide +kernel, by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cS : PLift (∀ k < 12, ∀ j < 8, SegC dsA (zT dat) k (20 * j) 20 = true) := ⟨by intro k hk; interval_cases k <;> (intro j hj; interval_cases j <;> decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cH : PLift (HighC (zP dat) (haL (zT dat)) (nthD ([], 0) (zC dat).length (zW dat))) := ⟨by decide +kernel⟩
theorem starts_ok : ∀ s ∈ starts, okA (s.1, 1, s.2) :=
  starts_of cert_ok cG.down cP.down cT.down cS.down cH.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end BB5.Engine

namespace BB5.Final
open Turing Turing.BusyBeaver BeaverBound BB5.Late

/-- `1RB0LD_1LC1RD_1LA1LC_---1RE_1RA0RB`, 23554763 steps, cut at checkpoints. -/
def tL : ℕ := 4953039149612
def rL : List Rule := [⟨false,0,rr [(7,0,1)],rr [(7,0,2)],[0,1,1],[0,0,2],9,[],3⟩]
def s0 : CP := ⟨true,3,rn [(3,4,0),(7,1,0)],rn [(6,1,0),(7,254,0),(1,1,0)],372702⟩
set_option maxHeartbeats 0 in
def p0 : PLift (part tL 3 1000 3014 rL cp0 s0 = true) := ⟨by decide +kernel⟩
def s1 : CP := ⟨true,2,rn [(6,274,0),(1,1,0)],rn [(7,278,0),(3,1,0)],1369252⟩
set_option maxHeartbeats 0 in
def p1 : PLift (part tL 3 1000 3014 rL s0 s1 = true) := ⟨by decide +kernel⟩
def s2 : CP := ⟨true,0,rn [(3,584,0),(7,1,0)],rn [(7,252,0),(1,1,0)],3268370⟩
set_option maxHeartbeats 0 in
def p2 : PLift (part tL 3 1000 3014 rL s1 s2 = true) := ⟨by decide +kernel⟩
def s3 : CP := ⟨true,2,rn [(7,771,0),(3,273,0),(7,1,0)],rn [(1,1,0)],5183918⟩
set_option maxHeartbeats 0 in
def p3 : PLift (part tL 3 1000 3014 rL s2 s3 = true) := ⟨by decide +kernel⟩
def s4 : CP := ⟨false,0,rn [(1,1,0)],rn [(7,82,0),(5,1178,0),(3,1,0)],8489990⟩
set_option maxHeartbeats 0 in
def p4 : PLift (part tL 3 1000 3014 rL s3 s4 = true) := ⟨by decide +kernel⟩
def s5 : CP := ⟨true,3,rn [(7,737,0),(5,785,0),(3,1,0)],rn [],10426695⟩
set_option maxHeartbeats 0 in
def p5 : PLift (part tL 3 1000 3014 rL s4 s5 = true) := ⟨by decide +kernel⟩
def s6 : CP := ⟨false,4,rn [],rn [(7,1392,0),(5,392,0),(3,1,0)],15452380⟩
set_option maxHeartbeats 0 in
def p6 : PLift (part tL 3 1000 3014 rL s5 s6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def pE : PLift (last (tabC tL) tL 3 1000 3011 rL s6 23554763 = true) := ⟨by decide +kernel⟩
theorem long_run : ∀ P : MachineOf 5, FitsC tL P → Alive P → RegCert P := by
  have hc : codeOk (tabC tL) tL = true := by decide +kernel
  have hR : chkAll tL 3 1000 rL = true := by decide +kernel
  have h0 : At (tabC tL) 3 cp0 := at_start _
  have h1 := at_next hc hR h0 p0.down
  have h2 := at_next hc hR h1 p1.down
  have h3 := at_next hc hR h2 p2.down
  have h4 := at_next hc hR h3 p3.down
  have h5 := at_next hc hR h4 p4.down
  have h6 := at_next hc hR h5 p5.down
  have h7 := at_next hc hR h6 p6.down
  exact fun P hf ha => dead_alive (last_dead hc hR h7 pE.down) (by decide +kernel) P (matches_tabC hf) ha
/-- Late halters: code, block length, rounds, rules, steps. -/
def lateL : List LateP := [(7231071246281, 5, 2836, [], 14267),
  (79201549568, 4, 1914, [⟨true,2,rn [(11,1,0),(10,0,1)],rr [(1,0,2)],[0,1,1],[0,0,2],6,[],3⟩], 49248),
  (3991414879817, 2, 85, [⟨false,1,rr [(3,0,1)],rn [(1,0,2)],[0,3,1],[0,0,5],34,[(2,2),(2,2),(2,2),(2,2)],10⟩], 14369),
  (10345655252507, 2, 81, [⟨false,1,rr [(3,0,1)],rn [(1,0,2)],[0,3,1],[0,0,5],34,[(2,2),(2,2),(2,2),(2,2)],9⟩], 14369),
  (10352860328798, 4, 1251, [⟨false,3,rr [(14,1,0),(15,0,1)],rr [(15,0,2)],[0,1,1],[0,0,2],12,[],3⟩], 19462),
  (905993179274, 3, 128, [⟨false,0,rn [(3,1,0)],rn [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],90,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨false,1,rn [],rr [(7,0,1),(3,0,2)],[0,1,4],[0,6,1],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],16⟩,⟨false,0,rn [(1,1,0)],rr [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨false,4,rr [(7,0,1)],rn [(5,0,2)],[0,1,1],[0,0,2],5,[],3⟩], 41359),
  (1246398913523, 3, 199, [⟨false,4,rr [(7,0,1)],rn [(5,0,2)],[0,1,1],[0,0,2],5,[],3⟩,⟨false,0,rn [(1,1,0)],rn [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],84,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨true,0,rr [(3,0,1)],rn [(7,0,2),(1,1,0)],[0,3,1],[0,0,6],75,[(3,2),(3,2),(3,2),(3,2),(3,2),(3,2)],16⟩,⟨false,0,rn [(3,1,0)],rr [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],84,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩], 11815075),
  (4953039149423, 3, 161, [⟨true,2,rr [(3,0,1)],rn [(7,0,2)],[0,4,1],[0,1,6],87,[(3,2),(3,2),(3,2),(3,2),(3,2),(3,2)],16⟩,⟨false,0,rn [(1,1,0)],rr [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨false,1,rn [],rr [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],72,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩], 11792681),
  (4915216290062, 3, 167, [⟨true,2,rr [(3,0,1)],rn [(7,0,2)],[0,4,1],[0,1,6],87,[(3,2),(3,2),(3,2),(3,2),(3,2),(3,2)],16⟩,⟨false,0,rn [(1,1,0)],rr [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨false,1,rn [],rr [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],72,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩], 11792695),
  (5444736321116, 3, 179, [⟨true,2,rr [(3,0,1)],rn [(7,0,2)],[0,4,1],[0,1,6],87,[(3,2),(3,2),(3,2),(3,2),(3,2),(3,2)],16⟩,⟨false,0,rn [(1,1,0)],rr [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨false,1,rn [],rr [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],72,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩], 11792723),
  (6802757081030, 3, 176, [⟨false,0,rn [(1,1,0)],rn [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨false,0,rn [(1,1,0)],rr [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],84,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨false,1,rn [],rn [(7,0,1),(3,0,2)],[0,1,4],[0,6,1],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],16⟩], 11798795),
  (6465953505341, 3, 124, [⟨false,0,rn [(3,1,0)],rn [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],90,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨false,1,rn [],rr [(7,0,1),(3,0,2)],[0,1,4],[0,6,1],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],16⟩,⟨false,0,rn [(1,1,0)],rr [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],78,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩], 40805),
  (6806359239590, 3, 197, [⟨false,0,rn [(1,1,0)],rn [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],84,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨true,0,rr [(3,0,1)],rn [(7,0,2),(1,1,0)],[0,3,1],[0,0,6],75,[(3,2),(3,2),(3,2),(3,2),(3,2),(3,2)],16⟩,⟨false,0,rn [(3,1,0)],rr [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],84,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩], 11804895),
  (7033296395756, 3, 203, [⟨false,0,rn [(1,1,0)],rn [(7,0,1),(5,0,2)],[0,1,3],[0,6,0],84,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩,⟨true,0,rr [(3,0,1)],rn [(7,0,2),(1,1,0)],[0,3,1],[0,0,6],75,[(3,2),(3,2),(3,2),(3,2),(3,2),(3,2)],16⟩,⟨false,0,rn [(3,1,0)],rr [(7,0,1),(6,0,2)],[0,1,3],[0,6,0],84,[(3,1),(3,1),(3,1),(3,1),(3,1),(3,1)],13⟩], 11804909),
  (7181671803839, 2, 801, [⟨true,2,rr [(2,1,0),(3,0,1)],rr [(2,0,2)],[0,1,1],[0,0,2],4,[],3⟩], 20491),
  (12096156386630, 2, 118, [⟨true,3,rn [(1,1,0)],rr [(1,0,1),(3,0,2)],[0,1,3],[0,5,0],34,[(2,1),(2,1),(2,1),(2,1)],9⟩], 14964),
  (4005566678744, 2, 817, [⟨true,1,rn [(0,1,0),(1,0,1)],rr [(2,0,2)],[0,1,1],[0,0,2],4,[],3⟩], 21039),
  (13655633512991, 4, 447, [⟨true,2,rr [(7,0,1)],rr [(2,0,2)],[0,2,1],[0,1,2],12,[],5⟩], 9107)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cL : PLift (∀ k < 18, lateI lateL k = true) := ⟨by intro k hk; interval_cases k <;> decide +kernel⟩

/-- Every five-state machine that extends one of the start tables halts in time, has a finite certificate, or extends a table of `openC`. -/
theorem leaf_tree : ∀ c ∈ ([24657641, 28593566, 32677667, 36761768, 40845869, 45124451, 45318932, 45513413, 45707894, 45902375, 46096856, 46291337] : List ℕ), TreeR (n := 5) 47176865 (tabC c) :=
  tree_of BB5.Engine.starts_ok (by decide +kernel)

theorem open_ok (P : MachineOf 5) (alive : Alive P) (hx : ¬ ∃ c ∈ ([2460240730298, 3254435011094, 3254520776879, 3254520777215, 5637361027754, 15168721475594] : List ℕ), FitsC c P) : ∀ c ∈ openC, FitsC c P → RegCert P := by
  intro c hc hf
  have h : ∀ c ∈ openC, c ∈ ([2460240730298, 3254435011094, 3254520776879, 3254520777215, 5637361027754, 15168721475594] : List ℕ) ∨ c = tL ∨ c ∈ lateL.map Prod.fst := by decide +kernel
  rcases h c hc with h | h | h
  · exact absurd ⟨c, h, hf⟩ hx
  · subst h; exact long_run P hf alive
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact late_all cL.down (by decide +kernel) p hp P hf alive
end BB5.Final

theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro P fits hfits hs alive order hx
  obtain ⟨c, hc, hf⟩ := hs
  exact BB5.Final.step_of BB5.Final.leaf_tree (by decide +kernel) ⟨c, hc, (hfits c).mp hf⟩ alive order
    (BB5.Final.open_ok P alive fun ⟨c, hc, h⟩ => hx ⟨c, hc, (hfits c).mpr h⟩)
