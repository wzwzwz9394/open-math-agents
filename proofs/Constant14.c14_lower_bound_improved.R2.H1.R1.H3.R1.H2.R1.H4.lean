import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Util.TermReduce

-- Credit: @aliuyar1234 (four-state proof of Constant14.c14_ge_5.R1.H3, source of the table semantics)
-- Credit: @KevinBigham
-- Credit: @steveDOTdigital (BeaverBound finite-automata BB(3) decider tree from proofs/BusyBeaver.BB_3.lean)
-- Credit: Blanchard et al. (arXiv:2509.12337), BB(5): the search in tree normal form and the deciders whose certificates are checked here

/-!
Five-state, two-symbol Turing machines that start with 1RB: one part of the search tree.

A partial table gives the moves for some pairs of state and scanned symbol: C1 = 0RB means that in state C on symbol 1 the machine writes 0, moves right and
goes to state B. This file covers every machine that extends one of 3 partial tables (about 5.6 million tables in the tree below them). All of them have
A0 = 1RB, B0 = 1LC, and further one of:
- C1 = 1LD, D0 = 1LE or 1RE
- C1 = 1RD

Claim: if such a machine is still running after the number of steps in the hypothesis, then it has a certificate that it never halts:
finite automata for the two half tapes and a set of configurations that is closed under the moves.

Method. The machine runs on the blank tape until it needs a move that its table does not give; then the table is split by the possible values of that move. A table
is settled in one of these ways:
- its run repeats itself, up to a shift, within 63, 127, 255, 1,023, 4,095 or 8,191 steps (many tables run side by side in one large number);
- its run reaches the only missing move early, so the machine halts there, or it has no halting move at all;
- a pair of small automata, or one automaton for one half of the tape, describes a closed set of configurations;
- a finite graph of blocks of cells is closed under running the table through one block;
The certificates are computed while the file is read, by programs that need no proof. The kernel checks every one of them, and the theorems below show that these
checks suffice.
-/

namespace BeaverBound
/-- Codes (base 21) of the tables that the general part leaves open: exceptions of the step, and late halters, which are settled at the end. -/
def openC : List ℕ := []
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
/-! Data of this slice. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Periods that are tried in the lane passes with 1,023, 4,095 and 8,191 steps. -/
def dsD : List ℕ := [75, 102, 54, 96, 46, 58, 84, 76, 72, 62, 44, 60, 52, 80, 39, 50, 33, 41, 43, 37, 94, 56, 64, 35, 55, 106, 59, 49, 90, 48, 57, 68, 61, 63, 67, 70, 71, 78, 66, 65, 77, 74, 69, 31, 88, 81, 85, 82, 73, 86, 110, 91, 42, 95, 45, 89, 87, 92, 100, 97, 79, 93, 53, 98, 104, 118, 101, 116, 123, 107, 135, 47, 124, 128, 143, 114, 206, 111, 108, 51]
def dsE : List ℕ := [156, 148, 192, 132, 112, 300, 128, 172, 232, 152, 130, 110, 284, 216, 162, 202, 140, 240, 282, 248, 174, 237, 276, 168, 106, 136, 176, 205, 102, 104, 121, 161, 257, 122, 249, 159, 98, 126, 80, 115, 114, 234, 298, 81, 393, 99, 82, 145, 73, 129, 285, 134, 170, 118, 113, 69, 180, 193]
def dsF : List ℕ := [318, 222, 183, 180, 304, 249, 348, 229, 233, 460, 234, 240]
/-- The pairs of small automata that are used here. -/
def prU : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40]
/-- Automata for the rare tables: four bits per digit; the first digit is 1, or 2 for the mirror image. -/
def libF : Array ℕ := #[0x14242103210, 0x24242103210, 0x14410443210, 0x23242223210, 0x14412443210, 0x14444143210, 0x21042223210, 0x24410443210, 0x13233143210, 0x11242223210, 0x11333343210, 0x24444143210, 0x21224223210, 0x11224223210, 0x23333431210, 0x13242223210, 0x21242223210, 0x10242223210, 0x14414143210, 0x14444043210, 0x14444103210, 0x24444103210, 0x14412431210, 0x20242223210, 0x12233431210, 0x23240103210, 0x13234103210, 0x11042223210, 0x14430443210, 0x24414143210, 0x24430443210, 0x11233431210, 0x13333403210, 0x14404443210, 0x13333143210, 0x23214223210, 0x12214223210, 0x13133343210, 0x13240403210, 0x24432443210, 0x23232403210, 0x11333433210, 0x24444043210, 0x22233431210, 0x23233143210, 0x12240223210, 0x13033433210, 0x12204223210, 0x14414443210, 0x22314223210, 0x23333432010, 0x22214223210, 0x24141103210, 0x23240223210, 0x14442143210, 0x11333143210, 0x21333343210, 0x14444431210, 0x11214131210, 0x21044223210, 0x13333431210, 0x14442343210, 0x13214223210, 0x1133533433210, 0x13240223210, 0x21040103210, 0x10333343210, 0x24444323210, 0x1125242223210, 0x2125242223210, 0x11033433210, 0x14444430210, 0x13233343210, 0x1324444543210, 0x2325242223210, 0x2324444543210, 0x24444303210, 0x22240223210, 0x14422143210, 0x24333431210, 0x2444415443210, 0x1555514143210, 0x1144444543210, 0x11014223210, 0x14432443210, 0x11034103210, 0x13333430210, 0x14232403210, 0x12142223210, 0x14042223210, 0x13234303210, 0x1321533343210, 0x1444415443210, 0x1124454443210, 0x2121254223210, 0x1325242223210, 0x1555555403210, 0x1553552443210, 0x2124454443210, 0x1144445443210, 0x1444445143210, 0x2144445343210, 0x2123542223210, 0x1142542223210, 0x24412431210, 0x13333043210, 0x1344445343210, 0x1022254223210, 0x1551555543210, 0x1122524223210, 0x1104435443210, 0x1144445343210, 0x2541054103210, 0x1324415443210, 0x2444454143210, 0x2325042223210, 0x1324454443210, 0x10040103210, 0x11010432010, 0x14442430210, 0x2221542223210, 0x1344442543210, 0x2133533432210, 0x2555214143210, 0x2105510432010, 0x2551555543210, 0x1331333543210, 0x1325042223210, 0x1122254223210, 0x2211254223210, 0x22242103210, 0x14410343210, 0x2221054223210, 0x2322254223210, 0x2425214223210, 0x1444454432010, 0x2124444543210, 0x1444454143210, 0x2101054103210, 0x2104444543210, 0x2133533433210, 0x1555532143210, 0x1244412543210, 0x2555555431210, 0x1341015343210, 0x2144454443210, 0x2122254223210, 0x2325333343210, 0x2553255443210, 0x2323254223210, 0x13244223210, 0x13210403210, 0x22342223210, 0x21034302010, 0x2444435143210, 0x1104444543210, 0x2104415443210, 0x1144454443210, 0x1333533143210, 0x1444435143210, 0x2444414543210, 0x2555532143210, 0x1331533431210, 0x1555525043210, 0x2505240223210, 0x1225042223210, 0x2103333543210, 0x2122524223210, 0x2331533343210, 0x1344455143210, 0x2425242223210, 0x2324454443210, 0x1444454043210, 0x2444404543210, 0x1344450443210, 0x1554355431210, 0x1335333430210, 0x1124444543210, 0x2235333433210, 0x1555255143210, 0x1525242103210, 0x2123540223210, 0x2555255433210, 0x1124445431210, 0x210444465443210, 0x13024302210, 0x110444465443210, 0x13266667666543210, 0x232226254223210, 0x22212762254223210, 0x232444460543210, 0x22221726254223210, 0x244164445443210, 0x132226254223210, 0x235406235403210, 0x210622254223210, 0x143556555431210, 0x110622254223210, 0x1335333143210, 0x2344415143210, 0x1404444543210, 0x2424415143210, 0x2222514223210, 0x1444445043210, 0x1143533433210, 0x2551232543210, 0x2324432543210, 0x2444454103210, 0x1131333543210, 0x2223514223210, 0x1323533143210, 0x2125532143210, 0x2324454331210, 0x2044445443210, 0x1434510431210, 0x1555534143210, 0x1301054302010, 0x1005140300210, 0x132444460543210, 0x210601054103210, 0x266323266543210, 0x254621054223210, 0x133136533433210, 0x142622542223210, 0x255556055433210, 0x225165242223210, 0x110561054103210, 0x202625242223210, 0x242621542223210, 0x24210431210, 0x14424143210, 0x11033432010, 0x10202430210, 0x21333431210, 0x24412143210, 0x24444302010, 0x14441413210, 0x112265242223210, 0x214464454143210, 0x122326254223210, 0x144104446543210, 0x144644465143210, 0x166665555143210, 0x144164445443210, 0x112262254223210, 0x232265224223210, 0x210555516543210, 0x110555516543210, 0x222326254223210, 0x155556055403210, 0x144104464543210, 0x150624450443210, 0x245124465443210, 0x2444432543210, 0x2554355431210, 0x1044454443210, 0x1044444543210, 0x2144444543210, 0x2555555403210, 0x1103333543210, 0x1135333433210, 0x1124454431210, 0x1224432543210, 0x2225240223210, 0x2552255432210, 0x2424444543210, 0x2525232403210, 0x2444450443210, 0x1414454443210, 0x2555255143210, 0x2444454043210, 0x2444435443210, 0x2224454543210, 0x2124445431210, 0x1325333143210, 0x1422540223210, 0x1333533043210, 0x2123544223210, 0x1344455043210, 0x2044432543210, 0x2444451443210, 0x1330533043210, 0x233136533433210, 0x212226542223210, 0x114144456543210, 0x110165242223210, 0x143635333431210, 0x154364454543210, 0x110104465443210, 0x155556510432010, 0x133361333543210, 0x114644445143210, 0x255556255403210, 0x155556255403210, 0x166661654543210, 0x213365333433210, 0x132604460543210, 0x122165224223210, 0x134444465443210, 0x132265224223210, 0x166266610543210, 0x132336533433210, 0x242556532403210, 0x262226254223210, 0x252526252403210, 0x155553265543210, 0x212226254223210, 0x115142654223210, 0x152365034223210, 0x232365242223210, 0x21227625224223210, 0x265605540223210, 0x14333433210, 0x14320432010, 0x11032143210, 0x13033431210, 0x21032143210, 0x24414431210, 0x21324223210, 0x24442103210, 0x24414133210, 0x14402430210, 0x23240403210, 0x14443433210, 0x11000143210, 0x24444310210, 0x13034302010, 0x13200403210, 0x14414133210, 0x12242300210, 0x24441413210, 0x14434423210, 0x244b44432a987444465443210, 0x144194487444465443210, 0x144444b3a9487444465443210, 0x24444a49814444476543210, 0x166196666686676543210, 0x27644b2a45498444476543210, 0x2555514143210, 0x1424415143210, 0x2224432543210, 0x1424455143210, 0x1444432543210, 0x1325033433210, 0x2044454443210, 0x2555532543210, 0x1225240223210, 0x1330333543210, 0x1434454131210, 0x1334454443210, 0x1221054223210, 0x1101235143210, 0x1335333432010, 0x1555510343210, 0x1345333143210, 0x1444454303210, 0x2244412543210, 0x1144435443210, 0x1222514223210, 0x1444454103210, 0x2545014223210, 0x2225242103210, 0x1545224223210, 0x1123542223210, 0x2555554303210, 0x1325033543210, 0x1335033543210, 0x1035333433210, 0x1552515432210, 0x2552555443210, 0x1234454443210, 0x2131254223210, 0x2004452143210, 0x2225234223210, 0x2204454343210, 0x2421542223210, 0x2551230543210, 0x1245433432010, 0x2101532343210, 0x2123254223210, 0x2555255543210, 0x1444402543210, 0x2102524223210, 0x1025242223210, 0x1344452431210, 0x2324454103210, 0x1313135423210, 0x2244414543210, 0x1141534302010, 0x1424445431210, 0x1324414543210, 0x1553515431210, 0x1103514301210, 0x1123533431210, 0x1324445143210, 0x1555110432010, 0x2223532423210, 0x1341333543210, 0x2332533433210, 0x1435333432010, 0x1344454132010, 0x1424445430210, 0x1444445431210, 0x1554545432010, 0x1105333432010, 0x1544440543210, 0x1242524223210, 0x1304454433210, 0x1553532543210, 0x1433533431210, 0x1551515543210, 0x2131333543210, 0x2441a449844444476543210, 0x177775a7779387776543210, 0x144a4441984444476543210, 0x14432b4a94874444446543210, 0x244a2449444874464543210, 0x17644b2a45498444476543210, 0x154663a6666698766543210, 0x244441ba94487444465443210, 0x24444b44a9874444436543210, 0x277547b7777773a9876543210, 0x2ba49106540ba498765403210, 0x2555a551958555576543210, 0x296a2968266666676543210, 0x2444a444498174465443210, 0x234424a9484474446543210, 0x24444a41987444465443210, 0x144441ba94487444465443210, 0x122a2292282176542223210, 0x165859285703265403210, 0x232625242223210, 0x152526252403210, 0x155624455443210, 0x102625242223210, 0x132556655543210, 0x155551265543210, 0x243635333431210, 0x212124465431210, 0x212622654223210, 0x112644454431210, 0x232605224223210, 0x132406532403210, 0x113324464543210, 0x232344465143210, 0x132161533343210, 0x215553645433210, 0x133036533433210, 0x154553632543210, 0x244634445431210, 0x112563233543210, 0x242622542223210, 0x243304365432010, 0x152465244223210, 0x120556565432010, 0x24474444416543210, 0x260101065143210, 0x132046533043210, 0x154106054301210, 0x144464454143210, 0x142622540223210, 0x16666176666543210, 0x134324465443210, 0x212323654223210, 0x125551615432210, 0x112226254223210, 0x263634533431210, 0x214555645143210, 0x12422b2a29222876524223210, 0x133193833373633543210, 0x288888810a4889876543210, 0x154553b5a9587555556543210, 0x1326666a666698766543210, 0x177777b77777a791876543210, 0x254663a6666698766543210, 0x1a7b7775777a9877716543210, 0x26666a61966876666543210, 0x2b4b4a4443984844476543210, 0x1331a133958763333543210, 0x29222ba928227622254223210, 0x1324444a944874465443210, 0x2144b44a49844444476543210, 0x1555a955857556532543210, 0x144544b3a9487464444543210, 0x177547b7777773a9876543210, 0x2444854764454443210, 0x23222a29872262254223210, 0x255555559551876543210, 0x132449844744464543210, 0x2a9b8888832a9288876543210, 0x122b2a2221982726254223210, 0x1334872633533433210, 0x232449844764445443210, 0x1333ba3333918763333543210, 0x1331a339833763333543210, 0x144a4944418744464543210, 0x2a44b4ba44494484476543210, 0x222329228726254223210, 0x133133938736533343210, 0x265559875551565543210, 0x1bb5b3bab2b9b8b7b654b3210, 0x16666b6326a66698766543210, 0x2441b4a944874464454443210, 0x2546654a666329876543210, 0x2144484474464543210, 0x133763b5a3913387633543210, 0x282922287622542223210, 0x133333898371633543210, 0x16632a69666876666543210, 0x222122ba98222722654223210, 0x222b2a2221982726254223210, 0x13444b4a49484744465443210, 0x1444a324494874465443210, 0x287446a4479874465443210, 0x2441874464444543210, 0x122a2922282327654223210, 0x15444ba449484764444543210, 0x2227a549254827654223210, 0x1323232a966668766543210, 0x144948247644444543210, 0x277775a7779387776543210, 0x133333a1933387633543210, 0x1777b771a7719787776543210, 0x177777754987736543210, 0x254777777391876543210, 0x26444b2a49487874464543210, 0x288888876a4889876543210, 0x113393333387633543210, 0x222329287622254223210, 0x2448257644454443210, 0x28244b5a49482744465443210, 0x162958267444465443210, 0x2444a491844744465443210, 0x264a2449817444465443210, 0x124b2a2592282272654223210, 0x114449484744464543210, 0x166666666981676543210, 0x15555ba159857556555543210, 0x1331b3333a938763533343210, 0x144a5928447644445443210, 0x1331b3a339833763333543210, 0x2a7b7775777a9877716543210, 0x23837a39838376333543210, 0x2b2b2a2924448744462543210, 0x1221872226254223210, 0x144445984724456543210, 0x1577787877762543210, 0x25555587ba958557655543210, 0x1322827622524223210, 0x264a6666966687632543210, 0x184944487444446543210, 0x144644ba29458744465443210, 0x1338133763333543210, 0x193a3923233876533343210, 0x1a2b4a2798272444465443210, 0x155543958555756543210, 0x128285a2259827654223210, 0x1331338373633543210, 0x1444a349484764445443210]
/-- How often each choice occurs (with repetitions), and the choices for the rare tables in the order of their codes. -/
def freF : List (ℕ × ℕ) := [(584, 1), (541, 1), (222, 1), (172, 1), (133, 1), (112, 1), (91, 1), (84, 1), (59, 2), (54, 2), (40, 1), (38, 1), (36, 1), (33, 1), (32, 2), (31, 1), (27, 1), (23, 1), (20, 1), (17, 1), (16, 1), (15, 1), (14, 2), (13, 1), (11, 2), (10, 1), (9, 2), (8, 4), (7, 2), (6, 5), (5, 6), (4, 6), (3, 7), (22, 1), (3, 4), (14, 1), (13, 1), (2, 3), (8, 2), (7, 1), (2, 4), (6, 2), (5, 1), (2, 8), (5, 1), (4, 12), (2, 2), (3, 11), (1, 3), (2, 10), (1, 2), (2, 13), (1, 39), (12, 1), (1, 1), (11, 1), (9, 1), (7, 1), (6, 2), (5, 1), (4, 1), (3, 5), (1, 20), (2, 9), (1, 105), (7, 2), (5, 1), (4, 2), (3, 1), (1, 74), (3, 2), (2, 7), (1, 138), (66, 1), (3, 1), (1, 1), (34, 1), (1, 1), (421, 1), (11, 1), (0, 1)]
def pickF : ℕ := 0x2c207ea80c3d719fcfc3d9b8b7174808c9a3f7ad8f490931b5a9f0f15f6832564fc00b6a7d8509dc1068783a518afca3a6b5c8152fb6d6a5569fc16b44677122544945ea47f8742ea5e426c746a0c5e8cb7117a92e38bdd2dec246877c57b34ccef2282272b6ad303a29cb80a8faadddce4d324b432f2517411dcd9328da0468cf638bbe529e38e36e8a0ae6c0494fbce8beadb884cf0fbcd24cf36ee3d8049f6b61ae9c3b270544dfe4916bcece56d0c6d5af6eb3057a1dde3ed5aabc1dd56d2ff8be2601495616acf12c2b70f5d03032aafa853041d2d8e6b31ff7eddce52db51f67e36910c0841deddc33f17e4f283456790e1766a092a5849f634e4d20d634e44abc930b09b582f2d9afa42257956fb728ca7860f26e41c65044a5922f95952325e847658b0ecef6a11fa7b6e70e89c45250deb439d15096d79d9db7ddbb1415142e705ab6d784836534c973f35a360993a76c0e27d2b0d72935ea8fe21b3f992326f998236e9505d96900c5a9b1b693eab549aede46e1b9a60f0850ddff3c726fd3e12a2270b90a703400479628096a80b34396e32d96a9ae3874d3119b2d12b5fbc05da081cb74b6a7cd62758b79bc2604528b788058c5f8ce63ed285e74151f92a41315081a2da869038cf7db97d2f401efe80aebd4b8b144958cc7199a9ba0d461622b6198bb7d098f04748b9495af67359eb83d2dea9b726a489235090cb92c51a28daeb32bde9223b6344e3438199eb727848b1b911c509bf861a6ecc17ce374ddaa866ddc05b96b21486fd63d15b9f6445fcb87c4da69285ff1e5e37d197a6327536b2bf7b2399acb3df247455bb14d9c81afb0e2031cb6eb990b185663e39405e6eb6d298a565b0d8a010bebdb2df5ab0fe059f0aea5d4ae4eba6cf924243aa16e34b205ef75c911c593fb91a3faeb6e2b9f194f461b76b2de9cd0898c8ada5c74a44740ef5b3bda18eb3d821a809ad20a3e72a488d2f1908566b746c68995967edc4c786f84b63485991d7cafcd0a21b00734526d31e1e5c18632baf8ca197d47737aa246add73ba800fa5f43818ccc59eda07d939a2fd44104d17aee3c14c94c5ae33b943a5fdb140855230c2c70a2a60fb3de7b1d9526ded2bb7b93576f431ba6478b676be54361dcd845a518bf84259a3f075233c443274d8bb9830253f69c011fe0d5ecbf50e082ec8e6ce52a5ac87c7bd7636bbe40c704fe51c38f9936f4780e807ec76b840409ff440e4d9393657355920dd5ca8462614ae1a10416d013bc7375c7cad283bbac281e4a11bbf7853e0b383ebca2a4e06706c831f37c72d7be187db770e82fcbe5d3f320e6b1cf7c8db0b7402da925295cf50c22924d8405dc1989494acb36482a0be7267c7fc2122070724e2c3b214d587dd7ecb9d1fa15f003150694022f7e3888fd497aa31137f9b175c2d4077614a43bc961f1d7664b8b4abdb804ed6a4673de254af01d57b8c4f51caa5af18fa17cec144d46a856197878985556cca1dfbcc3ac5780c7c2ac72f016fdbd28912f8512de5f5cda1abfa60dbf53c4c12aea0178af3c414abf9797ac7eaa00c5079d3f4d8c0320621e70eb5db86d3741f17950681f65c699698cf60c2bcf3e20c536339593b0fc45143524e27bfa3f83f8394907df93d9ce7b1c67700e50aa0589b70c1dad02af5b82d5479f926086e311dee1e82451936cc6afa069fdc8f242f497eb873fba857cc979d867071d675cd61c1e6b8cadabacdb29ea30011db6531241db563ee7f7dc24c1d1e04fba539eeaa50d0f6d15f95efbf56f5d9329bcad28358f2f3a24dee6ff91db243d118fffc8f6ac75c54c4bd6fee92d53996231001e65cf73895b35d4a9e13ec1f07c3f2f94b1c469964adfede8fc279c6d76e827d5bcfbc1d7c1c98de626c0d9810210415d614b85edb47df6e0c3148ca46b451f00c7733ad7033dffd919a305154b599412e012ac2518ec3c92d9cf8ef1fd64369da57e1e8e531e917ee90018412cca7d0c4c2bd41e62580a54daf1c7be3ab0fb5b78cffcf7e8b13dd38f7a588a844618851b496d52a1b2232a97a257ea58b7119c950c64a102d59a95d31c44672c742ba9def1fb3c1ade5a4279686bab60e4d848c73faae3d7ffb3f9b4e0704a62f39a496f5a2143afe082927cdd473143e8fcd4f0df1dbb870ad8dea3d0f83af343b9644142612e6dc0a7a1743c4d11448bb9b1397fadb65cf51df811c95da64a51406107822ea63c13b945e5541b111b8dd53e2edd811e5cc0d44a3dc2b8a031383471a6c7dedf9e8f9f757958f4df4c946ced463792b900b9db368a94b9507095136c519fb0004cd6994d3996fcf8cb3b13a359b3a6ec24975a0b91f467070932def840a3903e9e902a979aff63c653ec117a5fbf00851568b9276a3b9f605e33671b37c01940c9d522d3d093c52faf14b2b5f1fe52f65d97ff0606f12fecaea800fea21c3289caad3ff62ec4fe41e86e77774e9317cded3edfd70035ce8b66f9b5d9a0aba79cc1da7ac48f6e805757c2ab077d28b478a65cb6583710508c1c7713d23d464aac92d81d6036b08a7108a11bc8b8aabb6f82f99826ec4e8b58a0b3a0fb4466be85be895829098cd9611e8b241b3cf195a8ff5d09fdff66603e23c400e0fb1e1796705d44a27603c255a7c7c24e4b1052cb95960a63bfe4c4f7454601a0c98e10dcbf5b069df44835251d5ad50ee72d8ee46a93b116ddf96ed568f44599f17c7adb99aa3a21754cdaa98489f6533257ea3fad7b4c20d08ec0e49f0ad4c1dcd7e83fbe05bc493e89095ec7d60e00592c946290484ba0c65e20f63ba783825460a2f9ad98fb7457455b37a92aa87c116131ebacb9b7c2467d2766e1fea1e2f00503f9676ce9880430cb067e6edadaa571636e1048501515eb19d2d5e4e390c82e18fff3ab8444fedb3f9f282b70bf336342a3051bef6db9d213ecade77d19b058afb5c9fe9610ef45530bf0bf436ca49ac8db59950952043466046dd1452085b37a1f18d99068f33b6223e37c8965fda062f388e89ed04ebe7ebcf8771bef1dcf77b748663cf997cf7e46647678ce1c0d7986d4e307ba7d090712dcfe81ac4b37b4096a3abc79922515b7ffd7800631a94f5085f44c4e0534e95ac344a9b9fd6ead4688ebf22b9baa5836e9b3ed883624f102bb039eda0f034bd3aa49d29dc9568418eea91b8755fe9bc374b4a356d9aabace57846e3b2b71818c4175428f7412119a7678514a0520d3d2497a9eb13244ac12a7adf297ca09bba7334eda06fd5ab85f0612beeef46142d9cc8370a2dbe9380f4f3c7cadd725871981939dca81b6535c41f432b7c307bed1a1b21992e6de6e79c4567932f59e7d58bfbdb6c812173d9e117e3b2d4795e2eb0b6defab826357fa94951ba30d87e3b82ef14a5119955b1aaefabc87b473268051b7c41e16ce2e1e56fdfc947a85d467ba2bb60bf18f8111c5f8ff61cfa826c0710151b727e7eb68d73c36ecba313520d5d6d7092667e74488a89f706be0ccfc215759e25d5601e1e55909dcf28d88f5ac7dcd360654ef948271c6408e0115969cda042c52774434ad626851cb1a4f39eca55a3d7e51fd2d00bb26ceeb76cbe7e5c390debb6ae7a6a99315014a515d0729080f7e5040b8baae13a3933f45982e90fdb834cb149d5fc1f72546c553c75ddf20e97e910cdec11f7152f43cdb7bdabd8777d2276090158981e5ee6ebefe278f13cd71a19014bb5b5ed91c0921c31f93b4c12ed4b94d95c2971b0efb9c1d1638f9ae6144da1a95db5b3f410a78cbaa34918530370a1f9cef9f49aea1246f1168ef98aceee023fffda3e824c4c185f04f9f421792b0caa1bfd66814c859778af05c97ea4021ae68b13d5486d9cfafdd91293a9b51d8f1af98593c9b9195f489ba68d636515425613267d677d1d21be2795ee4dd910661bd44f48938c6193b9a80eddce7dad6691f5376efa181a107550cf20133d3bf500c575c5a921d7206d053cabb73c94ed6145876e697f3a54e0552b6ad66a56e9273c44e90b4023f1443ca70c8c387a219294a1b9e5d7c61ba891fa85a86ef1a47118daf68dd64006156779db88bd1b0103fc38b5e664b84deb1b3c937d454484ee790821c7a94fa18b83b542f498ebb8ddd0979ae640fefdb32908f89669abad435612d1c08cf03fb1cbd7e9d2c32db2c00ef94c9affe39e6e1f1e5ab95ac67b431851b28bef234c39d199f679a185ad165df804c1909cafd821ebefddd4c274e929bba0666e911f6e79ab77a1c3f96b036f65464f08a96b5e79fe1ef53efd771f0d99d96e7abb1e0e878f18fb50672513f3422231d2a7e98766a811bd55afaa4d5aa110086583b62430c842ecec68e8f1696d4d7b5d597be4da7a4627c116fe50f419747814a71b56acff86f368ce44f60c86ea781299708c5d37e48fbc8ac0c6fff3b1182e72a38fe69ccff2eb7877775597ceb09167a9747f15e0f35cd98e19decfc029fbad34bdcdfc21b4cce97c21084539f5a6416d268ccaad46d67bb2a75113a038c7dc68c1c8047e20530dd6a46a10042eb9f1df713c974f50cbc170710f9315ececbded2fb9cddf1621b29f73ea6480b4c0f25e0cf1cafc70e105ea15a27cb4de7c26c859673ee3df79f87576a92145b024ee6013beac61128192c05b6d8f020b9815dce9cef146f3d0a89ffc6d63d1eb66c221bb9930a261432f8f625f0853acd784dba582b22f2d0800ed87899ef7359d9b72c53c12978356edee6c6357458c9f6234229d11cd74c24cae5fdad961cb27588dfb9be3bad6a10efdbf21dbdc9a5a03c05654e4cddca17fdceb9033f75153e7db6d125c048a7a75c304ac5fd168d96b2e5b1c591cf30d2c24d7958b0bb84d5a6616d0866e2d707ea6af5908d65597ab34fb6d29fbe50be3ad9d5a2e37c126d39eebf60dc102e9edf8a68b4cd26edadd77400a13a8e8b49004ba67fd8cc71728087a0a2a72290eb46f115f03ef8604dab3f87aee71234056a295e7112cdc02f5b35bafacf6b59ab4d0b158938e25bfb8587c3ea7a354b4ca90b013710fb99af799cb6ddd28e0b199e4222e5e86f08a97510952386cb3e2d381019bddfdb22bf1b49272d6f222ad6a9734b3407982f860c9650f917cfdb3749c1155c4b0ece07b7fdf4787db08d23f518ee3390bc81a7f32cd6aa5072b60b43b008d9043506fd06ebe2b84d92dbb63d7b186273fc80812311ab0e177108b1c0d9d929327a50374e7917b642c95b12f3ea59ba168151517cae16539b81cfad44d3ab0f0c117ed4fc8f8551693fb0bfe7ad731f69a3dcdab360df95e4dda6c9b976bc5f9a821875ba95e7b11d533a3259af47be728909f3afa1fc1e995285ba5fac8ea1de5ddfce7cbccbc97dddb60169d86a29284809ecb03881efec88a7855d042d281524e0bc2abbe379938ab115f74f055cf007df53f492f8eac1f4d6e06e3e1ff82f3e40b133e80802ceb36e72bc8980f1b6cd6e07b5c4098dc6eab3030a84bfc70a31f1a37903b5a27be9e1232c1dba05209795ef3ac6dbdd72709126918d03a4498f01841aa68eca90ed984b6abea562c08cd38c4c7d1a5e9d6739fc5d313b233eeb176e3687c291ca57e7edbad02b97454cee31cfc945b5b4d6095c784bd201bee8e9d4601549b7f1fefa874882d494f338a73fb4155b5f8ad84dfb73270ccd1ba6045c93a1f251fdd30ac87cd58f8ceaa6e689a941935f508a71f302ffab163152c2c648193bb01ded93229f4284d80e4695c7731720e948f7dcba95003681d3ea929a64ce2d670fde6e8c14fa740351bb83c112c7e5ee4d32f239860df3b143428a6a1e563305b3d997e4a17a5ce4a26d5167a5172c5f734d4cc985dbd3d09f04b3825ecebd5d5c43b7abcb2d1ff7bebefc9990010192ae27d8231a8d8439791cc7e104eaa6b20ff7f123ab38999c78b6079c8b3760c888ca3eb9f450a6c7f4d952a711bef1f86333ee3759b2281366b08e9ce08328066478a997879476558f6000cd3c935bb4b89e8b089c930031a23b91b61a5f3ad0bbc8124d40cdfa4a4b7e3026ca31eccb10354eadc1eec9b0aff74f67e4b4a5afcc60b765642fba1d74bf7e5565edebd708631642e6588f6c7a5e99588bcfcc83d928b8a68331f6aeed2f73f9ac61bcc18370c7a046710ee8884ff46a17a91237d187501ccb8ea19387a2a2362abcc2b6b3135d869b82c2f39d4a1a4c1a669a95416750d0356b68eee22b5da1ff666b4c86d75a9f1bed9ca00e382b3d66ef9d1a1d5dfddc40201336a327e9edac4e9c13a768e324f25dcc700e3b07a5c290f221ddd5464690f79fff6d6243b3b6584708f574bbe1f2703f817b6ae5f77c20449dce532c836c7e146fc1b75d1f8447a62aa99e330decf9f022397a23e52ab203f25f76499701550df138272d8ffa0cf824e34cee01d43b6344a7d0d5cf84efbb0bb58a966da82b12b60f6cdf47433815f8906e9dd3fddf32e1009d98073bda7bd9e17bb21fdca76a1a29b612153e0f9468d784f2aee3851df453fc52ca5b7ddf833bb666be8d4969cafb83b517c5e1af15b018048b2272a9ba05338b180efc277db87dfb212652c1d47b8f782cc9b0df07ecb7983b8db4b45cf0ba7b4a367eb9424e75439d981fe3e328e18321edfd852ac83da1b1122818927cc76b14a0918a11bd7a2906306c10a370a95ae86b4706f8dcdb9f2a3eef50175aac85510fe618f6cb3feef092d52d6a35beb20d1979af1a1b6c7f6eca2ce1e2c8559118ea1750200509eaf76b581c107d45c78b97e7941f27f51eb9d83558c8752b07116cec5194184903aac17cae41cc1d4d344ba8917d8401fcf68cbe18dbb4cb437b16eb6848644f62df6f410fc3a747c62c50f3cb50cdd7cad879414558cb10e86b85a3abb1f751ce817d7ea355efa2c3856c420f240954ac2d930da8c22b2b2cb034976f24fcb34d1b9b8320d45fb377fd08cbe5f0d2889ccaeb01d3916e5c6cc2aa4dd0b03afb7b1689706ad7b1132f9779f50e47bc5bce311781bdd07bc2031daeba604f2b9d09f161173c143a0537b66e6e1deec4086861555bf8a8abd3ee76acfce760c3aaecc00df708f7340b39f711aa29ea0b3dd7100c8bd81aae69aae3fce9d9e1a10a408e59ae7be7ed9efb4b5d008aebed2861adadd871d6cf72dd0eaec00efdd301640e2330cfff79c093270e46a38870e1b43a14b5aa7c5992f3ac83a1d37c4eccfb799705c32cf2f9881362e21a01c89d855de7bdc63345b3cfdc9719f28718972ebcc7bdf01a04aaefc3892b2b967a2333c019a656b6368cc58f4ba28d852bcdfc26ecc0c5f3f3999eb14e8cc2ccdd91102a8e6a43a2192073dac752876c202ed479cbfd10cbf9b4cd3b454bf413f48759fdd12ed6dbf415c9ba0f1e9c8024a4de415cb91d33232d65ae69bcdf233af248e2757556ca185ad139aad34a824031f955eaa03bb7916aeb8fe89e3ac1a583e0572de00bc4d7efe4d62226640315d64909b037ecc2674543a0784e1c8ab0e1bac4025653135a5a75d127bd50d1add232cd4ebab8b549b57bd7f83b736fcf34232bc80326aab29e10b768f1ed5ce5fc712bfb000a0f029d0ef5cdd1927a7e637f85973796d46200bffec1fc8d7e14936a8cfdcf77a6225f8ac1c3cf941de2a4414ab371f02b19cf299e494adb78ff2ac8455df12a3ccbdb41116a7e4f43ba5435ab17024bb9295ed475f817ce03035c7a2439c21a9b8f779dc77aec9b00ff8971c52824429c616345b9d55c0b2b3129e4357ee14fe118f851c505a4a1a0c7c00308facb928085cd337d39001ed33eb5bbb659c6716502e9e81e0d224c0ba33948198b7de033b94a1d0ee21bdfa86802ed80c1763bb41140a828b3ec3fa1aae279c6d4e15d621012ad4884bf8fe24436478cb73c37495c93046fbbe8d0f8fc56878a851cd5454fcd46c126940eaccff3d6afe2f2d0f438a52ac14f312be200d383d1ae72c1de804217868b4eb42b2bde1652a3aa80096e27f8892a0be1f410150fb8b62f42f6ff35a2cb0a3a20db4771c25345b2d0e7d7a183cd7dfb52243edb540eea693e1023334f8f1c56e1414908ddbc0d5b55ccd6378aee32b9899d21fcb4985aadf4525f5f0b7b72399a766493896b7280c95085b3fabeaf1801e1b6cbbe4df91bacf5d6df581b4e28a6f042a2163d70dbe9bb879dc5632a230afe7777aae6b8579277f9f3a30bd4b9c9d64adeefbe39afb369ea5235ad3c23a8562d913367505f5961fce47648107c42ec4e758f096438af926c031f83422be66d79dd13d90bc68a5c8cb9723e6fc8ac56091a41dca051b84edd2c10996d4914bfcf12184d9b4e526177d2b6664915b87809a5cd85bc442bcc39fff5214f7a8865b6158fa68a5cd799eaed133cc4f0bc87180ce8a232e36d4f2d1b561b7264a5cbfcae556d8ae5f9d20d271dd302f96c1369b7289c1642d782048b316d99af3571e2996e04e1f177622f4fe845fe19960fa82cb04e433d3f143dee9bc05553ef3a7adcc04508a4561741505ad94f82bc5c480ed5e4bb6cf827dc542b755335a1c555b92fc5bc0f2f96f647f66ed4d5853f192cf7eddcab8bb706aa3c757366549693cde9de1bd6a3473d582aca4634d9f05ec7641f1573b05b259acf6e85e591645ae46f7c5b4b45abf40364e668f696ca3f75f2420b809790a4330a1de2ddfb28884a74cfc857f43ebd6cd91504666b169a60ba8d136d9ef5e9b934e6999355a970fb01bf88f654f3cce3697f8b2a6804e136bb51c03c8bfed7638eb23f5fc23e27ecb34006c6efee412db8b8b8a36818bf77d6931bb89a935aa6048754481013584ee73c58b885592380ec691d563f88b59127541de28344351c187f5b25a68584755dcb00995d54ae010ca58174e14691efb4ae8d1c96a2c74c33f169429ec29037325eb291008fcff26f9d69f8dffa9565853bcbb806cf5ea751e4c404e9f515cb61a89d0298ddd59d4eaed95e8c3af0d304d066a2d84a38e28a8b144d9fbd2f8f07894147500aa68201a092c5e501ae94390e81684d0336c798d06ecaf34b73810444b71ce0064809f5dec0aecb054ec5d0fc8720077051a49dc3f407b6ed191909c9dd4c402e41b4401e2b9a15737eb51c9e6118849793224268b572fd61508e85194f2dda3f8a15099fa7bf39f7f90a5e705946b02559ff2ab3026f6a79badea97cee476990e59da4b7097a0083f165274cf574cbfd6ff8baee95ee66bebbd22ab6aa365e8bd173c1af467f8a1b6927a30710f6c8605c9bd0c5b66e2638ac5ac56243c3488dc2379856a9dd75b3dc693690c223916ab6e73faa2d381bbe51da6a19ba13f28e2debdac287cf3297e90a13277ea5fc47e0c1e44126c7af21e6a13e49a5a2982cfa238ca1e8072188bd92b4681f1c0272f4cc981db7ff6da734fed0017c150bff3ee21071f3f49aa7450130537a4796d1397021c867ca9e7cf13fadcd958e34c71d965abe5061a0b700ba50aec408479129b444124ad5aa6727e643f57ebebde41959e7114c7c4af3d9b8f4854461dfd7242ab5de7ff7d9f918a97f4730a43ea6056379b4402ad2be14d95ca9000af46868e66196a2d0bfe448cae37d5df2d8ab394f69b1fac6bfea6bff1d1490d7d5a10fb0d21f2459d16c2d12bc7108fdb1c8f65f3caaabf240465eaa88c7fc1eb930db3d40946040ef6006ffc89252ad514cc13972a9706a19a757a9559bcf077cbf5eff0f19e7952023de22215cc399e46a1b3fcb7d4148dca80474abc5e808d29ce2627adfc7f22e185f74fdd1d4b27306fc137837c021275b930278ec716d7e3df842adaa35dc6e1c37def7fde714167cda9b47ee4d88dfc85571f5ed0c032623b82dec17f0f86070f24adac5c1a4185bdc010ca8552bb2cd9f795e1baf70937dac0d5120102c06803af6264c1dca72feaf9e813c15b0d3723b6facf115a7cf5534e0cc899441128b70f0202f57d0572eeec714b4e117f55eed5773169dbda3e538771d1eda2d61bd6ff2ce2a5e4f1ab2b47520683866a864f170c4d680badb3687e104b75083ffd8fbd88f0b0cc00dd2dc6e1e1a4feb7587bad3e75d13c6d4b8548aeb3301ade63bb713c938a0e922566acee884006b4c67fca9076ad2020dad97999cfdb0368cc0d500c85bf4c670727be50afd8a3246acc19771ebf7439a62aa058ae78969ca881bb1cb785a7adf2e4c2235c33819cee6910320b49cd7ce07265b7fd898386b7b80f884c890351e73c58b24f1110e9050b7b7300dcd7bbb63524ad47e7c4b4f0773231278566f667df52bd66aefa629eda2f940286b14c18ad2006106f257440ec2a73835e53e36a600843115df1a16c7cba20a60132a0f02f4085dcae4f6434a2c22abc2f7945700a1a5ff1269ec621b7b8b1039f06a4fd1daf6b00fd46f01b63fd53b86e5bba6b1cfd6937414ac29b861b024012332f45f042140db2d669e6b6e331bf200c05409d2a4cb49db4672e8d4c72ead4c082f0ce9c981994de3d4bbdcfd5658e19e6b113c78c69b651139c99caca67b37898534a6a267b815e29233c66e2b996911604dbbb5159ab0c643f043f7eb1f3051aa272e926f61a3bc7c697f7a98788e43945e969114835d096246dcae0cbbdcfb5934dfaf413085e9ade9f634c698b613f31840606de4b1f2a2b02f0b3302a8b30ed6a7eebce65c7cea7a57d5fb22d29bc9035350972ce37cab16b7cf13e610d520bd0afab7ef9ea6f91aa883f49e6661e420351fb704ca972ea7b58e5e27f020d46ef3f4241947da0f30ee8a0097b32877ac385ba580775f3aebfdf1ac8b39dc21c56fa25d109805ee06968fecf0a8e67e83fd10c2b83aeb2a18ee4f877c316c4577b5d2901d20cd6a1a38b44efa8f984c4899670a9aa9e776dcf334fb698c9d751e77ed42e1239ae3c42e78733fe6a4aa5b970ce0ade529e4da6e6666336327d8ecbedebbf039b127ec4f6f930d8503fdeaa9d30502fb31d1ef25f8ab43cc5aa80ebea2cc4057e966074543aeea647e78fa096c392060b312c75b7696d77e8bbb98b59c70c56b8878c1ae5314654028998563707d4e51c58347f86f99dad6c576c0163a49d58dba735e78f4b9c9a5bd67c7ad3505f8bdd3cf563954519d24cde9525b39c6664ac9b8dbec7ba8894e8dfe8f5028c808f6006a792a341ea97ee89198a58b58cf47e544503bc08e9cd76d832adb5ad792787c775912f88c3169fbfc07191d559d2ce8a1ac6b7d10f3cc60a3adfe65bd8548afa5d722bd2e1d3c831b727a965fd7e6850dbacb0dfdc02f3cfea4de03c78b712f45e6d550dd6e458624b494d119b22e482acb62a55880a43c9ea856588b1cf9567cd2c00574942bcf3ca4d06d025599409e700d71d80a230cd9b2eee47ec03021d3a13bfe527b339ed385031e60b8f053cae21647b3cd195dcc69643bca87d87f2081ebe6fe0d9667f2a40a9995c17d65a640f1de1ee6bfac28cee3bf15a4263f19001af8218e843f51efbcb91911b9f4d87f24b33ae560f4bdb1c72bb2d9117cd21c04ecc9e87bb485eb9579f9b1eba08793d34fd961295ec9f0c0942d591c4b2b3c7c6af733fb685f0935a894235419816ab0ce008ba0fa5920b99b58d018cbf3ab5ad27dd2d79fa928fc9f98d005023ad71bd01af3c0e75de4420552124c0db5dcbe85ae4c41c87bff94b36911575a7087173ece5f8ceacd9d7a13e06a8d121fe855c1c90481b804934fc28aae2aeaf676fae485fb091322716c2a63bb7534df31780ba6be1271459bc6705aec7330ec240f8397ecf1f14f68942ac7b0954f155706191492ea0e2f1039f8531d8321053a9027d7822a5e52c408551337822f7f38ec5aefe57386392b0ff11874c102ff9b754044a34135f0d31a32eccb27e9f5ac9ea24eaee401e36e9bf38d214f12f510c855f7ae1359e43efdefc945de257bf7f4d70c6883a517402330a9e89efe024f4360cbf3621cabb771dca4baf1ba2d7a06a1f01844339f52ec58b450f95d71784eabd25b13331b9fe9ecd72997d50fa7c9c2aeb8d0c0bd762c2ee71b3d805c38144474be2c8f4adf70e5ef67483d3711341eca44c07c7e23fbb9efad278186febee7b1060b7f153ff787ec15c38c3e593bc461bacbfd373bec6a575c0d5be31074a2cee547134f81ae539ed5ba4d16325c4b8bd2bcd6461357e4e8be7e84c7c29ba625cc64d747c94f8b5ff8c868f36a620ad7f1abab492314a99020ece990d5a5fe9fa3445e03e45663703f14b8acacceae672105e1b5d003e0ff9ed9abc8b2652761876fa9cc5a8313ed0d2a6a5e65fa58120e8fbad088b0ed6bc2c9841ddea9d33872a6508235ed073c464d7eedbff7f1e70428fbae49bd05e65d41961b63b94d5ab4ae5ad4fa09ed2d809fb580657d2ae0759b8c9992b78e64dc0d0c1b54b96d95ced6281feb28b8b818c57cf4378760a2a4e29bcac501a934cf871d705c0426c7d4ed32a5860ab7588ed7fd896571cb6bebff55431825890cbc16927b0da9320c9ee49317ce7bceac976f15251573f56a9ce7ddf9fe2d5d2e4efef5fe9b4361ce20b900357755006d5b69d7841c60e2ac813c1f053a840e531e300c5507c2924b39c7206ad906abeb46051290cd18a06f169d5bac3e4a88d1068fb0dad630efa7ef5f7e34fe1b1c33151adcceed448af0a434b4ebec3267e5a0966a5db2efd31c96a21ec3b00ef751483ca157ebf258f1ce10654ab43e546f8f5b14d12a570f4b0f739d034da6cca7be6a2ff4e73e4f6c90f60ca9bf6bca9512c9ed72e8efa16542998935c428fe281911a10e7fb0d4028165c148ecfd2f0c5dc29fa76c68204cae2ac4786e221e88516a6ac7003248637025425b99fa668125253bb2b242a9ee7a07af041e7dba7394646dd86d7c25c9c32aa8c746ffbe6417628ff909edb2c3144453ed3b35ad4bd8b68884c5b128a38f100cc72400b539945879faaf94daf3f4fc46bce3800d07fdfd9f867a08e60d31974e846f2f8352dbafe0cc596d6a4b77090cc285d8290551c402f161f06ab93a67014f1f73010441800ee463d6a8d0548f81651ae453abf2bbd6e4e5eca3e3baba8f311185591b29d91a90a1c9d3a030526ce2073a05dc441a13e7d4f93befc1a0f4ce82b2a5e9aa60daaba4bda20d08fbe248451c75341d9684e279d03ccd1e06a166d59c3ef12a3c18d6225a13d4e075d801bea319d33c6e8391cedadc8c16d16b6548052d4c18c8bd76b71ebc068b5c0d9a07d6c4109c3becfbbde19b962aec447e1e5f86430edba4b4140904d2bf34346f6a89307885a3cddc14205875946c86ce4ef6d04e65d4f1dc3e46559312ff8dd58d5e9fa84f2e222ac3f4771f076b9e2d9772c6790304ce9f1038971a184faa7c83db6b4de2e5ccdb034199a7e7bcd195c7aad045f06645ba202296f474f351e46e3205161fe3e21f690431a0db73035ba9f4cd7cf4cf30833a0618b6bf99242fb86f230efad3c3a50347154092a84199829fee54d2c0a574dedbf111f83e510891dd11a795c7a4450c2815686c51346200da7c18ae0e3ee941143b525cda7f9ba58011ed5bfe7a1db17b6be97c86a6f2e97a4dddef30c6f9723a196dac4638e4d8bf44b71de564d03b5b89e3f5b98704d1fa54fdc7335afaea9c7dbfa5817d0fe3f7529bd05490da0af35cf15ca96817640ce5d87e7d6672016ab1401111d31b44fd93f2494985a1ab20b0c6b8a1a63765fb607a42492b61d8e742416764a788e32f325852031cae9f45b665cdb1c829a9fc731769dbfcecd8cf2880f59e1c33818c1120f344fc76202eed0a07e64b22097755faa9e20c8fbb1c1242bf16613acce69cd3f99a15a39fd356b3b1ee9b5d07cdbb6c02367472a9d004e5e6a426243823b346fbdde8c29627948af24969cb694e4d6507e20d1f737a71833a88be140ce1f6fa60ce17543690aba095726f3ae4c1da249bdc44370328e9c7d0e4ec26b5d0cda4c66e6c169bc5fb4817027c7cb48221b847f81b8b7e604f238934d913a714d49fe5eef60a492070bdeadd51ba634ac34595d2950796cbcfb211b56defab00c7daf5ac06f607878e40ed1f6546b2762bb11030b21f995550593fdd23e9141e5e1aeb4cac55cbcf258986f60e6576b6d79b920d42ed04103a4bb2b2511c062ac7ec99c065e6b6b45758a8160e80ee4431c8460341d892a59f7743bfb95bd2062ee57e18b40ec2cc8808be696319ff1b387a3f9f4b2d05cc087c713ba32ff1ef98f0e048c442ec91dafa0ea03942be188ab154f532a0ac6c8d13d4e2df1286a051a4b069d71d81d19007a2a7e6216602fc12c8df872b722d13317dbb18b19b5b42eb53bb0fc91dfe80d66504db5a97ed66f5e9c0c8cc9ae1fd6d8fa64df5e9b95bd901ed6f4e17a4a7599dc6cc79ef0af600e889675fbf6a5904485b767af857d74bb20e4565b21eaefa5d38fdc47b9b6721cb9e10918ddec5b2421225a03773827580336581c7b2a05e92cfe0f3a012c2c14302a48d1ce96770516162f972dd5fb4685347bc42b722eb559ed31ea3ac7d9b1fb871a58d959107f6c834314cfda9141b4d31d8e82c9d3ee2227ebb54ec3415581ecfbb1b804aba3cd0dc17ebaa8c0d1eba3da72382151408c33405a38396807f9b337bcea60b8f1eecf8d9918f5fe7e17fae1c3ab435096634a59bbaf4e01bf3115a1dbccf032dc267d2995a5e40f0c6c47f6d83bb8de94526b8db5ff02fcc642939864ecd4bd9ebcd9285c3988d2aaee3156241d034bfa4593030f9fb9b92c281222e82b4f96702db61c0bc0618fabfc6143875dd9ab9975c6b581953609f605f595b7b1fd2730a693b55fb1402e517cf60d4c1a860b1f4b274610d05436b1e3f53dcd4976356b7cd4ba73b45f9b6407114923b58676105ef2616035c7d540cc408c6b3098184cbd204d30628ee832e7573e897439abac7b2ba931ca12a24c04ada09dafd8e3666e2a6372710225ad4286bacd88b1e0a00cb9f8cad6a79558c8a29cd71e51456081d3c29d1185ae0dd50f92183540b20ddf2159d49c7832acbf9c71bfe5ba249c6483ec999bd836c34d98f145715552d45687c106da5fb60d0c3b238b8d46f575214c74a3fe30b483891ec0ad3c900755256881e1af50eafcffd5a4217b5dd98644c09d0ac10bbfcf28627b5d30ea0bf256ed1b8491efdede54e418a2dfdb6af884dc97d4d9adbc0d069e18e52b61ac744e31deae50c303a7f629a4999176360ab9c5e1ac4b7716025059d5b5ad418cae627b8a7dad19712641f7ff278d01dd5d43f82a65677e2df211fd093561f19855c9e685212ab15f38df68897bc341d3885d95fefb8ef2991ecafbb38a396b0036a83333822e9deed0ca0714fcc4a4db29e881cacf836a83a03182d54db457ab134099c5401cecd8278c5ea263306da0e9db5731ae9d1a1c5768090acb0aefdcbd85dc58aa8b7a8d841877040cef8ac0806e865a06b881dd1cfd8be8d1b7c42dcb3d4180badc1106de5845890c2632f79391cbba9814e1727ea8c17839a745762ff659d933a19453db86e2a732b12d28fba49ede797aaa82b5c5bffe961731a0a97bf8005a20d49c79643b0ac92a3510c7159ec2aec04a9ffe6f1dd0b8698c97fe22981d85cee876b2e856d55dfd8b99dd500cef538615f9104db97001532b53e02e4604e09de1e8bf563571ab13bd36e33b53f31df8393c6fbab35878d786b5f19c986490540d5a4241c94243e41f5b249283dccaea1db8e8e7efe83bf86e100f1191a949b709cbca8a10529ff86fa3bf6b53eff4575fbfbbda9388ffb105de6126b189d57cc0ceb98e09559cc37cc47938ed80cf614a62014335fe8a0d26d87e9718b39afb3ea26a97b0fe42ec2cc957d0c24778484cbbe0c1dd9e189bcb3b73e4216cfa60b0751de0af5f7b7db3c45b718556fe44e75f3915ccd52187372defb955ec87f3aae47745fa6a7afeef330ab4f81e53e6f271751aff3748626811126f0b72eebd2d42da978b9731b920903f1cb0cd37a4823f49a738ce2b92f4f424a57db5e4655d7ba1338aeb002b6401c0c3a62ef334db766572c8b18a5fb9d80030cf0659e10edefc77609b5cf53e6693d78c875e939a9fac61f039aeeef1ea6ec7ba47f4ffc7a9d96e3d439a9d5ccdf47d758891a37607a83734519b0b994b5bd0d9ef3a61db375e052f4664f645af55f78c1f5466667789703292c3e563ab9d1e429a10baed8a37b578c14186eb6f10b88f8e93c0b3c3caeedbf4a51ed4ae2b7e101ba7731032cfc6ae1364e2bc1d4f561b075dcecb69da35e8794255d1f5d357e7463ec3e87e1e26f14413c09e5a59e2a6043d647c1b291f6b08dadb701b9f131cd323a89f41abd72d90a4a00d1669dc79801229dedeafe9faedd7469f327592962efad9b99e98de9f4a5db8fd0911cd474e2d5502a4cfed6957581e648d7337dc8dbb6f77241e9fe6bd9aa69bbb35c8072e3c1e1296ecb6299fd65cd0f19e5c922489b16f64fb039b864aa7a2f50f43480175fd183157d4711ccb42df7820c543620adc8dde9c6461c09afb00fc6df25dc81720556235f3a3c6a2805c46e1c6d2bac59838d0ab5e6bfd10aa2feb30c100b70c55651bae5bc30c48a9f8f5d790192ef0288db394ca4756d256ec
def rareN : ℕ := 17163
/-- Parameters of the block closures: values, how often each occurs, and the choices in the order of the codes. -/
def parV : List ℕ := [22000000, 42000000, 62000000, 21031000, 21041000, 21021000, 32000000, 31011000, 41021000, 31031000, 51021000, 31021000, 52000000, 61021000, 23000000, 21011000, 61011000, 11051000, 41011000, 13000000, 71011000, 122000000, 82000000, 81011000, 41031000, 21051000, 51011000, 81051000, 11071000, 12000100, 14000000, 101011000, 22020000, 24000000]
def parQ : List (ℕ × ℕ) := [(471, 1), (416, 1), (386, 1), (312, 1), (282, 1), (252, 1), (223, 1), (208, 1), (163, 2), (148, 2), (119, 1), (104, 3), (89, 1), (59, 1), (45, 2), (30, 3), (15, 11)]
def parK : ℕ := 0x4dcd2742faf261a562fc807960a3f15bd5fbde88c55f8b06d58c788f29cb0bd5a8ff148031924ad5c8969307f1950485eac1c35e08975bc9fe1b620f539c64e5ff13f93bfed565208b9d6a648c9d38887b5592291c619771e97e6eec6ad9d92b4c62fb26bc9c1fb3e26d76fd2834cdbfd1f02dad934880fefbe25cb3b7e79a93f33526e9ff246aaf469715e0c7733dc14a10f1f2254dae53
def certN : ℕ := 276
def bigF : List ℕ := []
/-- Tables with two open entries that are reached after more than 255 steps. -/
def longF : List ℕ := []
/-- Start tables: number of open entries, code of the table with its first open entry. -/
def starts : List (ℕ × ℕ) := [(6, 309503899288420589188153995), (6, 9903539203750117719656366219), (7, 4951779046607470170397212803)]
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
def cG : PLift (∀ k < 130, grpK1 dsA dat k = true ∧ grpK2 dsA dat k = true) := ⟨by intro k hk; interval_cases k <;> exact ⟨by decide +kernel, by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cS : PLift (∀ k < 3, ∀ j < 8, SegC dsA (zT dat) k (20 * j) 20 = true) := ⟨by intro k hk; interval_cases k <;> (intro j hj; interval_cases j <;> decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cH : PLift (HighC (zP dat) (haL (zT dat)) (nthD ([], 0) (zC dat).length (zW dat))) := ⟨by decide +kernel⟩
theorem starts_ok : ∀ s ∈ starts, okA (s.1, 1, s.2) :=
  starts_of cert_ok cG.down cP.down cT.down cS.down cH.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end BB5.Engine

namespace BB5.Final
open Turing Turing.BusyBeaver BeaverBound BB5.Late


/-- Every five-state machine that extends one of the start tables halts in time, has a finite certificate, or extends a table of `openC`. -/
theorem leaf_tree : ∀ c ∈ ([1690822673, 1776588794, 65350475] : List ℕ), TreeR (n := 5) 47176865 (tabC c) :=
  tree_of BB5.Engine.starts_ok (by decide +kernel)

theorem open_ok (P : MachineOf 5) (alive : Alive P) (hx : ¬ ∃ c ∈ ([] : List ℕ), FitsC c P) : ∀ c ∈ openC, FitsC c P → RegCert P := by
  intro c hc hf
  exact absurd (show c ∈ ([] : List ℕ) from hc) (by simp)
end BB5.Final

theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1.H4 := by
  intro P fits hfits hs alive order
  obtain ⟨c, hc, hf⟩ := hs
  exact BB5.Final.step_of BB5.Final.leaf_tree (by decide +kernel) ⟨c, hc, (hfits c).mp hf⟩ alive order
    (BB5.Final.open_ok P alive fun ⟨_, hc, _⟩ => by cases hc)
