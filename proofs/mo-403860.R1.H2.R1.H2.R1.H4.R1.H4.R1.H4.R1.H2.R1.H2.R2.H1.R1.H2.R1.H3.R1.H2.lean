import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Turing StateTransition

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1

namespace VM

open private Val prodVal Op Op.save Op.saveA Op.saveProduct Op.shift Op.restore
  Op.readA Op.readB Op.zeroA Op.zeroB Op.emit Op.test opOf opAt skipCode
  Store Store.mk Store.mem Store.tmp Store.rev Store.a Store.b emptyStore
  applyOp used interpret from
  OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1

inductive Tape where
  | input | mem | tmp | rev | output
  deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.input, .mem, .tmp, .rev, .output}, by intro x; cases x <;> decide +kernel⟩

abbrev Alphabet : Tape → Type
  | .mem | .tmp => Val
  | _ => Bool

inductive Label where
  | main | clearMem | clearTmp | finish
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.main, .clearMem, .clearTmp, .finish}, by intro x; cases x <;> decide +kernel⟩

abbrev Regs := Bool × Val × Val × Val
abbrev Instr := TM2.Stmt Alphabet Label Regs

def jump (l : Label) : Instr := .goto (fun _ => l)
def reset : Regs → Regs := fun (_, a, b, _) => (false, a, b, none)
def next : Instr := .load reset (jump .main)

def execute : Op → Instr
  | Op.save v => .push .mem (fun _ => v) next
  | Op.saveA => .push .mem (fun s => s.2.1) next
  | Op.saveProduct => .push .mem (fun s => prodVal s.2.1 s.2.2.1) next
  | Op.shift => .pop .mem (fun (_, a, b, _) x => (x.isSome, a, b, x.getD none))
      (.branch Prod.fst (.push .tmp (fun s => s.2.2.2) next) next)
  | Op.restore => .pop .tmp (fun (_, a, b, _) x => (x.isSome, a, b, x.getD none))
      (.branch Prod.fst (.push .mem (fun s => s.2.2.2) next) next)
  | Op.readA => .peek .mem (fun (_, _, b, _) x => (false, x.getD none, b, none)) next
  | Op.readB => .peek .mem (fun (_, a, _, _) x => (false, a, x.getD none, none)) next
  | Op.zeroA => .load (fun (_, _, b, _) => (false, none, b, none)) next
  | Op.zeroB => .load (fun (_, a, _, _) => (false, a, none, none)) next
  | Op.emit b => .push .rev (fun _ => b) next
  | Op.test b => .push .rev (fun s => s.2.1 == some b) next

def readBit (k : Bool → Instr) : Instr :=
  .pop .input (fun (_, a, b, x) v => (v.getD false, a, b, x))
    (.branch Prod.fst (k true) (k false))

def startRegs : Regs := (false, none, none, none)

def program : Label → Instr
  | .main => .peek .input (fun (_, a, b, x) v => (v.isSome, a, b, x))
      (.branch Prod.fst
        (readBit fun a => readBit fun b => readBit fun c => readBit fun d =>
          execute (opOf a b c d))
        (.load reset (jump .clearMem)))
  | .clearMem => .pop .mem (fun (_, a, b, _) v => (v.isSome, a, b, none))
      (.branch Prod.fst (.load reset (jump .clearMem)) (.load reset (jump .clearTmp)))
  | .clearTmp => .pop .tmp (fun (_, a, b, _) v => (v.isSome, a, b, none))
      (.branch Prod.fst (.load reset (jump .clearTmp)) (.load reset (jump .finish)))
  | .finish => .pop .rev (fun (_, _, _, _) v => (v.isSome, v, none, none))
      (.branch Prod.fst
        (.push .output (fun s => s.2.1.getD false) (.load (fun _ => startRegs) (jump .finish)))
        (.load (fun _ => startRegs) .halt))

abbrev tm : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .main
  σ := Regs
  initialState := startRegs
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

def tapes (s : List Bool) (st : Store) (out : List Bool) : (k : Tape) → List (Alphabet k)
  | .input => s
  | .mem => (Store.mem st)
  | .tmp => (Store.tmp st)
  | .rev => (Store.rev st)
  | .output => out

def cfg (l : Label) (s : List Bool) (st : Store) (out : List Bool) : tm.Cfg :=
  ⟨some l, (false, (Store.a st), (Store.b st), none), tapes s st out⟩

theorem configs_equal {c d : TM2.Cfg Alphabet Label Regs}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : ∀ k, c.stk k = d.stk k) : c = d := by
  cases c
  cases d
  cases hl
  cases hv
  congr 1
  exact funext hs

theorem some_configs_equal {c d : TM2.Cfg Alphabet Label Regs}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : ∀ k, c.stk k = d.stk k) :
    some c = some d :=
  congrArg some (configs_equal hl hv hs)

theorem execute_step (o : Op) (s : List Bool) (st : Store) (out : List Bool)
    (bit : Bool) (v : Val) :
    TM2.stepAux (execute o) (bit, (Store.a st), (Store.b st), v) (tapes s st out) =
      cfg .main s (applyOp o st) out := by
  cases st with
  | mk mem tmp rev a b =>
    cases o <;> cases mem <;> cases tmp <;>
      exact configs_equal rfl rfl (fun k => by cases k <;> rfl)

theorem readBit_step (k : Bool → Instr) (s : List Bool) (st : Store) (out : List Bool)
    (bit : Bool) (v : Val) :
    TM2.stepAux (readBit k) (bit, (Store.a st), (Store.b st), v) (tapes s st out) =
      TM2.stepAux (k (s.headD false)) (s.headD false, (Store.a st), (Store.b st), v) (tapes s.tail st out) := by
  unfold readBit
  rw [TM2.stepAux.eq_3]
  have ht : Function.update (tapes s st out) .input s.tail = tapes s.tail st out := by
    funext k
    cases k <;> rfl
  change TM2.stepAux _ _ (Function.update (tapes s st out) .input s.tail) = _
  rw [ht]
  cases s with
  | nil => rfl
  | cons h t => cases h <;> rfl

theorem main_step (s : List Bool) (st : Store) (out : List Bool) (hn : s ≠ []) :
    tm.step (cfg .main s st out) = some (cfg .main (skipCode s) (applyOp (opAt s) st) out) := by
  change some (TM2.stepAux (program .main) (false, (Store.a st), (Store.b st), none) (tapes s st out)) = _
  congr 1
  have h : (tapes s st out .input).head?.isSome = true := by
    cases s with
    | nil => contradiction
    | cons => rfl
  simp only [program, TM2.stepAux.eq_2, h, TM2.stepAux.eq_5,
    readBit_step, execute_step, opAt, skipCode]
  rfl

def one {c d : tm.Cfg} (h : tm.step c = some d) :
    EvalsToInTime tm.step c (some d) 1 := ⟨⟨1, h⟩, le_rfl⟩

def join {c d : tm.Cfg} {e : Option tm.Cfg} {m n : ℕ}
    (h : EvalsToInTime tm.step c (some d) m) (k : EvalsToInTime tm.step d e n) :
    EvalsToInTime tm.step c e (m + n) :=
  by simpa only [Nat.add_comm n m] using EvalsToInTime.trans _ _ _ _ _ _ h k

def enlarge {c : tm.Cfg} {e : Option tm.Cfg} {m n : ℕ}
    (h : EvalsToInTime tm.step c e m) (le : m ≤ n) :
    EvalsToInTime tm.step c e n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans le⟩

def finish_eval (bits out : List Bool) (a b : Val) :
    EvalsToInTime tm.step (cfg .finish [] (Store.mk ([]) ([]) (bits) a b) out)
      (some (haltList tm (bits.reverse ++ out))) (bits.length + 1) := by
  induction bits generalizing out a b with
  | nil => exact one (some_configs_equal rfl rfl (fun k => by cases k <;> rfl))
  | cons x xs ih =>
    have h : tm.step (cfg .finish [] (Store.mk ([]) ([]) (x :: xs) a b) out) =
        some (cfg .finish [] (Store.mk ([]) ([]) (xs) none none) (x :: out)) :=
      some_configs_equal rfl rfl (fun k => by cases k <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm] using join (one h) (ih (x :: out) none none)

def tmp_eval (tmp : List Val) (bits out : List Bool) (a b : Val) :
    EvalsToInTime tm.step (cfg .clearTmp [] (Store.mk ([]) (tmp) (bits) a b) out)
      (some (haltList tm (bits.reverse ++ out))) (tmp.length + bits.length + 2) := by
  induction tmp with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add, Nat.add_left_comm, Nat.reduceAdd] using
      join (one (show tm.step (cfg .clearTmp [] (Store.mk ([]) ([]) (bits) a b) out) =
        some (cfg .finish [] (Store.mk ([]) ([]) (bits) a b) out) from some_configs_equal rfl rfl (fun k => by cases k <;> rfl))) (finish_eval bits out a b)
  | cons x xs ih =>
    have h : tm.step (cfg .clearTmp [] (Store.mk ([]) (x :: xs) (bits) a b) out) =
        some (cfg .clearTmp [] (Store.mk ([]) (xs) (bits) a b) out) :=
      some_configs_equal rfl rfl (fun k => by cases k <;> rfl)
    convert join (one h) ih using 1 <;> simp only [List.length_cons] <;> omega

def mem_eval (mem tmp : List Val) (bits out : List Bool) (a b : Val) :
    EvalsToInTime tm.step (cfg .clearMem [] (Store.mk (mem) (tmp) (bits) a b) out)
      (some (haltList tm (bits.reverse ++ out))) (mem.length + tmp.length + bits.length + 3) := by
  induction mem with
  | nil =>
    have h : tm.step (cfg .clearMem [] (Store.mk ([]) (tmp) (bits) a b) out) =
        some (cfg .clearTmp [] (Store.mk ([]) (tmp) (bits) a b) out) :=
      some_configs_equal rfl rfl (fun k => by cases k <;> rfl)
    convert join (one h) (tmp_eval tmp bits out a b) using 1 <;>
      simp only [List.length_nil] <;> omega
  | cons x xs ih =>
    have h : tm.step (cfg .clearMem [] (Store.mk (x :: xs) (tmp) (bits) a b) out) =
        some (cfg .clearMem [] (Store.mk (xs) (tmp) (bits) a b) out) :=
      some_configs_equal rfl rfl (fun k => by cases k <;> rfl)
    convert join (one h) ih using 1 <;> simp only [List.length_cons] <;> omega

-- Charge at most two steps per input bit, plus the remaining stack cleanup.
def main_eval (s : List Bool) (st : Store) :
    EvalsToInTime tm.step (cfg .main s st [])
      (some (haltList tm (interpret s st))) (2 * s.length + used st + 4) := by
  by_cases hn : s = []
  · subst s
    cases st with
    | mk mem tmp rev a b =>
      rw [interpret]
      simp only [dif_pos True.intro, List.length_nil, Nat.mul_zero, Nat.zero_add, used]
      have h : tm.step (cfg .main [] (Store.mk (mem) (tmp) (rev) a b) []) =
          some (cfg .clearMem [] (Store.mk (mem) (tmp) (rev) a b) []) := rfl
      have heq : 1 + (mem.length + tmp.length + rev.length + 3) =
          mem.length + tmp.length + rev.length + 4 := by omega
      simpa only [List.append_nil, heq] using join (one h) (mem_eval mem tmp rev [] a b)
  · rw [interpret, dif_neg hn]
    apply enlarge (join (one (main_step s st [] hn))
      (main_eval (skipCode s) (applyOp (opAt s) st)))
    have h₁ := skip_lt hn
    have h₂ := used_apply (opAt s) st
    omega
termination_by s.length
decreasing_by exact skip_lt hn

theorem interpreter_poly :
    Nonempty (TM2ComputableInPolyTime id id (fun s => interpret s emptyStore)) := by
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
            outputsFun := ?_ }⟩
  intro s
  simp only [Equiv.refl, id_eq]
  rw [List.map_id, List.map_id]
  change TM2OutputsInTime tm s (some (interpret s emptyStore))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval s.length)
  have h : initList tm s = cfg .main s emptyStore [] := by
    exact configs_equal rfl rfl (fun k => by cases k <;> rfl)
  rw [TM2OutputsInTime, h]
  simpa [used, emptyStore, Polynomial.eval_add, Polynomial.eval_mul] using main_eval s emptyStore


theorem interpreter_spec : H2 :=
  ⟨fun s => interpret s emptyStore, interpreter_poly,
    fun p => interpret_ops p emptyStore⟩

end VM

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H2 :=
  OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.VM.interpreter_spec
