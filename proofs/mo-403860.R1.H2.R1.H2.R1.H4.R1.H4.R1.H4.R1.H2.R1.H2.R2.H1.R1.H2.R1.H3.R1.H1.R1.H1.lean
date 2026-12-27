import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1

-- Credit: @bigdegenenergy

open private natE from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1
open private Sign Address Cell Cell.literal Cell.copy Cell.mul Block Block.mk Block.node Block.rows
  Out Out.literal Out.test Plan Plan.mk Plan.blocks Plan.output addressBits cellBits
  listBits blockBits planBits outBits from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
open private Event Event.cell Event.close Event.emit events blockEvents eventBits streamBits
  from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1

open private Shape shape from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1

open Turing StateTransition

namespace PacketOrder

inductive Tape where
  | input | blocks | rows | cellsLeft | outsLeft
  | metadata | token | cells | hold | done | carry | outRev | output
  deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.input, .blocks, .rows, .cellsLeft, .outsLeft, .metadata, .token,
    .cells, .hold, .done, .carry, .outRev, .output}, by intro t; cases t <;> decide +kernel⟩

inductive Label where
  | blockCount | nextBlock | node | rowCount | nextRow | cellCount | nextCell
  | cellHead | cellLiteral | cellAddress (more : Fin 6) | commitCell
  | commitMeta | cellsToHold | holdToDone
  | outCount | nextOut | outHead | outAddress (more : Fin 3)
  | outToOutput | doneToCarry | carryToOutput | tag
  | clean (remaining : Fin 12) | finish
  deriving DecidableEq, Fintype

abbrev Memory := Tape → List Bool

inductive Action where
  | jump (l : Label)
  | halt
  | push (t : Tape) (b : Bool) (next : Action)
  | pop (t : Tape) (empty zero one : Action)

def pushBits (t : Tape) (bits : List Bool) (next : Action) : Action :=
  bits.foldr (Action.push t) next

def takeBit (t : Tape) (missing : Action) (next : Bool → Action) : Action :=
  .pop t missing (next false) (next true)

def cleanTape : Fin 12 → Tape
  | 0 => .input
  | 1 => .blocks
  | 2 => .rows
  | 3 => .cellsLeft
  | 4 => .outsLeft
  | 5 => .metadata
  | 6 => .token
  | 7 => .cells
  | 8 => .hold
  | 9 => .done
  | 10 => .carry
  | _ => .outRev

def cleanup : Label := .clean 11

def abortParse : Action := .jump cleanup

def nextAddress {n : Nat} (pos : Fin n) (label : Fin n → Label) (after : Label) : Label :=
  if h : pos.val = 0 then after
  else label ⟨pos.val - 1, by omega⟩

def counter (target : Tape) (again after : Label) : Action :=
  .pop .input abortParse (.jump after) (.push target true (.jump again))

def copyUnary (target : Tape) (again after : Label) : Action :=
  .pop .input abortParse (.push target false (.jump after)) (.push target true (.jump again))

def countAndCopy (target : Tape) (again after : Label) : Action :=
  .pop .input abortParse (.push .metadata false (.jump after))
    (.push .metadata true (.push target true (.jump again)))

def transfer (src dst : Tape) (again : Label) (after : Action) : Action :=
  takeBit src after (fun b => .push dst b (.jump again))

def program : Label → Action
  | .blockCount => counter .blocks .blockCount .nextBlock
  | .nextBlock => .pop .blocks (.jump .outCount) (.jump .node) (.jump .node)
  | .node => copyUnary .metadata .node .rowCount
  | .rowCount => countAndCopy .rows .rowCount .nextRow
  | .nextRow => .pop .rows (.jump .commitMeta) (.jump .cellCount) (.jump .cellCount)
  | .cellCount => countAndCopy .cellsLeft .cellCount .nextCell
  | .nextCell => .pop .cellsLeft (.jump .nextRow) (.jump .cellHead) (.jump .cellHead)
  | .cellHead => takeBit .input abortParse fun a => takeBit .input abortParse fun b =>
      pushBits .token [false, false, a, b] (.jump
        (if a then .cellAddress (if b then 5 else 2) else .cellLiteral))
  | .cellLiteral => takeBit .input abortParse fun b => .push .token b (.jump .commitCell)
  | .cellAddress pos => copyUnary .token (.cellAddress pos)
      (nextAddress pos .cellAddress .commitCell)
  | .commitCell => transfer .token .cells .commitCell (.jump .nextCell)
  | .commitMeta => transfer .metadata .done .commitMeta
      (pushBits .done [true, false] (.jump .cellsToHold))
  | .cellsToHold => transfer .cells .hold .cellsToHold (.jump .holdToDone)
  | .holdToDone => transfer .hold .done .holdToDone (.jump .nextBlock)
  | .outCount => counter .outsLeft .outCount .nextOut
  | .nextOut => .pop .outsLeft (.jump .outToOutput) (.jump .outHead) (.jump .outHead)
  | .outHead => takeBit .input abortParse fun a => takeBit .input abortParse fun b =>
      pushBits .outRev [true, false, a, b] (.jump (if a then .outAddress 2 else .nextOut))
  | .outAddress pos => copyUnary .outRev (.outAddress pos) (nextAddress pos .outAddress .nextOut)
  | .outToOutput => transfer .outRev .output .outToOutput (.jump .doneToCarry)
  | .doneToCarry => transfer .done .carry .doneToCarry (.jump .carryToOutput)
  | .carryToOutput => transfer .carry .output .carryToOutput (.jump .tag)
  | .tag => .push .output true (.jump cleanup)
  | .clean n => .pop (cleanTape n) (.jump (nextAddress n .clean .finish))
      (.jump (.clean n)) (.jump (.clean n))
  | .finish => .halt

def eval : Action → Memory → Option Label × Memory
  | .jump l, s => (some l, s)
  | .halt, s => (none, s)
  | .push t b next, s => eval next (Function.update s t (b :: s t))
  | .pop t missing zero one, s =>
    match s t with
    | [] => eval missing s
    | false :: rest => eval zero (Function.update s t rest)
    | true :: rest => eval one (Function.update s t rest)

abbrev Instr := TM2.Stmt (fun _ : Tape => Bool) Label (Option Bool)

def compile : Action → Instr
  | .jump l => .load (fun _ => none) (.goto (fun _ => l))
  | .halt => .load (fun _ => none) .halt
  | .push t b next => .push t (fun _ => b) (compile next)
  | .pop t missing zero one =>
    .pop t (fun _ b => b)
      (.branch Option.isNone (compile missing)
        (.branch (fun b => b.getD false) (compile one) (compile zero)))

abbrev machine : FinTM2 where
  K := Tape
  Γ := fun _ => Bool
  k₀ := .input
  k₁ := .output
  Λ := Label
  σ := Option Bool
  initialState := none
  main := .blockCount
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun l => compile (program l)

def config (pc : Option Label) (s : Memory) : machine.Cfg :=
  ⟨pc, none, s⟩

theorem update_current {s : Memory} {t : Tape} {v : List Bool} (h : s t = v) :
    Function.update s t v = s := by
  subst v
  exact Function.update_eq_self t s

theorem compile_correct (a : Action) (v : Option Bool) (s : Memory) :
    TM2.stepAux (compile a) v s = config (eval a s).1 (eval a s).2 := by
  induction a generalizing v s with
  | jump l => rfl
  | halt => rfl
  | push t b next ih => exact ih _ _
  | pop t missing zero one ihm ihz iho =>
    cases hs : s t with
    | nil =>
      simp only [compile, TM2.stepAux, hs, List.head?_nil, List.tail_nil,
        Option.isNone_none, cond_true, update_current hs, eval]
      rw [ihm]
    | cons b rest =>
      cases b <;> simp only [compile, TM2.stepAux, hs, List.head?_cons, List.tail_cons,
        Option.isNone_some, Option.getD_some, cond_false, cond_true, eval, ihz, iho] <;> rfl

theorem transition (l : Label) (s : Memory) :
    machine.step (config (some l) s) =
      some (config (eval (program l) s).1 (eval (program l) s).2) :=
  congrArg some (compile_correct (program l) none s)

def weight : Tape → Int
  | .input => 128
  | .blocks | .rows | .cellsLeft | .outsLeft => 10
  | .metadata => 6
  | .token => 8
  | .cells => 7
  | .hold => 6
  | .done => 5
  | .carry => 4
  | .outRev => 6
  | .output => 0

def rank : Label → Int
  | .finish => 1
  | .clean n => n.val + 2
  | .tag => 14
  | .carryToOutput => 15
  | .doneToCarry => 16
  | .outToOutput => 17
  | .nextOut => 18
  | .outCount => 19
  | .nextBlock => 20
  | .holdToDone => 21
  | .cellsToHold => 22
  | .commitMeta => 34
  | .nextRow => 35
  | .nextCell => 36
  | .commitCell => 37
  | .cellHead => 30
  | .cellCount => 30
  | .node => 15
  | .rowCount => 15
  | .outHead => 15
  | _ => 14

def energy (s : Memory) : Int :=
  ∑ t, weight t * (s t).length

def bound : Action → Int
  | .jump l => rank l
  | .halt => 0
  | .push t _ next => weight t + bound next
  | .pop t missing zero one => max (bound missing) (max (bound zero) (bound one) - weight t)

theorem rank_bound (l : Label) : bound (program l) < rank l := by
  cases l <;> try decide +kernel
  · rename_i pos
    fin_cases pos <;> decide +kernel
  · rename_i pos
    fin_cases pos <;> decide +kernel
  · rename_i pos
    fin_cases pos <;> decide +kernel


theorem energy_update (s : Memory) (t : Tape) (v : List Bool) :
    energy (Function.update s t v) = energy s +
      weight t * ((v.length : Int) - (s t).length) := by
  have point (i : Tape) : weight i * ((Function.update s t v) i).length =
      weight i * (s i).length +
        if i = t then weight t * ((v.length : Int) - (s t).length) else 0 := by
    by_cases h : i = t
    · subst i
      simp [mul_sub]
    · simp [Function.update_of_ne h, h]
  unfold energy
  simp only [point, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem energy_push (s : Memory) (t : Tape) (b : Bool) :
    energy (Function.update s t (b :: s t)) = energy s + weight t := by
  rw [energy_update]
  simp

theorem energy_pop (s : Memory) (t : Tape) (b : Bool) (rest : List Bool)
    (h : s t = b :: rest) :
    energy (Function.update s t rest) = energy s - weight t := by
  rw [energy_update, h]
  simp [sub_eq_add_neg]

def potential (pc : Option Label) (s : Memory) : Int :=
  energy s + (pc.map rank).getD 0

theorem potential_ok (a : Action) (s : Memory) :
    potential (eval a s).1 (eval a s).2 ≤ energy s + bound a := by
  induction a generalizing s with
  | halt => rfl
  | jump => rfl
  | push t b next ih =>
    simp only [eval, bound]
    have h := ih (Function.update s t (b :: s t))
    rw [energy_push] at h
    omega
  | pop t missing zero one ihm ihz iho =>
    cases hs : s t with
    | nil =>
      simp only [eval, hs, bound]
      have := ihm s
      have := le_max_left (bound missing) (max (bound zero) (bound one) - weight t)
      omega
    | cons b rest =>
      have hz := ihz (Function.update s t rest)
      have ho := iho (Function.update s t rest)
      rw [energy_pop s t b rest hs] at hz ho
      have hzero := le_max_left (bound zero) (bound one)
      have hone := le_max_right (bound zero) (bound one)
      have hmiss := le_max_right (bound missing) (max (bound zero) (bound one) - weight t)
      cases b <;> simp only [eval, hs, bound] <;> omega

theorem potential_dec (l : Label) (s : Memory) :
    potential (eval (program l) s).1 (eval (program l) s).2 < potential (some l) s := by
  have := potential_ok (program l) s
  have := rank_bound l
  change potential (eval (program l) s).1 (eval (program l) s).2 < energy s + rank l
  omega

theorem potential_nonneg (pc : Option Label) (s : Memory) : 0 ≤ potential pc s := by
  have hw (t : Tape) : 0 ≤ weight t := by cases t <;> decide +kernel
  have he : 0 ≤ energy s := Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (by omega))
  cases pc with
  | none => simpa [potential] using he
  | some l =>
    have hr : 0 ≤ rank l := by cases l <;> simp [rank] <;> omega
    simpa [potential] using add_nonneg he hr

def cleanInvariant (pc : Option Label) (s : Memory) : Prop :=
  match pc with
  | some (.clean n) => ∀ i : Fin 12, n < i → s (cleanTape i) = []
  | some .finish | none => ∀ i : Fin 12, s (cleanTape i) = []
  | _ => True

def coreTarget : Action → Bool
  | .halt => false
  | .jump (.clean n) => n == 11
  | .jump .finish => false
  | .jump _ => true
  | .push _ _ next => coreTarget next
  | .pop _ missing zero one => coreTarget missing && coreTarget zero && coreTarget one

theorem coreTarget_safe (a : Action) (s : Memory) (h : coreTarget a = true) :
    cleanInvariant (eval a s).1 (eval a s).2 := by
  induction a generalizing s with
  | halt => simp [coreTarget] at h
  | jump l =>
    cases l <;> try trivial
    · rename_i n
      have hn : n = 11 := by simpa [coreTarget] using h
      subst n
      intro i hi
      exact (show False by omega).elim
  | push t b a ih => exact ih _ h
  | pop t m z o ihm ihz iho =>
    simp only [coreTarget, Bool.and_eq_true] at h
    cases hs : s t with
    | nil => simpa only [eval, hs] using ihm s h.1.1
    | cons b rest =>
      cases b with
      | false => simpa only [eval, hs] using ihz _ h.1.2
      | true => simpa only [eval, hs] using iho _ h.2

theorem differentCleanTapes : Function.Injective cleanTape := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem invariant_step (l : Label) (s : Memory)
    (hs : cleanInvariant (some l) s) :
    cleanInvariant (eval (program l) s).1 (eval (program l) s).2 := by
  cases l <;> try (apply coreTarget_safe; decide +kernel)
  · rename_i pos
    apply coreTarget_safe
    fin_cases pos <;> decide +kernel
  · rename_i pos
    apply coreTarget_safe
    fin_cases pos <;> decide +kernel
  · rename_i n
    change ∀ i : Fin 12, n < i → s (cleanTape i) = [] at hs
    rcases ht : s (cleanTape n) with _ | ⟨b, rest⟩
    · simp only [program, eval, ht, nextAddress]
      split
      · rename_i hn
        intro i
        by_cases h : i = n
        · simpa [h] using ht
        · exact hs i (by omega)
      · rename_i hn
        intro i hi
        by_cases h : i = n
        · simpa [h] using ht
        · change n.val - 1 < i.val at hi
          exact hs i (by omega)
    · cases b <;>
        simp only [program, eval, ht, cleanInvariant] <;>
        intro i hi <;> rw [Function.update_of_ne (fun h => (ne_of_gt hi) (differentCleanTapes h))] <;>
        exact hs i hi
  · exact hs

def oneStep {c d : machine.Cfg} (h : machine.step c = some d) :
    EvalsToInTime machine.step c (some d) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

def withBound {c : machine.Cfg} {r : Option machine.Cfg} {m n : Nat}
    (h : EvalsToInTime machine.step c r m) (le : m ≤ n) :
    EvalsToInTime machine.step c r n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans le⟩

def joinSteps {c d : machine.Cfg} {r : Option machine.Cfg} {m n : Nat}
    (h : EvalsToInTime machine.step c (some d) m)
    (k : EvalsToInTime machine.step d r n) :
    EvalsToInTime machine.step c r (m + n) := by
  simpa only [Nat.add_comm n m] using EvalsToInTime.trans _ _ _ _ _ _ h k

theorem clean_eq_halt (s : Memory) (h : cleanInvariant none s) :
    config none s = haltList machine (s .output) := by
  congr 1
  funext t
  cases t <;> first | rfl | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5 | exact h 6 | exact h 7 | exact h 8 | exact h 9 | exact h 10 | exact h 11

def haltIn (pc : Option Label) (s : Memory) (h : cleanInvariant pc s) :
    Σ out : List Bool, EvalsToInTime machine.step (config pc s)
      (some (haltList machine out)) (potential pc s).toNat := by
  cases hpc : pc with
  | none =>
    refine ⟨s .output, ⟨⟨0, ?_⟩, Nat.zero_le _⟩⟩
    change some (config none s) = some (haltList machine (s .output))
    rw [clean_eq_halt s (hpc ▸ h)]
  | some pc =>
    let r := eval (program pc) s
    have hd := potential_dec pc s
    have hn := potential_nonneg r.1 r.2
    have hm := potential_nonneg (some pc) s
    have decrease : (potential r.1 r.2).toNat < (potential (some pc) s).toNat := by
      change 0 ≤ potential r.1 r.2 at hn
      change potential r.1 r.2 < potential (some pc) s at hd
      omega
    let answer := haltIn r.1 r.2 (invariant_step pc s (hpc ▸ h))
    exact ⟨answer.1, withBound
      (joinSteps (oneStep (transition pc s)) answer.2) (by omega)⟩
termination_by (potential pc s).toNat
decreasing_by simpa only [hpc] using decrease

end PacketOrder
-- This section is appended after PacketOrder and the plan encoding imports.
namespace PacketOrder

open Turing StateTransition

abbrev set (s : Memory) (t : Tape) (xs : List Bool) : Memory := Function.update s t xs

def add (s : Memory) (t : Tape) (xs : List Bool) : Memory := set s t (xs ++ s t)

@[simp] theorem set_same (s : Memory) (t : Tape) (xs : List Bool) :
    set s t xs t = xs := by simp [set]

@[simp] theorem set_other (s : Memory) (t i : Tape) (xs : List Bool) (h : i ≠ t) :
    set s t xs i = s i := Function.update_of_ne h _ _

@[simp] theorem set_set (s : Memory) (t : Tape) (xs ys : List Bool) :
    set (set s t xs) t ys = set s t ys := by
  funext i
  by_cases h : i = t <;> simp [h]

@[simp] theorem set_current (s : Memory) (t : Tape) : set s t (s t) = s :=
  update_current rfl

theorem set_comm (s : Memory) (a b : Tape) (xs ys : List Bool) (h : a ≠ b) :
    set (set s a xs) b ys = set (set s b ys) a xs := by
  funext k
  by_cases ka : k = a <;> by_cases kb : k = b <;> simp_all

@[simp] theorem add_empty (s : Memory) (t : Tape) : add s t [] = s := by
  simp [add]

theorem add_add (s : Memory) (t : Tape) (xs ys : List Bool) :
    add (add s t xs) t ys = add s t (ys ++ xs) := by
  simp [add, List.append_assoc]

theorem add_set_comm (s : Memory) (a b : Tape) (xs ys : List Bool) (h : a ≠ b) :
    add (set s a xs) b ys = set (add s b ys) a xs := by
  simp [add, set_other _ _ _ _ (Ne.symm h), set_comm _ _ _ _ _ h]

theorem add_comm (s : Memory) (a b : Tape) (xs ys : List Bool) (h : a ≠ b) :
    add (add s a xs) b ys = add (add s b ys) a xs := by
  simp only [add, set_other _ _ _ _ h, set_other _ _ _ _ (Ne.symm h)]
  exact set_comm _ _ _ _ _ h

def Walk (a : Label) (s : Memory) (b : Label) (t : Memory) :=
  Reaches machine.step (config (some a) s) (config (some b) t)

theorem Walk.trans {a b c : Label} {s t u : Memory}
    (h : Walk a s b t) (g : Walk b t c u) : Walk a s c u :=
  Relation.ReflTransGen.trans h g

@[simp] theorem repeat_snoc (n : Nat) (b : Bool) :
    List.replicate n b ++ [b] = b :: List.replicate n b := by
  rw [← List.replicate_succ', List.replicate_succ]

theorem stepWalk {a b : Label} {s t : Memory} (h : eval (program a) s = (some b, t)) :
    Walk a s b t := Relation.ReflTransGen.single (by rw [transition, h]; rfl)

theorem unary_counter (s : Memory) (dest : Tape) (start after : Label)
    (hp : program start = counter dest start after) (hd : dest ≠ .input)
    (n : Nat) (rest : List Bool) :
    Walk start (set s .input (List.replicate n true ++ false :: rest)) after
      (set (add s dest (List.replicate n true)) .input rest) := by
  induction n generalizing s with
  | zero =>
    apply stepWalk
    simp [hp, counter, eval, set, add]
  | succ n ih =>
    have head : Walk start (set s .input (List.replicate (n + 1) true ++ false :: rest))
        start (set (add s dest [true]) .input (List.replicate n true ++ false :: rest)) := by
      apply stepWalk
      change eval (program start) _ = _
      rw [hp]
      simp only [counter, eval, List.replicate_succ, List.cons_append, set_same, Function.update_idem]
      change (some start, add (set s .input _) dest [true]) = _
      rw [add_set_comm _ _ _ _ _ (Ne.symm hd)]
    refine head.trans ?_
    simpa [add_add, List.replicate_succ, repeat_snoc] using ih (add s dest [true])

theorem unary_copy (s : Memory) (dest : Tape) (start after : Label)
    (hp : program start = copyUnary dest start after) (hd : dest ≠ .input)
    (n : Nat) (rest : List Bool) :
    Walk start (set s .input (List.replicate n true ++ false :: rest)) after
      (set (add s dest (false :: List.replicate n true)) .input rest) := by
  induction n generalizing s with
  | zero =>
    apply stepWalk
    simp only [hp, copyUnary, eval, List.replicate_zero, List.nil_append, set_same, Function.update_idem]
    change (some after, add (set s .input rest) dest [false]) = _
    rw [add_set_comm _ _ _ _ _ (Ne.symm hd)]
  | succ n ih =>
    have head : Walk start (set s .input (List.replicate (n + 1) true ++ false :: rest))
        start (set (add s dest [true]) .input (List.replicate n true ++ false :: rest)) := by
      apply stepWalk
      simp only [hp, copyUnary, eval, List.replicate_succ, List.cons_append, set_same, Function.update_idem]
      change (some start, add (set s .input _) dest [true]) = _
      rw [add_set_comm _ _ _ _ _ (Ne.symm hd)]
    refine head.trans ?_
    simpa [add_add, List.replicate_succ, repeat_snoc] using ih (add s dest [true])

theorem unary_count_and_copy (s : Memory) (dest : Tape) (start after : Label)
    (hp : program start = countAndCopy dest start after)
    (hd : dest ≠ .input) (hm : dest ≠ .metadata) (n : Nat) (rest : List Bool) :
    Walk start (set s .input (List.replicate n true ++ false :: rest)) after
      (set (add (add s .metadata (false :: List.replicate n true))
        dest (List.replicate n true)) .input rest) := by
  induction n generalizing s with
  | zero =>
    apply stepWalk
    simp only [hp, countAndCopy, eval, List.replicate_zero, List.nil_append, set_same, add_empty, Function.update_idem]
    change (some after, add (set s .input rest) .metadata [false]) = _
    rw [add_set_comm _ _ _ _ _ (by decide)]
  | succ n ih =>
    let s' := add (add s .metadata [true]) dest [true]
    have head : Walk start (set s .input (List.replicate (n + 1) true ++ false :: rest))
        start (set s' .input (List.replicate n true ++ false :: rest)) := by
      apply stepWalk
      simp only [hp, countAndCopy, eval, List.replicate_succ, List.cons_append, set_same, Function.update_idem]
      change (some start, add (add (set s .input _) .metadata [true]) dest [true]) = _
      rw [add_set_comm _ _ _ _ _ (by decide), add_set_comm _ _ _ _ _ (Ne.symm hd)]
    refine head.trans ?_
    have h := ih s'
    change Walk start _ after (set
      (add (add (add (add s .metadata [true]) dest [true]) .metadata
        (false :: List.replicate n true)) dest (List.replicate n true)) .input rest) at h
    rw [add_comm _ dest .metadata _ _ hm, add_add, add_add] at h
    simpa [List.replicate_succ, repeat_snoc] using h

theorem transferWalk (start : Label) (src dst : Tape) (after : Action) (s : Memory)
    (hp : program start = transfer src dst start after) (hneq : src ≠ dst)
    (finish : Label) (target : Memory)
    (hfinish : eval after (set (add s dst (s src).reverse) src []) = (some finish, target)) :
    Walk start s finish target := by
  cases hs : s src with
  | nil =>
    apply stepWalk
    rw [hp]
    simp only [transfer, takeBit, eval, hs]
    rw [hs, List.reverse_nil, add_empty, ← hs, set_current] at hfinish
    exact hfinish
  | cons b rest =>
    let next := add (set s src rest) dst [b]
    have hstep : Walk start s start next := by
      apply stepWalk
      rw [hp]
      cases b <;> simp only [transfer, takeBit, eval, hs] <;> rfl
    refine hstep.trans (transferWalk start src dst after next hp hneq finish target ?_)
    have hlen : next src = rest := by simp [next, add, hneq]
    rw [hlen, show next = set (add s dst [b]) src rest by
      exact add_set_comm _ _ _ _ _ hneq]
    rw [add_set_comm _ _ _ _ _ hneq, add_add, set_set]
    simpa only [hs, List.reverse_cons] using hfinish
termination_by (s src).length
decreasing_by
  simp only [next, add, set_other _ _ _ _ hneq, set_same, hs, List.length_cons]
  omega


theorem unary_fields {limit : Nat} (label : Fin limit → Label) (final : Label)
    (dest : Tape) (hd : dest ≠ .input)
    (hp : ∀ i, program (label i) = copyUnary dest (label i) (nextAddress i label final))
    (x : Nat) (xs : List Nat) (hl : xs.length < limit) (s : Memory) (rest : List Bool) :
    Walk (label ⟨xs.length, hl⟩)
      (set s .input ((x :: xs).flatMap natE ++ rest)) final
      (set (add s dest ((x :: xs).flatMap natE).reverse) .input rest) := by
  induction xs generalizing x s with
  | nil =>
    have run := unary_copy s dest (label ⟨0, hl⟩) final
      (by simpa [nextAddress] using hp ⟨0, hl⟩) hd x rest
    simpa [natE, List.reverse_append, List.append_assoc] using run
  | cons y ys ih =>
    have hy : ys.length < limit := by simp only [List.length_cons] at hl; omega
    have hpc : nextAddress (⟨(y :: ys).length, hl⟩ : Fin limit) label final =
        label ⟨ys.length, hy⟩ := by simp [nextAddress]
    have run := unary_copy s dest (label ⟨(y :: ys).length, hl⟩) (label ⟨ys.length, hy⟩)
      (hpc ▸ hp ⟨(y :: ys).length, hl⟩) hd x ((y :: ys).flatMap natE ++ rest)
    have run' := ih y hy (add s dest (false :: List.replicate x true))
    have all := run.trans run'
    simpa [natE, add_add, List.reverse_append, List.append_assoc, List.flatMap_cons] using all

theorem read_cell (s : Memory) (c : Cell) (rest : List Bool) :
    Walk .cellHead (set s .input (cellBits c ++ rest)) .commitCell
      (set (add s .token (eventBits (Event.cell c)).reverse) .input rest) := by
  cases c with
  | literal v =>
    cases v with
    | none =>
      have h : Walk .cellHead (set s .input (cellBits (Cell.literal none) ++ rest)) .cellLiteral
          (set (add s .token [false, false, false, false]) .input (false :: rest)) := by
        apply stepWalk
        simp [program, takeBit, eval, pushBits, cellBits, set, add, Function.update_comm,
          Function.update_idem]
      have p : Walk .cellLiteral (set (add s .token [false, false, false, false]) .input (false :: rest))
          .commitCell (set (add s .token [false, false, false, false, false]) .input rest) := by
        apply stepWalk
        simp [program, takeBit, eval, set, add, Function.update_comm, Function.update_idem]
      exact h.trans p
    | some b =>
      have h : Walk .cellHead (set s .input (cellBits (Cell.literal (some b)) ++ rest)) .cellLiteral
          (set (add s .token [true, false, false, false]) .input (b :: rest)) := by
        apply stepWalk
        simp [program, takeBit, eval, pushBits, cellBits, set, add, Function.update_comm,
          Function.update_idem]
      have p : Walk .cellLiteral (set (add s .token [true, false, false, false]) .input (b :: rest))
          .commitCell (set (add s .token [b, true, false, false, false]) .input rest) := by
        apply stepWalk
        cases b <;>
          simp [program, takeBit, eval, set, add, Function.update_comm, Function.update_idem]
      exact h.trans p
  | copy k =>
    have head : Walk .cellHead (set s .input (cellBits (Cell.copy k) ++ rest)) (.cellAddress 2)
        (set (add s .token [false, true, false, false]) .input (addressBits k ++ rest)) := by
      apply stepWalk
      simp [program, takeBit, eval, pushBits, cellBits, set, add, Function.update_comm,
        Function.update_idem, List.append_assoc]
    rcases k with ⟨a, b, c⟩
    have more := unary_fields Label.cellAddress .commitCell .token (by decide) (fun _ => rfl)
      a [b, c] (by simp) (add s .token [false, true, false, false]) rest
    apply head.trans
    simpa [add_add, addressBits, cellBits, eventBits, List.reverse_append, List.append_assoc] using more
  | mul k j =>
    have head : Walk .cellHead (set s .input (cellBits (Cell.mul k j) ++ rest)) (.cellAddress 5)
        (set (add s .token [true, true, false, false]) .input
          (addressBits k ++ addressBits j ++ rest)) := by
      apply stepWalk
      simp [program, takeBit, eval, pushBits, cellBits, set, add, Function.update_comm,
        Function.update_idem, List.append_assoc]
    rcases k with ⟨a, b, c⟩
    rcases j with ⟨d, e, f⟩
    have more := unary_fields Label.cellAddress .commitCell .token (by decide) (fun _ => rfl)
      a [b, c, d, e, f] (by simp) (add s .token [true, true, false, false]) rest
    apply head.trans
    simpa [add_add, addressBits, cellBits, eventBits, List.reverse_append, List.append_assoc] using more

theorem read_out (s : Memory) (o : Out) (rest : List Bool) :
    Walk .outHead (set s .input (outBits o ++ rest)) .nextOut
      (set (add s .outRev (eventBits (Event.emit o)).reverse) .input rest) := by
  cases o with
  | literal b =>
    apply stepWalk
    cases b <;>
      simp [program, takeBit, eval, pushBits, outBits, eventBits, set, add,
        Function.update_comm, Function.update_idem]
  | test k b =>
    have head : Walk .outHead (set s .input (outBits (Out.test k b) ++ rest)) (.outAddress 2)
        (set (add s .outRev [b, true, false, true]) .input (addressBits k ++ rest)) := by
      apply stepWalk
      cases b <;>
        simp [program, takeBit, eval, pushBits, outBits, set, add, Function.update_comm,
          Function.update_idem, List.append_assoc]
    rcases k with ⟨u, i, j⟩
    have more := unary_fields Label.outAddress .nextOut .outRev (by decide) (fun _ => rfl)
      u [i, j] (by simp) (add s .outRev [b, true, false, true]) rest
    apply head.trans
    simpa [add_add, addressBits, outBits, eventBits, List.reverse_append, List.append_assoc] using more


def cellStream (cs : List Cell) : List Bool := cs.reverse.flatMap (eventBits ∘ Event.cell)

def rowLengths (rows : List (List Cell)) : List Bool :=
  rows.flatMap (fun row => natE row.length)

theorem cells_walk (cs : List Cell) (s : Memory) (rest : List Bool)
    (htoken : s .token = []) :
    Walk .nextCell
      (set (set s .cellsLeft (List.replicate cs.length true)) .input (cs.flatMap cellBits ++ rest))
      .nextRow (set (set (add s .cells (cellStream cs)) .cellsLeft []) .input rest) := by
  induction cs generalizing s with
  | nil =>
    apply stepWalk
    simp [program, eval, cellStream, set]
  | cons c cs ih =>
    let tail := cs.flatMap cellBits ++ rest
    let count := List.replicate cs.length true
    let base := set s .cellsLeft count
    have head : Walk .nextCell
        (set (set s .cellsLeft (List.replicate (c :: cs).length true))
          .input ((c :: cs).flatMap cellBits ++ rest))
        .cellHead (set base .input (cellBits c ++ tail)) := by
      apply stepWalk
      simp [program, eval, base, count, tail, set, Function.update_comm,
        Function.update_idem, List.replicate_succ, List.append_assoc]
    let tok := eventBits (Event.cell c)
    let ready := set (add base .token tok.reverse) .input tail
    have cell : Walk .cellHead (set base .input (cellBits c ++ tail)) .commitCell ready :=
      read_cell base c tail
    let grow := add s .cells tok
    have push : Walk .commitCell ready .nextCell (set (set grow .cellsLeft count) .input tail) := by
      apply transferWalk .commitCell .token .cells (.jump .nextCell) ready rfl (by decide)
      have hb : base .token = [] := by simpa [base] using htoken
      have hready : ready .token = tok.reverse := by simp [ready, add, hb]
      rw [hready, List.reverse_reverse]
      change (some Label.nextCell, set (add ready .cells tok) .token []) = _
      congr 1
      simp only [ready, base, grow, add, set_same]
      funext t
      cases t <;> simp [htoken]
    have htail := ih grow (by simpa [grow, add] using htoken)
    refine head.trans (cell.trans (push.trans ?_))
    simpa [cellStream, grow, tok, count, tail, add_add, List.reverse_cons, List.flatMap_append] using htail

theorem rows_walk (rows : List (List Cell)) (s : Memory) (rest : List Bool)
    (ht : s .token = []) (hc : s .cellsLeft = []) :
    Walk .nextRow
      (set (set s .rows (List.replicate rows.length true))
        .input (rows.flatMap (listBits cellBits) ++ rest))
      .commitMeta (set (set (add (add s .metadata (rowLengths rows).reverse)
        .cells (cellStream rows.flatten)) .rows []) .input rest) := by
  induction rows generalizing s with
  | nil =>
    apply stepWalk
    simp [program, eval, rowLengths, cellStream, set]
  | cons row rows ih =>
    let count := List.replicate rows.length true
    let base := set s .rows count
    let tail := rows.flatMap (listBits cellBits) ++ rest
    let body := row.flatMap cellBits ++ tail
    have head : Walk .nextRow
        (set (set s .rows (List.replicate (row :: rows).length true))
          .input ((row :: rows).flatMap (listBits cellBits) ++ rest))
        .cellCount (set base .input (List.replicate row.length true ++ false :: body)) := by
      apply stepWalk
      simp [program, eval, base, count, body, tail, set, listBits, natE, Function.update_comm,
        Function.update_idem, List.replicate_succ, List.append_assoc]
    let metaTape := add s .metadata (natE row.length).reverse
    let metabase := set metaTape .rows count
    have countStep : Walk .cellCount (set base .input (List.replicate row.length true ++ false :: body))
        .nextCell (set (set metabase .cellsLeft (List.replicate row.length true)) .input body) := by
      have h := unary_count_and_copy base .cellsLeft .cellCount .nextCell rfl (by decide) (by decide)
        row.length body
      convert h using 2
      funext t
      cases t <;> simp [base, metaTape, metabase, add, natE, List.reverse_append, hc]
    have cells := cells_walk row metabase tail (by simpa [metabase, metaTape, add] using ht)
    let grow := add metaTape .cells (cellStream row)
    have finishCell : (set (set (add metabase .cells (cellStream row)) .cellsLeft []) .input tail) =
        set (set grow .rows count) .input tail := by
      funext t
      cases t <;> simp [metabase, grow, metaTape, add, hc]
    rw [finishCell] at cells
    have many := ih grow (by simpa [grow, metaTape, add] using ht)
      (by simpa [grow, metaTape, add] using hc)
    refine head.trans (countStep.trans (cells.trans ?_))
    simpa [grow, metaTape, rowLengths, cellStream, add_add,
      add_comm _ Tape.cells Tape.metadata _ _ (by decide),
      List.reverse_append, List.flatMap_cons, List.flatten_cons, List.flatMap_append] using many


theorem read_block (b : Block) (s : Memory) (rest : List Bool)
    (hm : s .metadata = []) (ht : s .token = []) (hc : s .cellsLeft = [])
    (hr : s .rows = []) (hcs : s .cells = []) (hh : s .hold = []) :
    Walk .node (set s .input (blockBits b ++ rest)) .nextBlock
      (set (add s .done (cellStream (Block.rows b).flatten ++ eventBits (Event.close (shape b)))) .input rest) := by
  rcases b with ⟨node, rows⟩
  let rdata := rows.flatMap (listBits cellBits) ++ rest
  let sm := add s .metadata (natE node).reverse
  let header := natE node ++ natE rows.length
  let sh := add s .metadata header.reverse
  have start : Walk .node (set s .input (blockBits (Block.mk node rows) ++ rest)) .rowCount
      (set sm .input (List.replicate rows.length true ++ false :: rdata)) := by
    have h := unary_copy s .metadata .node .rowCount rfl (by decide) node
      (List.replicate rows.length true ++ false :: rdata)
    simpa [natE, sm, rdata, listBits, blockBits, List.reverse_append, List.append_assoc] using h
  have rcount : Walk .rowCount (set sm .input (List.replicate rows.length true ++ false :: rdata))
      .nextRow (set (set sh .rows (List.replicate rows.length true)) .input rdata) := by
    have h := unary_count_and_copy sm .rows .rowCount .nextRow rfl (by decide) (by decide)
      rows.length rdata
    simpa [sm, sh, header, natE, List.reverse_append, add_add, add, hr, List.append_assoc] using h
  let metadata := (header ++ rowLengths rows).reverse
  let cs := cellStream rows.flatten
  let assembled := add (add s .metadata metadata) .cells cs
  have body : Walk .nextRow (set (set sh .rows (List.replicate rows.length true)) .input rdata)
      .commitMeta (set assembled .input rest) := by
    have h := rows_walk rows sh rest (by simpa [sh, add] using ht) (by simpa [sh, add] using hc)
    convert h using 2 <;> try rfl
    funext t
    cases t <;> simp [assembled, sh, header, metadata, cs, add, hr, List.reverse_append, List.append_assoc]
  let closed := eventBits (Event.close (shape (Block.mk node rows)))
  let closeDone := add s .done closed
  let afterMeta := set (add closeDone .cells cs) .input rest
  have metaTape : Walk .commitMeta (set assembled .input rest) .cellsToHold afterMeta := by
    apply transferWalk .commitMeta .metadata .done
      (pushBits .done [true, false] (.jump .cellsToHold)) _ rfl (by decide)
    have hx : (set assembled .input rest) .metadata = metadata := by
      simp [assembled, add, hm]
    rw [hx, show metadata.reverse = header ++ rowLengths rows by simp [metadata]]
    simp only [pushBits, List.foldr_cons, List.foldr_nil, eval]
    simp only [eval, Prod.mk.injEq, true_and]
    funext t
    cases t <;> simp [assembled, afterMeta, closeDone, closed, add, hm, header, cs,
      List.append_assoc, rowLengths, listBits, shape, eventBits, List.flatMap_map, Function.comp_def]
  have toHold : Walk .cellsToHold afterMeta .holdToDone
      (set (add closeDone .hold cs.reverse) .input rest) := by
    apply transferWalk .cellsToHold .cells .hold (.jump .holdToDone) _ rfl (by decide)
    have hx : afterMeta .cells = cs := by simp [afterMeta, closeDone, add, hcs]
    rw [hx]
    simp only [eval, Prod.mk.injEq, true_and]
    funext t
    cases t <;> simp [afterMeta, closeDone, add, hcs]
  have toDone : Walk .holdToDone (set (add closeDone .hold cs.reverse) .input rest)
      .nextBlock (set (add s .done (cs ++ closed)) .input rest) := by
    apply transferWalk .holdToDone .hold .done (.jump .nextBlock) _ rfl (by decide)
    have hx : (set (add closeDone .hold cs.reverse) .input rest) .hold = cs.reverse := by
      simp [closeDone, add, hh]
    rw [hx, List.reverse_reverse]
    simp only [eval, Prod.mk.injEq, true_and]
    funext t
    cases t <;> simp [closeDone, add, hh, List.append_assoc]
  exact start.trans (rcount.trans (body.trans (metaTape.trans (toHold.trans toDone))))

theorem blocks_walk (bs : List Block) (s : Memory) (rest : List Bool)
    (hm : s .metadata = []) (ht : s .token = []) (hc : s .cellsLeft = [])
    (hr : s .rows = []) (hcs : s .cells = []) (hh : s .hold = []) :
    Walk .nextBlock
      (set (set s .blocks (List.replicate bs.length true)) .input (bs.flatMap blockBits ++ rest))
      .outCount (set (set (add s .done (streamBits (blockEvents bs))) .blocks []) .input rest) := by
  induction bs generalizing s with
  | nil =>
    apply stepWalk
    simp [program, eval, blockEvents, streamBits, set]
  | cons b bs ih =>
    let count := List.replicate bs.length true
    let base := set s .blocks count
    let tail := bs.flatMap blockBits ++ rest
    have head : Walk .nextBlock
        (set (set s .blocks (List.replicate (b :: bs).length true))
          .input ((b :: bs).flatMap blockBits ++ rest))
        .node (set base .input (blockBits b ++ tail)) := by
      apply stepWalk
      simp [program, eval, base, count, tail, set, Function.update_comm,
        Function.update_idem, List.replicate_succ, List.append_assoc]
    have one := read_block b base tail
      (by simpa [base] using hm) (by simpa [base] using ht) (by simpa [base] using hc)
      (by simpa [base] using hr) (by simpa [base] using hcs) (by simpa [base] using hh)
    let file := cellStream (Block.rows b).flatten ++ eventBits (Event.close (shape b))
    let grow := add s .done file
    rw [show add base .done file = set grow .blocks count by
      exact add_set_comm s .blocks .done count file (by decide)] at one
    refine head.trans (one.trans ?_)
    have many := ih grow (by simpa [grow, add] using hm) (by simpa [grow, add] using ht)
      (by simpa [grow, add] using hc) (by simpa [grow, add] using hr)
      (by simpa [grow, add] using hcs) (by simpa [grow, add] using hh)
    simpa only [grow, file, cellStream, add_add, streamBits, blockEvents, count, tail,
      List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
      List.append_assoc, List.append_nil, Function.comp_def] using many

theorem outs_walk (os : List Out) (s : Memory) (rest : List Bool) :
    Walk .nextOut
      (set (set s .outsLeft (List.replicate os.length true)) .input (os.flatMap outBits ++ rest))
      .outToOutput (set (set (add s .outRev (streamBits (os.map Event.emit)).reverse)
        .outsLeft []) .input rest) := by
  induction os generalizing s with
  | nil =>
    apply stepWalk
    simp [program, eval, streamBits, set]
  | cons o os ih =>
    let base := set s .outsLeft (List.replicate os.length true)
    let tail := os.flatMap outBits ++ rest
    have head : Walk .nextOut
        (set (set s .outsLeft (List.replicate (o :: os).length true))
          .input ((o :: os).flatMap outBits ++ rest)) .outHead
        (set base .input (outBits o ++ tail)) := by
      apply stepWalk
      simp [program, eval, base, tail, set, Function.update_comm,
        Function.update_idem, List.replicate_succ, List.append_assoc]
    have one := read_out base o tail
    let grow := add s .outRev (eventBits (Event.emit o)).reverse
    rw [show add base .outRev (eventBits (Event.emit o)).reverse =
        set grow .outsLeft (List.replicate os.length true) by
      exact add_set_comm _ _ _ _ _ (by decide)] at one
    refine head.trans (one.trans ?_)
    simpa [grow, add_add, streamBits, List.reverse_append, List.flatMap_cons] using ih grow


def blank : Memory := fun _ => []

def inputMemory (s : List Bool) : Memory := set blank .input s

theorem plan_walk (p : Plan) :
    Walk .blockCount (inputMemory (planBits p)) cleanup
      (set blank .output (true :: streamBits (events p))) := by
  rcases p with ⟨bs, os⟩
  let bsOutput := streamBits (blockEvents bs)
  let osOutput := streamBits (os.map Event.emit)
  let bsMem := set blank .done bsOutput
  let osMem := set bsMem .outRev osOutput.reverse
  have start : Walk .blockCount (inputMemory (planBits (Plan.mk bs os))) .nextBlock
      (set (set blank .blocks (List.replicate bs.length true)) .input
        (bs.flatMap blockBits ++ listBits outBits os)) := by
    simpa [inputMemory, blank, planBits, listBits, natE, add, List.append_assoc] using
      unary_counter blank .blocks .blockCount .nextBlock rfl (by decide)
        bs.length (bs.flatMap blockBits ++ listBits outBits os)
  have blocks : Walk .nextBlock (set (set blank .blocks (List.replicate bs.length true)) .input
        (bs.flatMap blockBits ++ listBits outBits os))
      .outCount (set bsMem .input (listBits outBits os)) := by
    have h := blocks_walk bs blank (listBits outBits os) rfl rfl rfl rfl rfl rfl
    have he : set (set (add blank .done (streamBits (blockEvents bs))) .blocks [])
        .input (listBits outBits os) = set bsMem .input (listBits outBits os) := by
      funext t
      cases t <;> simp [blank, bsMem, bsOutput, add]
    rwa [he] at h
  have count : Walk .outCount (set bsMem .input (listBits outBits os)) .nextOut
      (set (set bsMem .outsLeft (List.replicate os.length true)) .input (os.flatMap outBits)) := by
    simpa [listBits, natE, add, bsMem, blank, List.append_assoc] using
      unary_counter bsMem .outsLeft .outCount .nextOut rfl (by decide) os.length (os.flatMap outBits)
  have outs : Walk .nextOut
      (set (set bsMem .outsLeft (List.replicate os.length true)) .input (os.flatMap outBits))
      .outToOutput osMem := by
    have h := outs_walk os bsMem []
    have he : set (set (add bsMem .outRev (streamBits (os.map Event.emit)).reverse)
        .outsLeft []) .input [] = osMem := by
      funext t
      cases t <;> simp [blank, bsMem, osMem, osOutput, add]
    rw [he] at h
    simpa only [List.append_nil] using h
  let finishedOut := set bsMem .output osOutput
  have toOutput : Walk .outToOutput osMem .doneToCarry finishedOut := by
    apply transferWalk .outToOutput .outRev .output (.jump .doneToCarry) osMem rfl (by decide)
    simp only [eval, Prod.mk.injEq, true_and]
    funext t
    cases t <;> simp [finishedOut, osMem, bsMem, blank, add]
  let pending := set (set blank .output osOutput) .carry bsOutput.reverse
  have toCarry : Walk .doneToCarry finishedOut .carryToOutput pending := by
    apply transferWalk .doneToCarry .done .carry (.jump .carryToOutput) finishedOut rfl (by decide)
    simp only [eval, Prod.mk.injEq, true_and]
    funext t
    cases t <;> simp [pending, finishedOut, bsMem, blank, add]
  have finishOut : Walk .carryToOutput pending .tag (set blank .output (bsOutput ++ osOutput)) := by
    apply transferWalk .carryToOutput .carry .output (.jump .tag) pending rfl (by decide)
    simp only [eval, Prod.mk.injEq, true_and]
    funext t
    cases t <;> simp [pending, blank, add]
  have tag : Walk .tag (set blank .output (bsOutput ++ osOutput)) cleanup
      (set blank .output (true :: streamBits (events (Plan.mk bs os)))) := by
    apply stepWalk
    simp [program, eval, set, bsOutput, osOutput, streamBits, events]
  exact start.trans (blocks.trans (count.trans (outs.trans (toOutput.trans
    (toCarry.trans (finishOut.trans tag))))))

theorem cleanup_empty (out : List Bool) (n : Fin 12) :
    Reaches machine.step (config (some (.clean n)) (set blank .output out)) (haltList machine out) := by
  have hneq : cleanTape n ≠ .output := by fin_cases n <;> decide +kernel
  have hempty : (set blank .output out) (cleanTape n) = [] := by simp [hneq, blank]
  have hstep : Walk (.clean n) (set blank .output out)
      (nextAddress n .clean .finish) (set blank .output out) := by
    apply stepWalk
    simp only [program, eval, hempty]
  by_cases hn : n.val = 0
  · have head : Walk (.clean n) (set blank .output out) .finish (set blank .output out) := by
      simpa [nextAddress, hn] using hstep
    refine Relation.ReflTransGen.trans head (Relation.ReflTransGen.single ?_)
    change machine.step (config (some .finish) (set blank .output out)) = some _
    rw [transition]
    congr 1
    exact clean_eq_halt _ (fun i => by
      have : cleanTape i ≠ .output := by fin_cases i <;> decide +kernel
      exact set_other blank .output (cleanTape i) out this)
  · have head : Walk (.clean n) (set blank .output out)
        (.clean ⟨n.val - 1, by omega⟩) (set blank .output out) := by
      simpa [nextAddress, hn] using hstep
    exact Relation.ReflTransGen.trans head (cleanup_empty out ⟨n.val - 1, by omega⟩)
termination_by n.val
decreasing_by omega

theorem reaches_of_evals {a b : machine.Cfg} (h : EvalsTo machine.step a (some b)) :
    Reaches machine.step a b := by
  rcases h with ⟨n, hn⟩
  induction n generalizing b with
  | zero => simp at hn; subst b; exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hn
    change ((flip bind machine.step)^[n] (some a)).bind machine.step = some b at hn
    cases hs : (flip bind machine.step)^[n] (some a) with
    | none => rw [hs] at hn; contradiction
    | some c =>
      have hc := ih hs
      rw [hs] at hn
      exact Relation.ReflTransGen.tail hc hn

def result (s : List Bool) : List Bool :=
  (haltIn (some .blockCount) (inputMemory s) True.intro).1

theorem height (s : List Bool) :
    (potential (some .blockCount) (inputMemory s)).toNat = 128 * s.length + 14 := by
  have henergy : energy (inputMemory s) = 128 * (s.length : Int) := by
    unfold energy
    rw [Finset.sum_eq_single .input]
    · simp [weight, inputMemory]
    · intro t _ ht
      simp [inputMemory, blank, ht]
    · simp
  change (energy (inputMemory s) + 14).toNat = _
  rw [henergy]
  omega

theorem result_poly :
    Nonempty (TM2ComputableInPolyTime id id result) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C 128 * Polynomial.X + Polynomial.C 14
            outputsFun := ?_ }⟩
  intro s
  simp only [Equiv.refl, id_eq]
  rw [List.map_id, List.map_id]
  have hinit : initList machine s = config (some .blockCount) (inputMemory s) := by
    unfold initList config
    congr 1
    funext t
    cases t <;> rfl
  rw [TM2OutputsInTime, hinit, Option.map_some]
  have h := (haltIn (some .blockCount) (inputMemory s) True.intro).2
  simpa only [result, height, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] using h

theorem result_correct (p : Plan) :
    result (planBits p) = true :: streamBits (events p) := by
  let bits := planBits p
  let expected := true :: streamBits (events p)
  have timed := (haltIn (some .blockCount) (inputMemory bits) True.intro).2
  have run₁ := reaches_of_evals timed.toEvalsTo
  have run₂ : Reaches machine.step (config (some .blockCount) (inputMemory bits))
      (haltList machine expected) :=
    Relation.ReflTransGen.trans (plan_walk p) (cleanup_empty expected 11)
  have mem₁ := mem_eval.mpr ⟨run₁, rfl⟩
  have mem₂ := mem_eval.mpr ⟨run₂, rfl⟩
  have same := Part.mem_unique mem₁ mem₂
  have proj := congrArg (fun c : machine.Cfg => c.stk .output) same
  exact proj

end PacketOrder

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1


theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1.H1 :=
  ⟨_, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1.PacketOrder.result_poly, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1.PacketOrder.result_correct⟩
