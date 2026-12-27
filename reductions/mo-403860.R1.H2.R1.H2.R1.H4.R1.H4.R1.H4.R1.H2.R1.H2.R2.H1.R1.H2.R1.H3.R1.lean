import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Turing StateTransition
open private Sign Address Table Cell Cell.literal Cell.copy Cell.mul Block Block.node Block.rows
  Out Out.literal Out.test Plan Plan.blocks Plan.output lookup evalCell cellAt install evaluate run planBits cellBits listBits blockBits outBits from
  OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1

namespace VM

private abbrev Val := Option Bool

private def prodVal : Val → Val → Val
  | some a, some b => some (a == b)
  | _, _ => none

private inductive Op where
  | save (v : Val)
  | saveA
  | saveProduct
  | shift
  | restore
  | readA
  | readB
  | zeroA
  | zeroB
  | emit (b : Bool)
  | test (b : Bool)
  deriving Inhabited

private def opCode : Op → List Bool
  | .save none    => [false, false, false, false]
  | .save (some false) => [false, false, false, true]
  | .save (some true)  => [false, false, true, false]
  | .saveA        => [false, false, true, true]
  | .saveProduct  => [false, true, false, false]
  | .shift        => [false, true, false, true]
  | .restore      => [false, true, true, false]
  | .readA        => [false, true, true, true]
  | .readB        => [true, false, false, false]
  | .emit false   => [true, false, false, true]
  | .emit true    => [true, false, true, false]
  | .test false   => [true, false, true, true]
  | .test true    => [true, true, false, false]
  | .zeroA        => [true, true, false, true]
  | .zeroB        => [true, true, true, false]

private def opOf : Bool → Bool → Bool → Bool → Op
  | false, false, false, false => .save none
  | false, false, false, true => .save (some false)
  | false, false, true, false => .save (some true)
  | false, false, true, true => .saveA
  | false, true, false, false => .saveProduct
  | false, true, false, true => .shift
  | false, true, true, false => .restore
  | false, true, true, true => .readA
  | true, false, false, false => .readB
  | true, false, false, true => .emit false
  | true, false, true, false => .emit true
  | true, false, true, true => .test false
  | true, true, false, false => .test true
  | true, true, false, true => .zeroA
  | true, true, true, _ => .zeroB

private def opAt (s : List Bool) : Op :=
  opOf (s.headD false) (s.tail.headD false) (s.tail.tail.headD false)
    (s.tail.tail.tail.headD false)

private def skipCode (s : List Bool) : List Bool := s.tail.tail.tail.tail

private structure Store where
  mem : List Val
  tmp : List Val
  rev : List Bool
  a : Val
  b : Val

private def emptyStore : Store := ⟨[], [], [], none, none⟩

private def applyOp (o : Op) (s : Store) : Store :=
  match o with
  | .save v => {s with mem := v :: s.mem}
  | .saveA => {s with mem := s.a :: s.mem}
  | .saveProduct => {s with mem := prodVal s.a s.b :: s.mem}
  | .shift => match s.mem with
    | [] => s
    | x :: xs => {s with mem := xs, tmp := x :: s.tmp}
  | .restore => match s.tmp with
    | [] => s
    | x :: xs => {s with mem := x :: s.mem, tmp := xs}
  | .readA => {s with a := s.mem.headD none}
  | .readB => {s with b := s.mem.headD none}
  | .zeroA => {s with a := none}
  | .zeroB => {s with b := none}
  | .emit b => {s with rev := b :: s.rev}
  | .test b => {s with rev := (s.a == some b) :: s.rev}

private def used (s : Store) : ℕ := s.mem.length + s.tmp.length + s.rev.length

theorem used_apply (o : Op) (s : Store) : used (applyOp o s) ≤ used s + 1 := by
  cases s with
  | mk mem tmp rev a b =>
    cases o <;> cases mem <;> cases tmp <;> simp [used, applyOp] <;> omega

theorem skip_lt {s : List Bool} (hn : s ≠ []) : (skipCode s).length < s.length := by
  simp only [skipCode, List.length_tail]
  cases s with
  | nil => contradiction
  | cons => simp only [List.length_cons]; omega

private def interpret (s : List Bool) (st : Store) : List Bool :=
  if hn : s = [] then st.rev.reverse
  else interpret (skipCode s) (applyOp (opAt s) st)
termination_by s.length
decreasing_by exact skip_lt hn

private def encodeOps (p : List Op) : List Bool := p.flatMap opCode

private def runOps (p : List Op) : List Bool := (p.foldl (fun s o => applyOp o s) emptyStore).rev.reverse

theorem interpret_code (o : Op) (rest : List Bool) (s : Store) :
    interpret (opCode o ++ rest) s = interpret rest (applyOp o s) := by
  rw [interpret]
  cases o with
  | save v => cases v with
    | none => rfl
    | some b => cases b <;> rfl
  | emit b | test b => cases b <;> rfl
  | _ => rfl

theorem interpret_ops (p : List Op) (s : Store) :
    interpret (encodeOps p) s = (p.foldl (fun s o => applyOp o s) s).rev.reverse := by
  induction p generalizing s with
  | nil => rw [encodeOps, List.flatMap_nil, interpret]; rfl
  | cons o p ih =>
    change interpret (opCode o ++ encodeOps p) s = _
    rw [interpret_code, ih]
    rfl

end VM


open VM

private abbrev Shape := Nat × List Nat

private def shape (b : Block) : Shape := ((Block.node b), (Block.rows b).map List.length)

private def rowIndex : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | n :: _, 0, j => if j < n then some j else none
  | n :: ns, i + 1, j => (rowIndex ns i j).map (n + ·)

-- The newest block shadows older blocks for the same node, even at missing cells.
private def locate : List Shape → Address → Option Nat
  | [], _ => none
  | (t, sizes) :: xs, (u, i, j) =>
    if u = t then rowIndex sizes i j else (locate xs (u, i, j)).map (sizes.sum + ·)

private def atIndex (mem : List Val) (idx : Option Nat) : Val :=
  idx.elim none (fun n => mem[n]?.getD none)

theorem atIndex_append (front mem : List Val) (idx : Option Nat) :
    atIndex (front ++ mem) (idx.map (front.length + ·)) = atIndex mem idx := by
  cases idx with
  | none => rfl
  | some n =>
    change ((front ++ mem)[front.length + n]?).getD none = mem[n]?.getD none
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem rowIndex_correct (rows : List (List Val)) (suffix : List Val) (i j : Nat) :
    atIndex (rows.flatten ++ suffix) (rowIndex (rows.map List.length) i j) =
      (((rows[i]?).getD [])[j]?).getD none := by
  induction rows generalizing i with
  | nil => simp [rowIndex, atIndex]
  | cons row rows ih =>
    cases i with
    | zero =>
      simp only [List.map_cons, rowIndex, List.flatten_cons, List.append_assoc,
        List.getElem?_cons_zero, Option.getD_some]
      split
      · rename_i h
        change ((row ++ (rows.flatten ++ suffix))[j]?).getD none = _
        rw [List.getElem?_append_left h]
      · rename_i h
        have hn : row[j]? = none := List.getElem?_eq_none (by omega)
        simp [atIndex, hn]
    | succ i =>
      simpa only [List.map_cons, rowIndex, List.flatten_cons, List.append_assoc,
        List.getElem?_cons_succ, atIndex_append] using ih i

private def memOf (tab : Table) (b : Block) : List Val :=
  (Block.rows b).flatten.map (evalCell tab)

theorem locate_install (tab : Table) (b : Block) (layout : List Shape) (mem : List Val)
    (hmem : ∀ k, atIndex mem (locate layout k) = lookup tab k) (k : Address) :
    atIndex (memOf tab b ++ mem) (locate (shape b :: layout) k) =
      lookup (install b tab) k := by
  rcases k with ⟨t, i, j⟩
  by_cases h : t = (Block.node b)
  · subst t
    let rows := (Block.rows b).map (List.map (evalCell tab))
    have hflat : rows.flatten = memOf tab b := by
      simp [rows, memOf, List.map_flatten]
    have hlen : rows.map List.length = (Block.rows b).map List.length := by
      simp [rows, List.map_map, Function.comp_def]
    unfold locate shape lookup install
    simp only [if_true]
    rw [← hflat, ← hlen, rowIndex_correct]
    simp only [rows, List.getElem?_map]
    cases hr : (Block.rows b)[i]? with
    | none => simp [cellAt, hr, evalCell]
    | some r =>
      simp only [Option.map_some, Option.getD_some, List.getElem?_map]
      unfold cellAt
      simp only [hr, Option.getD_some]
      cases r[j]? <;> rfl
  · have hlen : (memOf tab b).length = (shape b).2.sum := by
      simp [memOf, shape, List.length_flatten, Function.comp_def]
    simp only [locate, shape, h, if_false, lookup, install]
    rw [← show (memOf tab b).length = ((Block.rows b).map List.length).sum from hlen, atIndex_append]
    exact hmem (t, i, j)

private def stepOps (s : Store) (ops : List Op) : Store :=
  ops.foldl (fun st o => applyOp o st) s

theorem stepOps_append (s : Store) (xs ys : List Op) :
    stepOps s (xs ++ ys) = stepOps (stepOps s xs) ys := List.foldl_append

theorem shifts (n : Nat) (s : Store) (h : n ≤ s.mem.length) :
    stepOps s (List.replicate n .shift) =
      { s with mem := s.mem.drop n, tmp := (s.mem.take n).reverse ++ s.tmp } := by
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    obtain ⟨mem, tmp, rev, a, b⟩ := s
    cases mem with
    | nil => simp at h
    | cons x xs =>
      have hn : n ≤ xs.length := Nat.le_of_succ_le_succ h
      change stepOps (⟨xs, x :: tmp, rev, a, b⟩ : Store) (List.replicate n .shift) = _
      rw [ih _ hn]
      simp [List.reverse_cons, List.append_assoc]

theorem restores (n : Nat) (s : Store) (h : n ≤ s.tmp.length) :
    stepOps s (List.replicate n .restore) =
      { s with tmp := s.tmp.drop n, mem := (s.tmp.take n).reverse ++ s.mem } := by
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    obtain ⟨mem, tmp, rev, a, b⟩ := s
    cases tmp with
    | nil => simp at h
    | cons x xs =>
      have hn : n ≤ xs.length := Nat.le_of_succ_le_succ h
      change stepOps (⟨x :: mem, xs, rev, a, b⟩ : Store) (List.replicate n .restore) = _
      rw [ih _ hn]
      simp [List.reverse_cons, List.append_assoc]

-- Read one slot and restore the stack before any other instruction uses it.
private def fetch (which : Bool) (idx : Option Nat) : List Op :=
  match idx with
  | none => [if which then .zeroA else .zeroB]
  | some n =>
    List.replicate n .shift ++ [if which then .readA else .readB] ++ List.replicate n .restore

theorem fetch_correct (s : Store) (ht : s.tmp = []) (which : Bool) (idx : Option Nat)
    (h : ∀ n, idx = some n → n ≤ s.mem.length) :
    stepOps s (fetch which idx) =
      if which then {s with a := atIndex s.mem idx} else {s with b := atIndex s.mem idx} := by
  cases idx with
  | none => cases which <;> rfl
  | some n =>
    have hn := h n rfl
    have takeRev : ((s.mem.take n).reverse).take n = (s.mem.take n).reverse :=
      List.take_of_length_le (by simp [List.length_take])
    unfold fetch
    rw [stepOps_append, stepOps_append, shifts n s hn]
    cases which <;>
      simp only [cond_false, cond_true, if_false, if_true, Bool.false_eq_true, stepOps,
        List.foldl_cons, List.foldl_nil, applyOp, ht, List.append_nil] <;>
      change stepOps _ (List.replicate n .restore) = _ <;>
      rw [restores] <;>
      simp [List.length_take, Nat.min_eq_left hn, List.headD_eq_head?_getD, List.head?_drop,
        atIndex, takeRev, List.drop_eq_nil_of_le]

theorem rowIndex_lt {sizes : List Nat} {i j n : Nat} (h : rowIndex sizes i j = some n) :
    n < sizes.sum := by
  induction sizes generalizing i n with
  | nil => simp [rowIndex] at h
  | cons m ms ih =>
    cases i with
    | zero =>
      simp only [rowIndex] at h
      split at h
      · cases h
        simp only [List.sum_cons]
        omega
      · contradiction
    | succ i =>
      simp only [rowIndex] at h
      cases he : rowIndex ms i j with
      | none => simp [he] at h
      | some k =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        have := ih he
        simp only [List.sum_cons]
        omega

private def slots (layout : List Shape) : Nat := (layout.map fun s => s.2.sum).sum

theorem locate_lt {layout : List Shape} {k : Address} {n : Nat}
    (h : locate layout k = some n) : n < slots layout := by
  induction layout generalizing n with
  | nil => simp [locate] at h
  | cons p ps ih =>
    obtain ⟨t, i, j⟩ := k
    obtain ⟨u, sizes⟩ := p
    simp only [locate] at h
    simp only [slots, List.map_cons, List.sum_cons] at ih ⊢
    split at h
    · have := rowIndex_lt h
      omega
    · cases he : locate ps (t, i, j) with
      | none => simp [he] at h
      | some a =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        have := ih he
        omega

private def refAt (layout : List Shape) (offset : Nat) (k : Address) : Option Nat :=
  (locate layout k).map (offset + ·)

theorem refAt_le (layout : List Shape) (front mem : List Val) (h : mem.length = slots layout)
    (k : Address) (n : Nat) (hn : refAt layout front.length k = some n) :
    n ≤ (front ++ mem).length := by
  unfold refAt at hn
  cases hk : locate layout k with
  | none => simp [hk] at hn
  | some j =>
    simp only [hk, Option.map_some, Option.some.injEq] at hn
    have := locate_lt hk
    simp only [List.length_append]
    omega

private def lowerCell (layout : List Shape) (offset : Nat) : Cell → List Op
  | Cell.literal v => [.save v]
  | Cell.copy k => fetch true (refAt layout offset k) ++ [.saveA]
  | Cell.mul k l => fetch true (refAt layout offset k) ++
      fetch false (refAt layout offset l) ++ [.saveProduct]

theorem lowerCell_correct (layout : List Shape) (front mem : List Val) (tab : Table)
    (hsize : mem.length = slots layout)
    (hmem : ∀ k, atIndex mem (locate layout k) = lookup tab k)
    (rev : List Bool) (a b : Val) (c : Cell) :
    let s := stepOps ⟨front ++ mem, [], rev, a, b⟩ (lowerCell layout front.length c)
    s.mem = evalCell tab c :: (front ++ mem) ∧ s.tmp = [] ∧ s.rev = rev := by
  have fetchA (k : Address) (a b : Val) :
      stepOps ⟨front ++ mem, [], rev, a, b⟩ (fetch true (refAt layout front.length k)) =
        ⟨front ++ mem, [], rev, lookup tab k, b⟩ := by
    rw [fetch_correct _ rfl _ _ (refAt_le layout front mem hsize k)]
    simp only [refAt, if_true, atIndex_append, hmem]
  have fetchB (k : Address) (a b : Val) :
      stepOps ⟨front ++ mem, [], rev, a, b⟩ (fetch false (refAt layout front.length k)) =
        ⟨front ++ mem, [], rev, a, lookup tab k⟩ := by
    rw [fetch_correct _ rfl _ _ (refAt_le layout front mem hsize k)]
    simp only [refAt, Bool.false_eq_true, if_false, atIndex_append, hmem]
  cases c with
  | literal v => exact ⟨rfl, rfl, rfl⟩
  | copy k =>
    dsimp only [lowerCell]
    rw [stepOps_append, fetchA]
    exact ⟨rfl, rfl, rfl⟩
  | mul k l =>
    dsimp only [lowerCell]
    rw [stepOps_append, stepOps_append, fetchA, fetchB]
    exact ⟨rfl, rfl, rfl⟩

theorem Store.rebuild (s : Store) (mem tmp : List Val) (rev : List Bool)
    (hm : s.mem = mem) (ht : s.tmp = tmp) (hr : s.rev = rev) :
    s = ⟨mem, tmp, rev, s.a, s.b⟩ := by
  cases s
  simp_all

private def lowerCells (layout : List Shape) : Nat → List Cell → List Op
  | _, [] => []
  | n, c :: cs => lowerCell layout n c ++ lowerCells layout (n + 1) cs

theorem lowerCells_correct (layout : List Shape) (mem : List Val) (tab : Table)
    (hsize : mem.length = slots layout)
    (hmem : ∀ k, atIndex mem (locate layout k) = lookup tab k)
    (cs : List Cell) (front : List Val) (rev : List Bool) (a b : Val) :
    let s := stepOps ⟨front ++ mem, [], rev, a, b⟩ (lowerCells layout front.length cs)
    s.mem = (cs.map (evalCell tab)).reverse ++ front ++ mem ∧ s.tmp = [] ∧ s.rev = rev := by
  induction cs generalizing front a b with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c cs ih =>
    dsimp only [lowerCells]
    rw [stepOps_append]
    let s := stepOps ⟨front ++ mem, [], rev, a, b⟩ (lowerCell layout front.length c)
    obtain ⟨hm, ht, hr⟩ := lowerCell_correct layout front mem tab hsize hmem rev a b c
    have eq : s = ⟨(evalCell tab c :: front) ++ mem, [], rev, s.a, s.b⟩ :=
      Store.rebuild s _ _ _ hm ht hr
    change (stepOps s (lowerCells layout (front.length + 1) cs)).mem = _ ∧
      (stepOps s (lowerCells layout (front.length + 1) cs)).tmp = [] ∧
      (stepOps s (lowerCells layout (front.length + 1) cs)).rev = rev
    rw [eq]
    simpa [List.reverse_cons, List.append_assoc] using ih (evalCell tab c :: front) s.a s.b

-- The plan installs its blocks from right to left. Push each block in reverse row order.
private def lowerBlocks : List Block → List Op
  | [] => []
  | b :: bs => lowerBlocks bs ++ lowerCells (bs.map shape) 0 (Block.rows b).flatten.reverse

theorem lowerBlocks_correct (bs : List Block) :
    let s := stepOps emptyStore (lowerBlocks bs)
    s.mem.length = slots (bs.map shape) ∧ s.tmp = [] ∧ s.rev = [] ∧
      ∀ k, atIndex s.mem (locate (bs.map shape) k) = lookup (evaluate bs) k := by
  induction bs with
  | nil => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | cons b bs ih =>
    dsimp only [lowerBlocks]
    rw [stepOps_append]
    let s := stepOps emptyStore (lowerBlocks bs)
    obtain ⟨hl, ht, hr, hk⟩ := ih
    have eq : s = ⟨s.mem, [], [], s.a, s.b⟩ := Store.rebuild s _ _ _ rfl ht hr
    have hh := lowerCells_correct (bs.map shape) s.mem (evaluate bs) hl hk
      (Block.rows b).flatten.reverse [] [] s.a s.b
    simp only [List.length_nil, List.nil_append, List.append_nil, List.map_reverse, List.reverse_reverse] at hh
    rw [← eq] at hh
    obtain ⟨hm, ht', hr'⟩ := hh
    refine ⟨?_, ht', hr', ?_⟩
    · rw [hm, List.length_append, List.length_map, List.length_flatten, hl]
      rfl
    · intro k
      rw [hm]
      exact locate_install (evaluate bs) b (bs.map shape) s.mem hk k

private def bitOut (tab : Table) : Out → Bool
  | Out.literal b => b
  | Out.test k b => lookup tab k == some b

private def lowerOut (layout : List Shape) : Out → List Op
  | Out.literal b => [.emit b]
  | Out.test k b => fetch true (locate layout k) ++ [.test b]

theorem lowerOut_correct (layout : List Shape) (tab : Table) (o : Out) (s : Store)
    (hl : s.mem.length = slots layout) (ht : s.tmp = [])
    (hk : ∀ k, atIndex s.mem (locate layout k) = lookup tab k) :
    let t := stepOps s (lowerOut layout o)
    t.mem = s.mem ∧ t.tmp = [] ∧ t.rev = bitOut tab o :: s.rev := by
  cases o with
  | literal b => exact ⟨rfl, ht, rfl⟩
  | test k b =>
    dsimp only [lowerOut]
    rw [stepOps_append, fetch_correct s ht true (locate layout k) (fun n h => by
      have := locate_lt h
      omega)]
    simp only [if_true, hk]
    exact ⟨rfl, ht, rfl⟩

theorem lowerOutputs_correct (layout : List Shape) (tab : Table) (os : List Out) (s : Store)
    (hl : s.mem.length = slots layout) (ht : s.tmp = [])
    (hk : ∀ k, atIndex s.mem (locate layout k) = lookup tab k) :
    (stepOps s (os.flatMap (lowerOut layout))).rev.reverse =
      s.rev.reverse ++ os.map (bitOut tab) := by
  induction os generalizing s with
  | nil => simp [stepOps]
  | cons o os ih =>
    simp only [List.flatMap_cons, stepOps_append, List.map_cons]
    obtain ⟨hm, ht', hr⟩ := lowerOut_correct layout tab o s hl ht hk
    rw [ih _ (hm ▸ hl) ht' (fun k => by rw [hm]; exact hk k), hr]
    simp [List.reverse_cons, List.append_assoc]

private def lower (p : Plan) : List Op :=
  lowerBlocks (Plan.blocks p) ++ (Plan.output p).flatMap (lowerOut ((Plan.blocks p).map shape))

theorem lower_correct (p : Plan) : runOps (lower p) = run p := by
  unfold runOps lower
  change (stepOps emptyStore (_ ++ _)).rev.reverse = _
  rw [stepOps_append]
  obtain ⟨hl, ht, hr, hk⟩ := lowerBlocks_correct (Plan.blocks p)
  rw [lowerOutputs_correct _ (evaluate (Plan.blocks p)) _ _ hl ht hk, hr]
  rfl

private theorem fetch_size (which : Bool) (idx : Option Nat) (cap : Nat)
    (h : ∀ n, idx = some n → n ≤ cap) : (fetch which idx).length ≤ 2 * cap + 1 := by
  cases idx with
  | none => simp [fetch]
  | some n =>
    have hn := h n rfl
    simp only [fetch, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.zero_add]
    omega

private theorem refAt_size (layout : List Shape) (offset cap : Nat)
    (h : offset + slots layout ≤ cap) (k : Address) (which : Bool) :
    (fetch which (refAt layout offset k)).length ≤ 2 * cap + 1 := by
  apply fetch_size
  intro n hn
  unfold refAt at hn
  cases hk : locate layout k with
  | none => simp [hk] at hn
  | some j =>
    have := locate_lt hk
    simp only [hk, Option.map_some, Option.some.injEq] at hn
    omega

private theorem lowerCell_size (layout : List Shape) (offset cap : Nat)
    (h : offset + slots layout ≤ cap) (c : Cell) :
    (lowerCell layout offset c).length ≤ 4 * cap + 3 := by
  cases c with
  | literal v => simp [lowerCell]
  | copy k =>
    have ha := refAt_size layout offset cap h k true
    simp only [lowerCell, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega
  | mul k l =>
    have ha := refAt_size layout offset cap h k true
    have hb := refAt_size layout offset cap h l false
    simp only [lowerCell, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega

private theorem lowerCells_size (layout : List Shape) (cs : List Cell) (offset cap : Nat)
    (h : offset + slots layout + cs.length ≤ cap) :
    (lowerCells layout offset cs).length ≤ cs.length * (4 * cap + 3) := by
  induction cs generalizing offset with
  | nil => simp [lowerCells]
  | cons c cs ih =>
    have hcell := lowerCell_size layout offset cap (by omega) c
    have htail := ih (offset + 1) (by simp only [List.length_cons] at h; omega)
    simp only [lowerCells, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem slots_cons (b : Block) (bs : List Block) :
    slots (List.map shape (b :: bs)) = (Block.rows b).flatten.length + slots (bs.map shape) := by
  simp only [slots, shape, List.map_cons, List.sum_cons, List.length_flatten]

private theorem lowerBlocks_size (bs : List Block) (cap : Nat) (h : slots (bs.map shape) ≤ cap) :
    (lowerBlocks bs).length ≤ slots (bs.map shape) * (4 * cap + 3) := by
  induction bs with
  | nil => simp [lowerBlocks, slots]
  | cons b bs ih =>
    simp only [slots_cons] at h
    have htail := ih (by omega)
    have hbody := lowerCells_size (bs.map shape) (Block.rows b).flatten.reverse 0 cap
      (by simp only [Nat.zero_add, List.length_reverse]; omega)
    simp only [lowerBlocks, List.length_append, slots_cons, Nat.add_mul]
    simp only [List.length_reverse] at hbody
    omega

private theorem lowerOut_size (layout : List Shape) (o : Out) (cap : Nat)
    (h : slots layout ≤ cap) : (lowerOut layout o).length ≤ 4 * cap + 3 := by
  cases o with
  | literal b => simp [lowerOut]
  | test k b =>
    have hb : (fetch true (locate layout k)).length ≤ 2 * cap + 1 := by
      apply fetch_size
      intro n hn
      have := locate_lt hn
      omega
    simp only [lowerOut, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega

private theorem flatMap_size {α β : Type} (f : α → List β) (xs : List α) (cap : Nat)
    (h : ∀ x, (f x).length ≤ cap) : (xs.flatMap f).length ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_length_le_bits {α : Type} (sz : α → Nat) (enc : α → List Bool)
    (xs : List α) (h : ∀ x, sz x ≤ (enc x).length) :
    (xs.map sz).sum ≤ (listBits enc xs).length := by
  have hl : (xs.map sz).sum ≤ (xs.flatMap enc).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := h x
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
      omega
  simp only [listBits, List.length_append]
  omega

private theorem row_bits_size (r : List Cell) : r.length ≤ (listBits cellBits r).length := by
  have h := sum_length_le_bits (fun _ => 1) cellBits r (by
    intro c
    cases c with
    | literal s => cases s <;> simp [cellBits]
    | copy k => simp [cellBits]
    | mul k l => simp [cellBits])
  simpa using h

private theorem block_bits_size (b : Block) :
    (Block.rows b).flatten.length ≤ (blockBits b).length := by
  have h := sum_length_le_bits List.length (listBits cellBits) (Block.rows b) row_bits_size
  simp only [List.length_flatten, blockBits, List.length_append]
  omega

private theorem ops_budget (p : Plan) :
    slots ((Plan.blocks p).map shape) + (Plan.output p).length ≤ (planBits p).length := by
  have h₁ := sum_length_le_bits (fun b => (Block.rows b).flatten.length) blockBits
    (Plan.blocks p) block_bits_size
  have h₂ := sum_length_le_bits (fun _ => 1) outBits (Plan.output p) (by
    intro o
    cases o <;> simp [outBits])
  have he (bs : List Block) :
      slots (bs.map shape) = (bs.map fun b => (Block.rows b).flatten.length).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [slots_cons, List.map_cons, List.sum_cons, ih]
  rw [← he] at h₁
  have hb : (Plan.output p).length ≤ (listBits outBits (Plan.output p)).length := by simpa using h₂
  simp only [planBits, List.length_append]
  omega

private theorem encoded_ops_size (p : List Op) : (encodeOps p).length = p.length * 4 := by
  have h (o : Op) : (opCode o).length = 4 := by
    cases o with
    | save v => cases v with
      | none => rfl
      | some b => cases b <;> rfl
    | emit b | test b => cases b <;> rfl
    | _ => rfl
  induction p with
  | nil => rfl
  | cons o p ih =>
    simp only [encodeOps, List.flatMap_cons, List.length_append, h,
      List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

theorem lower_expansion (p : Plan) :
    (encodeOps (lower p)).length ≤ 4 * ((planBits p).length * (4 * (planBits p).length + 3)) := by
  let n := (planBits p).length
  let b := slots ((Plan.blocks p).map shape)
  let k := (Plan.output p).length
  have h : b + k ≤ n := ops_budget p
  have hbn : b ≤ n := by omega
  have hb : (lowerBlocks (Plan.blocks p)).length ≤ b * (4 * n + 3) :=
    lowerBlocks_size (Plan.blocks p) n hbn
  have ho : ((Plan.output p).flatMap (lowerOut ((Plan.blocks p).map shape))).length ≤
      k * (4 * n + 3) :=
    flatMap_size _ _ _ (fun o => lowerOut_size _ o n hbn)
  have htotal : (lower p).length ≤ n * (4 * n + 3) := by
    exact calc
      (lower p).length ≤ b * (4 * n + 3) + k * (4 * n + 3) := by simpa only [lower, List.length_append] using Nat.add_le_add hb ho
      _ = (b + k) * (4 * n + 3) := (Nat.add_mul ..).symm
      _ ≤ n * (4 * n + 3) := Nat.mul_le_mul_right _ h
  rw [encoded_ops_size, Nat.mul_comm 4]
  exact Nat.mul_le_mul_right _ htotal

def H1 : Prop :=
  ∃ pre : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id pre) ∧
    ∀ p : Plan, pre (planBits p) = true :: encodeOps (lower p)

def H2 : Prop :=
  ∃ eval : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id eval) ∧
    ∀ ops : List Op, eval (encodeOps ops) = runOps ops

theorem main : H1 → H2 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1.H3 := by
  rintro ⟨pre, ⟨hpre⟩, hp⟩ ⟨ev, ⟨hev⟩, he⟩
  refine ⟨fun s => match pre s with
    | false :: rest => rest
    | true :: rest => ev rest
    | [] => [], OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hpre hev, ?_⟩
  intro p
  simp only [hp p]
  exact (he (lower p)).trans (lower_correct p)

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1
