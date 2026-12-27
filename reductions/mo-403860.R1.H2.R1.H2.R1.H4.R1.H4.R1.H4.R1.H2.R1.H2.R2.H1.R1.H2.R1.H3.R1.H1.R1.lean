import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Turing

open private natE from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1
open private Sign Address Cell Cell.literal Cell.copy Cell.mul Block Block.rows
  Out Out.literal Out.test Plan Plan.blocks Plan.output planBits cellBits outBits listBits
  from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
open private VM.Op VM.Op.save VM.Op.saveA VM.Op.saveProduct VM.Op.shift VM.Op.restore
  VM.Op.readA VM.Op.readB VM.Op.zeroA VM.Op.zeroB VM.Op.emit VM.Op.test
  VM.opCode VM.encodeOps Shape shape locate refAt fetch lowerCell lowerCells lowerBlocks
  lowerOut lower from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1

private inductive Event where
  | cell (c : Cell)
  | close (sh : Shape)
  | emit (o : Out)

-- A close record installs a block after all its cells have been processed.
private def blockEvents : List Block → List Event
  | [] => []
  | b :: bs =>
    blockEvents bs ++ ((Block.rows b).flatten.reverse.map Event.cell ++ [.close (shape b)])

private def events (p : Plan) : List Event :=
  blockEvents (Plan.blocks p) ++ (Plan.output p).map Event.emit

private def eventBits : Event → List Bool
  | .cell c => [false, false] ++ cellBits c
  | .close (t, lengths) => [false, true] ++ natE t ++ listBits natE lengths
  | .emit o => [true, false] ++ outBits o

private def streamBits (es : List Event) : List Bool := es.flatMap eventBits

private abbrev Word := Bool × Bool × Bool × Bool

private def wordBits (w : Word) : List Bool := [w.1, w.2.1, w.2.2.1, w.2.2.2]

private abbrev Repetition := Word × Nat

private def recordBits (r : Repetition) : List Bool := wordBits r.1 ++ natE r.2

private def recordValue (r : Repetition) : List Bool :=
  (List.replicate r.2 (wordBits r.1)).flatten

private def wordOf (o : VM.Op) : Word :=
  let bits := VM.opCode o
  (bits.headD false, bits.tail.headD false, bits.tail.tail.headD false,
    bits.tail.tail.tail.headD false)

private theorem wordOf_correct (o : VM.Op) : wordBits (wordOf o) = VM.opCode o := by
  cases o with
  | save v => cases v with
    | none => rfl
    | some b => cases b <;> rfl
  | emit b | test b => cases b <;> rfl
  | _ => rfl

private def once (o : VM.Op) : Repetition := (wordOf o, 1)

private def readSlot (a : Bool) : Option Nat → List Repetition
  | none => [once (if a then VM.Op.zeroA else VM.Op.zeroB)]
  | some n => [(wordOf VM.Op.shift, n),
      once (if a then VM.Op.readA else VM.Op.readB), (wordOf VM.Op.restore, n)]

private def cellRecords (layout : List Shape) (offset : Nat) : Cell → List Repetition
  | Cell.literal v => [once (VM.Op.save v)]
  | Cell.copy k => readSlot true (refAt layout offset k) ++ [once VM.Op.saveA]
  | Cell.mul k l => readSlot true (refAt layout offset k) ++
      readSlot false (refAt layout offset l) ++ [once VM.Op.saveProduct]

private def outputRecords (layout : List Shape) : Out → List Repetition
  | Out.literal b => [once (VM.Op.emit b)]
  | Out.test k b => readSlot true (locate layout k) ++ [once (VM.Op.test b)]

private def resolve (layout : List Shape) (offset : Nat) : List Event → List Repetition
  | [] => []
  | .cell c :: es => cellRecords layout offset c ++ resolve layout (offset + 1) es
  | .close sh :: es => resolve (sh :: layout) 0 es
  | .emit o :: es => outputRecords layout o ++ resolve layout offset es

private theorem encode_replicate (n : Nat) (o : VM.Op) :
    VM.encodeOps (List.replicate n o) = recordValue (wordOf o, n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, VM.encodeOps, recordValue, List.flatMap_cons,
      List.flatten_cons, wordOf_correct] at ih ⊢
    rw [ih]

private theorem expand_once (o : VM.Op) : recordValue (once o) = VM.opCode o := by
  simp [once, recordValue, wordOf_correct]

private theorem expand_readSlot (a : Bool) (idx : Option Nat) :
    (readSlot a idx).flatMap recordValue = VM.encodeOps (fetch a idx) := by
  cases idx with
  | none => simp [readSlot, fetch, VM.encodeOps, expand_once]
  | some n =>
    simp [readSlot, fetch, VM.encodeOps, expand_once, ← encode_replicate, List.append_assoc]

private theorem expand_cell (layout : List Shape) (offset : Nat) (c : Cell) :
    (cellRecords layout offset c).flatMap recordValue =
      VM.encodeOps (lowerCell layout offset c) := by
  cases c <;>
    simp [cellRecords, lowerCell, expand_readSlot, expand_once, VM.encodeOps]

private theorem expand_out (layout : List Shape) (o : Out) :
    (outputRecords layout o).flatMap recordValue = VM.encodeOps (lowerOut layout o) := by
  cases o <;>
    simp [outputRecords, lowerOut, expand_readSlot, expand_once, VM.encodeOps]

private theorem expand_cells (layout : List Shape) (n : Nat) (cs : List Cell)
    (rest : List Event) :
    (resolve layout n (cs.map Event.cell ++ rest)).flatMap recordValue =
      VM.encodeOps (lowerCells layout n cs) ++ (resolve layout (n + cs.length) rest).flatMap recordValue := by
  induction cs generalizing n with
  | nil => simp [lowerCells, VM.encodeOps]
  | cons c cs ih =>
    simp only [List.map_cons, List.cons_append, resolve, List.flatMap_append, expand_cell,
      ih, lowerCells, VM.encodeOps, List.length_cons, List.append_assoc]
    rw [Nat.add_right_comm n 1 cs.length, Nat.add_assoc]

private theorem expand_blocks (bs : List Block) (rest : List Event) :
    (resolve [] 0 (blockEvents bs ++ rest)).flatMap recordValue =
      VM.encodeOps (lowerBlocks bs) ++ (resolve (bs.map shape) 0 rest).flatMap recordValue := by
  induction bs generalizing rest with
  | nil => rfl
  | cons b bs ih =>
    simp only [blockEvents, List.append_assoc]
    rw [ih, expand_cells]
    simp only [List.singleton_append, resolve,
      List.map_cons, lowerBlocks, VM.encodeOps, List.flatMap_append, List.append_assoc]

private theorem expand_outputs (layout : List Shape) (offset : Nat) (os : List Out) :
    (resolve layout offset (os.map Event.emit)).flatMap recordValue =
      VM.encodeOps (os.flatMap (lowerOut layout)) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, resolve, List.flatMap_append, expand_out, ih,
      List.flatMap_cons, VM.encodeOps]

private theorem expand_plan (p : Plan) :
    (resolve [] 0 (events p)).flatMap recordValue = VM.encodeOps (lower p) := by
  simp only [events, expand_blocks, expand_outputs, lower, VM.encodeOps, List.flatMap_append]

private def dispatch (f g : List Bool → List Bool) (s : List Bool) : List Bool :=
  match f s with
  | false :: rest => rest
  | true :: rest => g rest
  | [] => []

-- Decode the counted fields and put the blocks and cells in execution order.
def H1 : Prop :=
  ∃ reorder : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id reorder) ∧
    ∀ p : Plan, reorder (planBits p) = true :: streamBits (events p)

-- Translate logical addresses to slots, keeping every repetition count unary.
def H2 : Prop :=
  ∃ link : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id link) ∧
    ∀ es : List Event, link (streamBits es) = true :: (resolve [] 0 es).flatMap recordBits

-- Expand a stream of four-bit words followed by unary repetition counts.
def H3 : Prop :=
  ∃ expand : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id expand) ∧
    ∀ rs : List Repetition, expand (rs.flatMap recordBits) = true :: rs.flatMap recordValue

theorem main : H1 → H2 → H3 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨reorder, ⟨hr⟩, hreorder⟩ ⟨link, ⟨hl⟩, hlink⟩ ⟨expand, ⟨he⟩, hexpand⟩
  obtain ⟨hrest⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hl he
  refine ⟨dispatch reorder (dispatch link expand),
    OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hr hrest, ?_⟩
  intro p
  simp only [dispatch, hreorder, hlink, hexpand, expand_plan]

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1
