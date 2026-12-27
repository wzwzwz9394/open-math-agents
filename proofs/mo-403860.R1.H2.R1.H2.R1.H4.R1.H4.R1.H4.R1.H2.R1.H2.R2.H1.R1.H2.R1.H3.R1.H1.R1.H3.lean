import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1

-- Credit: @bigdegenenergy

open Turing StateTransition
open OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1
open private Word wordBits Repetition recordBits recordValue from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1
open private natE from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1_H3

private def scan (w : Word) : List Bool → List Bool → List Bool × List Bool
  | [], rev => ([], rev)
  | false :: s, rev => (s, rev)
  | true :: s, rev => scan w s ((wordBits w).reverse ++ rev)

private theorem word_length (w : Word) : (wordBits w).length = 4 := rfl

private theorem scan_bound (w : Word) (s rev : List Bool) :
    let r := scan w s rev
    r.1.length ≤ s.length ∧ r.2.length ≤ rev.length + 4 * (s.length - r.1.length) := by
  induction s generalizing rev with
  | nil => simp [scan]
  | cons b s ih =>
    cases b with
    | false => simp [scan]
    | true =>
      obtain ⟨hs, hr⟩ := ih ((wordBits w).reverse ++ rev)
      simp only [List.length_append, List.length_reverse, word_length] at hr
      simp only [scan, List.length_cons]
      omega

private def readWord (s : List Bool) : Word :=
  (s.headD false, s.tail.headD false, s.tail.tail.headD false, s.tail.tail.tail.headD false)

private def skipWord (s : List Bool) : List Bool := s.tail.tail.tail.tail

private theorem skip_short (s : List Bool) (hs : s ≠ []) : (skipWord s).length < s.length := by
  cases s with
  | nil => contradiction
  | cons b s =>
    simp only [skipWord, List.tail_cons, List.length_cons, List.length_tail]
    omega

private def expandStream (s rev : List Bool) : List Bool :=
  if _h : s = [] then rev.reverse
  else
    let r := scan (readWord s) (skipWord s) rev
    expandStream r.1 r.2
termination_by s.length
decreasing_by
  exact (scan_bound (readWord s) (skipWord s) rev).1.trans_lt (skip_short s _h)

private theorem scan_record (w : Word) (n : Nat) (s rev : List Bool) :
    scan w (natE n ++ s) rev = (s, (recordValue (w, n)).reverse ++ rev) := by
  induction n generalizing rev with
  | zero => rfl
  | succ n ih =>
    change scan w (natE n ++ s) ((wordBits w).reverse ++ rev) = _
    rw [ih]
    simp [recordValue, List.replicate_succ, List.reverse_append, List.append_assoc]

private theorem encode_expand (rs : List Repetition) (rev : List Bool) :
    expandStream (rs.flatMap recordBits) rev = rev.reverse ++ rs.flatMap recordValue := by
  induction rs generalizing rev with
  | nil => rw [List.flatMap_nil, expandStream]; simp
  | cons r rs ih =>
    rcases r with ⟨⟨a, b, c, d⟩, n⟩
    simp only [List.flatMap_cons]
    rw [expandStream]
    change expandStream
      (scan (a, b, c, d) (natE n ++ rs.flatMap recordBits) rev).1
      (scan (a, b, c, d) (natE n ++ rs.flatMap recordBits) rev).2 = _
    rw [scan_record, ih]
    simp [List.reverse_append, List.append_assoc]

private inductive Tape where
  | input | rev | output
  deriving DecidableEq

private instance : Fintype Tape :=
  ⟨{.input, .rev, .output}, by intro k; cases k <;> decide +kernel⟩

private abbrev Label := Option (Option Word)
private abbrev Alphabet (_ : Tape) := Bool
private abbrev Instr := TM2.Stmt Alphabet Label Bool

private def mainLabel : Label := none
private def finishLabel : Label := some none
private def loopLabel (w : Word) : Label := some (some w)

private def jump (l : Label) : Instr := .goto (fun _ => l)

private def readBit (next : Bool → Instr) : Instr :=
  .pop .input (fun _ b => b.getD false) (.branch id (next true) (next false))

private def pushWord (w : Word) (next : Instr) : Instr :=
  .push .rev (fun _ => w.1)
    (.push .rev (fun _ => w.2.1)
      (.push .rev (fun _ => w.2.2.1) (.push .rev (fun _ => w.2.2.2) next)))

private def machineCode : Label → Instr
  | none =>
    .peek .input (fun _ b => b.isSome)
      (.branch id (readBit fun a => readBit fun b => readBit fun c => readBit fun d =>
        .load (fun _ => false) (jump (loopLabel (a, b, c, d)))) (jump finishLabel))
  | some (some w) =>
    readBit fun more =>
      if more then pushWord w (.load (fun _ => false) (jump (loopLabel w)))
      else jump mainLabel
  | some none =>
    .peek .rev (fun _ b => b.isSome)
      (.branch id
        (.pop .rev (fun _ b => b.getD false)
          (.push .output id (.load (fun _ => false) (jump finishLabel))))
        (.push .output (fun _ => true) .halt))

private abbrev tm : FinTM2 where
  K := Tape
  Γ := Alphabet
  k₀ := .input
  k₁ := .output
  Λ := Label
  σ := Bool
  main := mainLabel
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := machineCode

private def tapes (s rev out : List Bool) : Tape → List Bool
  | .input => s
  | .rev => rev
  | .output => out

private def cfg (l : Label) (s rev out : List Bool) : tm.Cfg :=
  ⟨some l, false, tapes s rev out⟩

private theorem cfg_eq {c d : tm.Cfg}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  cases c
  cases d
  cases hl
  cases hv
  congr 1
  exact funext hs

private theorem next_eq {c d : tm.Cfg}
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : ∀ t, c.stk t = d.stk t) :
    some c = some d := congrArg some (cfg_eq hl hv hs)

private theorem readBit_step (next : Bool → Instr) (s rev out : List Bool) (v : Bool) :
    TM2.stepAux (readBit next) v (tapes s rev out) =
      TM2.stepAux (next (s.headD false)) (s.headD false) (tapes s.tail rev out) := by
  unfold readBit
  rw [TM2.stepAux.eq_3]
  have ht : Function.update (tapes s rev out) .input s.tail = tapes s.tail rev out := by
    funext t
    cases t <;> rfl
  change TM2.stepAux _ _ (Function.update (tapes s rev out) .input s.tail) = _
  rw [ht]
  cases s with
  | nil => rfl
  | cons b s => cases b <;> rfl

private theorem main_step (s rev : List Bool) (hs : s ≠ []) :
    tm.step (cfg mainLabel s rev []) =
      some (cfg (loopLabel (readWord s)) (skipWord s) rev []) := by
  have hn : (tapes s rev [] .input).head?.isSome = true := by
    cases s with
    | nil => contradiction
    | cons => rfl
  change some (TM2.stepAux (machineCode none) false (tapes s rev [])) = _
  simp only [machineCode, TM2.stepAux.eq_2, hn, TM2.stepAux.eq_5, id_eq, readBit_step]
  rfl

private def one {c d : tm.Cfg} (h : tm.step c = some d) :
    EvalsToInTime tm.step c (some d) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def join {c d : tm.Cfg} {e : Option tm.Cfg} {m n : Nat}
    (h : EvalsToInTime tm.step c (some d) m) (k : EvalsToInTime tm.step d e n) :
    EvalsToInTime tm.step c e (m + n) := by
  simpa only [Nat.add_comm n m] using EvalsToInTime.trans _ _ _ _ _ _ h k

private def enlarge {c : tm.Cfg} {e : Option tm.Cfg} {m n : Nat}
    (h : EvalsToInTime tm.step c e m) (le : m ≤ n) : EvalsToInTime tm.step c e n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans le⟩

private def repeat_eval (w : Word) (s rev : List Bool) :
    let r := scan w s rev
    EvalsToInTime tm.step (cfg (loopLabel w) s rev [])
      (some (cfg mainLabel r.1 r.2 [])) (s.length - r.1.length + 1) := by
  induction s generalizing rev with
  | nil => exact one (next_eq rfl rfl (fun t => by cases t <;> rfl))
  | cons b s ih =>
    cases b with
    | false =>
      simp only [scan, List.length_cons]
      exact enlarge (one (next_eq rfl rfl (fun t => by cases t <;> rfl))) (by omega)
    | true =>
      let extra := (wordBits w).reverse ++ rev
      have h : tm.step (cfg (loopLabel w) (true :: s) rev []) =
          some (cfg (loopLabel w) s extra []) :=
        next_eq rfl rfl (fun t => by cases t <;> rfl)
      simp only [scan, List.length_cons]
      have hl := (scan_bound w s extra).1
      exact enlarge (join (one h) (ih extra)) (by
        change 1 + (s.length - (scan w s extra).1.length + 1) ≤
          s.length + 1 - (scan w s extra).1.length + 1
        omega)

private def finish_eval (rev out : List Bool) :
    EvalsToInTime tm.step (cfg finishLabel [] rev out)
      (some (haltList tm (true :: (rev.reverse ++ out)))) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact one (next_eq rfl rfl (fun t => by cases t <;> rfl))
  | cons b rev ih =>
    have h : tm.step (cfg finishLabel [] (b :: rev) out) =
        some (cfg finishLabel [] rev (b :: out)) :=
      next_eq rfl rfl (fun t => by cases t <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_left_comm] using join (one h) (ih (b :: out))

private def main_eval (s rev : List Bool) :
    EvalsToInTime tm.step (cfg mainLabel s rev [])
      (some (haltList tm (true :: expandStream s rev))) (5 * s.length + rev.length + 2) := by
  by_cases h : s = []
  · subst s
    rw [expandStream]
    simp only [dif_pos True.intro, List.length_nil, Nat.mul_zero, Nat.zero_add]
    have first : tm.step (cfg mainLabel [] rev []) = some (cfg finishLabel [] rev []) := rfl
    have htime : 1 + (rev.length + 1) = rev.length + 2 := by omega
    simpa only [List.append_nil, htime] using join (one first) (finish_eval rev [])
  · rw [expandStream, dif_neg h]
    let r := scan (readWord s) (skipWord s) rev
    have hb := scan_bound (readWord s) (skipWord s) rev
    have hs := skip_short s h
    exact enlarge (join (one (main_step s rev h))
      (join (repeat_eval (readWord s) (skipWord s) rev) (main_eval r.1 r.2))) (by
        change r.1.length ≤ (skipWord s).length ∧
          r.2.length ≤ rev.length + 4 * ((skipWord s).length - r.1.length) at hb
        change 1 + (((skipWord s).length - r.1.length + 1) +
          (5 * r.1.length + r.2.length + 2)) ≤ 5 * s.length + rev.length + 2
        omega)
termination_by s.length
decreasing_by exact hb.1.trans_lt hs

private theorem expansion_poly :
    Nonempty (TM2ComputableInPolyTime id id (fun s => true :: expandStream s [])) := by
  refine ⟨{ tm := tm
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C 5 * Polynomial.X + Polynomial.C 2
            outputsFun := ?_ }⟩
  intro s
  simp only [Equiv.refl, id_eq]
  rw [List.map_id, List.map_id]
  have h : initList tm s = cfg mainLabel s [] [] :=
    cfg_eq rfl rfl (fun t => by cases t <;> rfl)
  rw [TM2OutputsInTime, h]
  simpa only [Option.map_some, List.length_nil, Nat.add_zero, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] using main_eval s []

theorem expand_spec : H3 :=
  ⟨fun s => true :: expandStream s [], expansion_poly,
    fun rs => congrArg (List.cons true) (by simpa only [List.reverse_nil, List.nil_append] using encode_expand rs [])⟩

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1.H3 := OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H1_R1_H3.expand_spec
