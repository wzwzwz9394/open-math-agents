import OMAReductions.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H3.R1.H1`

Constructs an explicit quadratic-time `FinTM2` Turing machine computing `cnfToCircuit`, the
Karp reduction from unary-encoded `3-SAT` to 1-output unary-encoded NAND `Circuit-SAT`.

All wire indices (`n`, `m`, gate indices `0..n-1`, literal variables `v < n`, and running clause
accumulator `a = 2*n + 5*k`) are maintained in unary on `Bool` stacks, requiring zero binary
arithmetic. Output bits are streamed in reverse onto `outRev` and encoded onto `out` (`k₁`)
only after all `m` clauses parse and satisfy `v < n`; any syntax error, `n = 0`, or out-of-range
variable immediately drains work stacks and halts with `[]`.
-/

namespace OMA.PneNPR18H4R2H2R1H3R1H1

open Computability Turing ComplexityTheory BitstringEncoding

/- ### Target definitions (definitionally equal to those in `H1`) -/

private def unary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def lit : List Bool → Option ((Bool × ℕ) × List Bool) := fun bs =>
  match bs with
  | [] => none
  | s :: r => (unary r).map (fun p => ((s, p.1), p.2))

private def clauses : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) :=
  Nat.rec (fun bs => some ([], bs))
    (fun _ prev bs => do
      let (l1, bs) ← lit bs; let (l2, bs) ← lit bs; let (l3, bs) ← lit bs
      let (cs, bs) ← prev bs; some ((l1, l2, l3) :: cs, bs))

private def encUnary : ℕ → List Bool := fun k => List.replicate k true ++ [false]

private def encGates : List (ℕ × ℕ) → List Bool :=
  fun gs => gs.flatMap (fun p => encUnary p.1 ++ encUnary p.2)

private def negWire : ℕ → Bool × ℕ → ℕ := fun n l => if l.1 then n + l.2 else l.2

private def notGates : ℕ → List (ℕ × ℕ) := fun n => (List.range n).map (fun i => (i, i))

private def clauseGates : ℕ → List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) → ℕ → List (ℕ × ℕ) :=
  fun n cs =>
    List.rec (fun _ => [])
      (fun c _ ih a =>
        (negWire n c.1, negWire n c.2.1) ::
        (a + 1, a + 1) ::
        (a + 2, negWire n c.2.2) ::
        (a, a + 3) ::
        (a + 4, a + 4) ::
        ih (a + 5)) cs

private def validClause (n : ℕ) (c : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) : Bool :=
  decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n)

private def cnfToCircuit : List Bool → List Bool := fun x =>
  match do let (n, bs) ← unary x; let (m, bs) ← unary bs; let (cs, _) ← clauses m bs; some (n, cs) with
  | none => []
  | some (n, cs) =>
    if n = 0 then []
    else if cs.all (validClause n) then
      let gs := notGates n ++ [(0, n)] ++ clauseGates n cs (2 * n)
      encUnary n ++ encUnary gs.length ++ encGates gs ++ encUnary (2 * n + 5 * cs.length)
    else []

/- ### Bit-encoding and helper lemmas -/

private def bitEncode (xs : List Bool) : List Bool :=
  (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode xs

private lemma bitEncode_nil : bitEncode [] = [] := rfl

private lemma bitEncode_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b t ih => simp only [bitEncode_cons, List.length_cons, ih]; omega

private lemma encUnary_rev (k : ℕ) :
    (encUnary k).reverse = false :: List.replicate k true := by
  simp [encUnary]

private lemma encGates_append (gs₁ gs₂ : List (ℕ × ℕ)) :
    encGates (gs₁ ++ gs₂) = encGates gs₁ ++ encGates gs₂ := by
  simp [encGates]

private lemma encGates_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    encGates (p :: ps) = encUnary p.1 ++ encUnary p.2 ++ encGates ps := by
  simp [encGates, List.append_assoc]

private lemma unary_nil : unary [] = none := rfl
private lemma unary_cons_false (r : List Bool) : unary (false :: r) = some (0, r) := rfl
private lemma unary_cons_true (r : List Bool) :
    unary (true :: r) = (unary r).map (fun p => (p.1 + 1, p.2)) := rfl

private lemma unary_le_len {bs rest : List Bool} {k : ℕ} (h : unary bs = some (k, rest)) :
    k + 1 + rest.length = bs.length := by
  induction bs generalizing k with
  | nil => simp [unary_nil] at h
  | cons b r ih =>
    cases b with
    | false =>
      simp only [unary_cons_false, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp; omega
    | true =>
      simp only [unary_cons_true, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨k', rest'⟩, hr, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have := ih hr
      simp only [List.length_cons]; omega

private lemma lit_le_len {bs rest : List Bool} {l : Bool × ℕ} (h : lit bs = some (l, rest)) :
    l.2 + 2 + rest.length = bs.length := by
  cases bs with
  | nil => simp [lit] at h
  | cons s r =>
    simp only [lit, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨v, rest'⟩, hr, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have := unary_le_len hr
    simp only [List.length_cons]; omega

private lemma clauses_len {m : ℕ} {bs rest : List Bool}
    {cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))}
    (h : clauses m bs = some (cs, rest)) :
    cs.length = m ∧ rest.length ≤ bs.length := by
  induction m generalizing bs cs with
  | zero =>
    change some ([], bs) = some (cs, rest) at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, le_rfl⟩
  | succ m ih =>
    change (do let (l1, bs1) ← lit bs; let (l2, bs2) ← lit bs1; let (l3, bs3) ← lit bs2
               let (cs', bs4) ← clauses m bs3; some ((l1, l2, l3) :: cs', bs4)) = some (cs, rest) at h
    cases h1 : lit bs with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨l1, bs1⟩
      rw [h1] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : lit bs1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨l2, bs2⟩
        rw [h2] at h; simp only [Option.bind_some] at h
        cases h3 : lit bs2 with
        | none => simp [h3] at h
        | some p3 =>
          rcases p3 with ⟨l3, bs3⟩
          rw [h3] at h; simp only [Option.bind_some] at h
          cases h4 : clauses m bs3 with
          | none => simp [h4] at h
          | some p4 =>
            rcases p4 with ⟨cs', bs4⟩
            rw [h4] at h; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hl1 := lit_le_len h1
            have hl2 := lit_le_len h2
            have hl3 := lit_le_len h3
            have hrec := ih h4
            exact ⟨by simp [hrec.1], by omega⟩

private lemma clauseGates_len (n : ℕ) (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (a : ℕ) :
    (clauseGates n cs a).length = 5 * cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    change ((negWire n c.1, negWire n c.2.1) :: (a + 1, a + 1) :: (a + 2, negWire n c.2.2) ::
      (a, a + 3) :: (a + 4, a + 4) :: clauseGates n cs (a + 5)).length = 5 * (cs.length + 1)
    simp only [List.length_cons, ih (a + 5)]; omega

private def notGatesFrom (i : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | r + 1 => (i, i) :: notGatesFrom (i + 1) r

private lemma notGatesFrom_eq (i r : ℕ) :
    notGatesFrom i r = (List.range' i r).map (fun j => (j, j)) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [notGatesFrom, List.range'_succ, ih]

private lemma notGatesFrom_zero (n : ℕ) : notGatesFrom 0 n = notGates n := by
  rw [notGatesFrom_eq]; simp [notGates, List.range_eq_range']

private lemma rep_add_true (a b : ℕ) :
    List.replicate a true ++ List.replicate b true = List.replicate (a + b) true := by
  rw [← List.replicate_add]

/- ### `FinTM2` machine for `cnfToCircuit` -/

private inductive Loc
  | inp | out | src | stkN | stkN2 | stkM | stkAcc | stkTmp | outRev
  deriving DecidableEq

private instance : Fintype Loc :=
  ⟨⟨[Loc.inp, Loc.out, Loc.src, Loc.stkN, Loc.stkN2, Loc.stkM, Loc.stkAcc, Loc.stkTmp, Loc.outRev], by decide⟩,
    fun x => by cases x <;> simp⟩

private inductive LitSlot | l1 | l2 | l3 deriving DecidableEq

private instance : Fintype LitSlot :=
  ⟨⟨[LitSlot.l1, LitSlot.l2, LitSlot.l3], by decide⟩, fun x => by cases x <;> simp⟩

private inductive Lab
  | decIn | revIn | readN | readM
  | hdrN | hdrG1 | hdrG2 | hdrMRest
  | notLoop | notEmit1 | notEmit2 | notRest
  | trueGate1 | trueGate2
  | clauseLoop
  | litSign | litVar | litEmitV | litEmitN | litRestN
  | g2a | g2b | g3a | g4a | g4b | g5a | g5b | g5Rest
  | emitOutWire | drainOk | drainOkN | encOut
  | fSrc | fN | fN2 | fM | fAcc | fTmp | fOutRev
  deriving DecidableEq

private def labToFin : Lab → Fin 39
  | .decIn => 0 | .revIn => 1 | .readN => 2 | .readM => 3
  | .hdrN => 4 | .hdrG1 => 5 | .hdrG2 => 6 | .hdrMRest => 7
  | .notLoop => 8 | .notEmit1 => 9 | .notEmit2 => 10 | .notRest => 11
  | .trueGate1 => 12 | .trueGate2 => 13 | .clauseLoop => 14
  | .litSign => 15 | .litVar => 16 | .litEmitV => 17 | .litEmitN => 18 | .litRestN => 19
  | .g2a => 20 | .g2b => 21 | .g3a => 22 | .g4a => 23 | .g4b => 24
  | .g5a => 25 | .g5b => 26 | .g5Rest => 27
  | .emitOutWire => 28 | .drainOk => 29 | .drainOkN => 30 | .encOut => 31
  | .fSrc => 32 | .fN => 33 | .fN2 => 34 | .fM => 35 | .fAcc => 36 | .fTmp => 37 | .fOutRev => 38

private def finToLab : Fin 39 → Lab
  | ⟨0, _⟩ => .decIn | ⟨1, _⟩ => .revIn | ⟨2, _⟩ => .readN | ⟨3, _⟩ => .readM
  | ⟨4, _⟩ => .hdrN | ⟨5, _⟩ => .hdrG1 | ⟨6, _⟩ => .hdrG2 | ⟨7, _⟩ => .hdrMRest
  | ⟨8, _⟩ => .notLoop | ⟨9, _⟩ => .notEmit1 | ⟨10, _⟩ => .notEmit2 | ⟨11, _⟩ => .notRest
  | ⟨12, _⟩ => .trueGate1 | ⟨13, _⟩ => .trueGate2 | ⟨14, _⟩ => .clauseLoop
  | ⟨15, _⟩ => .litSign | ⟨16, _⟩ => .litVar | ⟨17, _⟩ => .litEmitV | ⟨18, _⟩ => .litEmitN | ⟨19, _⟩ => .litRestN
  | ⟨20, _⟩ => .g2a | ⟨21, _⟩ => .g2b | ⟨22, _⟩ => .g3a | ⟨23, _⟩ => .g4a | ⟨24, _⟩ => .g4b
  | ⟨25, _⟩ => .g5a | ⟨26, _⟩ => .g5b | ⟨27, _⟩ => .g5Rest
  | ⟨28, _⟩ => .emitOutWire | ⟨29, _⟩ => .drainOk | ⟨30, _⟩ => .drainOkN | ⟨31, _⟩ => .encOut
  | ⟨32, _⟩ => .fSrc | ⟨33, _⟩ => .fN | ⟨34, _⟩ => .fN2 | ⟨35, _⟩ => .fM | ⟨36, _⟩ => .fAcc | ⟨37, _⟩ => .fTmp | _ => .fOutRev

private instance : Fintype Lab :=
  Fintype.ofEquiv (Fin 39)
    { toFun := finToLab
      invFun := labToFin
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Machine register: `(tmpOpt, litSlot, litSign)`. -/
private abbrev Reg := Option Bool × LitSlot × Bool

private def initReg : Reg := (none, .l1, false)

private def litFinishStmt : TM2.Stmt (fun _ : Loc => Bool) Lab Reg :=
  .branch (fun s => decide (s.2.1 = .l1))
    (.load (fun _ => (none, .l2, false)) (.goto fun _ => .litSign))
    (.branch (fun s => decide (s.2.1 = .l2))
      (.push .outRev (fun _ => true) (.load (fun _ => initReg) (.goto fun _ => .g2a)))
      (.load (fun _ => initReg) (.goto fun _ => .g4a)))

private def cnfProg : Lab → TM2.Stmt (fun _ : Loc => Bool) Lab Reg
  | .decIn =>
    .pop .inp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop .inp (fun s o => (o, s.2))
          (.pop .inp (fun s _ => s)
            (.push .stkTmp (fun s => s.1.getD false)
              (.load (fun _ => initReg) (.goto fun _ => .decIn)))))
        (.load (fun _ => initReg) (.goto fun _ => .revIn)))
  | .revIn =>
    .pop .stkTmp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .src (fun s => s.1.getD false)
          (.load (fun _ => initReg) (.goto fun _ => .revIn)))
        (.load (fun _ => initReg) (.goto fun _ => .readN)))
  | .readN =>
    .pop .src (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.getD false)
          (.push .stkN (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .readN)))
          (.peek .stkN (fun s o => (o, s.2))
            (.branch (fun s => s.1.isSome)
              (.load (fun _ => initReg) (.goto fun _ => .readM))
              (.load (fun _ => initReg) (.goto fun _ => .fSrc)))))
        (.load (fun _ => initReg) (.goto fun _ => .fSrc)))
  | .readM =>
    .pop .src (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.getD false)
          (.push .stkM (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .readM)))
          (.load (fun _ => initReg) (.goto fun _ => .hdrN)))
        (.load (fun _ => initReg) (.goto fun _ => .fSrc)))
  | .hdrN =>
    .pop .stkN (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN2 (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .hdrN))))
        (.push .outRev (fun _ => false)
          (.load (fun _ => initReg) (.goto fun _ => .hdrG1))))
  | .hdrG1 =>
    .pop .stkN2 (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .hdrG1))))
        (.push .outRev (fun _ => true)
          (.load (fun _ => initReg) (.goto fun _ => .hdrG2))))
  | .hdrG2 =>
    .pop .stkM (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkTmp (fun _ => true)
          (.push .outRev (fun _ => true)
            (.push .outRev (fun _ => true)
              (.push .outRev (fun _ => true)
                (.push .outRev (fun _ => true)
                  (.push .outRev (fun _ => true)
                    (.load (fun _ => initReg) (.goto fun _ => .hdrG2))))))))
        (.push .outRev (fun _ => false)
          (.load (fun _ => initReg) (.goto fun _ => .hdrMRest))))
  | .hdrMRest =>
    .pop .stkTmp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkM (fun _ => true)
          (.load (fun _ => initReg) (.goto fun _ => .hdrMRest)))
        (.load (fun _ => initReg) (.goto fun _ => .notLoop)))
  | .notLoop =>
    .pop .stkN (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN2 (fun _ => true)
          (.load (fun _ => initReg) (.goto fun _ => .notEmit1)))
        (.load (fun _ => initReg) (.goto fun _ => .notRest)))
  | .notEmit1 =>
    .pop .stkAcc (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkTmp (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .notEmit1))))
        (.push .outRev (fun _ => false)
          (.load (fun _ => initReg) (.goto fun _ => .notEmit2))))
  | .notEmit2 =>
    .pop .stkTmp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkAcc (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .notEmit2))))
        (.push .outRev (fun _ => false)
          (.push .stkAcc (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .notLoop)))))
  | .notRest =>
    .pop .stkN2 (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN (fun _ => true)
          (.push .stkAcc (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .notRest))))
        (.push .outRev (fun _ => false)
          (.load (fun _ => initReg) (.goto fun _ => .trueGate1))))
  | .trueGate1 =>
    .pop .stkN (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN2 (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .trueGate1))))
        (.push .outRev (fun _ => false)
          (.load (fun _ => initReg) (.goto fun _ => .trueGate2))))
  | .trueGate2 =>
    .pop .stkN2 (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN (fun _ => true)
          (.load (fun _ => initReg) (.goto fun _ => .trueGate2)))
        (.load (fun _ => initReg) (.goto fun _ => .clauseLoop)))
  | .clauseLoop =>
    .pop .stkM (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => (none, .l1, false)) (.goto fun _ => .litSign))
        (.load (fun _ => initReg) (.goto fun _ => .emitOutWire)))
  | .litSign =>
    .pop .src (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun s => (none, s.2.1, s.1.getD false)) (.goto fun _ => .litVar))
        (.load (fun _ => initReg) (.goto fun _ => .fSrc)))
  | .litVar =>
    .pop .src (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => s.1.getD false)
          (.pop .stkN (fun s o => (o, s.2))
            (.branch (fun s => s.1.isSome)
              (.push .stkN2 (fun _ => true)
                (.load (fun s => (none, s.2)) (.goto fun _ => .litVar)))
              (.load (fun _ => initReg) (.goto fun _ => .fSrc))))
          (.peek .stkN (fun s o => (o, s.2))
            (.branch (fun s => s.1.isSome)
              (.load (fun s => (none, s.2)) (.goto fun _ => .litEmitV))
              (.load (fun _ => initReg) (.goto fun _ => .fSrc)))))
        (.load (fun _ => initReg) (.goto fun _ => .fSrc)))
  | .litEmitV =>
    .pop .stkN2 (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun s => (none, s.2)) (.goto fun _ => .litEmitV))))
        (.branch (fun s => s.2.2)
          (.load (fun s => (none, s.2)) (.goto fun _ => .litEmitN))
          (.push .outRev (fun _ => false) litFinishStmt)))
  | .litEmitN =>
    .pop .stkN (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN2 (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun s => (none, s.2)) (.goto fun _ => .litEmitN))))
        (.push .outRev (fun _ => false)
          (.load (fun s => (none, s.2)) (.goto fun _ => .litRestN))))
  | .litRestN =>
    .pop .stkN2 (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkN (fun _ => true)
          (.load (fun s => (none, s.2)) (.goto fun _ => .litRestN)))
        litFinishStmt)
  | .g2a =>
    .pop .stkAcc (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkTmp (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .g2a))))
        (.push .outRev (fun _ => false)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .g2b)))))
  | .g2b =>
    .pop .stkTmp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkAcc (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .g2b))))
        (.push .outRev (fun _ => false)
          (.push .outRev (fun _ => true)
            (.push .outRev (fun _ => true)
              (.load (fun _ => initReg) (.goto fun _ => .g3a))))))
  | .g3a =>
    .pop .stkAcc (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkTmp (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .g3a))))
        (.push .outRev (fun _ => false)
          (.load (fun _ => (none, .l3, false)) (.goto fun _ => .litSign))))
  | .g4a =>
    .pop .stkTmp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkAcc (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .g4a))))
        (.push .outRev (fun _ => false)
          (.push .outRev (fun _ => true)
            (.push .outRev (fun _ => true)
              (.push .outRev (fun _ => true)
                (.load (fun _ => initReg) (.goto fun _ => .g4b)))))))
  | .g4b =>
    .pop .stkAcc (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkTmp (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .g4b))))
        (.push .outRev (fun _ => false)
          (.push .outRev (fun _ => true)
            (.push .outRev (fun _ => true)
              (.push .outRev (fun _ => true)
                (.push .outRev (fun _ => true)
                  (.load (fun _ => initReg) (.goto fun _ => .g5a))))))))
  | .g5a =>
    .pop .stkTmp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkAcc (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .g5a))))
        (.push .outRev (fun _ => false)
          (.push .outRev (fun _ => true)
            (.push .outRev (fun _ => true)
              (.push .outRev (fun _ => true)
                (.push .outRev (fun _ => true)
                  (.load (fun _ => initReg) (.goto fun _ => .g5b))))))))
  | .g5b =>
    .pop .stkAcc (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkTmp (fun _ => true)
          (.push .outRev (fun _ => true)
            (.load (fun _ => initReg) (.goto fun _ => .g5b))))
        (.push .outRev (fun _ => false)
          (.load (fun _ => initReg) (.goto fun _ => .g5Rest))))
  | .g5Rest =>
    .pop .stkTmp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .stkAcc (fun _ => true)
          (.load (fun _ => initReg) (.goto fun _ => .g5Rest)))
        (.push .stkAcc (fun _ => true)
          (.push .stkAcc (fun _ => true)
            (.push .stkAcc (fun _ => true)
              (.push .stkAcc (fun _ => true)
                (.push .stkAcc (fun _ => true)
                  (.load (fun _ => initReg) (.goto fun _ => .clauseLoop))))))))
  | .emitOutWire =>
    .pop .stkAcc (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .outRev (fun _ => true)
          (.load (fun _ => initReg) (.goto fun _ => .emitOutWire)))
        (.push .outRev (fun _ => false)
          (.load (fun _ => initReg) (.goto fun _ => .drainOk))))
  | .drainOk =>
    .pop .src (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .drainOk))
        (.load (fun _ => initReg) (.goto fun _ => .drainOkN)))
  | .drainOkN =>
    .pop .stkN (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .drainOkN))
        (.load (fun _ => initReg) (.goto fun _ => .encOut)))
  | .encOut =>
    .pop .outRev (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .out (fun _ => false)
          (.push .out (fun s => s.1.getD false)
            (.push .out (fun _ => true)
              (.load (fun _ => initReg) (.goto fun _ => .encOut)))))
        (.load (fun _ => initReg) .halt))
  | .fSrc =>
    .pop .src (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .fSrc))
        (.load (fun _ => initReg) (.goto fun _ => .fN)))
  | .fN =>
    .pop .stkN (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .fN))
        (.load (fun _ => initReg) (.goto fun _ => .fN2)))
  | .fN2 =>
    .pop .stkN2 (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .fN2))
        (.load (fun _ => initReg) (.goto fun _ => .fM)))
  | .fM =>
    .pop .stkM (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .fM))
        (.load (fun _ => initReg) (.goto fun _ => .fAcc)))
  | .fAcc =>
    .pop .stkAcc (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .fAcc))
        (.load (fun _ => initReg) (.goto fun _ => .fTmp)))
  | .fTmp =>
    .pop .stkTmp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .fTmp))
        (.load (fun _ => initReg) (.goto fun _ => .fOutRev)))
  | .fOutRev =>
    .pop .outRev (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun _ => initReg) (.goto fun _ => .fOutRev))
        (.load (fun _ => initReg) .halt))

private abbrev cnfTM : FinTM2 where
  K := Loc
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Lab
  main := .decIn
  ΛFin := inferInstance
  σ := Reg
  initialState := initReg
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := cnfProg

private abbrev Cfg := TM2.Cfg (fun _ : Loc => Bool) Lab Reg

private def mkStk (inp out src stkN stkN2 stkM stkAcc stkTmp outRev : List Bool) : Loc → List Bool
  | .inp => inp
  | .out => out
  | .src => src
  | .stkN => stkN
  | .stkN2 => stkN2
  | .stkM => stkM
  | .stkAcc => stkAcc
  | .stkTmp => stkTmp
  | .outRev => outRev

private lemma upd_inp (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .inp v = mkStk v b c d e f g h i := by
  funext k; cases k <;> rfl
private lemma upd_out (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .out v = mkStk a v c d e f g h i := by
  funext k; cases k <;> rfl
private lemma upd_src (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .src v = mkStk a b v d e f g h i := by
  funext k; cases k <;> rfl
private lemma upd_stkN (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .stkN v = mkStk a b c v e f g h i := by
  funext k; cases k <;> rfl
private lemma upd_stkN2 (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .stkN2 v = mkStk a b c d v f g h i := by
  funext k; cases k <;> rfl
private lemma upd_stkM (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .stkM v = mkStk a b c d e v g h i := by
  funext k; cases k <;> rfl
private lemma upd_stkAcc (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .stkAcc v = mkStk a b c d e f v h i := by
  funext k; cases k <;> rfl
private lemma upd_stkTmp (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .stkTmp v = mkStk a b c d e f g v i := by
  funext k; cases k <;> rfl
private lemma upd_outRev (a b c d e f g h i v : List Bool) :
    Function.update (mkStk a b c d e f g h i) .outRev v = mkStk a b c d e f g h v := by
  funext k; cases k <;> rfl

private def iter (t : ℕ) (c : Cfg) : Option Cfg :=
  (fun o => Option.bind o (TM2.step cnfProg))^[t] (some c)

private lemma iter_succ (t : ℕ) (c₁ c₂ : Cfg) (h : TM2.step cnfProg c₁ = some c₂) :
    iter (t + 1) c₁ = iter t c₂ := by
  dsimp only [iter]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma iter_trans {t₁ t₂ : ℕ} {c₁ c₂ c₃ : Cfg}
    (h₁ : iter t₁ c₁ = some c₂) (h₂ : iter t₂ c₂ = some c₃) :
    iter (t₁ + t₂) c₁ = some c₃ := by
  dsimp only [iter] at h₁ h₂ ⊢; rw [Nat.add_comm, Function.iterate_add_apply, h₁]; exact h₂

/- ### Phase 0: Decoding input and reversal -/

private lemma run_decIn : ∀ (xs acc : List Bool),
    iter (xs.length + 1) ⟨some .decIn, initReg, mkStk (bitEncode xs) [] [] [] [] [] [] acc []⟩ =
    some ⟨some .revIn, initReg, mkStk [] [] [] [] [] [] [] (xs.reverse ++ acc) []⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, bitEncode_nil, upd_inp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .decIn, initReg, mkStk (bitEncode (b :: t)) [] [] [] [] [] [] acc []⟩ =
        some ⟨some .decIn, initReg, mkStk (bitEncode t) [] [] [] [] [] [] (b :: acc) []⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, bitEncode_cons, upd_inp, upd_stkTmp]
    rw [iter_succ _ _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revIn : ∀ (xs acc : List Bool),
    iter (xs.length + 1) ⟨some .revIn, initReg, mkStk [] [] acc [] [] [] [] xs []⟩ =
    some ⟨some .readN, initReg, mkStk [] [] (xs.reverse ++ acc) [] [] [] [] [] []⟩ := by
  intro xs; induction xs with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkTmp]
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .revIn, initReg, mkStk [] [] acc [] [] [] [] (b :: t) []⟩ =
        some ⟨some .revIn, initReg, mkStk [] [] (b :: acc) [] [] [] [] t []⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkTmp, upd_src]
    rw [iter_succ _ _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/- ### Fail drain and success output encoding -/

private lemma run_fOutRev : ∀ (outRev : List Bool),
    iter (outRev.length + 1) ⟨some .fOutRev, initReg, mkStk [] [] [] [] [] [] [] [] outRev⟩ =
    some (haltList cnfTM []) := by
  intro outRev; induction outRev with
  | nil =>
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_
    simp only [TM2.step, cnfProg, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, upd_outRev]
    congr 1; dsimp only [haltList, cnfTM]; congr 1; funext k; cases k <;> rfl
  | cons b t ih =>
    rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .fOutRev, initReg, mkStk [] [] [] [] [] [] [] [] (b :: t)⟩ =
        some ⟨some .fOutRev, initReg, mkStk [] [] [] [] [] [] [] [] t⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_outRev]
    rw [iter_succ _ _ _ hst]; exact ih

private lemma run_fTmp : ∀ (stkTmp outRev : List Bool),
    iter (stkTmp.length + 1) ⟨some .fTmp, initReg, mkStk [] [] [] [] [] [] [] stkTmp outRev⟩ =
    some ⟨some .fOutRev, initReg, mkStk [] [] [] [] [] [] [] [] outRev⟩ := by
  intro stkTmp; induction stkTmp with
  | nil =>
    intro outRev; rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_; simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkTmp]
  | cons b t ih =>
    intro outRev; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .fTmp, initReg, mkStk [] [] [] [] [] [] [] (b :: t) outRev⟩ =
        some ⟨some .fTmp, initReg, mkStk [] [] [] [] [] [] [] t outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkTmp]
    rw [iter_succ _ _ _ hst]; exact ih outRev

private lemma run_fAcc : ∀ (stkAcc stkTmp outRev : List Bool),
    iter (stkAcc.length + 1) ⟨some .fAcc, initReg, mkStk [] [] [] [] [] [] stkAcc stkTmp outRev⟩ =
    some ⟨some .fTmp, initReg, mkStk [] [] [] [] [] [] [] stkTmp outRev⟩ := by
  intro stkAcc; induction stkAcc with
  | nil =>
    intro stkTmp outRev; rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_; simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkAcc]
  | cons b t ih =>
    intro stkTmp outRev; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .fAcc, initReg, mkStk [] [] [] [] [] [] (b :: t) stkTmp outRev⟩ =
        some ⟨some .fAcc, initReg, mkStk [] [] [] [] [] [] t stkTmp outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkAcc]
    rw [iter_succ _ _ _ hst]; exact ih stkTmp outRev

private lemma run_fM : ∀ (stkM stkAcc stkTmp outRev : List Bool),
    iter (stkM.length + 1) ⟨some .fM, initReg, mkStk [] [] [] [] [] stkM stkAcc stkTmp outRev⟩ =
    some ⟨some .fAcc, initReg, mkStk [] [] [] [] [] [] stkAcc stkTmp outRev⟩ := by
  intro stkM; induction stkM with
  | nil =>
    intro stkAcc stkTmp outRev; rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_; simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkM]
  | cons b t ih =>
    intro stkAcc stkTmp outRev; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .fM, initReg, mkStk [] [] [] [] [] (b :: t) stkAcc stkTmp outRev⟩ =
        some ⟨some .fM, initReg, mkStk [] [] [] [] [] t stkAcc stkTmp outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkM]
    rw [iter_succ _ _ _ hst]; exact ih stkAcc stkTmp outRev

private lemma run_fN2 : ∀ (stkN2 stkM stkAcc stkTmp outRev : List Bool),
    iter (stkN2.length + 1) ⟨some .fN2, initReg, mkStk [] [] [] [] stkN2 stkM stkAcc stkTmp outRev⟩ =
    some ⟨some .fM, initReg, mkStk [] [] [] [] [] stkM stkAcc stkTmp outRev⟩ := by
  intro stkN2; induction stkN2 with
  | nil =>
    intro stkM stkAcc stkTmp outRev; rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_; simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN2]
  | cons b t ih =>
    intro stkM stkAcc stkTmp outRev; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .fN2, initReg, mkStk [] [] [] [] (b :: t) stkM stkAcc stkTmp outRev⟩ =
        some ⟨some .fN2, initReg, mkStk [] [] [] [] t stkM stkAcc stkTmp outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN2]
    rw [iter_succ _ _ _ hst]; exact ih stkM stkAcc stkTmp outRev

private lemma run_fN : ∀ (stkN stkN2 stkM stkAcc stkTmp outRev : List Bool),
    iter (stkN.length + 1) ⟨some .fN, initReg, mkStk [] [] [] stkN stkN2 stkM stkAcc stkTmp outRev⟩ =
    some ⟨some .fN2, initReg, mkStk [] [] [] [] stkN2 stkM stkAcc stkTmp outRev⟩ := by
  intro stkN; induction stkN with
  | nil =>
    intro stkN2 stkM stkAcc stkTmp outRev; rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_; simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN]
  | cons b t ih =>
    intro stkN2 stkM stkAcc stkTmp outRev; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .fN, initReg, mkStk [] [] [] (b :: t) stkN2 stkM stkAcc stkTmp outRev⟩ =
        some ⟨some .fN, initReg, mkStk [] [] [] t stkN2 stkM stkAcc stkTmp outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN]
    rw [iter_succ _ _ _ hst]; exact ih stkN2 stkM stkAcc stkTmp outRev

private lemma run_fSrc : ∀ (src stkN stkN2 stkM stkAcc stkTmp outRev : List Bool),
    iter (src.length + 1) ⟨some .fSrc, initReg, mkStk [] [] src stkN stkN2 stkM stkAcc stkTmp outRev⟩ =
    some ⟨some .fN, initReg, mkStk [] [] [] stkN stkN2 stkM stkAcc stkTmp outRev⟩ := by
  intro src; induction src with
  | nil =>
    intro stkN stkN2 stkM stkAcc stkTmp outRev; rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_; simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
  | cons b t ih =>
    intro stkN stkN2 stkM stkAcc stkTmp outRev; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .fSrc, initReg, mkStk [] [] (b :: t) stkN stkN2 stkM stkAcc stkTmp outRev⟩ =
        some ⟨some .fSrc, initReg, mkStk [] [] t stkN stkN2 stkM stkAcc stkTmp outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
    rw [iter_succ _ _ _ hst]; exact ih stkN stkN2 stkM stkAcc stkTmp outRev

private lemma run_failDrain (src stkN stkN2 stkM stkAcc stkTmp outRev : List Bool) :
    ∃ t ≤ src.length + stkN.length + stkN2.length + stkM.length +
        stkAcc.length + stkTmp.length + outRev.length + 7,
      iter t ⟨some .fSrc, initReg, mkStk [] [] src stkN stkN2 stkM stkAcc stkTmp outRev⟩ =
      some (haltList cnfTM []) := by
  have h := iter_trans (run_fSrc src stkN stkN2 stkM stkAcc stkTmp outRev)
    (iter_trans (run_fN stkN stkN2 stkM stkAcc stkTmp outRev)
      (iter_trans (run_fN2 stkN2 stkM stkAcc stkTmp outRev)
        (iter_trans (run_fM stkM stkAcc stkTmp outRev)
          (iter_trans (run_fAcc stkAcc stkTmp outRev)
            (iter_trans (run_fTmp stkTmp outRev) (run_fOutRev outRev))))))
  exact ⟨_, by omega, h⟩

private lemma run_encOut : ∀ (ys acc : List Bool),
    iter (ys.length + 1) ⟨some .encOut, initReg, mkStk [] (bitEncode acc) [] [] [] [] [] [] ys⟩ =
    some (haltList cnfTM (bitEncode (ys.reverse ++ acc))) := by
  intro ys; induction ys with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine iter_succ 0 _ _ ?_
    simp only [TM2.step, cnfProg, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, upd_outRev]
    congr 1; dsimp only [haltList, cnfTM]; congr 1; funext k; cases k <;> rfl
  | cons b t ih =>
    intro acc; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .encOut, initReg, mkStk [] (bitEncode acc) [] [] [] [] [] [] (b :: t)⟩ =
        some ⟨some .encOut, initReg, mkStk [] (bitEncode (b :: acc)) [] [] [] [] [] [] t⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, bitEncode_cons, upd_outRev, upd_out]
    rw [iter_succ _ _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; rfl

private lemma run_drainOkN : ∀ (stkN outRev : List Bool),
    iter (stkN.length + 1) ⟨some .drainOkN, initReg, mkStk [] [] [] stkN [] [] [] [] outRev⟩ =
    some ⟨some .encOut, initReg, mkStk [] [] [] [] [] [] [] [] outRev⟩ := by
  intro stkN; induction stkN with
  | nil =>
    intro outRev; rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_; simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN]
  | cons b t ih =>
    intro outRev; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .drainOkN, initReg, mkStk [] [] [] (b :: t) [] [] [] [] outRev⟩ =
        some ⟨some .drainOkN, initReg, mkStk [] [] [] t [] [] [] [] outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN]
    rw [iter_succ _ _ _ hst]; exact ih outRev

private lemma run_drainOk : ∀ (src stkN outRev : List Bool),
    iter (src.length + 1) ⟨some .drainOk, initReg, mkStk [] [] src stkN [] [] [] [] outRev⟩ =
    some ⟨some .drainOkN, initReg, mkStk [] [] [] stkN [] [] [] [] outRev⟩ := by
  intro src; induction src with
  | nil =>
    intro stkN outRev; rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine iter_succ 0 _ _ ?_; simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
  | cons b t ih =>
    intro stkN outRev; rw [List.length_cons]
    have hst : TM2.step cnfProg ⟨some .drainOk, initReg, mkStk [] [] (b :: t) stkN [] [] [] [] outRev⟩ =
        some ⟨some .drainOk, initReg, mkStk [] [] t stkN [] [] [] [] outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
    rw [iter_succ _ _ _ hst]; exact ih stkN outRev

private lemma run_emitOutWire : ∀ (a : ℕ) (src stkN outRev : List Bool),
    iter (a + 1) ⟨some .emitOutWire, initReg,
      mkStk [] [] src stkN [] [] (List.replicate a true) [] outRev⟩ =
    some ⟨some .drainOk, initReg,
      mkStk [] [] src stkN [] [] [] [] ((encUnary a).reverse ++ outRev)⟩ := by
  intro a; induction a with
  | zero =>
    intro src stkN outRev
    rw [show 0 + 1 = 1 from rfl, encUnary_rev]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkAcc, upd_outRev]
  | succ a ih =>
    intro src stkN outRev
    have hst : TM2.step cnfProg ⟨some .emitOutWire, initReg,
        mkStk [] [] src stkN [] [] (List.replicate (a + 1) true) [] outRev⟩ =
      some ⟨some .emitOutWire, initReg,
        mkStk [] [] src stkN [] [] (List.replicate a true) [] (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkAcc, upd_outRev]
    rw [iter_succ _ _ _ hst, ih src stkN (true :: outRev)]
    simp only [encUnary_rev, List.cons_append, List.replicate_succ', List.append_assoc,
      List.nil_append]

/- ### Phase 1: Parsing `n` and `m` -/

private lemma run_readN_ok : ∀ (xs rest : List Bool) (k n : ℕ),
    unary xs = some (n, rest) → 0 < k + n →
    iter (n + 1) ⟨some .readN, initReg,
      mkStk [] [] xs (List.replicate k true) [] [] [] [] []⟩ =
    some ⟨some .readM, initReg,
      mkStk [] [] rest (List.replicate (k + n) true) [] [] [] [] []⟩ := by
  intro xs; induction xs with
  | nil => intro rest k n h; simp [unary_nil] at h
  | cons b r ih =>
    intro rest k n h hpos
    cases b with
    | false =>
      simp only [unary_cons_false, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.add_zero]
      refine iter_succ 0 _ _ ?_
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_src]
    | true =>
      simp only [unary_cons_true, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨n', rest'⟩, hr, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hst : TM2.step cnfProg ⟨some .readN, initReg,
          mkStk [] [] (true :: r) (List.replicate k true) [] [] [] [] []⟩ =
        some ⟨some .readN, initReg,
          mkStk [] [] r (List.replicate (k + 1) true) [] [] [] [] []⟩ := by
        simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_src, upd_stkN]
      rw [show n' + 1 + 1 = (n' + 1) + 1 from rfl, iter_succ _ _ _ hst]
      have := ih rest' (k + 1) n' hr (by omega)
      rw [show k + 1 + n' = k + (n' + 1) by omega] at this
      exact this

private lemma run_readN_zero (rest : List Bool) :
    iter 1 ⟨some .readN, initReg, mkStk [] [] (false :: rest) [] [] [] [] [] []⟩ =
    some ⟨some .fSrc, initReg, mkStk [] [] rest [] [] [] [] [] []⟩ := by
  refine iter_succ 0 _ _ ?_
  simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]

private lemma run_readN_none : ∀ (xs : List Bool) (k : ℕ),
    unary xs = none →
    iter (xs.length + 1) ⟨some .readN, initReg,
      mkStk [] [] xs (List.replicate k true) [] [] [] [] []⟩ =
    some ⟨some .fSrc, initReg,
      mkStk [] [] [] (List.replicate (k + xs.length) true) [] [] [] [] []⟩ := by
  intro xs; induction xs with
  | nil =>
    intro k _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.add_zero]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
  | cons b r ih =>
    intro k h
    cases b with
    | false => simp [unary_cons_false] at h
    | true =>
      simp only [unary_cons_true, Option.map_eq_none_iff] at h
      rw [List.length_cons]
      have hst : TM2.step cnfProg ⟨some .readN, initReg,
          mkStk [] [] (true :: r) (List.replicate k true) [] [] [] [] []⟩ =
        some ⟨some .readN, initReg,
          mkStk [] [] r (List.replicate (k + 1) true) [] [] [] [] []⟩ := by
        simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_src, upd_stkN]
      rw [iter_succ _ _ _ hst]
      have := ih (k + 1) h
      rw [show k + 1 + r.length = k + (r.length + 1) by omega] at this
      exact this

private lemma run_readM_ok : ∀ (xs rest : List Bool) (n k m : ℕ),
    unary xs = some (m, rest) →
    iter (m + 1) ⟨some .readM, initReg,
      mkStk [] [] xs (List.replicate n true) [] (List.replicate k true) [] [] []⟩ =
    some ⟨some .hdrN, initReg,
      mkStk [] [] rest (List.replicate n true) [] (List.replicate (k + m) true) [] [] []⟩ := by
  intro xs; induction xs with
  | nil => intro rest n k m h; simp [unary_nil] at h
  | cons b r ih =>
    intro rest n k m h
    cases b with
    | false =>
      simp only [unary_cons_false, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [Nat.add_zero]
      refine iter_succ 0 _ _ ?_
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
    | true =>
      simp only [unary_cons_true, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨m', rest'⟩, hr, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hst : TM2.step cnfProg ⟨some .readM, initReg,
          mkStk [] [] (true :: r) (List.replicate n true) [] (List.replicate k true) [] [] []⟩ =
        some ⟨some .readM, initReg,
          mkStk [] [] r (List.replicate n true) [] (List.replicate (k + 1) true) [] [] []⟩ := by
        simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_src, upd_stkM]
      rw [show m' + 1 + 1 = (m' + 1) + 1 from rfl, iter_succ _ _ _ hst]
      have := ih rest' n (k + 1) m' hr
      rw [show k + 1 + m' = k + (m' + 1) by omega] at this
      exact this

private lemma run_readM_none : ∀ (xs : List Bool) (n k : ℕ),
    unary xs = none →
    iter (xs.length + 1) ⟨some .readM, initReg,
      mkStk [] [] xs (List.replicate n true) [] (List.replicate k true) [] [] []⟩ =
    some ⟨some .fSrc, initReg,
      mkStk [] [] [] (List.replicate n true) [] (List.replicate (k + xs.length) true) [] [] []⟩ := by
  intro xs; induction xs with
  | nil =>
    intro n k _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.add_zero]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
  | cons b r ih =>
    intro n k h
    cases b with
    | false => simp [unary_cons_false] at h
    | true =>
      simp only [unary_cons_true, Option.map_eq_none_iff] at h
      rw [List.length_cons]
      have hst : TM2.step cnfProg ⟨some .readM, initReg,
          mkStk [] [] (true :: r) (List.replicate n true) [] (List.replicate k true) [] [] []⟩ =
        some ⟨some .readM, initReg,
          mkStk [] [] r (List.replicate n true) [] (List.replicate (k + 1) true) [] [] []⟩ := by
        simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_src, upd_stkM]
      rw [iter_succ _ _ _ hst]
      have := ih n (k + 1) h
      rw [show k + 1 + r.length = k + (r.length + 1) by omega] at this
      exact this

/- ### Phase 2: Header `encUnary n ++ encUnary (n + 1 + 5 * m)` -/

private lemma run_hdrN : ∀ (a b : ℕ) (src stkM outRev : List Bool),
    iter (a + 1) ⟨some .hdrN, initReg,
      mkStk [] [] src (List.replicate a true) (List.replicate b true) stkM [] [] outRev⟩ =
    some ⟨some .hdrG1, initReg,
      mkStk [] [] src [] (List.replicate (a + b) true) stkM [] []
        (false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN, upd_outRev]
  | succ a ih =>
    intro b src stkM outRev
    have hst : TM2.step cnfProg ⟨some .hdrN, initReg,
        mkStk [] [] src (List.replicate (a + 1) true) (List.replicate b true) stkM [] [] outRev⟩ =
      some ⟨some .hdrN, initReg,
        mkStk [] [] src (List.replicate a true) (List.replicate (b + 1) true) stkM [] [] (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN, upd_stkN2, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_hdrG1 : ∀ (a b : ℕ) (src stkM outRev : List Bool),
    iter (a + 1) ⟨some .hdrG1, initReg,
      mkStk [] [] src (List.replicate b true) (List.replicate a true) stkM [] [] outRev⟩ =
    some ⟨some .hdrG2, initReg,
      mkStk [] [] src (List.replicate (a + b) true) [] stkM [] []
        (List.replicate (a + 1) true ++ outRev)⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN2, upd_outRev]
  | succ a ih =>
    intro b src stkM outRev
    have hst : TM2.step cnfProg ⟨some .hdrG1, initReg,
        mkStk [] [] src (List.replicate b true) (List.replicate (a + 1) true) stkM [] [] outRev⟩ =
      some ⟨some .hdrG1, initReg,
        mkStk [] [] src (List.replicate (b + 1) true) (List.replicate a true) stkM [] [] (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN2, upd_stkN, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ' (n := a + 1), List.append_assoc,
      List.singleton_append]

private lemma run_hdrG2 : ∀ (a b : ℕ) (src stkN outRev : List Bool),
    iter (a + 1) ⟨some .hdrG2, initReg,
      mkStk [] [] src stkN [] (List.replicate a true) [] (List.replicate b true) outRev⟩ =
    some ⟨some .hdrMRest, initReg,
      mkStk [] [] src stkN [] [] [] (List.replicate (a + b) true)
        (false :: (List.replicate (5 * a) true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkM, upd_outRev]
  | succ a ih =>
    intro b src stkN outRev
    have hst : TM2.step cnfProg ⟨some .hdrG2, initReg,
        mkStk [] [] src stkN [] (List.replicate (a + 1) true) [] (List.replicate b true) outRev⟩ =
      some ⟨some .hdrG2, initReg,
        mkStk [] [] src stkN [] (List.replicate a true) [] (List.replicate (b + 1) true)
          (true :: true :: true :: true :: true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkM, upd_stkTmp, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN (true :: true :: true :: true :: true :: outRev)]
    have h5 : List.replicate (5 * a) true ++ (true :: true :: true :: true :: true :: outRev) =
        List.replicate (5 * (a + 1)) true ++ outRev := by
      have h5' : (true :: true :: true :: true :: true :: outRev) = List.replicate 5 true ++ outRev := rfl
      rw [h5', ← List.append_assoc, rep_add_true, show 5 * a + 5 = 5 * (a + 1) by omega]
    rw [show a + (b + 1) = a + 1 + b by omega, h5]

private lemma run_hdrMRest : ∀ (a b : ℕ) (src stkN outRev : List Bool),
    iter (a + 1) ⟨some .hdrMRest, initReg,
      mkStk [] [] src stkN [] (List.replicate b true) [] (List.replicate a true) outRev⟩ =
    some ⟨some .notLoop, initReg,
      mkStk [] [] src stkN [] (List.replicate (a + b) true) [] [] outRev⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkTmp]
  | succ a ih =>
    intro b src stkN outRev
    have hst : TM2.step cnfProg ⟨some .hdrMRest, initReg,
        mkStk [] [] src stkN [] (List.replicate b true) [] (List.replicate (a + 1) true) outRev⟩ =
      some ⟨some .hdrMRest, initReg,
        mkStk [] [] src stkN [] (List.replicate (b + 1) true) [] (List.replicate a true) outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkTmp, upd_stkM]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN outRev]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_header (n m : ℕ) (src : List Bool) :
    iter (2 * n + 2 * m + 4) ⟨some .hdrN, initReg,
      mkStk [] [] src (List.replicate n true) [] (List.replicate m true) [] [] []⟩ =
    some ⟨some .notLoop, initReg,
      mkStk [] [] src (List.replicate n true) [] (List.replicate m true) [] []
        ((encUnary n ++ encUnary (n + 1 + 5 * m)).reverse)⟩ := by
  have h1 := run_hdrN n 0 src (List.replicate m true) []
  rw [Nat.add_zero] at h1
  have h2 := run_hdrG1 n 0 src (List.replicate m true) (false :: (List.replicate n true ++ []))
  rw [Nat.add_zero] at h2
  have h3 := run_hdrG2 m 0 src (List.replicate n true)
    (List.replicate (n + 1) true ++ (false :: (List.replicate n true ++ [])))
  rw [Nat.add_zero] at h3
  have h4 := run_hdrMRest m 0 src (List.replicate n true)
    (false :: (List.replicate (5 * m) true ++
      (List.replicate (n + 1) true ++ (false :: (List.replicate n true ++ [])))))
  rw [Nat.add_zero] at h4
  have hall := iter_trans (iter_trans (iter_trans h1 h2) h3) h4
  have hsteps : (n + 1) + (n + 1) + (m + 1) + (m + 1) = 2 * n + 2 * m + 4 := by omega
  rw [hsteps] at hall
  have hout : false :: (List.replicate (5 * m) true ++
      (List.replicate (n + 1) true ++ (false :: (List.replicate n true ++ [])))) =
      (encUnary n ++ encUnary (n + 1 + 5 * m)).reverse := by
    rw [List.reverse_append, encUnary_rev, encUnary_rev, List.append_nil, ← List.append_assoc,
      rep_add_true, show 5 * m + (n + 1) = n + 1 + 5 * m by omega]
    rfl
  rw [hout] at hall; exact hall

/- ### Phase 3: `notGates n` and the constant-`true` gate `(0, n)` -/

private lemma run_notEmit1 : ∀ (a b : ℕ) (src stkN stkN2 stkM outRev : List Bool),
    iter (a + 1) ⟨some .notEmit1, initReg,
      mkStk [] [] src stkN stkN2 stkM (List.replicate a true) (List.replicate b true) outRev⟩ =
    some ⟨some .notEmit2, initReg,
      mkStk [] [] src stkN stkN2 stkM [] (List.replicate (a + b) true)
        ((encUnary a).reverse ++ outRev)⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkN2 stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add, encUnary_rev]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkAcc, upd_outRev]
  | succ a ih =>
    intro b src stkN stkN2 stkM outRev
    have hst : TM2.step cnfProg ⟨some .notEmit1, initReg,
        mkStk [] [] src stkN stkN2 stkM (List.replicate (a + 1) true) (List.replicate b true) outRev⟩ =
      some ⟨some .notEmit1, initReg,
        mkStk [] [] src stkN stkN2 stkM (List.replicate a true) (List.replicate (b + 1) true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkAcc, upd_stkTmp, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkN2 stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, encUnary_rev, encUnary_rev, List.cons_append,
      List.cons_append, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_notEmit2 : ∀ (a b : ℕ) (src stkN stkN2 stkM outRev : List Bool),
    iter (a + 1) ⟨some .notEmit2, initReg,
      mkStk [] [] src stkN stkN2 stkM (List.replicate b true) (List.replicate a true) outRev⟩ =
    some ⟨some .notLoop, initReg,
      mkStk [] [] src stkN stkN2 stkM (List.replicate (a + b + 1) true) []
        ((encUnary a).reverse ++ outRev)⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkN2 stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add, encUnary_rev]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkTmp, upd_outRev, upd_stkAcc]
  | succ a ih =>
    intro b src stkN stkN2 stkM outRev
    have hst : TM2.step cnfProg ⟨some .notEmit2, initReg,
        mkStk [] [] src stkN stkN2 stkM (List.replicate b true) (List.replicate (a + 1) true) outRev⟩ =
      some ⟨some .notEmit2, initReg,
        mkStk [] [] src stkN stkN2 stkM (List.replicate (b + 1) true) (List.replicate a true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkTmp, upd_stkAcc, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkN2 stkM (true :: outRev)]
    rw [show a + (b + 1) + 1 = a + 1 + b + 1 by omega, encUnary_rev, encUnary_rev, List.cons_append,
      List.cons_append, List.replicate_succ' (n := a), List.append_assoc, List.singleton_append]

private lemma run_notLoop : ∀ (r i : ℕ) (src stkM outRev : List Bool),
    ∃ t ≤ r * (2 * (i + r) + 3) + 1,
      iter t ⟨some .notLoop, initReg,
        mkStk [] [] src (List.replicate r true) (List.replicate i true) stkM (List.replicate i true) [] outRev⟩ =
      some ⟨some .notRest, initReg,
        mkStk [] [] src [] (List.replicate (i + r) true) stkM (List.replicate (i + r) true) []
          ((encGates (notGatesFrom i r)).reverse ++ outRev)⟩ := by
  intro r; induction r with
  | zero =>
    intro i src stkM outRev
    refine ⟨1, by omega, ?_⟩
    rw [Nat.add_zero]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, notGatesFrom, encGates, upd_stkN]
  | succ r ih =>
    intro i src stkM outRev
    have hst : TM2.step cnfProg ⟨some .notLoop, initReg,
        mkStk [] [] src (List.replicate (r + 1) true) (List.replicate i true) stkM (List.replicate i true) [] outRev⟩ =
      some ⟨some .notEmit1, initReg,
        mkStk [] [] src (List.replicate r true) (List.replicate (i + 1) true) stkM (List.replicate i true) [] outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN, upd_stkN2]
    have h1 := run_notEmit1 i 0 src (List.replicate r true) (List.replicate (i + 1) true) stkM outRev
    rw [Nat.add_zero] at h1
    have h2 := run_notEmit2 i 0 src (List.replicate r true) (List.replicate (i + 1) true) stkM
      ((encUnary i).reverse ++ outRev)
    rw [Nat.add_zero] at h2
    obtain ⟨t', ht', hrec⟩ := ih (i + 1) src stkM ((encUnary i).reverse ++ ((encUnary i).reverse ++ outRev))
    have hstep1 : iter 1 ⟨some .notLoop, initReg,
        mkStk [] [] src (List.replicate (r + 1) true) (List.replicate i true) stkM (List.replicate i true) [] outRev⟩ =
      some ⟨some .notEmit1, initReg,
        mkStk [] [] src (List.replicate r true) (List.replicate (i + 1) true) stkM (List.replicate i true) [] outRev⟩ :=
      iter_succ 0 _ _ hst
    have hall := iter_trans (iter_trans (iter_trans hstep1 h1) h2) hrec
    have hout : (encGates (notGatesFrom (i + 1) r)).reverse ++
        ((encUnary i).reverse ++ ((encUnary i).reverse ++ outRev)) =
        (encGates (notGatesFrom i (r + 1))).reverse ++ outRev := by
      simp [notGatesFrom, encGates_cons, List.reverse_append, List.append_assoc]
    rw [show i + 1 + r = i + (r + 1) by omega, hout] at hall
    have hbd : 1 + (i + 1) + (i + 1) + t' ≤ (r + 1) * (2 * (i + (r + 1)) + 3) + 1 := by
      have h1' : r * (2 * (i + 1 + r) + 3) = r * (2 * (i + (r + 1)) + 3) := by congr 1; omega
      rw [h1'] at ht'
      have h2' : (r + 1) * (2 * (i + (r + 1)) + 3) = r * (2 * (i + (r + 1)) + 3) + (2 * (i + (r + 1)) + 3) := by
        rw [Nat.succ_mul]
      omega
    exact ⟨_, hbd, hall⟩

private lemma run_notRest : ∀ (a b c : ℕ) (src stkM outRev : List Bool),
    iter (a + 1) ⟨some .notRest, initReg,
      mkStk [] [] src (List.replicate b true) (List.replicate a true) stkM (List.replicate c true) [] outRev⟩ =
    some ⟨some .trueGate1, initReg,
      mkStk [] [] src (List.replicate (a + b) true) [] stkM (List.replicate (a + c) true) []
        ((encUnary 0).reverse ++ outRev)⟩ := by
  intro a; induction a with
  | zero =>
    intro b c src stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add, Nat.zero_add, encUnary_rev]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN2, upd_outRev]
  | succ a ih =>
    intro b c src stkM outRev
    have hst : TM2.step cnfProg ⟨some .notRest, initReg,
        mkStk [] [] src (List.replicate b true) (List.replicate (a + 1) true) stkM (List.replicate c true) [] outRev⟩ =
      some ⟨some .notRest, initReg,
        mkStk [] [] src (List.replicate (b + 1) true) (List.replicate a true) stkM (List.replicate (c + 1) true) [] outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN2, upd_stkN, upd_stkAcc]
    rw [iter_succ _ _ _ hst, ih (b + 1) (c + 1) src stkM outRev]
    rw [show a + (b + 1) = a + 1 + b by omega, show a + (c + 1) = a + 1 + c by omega]

private lemma run_trueGate1 : ∀ (a b : ℕ) (src stkM stkAcc outRev : List Bool),
    iter (a + 1) ⟨some .trueGate1, initReg,
      mkStk [] [] src (List.replicate a true) (List.replicate b true) stkM stkAcc [] outRev⟩ =
    some ⟨some .trueGate2, initReg,
      mkStk [] [] src [] (List.replicate (a + b) true) stkM stkAcc []
        ((encUnary a).reverse ++ outRev)⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkM stkAcc outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add, encUnary_rev]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN, upd_outRev]
  | succ a ih =>
    intro b src stkM stkAcc outRev
    have hst : TM2.step cnfProg ⟨some .trueGate1, initReg,
        mkStk [] [] src (List.replicate (a + 1) true) (List.replicate b true) stkM stkAcc [] outRev⟩ =
      some ⟨some .trueGate1, initReg,
        mkStk [] [] src (List.replicate a true) (List.replicate (b + 1) true) stkM stkAcc [] (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN, upd_stkN2, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkM stkAcc (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, encUnary_rev, encUnary_rev, List.cons_append,
      List.cons_append, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_trueGate2 : ∀ (a b : ℕ) (src stkM stkAcc outRev : List Bool),
    iter (a + 1) ⟨some .trueGate2, initReg,
      mkStk [] [] src (List.replicate b true) (List.replicate a true) stkM stkAcc [] outRev⟩ =
    some ⟨some .clauseLoop, initReg,
      mkStk [] [] src (List.replicate (a + b) true) [] stkM stkAcc [] outRev⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkM stkAcc outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN2]
  | succ a ih =>
    intro b src stkM stkAcc outRev
    have hst : TM2.step cnfProg ⟨some .trueGate2, initReg,
        mkStk [] [] src (List.replicate b true) (List.replicate (a + 1) true) stkM stkAcc [] outRev⟩ =
      some ⟨some .trueGate2, initReg,
        mkStk [] [] src (List.replicate (b + 1) true) (List.replicate a true) stkM stkAcc [] outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN2, upd_stkN]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkM stkAcc outRev]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_notAndTrue (n : ℕ) (src stkM outRev : List Bool) :
    ∃ t ≤ n * (2 * n + 3) + 3 * n + 4,
      iter t ⟨some .notLoop, initReg,
        mkStk [] [] src (List.replicate n true) [] stkM [] [] outRev⟩ =
      some ⟨some .clauseLoop, initReg,
        mkStk [] [] src (List.replicate n true) [] stkM (List.replicate (2 * n) true) []
          ((encGates (notGates n ++ [(0, n)])).reverse ++ outRev)⟩ := by
  obtain ⟨t1, ht1, h1⟩ := run_notLoop n 0 src stkM outRev
  rw [Nat.zero_add] at ht1
  rw [Nat.zero_add, notGatesFrom_zero] at h1
  have h2 := run_notRest n 0 n src stkM ((encGates (notGates n)).reverse ++ outRev)
  rw [Nat.add_zero, show n + n = 2 * n by omega] at h2
  have h3 := run_trueGate1 n 0 src stkM (List.replicate (2 * n) true)
    ((encUnary 0).reverse ++ ((encGates (notGates n)).reverse ++ outRev))
  rw [Nat.add_zero] at h3
  have h4 := run_trueGate2 n 0 src stkM (List.replicate (2 * n) true)
    ((encUnary n).reverse ++ ((encUnary 0).reverse ++ ((encGates (notGates n)).reverse ++ outRev)))
  rw [Nat.add_zero] at h4
  have hall := iter_trans (iter_trans (iter_trans h1 h2) h3) h4
  have hout : (encUnary n).reverse ++ ((encUnary 0).reverse ++ ((encGates (notGates n)).reverse ++ outRev)) =
      (encGates (notGates n ++ [(0, n)])).reverse ++ outRev := by
    simp [encGates, List.reverse_append, List.append_assoc]
  rw [hout] at hall
  exact ⟨_, by omega, hall⟩

/- ### Phase 4: Literal streaming and 5-gate clause emission -/

private lemma stepAux_litFinish (slot : LitSlot) (sign : Bool)
    (src stkN stkN2 stkM stkAcc stkTmp outRev : List Bool) :
    TM2.stepAux litFinishStmt (none, slot, sign) (mkStk [] [] src stkN stkN2 stkM stkAcc stkTmp outRev) =
    match slot with
    | .l1 => ⟨some .litSign, (none, .l2, false), mkStk [] [] src stkN stkN2 stkM stkAcc stkTmp outRev⟩
    | .l2 => ⟨some .g2a, initReg, mkStk [] [] src stkN stkN2 stkM stkAcc stkTmp (true :: outRev)⟩
    | .l3 => ⟨some .g4a, initReg, mkStk [] [] src stkN stkN2 stkM stkAcc stkTmp outRev⟩ := by
  cases slot <;> simp [litFinishStmt, TM2.stepAux, initReg, mkStk, upd_outRev]

private lemma run_litRestN : ∀ (a b : ℕ) (slot : LitSlot) (sign : Bool)
    (src stkM stkAcc stkTmp outRev : List Bool),
    iter (a + 1) ⟨some .litRestN, (none, slot, sign),
      mkStk [] [] src (List.replicate b true) (List.replicate a true) stkM stkAcc stkTmp outRev⟩ =
    some (match slot with
      | .l1 => ⟨some .litSign, (none, .l2, false),
          mkStk [] [] src (List.replicate (a + b) true) [] stkM stkAcc stkTmp outRev⟩
      | .l2 => ⟨some .g2a, initReg,
          mkStk [] [] src (List.replicate (a + b) true) [] stkM stkAcc stkTmp (true :: outRev)⟩
      | .l3 => ⟨some .g4a, initReg,
          mkStk [] [] src (List.replicate (a + b) true) [] stkM stkAcc stkTmp outRev⟩) := by
  intro a; induction a with
  | zero =>
    intro b slot sign src stkM stkAcc stkTmp outRev
    rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp only [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_zero, List.head?_nil,
      List.tail_nil, Option.isSome_none, cond_false, upd_stkN2]
    exact congrArg some (stepAux_litFinish slot sign src (List.replicate b true) [] stkM stkAcc stkTmp outRev)
  | succ a ih =>
    intro b slot sign src stkM stkAcc stkTmp outRev
    have hst : TM2.step cnfProg ⟨some .litRestN, (none, slot, sign),
        mkStk [] [] src (List.replicate b true) (List.replicate (a + 1) true) stkM stkAcc stkTmp outRev⟩ =
      some ⟨some .litRestN, (none, slot, sign),
        mkStk [] [] src (List.replicate (b + 1) true) (List.replicate a true) stkM stkAcc stkTmp outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN2, upd_stkN]
    rw [iter_succ _ _ _ hst, ih (b + 1) slot sign src stkM stkAcc stkTmp outRev]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_litEmitN : ∀ (a b : ℕ) (slot : LitSlot) (sign : Bool)
    (src stkM stkAcc stkTmp outRev : List Bool),
    iter (a + 1) ⟨some .litEmitN, (none, slot, sign),
      mkStk [] [] src (List.replicate a true) (List.replicate b true) stkM stkAcc stkTmp outRev⟩ =
    some ⟨some .litRestN, (none, slot, sign),
      mkStk [] [] src [] (List.replicate (a + b) true) stkM stkAcc stkTmp
        (false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b slot sign src stkM stkAcc stkTmp outRev
    rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN, upd_outRev]
  | succ a ih =>
    intro b slot sign src stkM stkAcc stkTmp outRev
    have hst : TM2.step cnfProg ⟨some .litEmitN, (none, slot, sign),
        mkStk [] [] src (List.replicate (a + 1) true) (List.replicate b true) stkM stkAcc stkTmp outRev⟩ =
      some ⟨some .litEmitN, (none, slot, sign),
        mkStk [] [] src (List.replicate a true) (List.replicate (b + 1) true) stkM stkAcc stkTmp (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN, upd_stkN2, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) slot sign src stkM stkAcc stkTmp (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_litEmitV_false : ∀ (v rem : ℕ) (slot : LitSlot)
    (src stkM stkAcc stkTmp outRev : List Bool),
    iter (v + 1) ⟨some .litEmitV, (none, slot, false),
      mkStk [] [] src (List.replicate rem true) (List.replicate v true) stkM stkAcc stkTmp outRev⟩ =
    some (match slot with
      | .l1 => ⟨some .litSign, (none, .l2, false),
          mkStk [] [] src (List.replicate (v + rem) true) [] stkM stkAcc stkTmp ((encUnary v).reverse ++ outRev)⟩
      | .l2 => ⟨some .g2a, initReg,
          mkStk [] [] src (List.replicate (v + rem) true) [] stkM stkAcc stkTmp (true :: ((encUnary v).reverse ++ outRev))⟩
      | .l3 => ⟨some .g4a, initReg,
          mkStk [] [] src (List.replicate (v + rem) true) [] stkM stkAcc stkTmp ((encUnary v).reverse ++ outRev)⟩) := by
  intro v; induction v with
  | zero =>
    intro rem slot src stkM stkAcc stkTmp outRev
    rw [show 0 + 1 = 1 from rfl, Nat.zero_add, encUnary_rev]
    refine iter_succ 0 _ _ ?_
    simp only [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_zero, List.head?_nil,
      List.tail_nil, Option.isSome_none, cond_false, upd_stkN2, upd_outRev]
    exact congrArg some (stepAux_litFinish slot false src (List.replicate rem true) [] stkM stkAcc stkTmp (false :: outRev))
  | succ v ih =>
    intro rem slot src stkM stkAcc stkTmp outRev
    have hst : TM2.step cnfProg ⟨some .litEmitV, (none, slot, false),
        mkStk [] [] src (List.replicate rem true) (List.replicate (v + 1) true) stkM stkAcc stkTmp outRev⟩ =
      some ⟨some .litEmitV, (none, slot, false),
        mkStk [] [] src (List.replicate (rem + 1) true) (List.replicate v true) stkM stkAcc stkTmp (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN2, upd_stkN, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (rem + 1) slot src stkM stkAcc stkTmp (true :: outRev)]
    have h1 : v + (rem + 1) = v + 1 + rem := by omega
    have h2 : (encUnary v).reverse ++ (true :: outRev) = (encUnary (v + 1)).reverse ++ outRev := by
      simp [encUnary_rev, List.replicate_succ', List.append_assoc]
    rw [h1, h2]

private lemma run_litEmitV_true : ∀ (v rem : ℕ) (slot : LitSlot)
    (src stkM stkAcc stkTmp outRev : List Bool),
    iter (v + 1) ⟨some .litEmitV, (none, slot, true),
      mkStk [] [] src (List.replicate rem true) (List.replicate v true) stkM stkAcc stkTmp outRev⟩ =
    some ⟨some .litEmitN, (none, slot, true),
      mkStk [] [] src (List.replicate (v + rem) true) [] stkM stkAcc stkTmp
        (List.replicate v true ++ outRev)⟩ := by
  intro v; induction v with
  | zero =>
    intro rem slot src stkM stkAcc stkTmp outRev
    rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkN2]
  | succ v ih =>
    intro rem slot src stkM stkAcc stkTmp outRev
    have hst : TM2.step cnfProg ⟨some .litEmitV, (none, slot, true),
        mkStk [] [] src (List.replicate rem true) (List.replicate (v + 1) true) stkM stkAcc stkTmp outRev⟩ =
      some ⟨some .litEmitV, (none, slot, true),
        mkStk [] [] src (List.replicate (rem + 1) true) (List.replicate v true) stkM stkAcc stkTmp (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkN2, upd_stkN, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (rem + 1) slot src stkM stkAcc stkTmp (true :: outRev)]
    rw [show v + (rem + 1) = v + 1 + rem by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_litVar_ok : ∀ (bs rest : List Bool) (v k rem : ℕ) (slot : LitSlot) (sign : Bool)
    (stkM stkAcc stkTmp outRev : List Bool),
    unary bs = some (v, rest) → v < rem →
    iter (v + 1) ⟨some .litVar, (none, slot, sign),
      mkStk [] [] bs (List.replicate rem true) (List.replicate k true) stkM stkAcc stkTmp outRev⟩ =
    some ⟨some .litEmitV, (none, slot, sign),
      mkStk [] [] rest (List.replicate (rem - v) true) (List.replicate (k + v) true) stkM stkAcc stkTmp outRev⟩ := by
  intro bs; induction bs with
  | nil => intro rest v k rem _ _ _ _ _ _ h; simp [unary_nil] at h
  | cons b r ih =>
    intro rest v k rem slot sign stkM stkAcc stkTmp outRev h hlt
    cases b with
    | false =>
      simp only [unary_cons_false, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
      rw [show 0 + 1 = 1 from rfl, Nat.sub_zero, Nat.add_zero]
      refine iter_succ 0 _ _ ?_
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_src]
    | true =>
      simp only [unary_cons_true, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨v', rest'⟩, hr, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
      have hst : TM2.step cnfProg ⟨some .litVar, (none, slot, sign),
          mkStk [] [] (true :: r) (List.replicate (rem' + 1) true) (List.replicate k true) stkM stkAcc stkTmp outRev⟩ =
        some ⟨some .litVar, (none, slot, sign),
          mkStk [] [] r (List.replicate rem' true) (List.replicate (k + 1) true) stkM stkAcc stkTmp outRev⟩ := by
        simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_src, upd_stkN, upd_stkN2]
      rw [show v' + 1 + 1 = (v' + 1) + 1 from rfl, iter_succ _ _ _ hst]
      have hrec := ih rest' v' (k + 1) rem' slot sign stkM stkAcc stkTmp outRev hr (by omega)
      rw [show rem' - v' = rem' + 1 - (v' + 1) by omega, show k + 1 + v' = k + (v' + 1) by omega] at hrec
      exact hrec

private lemma run_litVar_fail : ∀ (bs : List Bool) (k rem : ℕ) (slot : LitSlot) (sign : Bool)
    (stkM stkAcc stkTmp outRev : List Bool),
    (unary bs = none ∨ ∃ v rest, unary bs = some (v, rest) ∧ rem ≤ v) →
    ∃ t ≤ bs.length + 1, ∃ src' n1 n2,
      src'.length ≤ bs.length ∧ n1 + n2 = k + rem ∧
      iter t ⟨some .litVar, (none, slot, sign),
        mkStk [] [] bs (List.replicate rem true) (List.replicate k true) stkM stkAcc stkTmp outRev⟩ =
      some ⟨some .fSrc, initReg,
        mkStk [] [] src' (List.replicate n1 true) (List.replicate n2 true) stkM stkAcc stkTmp outRev⟩ := by
  intro bs; induction bs with
  | nil =>
    intro k rem slot sign stkM stkAcc stkTmp outRev _
    refine ⟨1, by simp, [], rem, k, by simp, by omega, ?_⟩
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
  | cons b r ih =>
    intro k rem slot sign stkM stkAcc stkTmp outRev hfail
    cases b with
    | false =>
      have hrem0 : rem = 0 := by
        rcases hfail with h | ⟨v, rest, hu, hle⟩
        · simp [unary_cons_false] at h
        · simp only [unary_cons_false, Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩; omega
      subst hrem0
      refine ⟨1, by simp, r, 0, k, by simp, by omega, ?_⟩
      refine iter_succ 0 _ _ ?_
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
    | true =>
      cases rem with
      | zero =>
        refine ⟨1, by simp, r, 0, k, by simp, by omega, ?_⟩
        refine iter_succ 0 _ _ ?_
        simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src, upd_stkN]
      | succ rem' =>
        have hst : TM2.step cnfProg ⟨some .litVar, (none, slot, sign),
            mkStk [] [] (true :: r) (List.replicate (rem' + 1) true) (List.replicate k true) stkM stkAcc stkTmp outRev⟩ =
          some ⟨some .litVar, (none, slot, sign),
            mkStk [] [] r (List.replicate rem' true) (List.replicate (k + 1) true) stkM stkAcc stkTmp outRev⟩ := by
          simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_src, upd_stkN, upd_stkN2]
        have hfail' : unary r = none ∨ ∃ v rest, unary r = some (v, rest) ∧ rem' ≤ v := by
          rcases hfail with h | ⟨v, rest, hu, hle⟩
          · simp only [unary_cons_true, Option.map_eq_none_iff] at h; exact Or.inl h
          · simp only [unary_cons_true, Option.map_eq_some_iff] at hu
            rcases hu with ⟨⟨v', rest'⟩, hr, hpair⟩
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            exact Or.inr ⟨v', rest', hr, by omega⟩
        obtain ⟨t', ht', src', n1, n2, hsrc, hn12, hrec⟩ :=
          ih (k + 1) rem' slot sign stkM stkAcc stkTmp outRev hfail'
        refine ⟨t' + 1, by simp only [List.length_cons]; omega, src', n1, n2,
          by simp only [List.length_cons]; omega, by omega, ?_⟩
        rw [iter_succ _ _ _ hst]; exact hrec

private lemma run_lit_ok (n : ℕ) (bs rest : List Bool) (l : Bool × ℕ) (slot : LitSlot)
    (stkM stkAcc stkTmp outRev : List Bool)
    (hl : lit bs = some (l, rest)) (hlt : l.2 < n) :
    ∃ t ≤ 4 * n + 5,
      iter t ⟨some .litSign, (none, slot, false),
        mkStk [] [] bs (List.replicate n true) [] stkM stkAcc stkTmp outRev⟩ =
      some (match slot with
        | .l1 => ⟨some .litSign, (none, .l2, false),
            mkStk [] [] rest (List.replicate n true) [] stkM stkAcc stkTmp
              ((encUnary (negWire n l)).reverse ++ outRev)⟩
        | .l2 => ⟨some .g2a, initReg,
            mkStk [] [] rest (List.replicate n true) [] stkM stkAcc stkTmp
              (true :: ((encUnary (negWire n l)).reverse ++ outRev))⟩
        | .l3 => ⟨some .g4a, initReg,
            mkStk [] [] rest (List.replicate n true) [] stkM stkAcc stkTmp
              ((encUnary (negWire n l)).reverse ++ outRev)⟩) := by
  cases bs with
  | nil => simp [lit] at hl
  | cons s r =>
    simp only [lit, Option.map_eq_some_iff] at hl
    rcases hl with ⟨⟨v, rest'⟩, hr, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    dsimp only at hlt
    have hst : iter 1 ⟨some .litSign, (none, slot, false),
        mkStk [] [] (s :: r) (List.replicate n true) [] stkM stkAcc stkTmp outRev⟩ =
      some ⟨some .litVar, (none, slot, s),
        mkStk [] [] r (List.replicate n true) [] stkM stkAcc stkTmp outRev⟩ := by
      refine iter_succ 0 _ _ ?_
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
    have hvar := run_litVar_ok r rest' v 0 n slot s stkM stkAcc stkTmp outRev hr hlt
    rw [Nat.zero_add] at hvar
    cases s with
    | false =>
      have hem := run_litEmitV_false v (n - v) slot rest' stkM stkAcc stkTmp outRev
      rw [show v + (n - v) = n by omega] at hem
      have hall := iter_trans (iter_trans hst hvar) hem
      dsimp only [negWire]; rw [if_neg Bool.false_ne_true]
      exact ⟨_, by omega, hall⟩
    | true =>
      have hemV := run_litEmitV_true v (n - v) slot rest' stkM stkAcc stkTmp outRev
      rw [show v + (n - v) = n by omega] at hemV
      have hemN := run_litEmitN n 0 slot true rest' stkM stkAcc stkTmp (List.replicate v true ++ outRev)
      rw [Nat.add_zero] at hemN
      have hrest := run_litRestN n 0 slot true rest' stkM stkAcc stkTmp
        (false :: (List.replicate n true ++ (List.replicate v true ++ outRev)))
      rw [Nat.add_zero] at hrest
      have hall := iter_trans (iter_trans (iter_trans (iter_trans hst hvar) hemV) hemN) hrest
      have hout : false :: (List.replicate n true ++ (List.replicate v true ++ outRev)) =
          (encUnary (negWire n (true, v))).reverse ++ outRev := by
        dsimp only [negWire]; rw [if_pos rfl, encUnary_rev, ← List.append_assoc, rep_add_true]
        rfl
      rw [hout] at hall
      exact ⟨_, by omega, hall⟩

private lemma run_lit_fail (n : ℕ) (bs : List Bool) (slot : LitSlot)
    (stkM stkAcc stkTmp outRev : List Bool)
    (hfail : lit bs = none ∨ ∃ l rest, lit bs = some (l, rest) ∧ n ≤ l.2) :
    ∃ t ≤ bs.length + 2, ∃ src' n1 n2,
      src'.length ≤ bs.length ∧ n1 + n2 = n ∧
      iter t ⟨some .litSign, (none, slot, false),
        mkStk [] [] bs (List.replicate n true) [] stkM stkAcc stkTmp outRev⟩ =
      some ⟨some .fSrc, initReg,
        mkStk [] [] src' (List.replicate n1 true) (List.replicate n2 true) stkM stkAcc stkTmp outRev⟩ := by
  cases bs with
  | nil =>
    refine ⟨1, by simp, [], n, 0, by simp, by omega, ?_⟩
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
  | cons s r =>
    have hst : iter 1 ⟨some .litSign, (none, slot, false),
        mkStk [] [] (s :: r) (List.replicate n true) [] stkM stkAcc stkTmp outRev⟩ =
      some ⟨some .litVar, (none, slot, s),
        mkStk [] [] r (List.replicate n true) [] stkM stkAcc stkTmp outRev⟩ := by
      refine iter_succ 0 _ _ ?_
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_src]
    have hfail' : unary r = none ∨ ∃ v rest, unary r = some (v, rest) ∧ n ≤ v := by
      rcases hfail with h | ⟨l, rest, hl, hle⟩
      · simp only [lit, Option.map_eq_none_iff] at h; exact Or.inl h
      · simp only [lit, Option.map_eq_some_iff] at hl
        rcases hl with ⟨⟨v, rest'⟩, hr, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        exact Or.inr ⟨v, rest', hr, hle⟩
    obtain ⟨t', ht', src', n1, n2, hsrc, hn12, hvar⟩ :=
      run_litVar_fail r 0 n slot s stkM stkAcc stkTmp outRev hfail'
    refine ⟨1 + t', by simp only [List.length_cons]; omega, src', n1, n2,
      by simp only [List.length_cons]; omega, by omega, iter_trans hst hvar⟩

/- ### Gates 2–5 (`g2a`..`g5Rest`) -/

private lemma run_g2a : ∀ (a b : ℕ) (src stkN stkM outRev : List Bool),
    iter (a + 1) ⟨some .g2a, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate a true) (List.replicate b true) outRev⟩ =
    some ⟨some .g2b, initReg,
      mkStk [] [] src stkN [] stkM [] (List.replicate (a + b) true)
        (true :: false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkAcc, upd_outRev]
  | succ a ih =>
    intro b src stkN stkM outRev
    have hst : TM2.step cnfProg ⟨some .g2a, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate (a + 1) true) (List.replicate b true) outRev⟩ =
      some ⟨some .g2a, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate a true) (List.replicate (b + 1) true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkAcc, upd_stkTmp, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_g2b : ∀ (a b : ℕ) (src stkN stkM outRev : List Bool),
    iter (a + 1) ⟨some .g2b, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate b true) (List.replicate a true) outRev⟩ =
    some ⟨some .g3a, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate (a + b) true) []
        (true :: true :: false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkTmp, upd_outRev]
  | succ a ih =>
    intro b src stkN stkM outRev
    have hst : TM2.step cnfProg ⟨some .g2b, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate b true) (List.replicate (a + 1) true) outRev⟩ =
      some ⟨some .g2b, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate (b + 1) true) (List.replicate a true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkTmp, upd_stkAcc, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_g3a : ∀ (a b : ℕ) (src stkN stkM outRev : List Bool),
    iter (a + 1) ⟨some .g3a, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate a true) (List.replicate b true) outRev⟩ =
    some ⟨some .litSign, (none, .l3, false),
      mkStk [] [] src stkN [] stkM [] (List.replicate (a + b) true)
        (false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkAcc, upd_outRev]
  | succ a ih =>
    intro b src stkN stkM outRev
    have hst : TM2.step cnfProg ⟨some .g3a, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate (a + 1) true) (List.replicate b true) outRev⟩ =
      some ⟨some .g3a, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate a true) (List.replicate (b + 1) true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkAcc, upd_stkTmp, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_g4a : ∀ (a b : ℕ) (src stkN stkM outRev : List Bool),
    iter (a + 1) ⟨some .g4a, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate b true) (List.replicate a true) outRev⟩ =
    some ⟨some .g4b, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate (a + b) true) []
        (true :: true :: true :: false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkTmp, upd_outRev]
  | succ a ih =>
    intro b src stkN stkM outRev
    have hst : TM2.step cnfProg ⟨some .g4a, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate b true) (List.replicate (a + 1) true) outRev⟩ =
      some ⟨some .g4a, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate (b + 1) true) (List.replicate a true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkTmp, upd_stkAcc, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_g4b : ∀ (a b : ℕ) (src stkN stkM outRev : List Bool),
    iter (a + 1) ⟨some .g4b, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate a true) (List.replicate b true) outRev⟩ =
    some ⟨some .g5a, initReg,
      mkStk [] [] src stkN [] stkM [] (List.replicate (a + b) true)
        (true :: true :: true :: true :: false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkAcc, upd_outRev]
  | succ a ih =>
    intro b src stkN stkM outRev
    have hst : TM2.step cnfProg ⟨some .g4b, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate (a + 1) true) (List.replicate b true) outRev⟩ =
      some ⟨some .g4b, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate a true) (List.replicate (b + 1) true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkAcc, upd_stkTmp, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_g5a : ∀ (a b : ℕ) (src stkN stkM outRev : List Bool),
    iter (a + 1) ⟨some .g5a, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate b true) (List.replicate a true) outRev⟩ =
    some ⟨some .g5b, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate (a + b) true) []
        (true :: true :: true :: true :: false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkTmp, upd_outRev]
  | succ a ih =>
    intro b src stkN stkM outRev
    have hst : TM2.step cnfProg ⟨some .g5a, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate b true) (List.replicate (a + 1) true) outRev⟩ =
      some ⟨some .g5a, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate (b + 1) true) (List.replicate a true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkTmp, upd_stkAcc, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_g5b : ∀ (a b : ℕ) (src stkN stkM outRev : List Bool),
    iter (a + 1) ⟨some .g5b, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate a true) (List.replicate b true) outRev⟩ =
    some ⟨some .g5Rest, initReg,
      mkStk [] [] src stkN [] stkM [] (List.replicate (a + b) true)
        (false :: (List.replicate a true ++ outRev))⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, upd_stkAcc, upd_outRev]
  | succ a ih =>
    intro b src stkN stkM outRev
    have hst : TM2.step cnfProg ⟨some .g5b, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate (a + 1) true) (List.replicate b true) outRev⟩ =
      some ⟨some .g5b, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate a true) (List.replicate (b + 1) true) (true :: outRev)⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkAcc, upd_stkTmp, upd_outRev]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkM (true :: outRev)]
    rw [show a + (b + 1) = a + 1 + b by omega, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma run_g5Rest : ∀ (a b : ℕ) (src stkN stkM outRev : List Bool),
    iter (a + 1) ⟨some .g5Rest, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate b true) (List.replicate a true) outRev⟩ =
    some ⟨some .clauseLoop, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate (a + b + 5) true) [] outRev⟩ := by
  intro a; induction a with
  | zero =>
    intro b src stkN stkM outRev; rw [show 0 + 1 = 1 from rfl, Nat.zero_add]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkTmp, upd_stkAcc]
  | succ a ih =>
    intro b src stkN stkM outRev
    have hst : TM2.step cnfProg ⟨some .g5Rest, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate b true) (List.replicate (a + 1) true) outRev⟩ =
      some ⟨some .g5Rest, initReg,
        mkStk [] [] src stkN [] stkM (List.replicate (b + 1) true) (List.replicate a true) outRev⟩ := by
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkTmp, upd_stkAcc]
    rw [iter_succ _ _ _ hst, ih (b + 1) src stkN stkM outRev]
    rw [show a + (b + 1) + 5 = a + 1 + b + 5 by omega]

private lemma run_g2a_to_g3a (a : ℕ) (src stkN stkM outRev : List Bool) :
    iter (3 * a + 3) ⟨some .g2a, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate a true) [] (true :: outRev)⟩ =
    some ⟨some .litSign, (none, .l3, false),
      mkStk [] [] src stkN [] stkM [] (List.replicate a true)
        ((encUnary (a + 2)).reverse ++ (encUnary (a + 1)).reverse ++ (encUnary (a + 1)).reverse ++ outRev)⟩ := by
  have h1 := run_g2a a 0 src stkN stkM (true :: outRev)
  rw [Nat.add_zero] at h1
  have h2 := run_g2b a 0 src stkN stkM (true :: false :: (List.replicate a true ++ (true :: outRev)))
  rw [Nat.add_zero] at h2
  have h3 := run_g3a a 0 src stkN stkM
    (true :: true :: false :: (List.replicate a true ++
      (true :: false :: (List.replicate a true ++ (true :: outRev)))))
  rw [Nat.add_zero] at h3
  have hall := iter_trans (iter_trans h1 h2) h3
  have hsteps : (a + 1) + (a + 1) + (a + 1) = 3 * a + 3 := by omega
  rw [hsteps] at hall
  have hout : false :: (List.replicate a true ++
      (true :: true :: false :: (List.replicate a true ++
        (true :: false :: (List.replicate a true ++ (true :: outRev)))))) =
      (encUnary (a + 2)).reverse ++ (encUnary (a + 1)).reverse ++ (encUnary (a + 1)).reverse ++ outRev := by
    have hrep1 : ∀ xs : List Bool, List.replicate a true ++ (true :: xs) =
        List.replicate (a + 1) true ++ xs := by
      intro xs; rw [List.replicate_succ' (n := a), List.append_assoc, List.singleton_append]
    have hrep2 : ∀ xs : List Bool, List.replicate a true ++ (true :: true :: xs) =
        List.replicate (a + 2) true ++ xs := by
      intro xs
      have hr : List.replicate (a + 2) true = List.replicate a true ++ [true, true] := by
        rw [← rep_add_true]; rfl
      rw [hr, List.append_assoc]; rfl
    simp only [encUnary_rev, List.cons_append, List.append_assoc]
    rw [hrep2, hrep1, hrep1]
  rw [hout] at hall; exact hall

private lemma run_g4a_to_clauseLoop (a : ℕ) (src stkN stkM outRev : List Bool) :
    iter (5 * a + 5) ⟨some .g4a, initReg,
      mkStk [] [] src stkN [] stkM [] (List.replicate a true) outRev⟩ =
    some ⟨some .clauseLoop, initReg,
      mkStk [] [] src stkN [] stkM (List.replicate (a + 5) true) []
        ((encUnary (a + 4)).reverse ++ (encUnary (a + 4)).reverse ++
         (encUnary (a + 3)).reverse ++ (encUnary a).reverse ++ outRev)⟩ := by
  have h1 := run_g4a a 0 src stkN stkM outRev
  rw [Nat.add_zero] at h1
  have h2 := run_g4b a 0 src stkN stkM (true :: true :: true :: false :: (List.replicate a true ++ outRev))
  rw [Nat.add_zero] at h2
  have h3 := run_g5a a 0 src stkN stkM
    (true :: true :: true :: true :: false :: (List.replicate a true ++
      (true :: true :: true :: false :: (List.replicate a true ++ outRev))))
  rw [Nat.add_zero] at h3
  have h4 := run_g5b a 0 src stkN stkM
    (true :: true :: true :: true :: false :: (List.replicate a true ++
      (true :: true :: true :: true :: false :: (List.replicate a true ++
        (true :: true :: true :: false :: (List.replicate a true ++ outRev))))))
  rw [Nat.add_zero] at h4
  have h5 := run_g5Rest a 0 src stkN stkM
    (false :: (List.replicate a true ++
      (true :: true :: true :: true :: false :: (List.replicate a true ++
        (true :: true :: true :: true :: false :: (List.replicate a true ++
          (true :: true :: true :: false :: (List.replicate a true ++ outRev))))))))
  rw [Nat.add_zero] at h5
  have hall := iter_trans (iter_trans (iter_trans (iter_trans h1 h2) h3) h4) h5
  have hsteps : (a + 1) + (a + 1) + (a + 1) + (a + 1) + (a + 1) = 5 * a + 5 := by omega
  rw [hsteps] at hall
  have hrep3 : ∀ xs : List Bool, List.replicate a true ++ (true :: true :: true :: xs) =
      List.replicate (a + 3) true ++ xs := by
    intro xs
    have hr : List.replicate (a + 3) true = List.replicate a true ++ [true, true, true] := by
      rw [← rep_add_true]; rfl
    rw [hr, List.append_assoc]; rfl
  have hrep4 : ∀ xs : List Bool, List.replicate a true ++ (true :: true :: true :: true :: xs) =
      List.replicate (a + 4) true ++ xs := by
    intro xs
    have hr : List.replicate (a + 4) true = List.replicate a true ++ [true, true, true, true] := by
      rw [← rep_add_true]; rfl
    rw [hr, List.append_assoc]; rfl
  have hout : false :: (List.replicate a true ++
      (true :: true :: true :: true :: false :: (List.replicate a true ++
        (true :: true :: true :: true :: false :: (List.replicate a true ++
          (true :: true :: true :: false :: (List.replicate a true ++ outRev))))))) =
      (encUnary (a + 4)).reverse ++ (encUnary (a + 4)).reverse ++
      (encUnary (a + 3)).reverse ++ (encUnary a).reverse ++ outRev := by
    simp only [encUnary_rev, List.cons_append, List.append_assoc]
    rw [hrep4, hrep4, hrep3]
  rw [hout] at hall; exact hall

private lemma run_oneClause_ok (n a m' : ℕ) (bs rest : List Bool)
    (l1 l2 l3 : Bool × ℕ) (bs1 bs2 : List Bool) (outRev : List Bool)
    (hl1 : lit bs = some (l1, bs1)) (hl2 : lit bs1 = some (l2, bs2)) (hl3 : lit bs2 = some (l3, rest))
    (hv1 : l1.2 < n) (hv2 : l2.2 < n) (hv3 : l3.2 < n) :
    ∃ t ≤ 12 * n + 8 * a + 24,
      iter t ⟨some .clauseLoop, initReg,
        mkStk [] [] bs (List.replicate n true) [] (List.replicate (m' + 1) true)
          (List.replicate a true) [] outRev⟩ =
      some ⟨some .clauseLoop, initReg,
        mkStk [] [] rest (List.replicate n true) [] (List.replicate m' true)
          (List.replicate (a + 5) true) []
          ((encGates [(negWire n l1, negWire n l2), (a + 1, a + 1), (a + 2, negWire n l3),
            (a, a + 3), (a + 4, a + 4)]).reverse ++ outRev)⟩ := by
  have h0 : iter 1 ⟨some .clauseLoop, initReg,
      mkStk [] [] bs (List.replicate n true) [] (List.replicate (m' + 1) true)
        (List.replicate a true) [] outRev⟩ =
    some ⟨some .litSign, (none, .l1, false),
      mkStk [] [] bs (List.replicate n true) [] (List.replicate m' true)
        (List.replicate a true) [] outRev⟩ := by
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkM]
  obtain ⟨t1, ht1, h1⟩ := run_lit_ok n bs bs1 l1 .l1 (List.replicate m' true)
    (List.replicate a true) [] outRev hl1 hv1
  obtain ⟨t2, ht2, h2⟩ := run_lit_ok n bs1 bs2 l2 .l2 (List.replicate m' true)
    (List.replicate a true) [] ((encUnary (negWire n l1)).reverse ++ outRev) hl2 hv2
  have h23 := run_g2a_to_g3a a bs2 (List.replicate n true) (List.replicate m' true)
    ((encUnary (negWire n l2)).reverse ++ ((encUnary (negWire n l1)).reverse ++ outRev))
  obtain ⟨t3, ht3, h3⟩ := run_lit_ok n bs2 rest l3 .l3 (List.replicate m' true)
    [] (List.replicate a true)
    ((encUnary (a + 2)).reverse ++ (encUnary (a + 1)).reverse ++ (encUnary (a + 1)).reverse ++
      ((encUnary (negWire n l2)).reverse ++ ((encUnary (negWire n l1)).reverse ++ outRev)))
    hl3 hv3
  have h45 := run_g4a_to_clauseLoop a rest (List.replicate n true) (List.replicate m' true)
    ((encUnary (negWire n l3)).reverse ++
      ((encUnary (a + 2)).reverse ++ (encUnary (a + 1)).reverse ++ (encUnary (a + 1)).reverse ++
        ((encUnary (negWire n l2)).reverse ++ ((encUnary (negWire n l1)).reverse ++ outRev))))
  have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans h0 h1) h2) h23) h3) h45
  have hout :
      (encUnary (a + 4)).reverse ++ (encUnary (a + 4)).reverse ++ (encUnary (a + 3)).reverse ++
      (encUnary a).reverse ++ ((encUnary (negWire n l3)).reverse ++
        ((encUnary (a + 2)).reverse ++ (encUnary (a + 1)).reverse ++ (encUnary (a + 1)).reverse ++
          ((encUnary (negWire n l2)).reverse ++ ((encUnary (negWire n l1)).reverse ++ outRev)))) =
      (encGates [(negWire n l1, negWire n l2), (a + 1, a + 1), (a + 2, negWire n l3),
        (a, a + 3), (a + 4, a + 4)]).reverse ++ outRev := by
    simp [encGates, List.reverse_append, List.append_assoc]
  rw [hout] at hall
  exact ⟨_, by omega, hall⟩

private lemma clause_out_len_le (n a : ℕ) (l1 l2 l3 : Bool × ℕ)
    (hv1 : l1.2 < n) (hv2 : l2.2 < n) (hv3 : l3.2 < n) :
    (encGates [(negWire n l1, negWire n l2), (a + 1, a + 1), (a + 2, negWire n l3),
      (a, a + 3), (a + 4, a + 4)]).length ≤ 6 * n + 7 * a + 28 := by
  have hnw : ∀ l : Bool × ℕ, l.2 < n → negWire n l ≤ 2 * n := by
    intro l hl; dsimp only [negWire]; split_ifs <;> omega
  have h1 := hnw l1 hv1; have h2 := hnw l2 hv2; have h3 := hnw l3 hv3
  simp [encGates, encUnary]
  omega

private lemma run_clauseLoop_ok : ∀ (m : ℕ) (n a : ℕ) (bs rest : List Bool)
    (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (outRev : List Bool),
    clauses m bs = some (cs, rest) →
    cs.all (validClause n) = true →
    ∃ t ≤ m * (12 * n + 8 * (a + 5 * m) + 24) + 1,
      iter t ⟨some .clauseLoop, initReg,
        mkStk [] [] bs (List.replicate n true) [] (List.replicate m true)
          (List.replicate a true) [] outRev⟩ =
      some ⟨some .emitOutWire, initReg,
        mkStk [] [] rest (List.replicate n true) [] []
          (List.replicate (a + 5 * m) true) []
          ((encGates (clauseGates n cs a)).reverse ++ outRev)⟩ := by
  intro m; induction m with
  | zero =>
    intro n a bs rest cs outRev hcl _
    change some ([], bs) = some (cs, rest) at hcl
    simp only [Option.some.injEq, Prod.mk.injEq] at hcl
    rcases hcl with ⟨rfl, rfl⟩
    refine ⟨1, by omega, ?_⟩
    rw [Nat.mul_zero, Nat.add_zero]
    refine iter_succ 0 _ _ ?_
    simp [TM2.step, cnfProg, TM2.stepAux, mkStk, clauseGates, encGates, upd_stkM]
  | succ m ih =>
    intro n a bs rest cs outRev hcl hval
    change (do let (l1, bs1) ← lit bs; let (l2, bs2) ← lit bs1; let (l3, bs3) ← lit bs2
               let (cs', bs4) ← clauses m bs3; some ((l1, l2, l3) :: cs', bs4)) = some (cs, rest) at hcl
    cases h1 : lit bs with
    | none => simp [h1] at hcl
    | some p1 =>
      rcases p1 with ⟨l1, bs1⟩
      rw [h1] at hcl; simp only [Option.bind_eq_bind, Option.bind_some] at hcl
      cases h2 : lit bs1 with
      | none => simp [h2] at hcl
      | some p2 =>
        rcases p2 with ⟨l2, bs2⟩
        rw [h2] at hcl; simp only [Option.bind_some] at hcl
        cases h3 : lit bs2 with
        | none => simp [h3] at hcl
        | some p3 =>
          rcases p3 with ⟨l3, bs3⟩
          rw [h3] at hcl; simp only [Option.bind_some] at hcl
          cases h4 : clauses m bs3 with
          | none => simp [h4] at hcl
          | some p4 =>
            rcases p4 with ⟨cs', bs4⟩
            rw [h4] at hcl; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcl
            rcases hcl with ⟨rfl, rfl⟩
            simp only [List.all_cons, validClause, Bool.and_eq_true, decide_eq_true_eq] at hval
            rcases hval with ⟨⟨⟨hv1, hv2⟩, hv3⟩, hval'⟩
            obtain ⟨tc, htc, hstep⟩ := run_oneClause_ok n a m bs bs3 l1 l2 l3 bs1 bs2 outRev
              h1 h2 h3 hv1 hv2 hv3
            obtain ⟨tr, htr, hrec⟩ := ih n (a + 5) bs3 bs4 cs'
              ((encGates [(negWire n l1, negWire n l2), (a + 1, a + 1), (a + 2, negWire n l3),
                (a, a + 3), (a + 4, a + 4)]).reverse ++ outRev) h4 hval'
            have hall := iter_trans hstep hrec
            have hidx : a + 5 + 5 * m = a + 5 * (m + 1) := by omega
            have hout : (encGates (clauseGates n cs' (a + 5))).reverse ++
                ((encGates [(negWire n l1, negWire n l2), (a + 1, a + 1), (a + 2, negWire n l3),
                  (a, a + 3), (a + 4, a + 4)]).reverse ++ outRev) =
                (encGates (clauseGates n ((l1, l2, l3) :: cs') a)).reverse ++ outRev := by
              change (encGates (clauseGates n cs' (a + 5))).reverse ++
                ((encGates [(negWire n l1, negWire n l2), (a + 1, a + 1), (a + 2, negWire n l3),
                  (a, a + 3), (a + 4, a + 4)]).reverse ++ outRev) =
                (encGates ((negWire n l1, negWire n l2) :: (a + 1, a + 1) :: (a + 2, negWire n l3) ::
                  (a, a + 3) :: (a + 4, a + 4) :: clauseGates n cs' (a + 5))).reverse ++ outRev
              simp [encGates, List.reverse_append, List.append_assoc]
            rw [hidx, hout] at hall
            have hbd : tc + tr ≤ (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) + 1 := by
              rw [hidx] at htr
              have hmul : (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) =
                  m * (12 * n + 8 * (a + 5 * (m + 1)) + 24) + (12 * n + 8 * (a + 5 * (m + 1)) + 24) := by
                rw [Nat.succ_mul]
              omega
            exact ⟨_, hbd, hall⟩

private lemma run_clauseLoop_fail : ∀ (m : ℕ) (n a : ℕ) (bs outRev : List Bool),
    (clauses m bs = none ∨ ∃ cs rest, clauses m bs = some (cs, rest) ∧ cs.all (validClause n) = false) →
    ∃ t ≤ m * (12 * n + 8 * (a + 5 * m) + 24) + bs.length + 2,
      ∃ src' n1 n2 m' acc' tmp' outRev',
        src'.length ≤ bs.length ∧ n1 + n2 = n ∧ m' ≤ m ∧
        acc'.length + tmp'.length ≤ a + 5 * m ∧
        outRev'.length ≤ outRev.length + m * (6 * n + 7 * (a + 5 * m) + 28) ∧
        iter t ⟨some .clauseLoop, initReg,
          mkStk [] [] bs (List.replicate n true) [] (List.replicate m true)
            (List.replicate a true) [] outRev⟩ =
        some ⟨some .fSrc, initReg,
          mkStk [] [] src' (List.replicate n1 true) (List.replicate n2 true)
            (List.replicate m' true) acc' tmp' outRev'⟩ := by
  intro m; induction m with
  | zero =>
    intro n a bs outRev hfail
    rcases hfail with h | ⟨cs, rest, hcl, hval⟩
    · simp [clauses] at h
    · change some ([], bs) = some (cs, rest) at hcl
      simp only [Option.some.injEq, Prod.mk.injEq] at hcl
      rcases hcl with ⟨rfl, rfl⟩; simp at hval
  | succ m ih =>
    intro n a bs outRev hfail
    have h0 : iter 1 ⟨some .clauseLoop, initReg,
        mkStk [] [] bs (List.replicate n true) [] (List.replicate (m + 1) true)
          (List.replicate a true) [] outRev⟩ =
      some ⟨some .litSign, (none, .l1, false),
        mkStk [] [] bs (List.replicate n true) [] (List.replicate m true)
          (List.replicate a true) [] outRev⟩ := by
      refine iter_succ 0 _ _ ?_
      simp [TM2.step, cnfProg, TM2.stepAux, mkStk, List.replicate_succ, upd_stkM]
    -- Check lit 1
    by_cases hok1 : ∃ l1 bs1, lit bs = some (l1, bs1) ∧ l1.2 < n
    · rcases hok1 with ⟨l1, bs1, hl1, hv1⟩
      have hbs1_le : bs1.length ≤ bs.length := by have := lit_le_len hl1; omega
      obtain ⟨t1, ht1, h1⟩ := run_lit_ok n bs bs1 l1 .l1 (List.replicate m true)
        (List.replicate a true) [] outRev hl1 hv1
      have hlen1 : ((encUnary (negWire n l1)).reverse ++ outRev).length ≤ outRev.length + 2 * n + 1 := by
        have hnw : negWire n l1 ≤ 2 * n := by dsimp only [negWire]; split_ifs <;> omega
        simp [encUnary]; omega
      -- Check lit 2
      by_cases hok2 : ∃ l2 bs2, lit bs1 = some (l2, bs2) ∧ l2.2 < n
      · rcases hok2 with ⟨l2, bs2, hl2, hv2⟩
        have hbs2_le : bs2.length ≤ bs1.length := by have := lit_le_len hl2; omega
        obtain ⟨t2, ht2, h2⟩ := run_lit_ok n bs1 bs2 l2 .l2 (List.replicate m true)
          (List.replicate a true) [] ((encUnary (negWire n l1)).reverse ++ outRev) hl2 hv2
        have h23 := run_g2a_to_g3a a bs2 (List.replicate n true) (List.replicate m true)
          ((encUnary (negWire n l2)).reverse ++ ((encUnary (negWire n l1)).reverse ++ outRev))
        set outMid := (encUnary (a + 2)).reverse ++ (encUnary (a + 1)).reverse ++ (encUnary (a + 1)).reverse ++
          ((encUnary (negWire n l2)).reverse ++ ((encUnary (negWire n l1)).reverse ++ outRev))
        have hlenMid : outMid.length ≤ outRev.length + 4 * n + 3 * a + 9 := by
          have hnw2 : negWire n l2 ≤ 2 * n := by dsimp only [negWire]; split_ifs <;> omega
          have hnw1 : negWire n l1 ≤ 2 * n := by dsimp only [negWire]; split_ifs <;> omega
          simp only [outMid, encUnary, List.length_append, List.length_reverse,
            List.length_replicate, List.length_singleton]
          omega
        -- Check lit 3
        by_cases hok3 : ∃ l3 bs3, lit bs2 = some (l3, bs3) ∧ l3.2 < n
        · rcases hok3 with ⟨l3, bs3, hl3, hv3⟩
          have hbs3_le : bs3.length ≤ bs2.length := by have := lit_le_len hl3; omega
          obtain ⟨tc, htc, hstep⟩ := run_oneClause_ok n a m bs bs3 l1 l2 l3 bs1 bs2 outRev
            hl1 hl2 hl3 hv1 hv2 hv3
          have hfail' : clauses m bs3 = none ∨
              ∃ cs' rest, clauses m bs3 = some (cs', rest) ∧ cs'.all (validClause n) = false := by
            cases h4 : clauses m bs3 with
            | none => exact Or.inl rfl
            | some p4 =>
              rcases p4 with ⟨cs', rest⟩
              have hcl_full : clauses (m + 1) bs = some ((l1, l2, l3) :: cs', rest) := by
                change (do let (a1, r1) ← lit bs; let (a2, r2) ← lit r1; let (a3, r3) ← lit r2
                           let (cs0, r4) ← clauses m r3; some ((a1, a2, a3) :: cs0, r4)) = _
                rw [hl1]; simp only [Option.bind_eq_bind, Option.bind_some]
                rw [hl2]; simp only [Option.bind_some]
                rw [hl3]; simp only [Option.bind_some]
                rw [h4]; rfl
              rcases hfail with h | ⟨cs0, rest0, hcl0, hval0⟩
              · rw [hcl_full] at h; cases h
              · rw [hcl_full, Option.some.injEq, Prod.mk.injEq] at hcl0
                rcases hcl0 with ⟨rfl, rfl⟩
                have hvc : validClause n (l1, l2, l3) = true := by
                  simp [validClause, hv1, hv2, hv3]
                simp only [List.all_cons, hvc, Bool.true_and] at hval0
                exact Or.inr ⟨cs', rest, rfl, hval0⟩
          set clGates := [(negWire n l1, negWire n l2), (a + 1, a + 1), (a + 2, negWire n l3),
            (a, a + 3), (a + 4, a + 4)]
          obtain ⟨tr, htr, src', n1, n2, m', acc', tmp', outRev', hsrc, hn12, hm', hacc, hout', hrec⟩ :=
            ih n (a + 5) bs3 ((encGates clGates).reverse ++ outRev) hfail'
          have hidx : a + 5 + 5 * m = a + 5 * (m + 1) := by omega
          have hclLen := clause_out_len_le n a l1 l2 l3 hv1 hv2 hv3
          change (encGates clGates).length ≤ 6 * n + 7 * a + 28 at hclLen
          have hbdT : tc + tr ≤ (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) + bs.length + 2 := by
            rw [hidx] at htr
            have hmul : (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) =
                m * (12 * n + 8 * (a + 5 * (m + 1)) + 24) + (12 * n + 8 * (a + 5 * (m + 1)) + 24) := by
              rw [Nat.succ_mul]
            omega
          have hbdOut : outRev'.length ≤ outRev.length + (m + 1) * (6 * n + 7 * (a + 5 * (m + 1)) + 28) := by
            rw [hidx] at hout'
            have h1' : ((encGates clGates).reverse ++ outRev).length = (encGates clGates).length + outRev.length := by
              simp
            have hmul : (m + 1) * (6 * n + 7 * (a + 5 * (m + 1)) + 28) =
                m * (6 * n + 7 * (a + 5 * (m + 1)) + 28) + (6 * n + 7 * (a + 5 * (m + 1)) + 28) := by
              rw [Nat.succ_mul]
            omega
          exact ⟨tc + tr, hbdT, src', n1, n2, m', acc', tmp', outRev',
            by omega, hn12, by omega, by omega, hbdOut, iter_trans hstep hrec⟩
        · -- lit 3 failed
          have hfail3 : lit bs2 = none ∨ ∃ l rest, lit bs2 = some (l, rest) ∧ n ≤ l.2 := by
            cases h3 : lit bs2 with
            | none => exact Or.inl rfl
            | some p3 =>
              rcases p3 with ⟨l3, bs3⟩
              refine Or.inr ⟨l3, bs3, rfl, ?_⟩
              by_contra hlt; push Not at hlt; exact hok3 ⟨l3, bs3, h3, hlt⟩
          obtain ⟨t3, ht3, src', n1, n2, hsrc, hn12, h3⟩ :=
            run_lit_fail n bs2 .l3 (List.replicate m true) [] (List.replicate a true) outMid hfail3
          have hall := iter_trans (iter_trans (iter_trans (iter_trans h0 h1) h2) h23) h3
          have hbdT : 1 + t1 + t2 + (3 * a + 3) + t3 ≤
              (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) + bs.length + 2 := by
            have h1' : 12 * n + 8 * (a + 5 * (m + 1)) + 24 ≤
                (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
            omega
          have hbdOut : outMid.length ≤ outRev.length + (m + 1) * (6 * n + 7 * (a + 5 * (m + 1)) + 28) := by
            have h1' : 6 * n + 7 * (a + 5 * (m + 1)) + 28 ≤
                (m + 1) * (6 * n + 7 * (a + 5 * (m + 1)) + 28) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
            omega
          exact ⟨_, hbdT, src', n1, n2, m, [], List.replicate a true, outMid,
            by omega, hn12, by omega, by simp, hbdOut, hall⟩
      · -- lit 2 failed
        have hfail2 : lit bs1 = none ∨ ∃ l rest, lit bs1 = some (l, rest) ∧ n ≤ l.2 := by
          cases h2 : lit bs1 with
          | none => exact Or.inl rfl
          | some p2 =>
            rcases p2 with ⟨l2, bs2⟩
            refine Or.inr ⟨l2, bs2, rfl, ?_⟩
            by_contra hlt; push Not at hlt; exact hok2 ⟨l2, bs2, h2, hlt⟩
        obtain ⟨t2, ht2, src', n1, n2, hsrc, hn12, h2⟩ :=
          run_lit_fail n bs1 .l2 (List.replicate m true) (List.replicate a true) []
            ((encUnary (negWire n l1)).reverse ++ outRev) hfail2
        have hall := iter_trans (iter_trans h0 h1) h2
        have hbdT : 1 + t1 + t2 ≤
            (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) + bs.length + 2 := by
          have h1' : 12 * n + 8 * (a + 5 * (m + 1)) + 24 ≤
              (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
          omega
        have hbdOut : ((encUnary (negWire n l1)).reverse ++ outRev).length ≤
            outRev.length + (m + 1) * (6 * n + 7 * (a + 5 * (m + 1)) + 28) := by
          have h1' : 6 * n + 7 * (a + 5 * (m + 1)) + 28 ≤
              (m + 1) * (6 * n + 7 * (a + 5 * (m + 1)) + 28) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
          omega
        exact ⟨_, hbdT, src', n1, n2, m, List.replicate a true, [],
          (encUnary (negWire n l1)).reverse ++ outRev,
          by omega, hn12, by omega, by simp, hbdOut, hall⟩
    · -- lit 1 failed
      have hfail1 : lit bs = none ∨ ∃ l rest, lit bs = some (l, rest) ∧ n ≤ l.2 := by
        cases h1 : lit bs with
        | none => exact Or.inl rfl
        | some p1 =>
          rcases p1 with ⟨l1, bs1⟩
          refine Or.inr ⟨l1, bs1, rfl, ?_⟩
          by_contra hlt; push Not at hlt; exact hok1 ⟨l1, bs1, h1, hlt⟩
      obtain ⟨t1, ht1, src', n1, n2, hsrc, hn12, h1⟩ :=
        run_lit_fail n bs .l1 (List.replicate m true) (List.replicate a true) [] outRev hfail1
      have hall := iter_trans h0 h1
      have hbdT : 1 + t1 ≤
          (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) + bs.length + 2 := by
        have h1' : 12 * n + 8 * (a + 5 * (m + 1)) + 24 ≤
            (m + 1) * (12 * n + 8 * (a + 5 * (m + 1)) + 24) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
        omega
      exact ⟨_, hbdT, src', n1, n2, m, List.replicate a true, [], outRev,
        by omega, hn12, by omega, by simp, by omega, hall⟩

/- ### Full execution and quadratic polynomial time bound -/

private noncomputable def cnfTimePoly : Polynomial ℕ :=
  Polynomial.C 200 * Polynomial.X ^ 2 + Polynomial.C 200 * Polynomial.X + Polynomial.C 100

private lemma eval_cnfTimePoly (N : ℕ) :
    cnfTimePoly.eval (3 * N) = 1800 * N ^ 2 + 600 * N + 100 := by
  simp only [cnfTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma notGates_enc_len_le (n : ℕ) :
    (encGates (notGates n ++ [(0, n)])).length ≤ 2 * n ^ 2 + 3 * n + 2 := by
  have haux : ∀ k : ℕ, (encGates ((List.range k).map (fun i => (i, i)))).length ≤ 2 * k ^ 2 + 2 * k := by
    intro k; induction k with
    | zero => simp [encGates]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, encGates_append, List.length_append]
      have h1 : (encGates [(k, k)]).length = 2 * k + 2 := by
        simp [encGates, encUnary]; omega
      rw [h1]
      have hsq : 2 * (k + 1) ^ 2 + 2 * (k + 1) = 2 * k ^ 2 + 6 * k + 4 := by ring
      omega
  rw [encGates_append, List.length_append]
  have h1 := haux n
  have h2 : (encGates [(0, n)]).length = n + 2 := by
    simp [encGates, encUnary]
  dsimp only [notGates]
  omega

private lemma clauseGates_enc_len_le : ∀ (cs : List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) (n a : ℕ),
    cs.all (validClause n) = true →
    (encGates (clauseGates n cs a)).length ≤ cs.length * (6 * n + 7 * (a + 5 * cs.length) + 28) := by
  intro cs; induction cs with
  | nil => intro n a _; simp [clauseGates, encGates]
  | cons c cs ih =>
    intro n a hval
    simp only [List.all_cons, validClause, Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨⟨⟨hv1, hv2⟩, hv3⟩, hval'⟩
    have hsplit : encGates (clauseGates n (c :: cs) a) =
        encGates [(negWire n c.1, negWire n c.2.1), (a + 1, a + 1), (a + 2, negWire n c.2.2),
          (a, a + 3), (a + 4, a + 4)] ++ encGates (clauseGates n cs (a + 5)) := by
      change encGates ((negWire n c.1, negWire n c.2.1) :: (a + 1, a + 1) :: (a + 2, negWire n c.2.2) ::
        (a, a + 3) :: (a + 4, a + 4) :: clauseGates n cs (a + 5)) = _
      simp [encGates, List.append_assoc]
    rw [hsplit, List.length_append]
    have h1 := clause_out_len_le n a c.1 c.2.1 c.2.2 hv1 hv2 hv3
    have h2 := ih n (a + 5) hval'
    have hidx : a + 5 + 5 * cs.length = a + 5 * (cs.length + 1) := by omega
    rw [hidx] at h2
    simp only [List.length_cons]
    have hmul : (cs.length + 1) * (6 * n + 7 * (a + 5 * (cs.length + 1)) + 28) =
        cs.length * (6 * n + 7 * (a + 5 * (cs.length + 1)) + 28) +
        (6 * n + 7 * (a + 5 * (cs.length + 1)) + 28) := by rw [Nat.succ_mul]
    omega

private lemma cnf_exists_steps (x : List Bool) :
    ∃ t ≤ cnfTimePoly.eval (bitEncode x).length,
      iter t (initList cnfTM (List.map (Equiv.refl Bool).invFun (bitEncode x))) =
      some (haltList cnfTM (List.map (Equiv.refl Bool).invFun (bitEncode (cnfToCircuit x)))) := by
  set N := x.length
  have hlen_be : (bitEncode x).length = 3 * N := bitEncode_len x
  have hpoly : cnfTimePoly.eval (bitEncode x).length = 1800 * N ^ 2 + 600 * N + 100 := by
    rw [hlen_be, eval_cnfTimePoly]
  have hInit : initList cnfTM (List.map (Equiv.refl Bool).invFun (bitEncode x)) =
      ⟨some .decIn, initReg, mkStk (bitEncode x) [] [] [] [] [] [] [] []⟩ := by
    dsimp only [initList, cnfTM]; congr 1; funext k; cases k <;> simp [mkStk]
  have hHaltEq : List.map (Equiv.refl Bool).invFun (bitEncode (cnfToCircuit x)) =
      bitEncode (cnfToCircuit x) := by simp
  rw [hInit, hHaltEq]
  have hdec := run_decIn x []
  simp only [List.append_nil] at hdec
  have hrev := run_revIn x.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hrev
  have hphase0 := iter_trans hdec hrev
  -- Case split on `unary x`
  cases hun1 : unary x with
  | none =>
    have hcnf : cnfToCircuit x = [] := by
      dsimp only [cnfToCircuit]; rw [hun1]; rfl
    rw [hcnf, bitEncode_nil]
    have hrn := run_readN_none x 0 hun1
    rw [Nat.zero_add] at hrn
    obtain ⟨tf, htf, hf⟩ := run_failDrain [] (List.replicate x.length true) [] [] [] [] []
    simp only [List.length_nil, List.length_replicate] at htf
    exact ⟨_, by rw [hpoly]; nlinarith, iter_trans (iter_trans hphase0 hrn) hf⟩
  | some p1 =>
    rcases p1 with ⟨n, bs1⟩
    have hn_le : n + 1 + bs1.length = N := unary_le_len hun1
    by_cases hn0 : n = 0
    · subst hn0
      have hx_cons : x = false :: bs1 := by
        cases x with
        | nil => simp [unary_nil] at hun1
        | cons b r =>
          cases b with
          | false =>
            simp only [unary_cons_false, Option.some.injEq, Prod.mk.injEq] at hun1
            rw [hun1.2]
          | true =>
            simp only [unary_cons_true, Option.map_eq_some_iff] at hun1
            rcases hun1 with ⟨⟨k', _⟩, _, hpair⟩
            simp only [Prod.mk.injEq] at hpair; omega
      have hcnf : cnfToCircuit x = [] := by
        dsimp only [cnfToCircuit]; rw [hun1]; simp only [Option.bind_eq_bind, Option.bind_some]
        cases unary bs1 with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨m, bs2⟩; simp only [Option.bind_some]
          cases clauses m bs2 with
          | none => rfl
          | some p3 => simp
      rw [hcnf, bitEncode_nil]
      have hrn : iter 1 ⟨some .readN, initReg, mkStk [] [] x [] [] [] [] [] []⟩ =
          some ⟨some .fSrc, initReg, mkStk [] [] bs1 [] [] [] [] [] []⟩ := by
        rw [hx_cons]; exact run_readN_zero bs1
      obtain ⟨tf, htf, hf⟩ := run_failDrain bs1 [] [] [] [] [] []
      simp only [List.length_nil] at htf
      exact ⟨_, by rw [hpoly]; nlinarith, iter_trans (iter_trans hphase0 hrn) hf⟩
    · have hrn := run_readN_ok x bs1 0 n hun1 (by omega)
      rw [Nat.zero_add] at hrn
      have hphase1a := iter_trans hphase0 hrn
      -- Case split on `unary bs1`
      cases hun2 : unary bs1 with
      | none =>
        have hcnf : cnfToCircuit x = [] := by
          dsimp only [cnfToCircuit]; rw [hun1]; simp only [Option.bind_eq_bind, Option.bind_some]
          rw [hun2]; rfl
        rw [hcnf, bitEncode_nil]
        have hrm := run_readM_none bs1 n 0 hun2
        rw [Nat.zero_add] at hrm
        obtain ⟨tf, htf, hf⟩ := run_failDrain [] (List.replicate n true) [] (List.replicate bs1.length true) [] [] []
        simp only [List.length_nil, List.length_replicate] at htf
        exact ⟨_, by rw [hpoly]; nlinarith, iter_trans (iter_trans hphase1a hrm) hf⟩
      | some p2 =>
        rcases p2 with ⟨m, bs2⟩
        have hm_le : m + 1 + bs2.length = bs1.length := unary_le_len hun2
        have hrm := run_readM_ok bs1 bs2 n 0 m hun2
        rw [Nat.zero_add] at hrm
        have hhdr := run_header n m bs2
        obtain ⟨tnt, htnt, hnt⟩ := run_notAndTrue n bs2 (List.replicate m true)
          ((encUnary n ++ encUnary (n + 1 + 5 * m)).reverse)
        have hpre := iter_trans (iter_trans (iter_trans hphase1a hrm) hhdr) hnt
        set preOut := (encGates (notGates n ++ [(0, n)])).reverse ++
          (encUnary n ++ encUnary (n + 1 + 5 * m)).reverse
        have hpreOut_len : preOut.length ≤ 2 * N ^ 2 + 10 * N + 5 := by
          have hntLen := notGates_enc_len_le n
          simp only [preOut, encUnary, List.length_append, List.length_reverse,
            List.length_replicate, List.length_singleton]
          have hsq : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        -- Case split on `clauses m bs2` and validity
        by_cases hvalid : ∃ cs rest, clauses m bs2 = some (cs, rest) ∧ cs.all (validClause n) = true
        · rcases hvalid with ⟨cs, rest, hcl, hval⟩
          have hcl_len := clauses_len hcl
          have hcnf : cnfToCircuit x =
              encUnary n ++ encUnary (n + 1 + 5 * m) ++
              encGates (notGates n ++ [(0, n)] ++ clauseGates n cs (2 * n)) ++
              encUnary (2 * n + 5 * m) := by
            dsimp only [cnfToCircuit]
            rw [hun1]; simp only [Option.bind_eq_bind, Option.bind_some]
            rw [hun2]; simp only [Option.bind_some]
            rw [hcl]; simp only [Option.bind_some, hn0, ite_false, hval, ite_true]
            have hglen : (notGates n ++ [(0, n)] ++ clauseGates n cs (2 * n)).length = n + 1 + 5 * m := by
              simp [notGates, clauseGates_len, hcl_len.1]; omega
            rw [hglen, hcl_len.1]
          obtain ⟨tcl, htcl, hloop⟩ := run_clauseLoop_ok m n (2 * n) bs2 rest cs preOut hcl hval
          have hemOut := run_emitOutWire (2 * n + 5 * m) rest (List.replicate n true)
            ((encGates (clauseGates n cs (2 * n))).reverse ++ preOut)
          have hdk := run_drainOk rest (List.replicate n true)
            ((encUnary (2 * n + 5 * m)).reverse ++
              ((encGates (clauseGates n cs (2 * n))).reverse ++ preOut))
          have hdkN := run_drainOkN (List.replicate n true)
            ((encUnary (2 * n + 5 * m)).reverse ++
              ((encGates (clauseGates n cs (2 * n))).reverse ++ preOut))
          have hrevAll : (encUnary (2 * n + 5 * m)).reverse ++
              ((encGates (clauseGates n cs (2 * n))).reverse ++ preOut) =
              (cnfToCircuit x).reverse := by
            rw [hcnf]; simp only [preOut, encGates_append, List.reverse_append, List.append_assoc]
          have henc := run_encOut (cnfToCircuit x).reverse []
          simp only [List.reverse_reverse, List.append_nil, bitEncode_nil, List.length_reverse] at henc
          rw [← hrevAll] at henc
          have hall := iter_trans (iter_trans (iter_trans (iter_trans (iter_trans hpre hloop) hemOut) hdk) hdkN) henc
          have houtLen : (cnfToCircuit x).length ≤ 56 * N ^ 2 + 54 * N + 8 := by
            have h1 := notGates_enc_len_le n
            simp only [encGates_append, List.length_append] at h1
            have h2 := clauseGates_enc_len_le cs n (2 * n) hval
            rw [hcl_len.1] at h2
            rw [hcnf]
            simp only [encGates_append, encUnary, List.length_append, List.length_replicate,
              List.length_singleton]
            nlinarith
          have hsteps : ((N + 1) + (N + 1)) + (n + 1) + (m + 1) + (2 * n + 2 * m + 4) + tnt +
              tcl + (2 * n + 5 * m + 1) + (rest.length + 1) + ((List.replicate n true).length + 1) +
              ((cnfToCircuit x).length + 1) ≤ cnfTimePoly.eval (bitEncode x).length := by
            rw [hpoly, List.length_replicate]
            nlinarith
          exact ⟨_, hsteps, hall⟩
        · -- Failure in `clauses m bs2` or out-of-range literal
          have hfailCl : clauses m bs2 = none ∨
              ∃ cs rest, clauses m bs2 = some (cs, rest) ∧ cs.all (validClause n) = false := by
            cases hcl : clauses m bs2 with
            | none => exact Or.inl rfl
            | some p3 =>
              rcases p3 with ⟨cs, rest⟩
              refine Or.inr ⟨cs, rest, rfl, ?_⟩
              cases hv : cs.all (validClause n) with
              | false => rfl
              | true => exfalso; exact hvalid ⟨cs, rest, hcl, hv⟩
          have hcnf : cnfToCircuit x = [] := by
            dsimp only [cnfToCircuit]
            rw [hun1]; simp only [Option.bind_eq_bind, Option.bind_some]
            rw [hun2]; simp only [Option.bind_some]
            rcases hfailCl with hcl | ⟨cs, rest, hcl, hval⟩
            · rw [hcl]; rfl
            · rw [hcl]; simp [hn0, hval]
          rw [hcnf, bitEncode_nil]
          obtain ⟨tcl, htcl, src', n1, n2, m', acc', tmp', outRev',
              hsrc, hn12, hm', hacc, hout', hloop⟩ :=
            run_clauseLoop_fail m n (2 * n) bs2 preOut hfailCl
          obtain ⟨tf, htf, hf⟩ := run_failDrain src' (List.replicate n1 true) (List.replicate n2 true)
            (List.replicate m' true) acc' tmp' outRev'
          simp only [List.length_replicate] at htf
          have hall := iter_trans (iter_trans hpre hloop) hf
          have hsteps : ((N + 1) + (N + 1)) + (n + 1) + (m + 1) + (2 * n + 2 * m + 4) + tnt +
              tcl + tf ≤ cnfTimePoly.eval (bitEncode x).length := by
            rw [hpoly]
            nlinarith
          exact ⟨_, hsteps, hall⟩

private noncomputable def cnfComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      cnfToCircuit where
  tm := cnfTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := cnfTimePoly
  outputsFun x :=
    { steps := (cnf_exists_steps x).choose
      evals_in_steps := (cnf_exists_steps x).choose_spec.2
      steps_le_m := (cnf_exists_steps x).choose_spec.1 }

end OMA.PneNPR18H4R2H2R1H3R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R18_H4_R2_H2_R1_H3_R1.H1 :=
  ⟨OMA.PneNPR18H4R2H2R1H3R1H1.cnfComputable⟩
