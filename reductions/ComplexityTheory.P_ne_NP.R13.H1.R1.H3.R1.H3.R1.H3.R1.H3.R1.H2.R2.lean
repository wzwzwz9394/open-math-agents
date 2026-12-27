import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @aasper03

/-
Specialize separation from the complement class to a quantified Boolean
formula language. The input declares a common witness width in a unary header.
A wrong-length witness loses at the quantifier that chose it. The terminal
predicate, after accounting for the recurrence's complements, is a CNF at
odd depth and the negation of a CNF at even depth.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2

open BitstringEncoding ComplexityTheory

/-- Look up `assign.getD varBits.length false` by popping `varBits` and `assign` in lockstep. -/
private def lookupUnary (vars assign : List Bool) : Bool :=
  List.rec (motive := fun _ => List Bool → Bool)
    (fun bs => bs.headD false)
    (fun _ _ prev bs => match bs with
      | [] => false
      | _ :: rest => prev rest)
    vars assign

/-- Fold through at most `fuel` self-delimiting blocks. -/
private def foldBlocksAcc (combine : Bool → Bool → Bool) (onMalformed : Bool)
    (pred : List Bool → Bool) (assign : List Bool) (acc : Bool) (fuel : ℕ)
    (bs : List Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool → List Bool → Bool)
    (fun acc bs => match bs with | [] => acc | _ :: _ => onMalformed)
    (fun _ prev acc bs => match bs with
      | [] => acc
      | _ :: _ =>
        match undelimit bs with
        | none => onMalformed
        | some (blk, rest) => prev (combine acc (pred (delimit blk ++ assign))) rest)
    fuel acc bs

private def evalLitRaw (assign l : List Bool) : Bool :=
  match undelimit l with
  | some (varBits, [isPos]) =>
    let val := lookupUnary varBits assign
    if isPos then val else !val
  | _ => false

private def evalLitPair (v : List Bool) : Bool :=
  match undelimit v with
  | none => false
  | some (l, assign) => evalLitRaw assign l

private def evalClauseAcc (assign c : List Bool) : Bool :=
  foldBlocksAcc Bool.or false evalLitPair assign false c.length c

private def evalClausePair (v : List Bool) : Bool :=
  match undelimit v with
  | none => false
  | some (c, assign) => evalClauseAcc assign c

private def evalCNF_unary (assign enc : List Bool) : Bool :=
  foldBlocksAcc Bool.and false evalClausePair assign true enc.length enc

/-- Ordinary alternation over exact-width witness blocks. -/
private def alternating : Bool → List ℕ → (List (List Bool) → Prop) → Prop
  | _, [], P => P []
  | true, width :: widths, P =>
    ∃ w : List Bool, w.length = width ∧
      alternating false widths (fun ws => P (w :: ws))
  | false, width :: widths, P =>
    ∀ w : List Bool, w.length = width →
      alternating true widths (fun ws => P (w :: ws))

/-- One complement is introduced per quantifier in the recurrence used by the hierarchy. -/
private def signedMatrix (depth : ℕ) (b : Bool) : Bool :=
  Nat.rec b (fun _ previous => !previous) depth

/-- Truth under exact-width existential-complement steps. -/
private def exactTruth : List ℕ → (List (List Bool) → Bool) → Prop
  | [], matrix => matrix [] = true
  | width :: widths, matrix =>
    ∃ w : List Bool, w.length = width ∧
      ¬ exactTruth widths (fun ws => matrix (w :: ws))

/-- The hierarchy recurrence feeds raw words to the matrix through a packed input. -/
private def rawTruth (base : List Bool → Bool) : ℕ → List Bool → Prop
  | 0, z => base z = true
  | n + 1, z =>
    ∃ w : List Bool, w.length ≤ z.length ∧ ¬ rawTruth base n (delimit z ++ w)

theorem alternating_dual (existential : Bool) (widths : List ℕ)
    (P : List (List Bool) → Prop) :
    (¬ alternating existential widths P) ↔
      alternating (!existential) widths (fun ws => ¬ P ws) := by
  classical
  induction widths generalizing existential P with
  | nil => rfl
  | cons width widths ih =>
    cases existential <;> simp only [alternating, Bool.not_false, Bool.not_true,
      not_forall, exists_prop, not_exists, not_and, ih]

theorem exactTruth_iff_alternating (widths : List ℕ) (matrix : List (List Bool) → Bool) :
    exactTruth widths matrix ↔
      alternating true widths (fun ws => signedMatrix widths.length (matrix ws) = true) := by
  induction widths generalizing matrix with
  | nil => rfl
  | cons width widths ih =>
    have step (w : List Bool) :
        (¬ exactTruth widths (fun ws => matrix (w :: ws))) ↔
          alternating false widths
            (fun ws => signedMatrix (widths.length + 1) (matrix (w :: ws)) = true) := by
      rw [ih, alternating_dual]
      simp only [Bool.not_true]
      have matrix_eq : (fun ws : List (List Bool) =>
          ¬ signedMatrix widths.length (matrix (w :: ws)) = true) =
          (fun ws : List (List Bool) =>
            signedMatrix (widths.length + 1) (matrix (w :: ws)) = true) := by
        funext ws
        change (¬ signedMatrix widths.length (matrix (w :: ws)) = true) =
          ((!signedMatrix widths.length (matrix (w :: ws))) = true)
        cases signedMatrix widths.length (matrix (w :: ws)) <;> simp
      rw [matrix_eq]
    simp only [exactTruth, alternating, List.length_cons, step]

private def decode (n : ℕ) (z : List Bool) : Option (List Bool × List (List Bool)) :=
  Nat.rec (motive := fun _ => List Bool → Option (List Bool × List (List Bool)))
    (fun input => some (input, []))
    (fun _ prev input => (undelimit input).bind fun (prior, w) =>
      (prev prior).map fun (x, ws) => (x, w :: ws))
    n z

private theorem decode_succ (n : ℕ) (z : List Bool) :
    decode (n + 1) z = (undelimit z).bind (fun (prior, w) =>
      (decode n prior).map fun (x, ws) => (x, w :: ws)) :=
  rfl

private theorem decode_push (n : ℕ) (z w : List Bool) :
    decode (n + 1) (delimit z ++ w) =
      (decode n z).map fun (x, ws) => (x, w :: ws) := by
  simp [decode_succ]

/-- Each malformed witness loses at the quantifier that produced it. The
earliest malformed block determines the terminal value. -/
private def guardMatrix (width : ℕ) (matrix : List (List Bool) → Bool)
    (ws : List (List Bool)) : Bool :=
  List.rec (motive := fun _ => (List (List Bool) → Bool) → Bool)
    (fun evaluate => evaluate [])
    (fun w tail prev evaluate =>
      if w.length = width then prev (fun future => evaluate (w :: future))
      else signedMatrix tail.length true)
    ws matrix

private theorem guardMatrix_cons (width : ℕ) (matrix : List (List Bool) → Bool)
    (w : List Bool) (ws : List (List Bool)) :
    guardMatrix width matrix (w :: ws) =
      if w.length = width then guardMatrix width (fun future => matrix (w :: future)) ws
      else signedMatrix ws.length true :=
  rfl

private theorem signedMatrix_involutive (n : ℕ) (b : Bool) :
    signedMatrix n (signedMatrix n b) = b := by
  have comm (k : ℕ) (bit : Bool) :
      signedMatrix k (!bit) = !(signedMatrix k bit) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg Bool.not ih
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool.not (signedMatrix n (Bool.not (signedMatrix n b))) = b
    rw [comm, ih, Bool.not_not]

private def historyTruth (base : List (List Bool) → Bool) :
    ℕ → List Bool → List (List Bool) → Prop
  | 0, _, history => base history = true
  | n + 1, z, history =>
    ∃ w : List Bool, w.length ≤ z.length ∧
      ¬ historyTruth base n (delimit z ++ w) (history ++ [w])

private theorem historyTruth_prepend (n : ℕ) (z : List Bool)
    (base : List (List Bool) → Bool) (past future : List (List Bool)) :
    historyTruth base n z (past ++ future) ↔
      historyTruth (fun ws => base (past ++ ws)) n z future := by
  induction n generalizing z future with
  | zero => rfl
  | succ n ih => simp only [historyTruth, List.append_assoc, ih]

private theorem historyTruth_const (n : ℕ) (z : List Bool) (past : List (List Bool))
    (base : List (List Bool) → Bool) (b : Bool)
    (h : ∀ ws : List (List Bool), ws.length = n → base (past ++ ws) = b) :
    historyTruth base n z past ↔ signedMatrix n b = true := by
  induction n generalizing z past with
  | zero => simpa [historyTruth, signedMatrix] using congrArg (· = true) (h [] rfl)
  | succ n ih =>
    have child (w : List Bool) :
        historyTruth base n (delimit z ++ w) (past ++ [w]) ↔ signedMatrix n b = true := by
      apply ih
      intro ws hs
      simpa only [List.append_assoc, List.singleton_append] using h (w :: ws) (by simp [hs])
    simp only [historyTruth, child]
    change (∃ w : List Bool, w.length ≤ z.length ∧ ¬ signedMatrix n b = true) ↔
      Bool.not (signedMatrix n b) = true
    cases hb : signedMatrix n b with
    | false => simpa [hb] using (show ∃ w : List Bool, w.length ≤ z.length from ⟨[], by simp⟩)
    | true => simp

private theorem historyTruth_guard (n width : ℕ) (z : List Bool)
    (matrix : List (List Bool) → Bool) (hwidth : width ≤ z.length) :
    historyTruth (guardMatrix width matrix) n z [] ↔
      exactTruth (List.replicate n width) matrix := by
  induction n generalizing z matrix with
  | zero => rfl
  | succ n ih =>
    have child (w : List Bool) (hw : w.length = width) :
        historyTruth (guardMatrix width matrix) n (delimit z ++ w) [w] ↔
          exactTruth (List.replicate n width) (fun ws => matrix (w :: ws)) := by
      have shift := historyTruth_prepend n (delimit z ++ w) (guardMatrix width matrix) [w] []
      simp only [List.append_nil, List.singleton_append, guardMatrix_cons, if_pos hw] at shift
      exact shift.trans (ih (delimit z ++ w) (fun ws => matrix (w :: ws)) (by
        simp only [List.length_append, length_delimit]
        omega))
    have bad (w : List Bool) (hw : w.length ≠ width) :
        historyTruth (guardMatrix width matrix) n (delimit z ++ w) [w] := by
      apply (historyTruth_const n (delimit z ++ w) [w] _ (signedMatrix n true) ?_).2
      · rw [signedMatrix_involutive]
      · intro ws hs
        simp [guardMatrix_cons, hw, hs]
    change (∃ w : List Bool, w.length ≤ z.length ∧
      ¬ historyTruth (guardMatrix width matrix) n (delimit z ++ w) [w]) ↔
      ∃ w : List Bool, w.length = width ∧
        ¬ exactTruth (List.replicate n width) (fun ws => matrix (w :: ws))
    constructor
    · rintro ⟨w, _, hn⟩
      have hw : w.length = width := by
        by_contra he
        exact hn (bad w he)
      exact ⟨w, hw, fun ht => hn ((child w hw).2 ht)⟩
    · rintro ⟨w, hw, hn⟩
      exact ⟨w, hw.le.trans hwidth, fun ht => hn ((child w hw).1 ht)⟩

private def firstPart (z : List Bool) : List Bool :=
  match undelimit z with | none => [] | some (prior, _) => prior

private def secondPart (z : List Bool) : List Bool :=
  match undelimit z with | none => [] | some (_, w) => w

/-- A self-delimiting unary header supplies the common width, followed by the CNF. -/
private def uniformCNF (depth : ℕ) (z : List Bool) : Bool :=
  match decode depth z with
  | none => false
  | some (x, ws) => guardMatrix (firstPart x).length
      (fun blocks => !evalCNF_unary blocks.flatten (secondPart x)) ws.reverse

private theorem uniformCNF_history (n k : ℕ) (z x : List Bool) (past : List (List Bool))
    (h : decode k z = some (x, past)) :
    rawTruth (uniformCNF (n + k)) n z ↔
      historyTruth (guardMatrix (firstPart x).length
        (fun blocks => !evalCNF_unary blocks.flatten (secondPart x))) n z past.reverse := by
  induction n generalizing k z past with
  | zero => simp [rawTruth, historyTruth, uniformCNF, h]
  | succ n ih =>
    have child (w : List Bool) :
        rawTruth (uniformCNF (n + 1 + k)) n (delimit z ++ w) ↔
          historyTruth (guardMatrix (firstPart x).length
            (fun blocks => !evalCNF_unary blocks.flatten (secondPart x)))
            n (delimit z ++ w) (past.reverse ++ [w]) := by
      rw [show n + 1 + k = n + (k + 1) by omega]
      simpa only [List.reverse_cons] using
        ih (k + 1) (delimit z ++ w) (w :: past) (by simp [decode_push, h])
    simp only [rawTruth, historyTruth, child]

/-- The uniform packed language agrees with ordinary quantified CNF after the
polarity adjustment induced by the hierarchy recurrence. -/
theorem uniformCNF_iff_alternating (n : ℕ) (x : List Bool) :
    rawTruth (uniformCNF n) n x ↔
      alternating true (List.replicate n (firstPart x).length) (fun ws =>
        signedMatrix n (!evalCNF_unary ws.flatten (secondPart x)) = true) := by
  have h := uniformCNF_history n 0 x x [] rfl
  simp only [Nat.add_zero, List.reverse_nil] at h
  have hwidth : (firstPart x).length ≤ x.length := by
    cases hx : undelimit x with
    | none => simp [firstPart, hx]
    | some pair =>
      obtain ⟨header, body⟩ := pair
      -- A parsed header is shorter than its self-delimiting input.
      have aux {u v w : List Bool} (hu : undelimit u = some (v, w)) :
          v.length ≤ u.length := by
        induction u using List.twoStepInduction generalizing v w with
        | nil => simp [undelimit] at hu
        | singleton bit =>
          cases bit <;> simp [undelimit] at hu
          simp [← hu.1]
        | cons_cons bit b rest ih _ =>
          cases bit with
          | false =>
            simp [undelimit] at hu
            rw [hu.1]
            simp
          | true =>
            cases hr : undelimit rest with
            | none => simp [undelimit, hr] at hu
            | some pair =>
              obtain ⟨payload, suffix⟩ := pair
              simp [undelimit, hr] at hu
              obtain ⟨rfl, rfl⟩ := hu
              have hp := ih hr
              simp only [List.length_cons]
              omega
      simpa [firstPart, hx] using aux hx
  refine h.trans ((historyTruth_guard n (firstPart x).length x _ hwidth).trans ?_)
  have hp := exactTruth_iff_alternating (List.replicate n (firstPart x).length)
    (fun ws => !evalCNF_unary ws.flatten (secondPart x))
  simpa only [List.length_replicate] using hp

/-- The hierarchy convention used by the R13 reductions. -/
private def inSigma : ℕ → DecisionProblem → Prop :=
  Nat.rec (fun L => L ∈ P)
    (fun _ prev L =>
      ∃ (p : Polynomial ℕ) (V : DecisionProblem), prev V ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (delimit x ++ w) = false)

private noncomputable def truthLanguage (base : DecisionProblem) (k : ℕ) : DecisionProblem :=
  fun x => open Classical in decide (rawTruth base k x)

private theorem rawTruth_inSigma (base : DecisionProblem) (hBase : IsPolyTime base) (k : ℕ) :
    inSigma k (truthLanguage base k) := by
  classical
  induction k with
  | zero =>
    have h : truthLanguage base 0 = base := by
      funext x
      cases hb : base x <;> simp [truthLanguage, rawTruth, hb]
    rw [h]
    exact hBase
  | succ k ih =>
    refine ⟨Polynomial.X, truthLanguage base k, ih, fun x => ?_⟩
    simp only [truthLanguage, Polynomial.eval_X, decide_eq_false_iff_not]
    exact decide_eq_true_iff

/-- The guarded matrix has a uniform polynomial-time evaluator at each depth. -/
def H1 : Prop :=
  ∀ k : ℕ, IsPolyTime (uniformCNF k)

/-- At some depth the complement of the quantified language lies outside that level. -/
def H2 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ¬ inSigma k (fun x => !truthLanguage (uniformCNF k) k x)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  rintro hEval ⟨k, hk, hSep⟩
  exact ⟨k, truthLanguage (uniformCNF k) k, hk,
    rawTruth_inSigma _ (hEval k) k, hSep⟩

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2
