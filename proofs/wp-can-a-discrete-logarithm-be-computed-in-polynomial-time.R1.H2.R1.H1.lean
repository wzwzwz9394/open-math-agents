import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1_H2_R1
import Mathlib

namespace DLogPolyWrapper

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time
open Turing StateTransition

-- Part 1: Pure bit-level functions and arithmetic specifications

def parseSeg : List Bool → Option (List Bool × List Bool)
  | true :: b :: rest => (parseSeg rest).map fun p => (b :: p.1, p.2)
  | false :: false :: rest => some ([], rest)
  | _ => none

def parseTriple (w : List Bool) : Option (List Bool × List Bool × List Bool) :=
  match parseSeg w with
  | none => none
  | some (pb, r1) => match parseSeg r1 with
    | none => none
    | some (gb, r2) => match parseSeg r2 with
      | none => none
      | some (hb, r3) => if r3.isEmpty then some (pb, gb, hb) else none

def predBits : List Bool → List Bool
  | [] | [true] => []
  | true :: b :: bs => false :: b :: bs
  | false :: bs => true :: predBits bs

def wrapFn (f : List Bool → List Bool) (w : List Bool) : List Bool :=
  match parseTriple w with
  | none => []
  | some (pb, gb, hb) =>
    if hb = [true] then [] else if hb = gb then [true]
    else if hb = predBits pb then (predBits pb).tail else f w

private lemma ofBits_bits : ∀ k : ℕ, ofBits (Nat.bits k) = k := by
  intro k
  induction k using Nat.binaryRec with
  | zero => simp [ofBits]
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp [ofBits]
    · have hbits : Nat.bits (Nat.bit b m) = b :: Nat.bits m :=
        Nat.bits_append_bit m b (fun hm => by cases b <;> simp_all)
      rw [hbits]; simp only [ofBits, List.foldr_cons]
      change 2 * ofBits (Nat.bits m) + b.toNat = Nat.bit b m
      rw [ih]; cases b <;> simp [Nat.bit]

private lemma bits_injective {a b : ℕ} (h : Nat.bits a = Nat.bits b) : a = b := by
  rw [← ofBits_bits a, ← ofBits_bits b, h]

private lemma predBits_bits : ∀ p : ℕ, predBits (Nat.bits p) = Nat.bits (p - 1) := by
  intro p
  induction p using Nat.binaryRec with
  | zero => simp [predBits]
  | bit b m ih =>
    cases b with
    | false =>
      by_cases hm : m = 0
      · subst hm; simp [Nat.bit, predBits]
      · have h1 : Nat.bit false m = 2 * m := by simp [Nat.bit]
        have h2 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
        rw [h1, Nat.bit0_bits m hm, predBits, ih, h2, Nat.bit1_bits]
    | true =>
      by_cases hm : m = 0
      · subst hm; simp [Nat.bit, predBits]
      · have h1 : Nat.bit true m = 2 * m + 1 := by simp [Nat.bit]
        have hne : m.bits ≠ [] := fun h0 => hm (by rw [← ofBits_bits m, h0]; rfl)
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        have h2 : 2 * m + 1 - 1 = 2 * m := by omega
        rw [h1, Nat.bit1_bits m, hx, predBits, ← hx, h2, Nat.bit0_bits m hm]

private lemma predBits_length_le : ∀ l : List Bool, (predBits l).length ≤ l.length
  | [] | [true] | true :: _ :: _ => by simp [predBits]
  | false :: bs => Nat.succ_le_succ (predBits_length_le bs)

private lemma parseSeg_flatMap (l rest : List Bool) :
    parseSeg (l.flatMap (fun b => [true, b]) ++ [false, false] ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, parseSeg]; rw [ih]; rfl

private lemma parseSeg_encNat (k : ℕ) (rest : List Bool) :
    parseSeg (encNat k ++ rest) = some (Nat.bits k, rest) := by
  simpa [encNat, List.append_assoc] using parseSeg_flatMap (Nat.bits k) rest

private lemma parseTriple_encNat (p g h : ℕ) :
    parseTriple (encNat p ++ encNat g ++ encNat h) = some (Nat.bits p, Nat.bits g, Nat.bits h) := by
  unfold parseTriple; rw [List.append_assoc, parseSeg_encNat]; simp only [parseSeg_encNat]
  rw [show encNat h = encNat h ++ [] from (List.append_nil _).symm, parseSeg_encNat]; rfl

private lemma parseSeg_length :
    ∀ l bs r, parseSeg l = some (bs, r) → 2 * bs.length + 2 + r.length = l.length
  | true :: b :: rest, bs, r, h => by
    simp only [parseSeg, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨bs', r'⟩, hrec, hpair⟩
    injection hpair with hbs hr; subst hbs; subst hr
    have ih := parseSeg_length rest bs' r' hrec
    simp only [List.length_cons] at ih ⊢; omega
  | false :: false :: rest, bs, r, h => by
    simp only [parseSeg, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [List.length_nil, List.length_cons]; omega
  | [], _, _, h | [true], _, _, h | [false], _, _, h | false :: true :: _, _, _, h => by simp [parseSeg] at h

private lemma wrapFn_spec (f : List Bool → List Bool) (p g h : ℕ) :
    wrapFn f (encNat p ++ encNat g ++ encNat h) =
      if h = 1 then []
      else if h = g then [true]
      else if h = p - 1 then Nat.bits ((p - 1) / 2)
      else f (encNat p ++ encNat g ++ encNat h) := by
  unfold wrapFn; rw [parseTriple_encNat]
  have h1 : (Nat.bits h = [true]) ↔ h = 1 := by
    rw [← Nat.one_bits]; exact ⟨bits_injective, fun e => e ▸ rfl⟩
  have h2 : (Nat.bits h = Nat.bits g) ↔ h = g := ⟨bits_injective, fun e => e ▸ rfl⟩
  have h3 : (Nat.bits h = Nat.bits (p - 1)) ↔ h = p - 1 := ⟨bits_injective, fun e => e ▸ rfl⟩
  simp only [predBits_bits, h1, h2, h3, ← Nat.div2_bits_eq_tail, Nat.div2_val]

-- Part 2: Prop-valued reachability with step bounds
private def ReachesIn {α : Type*} (step : α → Option α) (a : α) (b : Option α) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime step a b m)
private lemma rStep {α : Type*} {step : α → Option α} {a b : α} (h : step a = some b) :
    ReachesIn step a (some b) 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩
private lemma rWeaken {α : Type*} {step : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : ReachesIn step a b m₁) (hle : m₁ ≤ m₂) : ReachesIn step a b m₂ :=
  let ⟨ev⟩ := h; ⟨⟨ev.toEvalsTo, le_trans ev.steps_le_m hle⟩⟩
private lemma rTrans {α : Type*} {step : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : ReachesIn step a (some b) m₁) (h₂ : ReachesIn step b c m₂) : ReachesIn step a c (m₁ + m₂) :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; rWeaken ⟨EvalsToInTime.trans step m₁ m₂ a b c e₁ e₂⟩ (by omega)
private lemma rStepTrans {α : Type*} {step : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (h₁ : step a = some b) (h₂ : ReachesIn step b c m) : ReachesIn step a c (m + 1) :=
  rWeaken (rTrans (rStep h₁) h₂) (by omega)

-- Part 3: Wrapper FinTM2 construction

inductive AuxK : Type
  | inp | bak | sP | sG | sH | sH2 | sPred
  deriving DecidableEq

def AuxK.toFin : AuxK → Fin 7
  | .inp => 0 | .bak => 1 | .sP => 2 | .sG => 3 | .sH => 4 | .sH2 => 5 | .sPred => 6

def AuxK.ofFin : Fin 7 → AuxK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .bak | ⟨2, _⟩ => .sP | ⟨3, _⟩ => .sG
  | ⟨4, _⟩ => .sH | ⟨5, _⟩ => .sH2 | ⟨6, _⟩ => .sPred

instance : Fintype AuxK :=
  Fintype.ofEquiv (Fin 7) ⟨AuxK.ofFin, AuxK.toFin,
    fun x => by fin_cases x <;> rfl, fun x => by cases x <;> rfl⟩

inductive AuxΛ : Type
  | copy1 | copy2 | parseP | parseG | parseH | checkH1 | cmpHG
  | revP | predBorrow | predCopy | cmpHP | emitHalf | clearAll | clearExceptBak | loadM
  deriving DecidableEq

def AuxΛ.toFin : AuxΛ → Fin 15
  | .copy1 => 0 | .copy2 => 1 | .parseP => 2 | .parseG => 3 | .parseH => 4
  | .checkH1 => 5 | .cmpHG => 6 | .revP => 7 | .predBorrow => 8 | .predCopy => 9
  | .cmpHP => 10 | .emitHalf => 11 | .clearAll => 12 | .clearExceptBak => 13 | .loadM => 14

def AuxΛ.ofFin : Fin 15 → AuxΛ
  | ⟨0, _⟩ => .copy1 | ⟨1, _⟩ => .copy2 | ⟨2, _⟩ => .parseP | ⟨3, _⟩ => .parseG
  | ⟨4, _⟩ => .parseH | ⟨5, _⟩ => .checkH1 | ⟨6, _⟩ => .cmpHG | ⟨7, _⟩ => .revP
  | ⟨8, _⟩ => .predBorrow | ⟨9, _⟩ => .predCopy | ⟨10, _⟩ => .cmpHP | ⟨11, _⟩ => .emitHalf
  | ⟨12, _⟩ => .clearAll | ⟨13, _⟩ => .clearExceptBak | ⟨14, _⟩ => .loadM

instance : Fintype AuxΛ :=
  Fintype.ofEquiv (Fin 15) ⟨AuxΛ.ofFin, AuxΛ.toFin,
    fun x => by fin_cases x <;> rfl, fun x => by cases x <;> rfl⟩

abbrev Auxσ : Type := Option Bool × Option Bool
abbrev WK (M : FinTM2) : Type := AuxK ⊕ M.K
abbrev WΓ (M : FinTM2) : WK M → Type
  | Sum.inl _ => Bool
  | Sum.inr k => M.Γ k
abbrev WΛ (M : FinTM2) : Type := AuxΛ ⊕ M.Λ
abbrev Wσ (M : FinTM2) : Type := Auxσ × M.σ
abbrev WStmt (M : FinTM2) : Type := TM2.Stmt (WΓ M) (WΛ M) (Wσ M)

def liftStmt {M : FinTM2} : TM2.Stmt M.Γ M.Λ M.σ → WStmt M
  | .push k f q => .push (Sum.inr k) (fun s => f s.2) (liftStmt q)
  | .peek k f q => .peek (Sum.inr k) (fun s o => (s.1, f s.2 o)) (liftStmt q)
  | .pop k f q => .pop (Sum.inr k) (fun s o => (s.1, f s.2 o)) (liftStmt q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun s => Sum.inr (f s.2))
  | .halt => .halt

def apush {M : FinTM2} (k : AuxK) (f : Auxσ → Bool) (q : WStmt M) : WStmt M :=
  .push (Sum.inl k) (fun s => f s.1) q
def apeek {M : FinTM2} (k : AuxK) (f : Auxσ → Option Bool → Auxσ) (q : WStmt M) : WStmt M :=
  .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) q
def apop {M : FinTM2} (k : AuxK) (f : Auxσ → Option Bool → Auxσ) (q : WStmt M) : WStmt M :=
  .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) q
def aload {M : FinTM2} (f : Auxσ → Auxσ) (q : WStmt M) : WStmt M :=
  .load (fun s => (f s.1, s.2)) q
def abranch {M : FinTM2} (f : Auxσ → Bool) (q₁ q₂ : WStmt M) : WStmt M :=
  .branch (fun s => f s.1) q₁ q₂
def agoto {M : FinTM2} (l : AuxΛ) : WStmt M := .goto (fun _ => Sum.inl l)
def popFlag {M : FinTM2} (k : AuxK) (q : WStmt M) : WStmt M :=
  apop k (fun s o => (some (s.1.getD false || o.isSome), none)) q

def auxProg (M : FinTM2) (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) : AuxΛ → WStmt M
  | .copy1 =>
    apop .inp (fun _ o => (o, none)) <| abranch (fun s => s.1.isSome)
      (apush .bak (fun s => s.1.getD false) <| apush .sP (fun s => s.1.getD false) <| agoto .copy1)
      (agoto .copy2)
  | .copy2 =>
    apop .sP (fun _ o => (o, none)) <| abranch (fun s => s.1.isSome)
      (apush .inp (fun s => s.1.getD false) <| agoto .copy2) (agoto .parseP)
  | .parseP =>
    apop .inp (fun _ o => (o, none)) <| apop .inp (fun s o => (s.1, o)) <|
    abranch (fun s => s.1 == some true && s.2.isSome)
      (apush .sP (fun s => s.2.getD false) <| agoto .parseP)
      (abranch (fun s => s.1 == some false && s.2 == some false) (agoto .parseG) (agoto .clearAll))
  | .parseG =>
    apop .inp (fun _ o => (o, none)) <| apop .inp (fun s o => (s.1, o)) <|
    abranch (fun s => s.1 == some true && s.2.isSome)
      (apush .sG (fun s => s.2.getD false) <| agoto .parseG)
      (abranch (fun s => s.1 == some false && s.2 == some false) (agoto .parseH) (agoto .clearAll))
  | .parseH =>
    apop .inp (fun _ o => (o, none)) <| apop .inp (fun s o => (s.1, o)) <|
    abranch (fun s => s.1 == some true && s.2.isSome)
      (apush .sH (fun s => s.2.getD false) <| apush .sH2 (fun s => s.2.getD false) <| agoto .parseH)
      (abranch (fun s => s.1 == some false && s.2 == some false)
        (apeek .inp (fun _ o => (o, none)) <| abranch (fun s => s.1.isNone) (agoto .checkH1) (agoto .clearAll))
        (agoto .clearAll))
  | .checkH1 =>
    apop .sH (fun _ o => (o, none)) <| apeek .sH (fun s o => (s.1, o)) <|
    abranch (fun s => s.1 == some true && s.2.isNone) (agoto .clearAll)
      (abranch (fun s => s.1.isSome) (apush .sH (fun s => s.1.getD false) <| agoto .cmpHG) (agoto .cmpHG))
  | .cmpHG =>
    apop .sH (fun _ o => (o, none)) <| apop .sG (fun s o => (s.1, o)) <|
    abranch (fun s => s.1.isNone && s.2.isNone)
      (.push (Sum.inr M.k₁) (fun _ => e₁.symm true) <| agoto .clearAll)
      (abranch (fun s => s.1 == s.2) (agoto .cmpHG) (agoto .revP))
  | .revP =>
    apop .sP (fun _ o => (o, none)) <| abranch (fun s => s.1.isSome)
      (apush .inp (fun s => s.1.getD false) <| agoto .revP) (agoto .predBorrow)
  | .predBorrow =>
    apop .inp (fun _ o => (o, none)) <| abranch (fun s => s.1.isNone) (agoto .cmpHP)
      (abranch (fun s => s.1 == some false)
        (apush .sPred (fun _ => true) <| apush .sP (fun _ => true) <| agoto .predBorrow)
        (apeek .inp (fun _ o => (o, none)) <| abranch (fun s => s.1.isNone) (agoto .cmpHP)
          (apush .sPred (fun _ => false) <| apush .sP (fun _ => false) <| agoto .predCopy)))
  | .predCopy =>
    apop .inp (fun _ o => (o, none)) <| abranch (fun s => s.1.isSome)
      (apush .sPred (fun s => s.1.getD false) <| apush .sP (fun s => s.1.getD false) <| agoto .predCopy)
      (agoto .cmpHP)
  | .cmpHP =>
    apop .sPred (fun _ o => (o, none)) <| apop .sH2 (fun s o => (s.1, o)) <|
    abranch (fun s => s.1.isNone && s.2.isNone) (agoto .emitHalf)
      (abranch (fun s => s.1 == s.2) (agoto .cmpHP) (agoto .clearExceptBak))
  | .emitHalf =>
    apop .sP (fun _ o => (o, none)) <| apeek .sP (fun s o => (s.1, o)) <|
    abranch (fun s => s.1.isSome && s.2.isSome)
      (.push (Sum.inr M.k₁) (fun s => e₁.symm (s.1.1.getD false)) <| agoto .emitHalf)
      (agoto .clearAll)
  | .clearAll =>
    aload (fun _ => (some false, none)) <| popFlag .inp <| popFlag .bak <| popFlag .sP <|
    popFlag .sG <| popFlag .sH <| popFlag .sH2 <| popFlag .sPred <|
    abranch (fun s => s.1 == some true) (agoto .clearAll) (aload (fun _ => (none, none)) .halt)
  | .clearExceptBak =>
    aload (fun _ => (some false, none)) <| popFlag .inp <| popFlag .sP <| popFlag .sG <|
    popFlag .sH <| popFlag .sH2 <| popFlag .sPred <|
    abranch (fun s => s.1 == some true) (agoto .clearExceptBak) (agoto .loadM)
  | .loadM =>
    apop .bak (fun _ o => (o, none)) <| abranch (fun s => s.1.isSome)
      (.push (Sum.inr M.k₀) (fun s => e₀.symm (s.1.1.getD false)) <| agoto .loadM)
      (aload (fun _ => (none, none)) <| .goto (fun _ => Sum.inr M.main))

def wrapTM (M : FinTM2) (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) : FinTM2 where
  K := WK M
  kDecidableEq := @instDecidableEqSum AuxK M.K inferInstance M.kDecidableEq
  kFin := @instFintypeSum AuxK M.K inferInstance M.kFin
  k₀ := Sum.inl .inp
  k₁ := Sum.inr M.k₁
  Γ := WΓ M
  Λ := WΛ M
  main := Sum.inl .copy1
  ΛFin := @instFintypeSum AuxΛ M.Λ inferInstance M.ΛFin
  σ := Wσ M
  initialState := ((none, none), M.initialState)
  σFin := @instFintypeProd Auxσ M.σ inferInstance M.σFin
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := Sum.elim (auxProg M e₀ e₁) (fun l => liftStmt (M.m l))

-- Part 4: Stack helpers and embedded machine simulation

def mkStk (M : FinTM2) (a_inp a_bak a_p a_g a_h a_h2 a_pred : List Bool)
    (m_stk : ∀ k : M.K, List (M.Γ k)) : ∀ k : WK M, List (WΓ M k)
  | Sum.inl .inp => a_inp | Sum.inl .bak => a_bak | Sum.inl .sP => a_p | Sum.inl .sG => a_g
  | Sum.inl .sH => a_h | Sum.inl .sH2 => a_h2 | Sum.inl .sPred => a_pred | Sum.inr k => m_stk k

def singleStk (M : FinTM2) (k₀ : M.K) (l : List (M.Γ k₀)) : ∀ k : M.K, List (M.Γ k) :=
  fun k => if h : k = k₀ then h ▸ l else []

def mkCfg (M : FinTM2) (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool)
    (l : AuxΛ) (st : Auxσ) (a_inp a_bak a_p a_g a_h a_h2 a_pred : List Bool)
    (m_stk : ∀ k : M.K, List (M.Γ k)) : (wrapTM M e₀ e₁).Cfg :=
  ⟨some (Sum.inl l), (st, M.initialState), mkStk M a_inp a_bak a_p a_g a_h a_h2 a_pred m_stk⟩

section StackSimp

variable {M : FinTM2}

@[local simp] lemma mkStk_inp (a b c d e f g m) : mkStk M a b c d e f g m (Sum.inl .inp) = a := rfl
@[local simp] lemma mkStk_bak (a b c d e f g m) : mkStk M a b c d e f g m (Sum.inl .bak) = b := rfl
@[local simp] lemma mkStk_sP (a b c d e f g m) : mkStk M a b c d e f g m (Sum.inl .sP) = c := rfl
@[local simp] lemma mkStk_sG (a b c d e f g m) : mkStk M a b c d e f g m (Sum.inl .sG) = d := rfl
@[local simp] lemma mkStk_sH (a b c d e f g m) : mkStk M a b c d e f g m (Sum.inl .sH) = e := rfl
@[local simp] lemma mkStk_sH2 (a b c d e f g m) : mkStk M a b c d e f g m (Sum.inl .sH2) = f := rfl
@[local simp] lemma mkStk_sPred (a b c d e f g m) : mkStk M a b c d e f g m (Sum.inl .sPred) = g := rfl
@[local simp] lemma mkStk_inr (a b c d e f g m k) : mkStk M a b c d e f g m (Sum.inr k) = m k := rfl

@[local simp] lemma update_mkStk_inp (a b c d e f g m x) :
    Function.update (mkStk M a b c d e f g m) (Sum.inl .inp) x = mkStk M x b c d e f g m := by
  funext k; rcases k with (k | k) <;> first | (cases k <;> rfl) | rfl
@[local simp] lemma update_mkStk_bak (a b c d e f g m x) :
    Function.update (mkStk M a b c d e f g m) (Sum.inl .bak) x = mkStk M a x c d e f g m := by
  funext k; rcases k with (k | k) <;> first | (cases k <;> rfl) | rfl
@[local simp] lemma update_mkStk_sP (a b c d e f g m x) :
    Function.update (mkStk M a b c d e f g m) (Sum.inl .sP) x = mkStk M a b x d e f g m := by
  funext k; rcases k with (k | k) <;> first | (cases k <;> rfl) | rfl
@[local simp] lemma update_mkStk_sG (a b c d e f g m x) :
    Function.update (mkStk M a b c d e f g m) (Sum.inl .sG) x = mkStk M a b c x e f g m := by
  funext k; rcases k with (k | k) <;> first | (cases k <;> rfl) | rfl
@[local simp] lemma update_mkStk_sH (a b c d e f g m x) :
    Function.update (mkStk M a b c d e f g m) (Sum.inl .sH) x = mkStk M a b c d x f g m := by
  funext k; rcases k with (k | k) <;> first | (cases k <;> rfl) | rfl
@[local simp] lemma update_mkStk_sH2 (a b c d e f g m x) :
    Function.update (mkStk M a b c d e f g m) (Sum.inl .sH2) x = mkStk M a b c d e x g m := by
  funext k; rcases k with (k | k) <;> first | (cases k <;> rfl) | rfl
@[local simp] lemma update_mkStk_sPred (a b c d e f g m x) :
    Function.update (mkStk M a b c d e f g m) (Sum.inl .sPred) x = mkStk M a b c d e f x m := by
  funext k; rcases k with (k | k) <;> first | (cases k <;> rfl) | rfl

@[local simp] lemma update_mkStk_inr (a b c d e f g m k x) :
    Function.update (mkStk M a b c d e f g m) (Sum.inr k) x =
      mkStk M a b c d e f g (Function.update m k x) := by
  funext j; rcases j with (j | j)
  · cases j <;> rfl
  · by_cases h : j = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

@[local simp] lemma singleStk_self (k₀ : M.K) (l : List (M.Γ k₀)) :
    singleStk M k₀ l k₀ = l := by simp [singleStk]

@[local simp] lemma update_singleStk_self (k₀ : M.K) (l x : List (M.Γ k₀)) :
    Function.update (singleStk M k₀ l) k₀ x = singleStk M k₀ x := by
  funext k; by_cases h : k = k₀
  · subst h; simp [Function.update, singleStk]
  · simp [Function.update, singleStk, h]

lemma singleStk_nil (k₀ : M.K) : singleStk M k₀ [] = fun _ => [] := by
  funext k; by_cases h : k = k₀
  · subst h; simp [singleStk]
  · simp [singleStk, h]

private lemma eq_nil_of_head_isSome_false {l : List Bool} (h : l.head?.isSome = false) :
    l = [] := by cases l <;> simp_all

private lemma step_aux (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool)
    (l : AuxΛ) (st : Auxσ) (a b c d e f g : List Bool) (ms : ∀ k : M.K, List (M.Γ k)) :
    (wrapTM M e₀ e₁).step (mkCfg M e₀ e₁ l st a b c d e f g ms) =
      some (TM2.stepAux (auxProg M e₀ e₁ l) (st, M.initialState) (mkStk M a b c d e f g ms)) := rfl

lemma initList_wrapTM (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) (w : List Bool) :
    initList (wrapTM M e₀ e₁) w =
      mkCfg M e₀ e₁ .copy1 (none, none) w [] [] [] [] [] [] (fun _ => []) := by
  unfold initList mkCfg wrapTM; congr 1; funext k; rcases k with (k | k)
  · cases k <;> rfl
  · rfl

lemma haltList_wrapTM (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) (out : List (M.Γ M.k₁)) :
    haltList (wrapTM M e₀ e₁) out =
      ⟨none, ((none, none), M.initialState),
        mkStk M [] [] [] [] [] [] [] (singleStk M M.k₁ out)⟩ := by
  unfold haltList wrapTM; congr 1; funext k; rcases k with (k | k)
  · cases k <;> rfl
  · by_cases h : k = M.k₁
    · subst h; simp only [singleStk, mkStk, dite_true]; rfl
    · have hne : (Sum.inr k : WK M) ≠ Sum.inr M.k₁ := fun e => h (Sum.inr.inj e)
      simp only [singleStk, mkStk, dite_false, h, hne]

-- Embedded machine simulation

def liftCfg {e₀ : M.Γ M.k₀ ≃ Bool} {e₁ : M.Γ M.k₁ ≃ Bool} (c : M.Cfg) : (wrapTM M e₀ e₁).Cfg where
  l := c.l.map Sum.inr
  var := ((none, none), c.var)
  stk := mkStk M [] [] [] [] [] [] [] c.stk

private lemma stepAux_liftStmt {e₀ : M.Γ M.k₀ ≃ Bool} {e₁ : M.Γ M.k₁ ≃ Bool}
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k : M.K, List (M.Γ k)) :
    TM2.stepAux (liftStmt q) (((none, none) : Auxσ), v) (mkStk M [] [] [] [] [] [] [] S) =
      liftCfg (e₀ := e₀) (e₁ := e₁) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk_inr, update_mkStk_inr]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk_inr]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk_inr, update_mkStk_inr]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => simp only [liftStmt, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]; cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private lemma step_liftCfg (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) (c : M.Cfg) :
    (wrapTM M e₀ e₁).step (liftCfg (e₀ := e₀) (e₁ := e₁) c) =
      (M.step c).map (liftCfg (e₀ := e₀) (e₁ := e₁)) := by
  rcases c with ⟨l, v, S⟩; cases l with
  | none => rfl
  | some l =>
    change some (TM2.stepAux (liftStmt (M.m l)) ((none, none), v) (mkStk M [] [] [] [] [] [] [] S)) =
      some (liftCfg (e₀ := e₀) (e₁ := e₁) (TM2.stepAux (M.m l) v S))
    exact congrArg some (stepAux_liftStmt (e₀ := e₀) (e₁ := e₁) (M.m l) v S)

private lemma iterate_liftCfg (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) (n : ℕ)
    (c : Option M.Cfg) :
    (flip bind (wrapTM M e₀ e₁).step)^[n] (c.map (liftCfg (e₀ := e₀) (e₁ := e₁))) =
      ((flip bind M.step)^[n] c).map (liftCfg (e₀ := e₀) (e₁ := e₁)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]; cases c with
    | none => exact ih none
    | some c =>
      change (flip bind (wrapTM M e₀ e₁).step)^[n]
        ((wrapTM M e₀ e₁).step (liftCfg (e₀ := e₀) (e₁ := e₁) c)) =
        ((flip bind M.step)^[n] (M.step c)).map (liftCfg (e₀ := e₀) (e₁ := e₁))
      rw [step_liftCfg e₀ e₁ c]; exact ih (M.step c)

private lemma liftCfg_initList (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) (l : List (M.Γ M.k₀)) :
    liftCfg (e₀ := e₀) (e₁ := e₁) (initList M l) =
      ⟨some (Sum.inr M.main), ((none, none), M.initialState),
        mkStk M [] [] [] [] [] [] [] (singleStk M M.k₀ l)⟩ := by
  unfold liftCfg initList; congr 1; funext k; rcases k with (k | k)
  · cases k <;> rfl
  · by_cases h : k = M.k₀
    · subst h; simp only [singleStk, mkStk, dite_true]; rfl
    · simp only [singleStk, mkStk, dite_false, h]

private lemma liftCfg_haltList (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool) (l : List (M.Γ M.k₁)) :
    liftCfg (e₀ := e₀) (e₁ := e₁) (haltList M l) = haltList (wrapTM M e₀ e₁) l := by
  rw [haltList_wrapTM]; unfold liftCfg haltList; congr 1; funext k; rcases k with (k | k)
  · cases k <;> rfl
  · by_cases h : k = M.k₁
    · subst h; simp only [singleStk, mkStk, dite_true]; rfl
    · simp only [singleStk, mkStk, dite_false, h]

private lemma liftEvals (e₀ : M.Γ M.k₀ ≃ Bool) (e₁ : M.Γ M.k₁ ≃ Bool)
    {l : List (M.Γ M.k₀)} {l' : List (M.Γ M.k₁)} {m : ℕ}
    (h : TM2OutputsInTime M l (some l') m) :
    ReachesIn (wrapTM M e₀ e₁).step
      ⟨some (Sum.inr M.main), ((none, none), M.initialState),
        mkStk M [] [] [] [] [] [] [] (singleStk M M.k₀ l)⟩
      (some (haltList (wrapTM M e₀ e₁) l')) m := by
  refine ⟨⟨⟨h.steps, ?_⟩, h.steps_le_m⟩⟩
  rw [← liftCfg_initList e₀ e₁ l]
  have h1 := iterate_liftCfg e₀ e₁ h.steps (some (initList M l))
  simp only [Option.map_some] at h1
  rw [h1, h.evals_in_steps]; simp [liftCfg_haltList]

-- Part 5: Phase-by-phase execution lemmas

variable {e₀ : M.Γ M.k₀ ≃ Bool} {e₁ : M.Γ M.k₁ ≃ Bool}

private def max7 (a b c d e f g : ℕ) : ℕ := max a (max b (max c (max d (max e (max f g)))))
private def max6 (a b c d e f : ℕ) : ℕ := max a (max b (max c (max d (max e f))))

private lemma max7_le_iff {a b c d e f g n : ℕ} :
    max7 a b c d e f g ≤ n ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧ e ≤ n ∧ f ≤ n ∧ g ≤ n := by
  simp [max7]

private lemma max6_le_iff {a b c d e f n : ℕ} :
    max6 a b c d e f ≤ n ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧ e ≤ n ∧ f ≤ n := by
  simp [max6]

private lemma clearAll_eval :
    ∀ n st a b c d e f g (out : List (M.Γ M.k₁)),
      max7 a.length b.length c.length d.length e.length f.length g.length ≤ n →
      ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .clearAll st a b c d e f g (singleStk M M.k₁ out))
        (some (haltList (wrapTM M e₀ e₁) out)) (n + 1) := by
  intro n; induction n with
  | zero =>
    intro st a b c d e f g out hle; rw [max7_le_iff] at hle
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : a = [] ∧ b = [] ∧ c = [] ∧ d = [] ∧ e = [] ∧ f = [] ∧ g = [] :=
      ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega),
       List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega),
       List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega),
       List.eq_nil_of_length_eq_zero (by omega)⟩
    exact rStep (by rw [step_aux, haltList_wrapTM]; simp [auxProg, aload, popFlag, apop, abranch, agoto]; rfl)
  | succ n ih =>
    intro st a b c d e f g out hle
    by_cases hall : a = [] ∧ b = [] ∧ c = [] ∧ d = [] ∧ e = [] ∧ f = [] ∧ g = []
    · rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact rWeaken (rStep (by rw [step_aux, haltList_wrapTM]; simp [auxProg, aload, popFlag, apop, abranch, agoto]; rfl)) (by omega)
    · have hor : (a.head?.isSome || b.head?.isSome || c.head?.isSome || d.head?.isSome ||
          e.head?.isSome || f.head?.isSome || g.head?.isSome) = true := by
        by_contra h; simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
        exact hall ⟨eq_nil_of_head_isSome_false h.1.1.1.1.1.1, eq_nil_of_head_isSome_false h.1.1.1.1.1.2,
          eq_nil_of_head_isSome_false h.1.1.1.1.2, eq_nil_of_head_isSome_false h.1.1.1.2,
          eq_nil_of_head_isSome_false h.1.1.2, eq_nil_of_head_isSome_false h.1.2, eq_nil_of_head_isSome_false h.2⟩
      have hstep : (wrapTM M e₀ e₁).step (mkCfg M e₀ e₁ .clearAll st a b c d e f g (singleStk M M.k₁ out)) =
          some (mkCfg M e₀ e₁ .clearAll (some true, none)
            a.tail b.tail c.tail d.tail e.tail f.tail g.tail (singleStk M M.k₁ out)) := by
        rw [step_aux]; simp only [auxProg, aload, popFlag, apop, abranch, agoto, TM2.stepAux,
          mkStk_inp, mkStk_bak, mkStk_sP, mkStk_sG, mkStk_sH, mkStk_sH2, mkStk_sPred,
          update_mkStk_inp, update_mkStk_bak, update_mkStk_sP, update_mkStk_sG,
          update_mkStk_sH, update_mkStk_sH2, update_mkStk_sPred, Option.getD_some, Bool.false_or]; rw [hor]; rfl
      exact rStepTrans hstep (ih (some true, none) a.tail b.tail c.tail d.tail e.tail f.tail g.tail out
        (by rw [max7_le_iff] at hle ⊢; simp only [List.length_tail]; omega))

private lemma clearExceptBak_eval :
    ∀ n st a bak c d e f g ms,
      max6 a.length c.length d.length e.length f.length g.length ≤ n →
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .clearExceptBak st a bak c d e f g ms)
        (some (mkCfg M e₀ e₁ .loadM st' [] bak [] [] [] [] [] ms)) (n + 1) := by
  intro n; induction n with
  | zero =>
    intro st a bak c d e f g ms hle; rw [max6_le_iff] at hle
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : a = [] ∧ c = [] ∧ d = [] ∧ e = [] ∧ f = [] ∧ g = [] :=
      ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega),
       List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega),
       List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    exact ⟨(some false, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, aload, popFlag, apop, abranch, agoto]; rfl)⟩
  | succ n ih =>
    intro st a bak c d e f g ms hle
    by_cases hall : a = [] ∧ c = [] ∧ d = [] ∧ e = [] ∧ f = [] ∧ g = []
    · rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨(some false, none), rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, aload, popFlag, apop, abranch, agoto]; rfl)) (by omega)⟩
    · have hor : (a.head?.isSome || c.head?.isSome || d.head?.isSome ||
          e.head?.isSome || f.head?.isSome || g.head?.isSome) = true := by
        by_contra h; simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
        exact hall ⟨eq_nil_of_head_isSome_false h.1.1.1.1.1, eq_nil_of_head_isSome_false h.1.1.1.1.2,
          eq_nil_of_head_isSome_false h.1.1.1.2, eq_nil_of_head_isSome_false h.1.1.2,
          eq_nil_of_head_isSome_false h.1.2, eq_nil_of_head_isSome_false h.2⟩
      have hstep : (wrapTM M e₀ e₁).step (mkCfg M e₀ e₁ .clearExceptBak st a bak c d e f g ms) =
          some (mkCfg M e₀ e₁ .clearExceptBak (some true, none) a.tail bak c.tail d.tail e.tail f.tail g.tail ms) := by
        rw [step_aux]; simp only [auxProg, aload, popFlag, apop, abranch, agoto, TM2.stepAux,
          mkStk_inp, mkStk_sP, mkStk_sG, mkStk_sH, mkStk_sH2, mkStk_sPred,
          update_mkStk_inp, update_mkStk_sP, update_mkStk_sG, update_mkStk_sH,
          update_mkStk_sH2, update_mkStk_sPred, Option.getD_some, Bool.false_or]; rw [hor]; rfl
      obtain ⟨st', hrest⟩ := ih (some true, none) a.tail bak c.tail d.tail e.tail f.tail g.tail ms
        (by rw [max6_le_iff] at hle ⊢; simp only [List.length_tail]; omega)
      exact ⟨st', rStepTrans hstep hrest⟩

private lemma loadM_eval :
    ∀ bak acc st,
      ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .loadM st [] bak [] [] [] [] [] (singleStk M M.k₀ acc))
        (some ⟨some (Sum.inr M.main), ((none, none), M.initialState),
          mkStk M [] [] [] [] [] [] [] (singleStk M M.k₀ (bak.reverse.map e₀.symm ++ acc))⟩)
        (bak.length + 1) := by
  intro bak; induction bak with
  | nil => intro acc st; exact rStep (by rw [step_aux]; simp [auxProg, apop, abranch, aload]; rfl)
  | cons b bs ih =>
    intro acc st
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .loadM st [] (b :: bs) [] [] [] [] [] (singleStk M M.k₀ acc)) =
        some (mkCfg M e₀ e₁ .loadM (some b, none) [] bs [] [] [] [] [] (singleStk M M.k₀ (e₀.symm b :: acc))) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl
    rw [show (b :: bs).reverse.map e₀.symm ++ acc = bs.reverse.map e₀.symm ++ (e₀.symm b :: acc) by simp [List.reverse_cons]]
    exact rStepTrans hstep (ih (e₀.symm b :: acc) (some b, none))

private lemma copy1_eval :
    ∀ inp bak sP st,
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .copy1 st inp bak sP [] [] [] [] (fun _ => []))
        (some (mkCfg M e₀ e₁ .copy2 st' [] (inp.reverse ++ bak) (inp.reverse ++ sP) [] [] [] [] (fun _ => [])))
        (inp.length + 1) := by
  intro inp; induction inp with
  | nil => intro bak sP st; exact ⟨(none, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | cons b bs ih =>
    intro bak sP st
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .copy1 st (b :: bs) bak sP [] [] [] [] (fun _ => [])) =
        some (mkCfg M e₀ e₁ .copy1 (some b, none) bs (b :: bak) (b :: sP) [] [] [] [] (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, apush, agoto]; rfl
    obtain ⟨st', hrest⟩ := ih (b :: bak) (b :: sP) (some b, none)
    rw [show (b :: bs).reverse ++ bak = bs.reverse ++ (b :: bak) by simp [List.reverse_cons],
        show (b :: bs).reverse ++ sP = bs.reverse ++ (b :: sP) by simp [List.reverse_cons]]
    exact ⟨st', rStepTrans hstep hrest⟩

private lemma copy2_eval :
    ∀ sP inp bak st,
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .copy2 st inp bak sP [] [] [] [] (fun _ => []))
        (some (mkCfg M e₀ e₁ .parseP st' (sP.reverse ++ inp) bak [] [] [] [] [] (fun _ => [])))
        (sP.length + 1) := by
  intro sP; induction sP with
  | nil => intro inp bak st; exact ⟨(none, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | cons b bs ih =>
    intro inp bak st
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .copy2 st inp bak (b :: bs) [] [] [] [] (fun _ => [])) =
        some (mkCfg M e₀ e₁ .copy2 (some b, none) (b :: inp) bak bs [] [] [] [] (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, apush, agoto]; rfl
    obtain ⟨st', hrest⟩ := ih (b :: inp) bak (some b, none)
    rw [show (b :: bs).reverse ++ inp = bs.reverse ++ (b :: inp) by simp [List.reverse_cons]]
    exact ⟨st', rStepTrans hstep hrest⟩

private lemma parseP_eval :
    ∀ inp bak acc st,
      match parseSeg inp with
      | some (pb, rest) =>
        ∃ st', ReachesIn (wrapTM M e₀ e₁).step
          (mkCfg M e₀ e₁ .parseP st inp bak acc [] [] [] [] (fun _ => []))
          (some (mkCfg M e₀ e₁ .parseG st' rest bak (pb.reverse ++ acc) [] [] [] [] (fun _ => [])))
          (inp.length + 1)
      | none =>
        ∃ st' inp' sP',
          inp'.length ≤ inp.length ∧ sP'.length ≤ inp.length + acc.length ∧
          ReachesIn (wrapTM M e₀ e₁).step
            (mkCfg M e₀ e₁ .parseP st inp bak acc [] [] [] [] (fun _ => []))
            (some (mkCfg M e₀ e₁ .clearAll st' inp' bak sP' [] [] [] [] (fun _ => [])))
            (inp.length + 1)
  | true :: b :: rest, bak, acc, st => by
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .parseP st (true :: b :: rest) bak acc [] [] [] [] (fun _ => [])) =
        some (mkCfg M e₀ e₁ .parseP (some true, some b) rest bak (b :: acc) [] [] [] [] (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, apush, agoto]; rfl
    have ih := parseP_eval rest bak (b :: acc) (some true, some b)
    simp only [parseSeg]; cases hps : parseSeg rest with
    | none =>
      rw [hps] at ih; simp only [Option.map_none]
      obtain ⟨st', inp', sP', hi, hs, hev⟩ := ih
      refine ⟨st', inp', sP', by simp only [List.length_cons]; omega,
        by simp only [List.length_cons] at hs ⊢; omega,
        rWeaken (rStepTrans hstep hev) (by simp only [List.length_cons]; omega)⟩
    | some pr =>
      rcases pr with ⟨pb, r⟩; rw [hps] at ih; simp only [Option.map_some]
      obtain ⟨st', hev⟩ := ih
      rw [show (b :: pb).reverse ++ acc = pb.reverse ++ (b :: acc) by simp [List.reverse_cons]]
      exact ⟨st', rWeaken (rStepTrans hstep hev) (by simp only [List.length_cons]; omega)⟩
  | false :: false :: rest, bak, acc, st => by
    simp only [parseSeg]; refine ⟨(some false, some false), rWeaken (rStep ?_) (by simp)⟩
    rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl
  | [], bak, acc, st => by
    simp only [parseSeg]; exact ⟨(none, none), [], acc, by simp, by simp, rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | [true], bak, acc, st => by
    simp only [parseSeg]; exact ⟨(some true, none), [], acc, by simp, by simp, rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩
  | [false], bak, acc, st => by
    simp only [parseSeg]; exact ⟨(some false, none), [], acc, by simp, by simp, rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩
  | false :: true :: rest, bak, acc, st => by
    simp only [parseSeg]
    exact ⟨(some false, some true), rest, acc, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
      rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩

private lemma parseG_eval :
    ∀ inp bak sP acc st,
      match parseSeg inp with
      | some (gb, rest) =>
        ∃ st', ReachesIn (wrapTM M e₀ e₁).step
          (mkCfg M e₀ e₁ .parseG st inp bak sP acc [] [] [] (fun _ => []))
          (some (mkCfg M e₀ e₁ .parseH st' rest bak sP (gb.reverse ++ acc) [] [] [] (fun _ => [])))
          (inp.length + 1)
      | none =>
        ∃ st' inp' sG',
          inp'.length ≤ inp.length ∧ sG'.length ≤ inp.length + acc.length ∧
          ReachesIn (wrapTM M e₀ e₁).step
            (mkCfg M e₀ e₁ .parseG st inp bak sP acc [] [] [] (fun _ => []))
            (some (mkCfg M e₀ e₁ .clearAll st' inp' bak sP sG' [] [] [] (fun _ => [])))
            (inp.length + 1)
  | true :: b :: rest, bak, sP, acc, st => by
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .parseG st (true :: b :: rest) bak sP acc [] [] [] (fun _ => [])) =
        some (mkCfg M e₀ e₁ .parseG (some true, some b) rest bak sP (b :: acc) [] [] [] (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, apush, agoto]; rfl
    have ih := parseG_eval rest bak sP (b :: acc) (some true, some b)
    simp only [parseSeg]; cases hps : parseSeg rest with
    | none =>
      rw [hps] at ih; simp only [Option.map_none]
      obtain ⟨st', inp', sG', hi, hs, hev⟩ := ih
      refine ⟨st', inp', sG', by simp only [List.length_cons]; omega,
        by simp only [List.length_cons] at hs ⊢; omega,
        rWeaken (rStepTrans hstep hev) (by simp only [List.length_cons]; omega)⟩
    | some pr =>
      rcases pr with ⟨gb, r⟩; rw [hps] at ih; simp only [Option.map_some]
      obtain ⟨st', hev⟩ := ih
      rw [show (b :: gb).reverse ++ acc = gb.reverse ++ (b :: acc) by simp [List.reverse_cons]]
      exact ⟨st', rWeaken (rStepTrans hstep hev) (by simp only [List.length_cons]; omega)⟩
  | false :: false :: rest, bak, sP, acc, st => by
    simp only [parseSeg]; refine ⟨(some false, some false), rWeaken (rStep ?_) (by simp)⟩
    rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl
  | [], bak, sP, acc, st => by
    simp only [parseSeg]; exact ⟨(none, none), [], acc, by simp, by simp, rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | [true], bak, sP, acc, st => by
    simp only [parseSeg]; exact ⟨(some true, none), [], acc, by simp, by simp, rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩
  | [false], bak, sP, acc, st => by
    simp only [parseSeg]; exact ⟨(some false, none), [], acc, by simp, by simp, rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩
  | false :: true :: rest, bak, sP, acc, st => by
    simp only [parseSeg]
    exact ⟨(some false, some true), rest, acc, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
      rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩

private lemma parseH_eval :
    ∀ inp bak sP sG acc st,
      match parseSeg inp with
      | some (hb, []) =>
        ∃ st', ReachesIn (wrapTM M e₀ e₁).step
          (mkCfg M e₀ e₁ .parseH st inp bak sP sG acc acc [] (fun _ => []))
          (some (mkCfg M e₀ e₁ .checkH1 st' [] bak sP sG (hb.reverse ++ acc) (hb.reverse ++ acc) [] (fun _ => [])))
          (inp.length + 1)
      | some (_, _ :: _) =>
        ∃ st' inp' sH',
          inp'.length ≤ inp.length ∧ sH'.length ≤ inp.length + acc.length ∧
          ReachesIn (wrapTM M e₀ e₁).step
            (mkCfg M e₀ e₁ .parseH st inp bak sP sG acc acc [] (fun _ => []))
            (some (mkCfg M e₀ e₁ .clearAll st' inp' bak sP sG sH' sH' [] (fun _ => [])))
            (inp.length + 1)
      | none =>
        ∃ st' inp' sH',
          inp'.length ≤ inp.length ∧ sH'.length ≤ inp.length + acc.length ∧
          ReachesIn (wrapTM M e₀ e₁).step
            (mkCfg M e₀ e₁ .parseH st inp bak sP sG acc acc [] (fun _ => []))
            (some (mkCfg M e₀ e₁ .clearAll st' inp' bak sP sG sH' sH' [] (fun _ => [])))
            (inp.length + 1)
  | true :: b :: rest, bak, sP, sG, acc, st => by
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .parseH st (true :: b :: rest) bak sP sG acc acc [] (fun _ => [])) =
        some (mkCfg M e₀ e₁ .parseH (some true, some b) rest bak sP sG (b :: acc) (b :: acc) [] (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, apush, agoto]; rfl
    have ih := parseH_eval rest bak sP sG (b :: acc) (some true, some b)
    simp only [parseSeg]; cases hps : parseSeg rest with
    | none =>
      rw [hps] at ih; simp only [Option.map_none]
      obtain ⟨st', inp', sH', hi, hs, hev⟩ := ih
      refine ⟨st', inp', sH', by simp only [List.length_cons]; omega,
        by simp only [List.length_cons] at hs ⊢; omega,
        rWeaken (rStepTrans hstep hev) (by simp only [List.length_cons]; omega)⟩
    | some pr =>
      rcases pr with ⟨hb, r⟩; cases r with
      | nil =>
        rw [hps] at ih; simp only [Option.map_some]
        obtain ⟨st', hev⟩ := ih
        rw [show (b :: hb).reverse ++ acc = hb.reverse ++ (b :: acc) by simp [List.reverse_cons]]
        exact ⟨st', rWeaken (rStepTrans hstep hev) (by simp only [List.length_cons]; omega)⟩
      | cons x xs =>
        rw [hps] at ih; simp only [Option.map_some]
        obtain ⟨st', inp', sH', hi, hs, hev⟩ := ih
        refine ⟨st', inp', sH', by simp only [List.length_cons]; omega,
          by simp only [List.length_cons] at hs ⊢; omega,
          rWeaken (rStepTrans hstep hev) (by simp only [List.length_cons]; omega)⟩
  | false :: false :: [], bak, sP, sG, acc, st => by
    simp only [parseSeg]; exact ⟨(none, none), rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, agoto]; rfl)) (by simp)⟩
  | false :: false :: x :: xs, bak, sP, sG, acc, st => by
    simp only [parseSeg]
    exact ⟨(some x, none), x :: xs, acc, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
      rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, agoto]; rfl)) (by simp)⟩
  | [], bak, sP, sG, acc, st => by
    simp only [parseSeg]; exact ⟨(none, none), [], acc, by simp, by simp, rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | [true], bak, sP, sG, acc, st => by
    simp only [parseSeg]; exact ⟨(some true, none), [], acc, by simp, by simp, rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩
  | [false], bak, sP, sG, acc, st => by
    simp only [parseSeg]; exact ⟨(some false, none), [], acc, by simp, by simp, rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩
  | false :: true :: rest, bak, sP, sG, acc, st => by
    simp only [parseSeg]
    exact ⟨(some false, some true), rest, acc, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
      rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩

private lemma checkH1_eval (bak sP sG sH sH2 : List Bool) (st : Auxσ) :
    if sH = [true] then
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .checkH1 st [] bak sP sG sH sH2 [] (fun _ => []))
        (some (mkCfg M e₀ e₁ .clearAll st' [] bak sP sG [] sH2 [] (fun _ => []))) 1
    else
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .checkH1 st [] bak sP sG sH sH2 [] (fun _ => []))
        (some (mkCfg M e₀ e₁ .cmpHG st' [] bak sP sG sH sH2 [] (fun _ => []))) 1 := by
  cases sH with
  | nil =>
    simp only [reduceCtorEq, ↓reduceIte]
    exact ⟨(none, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, agoto]; rfl)⟩
  | cons b bs => cases b with
    | false =>
      rw [if_neg (by simp)]
      exact ⟨(some false, bs.head?), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, apush, agoto]; rfl)⟩
    | true => cases bs with
      | nil =>
        rw [if_pos rfl]
        exact ⟨(some true, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, agoto]; rfl)⟩
      | cons b2 bs2 =>
        rw [if_neg (by simp)]
        exact ⟨(some true, some b2), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, apush, agoto]; rfl)⟩

private lemma cmpHG_eval :
    ∀ sH sG bak sP sH2 st,
      if sH = sG then
        ∃ st', ReachesIn (wrapTM M e₀ e₁).step
          (mkCfg M e₀ e₁ .cmpHG st [] bak sP sG sH sH2 [] (fun _ => []))
          (some (mkCfg M e₀ e₁ .clearAll st' [] bak sP [] [] sH2 [] (singleStk M M.k₁ [e₁.symm true])))
          (sH.length + 1)
      else
        ∃ st' sG' sH', sG'.length ≤ sG.length ∧ sH'.length ≤ sH.length ∧
          ReachesIn (wrapTM M e₀ e₁).step
            (mkCfg M e₀ e₁ .cmpHG st [] bak sP sG sH sH2 [] (fun _ => []))
            (some (mkCfg M e₀ e₁ .revP st' [] bak sP sG' sH' sH2 [] (fun _ => [])))
            (sH.length + 1)
  | [], [], bak, sP, sH2, st => by
    rw [if_pos rfl]; refine ⟨(none, none), rStep ?_⟩; rw [step_aux]
    have hstk : Function.update (fun k : M.K => ([] : List (M.Γ k))) M.k₁ [e₁.symm true] =
        singleStk M M.k₁ [e₁.symm true] := by rw [← singleStk_nil (M := M) M.k₁, update_singleStk_self]
    simp only [auxProg, mkCfg, apop, abranch, agoto, TM2.stepAux, mkStk_sH, mkStk_sG, mkStk_inr,
      update_mkStk_sH, update_mkStk_sG, update_mkStk_inr, List.head?_nil, List.tail_nil,
      Option.isNone_none, Bool.and_self, cond_true]
    rw [hstk]; rfl
  | [], b :: bs, bak, sP, sH2, st => by
    rw [if_neg (by simp)]
    exact ⟨(none, some b), bs, [], by simp, by simp, rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | a :: as, [], bak, sP, sH2, st => by
    rw [if_neg (by simp)]
    exact ⟨(some a, none), [], as, by simp, by simp, rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩
  | a :: as, b :: bs, bak, sP, sH2, st => by
    by_cases hab : a = b
    · subst hab
      have hstep : (wrapTM M e₀ e₁).step
          (mkCfg M e₀ e₁ .cmpHG st [] bak sP (a :: bs) (a :: as) sH2 [] (fun _ => [])) =
          some (mkCfg M e₀ e₁ .cmpHG (some a, some a) [] bak sP bs as sH2 [] (fun _ => [])) := by
        rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl
      have ih := cmpHG_eval as bs bak sP sH2 (some a, some a)
      by_cases heq : as = bs
      · rw [if_pos heq] at ih; rw [if_pos (by rw [heq])]
        obtain ⟨st', hev⟩ := ih; exact ⟨st', rStepTrans hstep hev⟩
      · rw [if_neg heq] at ih; rw [if_neg (by simp [heq])]
        obtain ⟨st', sG', sH', hg, hh, hev⟩ := ih
        exact ⟨st', sG', sH', by simp only [List.length_cons]; omega,
          by simp only [List.length_cons]; omega, rStepTrans hstep hev⟩
    · rw [if_neg (by simp [hab])]
      have hne : ((some a == some b) : Bool) = false := by cases a <;> cases b <;> simp_all
      refine ⟨(some a, some b), bs, as, by simp, by simp, rWeaken (rStep ?_) (by simp)⟩
      rw [step_aux]; simp only [auxProg, mkCfg, apop, abranch, agoto, TM2.stepAux, mkStk_sH, mkStk_sG,
        update_mkStk_sH, update_mkStk_sG, List.head?_cons, List.tail_cons, Option.isNone_some,
        Bool.false_and, cond_false]; rw [hne]; rfl

private lemma revP_eval :
    ∀ sP inp bak sG sH sH2 st,
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .revP st inp bak sP sG sH sH2 [] (fun _ => []))
        (some (mkCfg M e₀ e₁ .predBorrow st' (sP.reverse ++ inp) bak [] sG sH sH2 [] (fun _ => [])))
        (sP.length + 1) := by
  intro sP; induction sP with
  | nil =>
    intro inp bak sG sH sH2 st
    exact ⟨(none, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | cons b bs ih =>
    intro inp bak sG sH sH2 st
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .revP st inp bak (b :: bs) sG sH sH2 [] (fun _ => [])) =
        some (mkCfg M e₀ e₁ .revP (some b, none) (b :: inp) bak bs sG sH sH2 [] (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, apush, agoto]; rfl
    obtain ⟨st', hev⟩ := ih (b :: inp) bak sG sH sH2 (some b, none)
    rw [show (b :: bs).reverse ++ inp = bs.reverse ++ (b :: inp) by simp [List.reverse_cons]]
    exact ⟨st', rStepTrans hstep hev⟩

private lemma predCopy_eval :
    ∀ inp acc bak sG sH sH2 st,
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .predCopy st inp bak acc sG sH sH2 acc (fun _ => []))
        (some (mkCfg M e₀ e₁ .cmpHP st' [] bak (inp.reverse ++ acc) sG sH sH2 (inp.reverse ++ acc) (fun _ => [])))
        (inp.length + 1) := by
  intro inp; induction inp with
  | nil =>
    intro acc bak sG sH sH2 st
    exact ⟨(none, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | cons b bs ih =>
    intro acc bak sG sH sH2 st
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .predCopy st (b :: bs) bak acc sG sH sH2 acc (fun _ => [])) =
        some (mkCfg M e₀ e₁ .predCopy (some b, none) bs bak (b :: acc) sG sH sH2 (b :: acc) (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, apush, agoto]; rfl
    obtain ⟨st', hev⟩ := ih (b :: acc) bak sG sH sH2 (some b, none)
    rw [show (b :: bs).reverse ++ acc = bs.reverse ++ (b :: acc) by simp [List.reverse_cons]]
    exact ⟨st', rStepTrans hstep hev⟩

private lemma predBorrow_eval :
    ∀ inp acc bak sG sH sH2 st,
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .predBorrow st inp bak acc sG sH sH2 acc (fun _ => []))
        (some (mkCfg M e₀ e₁ .cmpHP st' [] bak ((predBits inp).reverse ++ acc) sG sH sH2
          ((predBits inp).reverse ++ acc) (fun _ => [])))
        (inp.length + 1)
  | [], acc, bak, sG, sH, sH2, st => by
    simp only [predBits, List.reverse_nil, List.nil_append]
    exact ⟨(none, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | [true], acc, bak, sG, sH, sH2, st => by
    simp only [predBits, List.reverse_nil, List.nil_append]
    exact ⟨(none, none), rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, agoto]; rfl)) (by simp)⟩
  | true :: b :: bs, acc, bak, sG, sH, sH2, st => by
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .predBorrow st (true :: b :: bs) bak acc sG sH sH2 acc (fun _ => [])) =
        some (mkCfg M e₀ e₁ .predCopy (some b, none) (b :: bs) bak (false :: acc) sG sH sH2 (false :: acc) (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, apush, agoto]; rfl
    obtain ⟨st', hev⟩ := predCopy_eval (b :: bs) (false :: acc) bak sG sH sH2 (some b, none)
    rw [show (predBits (true :: b :: bs)).reverse ++ acc = (b :: bs).reverse ++ (false :: acc)
      by simp [predBits, List.reverse_cons]]
    exact ⟨st', rStepTrans hstep hev⟩
  | false :: bs, acc, bak, sG, sH, sH2, st => by
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .predBorrow st (false :: bs) bak acc sG sH sH2 acc (fun _ => [])) =
        some (mkCfg M e₀ e₁ .predBorrow (some false, none) bs bak (true :: acc) sG sH sH2 (true :: acc) (fun _ => [])) := by
      rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, apush, agoto]; rfl
    obtain ⟨st', hev⟩ := predBorrow_eval bs (true :: acc) bak sG sH sH2 (some false, none)
    rw [show (predBits (false :: bs)).reverse ++ acc = (predBits bs).reverse ++ (true :: acc)
      by simp [predBits, List.reverse_cons]]
    exact ⟨st', rStepTrans hstep hev⟩

private lemma cmpHP_eval :
    ∀ sPred sH2 bak sP sG sH st,
      if sPred = sH2 then
        ∃ st', ReachesIn (wrapTM M e₀ e₁).step
          (mkCfg M e₀ e₁ .cmpHP st [] bak sP sG sH sH2 sPred (fun _ => []))
          (some (mkCfg M e₀ e₁ .emitHalf st' [] bak sP sG sH [] [] (fun _ => [])))
          (sPred.length + 1)
      else
        ∃ st' sH2' sPred', sH2'.length ≤ sH2.length ∧ sPred'.length ≤ sPred.length ∧
          ReachesIn (wrapTM M e₀ e₁).step
            (mkCfg M e₀ e₁ .cmpHP st [] bak sP sG sH sH2 sPred (fun _ => []))
            (some (mkCfg M e₀ e₁ .clearExceptBak st' [] bak sP sG sH sH2' sPred' (fun _ => [])))
            (sPred.length + 1)
  | [], [], bak, sP, sG, sH, st => by
    rw [if_pos rfl]
    exact ⟨(none, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | [], b :: bs, bak, sP, sG, sH, st => by
    rw [if_neg (by simp)]
    exact ⟨(none, some b), bs, [], by simp, by simp, rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)⟩
  | a :: as, [], bak, sP, sG, sH, st => by
    rw [if_neg (by simp)]
    exact ⟨(some a, none), [], as, by simp, by simp, rWeaken (rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl)) (by simp)⟩
  | a :: as, b :: bs, bak, sP, sG, sH, st => by
    by_cases hab : a = b
    · subst hab
      have hstep : (wrapTM M e₀ e₁).step
          (mkCfg M e₀ e₁ .cmpHP st [] bak sP sG sH (a :: bs) (a :: as) (fun _ => [])) =
          some (mkCfg M e₀ e₁ .cmpHP (some a, some a) [] bak sP sG sH bs as (fun _ => [])) := by
        rw [step_aux]; simp [auxProg, mkCfg, apop, abranch, agoto]; rfl
      have ih := cmpHP_eval as bs bak sP sG sH (some a, some a)
      by_cases heq : as = bs
      · rw [if_pos heq] at ih; rw [if_pos (by rw [heq])]
        obtain ⟨st', hev⟩ := ih; exact ⟨st', rStepTrans hstep hev⟩
      · rw [if_neg heq] at ih; rw [if_neg (by simp [heq])]
        obtain ⟨st', sH2', sPred', hh, hp, hev⟩ := ih
        exact ⟨st', sH2', sPred', by simp only [List.length_cons]; omega,
          by simp only [List.length_cons]; omega, rStepTrans hstep hev⟩
    · rw [if_neg (by simp [hab])]
      have hne : ((some a == some b) : Bool) = false := by cases a <;> cases b <;> simp_all
      refine ⟨(some a, some b), bs, as, by simp, by simp, rWeaken (rStep ?_) (by simp)⟩
      rw [step_aux]; simp only [auxProg, mkCfg, apop, abranch, agoto, TM2.stepAux, mkStk_sPred, mkStk_sH2,
        update_mkStk_sPred, update_mkStk_sH2, List.head?_cons, List.tail_cons, Option.isNone_some,
        Bool.false_and, cond_false]; rw [hne]; rfl

private lemma emitHalf_aux :
    ∀ u x acc bak sG sH st,
      ∃ st', ReachesIn (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .emitHalf st [] bak (u ++ [x]) sG sH [] [] (singleStk M M.k₁ acc))
        (some (mkCfg M e₀ e₁ .clearAll st' [] bak [] sG sH [] []
          (singleStk M M.k₁ (u.reverse.map e₁.symm ++ acc))))
        (u.length + 1) := by
  intro u; induction u with
  | nil =>
    intro x acc bak sG sH st
    exact ⟨(some x, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, agoto]; rfl)⟩
  | cons y ys ih =>
    intro x acc bak sG sH st
    have hne : (ys ++ [x]).head?.isSome = true := by cases ys <;> rfl
    have hstep : (wrapTM M e₀ e₁).step
        (mkCfg M e₀ e₁ .emitHalf st [] bak (y :: (ys ++ [x])) sG sH [] [] (singleStk M M.k₁ acc)) =
        some (mkCfg M e₀ e₁ .emitHalf (some y, (ys ++ [x]).head?) [] bak (ys ++ [x]) sG sH [] []
          (singleStk M M.k₁ (e₁.symm y :: acc))) := by
      rw [step_aux]; simp only [auxProg, mkCfg, apop, apeek, abranch, agoto, TM2.stepAux, mkStk_sP,
        mkStk_inr, update_mkStk_sP, update_mkStk_inr, List.head?_cons, List.tail_cons, Option.isSome_some,
        Bool.true_and, hne, cond_true, Option.getD_some, singleStk_self, update_singleStk_self]; rfl
    obtain ⟨st', hev⟩ := ih x (e₁.symm y :: acc) bak sG sH (some y, (ys ++ [x]).head?)
    rw [show (y :: ys).reverse.map e₁.symm ++ acc = ys.reverse.map e₁.symm ++ (e₁.symm y :: acc)
      by simp [List.reverse_cons]]
    exact ⟨st', rStepTrans hstep hev⟩

private lemma emitHalf_eval (L bak sG sH : List Bool) (st : Auxσ) :
    ∃ st', ReachesIn (wrapTM M e₀ e₁).step
      (mkCfg M e₀ e₁ .emitHalf st [] bak L.reverse sG sH [] [] (fun _ => []))
      (some (mkCfg M e₀ e₁ .clearAll st' [] bak [] sG sH [] []
        (singleStk M M.k₁ (L.tail.map e₁.symm))))
      (L.length + 1) := by
  rw [← singleStk_nil (M := M) M.k₁]; cases L with
  | nil => exact ⟨(none, none), rStep (by rw [step_aux]; simp [auxProg, mkCfg, apop, apeek, abranch, agoto]; rfl)⟩
  | cons x xs =>
    simp only [List.reverse_cons, List.tail_cons]
    obtain ⟨st', hev⟩ := emitHalf_aux (e₀ := e₀) (e₁ := e₁) xs.reverse x [] bak sG sH st
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hev
    exact ⟨st', rWeaken hev (by simp)⟩

-- Part 6: End-to-end correctness and polynomial time bound

private noncomputable def wrapPoly (P : Polynomial ℕ) : Polynomial ℕ :=
  P + Polynomial.C 12 * Polynomial.X + Polynomial.C 20

private lemma wrapPoly_eval (P : Polynomial ℕ) (n : ℕ) :
    (wrapPoly P).eval n = P.eval n + 12 * n + 20 := by
  simp [wrapPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]

private lemma reaches_halt_eq {M : FinTM2} {e₀ : M.Γ M.k₀ ≃ Bool} {e₁ : M.Γ M.k₁ ≃ Bool}
    {c : (wrapTM M e₀ e₁).Cfg} {a b : List Bool} {m : ℕ} (hab : a = b)
    (h : ReachesIn (wrapTM M e₀ e₁).step c (some (haltList (wrapTM M e₀ e₁) (b.map e₁.symm))) m) :
    ReachesIn (wrapTM M e₀ e₁).step c (some (haltList (wrapTM M e₀ e₁) (a.map e₁.symm))) m := by
  subst hab; exact h

private lemma clearAll_eval_nil {M : FinTM2} {e₀ : M.Γ M.k₀ ≃ Bool} {e₁ : M.Γ M.k₁ ≃ Bool}
    (n : ℕ) (st : Auxσ) (a b c d e f g : List Bool)
    (hle : max7 a.length b.length c.length d.length e.length f.length g.length ≤ n) :
    ReachesIn (wrapTM M e₀ e₁).step
      (mkCfg M e₀ e₁ .clearAll st a b c d e f g (fun _ => []))
      (some (haltList (wrapTM M e₀ e₁) ([] : List (M.Γ M.k₁)))) (n + 1) := by
  have h := clearAll_eval (M := M) (e₀ := e₀) (e₁ := e₁) n st a b c d e f g [] hle
  rwa [singleStk_nil] at h

private lemma wrapTM_outputs (f : List Bool → List Bool)
    (mf : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)
    (w : List Bool) :
    Nonempty (TM2OutputsInTime (wrapTM mf.tm mf.inputAlphabet mf.outputAlphabet)
      (w.map (Equiv.refl Bool).invFun)
      (some ((wrapFn f w).map mf.outputAlphabet.invFun))
      ((wrapPoly mf.time).eval w.length)) := by
  rcases mf with ⟨⟨M, e₀, e₁⟩, P, hout⟩
  set n := w.length
  suffices hgoal : ReachesIn (wrapTM M e₀ e₁).step
      (mkCfg M e₀ e₁ .copy1 (none, none) w [] [] [] [] [] [] (fun _ => []))
      (some (haltList (wrapTM M e₀ e₁) ((wrapFn f w).map e₁.symm)))
      (P.eval n + 12 * n + 20) by
    have hinit : initList (wrapTM M e₀ e₁) (List.map (Equiv.refl Bool).invFun w) =
        mkCfg M e₀ e₁ .copy1 (none, none) w [] [] [] [] [] [] (fun _ => []) :=
      (congrArg (initList (wrapTM M e₀ e₁)) (List.map_id w)).trans (initList_wrapTM e₀ e₁ w)
    change ReachesIn (wrapTM M e₀ e₁).step
      (initList (wrapTM M e₀ e₁) (List.map (Equiv.refl Bool).invFun w))
      (some (haltList (wrapTM M e₀ e₁) ((wrapFn f w).map e₁.symm))) ((wrapPoly P).eval n)
    rw [hinit, wrapPoly_eval]; exact hgoal
  obtain ⟨st1, hcopy1⟩ := copy1_eval (M := M) (e₀ := e₀) (e₁ := e₁) w [] [] (none, none)
  simp only [List.append_nil] at hcopy1
  obtain ⟨st2, hcopy2⟩ := copy2_eval (M := M) (e₀ := e₀) (e₁ := e₁) w.reverse [] w.reverse st1
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hcopy2
  have h12 := rTrans hcopy1 hcopy2
  have hpP := parseP_eval (M := M) (e₀ := e₀) (e₁ := e₁) w w.reverse [] st2
  cases hseg1 : parseSeg w with
  | none =>
    rw [hseg1] at hpP; obtain ⟨st3, inp', sP', hi, hs, hparseP⟩ := hpP
    simp only [List.length_nil, add_zero] at hs
    have hcl := clearAll_eval_nil (M := M) (e₀ := e₀) (e₁ := e₁) n st3 inp' w.reverse sP' [] [] [] []
      (by rw [max7_le_iff]; simp only [List.length_reverse, List.length_nil]; omega)
    exact reaches_halt_eq (b := []) (by simp [wrapFn, parseTriple, hseg1])
      (rWeaken (rTrans (rTrans h12 hparseP) hcl) (by omega))
  | some p1 =>
    rcases p1 with ⟨pb, r1⟩; rw [hseg1] at hpP
    have hlen1 := parseSeg_length w pb r1 hseg1
    obtain ⟨st3, hparseP⟩ := hpP; simp only [List.append_nil] at hparseP
    have h13 := rTrans h12 hparseP
    have hpG := parseG_eval (M := M) (e₀ := e₀) (e₁ := e₁) r1 w.reverse pb.reverse [] st3
    cases hseg2 : parseSeg r1 with
    | none =>
      rw [hseg2] at hpG; obtain ⟨st4, inp', sG', hi, hs, hparseG⟩ := hpG
      simp only [List.length_nil, add_zero] at hs
      have hcl := clearAll_eval_nil (M := M) (e₀ := e₀) (e₁ := e₁) n st4 inp' w.reverse pb.reverse sG' [] [] []
        (by rw [max7_le_iff]; simp only [List.length_reverse, List.length_nil]; omega)
      exact reaches_halt_eq (b := []) (by simp [wrapFn, parseTriple, hseg1, hseg2])
        (rWeaken (rTrans (rTrans h13 hparseG) hcl) (by omega))
    | some p2 =>
      rcases p2 with ⟨gb, r2⟩; rw [hseg2] at hpG
      have hlen2 := parseSeg_length r1 gb r2 hseg2
      obtain ⟨st4, hparseG⟩ := hpG; simp only [List.append_nil] at hparseG
      have h14 := rTrans h13 hparseG
      have hpH := parseH_eval (M := M) (e₀ := e₀) (e₁ := e₁) r2 w.reverse pb.reverse gb.reverse [] st4
      cases hseg3 : parseSeg r2 with
      | none =>
        rw [hseg3] at hpH; obtain ⟨st5, inp', sH', hi, hs, hparseH⟩ := hpH
        simp only [List.length_nil, add_zero] at hs
        have hcl := clearAll_eval_nil (M := M) (e₀ := e₀) (e₁ := e₁) n st5
          inp' w.reverse pb.reverse gb.reverse sH' sH' []
          (by rw [max7_le_iff]; simp only [List.length_reverse, List.length_nil]; omega)
        exact reaches_halt_eq (b := []) (by simp [wrapFn, parseTriple, hseg1, hseg2, hseg3])
          (rWeaken (rTrans (rTrans h14 hparseH) hcl) (by omega))
      | some p3 =>
        rcases p3 with ⟨hb, r3⟩
        have hlen3 := parseSeg_length r2 hb r3 hseg3
        cases r3 with
        | cons x xs =>
          rw [hseg3] at hpH; obtain ⟨st5, inp', sH', hi, hs, hparseH⟩ := hpH
          simp only [List.length_nil, add_zero] at hs
          have hcl := clearAll_eval_nil (M := M) (e₀ := e₀) (e₁ := e₁) n st5
            inp' w.reverse pb.reverse gb.reverse sH' sH' []
            (by rw [max7_le_iff]; simp only [List.length_reverse, List.length_nil]; omega)
          exact reaches_halt_eq (b := []) (by simp [wrapFn, parseTriple, hseg1, hseg2, hseg3])
            (rWeaken (rTrans (rTrans h14 hparseH) hcl) (by omega))
        | nil =>
          rw [hseg3] at hpH; obtain ⟨st5, hparseH⟩ := hpH
          simp only [List.append_nil] at hparseH
          have h15 := rTrans h14 hparseH
          have hchk := checkH1_eval (M := M) (e₀ := e₀) (e₁ := e₁)
            w.reverse pb.reverse gb.reverse hb.reverse hb.reverse st5
          have hrev1 : (hb.reverse = [true]) ↔ hb = [true] :=
            ⟨fun h => by simpa using congrArg List.reverse h, fun h => by rw [h]; rfl⟩
          by_cases hh1 : hb = [true]
          · rw [if_pos (hrev1.mpr hh1)] at hchk; obtain ⟨st6, hcheck⟩ := hchk
            have hcl := clearAll_eval_nil (M := M) (e₀ := e₀) (e₁ := e₁) n st6
              [] w.reverse pb.reverse gb.reverse [] hb.reverse []
              (by rw [max7_le_iff]; simp only [List.length_reverse, List.length_nil]; omega)
            exact reaches_halt_eq (b := []) (by simp [wrapFn, parseTriple, hseg1, hseg2, hseg3, hh1])
              (rWeaken (rTrans (rTrans h15 hcheck) hcl) (by omega))
          · rw [if_neg (fun h => hh1 (hrev1.mp h))] at hchk
            obtain ⟨st6, hcheck⟩ := hchk; have h16 := rTrans h15 hcheck
            have hcmp1 := cmpHG_eval (M := M) (e₀ := e₀) (e₁ := e₁)
              hb.reverse gb.reverse w.reverse pb.reverse hb.reverse st6
            have hrevHG : (hb.reverse = gb.reverse) ↔ hb = gb :=
              ⟨fun h => List.reverse_injective h, fun e => e ▸ rfl⟩
            by_cases hhg : hb = gb
            · rw [if_pos (hrevHG.mpr hhg)] at hcmp1; obtain ⟨st7, hcmpev⟩ := hcmp1
              have hcl := clearAll_eval (M := M) (e₀ := e₀) (e₁ := e₁) n st7
                [] w.reverse pb.reverse [] [] hb.reverse [] [e₁.symm true]
                (by rw [max7_le_iff]; simp only [List.length_reverse, List.length_nil]; omega)
              exact reaches_halt_eq (b := [true])
                (by simp only [wrapFn, parseTriple, hseg1, hseg2, hseg3, List.isEmpty_nil, ↓reduceIte,
                      if_neg hh1, if_pos hhg])
                (rWeaken (rTrans (rTrans h16 hcmpev) hcl) (by simp only [List.length_reverse]; omega))
            · rw [if_neg (fun h => hhg (hrevHG.mp h))] at hcmp1
              obtain ⟨st7, sG', sH', hg', hh', hcmpev⟩ := hcmp1
              have h17 := rTrans h16 hcmpev
              obtain ⟨st8, hrevP⟩ := revP_eval (M := M) (e₀ := e₀) (e₁ := e₁)
                pb.reverse [] w.reverse sG' sH' hb.reverse st7
              simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hrevP
              obtain ⟨st9, hpred⟩ := predBorrow_eval (M := M) (e₀ := e₀) (e₁ := e₁)
                pb [] w.reverse sG' sH' hb.reverse st8
              simp only [List.append_nil] at hpred
              have h19 := rTrans (rTrans h17 hrevP) hpred
              have hpredLen := predBits_length_le pb
              have hcmp2 := cmpHP_eval (M := M) (e₀ := e₀) (e₁ := e₁)
                (predBits pb).reverse hb.reverse w.reverse (predBits pb).reverse sG' sH' st9
              have hrevHP : ((predBits pb).reverse = hb.reverse) ↔ hb = predBits pb :=
                ⟨fun h => (List.reverse_injective h).symm, fun e => e ▸ rfl⟩
              by_cases hhp : hb = predBits pb
              · rw [if_pos (hrevHP.mpr hhp)] at hcmp2; obtain ⟨st10, hcmp2ev⟩ := hcmp2
                obtain ⟨st11, hemit⟩ := emitHalf_eval (M := M) (e₀ := e₀) (e₁ := e₁)
                  (predBits pb) w.reverse sG' sH' st10
                have hcl := clearAll_eval (M := M) (e₀ := e₀) (e₁ := e₁) n st11
                  [] w.reverse [] sG' sH' [] [] ((predBits pb).tail.map e₁.symm)
                  (by rw [max7_le_iff]; simp only [List.length_reverse, List.length_nil] at hg' hh' ⊢; omega)
                exact reaches_halt_eq (b := (predBits pb).tail)
                  (by simp only [wrapFn, parseTriple, hseg1, hseg2, hseg3, List.isEmpty_nil, ↓reduceIte,
                        if_neg hh1, if_neg hhg, if_pos hhp])
                  (rWeaken (rTrans (rTrans (rTrans h19 hcmp2ev) hemit) hcl)
                    (by simp only [List.length_reverse]; omega))
              · rw [if_neg (fun h => hhp (hrevHP.mp h))] at hcmp2
                obtain ⟨st10, sH2', sPred', hh2', hp', hcmp2ev⟩ := hcmp2
                obtain ⟨st11, hcl⟩ := clearExceptBak_eval (M := M) (e₀ := e₀) (e₁ := e₁) n st10
                  [] w.reverse (predBits pb).reverse sG' sH' sH2' sPred' (fun _ => [])
                  (by rw [max6_le_iff]; simp only [List.length_reverse, List.length_nil] at hg' hh' hh2' hp' ⊢; omega)
                have hload := loadM_eval (M := M) (e₀ := e₀) (e₁ := e₁) w.reverse [] st11
                simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hload
                rw [singleStk_nil] at hload
                have hM := liftEvals (M := M) e₀ e₁ (hout w)
                exact reaches_halt_eq (b := f w)
                  (by simp only [wrapFn, parseTriple, hseg1, hseg2, hseg3, List.isEmpty_nil, ↓reduceIte,
                        if_neg hh1, if_neg hhg, if_neg hhp])
                  (rWeaken (rTrans (rTrans (rTrans (rTrans h19 hcmp2ev) hcl) hload) hM)
                    (by simp only [List.length_reverse, id_eq, n]; omega))

end StackSimp

end DLogPolyWrapper

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1_H2_R1.H1 := by
  intro f ⟨mf⟩
  refine ⟨DLogPolyWrapper.wrapFn f, ?_, DLogPolyWrapper.wrapFn_spec f⟩
  have hout := fun w => DLogPolyWrapper.wrapTM_outputs f mf w
  exact ⟨{
    tm := DLogPolyWrapper.wrapTM mf.tm mf.inputAlphabet mf.outputAlphabet
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := mf.outputAlphabet
    time := DLogPolyWrapper.wrapPoly mf.time
    outputsFun := fun w => Classical.choice (hout w)
  }⟩
