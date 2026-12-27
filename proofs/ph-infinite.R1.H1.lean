import OMAReductions.R_ph_infinite_R1
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/110fdc13a451cf31f9803b581f046768d070b4ba/proofs/ComplexityTheory.P_ne_NP.R18.H4.R2.H2.R1.H3.R1.H2.lean
-- Credit: @damred
-- Credit: @Zauberio for the TM2 simulation and polynomial monotonicity arguments adapted below.

/-!
To prepend a dummy existential block, remove the second packed component before
running the old verifier. One stack counts unary length bits, and another saves the
first component in reverse. Negate the output by changing its alphabet equivalence.
The preprocessing time bound applies to all bit strings, including truncated tuples.
-/

namespace OMA.PHComplement

open OMA.S_ph_infinite Turing Computability

private def unary : List Bool → ℕ
  | true :: xs => unary xs + 1
  | _ => 0

private theorem unary_le (xs) : unary xs ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp [unary, ih]

private theorem unary_pack (x t) : unary (pack x ++ t) = x.length := by
  rw [pack, List.append_assoc, List.cons_append]
  induction x.length <;> simp [List.replicate_succ, unary, *]

private def width (xs) := unary xs + (unary xs + 1)
private def rest (xs : List Bool) := xs.drop (width xs)
private def trim (xs : List Bool) := xs.take (width xs) ++ rest (rest xs)

private theorem trim_le (xs) : (trim xs).length ≤ xs.length := by
  simp [trim, rest]
  omega

private theorem trim_pack (x y t) :
    trim (pack x ++ (pack y ++ t)) = pack x ++ t := by
  have wid (z u) : width (pack z ++ u) = (pack z).length := by
    rw [width, unary_pack]; simp [pack]
  simp [trim, rest, wid]

private theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' <;>
    simp only [Polynomial.eval_add, Polynomial.eval_monomial]
  · omega
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private inductive Phase
  | header (keep : Bool)
  | payload (keep : Bool)
  | restore
  deriving DecidableEq, Fintype

private def nextPhase (keep : Bool) : Phase :=
  if keep then .header false else .restore

section
variable {V : List Bool → Bool} (M : TM2ComputableInPolyTime id encodeBool V)

local instance : Fintype M.tm.K := M.tm.kFin
local instance : Fintype M.tm.Λ := M.tm.ΛFin
local instance : Fintype M.tm.σ := M.tm.σFin
local instance : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin

private abbrev K := Bool ⊕ M.tm.K
private abbrev Γ : K M → Type
  | .inl _ => Bool
  | .inr k => M.tm.Γ k
private abbrev Λ := Phase ⊕ M.tm.Λ
private abbrev σ := Option Bool ⊕ M.tm.σ
private abbrev St := TM2.Stmt (Γ M) (Λ M) (σ M)
private abbrev Cfg := TM2.Cfg (Γ M) (Λ M) (σ M)

private def saved : σ M → Option Bool
  | .inl o => o
  | .inr _ => none

private def old : σ M → M.tm.σ
  | .inl _ => M.tm.initialState
  | .inr v => v

private def liftStmt : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → St M
  | .push k g q => .push (.inr k) (fun s => g (old M s)) (liftStmt q)
  | .peek k g q => .peek (.inr k) (fun s o => .inr (g (old M s) o)) (liftStmt q)
  | .pop k g q => .pop (.inr k) (fun s o => .inr (g (old M s) o)) (liftStmt q)
  | .load g q => .load (fun s => .inr (g (old M s))) (liftStmt q)
  | .branch g q r => .branch (fun s => g (old M s)) (liftStmt q) (liftStmt r)
  | .goto g => .goto fun s => .inr (g (old M s))
  | .halt => .load (fun _ => .inl none) .halt

private def jump (p : Phase) : St M :=
  .load (fun _ => .inl none) (.goto fun _ => .inl p)

private def storeBit (keep : Bool) (q : St M) : St M :=
  if keep then .push (.inl true) (fun s => (saved M s).getD false) q else q

private def readBit (_ : σ M) (x : Option (M.tm.Γ M.tm.k₀)) : σ M :=
  .inl (x.map M.inputAlphabet.toFun)

private def prog : Λ M → St M
  | .inl (.header keep) =>
    .peek (.inr M.tm.k₀) (readBit M)
      (.push (.inl false) (fun _ => true)
        (.branch (fun s => (saved M s).getD false)
          (.pop (.inr M.tm.k₀) (readBit M) (storeBit M keep (jump M (.header keep))))
          (jump M (.payload keep))))
  | .inl (.payload keep) =>
    .pop (.inl false) (fun _ x => .inl x)
      (.branch (fun s => (saved M s).isSome)
        (.pop (.inr M.tm.k₀) (readBit M)
          (.branch (fun s => (saved M s).isSome)
            (storeBit M keep (jump M (.payload keep))) (jump M (.payload keep))))
        (jump M (nextPhase keep)))
  | .inl .restore =>
    .pop (.inl true) (fun _ x => .inl x)
      (.branch (fun s => (saved M s).isSome)
        (.push (.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun ((saved M s).getD false))
          (jump M .restore))
        (.load (fun _ => .inr M.tm.initialState) (.goto fun _ => .inr M.tm.main)))
  | .inr l => liftStmt M (M.tm.m l)

private noncomputable abbrev machine : FinTM2 :=
  ⟨.inr M.tm.k₀, .inr M.tm.k₁, Γ M, Λ M, .inl (.header true), σ M, .inl none, prog M⟩

private def joinedTapes (cnt acc : List Bool) (s : ∀ k, List (M.tm.Γ k)) :
    ∀ k : K M, List (Γ M k)
  | .inl false => cnt
  | .inl true => acc
  | .inr k => s k

private theorem updCnt (cnt acc s ys) :
    Function.update (joinedTapes M cnt acc s) (.inl false) ys = joinedTapes M ys acc s := by
  funext j; rcases j with (_ | _) | _ <;> rfl

private theorem updAcc (cnt acc s ys) :
    Function.update (joinedTapes M cnt acc s) (.inl true) ys = joinedTapes M cnt ys s := by
  funext j; rcases j with (_ | _) | _ <;> rfl

private theorem updOld (cnt acc s k ys) :
    Function.update (joinedTapes M cnt acc s) (.inr k) ys =
      joinedTapes M cnt acc (Function.update s k ys) := by
  funext j; rcases j with (_ | _) | j; rfl; rfl
  by_cases h : j = k
  · subst j; simp [joinedTapes]
  · simp [joinedTapes, h]

private def input (xs : List (M.tm.Γ M.tm.k₀)) : ∀ k, List (M.tm.Γ k) :=
  fun k => if h : k = M.tm.k₀ then (by rw [h]; exact xs) else []

private theorem input_at (xs) : input M xs M.tm.k₀ = xs := by simp [input]

private theorem updInput (xs ys) :
    Function.update (input M xs) M.tm.k₀ ys = input M ys := by
  funext k; by_cases h : k = M.tm.k₀
  · subst k; simp [input_at]
  · simp [input, h]

private noncomputable def run (t : ℕ) (c : Cfg M) : Option (Cfg M) :=
  (fun o => Option.bind o (TM2.step (prog M)))^[t] (some c)

private theorem run_succ (n a b) (h : TM2.step (prog M) a = some b) :
    run M (n + 1) a = run M n b := by
  dsimp only [run]; rw [Function.iterate_succ_apply, Option.bind_some, h]

private theorem run_trans {m n a b c}
    (h₁ : run M m a = some b) (h₂ : run M n b = some c) :
    run M (m + n) a = some c := by
  dsimp only [run] at h₁ h₂ ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h₁]
  exact h₂

private def liftCfg (c : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) : Cfg M :=
  match c.l with
  | some l => ⟨some (.inr l), .inr c.var, joinedTapes M [] [] c.stk⟩
  | none => ⟨none, .inl none, joinedTapes M [] [] c.stk⟩

private theorem stepLift (q) :
    ∀ v s,
      TM2.stepAux (liftStmt M q) (.inr v) (joinedTapes M [] [] s) =
      liftCfg M (TM2.stepAux q v s) := by
  induction q <;> intro v s <;>
    simp only [liftStmt, TM2.stepAux, joinedTapes, updOld, old, Bool.apply_cond (liftCfg M), *] <;>
    rfl

private theorem runLift (t) : ∀ a b,
      (fun o => Option.bind o (TM2.step M.tm.m))^[t] (some a) = some b →
      run M t (liftCfg M a) = some (liftCfg M b) := by
  induction t with
  | zero => rintro a b ⟨⟩; rfl
  | succ t ih =>
    rintro ⟨_ | l, v, s⟩ b h <;> rw [Function.iterate_succ_apply] at h
    · simp [Function.iterate_fixed, TM2.step] at h
    · exact (run_succ M t (liftCfg M ⟨some l, v, s⟩) _
        (congrArg some (stepLift M (M.tm.m l) v s))).trans (ih _ b h)

private def prep (p : Phase) (n : ℕ) (xs acc : List Bool) : Cfg M :=
  ⟨some (.inl p), .inl none, joinedTapes M (List.replicate n true) acc
    (input M (xs.map M.inputAlphabet.invFun))⟩

private def save (keep : Bool) (xs acc : List Bool) : List Bool :=
  if keep then xs.reverse ++ acc else acc

private theorem save_append (keep xs ys acc) :
    save keep ys (save keep xs acc) = save keep (xs ++ ys) acc := by
  cases keep <;> simp [save]

private theorem header_next (keep n xs acc) :
    TM2.step (prog M) (prep M (.header keep) n (true :: xs) acc) =
      some (prep M (.header keep) (n+1) xs (save keep [true] acc)) := by
  cases keep <;>
    simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, input_at, updOld, updInput, updCnt,
      updAcc, readBit, save, saved, storeBit, jump, List.replicate_succ]

private theorem header_end (keep n xs acc) (h : unary xs = 0) :
    TM2.step (prog M) (prep M (.header keep) n xs acc) =
      some (prep M (.payload keep) (n+1) xs acc) := by
  rcases xs with _ | ⟨_ | _, xs⟩ <;>
    simp [unary, prep, TM2.step, prog, TM2.stepAux, joinedTapes, input_at, updCnt, readBit,
      saved, jump, List.replicate_succ] at h ⊢

private theorem run_header (keep n xs acc) :
    run M (unary xs + 1) (prep M (.header keep) n xs acc) =
      some (prep M (.payload keep) (n + (unary xs + 1)) (xs.drop (unary xs))
        (save keep (xs.take (unary xs)) acc)) := by
  induction xs generalizing n acc
  swap
  rename_i b xs ih
  cases b
  swap
  · rw [unary, run_succ M _ _ _ (header_next M keep n xs acc), ih, save_append,
      List.singleton_append, List.take_succ_cons, List.drop_succ_cons,
      show n + 1 + (unary xs + 1) = n + (unary xs + 1 + 1) by omega]
  all_goals refine (run_succ M 0 _ _ (header_end M keep n _ acc ?_)).trans ?_ <;>
    first | rfl | (cases keep <;> rfl)

private theorem data_next (keep n xs acc) :
    TM2.step (prog M) (prep M (.payload keep) (n+1) xs acc) =
      some (prep M (.payload keep) n xs.tail (save keep (xs.take 1) acc)) := by
  cases keep <;> cases xs <;>
    simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, input_at, updOld, updInput, updCnt,
      updAcc, readBit, save, saved, storeBit, jump, List.replicate_succ]

private theorem run_data (keep n xs acc) :
    run M (n + 1) (prep M (.payload keep) n xs acc) =
      some (prep M (nextPhase keep) 0 (xs.drop n) (save keep (xs.take n) acc)) := by
  induction n generalizing xs acc with
  | zero =>
    exact run_succ M 0 _ _
      (by simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, updCnt, saved, jump, save])
  | succ n ih =>
    rw [run_succ M _ _ _ (data_next M keep n xs acc), ih, save_append]
    cases xs <;> simp

private theorem run_block (keep xs acc) :
    run M (width xs + 2) (prep M (.header keep) 0 xs acc) =
      some (prep M (nextPhase keep) 0 (rest xs) (save keep (xs.take (width xs)) acc)) := by
  have h := run_trans M (run_header M keep 0 xs acc) (run_data M keep _ _ _)
  rwa [Nat.zero_add, save_append, List.drop_drop, ← List.take_add,
    show unary xs + 1 + (unary xs + 1 + 1) = width xs + 2 by unfold width; omega] at h

private theorem run_restore (xs acc) :
    run M (acc.length + 1) (prep M .restore 0 xs acc) =
      some (liftCfg M (initList M.tm ((acc.reverse ++ xs).map M.inputAlphabet.invFun))) := by
  induction acc generalizing xs with
  | nil =>
    exact run_succ M 0 _ _
      (by simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, updAcc, saved, liftCfg, initList]; rfl)
  | cons b acc ih =>
    have h : TM2.step (prog M) (prep M .restore 0 xs (b :: acc)) =
        some (prep M .restore 0 (b :: xs) acc) := by
      simp [prep, TM2.step, prog, TM2.stepAux, joinedTapes, updAcc, saved, jump, input_at, updOld,
        updInput]
    rw [List.length_cons, run_succ M _ _ _ h, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem init_eq (u : List Bool) :
    initList (machine M) (u.map M.inputAlphabet.invFun) = prep M (.header true) 0 u [] := by
  dsimp only [initList, machine, prep]
  congr 1
  funext j
  rcases j with (_ | _) | j; rfl; rfl
  dsimp only [joinedTapes, input]
  by_cases hj : j = M.tm.k₀
  · subst j; simp
  · simp [hj]

private theorem halt_eq (v) :
    liftCfg M (haltList M.tm v) = haltList (machine M) v := by
  dsimp only [liftCfg, haltList, machine]
  congr 1
  funext j
  rcases j with (_ | _) | j; rfl; rfl
  dsimp only [joinedTapes]
  by_cases hj : j = M.tm.k₁
  · subst j; simp
  · simp [hj]

private theorem exists_steps (u : List Bool) :
    ∃ t ≤ (M.time + 5 * Polynomial.X + 7).eval u.length,
      run M t (initList (machine M) (u.map M.inputAlphabet.invFun)) =
        some (haltList (machine M) [M.outputAlphabet.invFun (!(!(V (trim u))))]) := by
  have h₁ := run_block M true u []
  have h₂ := run_block M false (rest u) (u.take (width u)).reverse
  have h₃ := run_restore M (rest (rest u)) (u.take (width u)).reverse
  simp [nextPhase, save] at h₁ h₂
  rw [List.reverse_reverse, List.length_reverse] at h₃
  let hv := M.outputsFun (trim u)
  have h₄ := runLift M _ _ _ hv.evals_in_steps
  rw [Bool.not_not, init_eq, ← halt_eq]
  refine ⟨_, ?_, run_trans M (run_trans M (run_trans M h₁ h₂) h₃) h₄⟩
  have := Nat.le_trans hv.steps_le_m (poly_mono M.time (trim_le u))
  have := unary_le u
  have := unary_le (rest u)
  have : (rest u).length ≤ u.length := by simp [rest]
  simp [width]
  omega

private noncomputable def verifier :
    TM2ComputableInPolyTime id encodeBool (fun u => !(V (trim u))) where
  tm := machine M
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet.trans Bool.involutive_not.toPerm
  time := M.time + 5 * Polynomial.X + 7
  outputsFun u := ⟨⟨_, (exists_steps M u).choose_spec.2⟩, (exists_steps M u).choose_spec.1⟩

end

private theorem alt_dual (V bound k x y) :
    ∀ b t, Alt (fun u => !(V (trim u))) bound k b (pack x ++ (pack y ++ t)) ↔
      ¬ Alt V bound k (!b) (pack x ++ t) := by
  induction k <;> intro b t <;> cases b <;> simp [Alt, trim_pack, *]

end OMA.PHComplement

section
open OMA.S_ph_infinite OMA.PHComplement

theorem OMA.solution : OMA.R_ph_infinite_R1.H1 := by
  rintro k L ⟨V, a, b, ⟨M⟩, hV⟩
  refine ⟨_, a, b, ⟨verifier M⟩, fun x => ?_⟩
  have d y := alt_dual V ((a + 1) * (x.length + 1) ^ b) k x y false []
  simp only [List.append_nil, Bool.not_false, ← hV, not_not] at d
  rw [Alt]
  exact ⟨fun h => ⟨List.replicate _ false, List.length_replicate, (d _).2 h⟩,
    fun ⟨y, _, h⟩ => (d y).1 h⟩

end
