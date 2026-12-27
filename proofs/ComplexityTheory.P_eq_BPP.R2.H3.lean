import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2

-- Credit: @longvvy
-- Credit: @mcmorrod-web

/-!
# Proof of `OMA.R_ComplexityTheory_P_eq_BPP_R2.H3`

Shows that any polynomial-time decision problem `L : List Bool → Bool` lifts to a polynomial-time
machine computing `(x, y) ↦ L x` by adding two `Bool` preprocessing stacks and three control
phases (`Fin 3`) that decode `delimit (bitEncode x)`, drain `bitEncode y`, and copy `bitEncode x`
into the input stack of the machine for `L`.
-/

open Turing ComplexityTheory Function BitstringEncoding TM2 List

namespace P

abbrev B := List Bool
abbrev O := Option Bool

variable (M : FinTM2) (f : Bool → M.Γ M.k₀)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn k (fun _ => Bool) M.Γ
abbrev St := ∀ k, List (M.Γ k)

def lS : Stmt M.Γ M.Λ M.σ → Stmt (G M) (M.Λ ⊕ Fin 3) (M.σ × O)
  | .push k g q => .push (.inr k) (g ·.1) (lS q)
  | .peek k g q => .peek (.inr k) (fun v o => (g v.1 o, v.2)) (lS q)
  | .pop k g q => .pop (.inr k) (fun v o => (g v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch g q₁ q₂ => .branch (g ·.1) (lS q₁) (lS q₂)
  | .goto g => .goto (.inl <| g ·.1)
  | .halt => .halt

def prg : M.Λ ⊕ Fin 3 → Stmt (G M) (M.Λ ⊕ Fin 3) (M.σ × O)
  | .inl l => lS M (M.m l)
  | .inr 0 => .pop (.inl false) (fun v => (v.1, ·)) <| .branch (·.2 == some true)
      (.pop (.inl false) (fun v => (v.1, ·)) <|
        .push (.inl true) (·.2.getD false) <| .goto fun _ => .inr 0) (.goto fun _ => .inr 1)
  | .inr 1 => .pop (.inl false) (fun v => (v.1, ·)) <|
      .branch (·.2.isSome) (.goto fun _ => .inr 1) (.goto fun _ => .inr 2)
  | .inr 2 => .pop (.inl true) (fun v => (v.1, ·)) <| .branch (·.2.isSome)
      (.push (.inr M.k₀) (f <| ·.2.getD false) <| .goto fun _ => .inr 2) (.goto fun _ => .inl M.main)

def N : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Bool ⊕ M.K, k₀ := .inl false, k₁ := .inr M.k₁, Γ := G M, Λ := M.Λ ⊕ Fin 3,
    main := .inr 0, σ := M.σ × O, initialState := (M.initialState, none),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := prg M f }

abbrev T := flip bind (N M f).step

variable {M f}

def mk (i a : B) (S : St M) : ∀ k : Bool ⊕ M.K, List (G M k)
  | .inl false => i | .inl true => a | .inr k => S k

def lC (c : Cfg M.Γ M.Λ M.σ) : (N M f).Cfg := ⟨c.l.map .inl, (c.var, none), mk [] [] c.stk⟩
def cf (l : Fin 3) (o : O) (i a : B) (S : St M) : (N M f).Cfg :=
  ⟨some (.inr l), (M.initialState, o), mk i a S⟩

variable {i a : B} {S : St M}

@[simp] lemma u0 (v : List (G M (.inl false))) : update (mk i a S) (.inl false) v = mk v a S := by
  funext k; rcases k with (_ | _) | _ <;> rfl

@[simp] lemma u1 (v : List (G M (.inl true))) : update (mk i a S) (.inl true) v = mk i v S := by
  funext k; rcases k with (_ | _) | _ <;> rfl

@[simp] lemma ur (k : M.K) (v : List (G M (.inr k))) :
    update (mk i a S) (.inr k) v = mk i a (update S k v) := by
  funext k'; rcases k' with (_ | _) | k' <;> simp [update, mk]
  split <;> subst_vars <;> rfl

lemma sA (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (S) :
    stepAux (lS M q) (v, none) (mk [] [] S) = lC (f := f) (stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih | pop _ _ _ ih => simp only [lS, stepAux, ur]; exact ih _ _
  | peek _ _ _ ih | load _ _ ih => simp only [lS, stepAux]; exact ih _ _
  | branch g _ _ ih₁ ih₂ => simp only [lS, stepAux, ih₁, ih₂]; cases g v <;> rfl
  | goto | halt => rfl

lemma it_l (n : ℕ) (o : Option (Cfg M.Γ M.Λ M.σ)) :
    (T M f)^[n] (o.map lC) = ((flip bind M.step)^[n] o).map lC :=
  ((Semiconj.iterate_right (fun
    | none | some ⟨none, _, _⟩ => rfl
    | some ⟨some l, v, S⟩ => congrArg some (sA (M.m l) v S).symm) n) o).symm

lemma st1 {n l o i a S} {b c : (N M f).Cfg} (h2 : (T M f)^[n] (some b) = some c)
    (h1 : stepAux (prg M f (.inr l)) (M.initialState, o) (mk i a S) = b) :
    (T M f)^[n + 1] (some (cf l o i a S)) = some c := by
  rw [iterate_succ_apply]; exact (congrArg _ (congrArg some h1)).trans h2

lemma p_run (s r a : B) (o : O) (S) :
    (T M f)^[s.length + 1] (some (cf 0 o (delimit s ++ r) a S)) =
      some (cf 1 (some false) r (s.reverse ++ a) S) := by
  induction s generalizing a o with
  | nil => exact st1 rfl (by simp [prg, stepAux, mk, cf, delimit]; rfl)
  | cons c s ih =>
    simpa [reverse_cons, append_assoc] using
      st1 (ih (c :: a) (some c)) (by simp [prg, stepAux, mk, cf, delimit]; rfl)

lemma r_run (t a : B) (o : O) (S) :
    (T M f)^[t.length + 1] (some (cf 1 o t a S)) = some (cf 2 none [] a S) := by
  induction t generalizing o with
  | nil => exact st1 rfl (by simp [prg, stepAux, mk, cf]; rfl)
  | cons c t ih => exact st1 (ih (some c)) (by simp [prg, stepAux, mk, cf]; rfl)

lemma m_run (a : B) (o : O) (S) :
    (T M f)^[a.length + 1] (some (cf 2 o [] a S)) =
      some (lC ⟨some M.main, M.initialState, update S M.k₀ ((a.map f).reverse ++ S M.k₀)⟩) := by
  induction a generalizing o S with
  | nil => exact st1 rfl (by simp [prg, stepAux, mk, lC]; rfl)
  | cons c a ih =>
    simpa [update_idem, reverse_cons, append_assoc] using
      st1 (ih (some c) (update S M.k₀ (f c :: S M.k₀))) (by simp [prg, stepAux, mk, cf]; rfl)

lemma hhl (s : List (M.Γ M.k₁)) : lC (f := f) (haltList M s) = haltList (N M f) s := by
  simp only [lC, haltList]; congr 1; funext k; rcases k with (_ | _) | k
  · rfl
  · rfl
  · by_cases h : k = M.k₁ <;> [subst h; skip] <;> simp [mk, N, *]; rfl

end P

open P in
theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R2.H3 := fun L ⟨M⟩ =>
  ⟨{ tm := N M.tm M.inputAlphabet.invFun
     inputAlphabet := Equiv.refl Bool
     outputAlphabet := M.outputAlphabet
     time := Polynomial.X + 2 + M.time
     outputsFun := fun p => by
       let s := bitEncode p.1; let t := bitEncode p.2; let f := M.inputAlphabet.invFun
       obtain ⟨⟨k, hk⟩, (hkl : k ≤ M.time.eval s.length)⟩ := M.outputsFun p.1
       refine ⟨⟨k + (s.length + 1) + (t.length + 1) + (s.length + 1), ?_⟩, ?_⟩
       · have hi : initList (N M.tm f) ((toEncoding.encode p).map (Equiv.refl Bool).invFun) =
             cf 0 none (delimit s ++ t) [] (fun _ => []) := by
           simp only [initList, cf]; congr 1; funext k
           rcases k with (_ | _) | _ <;> [exact map_id _; rfl; rfl]
         have hM : update (fun _ => []) M.tm.k₀ (s.map f) = (initList M.tm (s.map f)).stk := by
           funext k; simp only [initList]; split <;> subst_vars <;> simp [update, *]
         change (T M.tm f)^[_] _ = _
         rw [hi, iterate_add_apply, p_run, iterate_add_apply, r_run, append_nil,
           iterate_add_apply, ← length_reverse (as := s), m_run]
         simp only [append_nil, map_reverse, reverse_reverse, hM]
         exact (it_l (f := f) k (some (initList M.tm (s.map f)))).trans <|
           (congrArg (Option.map lC) hk).trans (congrArg some (hhl _))
       · change _ ≤ (Polynomial.X + 2 + M.time).eval (delimit s ++ t).length
         have : M.time.eval s.length ≤ M.time.eval (2 * s.length + 1 + t.length) := by
           simp_rw [Polynomial.eval_eq_sum_range]; gcongr; omega
         simp [length_delimit]; omega }⟩
