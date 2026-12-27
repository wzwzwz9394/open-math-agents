import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2

-- Reduction ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1
-- Credit: @aasper03

/-
Reduce the depth-`k` separation target
`OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2.H2`
by specializing to `k = 2` and using `uniformCNF_iff_alternating` to rewrite the
complement of the depth-2 uniform quantified CNF language directly as `Π₂-SAT`:
given `(hd, bd)` parsed from `x`,
`∀ w₁, w₁.length = hd.length → ∃ w₂, w₂.length = hd.length ∧ evalCNF_unary (w₁ ++ w₂) bd = true`.

The two resulting hypotheses are:
- `H1`: if uniform-width `Π₂-SAT` lies in `Σ₂^P`, then `Σ₂^P` is closed under complement.
- `H2`: second-level Polynomial Hierarchy separation (`Σ₂^P ≠ Π₂^P`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1

open BitstringEncoding ComplexityTheory

/-- If uniform-width `Π₂-SAT` lies in `Σ₂^P`, then `Σ₂^P` is closed under complement. -/
def H1 : Prop :=
  let lk := fun (vs as : List Bool) =>
    List.rec (motive := fun _ => List Bool → Bool) (fun bs => bs.headD false)
      (fun _ _ pr bs => match bs with | [] => false | _ :: r => pr r) vs as
  let fld := fun (c : Bool → Bool → Bool) (om : Bool) (pr : List Bool → Bool) (as : List Bool)
      (ac : Bool) (fl : ℕ) (bs : List Bool) =>
    Nat.rec (motive := fun _ => Bool → List Bool → Bool)
      (fun a b => match b with | [] => a | _ :: _ => om)
      (fun _ pv a b => match b with
        | [] => a
        | _ :: _ => match undelimit b with
          | none => om
          | some (bk, r) => pv (c a (pr (delimit bk ++ as))) r) fl ac bs
  let eCNF := fun (as enc : List Bool) =>
    fld Bool.and false (fun v => match undelimit v with
      | none => false
      | some (cl, a) => fld Bool.or false (fun v' => match undelimit v' with
        | none => false
        | some (lt, a') => match undelimit lt with
          | some (vb, [pos]) => let val := lk vb a'; if pos then val else !val
          | _ => false) a false cl.length cl) as true enc.length enc
  let inS2 := fun (L : DecisionProblem) =>
    ∃ (p₁ : Polynomial ℕ) (V₁ : DecisionProblem),
      (∃ (p₂ : Polynomial ℕ) (V₂ : DecisionProblem), V₂ ∈ P ∧
        ∀ x₁ : List Bool, V₁ x₁ = true ↔
          ∃ w₂ : List Bool, w₂.length ≤ p₂.eval x₁.length ∧ V₂ (delimit x₁ ++ w₂) = false) ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w₁ : List Bool, w₁.length ≤ p₁.eval x.length ∧ V₁ (delimit x ++ w₁) = false
  inS2 (fun x => open Classical in decide (
    let hd : List Bool := match undelimit x with | none => [] | some (h, _) => h
    let bd : List Bool := match undelimit x with | none => [] | some (_, b) => b
    ∀ w₁ : List Bool, w₁.length = hd.length →
      ∃ w₂ : List Bool, w₂.length = hd.length ∧ eCNF (w₁ ++ w₂) bd = true)) →
    ∀ L : DecisionProblem, inS2 L → inS2 (fun x => !L x)

/-- Second-level Polynomial Hierarchy separation: `Σ₂^P ≠ Π₂^P`. -/
def H2 : Prop :=
  let inS2 := fun (L : DecisionProblem) =>
    ∃ (p₁ : Polynomial ℕ) (V₁ : DecisionProblem),
      (∃ (p₂ : Polynomial ℕ) (V₂ : DecisionProblem), V₂ ∈ P ∧
        ∀ x₁ : List Bool, V₁ x₁ = true ↔
          ∃ w₂ : List Bool, w₂.length ≤ p₂.eval x₁.length ∧ V₂ (delimit x₁ ++ w₂) = false) ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w₁ : List Bool, w₁.length ≤ p₁.eval x.length ∧ V₁ (delimit x ++ w₁) = false
  ∃ L : DecisionProblem, inS2 L ∧ ¬ inS2 (fun x => !L x)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2
  classical
  refine ⟨2, le_rfl, ?_⟩
  intro hMem
  rcases h2 with ⟨L, hL, hNotL⟩
  apply hNotL
  apply h1 ?_ L hL
  have hEq :
      (fun x : List Bool => open Classical in decide (
        let hd : List Bool := match undelimit x with | none => [] | some (h, _) => h
        let bd : List Bool := match undelimit x with | none => [] | some (_, b) => b
        ∀ w₁ : List Bool, w₁.length = hd.length →
          ∃ w₂ : List Bool, w₂.length = hd.length ∧
            (let lk := fun (vs as : List Bool) =>
              List.rec (motive := fun _ => List Bool → Bool) (fun bs => bs.headD false)
                (fun _ _ pr bs => match bs with | [] => false | _ :: r => pr r) vs as
            let fld := fun (c : Bool → Bool → Bool) (om : Bool) (pr : List Bool → Bool) (as : List Bool)
                (ac : Bool) (fl : ℕ) (bs : List Bool) =>
              Nat.rec (motive := fun _ => Bool → List Bool → Bool)
                (fun a b => match b with | [] => a | _ :: _ => om)
                (fun _ pv a b => match b with
                  | [] => a
                  | _ :: _ => match undelimit b with
                    | none => om
                    | some (bk, r) => pv (c a (pr (delimit bk ++ as))) r) fl ac bs
            fld Bool.and false (fun v => match undelimit v with
              | none => false
              | some (cl, a) => fld Bool.or false (fun v' => match undelimit v' with
                | none => false
                | some (lt, a') => match undelimit lt with
                  | some (vb, [pos]) => let val := lk vb a'; if pos then val else !val
                  | _ => false) a false cl.length cl) (w₁ ++ w₂) true bd.length bd) = true)) =
      (fun x : List Bool => open Classical in decide (¬ (
        ∃ w₁ : List Bool, w₁.length = (match undelimit x with | none => [] | some (h, _) => h).length ∧
          ∀ w₂ : List Bool, w₂.length = (match undelimit x with | none => [] | some (h, _) => h).length →
            (let lk := fun (vs as : List Bool) =>
              List.rec (motive := fun _ => List Bool → Bool) (fun bs => bs.headD false)
                (fun _ _ pr bs => match bs with | [] => false | _ :: r => pr r) vs as
            let fld := fun (c : Bool → Bool → Bool) (om : Bool) (pr : List Bool → Bool) (as : List Bool)
                (ac : Bool) (fl : ℕ) (bs : List Bool) =>
              Nat.rec (motive := fun _ => Bool → List Bool → Bool)
                (fun a b => match b with | [] => a | _ :: _ => om)
                (fun _ pv a b => match b with
                  | [] => a
                  | _ :: _ => match undelimit b with
                    | none => om
                    | some (bk, r) => pv (c a (pr (delimit bk ++ as))) r) fl ac bs
            fld Bool.and false (fun v => match undelimit v with
              | none => false
              | some (cl, a) => fld Bool.or false (fun v' => match undelimit v' with
                | none => false
                | some (lt, a') => match undelimit lt with
                  | some (vb, [pos]) => let val := lk vb a'; if pos then val else !val
                  | _ => false) a false cl.length cl) (w₁ ++ w₂) true
              (match undelimit x with | none => [] | some (_, b) => b).length
              (match undelimit x with | none => [] | some (_, b) => b)) = false))) := by
    funext x
    classical
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    constructor
    · intro h hex
      obtain ⟨w₁, hw₁, hall⟩ := hex
      obtain ⟨w₂, hw₂, htrue⟩ := h w₁ hw₁
      have hfalse := hall w₂ hw₂
      rw [htrue] at hfalse
      contradiction
    · intro h w₁ hw₁
      push Not at h
      obtain ⟨w₂, hw₂, hne⟩ := h w₁ hw₁
      exact ⟨w₂, hw₂, by simpa using hne⟩
  have hmem2 :
      (∃ (p₁ : Polynomial ℕ) (V₁ : DecisionProblem),
        (∃ (p₂ : Polynomial ℕ) (V₂ : DecisionProblem), V₂ ∈ P ∧
          ∀ x₁ : List Bool, V₁ x₁ = true ↔
            ∃ w₂ : List Bool, w₂.length ≤ p₂.eval x₁.length ∧ V₂ (delimit x₁ ++ w₂) = false) ∧
        ∀ x : List Bool,
          (open Classical in decide (¬ (
            ∃ w₁ : List Bool, w₁.length = (match undelimit x with | none => [] | some (h, _) => h).length ∧
              ∀ w₂ : List Bool, w₂.length = (match undelimit x with | none => [] | some (h, _) => h).length →
                (let lk := fun (vs as : List Bool) =>
                  List.rec (motive := fun _ => List Bool → Bool) (fun bs => bs.headD false)
                    (fun _ _ pr bs => match bs with | [] => false | _ :: r => pr r) vs as
                let fld := fun (c : Bool → Bool → Bool) (om : Bool) (pr : List Bool → Bool) (as : List Bool)
                    (ac : Bool) (fl : ℕ) (bs : List Bool) =>
                  Nat.rec (motive := fun _ => Bool → List Bool → Bool)
                    (fun a b => match b with | [] => a | _ :: _ => om)
                    (fun _ pv a b => match b with
                      | [] => a
                      | _ :: _ => match undelimit b with
                        | none => om
                        | some (bk, r) => pv (c a (pr (delimit bk ++ as))) r) fl ac bs
                fld Bool.and false (fun v => match undelimit v with
                  | none => false
                  | some (cl, a) => fld Bool.or false (fun v' => match undelimit v' with
                    | none => false
                    | some (lt, a') => match undelimit lt with
                      | some (vb, [pos]) => let val := lk vb a'; if pos then val else !val
                      | _ => false) a false cl.length cl) (w₁ ++ w₂) true
                  (match undelimit x with | none => [] | some (_, b) => b).length
                  (match undelimit x with | none => [] | some (_, b) => b)) = false))) = true ↔
          ∃ w₁ : List Bool, w₁.length ≤ p₁.eval x.length ∧ V₁ (delimit x ++ w₁) = false) := by
    obtain ⟨p₁, V₁, ⟨p₂, V₂, hP, hV₁⟩, hLmem⟩ := hMem
    refine ⟨p₁, V₁, ⟨p₂, V₂, hP, hV₁⟩, fun x => ?_⟩
    rw [← hLmem x]
    have hiff := OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2.uniformCNF_iff_alternating 2 x
    simp only [Bool.not_eq_true', decide_eq_true_iff]
    refine Iff.trans ?_ (not_congr hiff).symm |>.trans decide_eq_false_iff_not.symm
    simp only [List.replicate_succ, List.replicate_zero]
    apply not_congr
    refine exists_congr fun w₁ => and_congr_right fun _ =>
      forall_congr' fun w₂ => imp_congr_right fun _ => ?_
    change (_ = false) ↔ ((!_) = true)
    rw [List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil]
    simp only [Bool.not_eq_true', Bool.eq_false_iff, Bool.not_not]
    rfl
  rw [hEq]
  exact hmem2

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1
