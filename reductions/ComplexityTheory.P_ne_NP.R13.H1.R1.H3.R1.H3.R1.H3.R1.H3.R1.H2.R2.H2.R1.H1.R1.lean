import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1

-- Reduction ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.R2.H2.R1.H1.R1
-- Credit: @aasper03

/-
Reduce `OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1.H1`
(if uniform-width `Π₂-SAT` lies in `Σ₂^P`, then `Σ₂^P` is closed under complement)
to the two standard ingredients of a `Π₂^P`-completeness transfer:

- `H1`: every `co-Σ₂^P` language many-one reduces in polynomial time to
  uniform-width `Π₂-SAT` (the level-2 Cook–Levin / alternating-TM reduction).
- `H2`: `Σ₂^P` (`inS2`) is closed under polynomial-time many-one reductions.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1_H1_R1

open BitstringEncoding ComplexityTheory

/-- Every `co-Σ₂^P` language many-one reduces in polynomial time to uniform-width `Π₂-SAT`. -/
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
  ∀ L : DecisionProblem, inS2 L →
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      ∀ x : List Bool, (!L x) = open Classical in decide (
        let hd : List Bool := match undelimit (f x) with | none => [] | some (h, _) => h
        let bd : List Bool := match undelimit (f x) with | none => [] | some (_, b) => b
        ∀ w₁ : List Bool, w₁.length = hd.length →
          ∃ w₂ : List Bool, w₂.length = hd.length ∧ eCNF (w₁ ++ w₂) bd = true)

/-- `Σ₂^P` (`inS2`) is closed under polynomial-time many-one reductions. -/
def H2 : Prop :=
  let inS2 := fun (L : DecisionProblem) =>
    ∃ (p₁ : Polynomial ℕ) (V₁ : DecisionProblem),
      (∃ (p₂ : Polynomial ℕ) (V₂ : DecisionProblem), V₂ ∈ P ∧
        ∀ x₁ : List Bool, V₁ x₁ = true ↔
          ∃ w₂ : List Bool, w₂.length ≤ p₂.eval x₁.length ∧ V₂ (delimit x₁ ++ w₂) = false) ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w₁ : List Bool, w₁.length ≤ p₁.eval x.length ∧ V₁ (delimit x ++ w₁) = false
  ∀ (A : DecisionProblem) (f : List Bool → List Bool),
    inS2 A → IsPolyTime f → inS2 (fun x => A (f x))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 hSat L hL
  obtain ⟨f, hf, hEq⟩ := h1 L hL
  have hFun : (fun x => !L x) =
      (fun x => (fun y => open Classical in decide (
        let hd : List Bool := match undelimit y with | none => [] | some (h, _) => h
        let bd : List Bool := match undelimit y with | none => [] | some (_, b) => b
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
                  | _ => false) a false cl.length cl) (w₁ ++ w₂) true bd.length bd) = true)) (f x)) :=
    funext hEq
  rw [hFun]
  exact h2 _ f hSat hf

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R2_H2_R1_H1_R1
