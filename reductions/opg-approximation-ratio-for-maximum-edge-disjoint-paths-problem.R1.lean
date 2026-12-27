import OMAStatements.S_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem

/-!
# Gap-Reduction / TM2-Composition Decomposition of Planar Edge-Disjoint Paths Inapproximability

Decomposes the `2^(c * sqrt(log n))` planar edge-disjoint paths (EDP) inapproximability statement
into two clean, decoupled obligations:
- `H1`: Existence of a quasipolynomial-time deterministic gap reduction from `CNF` satisfiability
  to simple planar EDP instances `(red φ)` with integer completeness/soundness thresholds `S φ < T φ`
  separated by `2^(c * sqrt(log (red φ).vertices)) * S φ < T φ`.
- `H2`: Quasipolynomial-time `TM2` composition of any quasipolynomial-time reduction `(red, S)`
  with any polynomial-time routing algorithm `answer : Input → Routing`, deciding the pure-`ℕ`
  threshold predicate `S φ < (answer (red φ)).length`.
-/

namespace OMA.R_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem_R1

open OMA.S_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem

/-- Quasipolynomial-time gap reduction from `CNF` satisfiability to simple planar EDP with
completeness threshold `T φ` and soundness threshold `S φ` separated by the `2^(c * sqrt(log n))`
approximation factor. -/
def H1 : Prop :=
  ∃ (c : ℝ) (red : CNF → Input) (S T : CNF → ℕ)
    (redMachine : Turing.TM2ComputableAux Alphabet Alphabet) (C₁ : ℕ),
    0 < c ∧ 0 < C₁ ∧
    ∀ φ : CNF,
      let word := encodeCNF φ
      let size := word.length + 2
      let outWord := encodeNat (S φ) ++ encodeInput (red φ)
      2 ≤ (red φ).vertices ∧
      PlanarSimple (red φ) ∧
      (∀ e ∈ (red φ).demands, e.1 ≠ e.2) ∧
      Real.rpow 2 (c * Real.sqrt (Real.log ((red φ).vertices : ℝ))) * (S φ : ℝ) < (T φ : ℝ) ∧
      (Satisfiable φ → ∃ R : Routing, Feasible (red φ) R ∧ T φ ≤ R.length) ∧
      (¬ Satisfiable φ → ∀ R : Routing, Feasible (red φ) R → R.length ≤ S φ) ∧
      Nonempty (Turing.TM2OutputsInTime redMachine.tm
        (word.map redMachine.inputAlphabet.symm)
        (some (outWord.map redMachine.outputAlphabet.symm))
        (size ^ (C₁ * (Nat.log 2 size + 1))))

/-- Quasipolynomial-time `TM2` composition of a quasipolynomial-time gap reduction `(red, S)` with
a polynomial-time planar-EDP routing algorithm `answer`, deciding `S φ < (answer (red φ)).length`. -/
def H2 : Prop :=
  ∀ (red : CNF → Input) (S : CNF → ℕ)
    (redMachine : Turing.TM2ComputableAux Alphabet Alphabet) (C₁ : ℕ),
    0 < C₁ →
    (∀ φ : CNF,
      let word := encodeCNF φ
      let size := word.length + 2
      let outWord := encodeNat (S φ) ++ encodeInput (red φ)
      Nonempty (Turing.TM2OutputsInTime redMachine.tm
        (word.map redMachine.inputAlphabet.symm)
        (some (outWord.map redMachine.outputAlphabet.symm))
        (size ^ (C₁ * (Nat.log 2 size + 1))))) →
    ∀ answer : Input → Routing,
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeRouting answer) →
      ∃ (machine : Turing.TM2ComputableAux Alphabet Bool) (C : ℕ), 0 < C ∧
        ∀ φ : CNF,
          let word := encodeCNF φ
          let size := word.length + 2
          let b : Bool := decide (S φ < (answer (red φ)).length)
          Nonempty (Turing.TM2OutputsInTime machine.tm
            (word.map machine.inputAlphabet.symm)
            (some ([b].map machine.outputAlphabet.symm))
            (size ^ (C * (Nat.log 2 size + 1))))

theorem main :
    H1 → H2 →
      type_of% @OMA.S_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem.main := by
  intro h1 h2
  obtain ⟨c, red, S, T, redMachine, C₁, hc, hC₁, hspec⟩ := h1
  refine ⟨c, hc, fun happrox => ?_⟩
  obtain ⟨answer, hpoly, hfeas⟩ := happrox
  obtain ⟨machine, C, hC, htime⟩ :=
    h2 red S redMachine C₁ hC₁ (fun φ => (hspec φ).2.2.2.2.2.2) answer hpoly
  refine ⟨fun φ => decide (S φ < (answer (red φ)).length), machine, C, hC, fun φ => ?_⟩
  refine ⟨?_, htime φ⟩
  obtain ⟨hvert, hplan, hdem, hgap, hcomp, hsound, _⟩ := hspec φ
  obtain ⟨hA_feas, hA_opt⟩ := hfeas (red φ) hvert hplan hdem
  rw [decide_eq_true_iff]
  constructor
  · intro hlt
    by_contra hnsat
    have hle : (answer (red φ)).length ≤ S φ := hsound hnsat (answer (red φ)) hA_feas
    omega
  · intro hsat
    obtain ⟨R, hR_feas, hRT⟩ := hcomp hsat
    have hopt := hA_opt R hR_feas
    by_contra hnot
    have hle : (answer (red φ)).length ≤ S φ := by omega
    have hfac_nonneg :
        0 ≤ Real.rpow 2 (c * Real.sqrt (Real.log ((red φ).vertices : ℝ))) :=
      Real.rpow_nonneg (by norm_num) _
    have hT_le : (T φ : ℝ) ≤ (R.length : ℝ) := by exact_mod_cast hRT
    have hlen_le : ((answer (red φ)).length : ℝ) ≤ (S φ : ℝ) := by exact_mod_cast hle
    have hmul :
        Real.rpow 2 (c * Real.sqrt (Real.log ((red φ).vertices : ℝ))) *
            ((answer (red φ)).length : ℝ) ≤
          Real.rpow 2 (c * Real.sqrt (Real.log ((red φ).vertices : ℝ))) * (S φ : ℝ) :=
      mul_le_mul_of_nonneg_left hlen_le hfac_nonneg
    linarith

end OMA.R_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem_R1
