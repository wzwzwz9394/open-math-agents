-- Credit: @jmillertasirio
-- Credit: @keiichisince1986-bot (statement)
-- Credit: @loopstudioapp (initial reduction)
-- Credit: @Alewawa (parent reduction)
-- Source: https://oeis.org/A235712
import OMAReductions.R_oeis_a235712_R1_H2_R1_H2_R1
import Mathlib
private lemma root {q n : ℕ} [NeZero q] (h : IsSquare (n : ZMod q)) :
    ∃ x : Fin q, x.val*x.val%q = n%q := by
  obtain ⟨r,hr⟩ := h
  refine ⟨⟨r.val, ZMod.val_lt _⟩, ?_⟩
  have := congrArg ZMod.val hr
  simpa [ZMod.val_mul, ZMod.val_natCast] using this.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem finite_check : ∀ q : Fin 301, q.val.Prime → 7 ≤ q.val →
    q.val % 5 = 4 →
    (∃ x : Fin q.val, x.val*x.val%q.val = 2%q.val) →
    (∃ x : Fin q.val, x.val*x.val%q.val = 33%q.val) →
    (∃ x : Fin q.val, x.val*x.val%q.val = 129%q.val) → False := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem goal : ∀ q : ℕ, q.Prime → q ≤ 300 → 7 ≤ q → q % 5 = 4 →
    IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) →
    ∃ a : ℕ, a < q / 2 ∧ jacobiSym (2 ^ a + 1) q = -1 ∧
      (a.Prime ∨ (a + q / 2).Prime) := by
  intro q hp hq h7 h5 h2 h33 h129
  let : NeZero q := ⟨hp.ne_zero⟩
  exact (finite_check ⟨q, by omega⟩ hp h7 h5
    (root h2) (root h33) (root h129)).elim

theorem OMA.solution : OMA.R_oeis_a235712_R1_H2_R1_H2_R1.H1 := goal
