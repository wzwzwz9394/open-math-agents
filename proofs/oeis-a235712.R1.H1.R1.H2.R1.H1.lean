import OMAReductions.R_oeis_a235712_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
private theorem obstruction {q : ℕ} {x : ℕ} (h : IsSquare (x : ZMod q)) :
    jacobiSym (x : ℤ) q ≠ -1 := by
  intro e
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one e
  simpa using h

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_oeis_a235712_R1_H1_R1_H2_R1.H1 := by
  intro q hp hmax hmin hres s t u
  have h2 := obstruction (x := 2) s
  have h33 := obstruction (x := 33) t
  have h129 := obstruction (x := 129) u
  have candidates : ∀ i : Fin 301, let n := i.val; n % 5 = 1 → 7 ≤ n → Nat.Prime n →
      n = 11 ∨ n = 31 ∨ n = 41 ∨ n = 61 ∨ n = 71 ∨ n = 101 ∨ n = 131 ∨ n = 151 ∨ n = 181 ∨ n = 191 ∨ n = 211 ∨ n = 241 ∨ n = 251 ∨ n = 271 ∨ n = 281 := by
    decide +kernel
  rcases candidates ⟨q, by omega⟩ hres hmin hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h2 (by norm_num)).elim
  · exact ⟨11, by decide, by norm_num, Or.inl (by decide)⟩
  · exact (h129 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h33 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h33 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h33 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h33 (by norm_num)).elim
  · exact (h2 (by norm_num)).elim
  · exact (h33 (by norm_num)).elim
  · exact (h129 (by norm_num)).elim
