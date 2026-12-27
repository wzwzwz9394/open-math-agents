import OMAStatements.S_oeis_a326664
import Mathlib

open OMA.S_oeis_a326664 Finset

theorem M {U v} (h : 0 < v ∧ v ∉ U) (_ : ∀ x < v, 0 < x → x ∈ U) : leastNew U = v :=
  IsLeast.csInf_eq ⟨h, fun x y => by grind⟩

def S n (U : Finset ℕ) t := ∀ x, 0 < x → (x ∈ U ↔ x ≤ 2 * t + t / 4 ∨ x < 9 * n ∧ c ((x + 8) / 9) = x) ∧ (x ≤ n → c x + 1 = 9 * x ∨ c x + 2 = 9 * x)

theorem Q {n U t} (h : S n U t) (_ : t < 3 * n + 3) : ∃ v V, pair U = (v, 2 * (t + 1) + (t + 1) / 4, V) ∧ (v = 2 * t + 1 + t / 4 ∨ t % 4 = 3 ∧ v = 2 * t + 2 + t / 4) ∧ S n V (t + 1) := by
  have := (h (t / 4 + 1) (by simp)).2
  have k x g := (h x g).1
  obtain ⟨v, _⟩ : ∃ v, v = if t % 4 = 3 then (9 * t + 3) / 2 - c (t / 4 + 1) else 2 * t + 1 + t / 4 := ⟨_, rfl⟩
  have a : leastNew U = v := M (by grind) (by grind)
  have b : leastNew (insert v U) = 2 * (t + 1) + (t + 1) / 4 := M (by grind) (by grind)
  simp only [pair, a, b]
  refine ⟨_, _, rfl, by grind, fun x i => ⟨by grind [k x], (h x i).2⟩⟩

theorem I (n : ℕ) : S n (state n).2.2.2 (3 * n) ∧ ∀ i, i ≤ 3 * n → (state n).1 i = 2 * i - 1 + (i - 1) / 4 ∨ i % 4 = 0 ∧ (state n).1 i = 2 * i + (i - 1) / 4 := by
  induction n with
  | zero => grind [S, state]
  | succ n h =>
    obtain ⟨_, _, p, _, s⟩ := Q h.1 (by omega)
    obtain ⟨_, _, q, _, s⟩ := Q s (by omega)
    obtain ⟨_, _, r, _, s⟩ := Q s (by omega)
    have g : c (n + 1) = (state (n + 1)).2.2.1 := rfl
    simp [state, Function.update_apply, p, q, r] at g ⊢
    have : c (n + 1) + 1 = 9 * (n + 1) ∨ c (n + 1) + 2 = 9 * (n + 1) := by
      grind [h.2 (n + 1)]
    exact ⟨fun x _ => by
      have := s x
      have := s ((x + 8) / 9)
      grind, fun i _ => by grind [h.2 i]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a326664.main := fun n h => ((I n).1 n h).2 le_rfl
