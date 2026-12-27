import OMAReductions.R_oeis_a339624_R1_H2_R2_H2_R1

-- Step oeis-a339624.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a339624.R1.H2.R2.H2.R1
-- Credit: @MattGaiser
-- H1 := ∀ x e : ℕ, x ≤ 300 → 1 < x → (e = 6 ∨ e = 8 ∨ e = 9) →     Odd (Nat.digits 10 (x ^ e)).length → ¬ Pal (x ^ e)

open OMA.S_oeis_a339624

private def decimal : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => if x = 0 then [] else x % 10 :: decimal n (x / 10)

private lemma decimal_eq (n x : ℕ) (h : x < 10^n) : decimal n x = Nat.digits 10 x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simp at h; omega
    simp [this, decimal]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, decimal]
    rw [decimal, if_neg hx, Nat.digits_eq_cons_digits_div (by decide) hx, ih]
    rw [pow_succ] at h
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr h

private theorem verified : ∀ i : Fin 299,
    (decimal 23 ((i.val+2)^6)).reverse ≠ decimal 23 ((i.val+2)^6) ∧
    (decimal 23 ((i.val+2)^8)).reverse ≠ decimal 23 ((i.val+2)^8) ∧
    (decimal 23 ((i.val+2)^9)).reverse ≠ decimal 23 ((i.val+2)^9) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R2_H2_R1.H1 := by
  intro x e hx hx' he _ hp
  let i : Fin 299 := ⟨x-2, by omega⟩
  have h := verified i
  rw [show i.val + 2 = x by dsimp [i]; omega] at h
  have hb : x^e < 10^23 := by
    have h1 : x^e ≤ 300^9 :=
      (Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact h1.trans_lt (by decide)
  unfold Pal at hp
  rw [← decimal_eq 23 _ hb] at hp
  rcases he with rfl|rfl|rfl
  · exact h.1 hp
  · exact h.2.1 hp
  · exact h.2.2 hp
