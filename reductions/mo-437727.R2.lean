import OMAStatements.S_mo_437727

/- Separate two single-step digit questions from the dynamics.
If no prime is hit, after at most five transitions all terms are coprime
to ten. Only the image inside this invariant region remains to study. -/
namespace OMA.R_mo_437727_R2

open OMA.S_mo_437727

/-- An even output comes from a power of two. In the composite case
its last two digits are 22. -/
def H1 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ x.Prime →
    1 < step x ∧ (2 ∣ step x → 4 ∣ x ∧ ¬ 4 ∣ step x)

/-- On odd composite inputs an output divisible by five comes from factors
3 and 5 only. Its last two digits are 35 or 55. If just one 5 occurred,
a 3 was present and the output digit sum is 2 modulo 3. -/
def H2 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ x.Prime → ¬ 2 ∣ x → 5 ∣ step x →
    5 ∣ x ∧ ¬ 25 ∣ step x ∧ (¬ 25 ∣ x → 3 ∣ x ∧ ¬ 3 ∣ step x)

/-- Start one step inside the composite region coprime to ten. -/
def H3 : Prop :=
  ∀ x : ℕ, 1 < x → ¬ x.Prime → ¬ 2 ∣ x → ¬ 5 ∣ x →
    1 < step x → ¬ (step x).Prime → ¬ 2 ∣ step x → ¬ 5 ∣ step x →
    ∃ n : ℕ, (step^[n] (step x)).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_437727.main := by
  intro evenCase fiveCase residual x hx
  by_contra fail
  let a : ℕ → ℕ := fun n => step^[n] x
  have move (n : ℕ) : a (n + 1) = step (a n) := by
    exact Function.iterate_succ_apply' step n x
  have composite (n : ℕ) : ¬ (a n).Prime := fun hp => fail ⟨n, hp⟩
  have lower (n : ℕ) : 1 < a n := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [move n]
      exact (evenCase _ ih (composite n)).1
  have evenStep (n : ℕ) : 2 ∣ a (n + 1) → 4 ∣ a n ∧ ¬ 4 ∣ a (n + 1) := by
    rw [move n]
    exact (evenCase _ (lower n) (composite n)).2
  have oddFrom (n : ℕ) : ¬ 2 ∣ a (n + 2) := by
    intro h
    have four := (evenStep (n + 1) h).1
    exact (evenStep n (dvd_trans (by decide : 2 ∣ 4) four)).2 four
  have lastFive (n : ℕ) (h : 5 ∣ a (n + 3)) :
      5 ∣ a (n + 2) ∧ ¬ 25 ∣ a (n + 3) ∧
        (¬ 25 ∣ a (n + 2) → 3 ∣ a (n + 2) ∧ ¬ 3 ∣ a (n + 3)) := by
    have f := fiveCase _ (lower (n + 2)) (composite (n + 2)) (oddFrom n)
    rw [← move (n + 2)] at f
    exact f h
  have noFive (n : ℕ) : ¬ 5 ∣ a (n + 5) := by
    intro h
    have f := lastFive (n + 2) h
    have g := lastFive (n + 1) f.1
    have k := lastFive n g.1
    exact (g.2.2 k.2.1).2 (f.2.2 g.2.1).1
  have tail : ∃ n : ℕ, (step^[n] (a 6)).Prime := by
    have r := residual _ (lower 5) (composite 5) (oddFrom 3) (noFive 0)
    rw [← move 5] at r
    exact r (lower 6) (composite 6) (oddFrom 4) (noFive 1)
  obtain ⟨n, hp⟩ := tail
  apply fail
  refine ⟨n + 6, ?_⟩
  rw [Function.iterate_add_apply]
  exact hp

end OMA.R_mo_437727_R2
