import OMAReductions.R_oeis_a263171_R1_H2_R1


private lemma count_prime_step {a b : ℕ} (ha : a.Prime) (hab : a < b)
    (hgap : ∀ k : ℕ, a < k → k < b → ¬ k.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have hrec : ∀ t : ℕ, (∀ k : ℕ, a < k → k < a + 1 + t → ¬ k.Prime) →
      Nat.count Nat.Prime (a + 1 + t) = Nat.count Nat.Prime a + 1 := by
    intro t
    induction t with
    | zero =>
        intro _
        simp [Nat.count_succ, ha]
    | succ s ih =>
        intro hg
        have hcomp : ¬ (a + 1 + s).Prime := hg (a + 1 + s) (by omega) (by omega)
        rw [show a + 1 + (s + 1) = (a + 1 + s) + 1 by omega, Nat.count_succ, if_neg hcomp, add_zero]
        exact ih (fun k hk1 hk2 => hg k hk1 (by omega))
  rw [hd] at hgap ⊢
  simpa [Nat.add_assoc] using hrec d (by simpa [Nat.add_assoc] using hgap)

theorem OMA.solution : OMA.R_oeis_a263171_R1_H2_R1.H1 := by
  intro n p m hn1 hp5 hm1 hp0 hp1 hp2 hp3 hg1 hg2 hg3
  set i := Nat.count Nat.Prime p
  have hi1 : 1 ≤ i := by
    have h2 : Nat.count Nat.Prime 3 ≤ Nat.count Nat.Prime p :=
      Nat.count_monotone Nat.Prime (by omega)
    have h3 : Nat.count Nat.Prime 3 = 1 := by decide
    omega
  have hc1 : Nat.count Nat.Prime (p + 2 * m) = i + 1 :=
    count_prime_step hp0 (by omega) hg1
  have hc2 : Nat.count Nat.Prime (p + 2 * m + 2 * n) = i + 2 := by
    rw [count_prime_step hp1 (by omega) hg2, hc1]
  have hc3 : Nat.count Nat.Prime (p + 4 * m + 2 * n) = i + 3 := by
    rw [count_prime_step hp2 (by omega) hg3, hc2]
  have hn_i0 : Nat.nth Nat.Prime i = p := Nat.nth_count hp0
  have hn_i1 : Nat.nth Nat.Prime (i + 1) = p + 2 * m := by
    rw [← hc1]; exact Nat.nth_count hp1
  have hn_i2 : Nat.nth Nat.Prime (i + 2) = p + 2 * m + 2 * n := by
    rw [← hc2]; exact Nat.nth_count hp2
  have hn_i3 : Nat.nth Nat.Prime (i + 3) = p + 4 * m + 2 * n := by
    rw [← hc3]; exact Nat.nth_count hp3
  refine ⟨i, hi1, ?_, ?_⟩ <;> omega

