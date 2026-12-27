import OMAReductions.R_oeis_a023193_R1_H1_R1
import Mathlib

open OMA.S_oeis_a023193

private lemma primeCounting_step (x : ℕ) :
    Nat.primeCounting (x + 1) - Nat.primeCounting x = if (x + 1).Prime then 1 else 0 := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a023193_R1_H1_R1.H1 := by
  intro n hn
  subst hn
  have ha1 : a 1 = 1 := by
    unfold a
    have hset :
        {k : ℕ | ∃ B : Finset ℕ, B ⊆ Finset.range 1 ∧ 0 ∈ B ∧ B.card = k ∧ Admissible B} = {1} := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨B, hsub, h0, hcard, _⟩
        have hle : B.card ≤ (Finset.range 1).card := Finset.card_le_card hsub
        have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨0, h0⟩
        simp at hle
        omega
      · rintro rfl
        refine ⟨{0}, by decide, by simp, by simp, ?_⟩
        intro p hp
        refine ⟨1, ?_⟩
        intro b hb
        simp only [Finset.mem_singleton] at hb
        subst hb
        rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt]
        omega
    rw [hset, csSup_singleton]
  rw [ha1]
  simp only [Set.mem_setOf_eq]
  have hinf_pr : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOf_prime
  let f : ℕ → ℕ := fun p => p - 1
  have hinj : Set.InjOn f {p : ℕ | p.Prime} := by
    intro p hp q hq hfq
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hq1 : 1 ≤ q := hq.one_lt.le
    dsimp [f] at hfq
    omega
  have hsub : f '' {p : ℕ | p.Prime} ⊆
      {x : ℕ | 1 ≤ Nat.primeCounting (x + 1) - Nat.primeCounting x} := by
    rintro x ⟨p, hp, rfl⟩
    dsimp [f]
    change 1 ≤ Nat.primeCounting (p - 1 + 1) - Nat.primeCounting (p - 1)
    rw [primeCounting_step (p - 1)]
    have hp' : p.Prime := hp
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp'.one_lt.le
    rw [hp1, if_pos hp']
  exact (hinf_pr.image hinj).mono hsub
