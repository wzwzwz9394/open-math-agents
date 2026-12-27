import OMAReductions.R_mo_487119_R1_H2_R1_H2_R3_H2_R1

-- Source: https://mathoverflow.net/questions/487119
-- Credit: @damred

private def walk (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun _ x => x + 1 + Nat.gcd x n)

-- For every odd composite in the range, one of the first 32 steps violates
-- the coprimality condition that a fixed point would satisfy.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem small_walk :
    ∀ i : Fin 301, i.val % 2 = 1 →
      (∃ j : Fin 32, j.val < i.val - 1 ∧
        Nat.gcd (2 * i.val - 1 + walk i.val j.val) (2 * j.val + 1) ≠ 1) ∨
      ∀ j : Fin 301, j.val ∣ i.val → j.val = 1 ∨ j.val = i.val := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_487119_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro n q r hn ho hq hqn _ _ hr hrn _ hne hfix
  have hn' : 0 < n := by omega
  rcases small_walk ⟨n, Nat.lt_succ_of_le hn⟩ ho with ⟨j, hj, hj'⟩ | h
  · exact hj' (OMA.R_mo_487119_R1_H2_R1_H2_R3.walk_coprime
      (n := n) (j := j.val) (walk n) rfl (fun _ => rfl) hn' hfix hj)
  · have hq' : q = 1 ∨ q = n := h ⟨q, Nat.lt_succ_of_le ((Nat.le_of_dvd hn' hqn).trans hn)⟩ hqn
    have hr' : r = 1 ∨ r = n := h ⟨r, Nat.lt_succ_of_le ((Nat.le_of_dvd hn' hrn).trans hn)⟩ hrn
    exact hne ((hr'.resolve_left hr.ne_one).trans (hq'.resolve_left hq.ne_one).symm)
