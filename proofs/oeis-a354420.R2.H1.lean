-- Credit: @benfavre
-- Credit: @longvvy
import OMAReductions.R_oeis_a354420_R2

open OMA.S_oeis_a354420

private def Fits (a b c : ℕ) : Prop :=
  1 < Nat.gcd c a ∧ c &&& a ≠ 0 ∧ Nat.gcd c b = 1 ∧ c &&& b = 0

-- Adding a multiple of both a and b preserves both gcds. The power of two
-- keeps all bits visible to either mask unchanged and clears the history bound.
private def extendPair (B a b : ℕ) : ℕ := a + 2 ^ (B + a + b) * (a * b)

private theorem extendPair_spec (B a b : ℕ) (ha : 1 < a) (hb : 1 < b)
    (hg : Nat.gcd b a = 1) (hz : b &&& a = 0) :
    max B b < extendPair B a b ∧ Fits a b (extendPair B a b) := by
  let k := B + a + b
  have hk : B + a + b < 2 ^ k := Nat.lt_two_pow_self
  have ha' : a < 2 ^ k := by omega
  have bits (x : ℕ) (hx : x < 2 ^ k) : extendPair B a b &&& x = a &&& x := by
    have hmod : extendPair B a b % 2 ^ k = a :=
      (Nat.add_mul_mod_self_left a (2 ^ k) (a * b)).trans (Nat.mod_eq_of_lt ha')
    rw [← Nat.mod_eq_of_lt (Nat.and_lt_two_pow (extendPair B a b) hx),
      Nat.and_mod_two_pow, hmod, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hmul := Nat.le_mul_of_pos_right (2 ^ k) (Nat.mul_pos (show 0 < a by omega)
      (show 0 < b by omega))
    change max B b < a + 2 ^ k * (a * b)
    omega
  · rw [Nat.gcd_eq_right_iff_dvd.mpr (show a ∣ extendPair B a b from
      dvd_add dvd_rfl (dvd_mul_of_dvd_right (dvd_mul_right a b) _))]
    exact ha
  · rw [bits a ha', Nat.and_self]
    omega
  · unfold extendPair
    rw [← Nat.mul_assoc, Nat.gcd_add_mul_right_left, Nat.gcd_comm, hg]
  · rw [bits b (by omega), Nat.and_comm, hz]

theorem OMA.solution : OMA.R_oeis_a354420_R2.H1 := by
  intro s hs i m hi hm fresh hg ha hc hz
  let B := (Finset.range (i + 2)).sup s
  let u : ℕ → ℕ := Nat.twoStepInduction (motive := fun _ => ℕ) (s 0) (s 1)
    (fun n a b => if n < i then s (n + 2) else if n = i then m else extendPair B a b)
  have recu (n : ℕ) : u (n + 2) =
      if n < i then s (n + 2) else if n = i then m else extendPair B (u n) (u (n + 1)) := by
    simp only [u, Nat.twoStepInduction]
  have agree (j : ℕ) (hj : j < i + 2) : u j = s j := by
    match j with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rw [recu, if_pos (show n < i by omega)]
  have value : u (i + 2) = m := by rw [recu, if_neg (lt_irrefl i), if_pos rfl]
  have hlast : 1 < s (i + 1) := by
    have h := (hs.2.2 (i + 3) (by omega)).1
    rw [show i + 3 - 2 = i + 1 by omega] at h
    exact h.trans_le (Nat.gcd_le_right _ (hs.1 _))
  -- At each step, max B (u (n + 2)) bounds the entire history, including m.
  have tail (n : ℕ) (hn : i ≤ n) :
      1 < u (n + 1) ∧ 1 < u (n + 2) ∧ Fits (u n) (u (n + 1)) (u (n + 2)) ∧
      ∀ j < n + 2, u j ≠ u (n + 2) ∧ u j ≤ max B (u (n + 2)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [value, agree i (by omega), agree (i + 1) (by omega)]
      refine ⟨hlast, hm, ⟨hg, ha, hc, hz⟩, ?_⟩
      intro j hj
      rw [agree j hj]
      exact ⟨fresh j hj, le_max_of_le_left (Finset.le_sup (f := s) (Finset.mem_range.mpr hj))⟩
    | succ n hn ih =>
      obtain ⟨h₁, h₂, fit, past⟩ := ih
      obtain ⟨hlt, hfit⟩ := extendPair_spec B _ _ h₁ h₂ fit.2.2.1 fit.2.2.2
      rw [recu (n + 1), if_neg (by omega), if_neg (by omega)]
      refine ⟨h₂, h₂.trans_le ((le_max_right _ _).trans hlt.le), hfit, ?_⟩
      intro j hj
      have hle : u j ≤ max B (u (n + 2)) := by
        rcases lt_or_eq_of_le (show j ≤ n + 2 by omega) with h | rfl
        · exact (past j h).2
        · exact le_max_right _ _
      exact ⟨(hle.trans_lt hlt).ne, le_max_of_le_right (hle.trans hlt.le)⟩
  have validAt (n : ℕ) : 0 < u n ∧ (∀ j < n, u j ≠ u n) ∧
      (3 ≤ n → Fits (u (n - 2)) (u (n - 1)) (u n)) := by
    by_cases hn : n < i + 2
    · rw [agree n hn, agree (n - 2) (by omega), agree (n - 1) (by omega)]
      refine ⟨hs.1 n, ?_, hs.2.2 n⟩
      intro j hj
      rw [agree j (hj.trans hn)]
      exact hs.2.1.ne hj.ne
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
      obtain ⟨_, hp, fit, past⟩ := tail k (by omega)
      exact ⟨by omega, fun j hj => (past j hj).1, fun _ => fit⟩
  refine ⟨u, ⟨fun n => (validAt n).1, ?_, fun n => (validAt n).2.2⟩, agree, value⟩
  intro j k he
  exact le_antisymm (le_of_not_gt fun h => (validAt j).2.1 k h he.symm)
    (le_of_not_gt fun h => (validAt k).2.1 j h he)
