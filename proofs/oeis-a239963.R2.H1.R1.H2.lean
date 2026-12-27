import OMAReductions.R_oeis_a239963_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Paper proof from the conductor: take k = the least quadratic nonresidue n.

namespace OMA239963R2H1R1H2

theorem sq_of_mul {F : Type*} [Field F] {a b : F} (hb : IsSquare b) (hb0 : b ≠ 0)
    (hab : IsSquare (a * b)) : IsSquare a := by
  obtain ⟨d, hd⟩ := hb
  obtain ⟨c, hc⟩ := hab
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hb0 hd
  refine ⟨c / d, ?_⟩
  have : a = a * b / b := by field_simp
  rw [this, hc, hd]
  field_simp

theorem cast_ne_zero {p m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

theorem main (p r : ℕ) (h300 : 300 < p) (hp : p.Prime) (hr : r.Prime) (hpr : p = 2*r+1)
    (h8 : p % 8 = 7) :
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧
      ¬ IsSquare ((k * (k + 1) / 2 : ℕ) : ZMod p) ∧ ((k * (k + 1) / 2 : ℕ) : ZMod p) ≠ -1 := by
  have := Fact.mk hp
  have h2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr h8)
  have hm1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hex : ∃ n : ℕ, ¬ IsSquare ((n : ℕ) : ZMod p) := by
    refine ⟨p - 1, ?_⟩
    have : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    rw [this]; exact hm1
  classical
  let n := Nat.find hex
  have hn : ¬ IsSquare ((n : ℕ) : ZMod p) := Nat.find_spec hex
  have hmin : ∀ m < n, IsSquare ((m : ℕ) : ZMod p) := by
    intro m hm
    have := Nat.find_min hex hm
    simpa using this
  have hnp : n < p := by
    have : n ≤ p - 1 := Nat.find_min' hex (by
      have : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
      rw [this]; exact hm1)
    omega
  clear_value n
  have hn0 : n ≠ 0 := by
    intro h; apply hn; rw [h]; simp
  have hn1 : n ≠ 1 := by
    intro h; apply hn; rw [h]; simp
  have hn2 : n ≠ 2 := by
    intro h; apply hn; rw [h]; exact_mod_cast h2
  -- (a) n is odd
  obtain ⟨a, ha⟩ : ∃ a, n = 2 * a + 1 := by
    rcases Nat.even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩
    · exfalso
      apply hn
      have : ((n : ℕ) : ZMod p) = 2 * (a : ZMod p) := by rw [ha]; push_cast; ring
      rw [this]
      exact h2.mul (hmin a (by omega))
    · exact ⟨a, ha⟩
  have ha1 : 1 ≤ a := by omega
  have hT : n * (n + 1) / 2 = (2 * a + 1) * (a + 1) := by
    rw [ha, show (2 * a + 1) * (2 * a + 1 + 1) = (2 * a + 1) * (a + 1) * 2 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  have hnz : ∀ m, 0 < m → m < p → ((m : ℕ) : ZMod p) ≠ 0 := fun m h0 hm => cast_ne_zero h0 hm
  -- (c) bound
  have hlt : (2 * a + 1) * (a + 1) < p := by
    set q := p / n
    set s := p % n
    have hdiv : n * q + s = p := Nat.div_add_mod p n
    have hs : s < n := Nat.mod_lt _ (by omega)
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · exfalso
        have hd : n ∣ p := Nat.dvd_of_mod_eq_zero h
        rcases hp.eq_one_or_self_of_dvd n hd with h' | h' <;> omega
      · exact h
    have hq : 2 * a ≤ q := by
      by_contra hcon
      push Not at hcon
      -- m = q + 1 < n
      have hsq : IsSquare (((n - s : ℕ) : ℕ) : ZMod p) := hmin (n - s) (by omega)
      have hcast : (((n - s : ℕ) : ℕ) : ZMod p) = ((q + 1 : ℕ) : ZMod p) * ((n : ℕ) : ZMod p) := by
        have e : (q + 1) * n = (n - s) + p := by
          have : n * q + n = (n - s) + (n * q + s) := by omega
          rw [hdiv] at this; rw [← this]; ring
        rw [← Nat.cast_mul, e]; push_cast; rw [ZMod.natCast_self]; ring
      rw [hcast, mul_comm] at hsq
      apply hn
      refine sq_of_mul (hmin (q + 1) (by omega)) (hnz (q + 1) (Nat.succ_pos _) (by
        have : n * q ≤ p := by omega
        nlinarith)) hsq
    have : (2 * a + 1) * (2 * a) ≤ n * q := by rw [ha]; exact Nat.mul_le_mul_left _ hq
    nlinarith
  refine ⟨n, by omega, by rw [hT]; exact hlt, ?_, ?_⟩
  · -- (b)
    rw [hT]
    intro hsq
    apply hn
    rw [ha]
    push_cast at hsq ⊢
    have hb : IsSquare ((a + 1 : ℕ) : ZMod p) := hmin (a + 1) (by omega)
    have hb0 := hnz (a + 1) (by omega) (by omega)
    push_cast at hb hb0
    exact sq_of_mul hb hb0 hsq
  · -- (d)
    rw [hT]
    intro he
    have h0 : (((2 * a + 1) * (a + 1) + 1 : ℕ) : ZMod p) = 0 := by
      push_cast at he ⊢; rw [he]; ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle := Nat.le_of_dvd (by omega) h0
    have heq : (2 * a + 1) * (a + 1) = 2 * r := by
      obtain ⟨c, hc⟩ := h0
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hodd : Odd ((2 * a + 1) * (a + 1)) :=
        Nat.odd_mul.mpr ⟨⟨a, rfl⟩, ⟨b, by omega⟩⟩
      rw [heq] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) ⟨r, by ring⟩
    · subst hb
      have hr' : r = (4 * b + 3) * (b + 1) := by nlinarith
      have hd : (4 * b + 3) ∣ r := ⟨b + 1, hr'⟩
      rcases hr.eq_one_or_self_of_dvd _ hd with h | h
      · omega
      · have : b = 0 := by
          by_contra hb0
          have : (4 * b + 3) * 1 < (4 * b + 3) * (b + 1) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
        subst this
        omega

end OMA239963R2H1R1H2

theorem OMA.solution : OMA.R_oeis_a239963_R2_H1_R1.H2 := by
  intro p r h300 hp hr hpr _ h8 _ _ _ _ _
  exact OMA239963R2H1R1H2.main p r h300 hp hr hpr h8
