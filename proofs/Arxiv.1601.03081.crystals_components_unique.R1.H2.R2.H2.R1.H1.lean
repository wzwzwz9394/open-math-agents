import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1

-- Step Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H2.R1
-- Credit: @amp2600
-- H1 := ∀ n a b c e : ℕ, n ≤ 300 → IsCrystalWithComponents n a b → IsCrystalWithComponents n c e →     a ≤ b → c ≤ e → ¬ a.Coprime c →     ∃ t : ℕ, ((a+1)*(b+1))*((c+1)*(e+1)) = t^2

open Arxiv.«1601.03081»

-- Proposition 1 reduces the test to divisibility of the squared sum.
private theorem boundedPairs {n a b : ℕ} (hn : n ≤ 300)
    (hab : IsCrystalWithComponents n a b) (hs : a ≤ b) :
    (n = 35 ∧ a = 5 ∧ b = 7) ∨ (n = 119 ∧ a = 7 ∧ b = 17) ∨
    (n = 279 ∧ a = 9 ∧ b = 31) := by
  obtain ⟨ho, ha, _, hnab, hd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp hab
  subst n
  have ha' : a < 18 := by nlinarith
  have hb' : b < 151 := by nlinarith
  have cert : ∀ x : Fin 18, ∀ y : Fin 151,
      let u := x.val
      let v := y.val
      1 < u → u ≤ v → u*v ≤ 300 → u*v % 2 = 1 →
      (u+1)*(v+1) ∣ (u+v)^2 →
      (u*v = 35 ∧ u = 5 ∧ v = 7) ∨ (u*v = 119 ∧ u = 7 ∧ v = 17) ∨
      (u*v = 279 ∧ u = 9 ∧ v = 31) := by
    decide +kernel
  exact cert ⟨a,ha'⟩ ⟨b,hb'⟩ ha hs hn (Nat.odd_iff.mp ho) hd

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1.H1 := by
  intro n a b c e hn hab hce hs ht _
  have h := boundedPairs hn hab hs
  have h' := boundedPairs hn hce ht
  have he : a = c ∧ b = e := by omega
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨(a+1)*(b+1), (pow_two _).symm⟩
