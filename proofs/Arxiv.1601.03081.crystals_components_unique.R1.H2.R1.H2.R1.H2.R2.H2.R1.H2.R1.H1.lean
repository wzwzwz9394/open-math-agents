import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Step: the case D = 129 is a finite search. In Candidate 129 k p q, 0 < e and e < 2 q k ^ 2
-- give p q k ^ 2 < 258 ^ 2 < (p + 2) q k ^ 2, so p is P - 1 or P with P = (258 ^ 2 - 1) / (q k ^ 2).
-- With q ≥ 4 and k q < 258 we have k ≤ 64 and q ≤ 257; the kernel checks every such tuple.

namespace OMA.Crystals129Cert

def C (D k p q : ℕ) : Prop :=
  let A := 2*D
  let e := A^2-p*q*k^2
  let u := p*(A+k*q)
  let v := q*(A+k*p)
  let X := u/e
  let Y := v/e
  let s := D*X
  let t := D*Y
  let n := A*k*X*Y-1
  let R := (s^2-n).sqrt
  let T := (t^2-n).sqrt
  let a := s-R
  let b := t-T
  let g := a.gcd b
  0 < e ∧ e < 2*(q*k^2) ∧ u%e=0 ∧ v%e=0 ∧ X.Coprime Y ∧
    p ≤ k*Y ∧ 2 ≤ k*(X-Y) ∧ R^2+n=s^2 ∧ T^2+n=t^2 ∧
    1 < g ∧ 3*g ≤ a ∧ a < b ∧ A ∣ (b/g)^2-(a/g)^2

instance (D k p q : ℕ) : Decidable (C D k p q) := by unfold C; infer_instance

def P (k q : ℕ) : ℕ := (258 ^ 2 - 1) / (q * k ^ 2)

theorem table : ∀ k < 65, ∀ q < 258, (k % 2 = 1 ∧ 4 ≤ q ∧ k * q < 258) → ∀ j < 3,
    ¬ C 129 k (P k q - j) q := by
  decide +kernel

end OMA.Crystals129Cert

open OMA.Crystals129Cert in
theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro k p q h1 h2 h3 h4 hin
  have hc : C 129 k p q := hin
  have hc2 := hc
  obtain ⟨he0, he2, -⟩ := hc2
  have hk0 : 0 < k := by omega
  have hk4 : k * 4 ≤ k * q := Nat.mul_le_mul_left k h2
  have hq1 : q ≤ k * q := Nat.le_mul_of_pos_left q hk0
  have hm : 0 < q * k ^ 2 := by positivity
  have hW : p * q * k ^ 2 = p * (q * k ^ 2) := by ring
  have h3W : (p + 3) * (q * k ^ 2) = p * (q * k ^ 2) + 3 * (q * k ^ 2) := by ring
  have e0 : 0 < (2 * 129) ^ 2 - p * q * k ^ 2 := he0
  have e2 : (2 * 129) ^ 2 - p * q * k ^ 2 < 2 * (q * k ^ 2) := he2
  rw [hW] at e0 e2
  have hpP : p ≤ P k q := by
    unfold P
    apply (Nat.le_div_iff_mul_le hm).mpr
    generalize p * (q * k ^ 2) = Z at *
    omega
  have hPp : P k q < p + 3 := by
    unfold P
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [h3W]
    generalize p * (q * k ^ 2) = Z at *
    generalize q * k ^ 2 = W at *
    omega
  have hc' : C 129 k (P k q - (P k q - p)) q := by
    rw [show P k q - (P k q - p) = p by omega]
    exact hc
  exact table k (by omega) q (by omega) ⟨h1, h2, h4⟩ (P k q - p) (by omega) hc'
