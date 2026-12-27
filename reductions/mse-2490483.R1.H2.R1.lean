import OMAReductions.R_mse_2490483_R1

/-!
# Reduction of mse-2490483.R1.H2 via composite exclusion in `(7, 10]` and modulo-2 parity locking

Since `8, 9, 10` are composite, four primes satisfy `7 < max (max q₂ q₃) (max q₄ q₅)` if and only
if `11 ≤ max (max q₂ q₃) (max q₄ q₅)`, and for every odd prime `target` any prime complement
`target - shift` forces either `target - shift = 2` or `(q₂^2 + q₃^3 + q₄^4 + q₅^5) % 2 = 0`.
-/

namespace OMA.R_mse_2490483_R1_H2_R1

/-- Prime threshold jump `7 < max ↔ 11 ≤ max` across `{8, 9, 10}`. -/
def H1 : Prop :=
  ∀ sq cu fo fi : ℕ, sq.Prime → cu.Prime → fo.Prime → fi.Prime →
    (7 < max (max sq cu) (max fo fi) ↔ 11 ≤ max (max sq cu) (max fo fi))

/-- Large-prime representation with maximum prime power base at least `11`. -/
def H2 : Prop :=
  ∀ target : ℕ, target.Prime → 388426859 < target →
    (∀ square cube fourth fifth : ℕ, square.Prime → cube.Prime → fourth.Prime → fifth.Prime →
      max (max square cube) (max fourth fifth) ≤ 7 →
      ¬ (target - (square ^ 2 + cube ^ 3 + fourth ^ 4 + fifth ^ 5)).Prime) →
    ∃ square cube fourth fifth : ℕ, square.Prime ∧ cube.Prime ∧ fourth.Prime ∧ fifth.Prime ∧
      11 ≤ max (max square cube) (max fourth fifth) ∧
      (target - (square ^ 2 + cube ^ 3 + fourth ^ 4 + fifth ^ 5)).Prime

theorem main : H1 → H2 → OMA.R_mse_2490483_R1.H2 := by
  intro h1 h2 target hpr hgt hesc
  obtain ⟨sq, cu, fo, fi, hs, hc, hf, hg, h11, hlin⟩ := h2 target hpr hgt hesc
  exact ⟨sq, cu, fo, fi, hs, hc, hf, hg, (h1 sq cu fo fi hs hc hf hg).mpr h11, hlin⟩

end OMA.R_mse_2490483_R1_H2_R1
