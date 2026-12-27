import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Square-grid interpolation for the low range and the separate bounds from Büthe, Table 1. -/


namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Real

private theorem fromGrid
    (h : ∀ k : ℕ, 85865 ≤ k → k ≤ 6400001 →
      |Chebyshev.psi (((k : ℝ) / 64) ^ 2) - ((k : ℝ) / 64) ^ 2| ≤ (81 / 6400 : ℝ) * k)
    {x : ℝ} (hx : 1800000 ≤ x) (hx' : x ≤ 10000000000) :
    |Chebyshev.psi x - x| ≤ (86 / 100 : ℝ) * sqrt x := by
  let s := sqrt x
  have hs2 : s ^ 2 = x := sq_sqrt (by linarith)
  have hs : 1 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hslo : (85865 : ℝ) / 64 ≤ s :=
    le_sqrt_of_sq_le ((by norm_num : ((85865 : ℝ) / 64) ^ 2 ≤ 1800000).trans hx)
  have hshi : s ≤ 100000 := by
    calc
      sqrt x ≤ sqrt 10000000000 := sqrt_le_sqrt hx'
      _ = 100000 := by
        rw [show (10000000000 : ℝ) = 100000 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  let k := ⌊64 * s⌋₊
  have hflo : (k : ℝ) ≤ 64 * s := Nat.floor_le (by positivity)
  have hfhi : 64 * s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hklo : 85865 ≤ k := (Nat.le_floor_iff (by positivity : 0 ≤ 64 * s)).2
    (by norm_num only [Nat.cast_ofNat]; linarith only [hslo])
  have hkhi : k ≤ 6400000 := by
    exact_mod_cast (show (k : ℝ) ≤ 6400000 by linarith only [hflo, hshi])
  let a : ℝ := (k : ℝ) / 64
  let b : ℝ := ((k : ℝ) + 1) / 64
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have ha : a ≤ s := by dsimp only [a]; linarith only [hflo]
  have hs_b : s ≤ b := by dsimp only [b]; linarith only [hfhi]
  have hab : b - a = 1 / 64 := by dsimp only [a, b]; ring
  have hlo : a ^ 2 ≤ x := by rw [← hs2]; exact pow_le_pow_left₀ ha0 ha 2
  have hhi : x ≤ b ^ 2 := by
    rw [← hs2]
    exact pow_le_pow_left₀ (by linarith only [hs]) hs_b 2
  have hlow : a ^ 2 - (81 / 100 : ℝ) * a ≤ Chebyshev.psi (a ^ 2) := by
    have hc := (abs_le.mp (h k hklo (by omega))).1
    change -((81 / 6400 : ℝ) * k) ≤ Chebyshev.psi (a ^ 2) - a ^ 2 at hc
    dsimp only [a] at hc ⊢
    linarith only [hc]
  have hhigh : Chebyshev.psi (b ^ 2) ≤ b ^ 2 + (81 / 100 : ℝ) * b := by
    have hc := (abs_le.mp (h (k + 1) (by omega) (by omega))).2
    simp only [Nat.cast_add, Nat.cast_one] at hc
    dsimp only [b]
    linarith only [hc]
  have gapLow : x - a ^ 2 ≤ (2 * s) / 64 := by
    have hgap : s - a ≤ 1 / 64 := by linarith only [hab, hs_b]
    have hprod := mul_le_mul hgap (show s + a ≤ 2 * s by linarith only [ha])
      (by linarith only [ha0, hs] : 0 ≤ s + a) (by norm_num : 0 ≤ (1 / 64 : ℝ))
    nlinarith only [hprod, hs2]
  have gapHigh : b ^ 2 - x ≤ (2 * s + 1 / 64) / 64 := by
    have hgap : b - s ≤ 1 / 64 := by linarith only [hab, ha]
    have hprod := mul_le_mul hgap (show b + s ≤ 2 * s + 1 / 64 by linarith only [hgap])
      (by linarith only [hb0, hs] : 0 ≤ b + s) (by norm_num : 0 ≤ (1 / 64 : ℝ))
    nlinarith only [hprod, hs2]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hlow, Chebyshev.psi_mono hlo, gapLow, ha, hs]
  · linarith only [hhigh, Chebyshev.psi_mono hhi, gapHigh, hab, ha, hs]


/-- The fixed absolute bound on the initial interval, checked by prime products. -/
def H1 : Prop :=
  ∀ x : ℝ, 1779800 ≤ x → x ≤ 1800000 → |Chebyshev.psi x - x| ≤ 1147

def H2 : Prop :=
  ∀ k : ℕ, 85865 ≤ k → k ≤ 6400001 →
    |Chebyshev.psi (((k : ℝ) / 64) ^ 2) - ((k : ℝ) / 64) ^ 2| ≤ (81 / 6400 : ℝ) * k

/-- The lower envelope from the intersecting intervals of Büthe, Table 1. -/
def H3 : Prop :=
  ∀ x : ℝ, 10000000000 ≤ x → x ≤ 4000000000000 →
    -(86 / 100 : ℝ) * sqrt x ≤ Chebyshev.psi x - x

/-- The upper envelope from Table 1, with the two exceptional rows excluded. -/
def H4 : Prop :=
  ∀ x : ℝ, 10000000000 ≤ x → x ≤ 4000000000000 →
    (x ≤ 160000000000 ∨ 640000000000 ≤ x) →
    Chebyshev.psi x - x ≤ (80 / 100 : ℝ) * sqrt x

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 x hx hxmax
  have hs : 1334 ≤ sqrt x := le_sqrt_of_sq_le (by linarith only [hx])
  by_cases hi : x ≤ 10000000000
  · have hb : |Chebyshev.psi x - x| ≤ (86 / 100 : ℝ) * sqrt x := by
      by_cases ht : x ≤ 1800000
      · exact (h1 x hx ht).trans (by linarith only [hs])
      · exact fromGrid h2 (le_of_lt (lt_of_not_ge ht)) hi
    exact ⟨by simpa only [neg_mul] using (abs_le.mp hb).1, fun _ => (abs_le.mp hb).2⟩
  · have hlo := le_of_lt (lt_of_not_ge hi)
    have hhi : x ≤ 4000000000000 := hxmax.trans (by norm_num)
    refine ⟨h3 x hlo hhi, fun hout => (h4 x hlo hhi hout).trans ?_⟩
    linarith only [hs]

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
