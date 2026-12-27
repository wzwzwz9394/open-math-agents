import OMAReductions.R_mo_50672_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

private theorem finite_point_period (p : ℕ) [Fact p.Prime] (S : Set (AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)))
    (hS : S.Finite) : ∃ d > 0, ∀ n, ∀ z ∈ S,
      (z.1 ^ (p ^ (n + d)), z.2 ^ (p ^ (n + d))) = (z.1 ^ (p ^ n), z.2 ^ (p ^ n)) := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let T : Set K := Prod.fst '' S ∪ Prod.snd '' S
  let E := IntermediateField.adjoin (ZMod p) T
  have hT : T.Finite := (hS.image Prod.fst).union (hS.image Prod.snd)
  letI : Finite T := hT
  letI : FiniteDimensional (ZMod p) E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  letI : Finite E := Module.finite_of_finite (ZMod p)
  letI : Fintype E := Fintype.ofFinite E
  let d := Module.finrank (ZMod p) E
  have hd : 0 < d := Module.finrank_pos
  have hcard : Fintype.card E = p ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hpow (x : K) (hx : x ∈ T) : x ^ (p ^ d) = x := by
    let y : E := ⟨x, IntermediateField.subset_adjoin _ _ hx⟩
    have hy := FiniteField.pow_card y
    rw [hcard] at hy
    exact congrArg (fun z : E => (z : K)) hy
  refine ⟨d, hd, fun n z hz => ?_⟩
  have hp₁ := hpow z.1 (Or.inl ⟨z, hz, rfl⟩)
  have hp₂ := hpow z.2 (Or.inr ⟨z, hz, rfl⟩)
  change (z.1 ^ (p ^ (n + d)), z.2 ^ (p ^ (n + d))) = _
  rw [Nat.add_comm n d, pow_add, pow_mul, pow_mul, hp₁, hp₂]

private theorem periodic_rational (a : ℕ → ℚ) (d : ℕ) (hd : 0 < d)
    (ha : ∀ n, a (n + d) = a n) :
    ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
      den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries := by
  let F := PowerSeries.mk a
  refine ⟨PowerSeries.trunc d F, 1 - Polynomial.X ^ d, ?_, ?_⟩
  · simp [Polynomial.coeff_X_pow, Nat.ne_of_lt hd]
  · change ((1 - Polynomial.X ^ d : Polynomial ℚ) : PowerSeries ℚ) * F =
      ((PowerSeries.trunc d F : Polynomial ℚ) : PowerSeries ℚ)
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
      sub_mul, one_mul]
    apply PowerSeries.ext
    intro n
    rw [map_sub, PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    by_cases h : d ≤ n
    · have he : a n = a (n - d) := by
        simpa only [Nat.sub_add_cancel h] using ha (n - d)
      simp [h, Nat.not_lt.mpr h, F, he]
    · simp [h, Nat.lt_of_not_ge h]

theorem OMA.solution : OMA.R_mo_50672_R1_H3_R1.H3 := by
  intro p hp K m S hS
  obtain ⟨d, hd, hperiod⟩ := finite_point_period p S hS
  let F := fun n => {z ∈ S | m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
  have hpA (n : ℕ) : F (n + d) = F n := by
    ext z
    change (z ∈ S ∧ m z = (z.1 ^ (p ^ (n + d)), z.2 ^ (p ^ (n + d)))) ↔ z ∈ S ∧ m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))
    exact and_congr_right fun hz => by rw [hperiod n z hz]
  refine ⟨0, fun n _ => hS.subset (fun _ hz => hz.1), ?_⟩
  simpa only [Nat.zero_add] using periodic_rational (fun n => ((F n).ncard : ℚ)) d hd
    (fun n => by rw [hpA])
