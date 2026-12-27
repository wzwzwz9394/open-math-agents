import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The Hecke norm on Kummer characters

Reduce the product over the q-th roots of unity before using Frobenius.
The permitted denominators belong to a chosen multiplicative monoid.
For the modular curve these are expansions of global functions regular
at the cusp. This keeps the global information in the power classes.
-/



open scoped PowerSeries

section

variable {k : Type*} [Field k]

private theorem expand_injective (q : ℕ) (hq : q ≠ 0) :
    Function.Injective (PowerSeries.expand q hq (R := k)) := by
  intro U V h
  apply PowerSeries.ext
  intro i
  simpa only [PowerSeries.coeff_expand_mul] using
    congrArg (PowerSeries.coeff (R := k) (q * i)) h

variable (q : ℕ) (hq : q.Prime) [CharP k q] (σ : k ≃+* k) (hσ : ∀ x : k, σ x = x ^ q)

include hσ in
private theorem factor (U : PowerSeries k) :
    PowerSeries.expand q hq.ne_zero
        (PowerSeries.map σ.toRingHom U * (PowerSeries.map σ.symm.toRingHom U) ^ q) =
      PowerSeries.expand q hq.ne_zero (PowerSeries.expand q hq.ne_zero U) * U ^ q := by
  letI : Fact q.Prime := ⟨hq⟩
  have hp (W : PowerSeries k) :
      PowerSeries.expand q hq.ne_zero (PowerSeries.map σ.toRingHom W) = W ^ q := by
    have hs : σ.toRingHom = frobenius k q := by
      apply RingHom.ext
      intro x
      exact hσ x
    rw [hs, ← PowerSeries.map_expand]
    exact MvPowerSeries.map_frobenius_expand q hq.ne_zero (f := W)
  have hi : PowerSeries.map σ.toRingHom (PowerSeries.map σ.symm.toRingHom U) = U := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact σ.apply_symm_apply _
  have hr := hp (PowerSeries.map σ.symm.toRingHom U)
  rw [hi] at hr
  rw [map_mul, hp U, ← hr, mul_comm]

include hσ in
private theorem series (U V : PowerSeries k)
    (h : PowerSeries.expand q hq.ne_zero V =
      PowerSeries.expand q hq.ne_zero (PowerSeries.expand q hq.ne_zero U) * U ^ q) :
    V = PowerSeries.map σ.toRingHom U * (PowerSeries.map σ.symm.toRingHom U) ^ q := by
  apply expand_injective q hq.ne_zero
  exact h.trans (factor q hq σ hσ U).symm

end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro X _ l q hq k _ _ σ R _ π ζ S U E P hζ hσ hinj hadd x a b c ha hb F V hu hc hv
  have hz : π ζ = 1 := by
    apply σ.injective
    rw [hσ (π ζ), ← map_pow, hζ.pow_eq_one, map_one π, map_one σ]
  have red : PowerSeries.expand q hq.ne_zero (PowerSeries.map π V) =
      PowerSeries.expand q hq.ne_zero (PowerSeries.expand q hq.ne_zero (U x)) * U x ^ q := by
    unfold E at hv
    have h := congrArg (PowerSeries.map π) hv
    simpa only [PowerSeries.map_expand, map_mul, map_prod, ← PowerSeries.rescale_map,
      map_pow, hz, one_pow, PowerSeries.rescale_one, RingHom.id_apply, Finset.prod_const,
      Finset.card_range, hu] using h
  have hnorm := series q hq σ hσ (U x) (PowerSeries.map π V) red
  have psymm {f g : k⟦X⟧} (h : P f g) : P g f := by
    obtain ⟨u, v, e⟩ := h
    exact ⟨v, u, e.symm⟩
  have ptrans {f g h : k⟦X⟧} (h₁ : P f g) (h₂ : P g h) : P f h := by
    obtain ⟨u, v, e⟩ := h₁
    obtain ⟨w, t, d⟩ := h₂
    refine ⟨u * w, v * t, ?_⟩
    change f * (u.val * w.val) ^ l = h * (v.val * t.val) ^ l
    rw [mul_pow, mul_pow, ← mul_assoc, e, mul_right_comm g, d]
    ac_rfl
  have pmul {f g h i : k⟦X⟧} (h₁ : P f g) (h₂ : P h i) : P (f * h) (g * i) := by
    obtain ⟨u, v, e⟩ := h₁
    obtain ⟨w, t, d⟩ := h₂
    refine ⟨u * w, v * t, ?_⟩
    change f * h * (u.val * w.val) ^ l = g * i * (v.val * t.val) ^ l
    rw [mul_pow, mul_pow, mul_mul_mul_comm f h, e, d, mul_mul_mul_comm]
  have step (n : ℕ) : P (U (a + n • b))
      (PowerSeries.map σ.toRingHom (U x) * (PowerSeries.map σ.symm.toRingHom (U x)) ^ n) := by
    induction n with
    | zero => simpa only [zero_smul, add_zero, pow_zero, mul_one] using ha
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, pow_succ, ← mul_assoc]
      exact ptrans (hadd _ _) (pmul ih hb)
  apply hinj
  refine ptrans hc ?_
  rw [hnorm]
  exact psymm (step q)
