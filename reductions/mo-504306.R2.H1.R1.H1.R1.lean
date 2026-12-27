import OMAReductions.R_mo_504306_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open UniqueFactorizationMonoid
open scoped BigOperators

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1

-- Route to H1: apply the bounded-degree truncated Vojta inequality on the line
-- to the roots of the irreducible factors, as in Pasten, equation (8).
-- At primes outside the fixed offset collisions and the discriminant, the
-- truncated counts give the radicals of the evaluations. The discriminant
-- primes cost at most three times the logarithm of the absolute discriminant.
-- The discriminant has degree at most four in the nonleading coefficients.
-- This leaves a lower exponent of at least 27 for the coefficient height.
-- An independently checked source for the truncated inequality is
-- Theorems.vojta_truncated in lsernau/abc-lean, src/Theorems/Vojta.lean.
def H1 : Prop :=
  ∀ z : Fin 49 → ℤ, Function.Injective z →
    ∃ C : ℕ, ∀ P : Cubic ℤ, P.a = 1 → P.discr ≠ 0 →
      (∀ i, P.toPoly.eval (z i) ≠ 0) →
      let h := max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs))
      h ^ 25 ≤ C * ∏ i, radical (P.toPoly.eval (z i)).natAbs

def H2 : Prop :=
  ∀ n : ℤ, (∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → (p : ℤ) ^ 2 ∣ n) →
    radical n.natAbs ^ 2 ∣ n.natAbs

theorem coeff_bounds (P : Cubic ℤ) {M : ℕ}
    (hM : max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs)) ≤ M) :
    P.b.natAbs ≤ M ∧ P.c.natAbs ≤ M ∧ P.d.natAbs ≤ M := by
  simpa only [max_le_iff] using (max_le_iff.mp hM).2

private theorem eval_bound (P : Cubic ℤ) (ha : P.a = 1) (z : ℤ) (h : ℕ)
    (hh : 1 ≤ h) (hb : P.b.natAbs ≤ h) (hc : P.c.natAbs ≤ h) (hd : P.d.natAbs ≤ h) :
    (P.toPoly.eval z).natAbs ≤
      (z.natAbs ^ 3 + z.natAbs ^ 2 + z.natAbs + 1) * h := by
  simp only [Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, ha, one_mul]
  calc
    _ ≤ (z ^ 3 + P.b * z ^ 2 + P.c * z).natAbs + P.d.natAbs :=
      Int.natAbs_add_le _ _
    _ ≤ ((z ^ 3 + P.b * z ^ 2).natAbs + (P.c * z).natAbs) + P.d.natAbs :=
      Nat.add_le_add_right (Int.natAbs_add_le _ _) _
    _ ≤ (z.natAbs ^ 3 + P.b.natAbs * z.natAbs ^ 2) + P.c.natAbs * z.natAbs + P.d.natAbs := by
      rw [Int.natAbs_mul (P.c) z, ← Int.natAbs_pow z 3, ← Int.natAbs_pow z 2,
        ← Int.natAbs_mul (P.b) (z ^ 2)]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _
    _ ≤ (z.natAbs ^ 3 * h + h * z.natAbs ^ 2) +
        h * z.natAbs + h := by
      gcongr
      exact Nat.le_mul_of_pos_right _ hh
    _ = _ := by ring

private theorem finite_height (M : ℕ) :
    {P : Cubic ℤ | P.a = 1 ∧ max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs)) ≤ M}.Finite := by
  let I := Set.Icc (-(M : ℤ)) (M : ℤ)
  have hI : I.Finite := Set.finite_Icc _ _
  let f (x : ℤ × ℤ × ℤ) : Cubic ℤ := ⟨1, x.1, x.2.1, x.2.2⟩
  apply ((hI.prod (hI.prod hI)).image f).subset
  rintro ⟨a, b, c, d⟩ ⟨ha, hM⟩
  obtain ⟨hb, hc, hd⟩ := coeff_bounds ⟨a, b, c, d⟩ hM
  change b.natAbs ≤ _ at hb
  change c.natAbs ≤ _ at hc
  change d.natAbs ≤ _ at hd
  have mem (x : ℤ) (hx : x.natAbs ≤ M) : x ∈ I := by
    change -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ)
    omega
  refine ⟨(b, c, d), ⟨mem _ hb, mem _ hc, mem _ hd⟩, ?_⟩
  change a = 1 at ha
  subst a
  rfl

private theorem finite_nonzero (hlower : H1) (hpower : H2)
    (z : Fin 49 → ℤ) (hz : Function.Injective z) :
    {P : Cubic ℤ | P.a = 1 ∧ P.discr ≠ 0 ∧ ∀ i,
      P.toPoly.eval (z i) ≠ 0 ∧ ∀ p : ℕ, p.Prime →
        (p : ℤ) ∣ P.toPoly.eval (z i) → (p : ℤ) ^ 2 ∣ P.toPoly.eval (z i)}.Finite := by
  obtain ⟨C, hC⟩ := hlower z hz
  let K := ∏ i, ((z i).natAbs ^ 3 + (z i).natAbs ^ 2 + (z i).natAbs + 1)
  apply (finite_height (C ^ 2 * K)).subset
  rintro P ⟨ha, hsep, hval⟩
  refine ⟨ha, ?_⟩
  let h := max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs))
  have hh : 1 ≤ h := le_max_left _ _
  obtain ⟨hb, hc, hd⟩ := coeff_bounds P (le_refl h)
  change h ≤ C ^ 2 * K
  let v (i : Fin 49) := P.toPoly.eval (z i)
  have hlow := hC P ha hsep (fun i => (hval i).1)
  change h ^ 25 ≤ C * ∏ i, radical (v i).natAbs at hlow
  have hstep (i : Fin 49) :
      radical (v i).natAbs ^ 2 ≤
        ((z i).natAbs ^ 3 + (z i).natAbs ^ 2 + (z i).natAbs + 1) * h := by
    have hv : 0 < (v i).natAbs := Int.natAbs_pos.mpr (hval i).1
    exact (Nat.le_of_dvd hv (hpower (v i) (hval i).2)).trans (eval_bound P ha (z i) h hh hb hc hd)
  have hprod : (∏ i, radical (v i).natAbs) ^ 2 ≤ K * h ^ 49 := by
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∏ i, (((z i).natAbs ^ 3 + (z i).natAbs ^ 2 + (z i).natAbs + 1) * h) :=
        Finset.prod_le_prod' (fun i _ => hstep i)
      _ = K * (∏ _ : Fin 49, h) := Finset.prod_mul_distrib
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcanc : h ^ 49 * h ≤ h ^ 49 * (C ^ 2 * K) := by
    calc
      _ = (h ^ 25) ^ 2 := by rw [← pow_succ, ← pow_mul]
      _ ≤ (C * ∏ i, radical (v i).natAbs) ^ 2 := pow_le_pow_left' hlow 2
      _ = C ^ 2 * (∏ i, radical (v i).natAbs) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * (K * h ^ 49) := Nat.mul_le_mul_left _ hprod
      _ = _ := (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  exact (Nat.le_of_mul_le_mul_left hcanc (pow_pos (Nat.zero_lt_one.trans_le hh) _))

private theorem nonzero_offsets (z : Fin 52 → ℤ) (hz : Function.Injective z)
    (P : Cubic ℤ) (ha : P.a = 1) :
    ∃ e : Fin 49 ↪ Fin 52, ∀ i, P.toPoly.eval (z (e i)) ≠ 0 := by
  classical
  let bad := Finset.univ.filter (fun i : Fin 52 => P.toPoly.eval (z i) = 0)
  have hbad : bad.card ≤ 3 := by
    let em : Fin 52 ↪ ℤ := ⟨z, hz⟩
    rw [← Finset.card_map em]
    apply (Finset.card_le_card (t := P.roots.toFinset) ?_).trans P.card_roots_le
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    have hv := (Finset.mem_filter.mp hi).2
    have hp : P.toPoly ≠ 0 := P.ne_zero_of_a_ne_zero (ha.symm ▸ one_ne_zero)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hv)
  have hgood : 49 ≤ ((Finset.univ : Finset (Fin 52)) \ bad).card := by
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hgood
  refine ⟨(s.orderEmbOfFin hcard).toEmbedding, ?_⟩
  intro i he
  exact (Finset.mem_sdiff.mp (hs (s.orderEmbOfFin_mem hcard i))).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)

theorem main : H1 → H2 → OMA.R_mo_504306_R2_H1_R1.H1 := by
  classical
  intro hlower hpower z hz
  let candidates (e : Fin 49 ↪ Fin 52) : Set (Cubic ℤ) :=
    {P | P.a = 1 ∧ P.discr ≠ 0 ∧ ∀ i,
      P.toPoly.eval (z (e i)) ≠ 0 ∧ ∀ p : ℕ, p.Prime →
        (p : ℤ) ∣ P.toPoly.eval (z (e i)) → (p : ℤ) ^ 2 ∣ P.toPoly.eval (z (e i))}
  have hc : (⋃ e, candidates e).Finite :=
    Set.finite_iUnion fun e => finite_nonzero hlower hpower (z ∘ e) (hz.comp e.injective)
  refine hc.subset ?_
  rintro P ⟨ha, hsep, hpow⟩
  obtain ⟨e, he⟩ := nonzero_offsets z hz P ha
  exact Set.mem_iUnion.mpr ⟨e, ha, hsep, fun i => ⟨he i, hpow (e i)⟩⟩

end OMA.R_mo_504306_R2_H1_R1_H1_R1
