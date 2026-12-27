import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Inertia on an extension by the cuspidal boundary

At a place dividing the level at most once, every cusp label has
prime-to-residue-characteristic order. The inertia-fixed subspace of the
Jacobian contains its orthogonal complement. Thus three applications of
the inertia difference kill the open-curve module, even when the
boundary sequence does not split.
-/

open IsDedekindDomain NumberField Ideal

namespace SemistableBoundary

/-- Reduction at a prime over p separates roots of unity of order prime to p. -/
private lemma fixed_root (p : ℕ) [hp : Fact p.Prime]
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (Q : Ideal (𝓞 L)) [hQ : Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (i : L ≃ₐ[ℚ] L) (hi : i ∈ Q.inertia (L ≃ₐ[ℚ] L))
    (d : ℕ) (hpd : ¬ p ∣ d) (z : L) (hz : z ^ d = 1) : i z = z := by
  let e := orderOf z
  have hr : IsPrimitiveRoot z e := IsPrimitiveRoot.orderOf z
  have hpe : ¬ p ∣ e := fun he => hpd (he.trans (hr.dvd_of_pow_eq_one d hz))
  haveI : NeZero e := ⟨fun h => hpe (by rw [h]; exact dvd_zero _)⟩
  let a := hr.toInteger
  let π := Ideal.Quotient.mk Q
  have hn : Q.absNorm ≠ 1 := fun h => hQ.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hc : Q.absNorm.Coprime e := by
    rw [← Ideal.pow_inertiaDeg p Q]
    exact (hp.out.coprime_iff_not_dvd.mpr hpe).pow_left _
  have hπ : IsPrimitiveRoot (π a) e :=
    hr.toInteger_isPrimitiveRoot.idealQuotient_mk hn hc
  have ha : a ^ (hr.autToPow ℚ i : ZMod e).val = i • a := by
    apply IsFractionRing.injective (𝓞 L) L
    rw [map_pow]
    exact hr.autToPow_spec ℚ i
  have hiπ : π (i • a) = π a := Ideal.Quotient.eq.mpr (hi a)
  have heq : π a ^ (hr.autToPow ℚ i : ZMod e).val = π a ^ 1 := by
    rw [← map_pow, ha, hiπ, pow_one]
  rw [(hπ.isOfFinOrder (NeZero.ne e)).pow_inj_mod, ← hπ.eq_orderOf] at heq
  calc
    i z = z ^ (hr.autToPow ℚ i : ZMod e).val := (hr.autToPow_spec ℚ i).symm
    _ = z ^ 1 := (hr.isOfFinOrder (NeZero.ne e)).pow_inj_mod.mpr heq
    _ = z := pow_one _

/-- A three-step filtration suffices in every prime characteristic at least three. -/
private lemma exponent (l n : ℕ) [Fact l.Prime] (hl : 3 ≤ l)
    (M : Matrix (Fin n) (Fin n) (ZMod l))
    (h : ∀ x, (M-1).mulVec ((M-1).mulVec ((M-1).mulVec x)) = 0) :
    M ^ l = 1 := by
  by_cases hn : n = 0
  · subst n
    ext i j
    exact Fin.elim0 i
  haveI : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  let A := M - 1
  have hA : A ^ 3 = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.zero_mulVec, show A ^ 3 = A * (A * A) by rw [pow_succ', pow_two],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h x
  have hz (k : ℕ) (hk : 3 ≤ k) : A ^ k = 0 := by
    rw [← Nat.add_sub_of_le hk, pow_add, hA, zero_mul]
  have hpow : (M-1) ^ l = 0 := hz l hl
  rw [sub_pow_char_of_commute l (Commute.one_right M), one_pow, sub_eq_zero] at hpow
  exact hpow

end SemistableBoundary

open SemistableBoundary

set_option maxHeartbeats 720000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro m p l n hp hl hpm h3 hne L _ _ _ w _ ρ X I r V J b hV boundary fixed pair cois i hi
  have roots := fixed_root p L w.asIdeal i hi
  have cusp (c d : ℕ) (hcd : c*d=m) (z : L) (hc : z^c=1) (hd : z^d=1) : i z = z := by
    by_cases hpc : p ∣ c
    · have hpd : ¬ p ∣ d := fun h => hpm (by
        rw [← hcd, pow_two]
        exact Nat.mul_dvd_mul hpc h)
      exact roots d hpd z hd
    · exact roots c hpc z hc
  have hj (x : X) : r i x - x ∈ J := boundary i cusp x
  have hv (x : X) (hx : x ∈ J) : r i x - x ∈ V := by
    have hr : r i x ∈ J := by
      simpa only [sub_add_cancel] using J.add_mem (hj x) hx
    apply cois _ hr x hx
    intro z hz
    obtain ⟨hb,he⟩ := pair x hx z (hV hz)
    have hpl := hp.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp.out hl.out).mpr hne)
    have hrb := roots l hpl (b x z) hb
    have heq := he i hi
    rw [fixed i hi z hz, hrb] at heq
    exact heq
  rw [map_pow]
  apply exponent l n h3
  intro x
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact sub_eq_zero.mpr (fixed i hi _ (hv _ (hj x)))
