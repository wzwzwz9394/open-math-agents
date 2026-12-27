import OMAReductions.R_oeis_a379441_R2

-- Reduction oeis-a379441.R2.H1.R1 of step oeis-a379441.R2.H1
-- Credit: @MonMothma1ABY

/-!
Local part of the first-square claim. Let m be the first term divisible by p^2 and h the
term before it. As p^2 is still unused and p^2 ≤ m, it suffices that p^2 is admissible after h,
which holds exactly when p ∣ h and h is squarefree (lemma adm_sq). Both conditions are implied
by the target, so the two hypotheses below are its two separate global ingredients.
-/
namespace OMA.R_oeis_a379441_R2_H1_R1
open OMA.S_oeis_a379441

/-- At the first step whose new term is divisible by p^2, the previous term is divisible by p. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → 2 < p →
    p^2 ∣ next (terms k) → (∀ x ∈ terms k, ¬p^2 ∣ x) → p ∣ (terms k).headD 0

/-- At the first step whose new term is divisible by p^2, if the previous term is divisible
by p, then the previous term is squarefree. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 2 < p →
    p^2 ∣ next (terms k) → (∀ x ∈ terms k, ¬p^2 ∣ x) → p ∣ (terms k).headD 0 →
    Squarefree ((terms k).headD 0)

/-- p^2 may follow a squarefree multiple of p. -/
theorem adm_sq {p h : ℕ} (pp : p.Prime) (ph : p ∣ h) (sf : Squarefree h) : Adm h (p^2) := by
  have h0 : h ≠ 0 := sf.ne_zero
  refine ⟨pow_pos pp.pos 2, OMA.R_oeis_a379441_R2.common pp (dvd_pow_self p two_ne_zero) ph, ?_⟩
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors hq
  have hle : h.factorization q ≤ 1 := (Nat.squarefree_iff_factorization_le_one h0).1 sf q
  have hge : 1 ≤ h.factorization q :=
    (qp.dvd_iff_one_le_factorization h0).1 (Nat.dvd_of_mem_primeFactors hq)
  have e1 : h.factorization q = 1 := le_antisymm hle hge
  rw [e1, Nat.Prime.factorization_pow pp, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem main : H1 → H2 → OMA.R_oeis_a379441_R2.H1 := by
  intro hA hB p k pp hp div fresh
  have ph := hA p k pp hp div fresh
  have sf := hB p k pp hp div fresh ph
  have un : p^2 ∉ terms k := fun hm => fresh _ hm dvd_rfl
  obtain ⟨ad, le⟩ := OMA.R_oeis_a379441_R2.step rfl (adm_sq pp ph sf) un
  exact le_antisymm le (Nat.le_of_dvd ad.1 div)

end OMA.R_oeis_a379441_R2_H1_R1
