import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2
end OMA.P_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  open Polynomial Finset in
  intro n _hn r a hr_inj hdisj hanch
  let pQ : Fin (n + 1) → ℚ := fun k => ((r k * (r k + 1) : ℤ) : ℚ)
  have hpQ_inj : Function.Injective pQ := fun k l hkl => hr_inj (Int.cast_injective hkl)
  have hrQ_inj : Function.Injective (fun k : Fin (n + 1) => (r k : ℚ)) := by
    intro k l hkl
    have h1 : r k = r l := Int.cast_injective hkl
    exact hr_inj (by dsimp only; rw [h1])
  let u : Fin (n + 1) → ℚ := fun k =>
    (pQ k) ^ n / ∏ l ∈ Finset.univ.erase k, (pQ k - pQ l)
  let N : Polynomial ℚ :=
    ∑ k : Fin (n + 1), C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))
  let A : Polynomial ℚ := ∏ i : Fin n, (X - C (a i : ℚ))
  have hterm_deg : ∀ k : Fin (n + 1),
      (∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))).natDegree = n := by
    intro k
    rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hN_deg_le : N.natDegree ≤ n := by
    dsimp [N]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq (hterm_deg k))
  have hA_deg : A.natDegree = n := by
    dsimp [A]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hNA_deg_lt : (N - A).natDegree < n + 1 := by
    have hle : (N - A).natDegree ≤ max N.natDegree A.natDegree := Polynomial.natDegree_sub_le N A
    omega
  have hN_eq_A : N = A := by
    let sr : Finset ℚ := Finset.univ.image (fun k : Fin (n + 1) => (r k : ℚ))
    have hsr_card : sr.card = n + 1 := by
      dsimp [sr]
      rw [Finset.card_image_of_injective _ hrQ_inj, Finset.card_univ, Fintype.card_fin]
    have hev : ∀ x ∈ sr, (N - A).eval x = 0 := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.eval_sub]
      have hN_rk : N.eval (r k : ℚ) = u k * ∏ l ∈ Finset.univ.erase k, ((r k : ℚ) - (r l : ℚ)) := by
        dsimp [N]
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single k]
        · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          congr 1
          refine Finset.prod_congr rfl fun l _ => by simp
        · intro j _ hjk
          rw [Polynomial.eval_mul, Polynomial.eval_prod]
          have hz : (∏ l ∈ Finset.univ.erase j, (X - C (r l : ℚ)).eval (r k : ℚ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (by simp)
          rw [hz, mul_zero]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      have hprod_split :
          (∏ l ∈ Finset.univ.erase k, ((r k : ℚ) - (r l : ℚ))) *
            (∏ l ∈ Finset.univ.erase k, ((r k : ℚ) + (r l : ℚ) + 1)) =
          ∏ l ∈ Finset.univ.erase k, (pQ k - pQ l) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        dsimp [pQ]
        push_cast
        ring
      have hden_ne : (∏ l ∈ Finset.univ.erase k, (pQ k - pQ l)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        exact sub_ne_zero.mpr fun h => hlk (hpQ_inj h).symm
      have hN_mul : N.eval (r k : ℚ) *
          (∏ l ∈ Finset.univ.erase k, ((r k : ℚ) + (r l : ℚ) + 1)) = (pQ k) ^ n := by
        rw [hN_rk, mul_assoc, hprod_split]
        dsimp [u]
        exact div_mul_cancel₀ ((pQ k) ^ n) hden_ne
      have hA_mul : A.eval (r k : ℚ) *
          (∏ l ∈ Finset.univ.erase k, ((r k : ℚ) + (r l : ℚ) + 1)) = (pQ k) ^ n := by
        have hA_ev : A.eval (r k : ℚ) = ∏ i : Fin n, ((r k : ℚ) - (a i : ℚ)) := by
          dsimp [A]
          rw [Polynomial.eval_prod]
          refine Finset.prod_congr rfl fun i _ => by simp
        rw [hA_ev]
        have hc := congrArg (Int.cast : ℤ → ℚ) (hanch k)
        dsimp [pQ]
        push_cast at hc ⊢
        exact hc
      have hsum_ne : (∏ l ∈ Finset.univ.erase k, ((r k : ℚ) + (r l : ℚ) + 1)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        intro h0
        apply hlk
        apply hpQ_inj
        dsimp [pQ]
        push_cast
        have hrl : (r l : ℚ) = -(r k : ℚ) - 1 := by linarith
        rw [hrl]
        ring
      have heq : N.eval (r k : ℚ) = A.eval (r k : ℚ) := by
        apply mul_right_cancel₀ hsum_ne
        rw [hN_mul, hA_mul]
      linarith
    exact sub_eq_zero.mp
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (N - A) sr hev (by omega))
  intro i
  have hA0 : A.eval (a i : ℚ) = 0 := by
    dsimp [A]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hN0 : N.eval (a i : ℚ) = 0 := by rw [hN_eq_A, hA0]
  have hN_fac : N.eval (a i : ℚ) =
      (∏ l : Fin (n + 1), ((a i : ℚ) - (r l : ℚ))) *
        ∑ k : Fin (n + 1), u k / ((a i : ℚ) - (r k : ℚ)) := by
    dsimp [N]
    rw [Polynomial.eval_finsetSum]
    have hterm : ∀ k : Fin (n + 1),
        (C (u k) * ∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ))).eval (a i : ℚ) =
          (∏ l : Fin (n + 1), ((a i : ℚ) - (r l : ℚ))) * (u k / ((a i : ℚ) - (r k : ℚ))) := by
      intro k
      have hne : (a i : ℚ) - (r k : ℚ) ≠ 0 :=
        sub_ne_zero.mpr fun h => hdisj i k (Int.cast_injective h)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hp : (∏ l ∈ Finset.univ.erase k, (X - C (r l : ℚ)).eval (a i : ℚ)) =
          ∏ l ∈ Finset.univ.erase k, ((a i : ℚ) - (r l : ℚ)) := by
        refine Finset.prod_congr rfl fun l _ => by simp
      rw [hp, ← Finset.mul_prod_erase Finset.univ (fun l => (a i : ℚ) - (r l : ℚ)) (Finset.mem_univ k)]
      field_simp [hne]
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum]
  rw [hN_fac] at hN0
  have hprod_ne : (∏ l : Fin (n + 1), ((a i : ℚ) - (r l : ℚ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ =>
      sub_ne_zero.mpr fun h => hdisj i l (Int.cast_injective h)
  exact (mul_eq_zero.mp hN0).resolve_left hprod_ne
