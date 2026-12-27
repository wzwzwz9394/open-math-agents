import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial NumberField UniqueFactorizationMonoid
open scoped BigOperators Polynomial NumberField

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- For the monic split polynomial with roots z, the Granville–Langevin
-- radical bound gives an exponent greater than 37 under abc.
def H1 : Prop :=
  ∀ z : Fin 49 → ℕ, Function.Injective z →
    ∃ C : ℕ, ∀ a : ℕ, (∀ i, z i < a) →
      a ^ 37 ≤ C * ∏ i, radical (a - z i)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℤ), n ≠ 0 →
    radical n.natAbs ≤ (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K))).radical.absNorm

section

private theorem integer_tail (h : H1) (z : Fin 49 → ℤ) (hz : Function.Injective z)
    (M : ℕ) (hM : ∀ i, (z i).natAbs ≤ M) :
    ∃ C : ℕ, ∀ a : ℤ, (M : ℤ) < a →
      (max 1 a.natAbs) ^ 37 ≤ C * ∏ i, radical (a - z i).natAbs := by
  let w (i : Fin 49) := (z i + (M : ℤ)).toNat
  have hw (i : Fin 49) : (w i : ℤ) = z i + (M : ℤ) := by
    apply Int.toNat_of_nonneg
    have := hM i
    omega
  obtain ⟨C, hC⟩ := h w (by
    intro i j hij
    apply hz
    have hc := congrArg (fun n : ℕ => (n : ℤ)) hij
    rw [hw, hw] at hc
    omega)
  refine ⟨C, fun a ha => ?_⟩
  let b := (a + (M : ℤ)).toNat
  have hb : (b : ℤ) = a + (M : ℤ) := Int.toNat_of_nonneg (by omega)
  have hlt (i : Fin 49) : w i < b := by
    have hw' := hw i
    have := hM i
    omega
  have hd (i : Fin 49) : b - w i = (a - z i).natAbs := by
    have hw' := hw i
    have := hM i
    omega
  have hheight : max 1 a.natAbs ≤ b := by omega
  exact (Nat.pow_le_pow_left hheight 37).trans (by simpa only [hd] using hC b hlt)

private theorem integer_bound (h : H1) (z : Fin 49 → ℤ) (hz : Function.Injective z) :
    ∃ C : ℕ, ∀ a : ℤ, (max 1 a.natAbs) ^ 37 ≤ C * ∏ i, radical (a - z i).natAbs := by
  let M := Finset.univ.sup (fun i => (z i).natAbs)
  have hM (i : Fin 49) : (z i).natAbs ≤ M := Finset.le_sup (f := fun j : Fin 49 => (z j).natAbs) (Finset.mem_univ i)
  obtain ⟨Cpos, hpos⟩ := integer_tail h z hz M hM
  obtain ⟨Cneg, hneg⟩ := integer_tail h (fun i => -z i)
    (fun i j hij => hz (neg_injective hij)) M (fun i => by simpa using hM i)
  refine ⟨Cpos + Cneg + (max 1 M) ^ 37, fun a => ?_⟩
  by_cases hlarge : M < a.natAbs
  · by_cases ha : 0 ≤ a
    · exact (hpos a (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    · have hn := hneg (-a) (by omega)
      have hflip (i : Fin 49) : (-a - -z i).natAbs = (a - z i).natAbs := by
        rw [show -a - -z i = -(a - z i) by ring, Int.natAbs_neg]
      simp only [Int.natAbs_neg, hflip] at hn
      exact hn.trans (Nat.mul_le_mul_right _ (by omega))
  · have hp : 1 ≤ ∏ i, radical (a - z i).natAbs :=
      Finset.one_le_prod' (fun i _ => Nat.radical_pos _)
    exact (Nat.pow_le_pow_left (max_le_max_left 1 (by omega : a.natAbs ≤ M)) 37).trans
      (Nat.le_mul_of_pos_right _ hp |>.trans (Nat.mul_le_mul_right _ (by omega)))
private theorem degree_one_form {K : Type} [Field K] [NumberField K]
    (θ : 𝓞 K) (f : ℤ[X]) (hf : f.Monic)
    (hmin : minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ))
    (hd : f.natDegree ≤ 1) :
    ∃ a : ℤ, θ = (a : 𝓞 K) ∧ f = X - C a := by
  have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K))
  rw [hmin, hf.natDegree_map] at hpos
  have hline := hf.eq_X_add_C (show f.natDegree = 1 by omega)
  refine ⟨-f.coeff 0, ?_, by simpa [sub_neg_eq_add] using hline⟩
  have he := minpoly.aeval ℚ (θ : K)
  rw [hmin, hline] at he
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    map_add, Polynomial.aeval_X, Polynomial.aeval_C] at he
  change (θ : K) + algebraMap ℚ K ((f.coeff 0 : ℤ) : ℚ) = 0 at he
  rw [map_intCast] at he
  apply (RingOfIntegers.coe_injective (K := K))
  simpa using eq_neg_of_add_eq_zero_left he

end

theorem main : H1 → H2 → OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro htail hnorm z hz
  obtain ⟨B, hB⟩ := integer_bound htail z hz
  refine ⟨B, ?_⟩
  intro K _ _ θ f hf hmin hd heval
  obtain ⟨a, rfl, rfl⟩ := degree_one_form θ f hf hmin hd
  have hx (i : Fin 49) : a - z i ≠ 0 := by
    have he := heval i
    simp only [eval_sub, eval_X, eval_C] at he
    omega
  have hheight : max 1 (max ((X - C a : ℤ[X]).coeff 2).natAbs
      (max ((X - C a : ℤ[X]).coeff 1).natAbs ((X - C a : ℤ[X]).coeff 0).natAbs))
      = max 1 a.natAbs := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num [max_assoc]
  rw [hheight]
  refine (hB a).trans (Nat.mul_le_mul_left B (Finset.prod_le_prod' ?_))
  intro i _
  simpa only [Int.cast_sub] using hnorm K (a - z i) (hx i)

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
