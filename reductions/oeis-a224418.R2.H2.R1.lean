import OMAReductions.R_oeis_a224418_R2
import Mathlib

/-! A one-Frobenius criterion for the partition polynomial. -/

namespace OMA.R_oeis_a224418_R2_H2_R1

open Polynomial OMA.S_oeis_a224418

/-- The fixed-point criterion for squarefree monic polynomials. -/
def H1 : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (f : (ZMod q)[X]), f.Monic → 0 < f.natDegree →
    Squarefree f →
    (∀ g : (ZMod q)[X], g.natDegree < f.natDegree → f ∣ g^q - g →
      ∃ c : ZMod q, g = C c) → Irreducible f

/-- Seek a prime using only separability and a single minor
of Frobenius minus the identity modulo f. Drop the constant column and
the row for the coefficient of X. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ q : ℕ, q.Prime ∧ q < n^2 ∧
    let f : (ZMod q)[X] := ∑ k ∈ Finset.range (n+1), C (p k : ZMod q) * X^(n-k)
    IsCoprime f (derivative f) ∧ (Matrix.of fun j i : Fin (n-1) =>
      ((X^((i.val+1)*q)-X^(i.val+1)) %ₘ f).coeff
        (if j.val = 0 then 0 else j.val + 1)).det ≠ 0

theorem leading (q : ℕ) [Fact q.Prime] (n : ℕ) :
    let f : (ZMod q)[X] := ∑ k ∈ Finset.range (n+1), C (p k : ZMod q) * X^(n-k)
    f.Monic ∧ f.natDegree = n := by
  intro f
  have hd : f.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n k)
  have he : f.coeff n = 1 := by
    unfold f
    rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [p]
    · intro k hk hk0
      rw [coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hk; omega)]
    · simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd he,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [he]; exact one_ne_zero)⟩

/-- A fixed minor suffices. For the partition polynomial the coefficient
of X^(n-1) is one, so deleting the X row is natural even if q divides n. -/
theorem columns_of_minor {q m : ℕ} [Fact q.Prime] (v : Fin m → (ZMod q)[X])
    (row : Fin m → ℕ)
    (h : (Matrix.of fun j i : Fin m => (v i).coeff (row j)).det ≠ 0) :
    LinearIndependent (ZMod q) v := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have he : (Matrix.of fun j i : Fin m => (v i).coeff (row j)).mulVec g = 0 := by
    funext j
    have e := congrArg (fun p : (ZMod q)[X] => p.coeff (row j)) hg
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, finsetSum_coeff,
      coeff_smul, smul_eq_mul, coeff_zero, mul_comm] using e
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h he
  intro i
  exact congrFun hz i

theorem only_constants {q n : ℕ} [Fact q.Prime] {f : (ZMod q)[X]} (hf : f.Monic)
    (hL : LinearIndependent (ZMod q)
      (fun i : Fin n => (X^((i.val+1)*q)-X^(i.val+1)) %ₘ f))
    (g : (ZMod q)[X]) (hg : g.natDegree < n+1) (hd : f ∣ g^q-g) :
    ∃ c : ZMod q, g = C c := by
  have e := g.as_sum_range_C_mul_X_pow' hg
  have poweq : g^q = ∑ i ∈ Finset.range (n+1), C (g.coeff i)*X^(i*q) := by
    have e' := congrArg (frobenius (ZMod q)[X] q) e
    rw [map_sum] at e'
    simpa only [frobenius_def, mul_pow, ← map_pow, ZMod.pow_card, pow_mul] using e'
  have he : g^q-g =
      ∑ i : Fin n, g.coeff (i.val+1) •
        (X^((i.val+1)*q)-X^(i.val+1) : (ZMod q)[X]) := by
    conv_lhs => lhs; rw [poweq]
    conv_lhs => rhs; rw [e]
    rw [← Finset.sum_sub_distrib,Finset.sum_range_succ']
    simp only [zero_mul,sub_self,add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_C_mul,mul_sub]
  rw [← modByMonic_eq_zero_iff_dvd hf,he] at hd
  change modByMonicHom f _ = 0 at hd
  rw [map_sum] at hd
  simp only [map_smul] at hd
  have hz := Fintype.linearIndependent_iff.mp hL (fun i => g.coeff (i.val+1)) hd
  refine ⟨g.coeff 0,?_⟩
  rw [Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range] at e
  simpa [hz] using e

theorem main : H1 → H2 → OMA.R_oeis_a224418_R2.H2 := by
  intro criterion seek n hn
  obtain ⟨q,hq,hb,hs,hL⟩ := seek n hn
  let : Fact q.Prime := ⟨hq⟩
  let f : (ZMod q)[X] := ∑ k ∈ Finset.range (n+1), C (p k : ZMod q) * X^(n-k)
  obtain ⟨hf,hdeg⟩ := leading q n
  have hp : 0 < f.natDegree := by rw [hdeg]; omega
  have hi : Irreducible f := by
    refine criterion q f hf hp ((separable_def f).mpr hs).squarefree ?_
    intro g hg
    apply only_constants hf (columns_of_minor _
      (fun j : Fin (n-1) => if j.val = 0 then 0 else j.val + 1) hL) g
    rw [hdeg] at hg
    omega
  refine ⟨q,hq,hb,hf,hdeg,?_,?_⟩
  · have hd : f.natDegree ∣ n := by rw [hdeg]
    simpa only [Nat.card_zmod] using hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  · intro r hr hrn
    apply hi.coprime_iff_not_dvd.mpr
    intro hd
    have hc : f.natDegree ∣ n/r :=
      hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (by simpa only [Nat.card_zmod] using hd)
    rw [hdeg] at hc
    exact Nat.not_dvd_of_pos_of_lt
      (Nat.div_pos (Nat.le_of_dvd (by omega) hrn) hr.pos)
      (Nat.div_lt_self (by omega) hr.one_lt) hc

end OMA.R_oeis_a224418_R2_H2_R1
