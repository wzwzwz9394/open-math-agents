import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open UniqueFactorizationMonoid
open scoped BigOperators Polynomial

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1

private theorem prod_factor_bound (polyHeight weightedProduct : ℤ[X] → ℕ)
    (C : ℕ) (fs : List ℤ[X])
    (bound : ∀ f ∈ fs, polyHeight f ^ 37 ≤ C * weightedProduct f) :
    (fs.map polyHeight).prod ^ 37 ≤ (C + 1) ^ fs.length * (fs.map weightedProduct).prod := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hf := (bound f (List.mem_cons_self ..)).trans
      (Nat.mul_le_mul_right (weightedProduct f) (Nat.le_succ C))
    have hfs := ih (fun g hg => bound g (List.mem_cons_of_mem _ hg))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [mul_pow (polyHeight f), pow_succ (C + 1) fs.length]
    calc
      _ ≤ ((C + 1) * weightedProduct f) *
          ((C + 1) ^ fs.length * (fs.map weightedProduct).prod) :=
        Nat.mul_le_mul hf hfs
      _ = _ := by ac_rfl

private theorem rearrange (a b c d : ℕ) : a * (b * (c * d)) = d * (a * c * b) := by
  ac_rfl

-- Apply the bounded-degree truncated height inequality on the projective line
-- with the 49 offsets as marks. Pasten, Powerful values of polynomials,
-- equation (8), leaves an exponent above 37 in degree at most three.
-- Theorem Theorems.vojta_truncated in lsernau/abc-lean is a source for
-- the height inequality. A formal specialization to this estimate is needed.
-- For an integral root of f, multiplication by the root on the ring of
-- integers modulo p has characteristic polynomial f modulo p. The generalized
-- eigenspace at an offset bounds the sum of the residue degrees of prime ideals
-- where that root reduces to the offset. Primes where two offsets agree divide
-- fixed nonzero differences and can be included in the constant.
def H1 : Prop := by
  classical
  exact ∀ z : Fin 49 → ℤ, Function.Injective z →
    let rootCount (f : ℤ[X]) (p : ℕ) (x : ℤ) :=
      if hp : p.Prime then
        letI : Fact p.Prime := ⟨hp⟩
        ((f.map (Int.castRingHom (ZMod p))).roots).count (x : ZMod p)
      else 0
    let weightedProduct (f : ℤ[X]) :=
      ∏ i, ∏ p ∈ (f.eval (z i)).natAbs.primeFactors,
        if Function.Injective (fun j => (z j : ZMod p)) then
          p ^ rootCount f p (z i)
        else 1
    ∃ C : ℕ, ∀ f : ℤ[X], f.Monic → Irreducible (f.map (Int.castRingHom ℚ)) →
      f.natDegree ≤ 3 → (∀ i, f.eval (z i) ≠ 0) →
      (max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs))) ^ 37 ≤ C * weightedProduct f

-- The factors can be taken monic by Gauss's lemma. Root multiplicities
-- add under multiplication over ZMod p. At primes outside the discriminant
-- they are at most one for the cubic.
def H2 : Prop := by
  classical
  exact ∀ (z : Fin 49 → ℤ) (P : Cubic ℤ), P.a = 1 → P.discr ≠ 0 →
    (∀ i, P.toPoly.eval (z i) ≠ 0) →
    let rootCount (f : ℤ[X]) (p : ℕ) (x : ℤ) :=
      if hp : p.Prime then
        letI : Fact p.Prime := ⟨hp⟩
        ((f.map (Int.castRingHom (ZMod p))).roots).count (x : ZMod p)
      else 0
    let weightedProduct (f : ℤ[X]) :=
      ∏ i, ∏ p ∈ (f.eval (z i)).natAbs.primeFactors,
        if Function.Injective (fun j => (z j : ZMod p)) then
          p ^ rootCount f p (z i)
        else 1
    let simpleProduct :=
      ∏ i, ∏ p ∈ (P.toPoly.eval (z i)).natAbs.primeFactors,
        if ¬ p ∣ P.discr.natAbs ∧ Function.Injective (fun j => (z j : ZMod p)) then p else 1
    let correction :=
      ∏ p ∈ P.discr.natAbs.primeFactors,
        if Function.Injective (fun j => (z j : ZMod p)) then
          p ^ (∑ i, rootCount P.toPoly p (z i))
        else 1
    ∃ fs : List ℤ[X], fs.length ≤ 3 ∧
      (∀ f ∈ fs, f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
        f.natDegree ≤ 3 ∧ ∀ i, f.eval (z i) ≠ 0) ∧
      max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs)) ≤ 64 * (fs.map (fun f =>
        max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs)))).prod ∧
      (fs.map weightedProduct).prod ≤ simpleProduct * correction

def H3 : Prop := by
  classical
  exact ∀ (z : Fin 49 → ℤ) (P : Cubic ℤ) (p : ℕ) [Fact p.Prime],
    Function.Injective (fun j => (z j : ZMod p)) →
    (∑ i, ((P.toPoly.map (Int.castRingHom (ZMod p))).roots).count (z i : ZMod p)) ≤ 3

def H4 : Prop :=
  ∀ P : Cubic ℤ, P.a = 1 → P.discr.natAbs ≤ 54 * (max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs))) ^ 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_504306_R2_H1_R1_H1_R1.H1 := by
  classical
  intro lower factors rootBound discBound z hz
  obtain ⟨C, hC⟩ := lower z hz
  let K := 64 ^ 37 * (C + 1) ^ 3
  refine ⟨K * 54 ^ 3, ?_⟩
  intro P ha hdisc heval
  let h := max 1 (max P.b.natAbs (max P.c.natAbs P.d.natAbs))
  let polyHeight (f : ℤ[X]) := max 1 (max (f.coeff 2).natAbs (max (f.coeff 1).natAbs (f.coeff 0).natAbs))
  let rootCount (f : ℤ[X]) (p : ℕ) (x : ℤ) :=
    if hp : p.Prime then
      letI : Fact p.Prime := ⟨hp⟩
      ((f.map (Int.castRingHom (ZMod p))).roots).count (x : ZMod p)
    else 0
  let weightedProduct (f : ℤ[X]) :=
    ∏ i, ∏ p ∈ (f.eval (z i)).natAbs.primeFactors,
      if Function.Injective (fun j => (z j : ZMod p)) then
        p ^ rootCount f p (z i)
      else 1
  let simpleProduct :=
    ∏ i, ∏ p ∈ (P.toPoly.eval (z i)).natAbs.primeFactors,
      if ¬ p ∣ P.discr.natAbs ∧ Function.Injective (fun j => (z j : ZMod p)) then p else 1
  let correction :=
    ∏ p ∈ P.discr.natAbs.primeFactors,
      if Function.Injective (fun j => (z j : ZMod p)) then
        p ^ (∑ i, rootCount P.toPoly p (z i))
      else 1
  change h ^ 25 ≤ _
  obtain ⟨fs, hlen, hfs, hheight, hweighted⟩ := factors z P ha hdisc heval
  have hprod := prod_factor_bound polyHeight weightedProduct C fs (fun f hf =>
    hC f (hfs f hf).1 (hfs f hf).2.1 (hfs f hf).2.2.1 (hfs f hf).2.2.2)
  have hlenBound : (C + 1) ^ fs.length ≤ (C + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos C) hlen
  let R := ∏ i, radical (P.toPoly.eval (z i)).natAbs
  have hs : simpleProduct ≤ R := by
    unfold simpleProduct R
    apply Finset.prod_le_prod'
    intro i _
    rw [Nat.radical_eq_prod_primeFactors]
    apply Finset.prod_le_prod'
    intro p hp
    split
    · exact le_rfl
    · exact Nat.pos_of_mem_primeFactors hp
  have hr : correction ≤ (radical P.discr.natAbs) ^ 3 := by
    rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pow]
    unfold correction
    apply Finset.prod_le_prod'
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    split
    next hinj =>
      letI : Fact p.Prime := ⟨hprime⟩
      simp only [rootCount, dif_pos hprime]
      exact Nat.pow_le_pow_right hprime.pos (rootBound z P p hinj)
    · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hprime.ne_zero)
  have hc : correction ≤ (54 * h ^ 4) ^ 3 :=
    hr.trans (Nat.pow_le_pow_left
      (Nat.radical_le_self_iff.mpr (Int.natAbs_ne_zero.mpr hdisc) |>.trans (discBound P ha)) 3)
  have hlarge : h ^ 37 ≤ K * (R * (54 * h ^ 4) ^ 3) := by
    calc
      _ ≤ (64 * (fs.map polyHeight).prod) ^ 37 := Nat.pow_le_pow_left hheight _
      _ = 64 ^ 37 * (fs.map polyHeight).prod ^ 37 := mul_pow _ _ _
      _ ≤ 64 ^ 37 * ((C + 1) ^ fs.length * (fs.map weightedProduct).prod) :=
        Nat.mul_le_mul_left _ hprod
      _ ≤ 64 ^ 37 * ((C + 1) ^ 3 * (simpleProduct * correction)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hlenBound hweighted)
      _ ≤ 64 ^ 37 * ((C + 1) ^ 3 * (R * (54 * h ^ 4) ^ 3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hs hc))
      _ = _ := (mul_assoc _ _ _).symm
  have hh : 0 < h := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hcancel : h ^ 12 * h ^ 25 ≤
      h ^ 12 * (K * 54 ^ 3 * R) := by
    calc
      _ = h ^ 37 := (pow_add h 12 25).symm
      _ ≤ K * (R * (54 * h ^ 4) ^ 3) := hlarge
      _ = _ := by
        rw [mul_pow 54 (h ^ 4) 3, ← pow_mul h 4 3]
        exact rearrange K R (54 ^ 3) (h ^ 12)
  exact Nat.le_of_mul_le_mul_left hcancel (pow_pos hh _)

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1
