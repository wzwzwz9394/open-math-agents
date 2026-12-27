import OMAReductions.R_OeisA217785_conjecture_1_R1

/-!
# Arithmetic filters for the derivative of a geometric sum

Write N = n+1 and m = N+1. For a putative integral factorization, the
absolute leading coefficients a and b are coprime and multiply to N.
The first hypothesis asks for the signed homogeneous value of a factor
at (m,N). Reducing it modulo b and m gives two power congruences.

Passing to least prime divisors removes b and m from the corresponding
exponents. In particular a = 2 would force 3 to divide both b and m.
The second hypothesis asks for a finite field certificate for each
surviving degree and leading coefficient. It can use a different prime
for each pair, and need only rule out divisors with the prescribed
constant, leading coefficient and homogeneous value.
-/

namespace OMA.R_OeisA217785_conjecture_1_R1_H3_R1

open Polynomial OeisA217785
open OMA.R_OeisA217785_conjecture_1_R1

/-- The signed value after clearing denominators at (n+2)/(n+1).
The product of the two cleared values is (n+1)^(n+2). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : ℤ[X], A ∣ polyS n →
    eval ((n : ℤ) + 2) (A.scaleRoots ((n : ℤ) + 1)) =
      A.leadingCoeff * (A.leadingCoeff.natAbs : ℤ) ^ (n + 1)

/-- For a power congruence modulo t, the order at the least prime
dividing t is coprime to t. Thus the exponent loses its entire t part. -/
theorem strip_exponent {t x k : ℕ} (ht : 2 ≤ t) (hk : 0 < k)
    (h : x ^ (t * k) ≡ 1 [MOD t]) : x ^ k ≡ 1 [MOD t.minFac] := by
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have he : (x : ZMod p) ^ (t * k) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr (h.of_dvd (Nat.minFac_dvd t))
  have hx : (x : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at he
    exact zero_ne_one he
  have hc : t.Coprime (p - 1) :=
    Nat.coprime_of_lt_minFac (by have := hp.two_le; omega) (Nat.sub_lt hp.pos Nat.one_pos)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx))
  rw [hc.gcd_mul_left_cancel k] at hd
  obtain ⟨r, hr⟩ := hd.trans (Nat.gcd_dvd_left _ _)
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [Nat.cast_pow, Nat.cast_one, hr, pow_mul, pow_orderOf_eq_one, one_pow]

private theorem min_three {t : ℕ} (ht : 2 ≤ t)
    (h : 2 ^ 2 ≡ 1 [MOD t.minFac]) : t.minFac = 3 := by
  have hd : t.minFac ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2 ^ 2)).mp h.symm
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
    (Nat.minFac_prime (by omega : t ≠ 1)).ne_one

private theorem sieve {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a ^ (a * b) ≡ 1 [MOD b])
    (j : a ^ ((a * b + 1) * 2) ≡ 1 [MOD a * b + 1]) :
    3 ≤ a ∧
    a ^ (a * b) ≡ 1 [MOD b] ∧
    a ^ ((a * b + 1) * 2) ≡ 1 [MOD a * b + 1] ∧
    a ^ a ≡ 1 [MOD b.minFac] ∧
    a ^ 2 ≡ 1 [MOD (a * b + 1).minFac] := by
  have u : a ^ a ≡ 1 [MOD b.minFac] :=
    strip_exponent hb (by omega) (by rwa [mul_comm b a])
  have v := strip_exponent (by nlinarith : 2 ≤ a * b + 1) (by decide : 0 < 2) j
  refine ⟨?_, h, j, u, v⟩
  by_contra! hlt
  obtain rfl : a = 2 := by omega
  have h₁ := Nat.minFac_dvd b
  have h₂ := Nat.minFac_dvd (2 * b + 1)
  rw [min_three hb u] at h₁
  rw [min_three (by omega) v] at h₂
  omega

/-- Reduce the homogeneous value modulo a divisor of the scale.
The top term is the only one left, even when the leading coefficient
itself vanishes modulo that divisor. -/
private theorem top_residue (A : ℤ[X]) (N : ℤ) (b : ℕ) (h : (N : ZMod b) = 0) :
    ((eval (N + 1) (A.scaleRoots N) : ℤ) : ZMod b) = (A.leadingCoeff : ZMod b) := by
  rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ, Int.cast_add]
  have low : ((∑ i ∈ Finset.range A.natDegree,
      (A.scaleRoots N).coeff i * (N + 1) ^ i : ℤ) : ZMod b) = 0 := by
    rw [Int.cast_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [coeff_scaleRoots, h, zero_pow (show A.natDegree - i ≠ 0 by omega)]
  rw [low]
  simp [coeff_scaleRoots, h]

private theorem residues (hval : H1) (n : ℕ) (hn : 1 ≤ n) (A : ℤ[X])
    (hd : A ∣ polyS n) (hu : A.coeff 0 ^ 2 = 1) (a b : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hla : A.leadingCoeff.natAbs = a)
    (hab : a * b = n + 1) (hc : a.Coprime b) :
    3 ≤ a ∧
    a ^ (a * b) ≡ 1 [MOD b] ∧
    a ^ ((a * b + 1) * 2) ≡ 1 [MOD a * b + 1] ∧
    a ^ a ≡ 1 [MOD b.minFac] ∧
    a ^ 2 ≡ 1 [MOD (a * b + 1).minFac] := by
  have he := hval n hn A hd
  rw [hla] at he
  apply sieve ha hb
  · have hn0 : ((n : ℤ) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by simp
    have h0 : (((n : ℤ) + 1 : ℤ) : ZMod b) = 0 := by
      rw [hn0, Int.cast_natCast, ZMod.natCast_eq_zero_iff, ← hab]
      exact dvd_mul_left _ _
    have hr := top_residue A _ b h0
    rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring, he, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast] at hr
    have hi : IsUnit (A.leadingCoeff : ZMod b) := by
      have hi' := (ZMod.isUnit_iff_coprime a b).mpr hc
      rcases Int.natAbs_eq_iff.mp hla with e | e <;> simp [e, hi']
    rw [hab]
    apply (ZMod.natCast_eq_natCast_iff _ _ b).mp
    rw [Nat.cast_pow, Nat.cast_one]
    exact hi.mul_left_cancel (hr.trans (mul_one _).symm)
  · rw [hab]
    let m := n + 1 + 1
    have h0 : (((n : ℤ) + 2 : ℤ) : ZMod m) = 0 := by
      rw [show (n : ℤ) + 2 = (m : ℤ) by simp [m]; ring, Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    have hm : (((n : ℤ) + 1 : ℤ) : ZMod m) = -1 := by
      push_cast at h0 ⊢
      linear_combination h0
    have hr := congrArg (Int.castRingHom (ZMod m)) he
    rw [← eval₂_at_apply, eq_intCast, h0, ← eval_map, ← coeff_zero_eq_eval_zero, coeff_map,
      coeff_scaleRoots] at hr
    have hsq := congrArg (fun x : ZMod m => x ^ 2) hr
    have hl : A.leadingCoeff ^ 2 = (a : ℤ) ^ 2 := by rw [← Int.natAbs_sq, hla]
    have hu' : (A.coeff 0 : ZMod m) ^ 2 = 1 := by
      simpa using congrArg (Int.castRingHom (ZMod m)) hu
    have hl' : (A.leadingCoeff : ZMod m) ^ 2 = (a : ZMod m) ^ 2 := by
      simpa using congrArg (Int.castRingHom (ZMod m)) hl
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hm, mul_pow, hu',
      hl', Nat.sub_zero] at hsq
    rw [pow_right_comm (-1 : ZMod m), neg_one_sq, one_pow, one_mul] at hsq
    apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    rw [Nat.cast_pow, Nat.cast_one, pow_mul, pow_succ (a : ZMod m) (n + 1), mul_pow, mul_comm]
    exact hsq.symm

/-- A modular obstruction for each surviving triple (a,b,d).
Only the smaller degree d has to be tested. -/
def H2 : Prop :=
  let passes (a b : ℕ) :=
    3 ≤ a ∧
    a ^ (a * b) ≡ 1 [MOD b] ∧
    a ^ ((a * b + 1) * 2) ≡ 1 [MOD a * b + 1] ∧
    a ^ a ≡ 1 [MOD b.minFac] ∧
    a ^ 2 ≡ 1 [MOD (a * b + 1).minFac]
  ∀ n : ℕ, 1 ≤ n → ¬ Squarefree (n + 2) → ¬ IsPrimePow (n + 1) →
    ∀ a b d : ℕ, a * b = n + 1 → a.Coprime b → passes a b → passes b a →
      1 ≤ d → 2 * d ≤ n →
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n + 1 ∧
        ∀ F : (ZMod p)[X], F.natDegree = d → F.coeff 0 ^ 2 = 1 →
          F.leadingCoeff ^ 2 = (a : ZMod p) ^ 2 →
          eval ((n : ZMod p) + 2) (F.scaleRoots ((n : ZMod p) + 1)) =
            F.leadingCoeff * (a : ZMod p) ^ (n + 1) →
          ¬ F ∣ (polyS n).map (Int.castRingHom (ZMod p))

theorem exclude (hval : H1) (hlocal : H2) (n : ℕ) (hn : 1 ≤ n)
    (hs : ¬ Squarefree (n + 2)) (hp : ¬ IsPrimePow (n + 1))
    (A B : ℤ[X]) (he : A * B = polyS n) (hd : 1 ≤ A.natDegree)
    (hle : A.natDegree ≤ B.natDegree) : False := by
  have hd' : 1 ≤ B.natDegree := hd.trans hle
  have hA : A ≠ 0 := by intro h; simp [h] at hd
  have hB : B ≠ 0 := by intro h; simp [h] at hd'
  have hdeg := congrArg natDegree he
  rw [natDegree_mul hA hB, natDegree_polyS] at hdeg
  have hzero : A.coeff 0 * B.coeff 0 = 1 := by
    rw [← mul_coeff_zero, he, coeff_polyS, if_pos (Nat.zero_le n)]
    simp
  have hz : A.coeff 0 ^ 2 = 1 ∧ B.coeff 0 ^ 2 = 1 := by
    constructor
    · rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hzero) with h | h <;> simp [h]
    · rw [mul_comm] at hzero
      rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hzero) with h | h <;> simp [h]
  have hl : A.leadingCoeff * B.leadingCoeff = ((n + 1 : ℕ) : ℤ) := by
    rw [← leadingCoeff_mul, he, leadingCoeff, natDegree_polyS, coeff_polyS, if_pos le_rfl]
    simp
  let a := A.leadingCoeff.natAbs
  let b := B.leadingCoeff.natAbs
  have hab : a * b = n + 1 := by
    dsimp [a, b]
    rw [← Int.natAbs_mul, hl, Int.natAbs_natCast]
  have hc : a.Coprime b := by
    apply Int.isCoprime_iff_nat_coprime.mp
    have hnext : (polyS n).nextCoeff = (n : ℤ) := by
      rw [nextCoeff_of_natDegree_pos (by rw [natDegree_polyS]; omega : 0 < (polyS n).natDegree),
        natDegree_polyS, coeff_polyS, if_pos (Nat.sub_le n 1)]
      omega
    have hsum := congrArg (fun f : ℤ[X] => f.reverse.coeff 1) he
    simp only [reverse_mul_of_domain, mul_coeff_one, coeff_zero_reverse, coeff_one_reverse,
      hnext] at hsum
    refine ⟨B.leadingCoeff - B.nextCoeff, -A.nextCoeff, ?_⟩
    push_cast at hl
    linear_combination hl - hsum
  have hf : B * A = polyS n := (mul_comm B A).trans he
  have ha : 2 ≤ a := two_le_natAbs_leadingCoeff n A B he hd
  have hb : 2 ≤ b := two_le_natAbs_leadingCoeff n B A hf hd'
  have hdiv : A ∣ polyS n := ⟨B, he.symm⟩
  have left := residues hval n hn A hdiv hz.1 a b ha hb rfl hab hc
  have right := residues hval n hn B ⟨A, hf.symm⟩ hz.2 b a hb ha rfl
    ((mul_comm _ _).trans hab) hc.symm
  unfold H2 at hlocal
  obtain ⟨p, _, hpn, obstruction⟩ := hlocal n hn hs hp a b A.natDegree hab hc left right hd
    (by omega)
  let f := Int.castRingHom (ZMod p)
  have hne : f A.leadingCoeff ≠ 0 := by
    intro h
    have hprod := congrArg f hl
    rw [map_mul, h, zero_mul, eq_intCast, Int.cast_natCast] at hprod
    exact hpn ((ZMod.natCast_eq_zero_iff _ _).mp hprod.symm)
  have hlead := leadingCoeff_map_of_leadingCoeff_ne_zero f hne
  apply obstruction (A.map f) (natDegree_map_eq_iff.mpr (Or.inl hne))
  · rw [coeff_map, ← map_pow, hz.1, map_one]
  · rw [hlead, ← map_pow, ← Int.natAbs_sq, map_pow]
    simp [a, f]
  · have h := congrArg f (hval n hn A hdiv)
    rw [← eval₂_at_apply, ← eval_map, map_scaleRoots _ _ _ hne] at h
    rw [hlead]
    simpa [f, a] using h
  · exact ⟨B.map f, by rw [← Polynomial.map_mul, he]⟩

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_1_R1.H3 := by
  intro hval hlocal n hn hs hp
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (isPrimitive_polyS n)).mp
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [natDegree_polyS]; omega), ?_⟩
  intro A B he
  by_contra! hu
  have hf := he.trans (mul_comm A B)
  have hd := one_le_natDegree_of_not_isUnit n A B he.symm hu.1
  have hd' := one_le_natDegree_of_not_isUnit n B A hf.symm hu.2
  rcases le_total A.natDegree B.natDegree with h | h
  · exact exclude hval hlocal n hn hs hp A B he.symm hd h
  · exact exclude hval hlocal n hn hs hp B A hf.symm hd' h

end OMA.R_OeisA217785_conjecture_1_R1_H3_R1
