import OMAReductions.R_mo_50672_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The fixed point count splits over a principal open and a plane curve.
The remaining cases ask for trace formulas in the form used in Shuddhodan,
arXiv 1901.02827, Section 6.8.
-/

namespace OMA.R_mo_50672_R1_H3_R1_H1_R1

open Finset

open private eventually_finite_plane from OMAReductions.R_mo_50672_R1
open private rational_shift from OMAReductions.R_mo_50672_R1_H3_R1

private theorem value_substitution {p : ℕ} [Fact p.Prime]
    (f g q : MvPolynomial (Fin 2) (ZMod p))
    (z : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) :
    let v := fun (w : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =>
      MvPolynomial.aeval (R := ZMod p) ![w.1, w.2]
    v z (MvPolynomial.aeval (R := ZMod p) ![f, g] q) = v (v z f, v z g) q := by
  simp only [MvPolynomial.aeval_def]
  rw [show algebraMap (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.C from rfl,
    ← MvPolynomial.eval₂_assoc]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem value_frobenius {p : ℕ} [Fact p.Prime]
    (q : MvPolynomial (Fin 2) (ZMod p))
    (z : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) (n : ℕ) :
    MvPolynomial.aeval ![z.1 ^ (p ^ n), z.2 ^ (p ^ n)] q =
      (MvPolynomial.aeval ![z.1, z.2] q) ^ (p ^ n) := by
  let K := AlgebraicClosure (ZMod p)
  have hc : (iterateFrobenius K p n).comp (algebraMap (ZMod p) K) =
      algebraMap (ZMod p) K := by
    apply RingHom.ext
    intro a
    simp [iterateFrobenius_def, ← map_pow, ZMod.pow_card_pow]
  have he := MvPolynomial.eval₂_comp_left
    (iterateFrobenius K p n) (algebraMap (ZMod p) K) ![z.1, z.2] q
  rw [hc] at he
  have hg : (⇑(iterateFrobenius K p n) ∘ ![z.1, z.2]) =
      ![z.1 ^ (p ^ n), z.2 ^ (p ^ n)] := by
    funext i
    fin_cases i <;> rfl
  rw [hg] at he
  exact he.symm

private theorem localized_finite {p : ℕ} [Fact p.Prime]
    (f g d : MvPolynomial (Fin 2) (ZMod p))
    (h : ∀ i : Fin 2, ∃ q : Polynomial (MvPolynomial (Fin 2) (ZMod p)),
      q ≠ 0 ∧ q.leadingCoeff ∣ d ∧
        q.eval₂ (MvPolynomial.aeval (R := ZMod p) ![f, g]).toRingHom (MvPolynomial.X i) = 0) :
    (Localization.awayMap (MvPolynomial.aeval (R := ZMod p) ![f, g]).toRingHom d).Finite := by
  let R := MvPolynomial (Fin 2) (ZMod p)
  let s := MvPolynomial.aeval (R := ZMod p) ![f, g]
  let A := Localization.Away d
  let B := Localization.Away (s d)
  let F := Localization.awayMap s.toRingHom d
  let : Algebra A B := F.toAlgebra
  let x : Fin 2 → B := fun i => algebraMap (R) B (MvPolynomial.X i)
  have hcomm (r : R) : F (algebraMap (R) A r) = algebraMap (R) B (s r) := by
    exact IsLocalization.map_eq (M := Submonoid.powers d) (T := Submonoid.powers (s d)) _ _
  have hint (i : Fin 2) : IsIntegral A (x i) := by
    obtain ⟨q, _, ⟨b, hb⟩, he⟩ := h i
    let Q := q * Polynomial.C b
    have hd : Q.leadingCoeff = d := by
      simp only [Q, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hb]
    have hQ : Q.eval₂ s.toRingHom (MvPolynomial.X i) = 0 := by
      rw [show Q = q * Polynomial.C b from rfl, Polynomial.eval₂_mul, show q.eval₂ s.toRingHom (MvPolynomial.X i) = 0 from he,
        zero_mul]
    have hpow : Q.leadingCoeff ∈ Submonoid.powers d := hd ▸ Submonoid.mem_powers _
    exact RingHom.isIntegralElem_localization_at_leadingCoeff
      (Rₘ := A) (Sₘ := B) s.toRingHom (MvPolynomial.X i) Q hQ _ hpow
  let T := Algebra.adjoin A (Set.range x)
  have hpoly (r : R) : algebraMap (R) B r ∈ T := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      have hC : s (MvPolynomial.C a) = MvPolynomial.C a := s.commutes a
      rw [← hC, ← hcomm]
      exact T.algebraMap_mem _
    | add u v hu hv =>
      rw [map_add]
      exact T.add_mem hu hv
    | mul_X u i hu =>
      rw [map_mul]
      exact T.mul_mem hu (Algebra.subset_adjoin (Set.mem_range_self i))
  have htop : T = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (s d) z
    have hu := IsLocalization.map_units A (⟨d, Submonoid.mem_powers d⟩ : Submonoid.powers d)
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    have haz : algebraMap (R) B (s d) * F b = 1 := by
      rw [← hcomm d, ← map_mul, show algebraMap (R) A d * b = 1 from hb, map_one]
    have hz : z = algebraMap (R) B r * F b ^ n := by
      rw [← hr, mul_assoc, ← mul_pow, haz, one_pow, mul_one]
    rw [hz]
    exact T.mul_mem (hpoly r) (T.pow_mem (T.algebraMap_mem b) n)
  change Module.Finite A B
  constructor
  have hfg := fg_adjoin_of_finite (Set.finite_range x) (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  rwa [show Algebra.adjoin A (Set.range x) = ⊤ from htop] at hfg

private theorem rational_descent (a : ℕ → ℚ) (L : Type) [Field L] [CharZero L]
    (num den : Polynomial L) (hd : den.coeff 0 ≠ 0)
    (he : den.toPowerSeries * PowerSeries.mk (fun n => algebraMap ℚ L (a n)) =
      num.toPowerSeries) :
    ∃ r s : Polynomial ℚ, s.coeff 0 ≠ 0 ∧
      s.toPowerSeries * PowerSeries.mk a = r.toPowerSeries := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hd
  let project (q : Polynomial L) : Polynomial ℚ :=
    ⟨⟨q.toFinsupp.coeff.mapRange φ (map_zero φ)⟩⟩
  have hc (q : Polynomial L) (n : ℕ) : (project q).coeff n = φ (q.coeff n) := rfl
  have hm (c : L) (q : ℚ) : φ (c * algebraMap ℚ L q) = φ c * q := by
    rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  refine ⟨project num, project den, by rw [hc, hφ]; exact one_ne_zero, ?_⟩
  apply PowerSeries.ext
  intro n
  have h := congrArg (fun f : PowerSeries L => φ (PowerSeries.coeff n f)) he
  simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk,
    map_sum, hm] at h
  simpa only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk, hc] using h

private theorem matrix_trace_rational {L : Type*} [Field L] {k : ℕ}
    (B M : Matrix (Fin k) (Fin k) L) :
    ∃ num den : Polynomial L, den.coeff 0 ≠ 0 ∧
      den.toPowerSeries * PowerSeries.mk (fun n => (B * M ^ n).trace) =
        num.toPowerSeries := by
  let P := M.charpoly
  let d := P.natDegree
  let Q := P.reverse
  let S := PowerSeries.mk (fun n => (B * M ^ n).trace)
  let T := Q.toPowerSeries * S
  have hQdeg : Q.natDegree ≤ d := P.reverse_natDegree_le
  have hQ : Q.coeff 0 = 1 := by simpa only [Q, P, Polynomial.coeff_zero_reverse] using
    M.charpoly_monic.leadingCoeff
  have hMP : ∑ i ∈ range (d + 1), P.coeff i • M ^ i = 0 := by
    simpa only [Polynomial.aeval_eq_sum_range, d, Algebra.smul_def] using M.aeval_self_charpoly
  have hcoeff (n : ℕ) (hn : d ≤ n) : PowerSeries.coeff n T = 0 := by
    have hconvolution :
        PowerSeries.coeff n T =
          ∑ i ∈ range (d + 1), Q.coeff i * (B * M ^ (n - i)).trace := by
      simp only [T, PowerSeries.coeff_mul, Polynomial.coeff_coe, S, PowerSeries.coeff_mk,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      symm
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      rw [mem_range, not_lt] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i), zero_mul]
    rw [hconvolution]
    calc
      (∑ i ∈ range (d + 1), Q.coeff i * (B * M ^ (n - i)).trace) =
          ∑ i ∈ range (d + 1), Q.coeff (d - i) * (B * M ^ (n - (d - i))).trace := by
            simpa only [Nat.add_sub_cancel] using
              (sum_range_reflect (fun i => Q.coeff i * (B * M ^ (n - i)).trace) (d + 1)).symm
      _ = (B * M ^ (n - d) * (∑ i ∈ range (d + 1), P.coeff i • M ^ i)).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        apply sum_congr rfl
        intro i hi
        have hi' : i ≤ d := by simpa using hi
        rw [show Q.coeff (d - i) = P.coeff i by
          rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _),
            Nat.sub_sub_self hi']]
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, ← pow_add]
        rw [show n - (d - i) = n - d + i by omega]
      _ = 0 := by rw [hMP, mul_zero, Matrix.trace_zero]
  refine ⟨PowerSeries.trunc d T, Q, hQ ▸ one_ne_zero, ?_⟩
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff n T = _
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split
  · rfl
  · exact hcoeff n (by omega)

private theorem good_of_trace {α : Type*} (F : ℕ → Set α)
    (hF : ∃ N : ℕ, ∀ n ≥ N, (F n).Finite)
    (h : ∃ (start k : ℕ) (L : Type) (inst : Field L),
      letI : Field L := inst
      ∃ (_ : CharZero L) (B M : Matrix (Fin k) (Fin k) L),
        ∀ n, ((F (start + n)).ncard : L) = (B * M ^ n).trace) :
    ∃ start : ℕ, (∀ n ≥ start, (F n).Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n => ((F (start + n)).ncard : ℚ)) =
          num.toPowerSeries := by
  obtain ⟨a, k, L, inst, hL, B, M, he⟩ := h
  let : Field L := inst
  let : CharZero L := hL
  let b : ℕ → ℚ := fun n => ((F (a + n)).ncard : ℚ)
  have hh : (fun n => algebraMap ℚ L (b n)) = fun n => (B * M ^ n).trace := by
    funext n
    simpa only [b, map_natCast] using he n
  obtain ⟨num, den, hd, htrace⟩ := matrix_trace_rational B M
  obtain ⟨numQ, denQ, hdQ, heQ⟩ := rational_descent b L num den hd (by rwa [hh])
  obtain ⟨N, hN⟩ := hF
  obtain ⟨r, hr⟩ := rational_shift b numQ denQ heQ N
  refine ⟨a + N, fun n hn => hN n (by omega), r, denQ, hdQ, ?_⟩
  simpa only [b, Nat.add_assoc] using hr

private theorem good_union {α : Type*} (A B : ℕ → Set α) :
    let Good := fun (F : ℕ → Set α) =>
      ∃ start : ℕ, (∀ n ≥ start, (F n).Finite) ∧
        ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
          den.toPowerSeries * PowerSeries.mk (fun n => ((F (start + n)).ncard : ℚ)) =
            num.toPowerSeries
    Good A → Good B → (∀ n, Disjoint (A n) (B n)) → Good (fun n => A n ∪ B n) := by
  intro Good hA hB hd
  obtain ⟨a, ha, na, da, hda, hea⟩ := hA
  obtain ⟨b, hb, nb, db, hdb, heb⟩ := hB
  let k := max a b
  have hak : a ≤ k := le_max_left _ _
  have hbk : b ≤ k := le_max_right _ _
  obtain ⟨na', ha'⟩ := rational_shift _ na da hea (k - a)
  obtain ⟨nb', hb'⟩ := rational_shift _ nb db heb (k - b)
  simp only [← Nat.add_assoc, Nat.add_sub_of_le hak] at ha'
  simp only [← Nat.add_assoc, Nat.add_sub_of_le hbk] at hb'
  have hden : (da * db).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero hda hdb
  refine ⟨k, fun n hn => (ha n (hak.trans hn)).union (hb n (hbk.trans hn)),
    db * na' + da * nb', da * db, hden, ?_⟩
  let SA := PowerSeries.mk (fun n => ((A (k + n)).ncard : ℚ))
  let SB := PowerSeries.mk (fun n => ((B (k + n)).ncard : ℚ))
  have hs : PowerSeries.mk (fun n => (((A (k + n)) ∪ (B (k + n))).ncard : ℚ)) =
      SA + SB := by
    apply PowerSeries.ext
    intro n
    have hn : k ≤ k + n := Nat.le_add_right _ _
    rw [PowerSeries.coeff_mk, map_add, Set.ncard_union_eq (hd (k + n))
      (ha _ (hak.trans hn)) (hb _ (hbk.trans hn)), Nat.cast_add]
    simp only [SA, SB, PowerSeries.coeff_mk]
  rw [hs]
  change ((da * db : Polynomial ℚ) : PowerSeries ℚ) * (SA + SB) =
      ((db * na' + da * nb' : Polynomial ℚ) : PowerSeries ℚ)
  rw [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    ← ha', ← hb']
  ring

private theorem finite_point_period (p : ℕ) [Fact p.Prime] (S : Set (AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)))
    (hS : S.Finite) : ∃ d > 0, ∀ n, ∀ z ∈ S,
      (z.1 ^ (p ^ (n + d)), z.2 ^ (p ^ (n + d))) = (z.1 ^ (p ^ n), z.2 ^ (p ^ n)) := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let T : Set K := Prod.fst '' S ∪ Prod.snd '' S
  let E := IntermediateField.adjoin (ZMod p) T
  have hT : T.Finite := (hS.image Prod.fst).union (hS.image Prod.snd)
  let : Finite T := hT
  let : FiniteDimensional (ZMod p) E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let : Finite E := Module.finite_of_finite (ZMod p)
  let : Fintype E := Fintype.ofFinite E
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

-- Either the image lies in a plane curve or the coordinates are integral after localization.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f g h : MvPolynomial (Fin 2) (ZMod p)), h ≠ 0 →
    let s := MvPolynomial.aeval (R := ZMod p) ![f, g]
    ∃ d : MvPolynomial (Fin 2) (ZMod p), d ≠ 0 ∧
      (s d = 0 ∨ AlgebraicIndependent (ZMod p) ![f, g] ∧ h ∣ s d ∧
        ∀ i : Fin 2, ∃ q : Polynomial (MvPolynomial (Fin 2) (ZMod p)),
          q ≠ 0 ∧ q.leadingCoeff ∣ d ∧ q.eval₂ s.toRingHom (MvPolynomial.X i) = 0)

-- The graph projection over the target principal open is a finite morphism.
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f g d : MvPolynomial (Fin 2) (ZMod p)), d ≠ 0 →
    AlgebraicIndependent (ZMod p) ![f, g] →
    (Localization.awayMap (MvPolynomial.aeval (R := ZMod p) ![f, g]).toRingHom d).Finite →
    let K := AlgebraicClosure (ZMod p)
    let v := fun (z : K × K) => MvPolynomial.aeval (R := ZMod p) ![z.1, z.2]
    let m := fun z => (v z f, v z g)
    let F := fun n => {z | v (m z) d ≠ 0 ∧ m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
    ∃ (start k : ℕ) (L : Type) (inst : Field L),
      letI : Field L := inst
      ∃ (_ : CharZero L) (B M : Matrix (Fin k) (Fin k) L),
        ∀ n, ((F (start + n)).ncard : L) = (B * M ^ n).trace

-- Both graph projections land on the same proper plane curve.
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f g d h : MvPolynomial (Fin 2) (ZMod p)), d ≠ 0 →
    let K := AlgebraicClosure (ZMod p)
    let v := fun (z : K × K) => MvPolynomial.aeval (R := ZMod p) ![z.1, z.2]
    let m := fun z => (v z f, v z g)
    let S : Set (K × K) := {z | v z h ≠ 0 ∧ v z d = 0 ∧ v (m z) d = 0}
    let F := fun n => {z ∈ S | m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
    ¬ S.Finite → (∀ y, {z ∈ S | m z = y}.Finite) →
    ∃ (start k : ℕ) (L : Type) (inst : Field L),
      letI : Field L := inst
      ∃ (_ : CharZero L) (B M : Matrix (Fin k) (Fin k) L),
        ∀ n, ((F (start + n)).ncard : L) = (B * M ^ n).trace

theorem main : H1 → H2 → H3 → OMA.R_mo_50672_R1_H3_R1.H1 := by
  intro certificate core curve p hp f g h
  let K := AlgebraicClosure (ZMod p)
  let v := fun (z : K × K) => MvPolynomial.aeval (R := ZMod p) ![z.1, z.2]
  let m := fun z => (v z f, v z g)
  let fr (n : ℕ) (z : K × K) := (z.1 ^ (p ^ n), z.2 ^ (p ^ n))
  let fixed (S : Set (K × K)) (n : ℕ) := {z ∈ S | m z = fr n z}
  let Good (F : ℕ → Set (K × K)) :=
    ∃ start : ℕ, (∀ n ≥ start, (F n).Finite) ∧
      ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
        den.toPowerSeries * PowerSeries.mk (fun n => ((F (start + n)).ncard : ℚ)) =
          num.toPowerSeries
  let S : Set (K × K) := {z | v z h ≠ 0}
  change (∀ y, {z ∈ S | m z = y}.Finite) → Good (fixed S)
  intro hfib
  have finite_good (A : Set (K × K)) (hA : A.Finite) : Good (fixed A) := by
    obtain ⟨d, hd, hperiod⟩ := finite_point_period p A hA
    have hpA (n : ℕ) : fixed A (n + d) = fixed A n := by
      ext z
      change (z ∈ A ∧ m z = fr (n + d) z) ↔ (z ∈ A ∧ m z = fr n z)
      exact and_congr_right fun hz => by rw [show fr (n + d) z = fr n z from hperiod n z hz]
    refine ⟨0, fun n _ => hA.subset (fun _ hz => hz.1), ?_⟩
    simpa only [Nat.zero_add] using periodic_rational
      (fun n => ((fixed A n).ncard : ℚ)) d hd (fun n => by rw [hpA])
  by_cases hh : h = 0
  · apply finite_good
    exact Set.finite_empty.subset fun z hz => hz (by rw [hh, map_zero])
  obtain ⟨N, hN⟩ := eventually_finite_plane p f g
  have hf (A : Set (K × K)) : ∃ N : ℕ, ∀ n ≥ N, (fixed A n).Finite :=
    ⟨N, fun n hn => (hN n hn).subset fun z hz => hz.2⟩
  obtain ⟨d, hd, hc⟩ := certificate p f g h hh
  have source_zero_iff (z : K × K) (n : ℕ) (hm : m z = fr n z) :
      v (m z) d = 0 ↔ v z d = 0 := by
    have he : v (m z) d = (v z d) ^ (p ^ n) :=
      (congrArg (fun w => v w d) hm).trans (value_frobenius d z n)
    rw [he]
    constructor
    · exact eq_zero_of_pow_eq_zero
    · intro hz
      rw [hz, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  let T : Set (K × K) := {z | v z h ≠ 0 ∧ v z d = 0 ∧ v (m z) d = 0}
  have hT : Good (fixed T) := by
    by_cases ht : T.Finite
    · exact finite_good T ht
    · apply good_of_trace _ (hf T)
      exact curve p f g d h hd ht fun y =>
        (hfib y).subset fun z hz => ⟨hz.1.1, hz.2⟩
  rcases hc with hdep | ⟨hind, hdvd, hcoord⟩
  · have he : fixed T = fixed S := by
      funext n
      ext z
      change ((v z h ≠ 0 ∧ v z d = 0 ∧ v (m z) d = 0) ∧ m z = fr n z) ↔
        (v z h ≠ 0 ∧ m z = fr n z)
      refine ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ?_⟩
      have hm : v (m z) d = 0 := by
        rw [← show v z (MvPolynomial.aeval (R := ZMod p) ![f, g] d) = v (m z) d from
          value_substitution f g d z, hdep, map_zero]
      exact ⟨⟨hz.1, (source_zero_iff z n hz.2).mp hm, hm⟩, hz.2⟩
    exact he ▸ hT
  · let U : Set (K × K) := {z | v (m z) d ≠ 0}
    have hU : Good (fixed U) :=
      good_of_trace _ (hf U) (core p f g d hd hind (localized_finite f g d hcoord))
    have hUS : U ⊆ S := by
      obtain ⟨q, hq⟩ := hdvd
      intro z hz
      change v (m z) d ≠ 0 at hz
      intro hzero
      have he : v z (MvPolynomial.aeval (R := ZMod p) ![f, g] d) = v (m z) d :=
        value_substitution f g d z
      exact hz (by rw [← he, hq, map_mul, hzero, zero_mul])
    have he : (fun n => fixed U n ∪ fixed T n) = fixed S := by
      funext n
      ext z
      change (z ∈ U ∧ m z = fr n z) ∨ (z ∈ T ∧ m z = fr n z) ↔
        z ∈ S ∧ m z = fr n z
      refine ⟨?_, ?_⟩
      · rintro (⟨hz, hm⟩ | ⟨hz, hm⟩)
        · exact ⟨hUS hz, hm⟩
        · exact ⟨hz.1, hm⟩
      · rintro ⟨hz, hm⟩
        by_cases hv : v (m z) d = 0
        · exact Or.inr ⟨⟨hz, (source_zero_iff z n hm).mp hv, hv⟩, hm⟩
        · exact Or.inl ⟨hv, hm⟩
    rw [← he]
    exact good_union _ _ hU hT fun n => Set.disjoint_left.mpr
      fun z hzU hzT => hzU.1 hzT.1.2.2

end OMA.R_mo_50672_R1_H3_R1_H1_R1
