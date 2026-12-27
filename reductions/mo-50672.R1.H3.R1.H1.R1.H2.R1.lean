import OMAReductions.R_mo_50672_R1_H3_R1_H1_R1

import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1

private theorem eval_subst {p : ℕ} [Fact p.Prime] (f g q : MvPolynomial (Fin 2) (ZMod p)) (z : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) :
    let v := fun (w : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) => MvPolynomial.aeval (R := ZMod p) ![w.1, w.2]
    v z (MvPolynomial.aeval (R := ZMod p) ![f, g] q) = v (v z f, v z g) q := by
  simp only [MvPolynomial.aeval_def]
  rw [show algebraMap (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.C from rfl, ← MvPolynomial.eval₂_assoc]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem point_count {p : ℕ} [Fact p.Prime] (f g d : MvPolynomial (Fin 2) (ZMod p)) (n : ℕ) :
    let s := MvPolynomial.aeval (R := ZMod p) ![f, g]
    let B := Localization.Away (s d)
    let j := algebraMap (MvPolynomial (Fin 2) (ZMod p)) B
    let K := AlgebraicClosure (ZMod p)
    let v := fun (z : K × K) => MvPolynomial.aeval (R := ZMod p) ![z.1, z.2]
    let m := fun z => (v z f, v z g)
    let F : Set (B →+* K) :=
      {u | ∀ a : MvPolynomial (Fin 2) (ZMod p), u (j (s a)) = (u (j a)) ^ (p ^ n)}
    let G : Set (K × K) :=
      {z | v (m z) d ≠ 0 ∧ m z = (z.1 ^ (p ^ n), z.2 ^ (p ^ n))}
    F.ncard = G.ncard := by
  classical
  intro s B j K v m F G
  let pair (u : B →+* K) : K × K := (u (j (MvPolynomial.X 0)), u (j (MvPolynomial.X 1)))
  have heval (u : B →+* K) : u.comp j = (v (pair u)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun
        (Subsingleton.elim ((u.comp j).comp MvPolynomial.C)
          ((v (pair u)).toRingHom.comp MvPolynomial.C)) a
    · intro i
      fin_cases i <;> simp [v, pair]
  have hval (u : B →+* K) (q : MvPolynomial (Fin 2) (ZMod p)) : u (j q) = v (pair u) q :=
    RingHom.congr_fun (heval u) q
  have himage (u : B →+* K) :
      u ∈ F → pair u ∈ G := by
    intro hu
    change ∀ a : MvPolynomial (Fin 2) (ZMod p), u (j (s a)) = (u (j a)) ^ (p ^ n) at hu
    change v (m (pair u)) d ≠ 0 ∧
      m (pair u) = ((pair u).1 ^ (p ^ n), (pair u).2 ^ (p ^ n))
    refine ⟨?_, Prod.ext ?_ ?_⟩
    · have hu' := IsUnit.map u (IsLocalization.Away.algebraMap_isUnit (S := B) (s d))
      rw [show u (algebraMap (MvPolynomial (Fin 2) (ZMod p)) B (s d)) = v (pair u) (s d) from hval u _,
        show v (pair u) (s d) = v (m (pair u)) d from eval_subst f g d (pair u)] at hu'
      exact hu'.ne_zero
    · change v (pair u) f = (u (j (MvPolynomial.X 0))) ^ (p ^ n)
      rw [← hval u f]
      simpa [s] using hu (MvPolynomial.X 0)
    · change v (pair u) g = (u (j (MvPolynomial.X 1))) ^ (p ^ n)
      rw [← hval u g]
      simpa [s] using hu (MvPolynomial.X 1)
  apply Set.ncard_congr'
  apply Equiv.ofBijective (fun u : F =>
    (⟨pair u.1, himage u.1 u.2⟩ : G))
  constructor
  · intro u w h
    have hp : pair u.1 = pair w.1 := congrArg Subtype.val h
    apply Subtype.ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (s d))
    change u.1.comp j = w.1.comp j
    rw [heval, heval, hp]
  · intro z
    have hz : v (m z.1) d ≠ 0 ∧
        m z.1 = (z.1.1 ^ (p ^ n), z.1.2 ^ (p ^ n)) := z.2
    have hd : IsUnit ((v z.1).toRingHom (s d)) := by
      apply isUnit_iff_ne_zero.mpr
      change v z.1 (s d) ≠ 0
      rw [show v z.1 (s d) = v (m z.1) d from eval_subst f g d z.1]
      exact hz.1
    let u : B →+* K := IsLocalization.Away.lift (s d) hd
    have hul (q : MvPolynomial (Fin 2) (ZMod p)) : u (j q) = v z.1 q := IsLocalization.Away.lift_eq (s d) hd q
    have hpow : (u.comp (j.comp s.toRingHom)) =
        (iterateFrobenius K p n).comp (u.comp j) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        exact RingHom.congr_fun
          (Subsingleton.elim ((u.comp (j.comp s.toRingHom)).comp MvPolynomial.C)
            (((iterateFrobenius K p n).comp (u.comp j)).comp MvPolynomial.C)) a
      · intro i
        change u (j (s (MvPolynomial.X i))) = (u (j (MvPolynomial.X i))) ^ (p ^ n)
        rw [hul, hul]
        fin_cases i
        · simpa [s, m, v] using congrArg Prod.fst hz.2
        · simpa [s, m, v] using congrArg Prod.snd hz.2
    refine ⟨⟨u, fun q => RingHom.congr_fun hpow q⟩, Subtype.ext ?_⟩
    simp [pair, hul, v]

-- For affine finite-type correspondences with quasi-finite second projection,
-- Shuddhodan, arXiv 1901.02827v3, Theorem 1.0.3(2) gives rationality.
-- Use the spectra after extension to the algebraic closure. The two maps on
-- geometric points are precomposition, and target Frobenius raises values
-- to powers of p. Removing the initial power of the series gives the tail.
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Type) [CommRing A] [CommRing B]
    [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    [Algebra.FiniteType (ZMod p) A] [Algebra.FiniteType (ZMod p) B]
    (left right : A →ₐ[ZMod p] B), right.toRingHom.QuasiFinite →
    ∃ start : ℕ, ∃ num den : Polynomial ℚ, den.coeff 0 ≠ 0 ∧
      den.toPowerSeries * PowerSeries.mk (fun n =>
        (({u : B →+* AlgebraicClosure (ZMod p) | ∀ a : A,
          u (right a) = (u (left a)) ^ (p ^ (start + n))}).ncard : ℚ)) =
          num.toPowerSeries

-- A rational sequence is represented by the trace of a matrix power with a fixed factor.
def H2 : Prop :=
  ∀ (a : ℕ → ℚ) (num den : Polynomial ℚ), den.coeff 0 ≠ 0 →
    den.toPowerSeries * PowerSeries.mk a = num.toPowerSeries →
      ∃ k : ℕ, ∃ B M : Matrix (Fin k) (Fin k) ℚ,
        ∀ n, a n = (B * M ^ n).trace

theorem main : H1 → H2 → OMA.R_mo_50672_R1_H3_R1_H1_R1.H2 := by
  classical
  intro affine realize p hp f g d _ _ hfinite
  let s := MvPolynomial.aeval (R := ZMod p) ![f, g]
  let B := Localization.Away (s d)
  let A := Localization.Away d
  let R := MvPolynomial (Fin 2) (ZMod p)
  let j := algebraMap R B
  let left : R →ₐ[ZMod p] B := IsScalarTower.toAlgHom (ZMod p) R B
  let right := left.comp s
  let j' := algebraMap R A
  let t : A →+* B := Localization.awayMap s.toRingHom d
  have hfac : right.toRingHom = t.comp j' := by
    apply RingHom.ext
    intro a
    change j (s a) = t (j' a)
    symm
    exact IsLocalization.map_eq (M := Submonoid.powers d)
      (T := Submonoid.powers (s d)) _ _
  have hqf : right.toRingHom.QuasiFinite := by
    rw [hfac]
    exact (RingHom.QuasiFinite.of_finite hfinite).comp
      (RingHom.QuasiFinite.holdsForLocalizationAway A d)
  let : Algebra.FiniteType R B :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (s d)) B
  let : Algebra.FiniteType (ZMod p) B :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType (ZMod p) R) inferInstance
  obtain ⟨start, num, den, hd, hc⟩ := affine p R B left right hqf
  let a := fun n => (({u : B →+* AlgebraicClosure (ZMod p) | ∀ q : R,
    u (j (s q)) = (u (j q)) ^ (p ^ (start + n))}).ncard : ℚ)
  obtain ⟨k, P, M, hM⟩ := realize a num den hd hc
  refine ⟨start, k, ℚ, inferInstance, inferInstance, P, M, fun n => ?_⟩
  have he := point_count f g d (start + n)
  exact (congrArg (fun r : ℕ => (r : ℚ)) he).symm.trans (hM n)

end OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1
