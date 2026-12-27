import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

import Mathlib

-- Credit: @drdedge

/-!
# Horizontal Kummer divisors over a regular special fibre

At a point of a relative curve over a discrete valuation ring, reduction
of a saturated ideal is an ideal on a regular curve. Its generator lifts
by Nakayama. This gives a principal power factorisation of a vertical unit
from divisibility of its divisor on the generic fibre.
-/

namespace KummerHorizontal

variable {A B : Type*} [CommRing A] [CommRing B]

theorem principal_of_reduction [IsNoetherianRing A] [IsPrincipalIdealRing B]
    {t : A} (hj : t ∈ Ideal.jacobson (⊥ : Ideal A)) (f : A →+* B)
    (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {t})
    (I : Ideal A) (hs : ∀ x, t * x ∈ I → x ∈ I) :
    ∃ b : A, Ideal.span {b} = I := by
  let J := I.map f
  let z := Submodule.IsPrincipal.generator J
  have hz : z ∈ I.map f := Submodule.IsPrincipal.generator_mem J
  obtain ⟨b, hb, eb⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hz
  have hJ : Ideal.span {f b} = I.map f := by
    rw [eb]
    exact Ideal.span_singleton_generator J
  refine ⟨b, le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hb) ?_⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian I)
    ((Ideal.span_singleton_le_iff_mem _).mpr hj)
  intro x hx
  have hh : f x ∈ Ideal.span {f b} := by
    rw [hJ]
    exact Ideal.mem_map_of_mem f hx
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hh
  obtain ⟨c, rfl⟩ := hf d
  have hker : x - c * b ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_mul, hd, sub_self]
  rw [hk, Ideal.mem_span_singleton] at hker
  obtain ⟨y, hy⟩ := hker
  have hy' : y ∈ I := hs y (hy ▸ I.sub_mem hx (I.mul_mem_left c hb))
  refine Submodule.mem_sup.mpr ⟨c * b, Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩,
    t * y, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) hy', ?_⟩
  rw [← hy]
  abel

variable [IsDomain A]

theorem saturated_dvd {t b : A} (ht : Prime t) (hb : ¬ t ∣ b) (x : A)
    (h : b ∣ t * x) : b ∣ x := by
  obtain ⟨y, e⟩ := h
  have hy : t ∣ y := (ht.dvd_or_dvd (show t ∣ b * y from ⟨x,e.symm⟩)).resolve_left hb
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, mul_left_cancel₀ ht.ne_zero (e.trans (mul_left_comm _ _ _))⟩

theorem saturated_dvd_pow {t b : A} (ht : Prime t) (hb : ¬ t ∣ b) (n : ℕ) (x : A)
    (h : b ∣ t ^ n * x) : b ∣ x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (saturated_dvd ht hb _ h)

variable {S : Type*} [CommRing S] [Algebra A S]

theorem principal_contract {t b : A} [IsLocalization.Away t S]
    (ht : Prime t) (hb : ¬ t ∣ b) :
    ((Ideal.span {b}).map (algebraMap A S)).under A = Ideal.span {b} := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  rw [Ideal.mem_under, IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers t)] at hx
  obtain ⟨_, ⟨n, rfl⟩, h⟩ := hx
  exact Ideal.mem_span_singleton.mpr
    (saturated_dvd_pow ht hb n x (Ideal.mem_span_singleton.mp h))

/-- A principal generic divisor that is an ℓ-fold ideal power is an ℓ-fold
power up to a unit on the local chart. A prime vertical parameter and a
principal ideal special fibre suffice. -/
theorem local_power [IsNoetherianRing A] [IsPrincipalIdealRing B]
    {t F : A} (ht : Prime t) (hj : t ∈ Ideal.jacobson (⊥ : Ideal A))
    (f : A →+* B) (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {t})
    [IsLocalization.Away t S] (hF : ¬ t ∣ F) {l : ℕ} (hl : 0 < l)
    (J : Ideal S) (he : J ^ l = Ideal.span {algebraMap A S F}) :
    ∃ b : A, ¬ t ∣ b ∧ ∃ u : Aˣ, b ^ l * (u : A) = F := by
  have hs : ∀ x, t * x ∈ J.under A → x ∈ J.under A := by
    intro x hx
    rw [Ideal.mem_under, map_mul] at hx
    rw [Ideal.mem_under]
    exact (J.unit_mul_mem_iff_mem (IsLocalization.Away.algebraMap_isUnit t)).mp hx
  obtain ⟨b,hb⟩ := principal_of_reduction hj f hf hk (J.under A) hs
  have hFI : F ∈ J.under A := by
    rw [Ideal.mem_under]
    have h : algebraMap A S F ∈ J ^ l := by
      rw [he]
      exact Ideal.mem_span_singleton_self _
    simpa only [pow_one] using (Ideal.pow_le_pow_right (show 1 ≤ l from hl) h)
  have htb : ¬ t ∣ b := by
    rw [← hb, Ideal.mem_span_singleton] at hFI
    exact fun h => hF (dvd_trans h hFI)
  refine ⟨b, htb, ?_⟩
  have eq : (Ideal.span {b ^ l}).map (algebraMap A S) =
      (Ideal.span {F}).map (algebraMap A S) := by
    rw [← Ideal.span_singleton_pow, hb, Ideal.map_pow,
      IsLocalization.map_under (Submonoid.powers t) S J, he,
      Ideal.map_span, Set.image_singleton]
  have eqA := congrArg (fun U : Ideal S => U.under A) eq
  change ((Ideal.span {b ^ l}).map (algebraMap A S)).under A =
    ((Ideal.span {F}).map (algebraMap A S)).under A at eqA
  rw [principal_contract ht (show ¬ t ∣ b ^ l from fun h => htb (ht.dvd_of_dvd_pow h)),
    principal_contract ht hF] at eqA
  exact Ideal.span_singleton_eq_span_singleton.mp eqA

end KummerHorizontal

/-!
# From divisibility of orders to an ideal power

The generic fibre is a Dedekind domain. The hypothesis on each height-one
valuation gives divisibility of the corresponding exponent in the ideal
factorisation.
-/

open IsDedekindDomain UniqueFactorizationMonoid
open scoped WithZero

namespace KummerHorizontal

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

theorem ideal_power {l : ℕ} {F : A} (hF : F ≠ 0)
    (h : ∀ v : HeightOneSpectrum A, ∃ k : ℤ,
      v.intValuation F = WithZero.exp (k * (l : ℤ))) :
    ∃ J : Ideal A, J ^ l = Ideal.span {F} := by
  classical
  let I := Ideal.span {F}
  have hI : I ≠ ⊥ := Submodule.span_singleton_eq_bot.mp.mt hF
  let M := normalizedFactors I
  have hd : ∀ P ∈ M.toFinset, l ∣ M.count P := by
    intro P hP
    have hm : P ∈ normalizedFactors I := Multiset.mem_toFinset.mp hP
    let v : HeightOneSpectrum A :=
      ⟨P, ((Ideal.mem_normalizedFactors_iff hI).mp hm).1, ne_zero_of_mem_normalizedFactors hm⟩
    obtain ⟨k, hk⟩ := h v
    rw [v.intValuation_eq_exp_neg_multiplicity hF, WithZero.exp_inj,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors v.irreducible hI,
      normalize_eq] at hk
    change -(M.count P : ℤ) = k * (l : ℤ) at hk
    rw [← Int.natCast_dvd_natCast]
    exact ⟨-k, by rw [mul_neg, mul_comm, ← hk, neg_neg]⟩
  refine ⟨∏ P ∈ M.toFinset, P ^ (M.count P / l), ?_⟩
  change (∏ P ∈ M.toFinset, P ^ (M.count P / l)) ^ l = I
  calc
    _ = ∏ P ∈ M.toFinset, P ^ M.count P := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro P hP
      rw [← pow_mul, Nat.div_mul_cancel (hd P hP)]
    _ = M.prod := (Finset.prod_multiset_count M).symm
    _ = I := Ideal.prod_normalizedFactors_eq_self hI

end KummerHorizontal

/-!
# Finite lattices of simultaneous sections on two charts

Embed the arithmetic chart modules in rational coordinates over R(T).
A common denominator puts the finite lists of coordinates into R[T].
One chart then gives polynomial coordinates, and the opposite chart
bounds the degrees. The completed ambient ring is only an R-module here.
-/

noncomputable section

open scoped Polynomial nonZeroDivisors

namespace KummerLattice

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [Algebra R[X] K] [IsScalarTower R R[X] K] [IsFractionRing R[X] K]

def ray (R : Type*) [CommRing R] [Algebra R K] (x : K) (S : Finset K) : Submodule R K :=
  Submodule.span R {y | ∃ a ∈ S, ∃ n : ℕ, y = x ^ n * a}

private theorem denominator_bound (R : Type*) [CommRing R] [IsDomain R] [Algebra R[X] K]
    [IsFractionRing R[X] K] (S : Finset K) :
    ∃ (g : K) (N : ℕ), g ≠ 0 ∧ ∀ z ∈ S, ∃ p : R[X],
      algebraMap R[X] K p = g * z ∧ p.natDegree ≤ N := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (R[X])⁰ S
  let g := algebraMap R[X] K b.val
  have hg : g ≠ 0 := (IsLocalization.map_units K b).ne_zero
  have h (a : S) : ∃ p : R[X], algebraMap R[X] K p = g * a.val := by
    obtain ⟨p, hp⟩ := hb a a.property
    exact ⟨p, hp.trans (Algebra.smul_def _ _)⟩
  choose p hp using h
  refine ⟨g, Finset.univ.sup fun a : S => (p a).natDegree, hg, fun z hz => ?_⟩
  exact ⟨p ⟨z, hz⟩, hp _, Finset.le_sup (f := fun a : S => (p a).natDegree)
    (Finset.mem_univ (⟨z, hz⟩ : S))⟩

private theorem scalar (r : R) :
    algebraMap R[X] K (Polynomial.C r) = algebraMap R K r :=
  (IsScalarTower.algebraMap_apply R R[X] K r).symm

private theorem positive {g z : K} {N : ℕ} {S : Finset K}
    (hg : ∀ a ∈ S, ∃ p : R[X], algebraMap R[X] K p = g * a ∧ p.natDegree ≤ N)
    (hz : z ∈ ray R (algebraMap R[X] K Polynomial.X) S) :
    ∃ p : R[X], algebraMap R[X] K p = g * z := by
  unfold ray at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, n, rfl⟩ := hy
    obtain ⟨p, hp, _⟩ := hg _ ha
    exact ⟨Polynomial.X ^ n * p, by rw [map_mul, map_pow, hp, mul_left_comm]⟩
  | zero => exact ⟨0, by rw [map_zero, mul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p + q, by rw [map_add, hp, hq, mul_add]⟩
  | smul r a _ ha =>
    obtain ⟨p, hp⟩ := ha
    exact ⟨Polynomial.C r * p, by rw [map_mul, scalar, hp, Algebra.smul_def, mul_left_comm]⟩

private theorem negative {g z : K} {N : ℕ} {S : Finset K}
    (hg : ∀ a ∈ S, ∃ p : R[X], algebraMap R[X] K p = g * a ∧ p.natDegree ≤ N)
    (hz : z ∈ ray R (algebraMap R[X] K Polynomial.X)⁻¹ S) :
    ∃ (n : ℕ) (p : R[X]), algebraMap R[X] K p =
       (algebraMap R[X] K Polynomial.X) ^ n * (g * z) ∧ p.natDegree ≤ N + n := by
  unfold ray at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, n, rfl⟩ := hy
    obtain ⟨p, hp, hd⟩ := hg _ ha
    have hx : algebraMap R[X] K Polynomial.X ≠ 0 := by
      intro h
      exact Polynomial.X_ne_zero (IsFractionRing.injective R[X] K (h.trans (map_zero _).symm))
    refine ⟨n, p, ?_, hd.trans (Nat.le_add_right _ _)⟩
    rw [hp, inv_pow, mul_left_comm, mul_inv_cancel_left₀ (pow_ne_zero n hx)]
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, p, hp, dp⟩ := ha
    obtain ⟨m, q, hq, dq⟩ := hb
    refine ⟨n + m, Polynomial.X ^ m * p + Polynomial.X ^ n * q, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hp, hq, pow_add]
      ring
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply Polynomial.natDegree_mul_le.trans
        rw [Polynomial.natDegree_X_pow]
        omega
      · apply Polynomial.natDegree_mul_le.trans
        rw [Polynomial.natDegree_X_pow]
        omega
  | smul r a _ ha =>
    obtain ⟨n, p, hp, dp⟩ := ha
    refine ⟨n, Polynomial.C r * p, ?_, (Polynomial.natDegree_C_mul_le _ _).trans dp⟩
    rw [map_mul, scalar, hp, Algebra.smul_def]
    ring

variable {M ι : Type*} [AddCommGroup M] [Module R M] [Fintype ι]

/-- A single set of rational coordinates for the two modules suffices.
No field action on the ambient module is used. -/
theorem finite_lattice [IsNoetherianRing R] (A B : Submodule R M)
    (c : (A ⊔ B : Submodule R M) →ₗ[R] (ι → K)) (hc : Function.Injective c)
    (S : Finset K)
    (hpos : ∀ z : (A ⊔ B : Submodule R M), z.val ∈ A → ∀ i,
      c z i ∈ ray R (algebraMap R[X] K Polynomial.X) S)
    (hneg : ∀ z : (A ⊔ B : Submodule R M), z.val ∈ B → ∀ i,
      c z i ∈ ray R (algebraMap R[X] K Polynomial.X)⁻¹ S) :
    (A ⊓ B).FG := by
  obtain ⟨g, N, hg, hS⟩ := denominator_bound R S
  let D := Polynomial.degreeLT R (N + 1)
  haveI : Module.Finite R D := Module.Finite.of_injective
    (Polynomial.degreeLTEquiv R (N + 1)).toLinearMap (Polynomial.degreeLTEquiv R (N + 1)).injective
  let j := (IsScalarTower.toAlgHom R R[X] K).toLinearMap.comp D.subtype
  let V := LinearMap.range j
  haveI : Module.Finite R V := Module.Finite.of_surjective j.rangeRestrict
    j.surjective_rangeRestrict
  let f : (A ⊓ B : Submodule R M) →ₗ[R] (A ⊔ B : Submodule R M) :=
    Submodule.inclusion (inf_le_left.trans le_sup_left)
  have hv (z : (A ⊓ B : Submodule R M)) (i : ι) : g * c (f z) i ∈ V := by
    obtain ⟨p, hp⟩ := positive hS (hpos (f z) z.property.1 i)
    obtain ⟨n, q, hq, dq⟩ := negative hS (hneg (f z) z.property.2 i)
    have he : Polynomial.X ^ n * p = q := by
      apply IsFractionRing.injective R[X] K
      rw [map_mul, map_pow, hp, hq]
    have hd : p.natDegree ≤ N := by
      by_cases h : p = 0
      · simp [h]
      rw [← he, Polynomial.natDegree_X_pow_mul n h] at dq
      omega
    have hm : p ∈ D := Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd)))
    exact ⟨⟨p, hm⟩, hp⟩
  let F : (A ⊓ B : Submodule R M) →ₗ[R] (ι → V) := LinearMap.pi fun i =>
    (g • ((LinearMap.proj i).comp (c.comp f))).codRestrict V (fun z => hv z i)
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_injective F
  intro u v h
  have eq : f u = f v := by
    apply hc
    funext i
    have hh := congrArg Subtype.val (congrFun h i)
    exact mul_left_cancel₀ hg hh
  exact Subtype.ext (congrArg (fun z : (A ⊔ B : Submodule R M) => z.val) eq)

variable [Module K M] [IsScalarTower R K M]

def orbit (R : Type*) [CommRing R] [Module R M] (x : K) (G : Finset M) : Submodule R M :=
  Submodule.span R {y | ∃ a ∈ G, ∃ n : ℕ, y = x ^ n • a}

theorem finite_of_generators [IsNoetherianRing R]
    (A B : Submodule R M) (v : Module.Basis ι K M) (G H : Finset M)
    (ha : A ≤ orbit R (algebraMap R[X] K Polynomial.X) G)
    (hb : B ≤ orbit R (algebraMap R[X] K Polynomial.X)⁻¹ H) : (A ⊓ B).FG := by
  classical
  let U := G ∪ H
  let S := (U.product (Finset.univ : Finset ι)).image
    (fun p => v.equivFun p.1 p.2)
  have hcoord (x : K) (T : Finset M) (ht : T ⊆ U) (i : ι)
      (z : M) (hz : z ∈ orbit R x T) : v.equivFun z i ∈ ray R x S := by
    let p : M →ₗ[R] K := ((LinearMap.proj i).comp v.equivFun.toLinearMap).restrictScalars R
    have hle : orbit R x T ≤ (ray R x S).comap p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, h, n, rfl⟩
      change v.equivFun (x ^ n • a) i ∈ ray R x S
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact Submodule.subset_span ⟨v.equivFun a i, Finset.mem_image.mpr
        ⟨(a,i), Finset.mem_product.mpr ⟨ht h, Finset.mem_univ _⟩, rfl⟩, n, rfl⟩
    exact hle hz
  let c := (v.equivFun.toLinearMap.restrictScalars R).comp
    (A ⊔ B : Submodule R M).subtype
  apply finite_lattice A B c (fun _ _ h => Subtype.ext (v.equivFun.injective h)) S
  · exact fun z h i => hcoord _ G Finset.subset_union_left i z.val (ha h)
  · exact fun z h i => hcoord _ H Finset.subset_union_right i z.val (hb h)

private theorem orbit_stable (x : K) (G : Finset M) {z : M}
    (hz : z ∈ orbit R x G) : x • z ∈ orbit R x G := by
  unfold orbit at hz
  induction hz using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a, ha, n, rfl⟩ := h
    exact Submodule.subset_span ⟨a, ha, n+1, by rw [pow_succ', mul_smul]⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [← IsScalarTower.algebraMap_smul K r a, smul_comm, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ ha

/-- The image of a finite R[T]-module under a map intertwining T with
scalar multiplication by x is contained in a finite union of rays
after taking its R-linear span. -/
theorem orbit_of_finite {N : Type*} [AddCommGroup N] [Module R N] [Module R[X] N]
    [IsScalarTower R R[X] N] [Module.Finite R[X] N] (f : N →ₗ[R] M)
    (x : K) (hf : ∀ z, f ((Polynomial.X : R[X]) • z) = x • f z) :
    ∃ G : Finset M, LinearMap.range f ≤ orbit R x G := by
  classical
  obtain ⟨T, ht⟩ := Module.Finite.fg_top (R := R[X]) (M := N)
  let G := T.image f
  let V := orbit R x G
  have hsc (z : N) (hz : f z ∈ V) (p : R[X]) : f (p • z) ∈ V := by
    induction p using Polynomial.induction_on with
    | C r =>
      change f ((algebraMap R R[X] r) • z) ∈ V
      rw [IsScalarTower.algebraMap_smul, map_smul]
      exact V.smul_mem _ hz
    | add p q hp hq => rw [add_smul, map_add]; exact V.add_mem hp hq
    | monomial n r ih =>
      rw [pow_succ', mul_left_comm, mul_smul, hf]
      exact orbit_stable x G ih
  refine ⟨G, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ Submodule.span R[X] (T : Set N) := by rw [ht]; trivial
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨f y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      0, by rw [pow_zero, one_smul]⟩
  | zero => rw [map_zero]; exact V.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact V.add_mem ha hb
  | smul p a _ ha => exact hsc a ha p

theorem finite_charts [IsNoetherianRing R]
    {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
    [Module R[X] P] [Module R[X] Q] [IsScalarTower R R[X] P] [IsScalarTower R R[X] Q]
    [Module.Finite R[X] P] [Module.Finite R[X] Q]
    (v : Module.Basis ι K M) (f : P →ₗ[R] M) (g : Q →ₗ[R] M)
    (hf : ∀ z, f ((Polynomial.X : R[X]) • z) = algebraMap R[X] K Polynomial.X • f z)
    (hg : ∀ z, g ((Polynomial.X : R[X]) • z) = (algebraMap R[X] K Polynomial.X)⁻¹ • g z) :
    (LinearMap.range f ⊓ LinearMap.range g).FG := by
  obtain ⟨G, ha⟩ := orbit_of_finite f _ hf
  obtain ⟨H, hb⟩ := orbit_of_finite g _ hg
  exact finite_of_generators _ _ v G H ha hb

end KummerLattice

end

namespace KummerAuxiliary

theorem descend {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    {l : ℕ} (hl : l.Prime)
    (hd : Nat.Coprime (Module.finrank K L) l) {F : K} (hF : F ≠ 0)
    (s : L) (hs : s ^ l = algebraMap K L F) :
    ∃ z : K, z ^ l = F := by
  let d := Module.finrank K L
  have hc : Nat.Coprime d l := hd
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hl.one_lt
  have he : d * k = 1 + l * (d * k / l) := by
    simpa only [hk] using (Nat.mod_add_div (d * k) l).symm
  have hn : Algebra.norm K s ^ l = F ^ d := by
    rw [← map_pow, hs, Algebra.norm_algebraMap]
  refine ⟨Algebra.norm K s ^ k / F ^ (d * k / l), ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero l (pow_ne_zero _ hF))]
  conv_lhs => rw [← pow_mul, mul_comm k l, pow_mul, hn, ← pow_mul, he, pow_add, pow_one]
  rw [mul_comm l (d * k / l), pow_mul]

end KummerAuxiliary

namespace KummerArithmetic

open scoped WithZero

theorem clear_power {l : ℕ} {E : Type} [Field E]
    (v : Valuation E ℤᵐ⁰) {z d : E} (hd : d ≠ 0)
    (h : ∃ k : ℤ, v z = WithZero.exp (k * (l : ℤ))) :
    ∃ k : ℤ, v (d ^ l * z) = WithZero.exp (k * (l : ℤ)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨WithZero.log (v d) + k, ?_⟩
  rw [v.map_mul, _root_.map_pow, hk, add_mul, WithZero.exp_add,
    mul_comm (WithZero.log _), ← nsmul_eq_mul, WithZero.exp_nsmul,
    WithZero.exp_log (v.ne_zero_iff.mpr hd)]

end KummerArithmetic

namespace KummerGood

open IsLocalRing

section Lift

variable {O : Type*} [CommRing O] [HenselianLocalRing O]

open Polynomial in
theorem lift_unit {l : ℕ} (hl : 0 < l) (hl' : IsUnit (l : O)) {F : O}
    (hF : IsUnit F) {r : ResidueField O} (hr : r ^ l = residue O F) :
    ∃ s : O, s ^ l = F ∧ residue O s = r := by
  obtain ⟨a, ha⟩ := (residue_surjective (R := O)) r
  have hu : IsUnit a := by
    apply (residue_ne_zero_iff_isUnit a).mp
    intro h
    have hf := (residue_ne_zero_iff_isUnit F).mpr hF
    exact hf (by rw [← hr, ← ha, h, zero_pow hl.ne'])
  let P : O[X] := X ^ l - C F
  have hm : P.Monic := monic_X_pow_sub_C F hl.ne'
  have hP : P.eval a ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff]
    simp only [P, eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, ha, hr, sub_self]
  have hd : IsUnit (P.derivative.eval a) := by
    simpa only [P, derivative_sub, derivative_C, derivative_X_pow, sub_zero, eval_mul,
      eval_C, eval_pow, eval_X] using hl'.mul (hu.pow (l - 1))
  obtain ⟨s, hs, he⟩ := HenselianLocalRing.is_henselian P hm a hP hd
  refine ⟨s, ?_, ?_⟩
  · simpa only [IsRoot.def, P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hs
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ha] at he
    exact he

end Lift

section Newton

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- The reduction of the affine ring is normal with the whole special
function field as its fraction field. -/
def NormalReduction (B : Subring O) : Prop :=
  ∃ T : Subalgebra ℤ (ResidueField O), IsIntegrallyClosed T ∧ IsFractionRing T (ResidueField O) ∧
    ∀ z, z ∈ T ↔ ∃ b ∈ B, residue O b = z

theorem first_approx {B : Subring O} (hB : NormalReduction B)
    {l : ℕ} (hl : 0 < l) {x : O} (hx : x ^ l ∈ B) :
    ∃ b ∈ B, b - x ∈ maximalIdeal O := by
  obtain ⟨T, hn, hf, hT⟩ := hB
  have ht : residue O x ^ l ∈ T :=
    (hT _).mpr ⟨x ^ l, hx, map_pow (residue O) x l⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_pow_mem_subalgebra hl ht
  have hm : residue O x ∈ T := by
    rw [← hy]
    exact y.property
  obtain ⟨b, hb, he⟩ := (hT _).mp hm
  exact ⟨b, hb, by rw [← residue_eq_zero_iff, map_sub, he, sub_self]⟩

/-- An inverse of l times the unit works at every stage. This avoids
inverting the successive approximate roots in a nonlocal affine ring. -/
theorem improve {l : ℕ} (hl : 0 < l) {b x c : O} (hc : (l : O) * x ^ l * c = 1)
    {n : ℕ} (hn : 1 ≤ n) (hb : b - x ∈ maximalIdeal O ^ n) :
    b + (x ^ l - b ^ l) * b * c - x ∈ maximalIdeal O ^ (n + 1) := by
  have hbx : residue O b = residue O x := by
    have hi : b - x ∈ maximalIdeal O ^ 1 := Ideal.pow_le_pow_right hn hb
    rwa [pow_one, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at hi
  let G := ∑ i ∈ Finset.range l, b ^ i * x ^ (l - 1 - i)
  have hG : residue O G = (l : ResidueField O) * residue O x ^ (l - 1) := by
    simp only [G, map_sum, map_mul, map_pow, hbx, geom_sum₂_self]
  have ht : 1 - G * b * c ∈ maximalIdeal O := by
    have hh := congrArg (residue O) hc
    simp only [map_mul, map_pow, map_natCast, map_one] at hh
    rw [← residue_eq_zero_iff, map_sub, map_one, map_mul, map_mul, hG, hbx,
      mul_assoc (l : ResidueField O), ← pow_succ, Nat.sub_add_cancel hl, hh, sub_self]
  have he : G * (b - x) = b ^ l - x ^ l := geom_sum₂_mul b x l
  have eq : b + (x ^ l - b ^ l) * b * c - x = (b - x) * (1 - G * b * c) := by
    rw [← neg_sub (b ^ l) (x ^ l), ← he]
    ring
  rw [eq, pow_succ]
  exact Ideal.mul_mem_mul hb ht

end Newton

section Affine

variable {R O : Type*} [CommRing R] [CommRing O] [Algebra R O]

/-- Allow poles determined by a vertical unit d. -/
def sections (A : Subalgebra R O) (d : Oˣ) : Submodule R O :=
  A.toSubmodule.map (LinearMap.mul R O (d : O))

/-- The ideal of denominators that clear one approximation. -/
def clearing (A : Subalgebra R O) (I : Ideal O) (x : O) : Ideal A where
  carrier := {g | ∃ a : A, (a : O) - (g : O) * x ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    change (u : O) + v - ((a : O) + b) * x ∈ I
    rw [add_mul, add_sub_add_comm]
    exact add_mem hu hv
  smul_mem' := by
    rintro a g ⟨u, hu⟩
    refine ⟨a * u, ?_⟩
    change (a : O) * u - ((a : O) * g) * x ∈ I
    rw [mul_assoc, ← mul_sub]
    exact I.mul_mem_left _ hu

variable [IsLocalRing O]


end Affine

section HorizontalLocalization

open IsLocalRing

variable {U T : Type} [CommRing U] [IsDomain U] [IsNoetherianRing U]
    [CommRing T] [IsDedekindDomain T]

private theorem local_principal (A : Type) [CommRing A] [IsDedekindDomain A] [IsLocalRing A] :
    IsPrincipalIdealRing A := by
  apply IsPrincipalIdealRing.of_finite_maximals
  exact (Set.finite_singleton (maximalIdeal A)).subset fun _ h => eq_maximalIdeal h

/-- A root of the generic ideal becomes principal up to a unit after
localisation at a point of the regular special fibre. -/
theorem horizontal_localization (f : U →+* T) (hf : Function.Surjective f)
    (t : U) (ht : t ≠ 0) (hker : RingHom.ker f = Ideal.span {t})
    (P : Ideal U) [P.IsPrime] (hp : t ∈ P) (w : U) (hw : f w ≠ 0)
    {l : ℕ} (hl : 0 < l) (J : Ideal (Localization.Away t))
    (he : J ^ l = Ideal.span {algebraMap U (Localization.Away t) w}) :
    ∃ b : Localization.AtPrime P, ∃ u : (Localization.AtPrime P)ˣ,
      b ^ l * (u : Localization.AtPrime P) = algebraMap U (Localization.AtPrime P) w := by
  let A := Localization.AtPrime P
  let q := P.map f
  have hk : RingHom.ker f ≤ P := by rw [hker]; exact (Ideal.span_singleton_le_iff_mem _).mpr hp
  haveI : q.IsPrime := Ideal.map_isPrime_of_surjective hf hk
  have hq : q.comap f = P := (Ideal.comap_map_of_surjective' f hf P).trans (sup_eq_left.mpr hk)
  have hcomp (x : U) : f x ∈ q ↔ x ∈ P := by rw [← Ideal.mem_comap,hq]
  have hq' : P.primeCompl.map f = q.primeCompl := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact fun h => hx ((hcomp _).mp h)
    · obtain ⟨x,rfl⟩ := hf y
      exact fun hx => ⟨x,fun h => hx ((hcomp _).mpr h),rfl⟩
  let D := Localization.AtPrime q
  haveI : IsPrincipalIdealRing D := local_principal D
  haveI : IsLocalization (P.primeCompl.map f) D := by rw [hq']; infer_instance
  let g : A →+* D := IsLocalization.map D f P.primeCompl.le_comap_map
  have hg : Function.Surjective g :=
    IsLocalization.map_surjective_of_surjective P.primeCompl A D hf
  have hgf (x : U) : g (algebraMap U A x) = algebraMap T D (f x) :=
    IsLocalization.map_eq _ _
  have hi := IsLocalization.injective D q.primeCompl_le_nonZeroDivisors
  let t' := algebraMap U A t
  have hgk : RingHom.ker g = Ideal.span {t'} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · intro x hx
      obtain ⟨⟨u,s⟩,he'⟩ := IsLocalization.surj P.primeCompl x
      change x * algebraMap U A s = algebraMap U A u at he'
      have hfu : f u = 0 := hi (by
        rw [← hgf,← he',map_mul,RingHom.mem_ker.mp hx,zero_mul,map_zero])
      have hu : u ∈ RingHom.ker f := RingHom.mem_ker.mpr hfu
      rw [hker,Ideal.mem_span_singleton] at hu
      apply ((Ideal.span {t'}).mul_unit_mem_iff_mem (IsLocalization.map_units A s)).mp
      rw [he',Ideal.mem_span_singleton]
      exact map_dvd _ hu
    · have ht' : f t = 0 := RingHom.mem_ker.mp (by rw [hker]; exact Ideal.mem_span_singleton_self _)
      rw [RingHom.mem_ker,hgf,ht',map_zero]
  have htn : t' ≠ 0 := fun h =>
    ht (IsLocalization.injective A P.primeCompl_le_nonZeroDivisors (h.trans (map_zero _).symm))
  have htp : Prime t' :=
    (Ideal.span_singleton_prime htn).mp (hgk ▸ RingHom.ker_isPrime g)
  have htj : t' ∈ Ideal.jacobson (⊥ : Ideal A) := maximalIdeal_le_jacobson _
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff A P _).mpr hp)
  have htw : ¬ t' ∣ algebraMap U A w := by
    intro hw'
    have hz : g (algebraMap U A w) = 0 := RingHom.mem_ker.mp
      (by rw [hgk,Ideal.mem_span_singleton]; exact hw')
    exact hw (hi ((hgf w).symm.trans (hz.trans (map_zero _).symm)))
  let S := Localization.Away t'
  let j := (algebraMap A S).comp (algebraMap U A)
  have hj : IsUnit (j t) := IsLocalization.Away.algebraMap_isUnit t'
  let F : Localization.Away t →+* S := IsLocalization.Away.lift t hj
  have hJ : J.map F ^ l = Ideal.span {algebraMap A S (algebraMap U A w)} := by
    rw [← Ideal.map_pow,he,Ideal.map_span,Set.image_singleton]
    have hFw : F (algebraMap U (Localization.Away t) w) = j w :=
      IsLocalization.Away.lift_eq t hj w
    rw [hFw]
    rfl
  obtain ⟨b,_,u,hu⟩ := KummerHorizontal.local_power htp htj g hg hgk htw hl (J.map F) hJ
  exact ⟨b,u,hu⟩

end HorizontalLocalization

section HorizontalCharts
open IsLocalRing

variable {R O : Type} [CommRing R] [CommRing O] [IsDomain O]
variable [IsLocalRing O] [Algebra R O]

/-- A normal affine fibre and a generic divisor. No local coordinates
or choices of local generators form part of the input. -/
def Horizontal (U : Subalgebra R O) (d : Oˣ) (l : ℕ) (F : O) : Prop :=
  IsNoetherianRing U ∧ IsUnit (l : U) ∧
  ∃ (T : Subalgebra ℤ (ResidueField O)) (_ : IsDedekindDomain T)
    (_ : IsFractionRing T (ResidueField O)) (f : U →+* T) (t w : U),
    Function.Surjective f ∧ (∀ x : U, (f x : ResidueField O) = residue O x) ∧
    t ≠ 0 ∧ RingHom.ker f = Ideal.span {t} ∧
    (w : O) = (↑d⁻¹ : O) ^ l * F ∧
    ∃ J : Ideal (Localization.Away t), J ^ l = Ideal.span {algebraMap U (Localization.Away t) w}

theorem first_local_approx {U : Subalgebra R O} (hU : NormalReduction U.toSubring)
    (P : Ideal U) [P.IsPrime] (i : Localization.AtPrime P →+* O)
    (hi : ∀ a : U, i (algebraMap U (Localization.AtPrime P) a) = a)
    {l : ℕ} (hl : 0 < l) {x : O} (hx : x ^ l ∈ i.range) :
    ∃ b ∈ i.range, b - x ∈ maximalIdeal O := by
  obtain ⟨b,hb⟩ := hx
  let A := Localization.AtPrime P
  obtain ⟨⟨u,s⟩,he⟩ := IsLocalization.surj P.primeCompl b
  have hs : x ^ l * (s.val : O) = (u : O) := by
    change b * algebraMap U A s = algebraMap U A u at he
    rw [← hb, ← hi s.val, ← map_mul,he,hi]
  have hx' : ((s.val : O) * x) ^ l ∈ U.toSubring := by
    rw [mul_pow, mul_comm, show (s.val : O) ^ l = (s.val : O) * (s.val : O) ^ (l-1) by
      rw [← pow_succ',Nat.sub_add_cancel hl], ← mul_assoc,hs]
    exact U.mul_mem u.property (U.pow_mem s.val.property _)
  obtain ⟨c,hc,hc'⟩ := first_approx hU hl hx'
  let y : A := IsLocalization.mk' A (⟨c,hc⟩ : U) s
  have hy : i y * (s.val : O) = c := by
    rw [← hi s.val,← map_mul,IsLocalization.mk'_spec,hi]

  have hu : IsUnit (s.val : O) := by rw [← hi]; exact (IsLocalization.map_units A s).map i
  refine ⟨i y,⟨y,rfl⟩,((maximalIdeal O).mul_unit_mem_iff_mem hu).mp ?_⟩
  rw [sub_mul,hy,mul_comm]
  exact hc'

theorem local_approximation {U : Subalgebra R O} (hU : NormalReduction U.toSubring)
    (P : Ideal U) [P.IsPrime] (i : Localization.AtPrime P →+* O)
    (hi : ∀ a : U, i (algebraMap U (Localization.AtPrime P) a) = a)
    {l : ℕ} (hl : 0 < l) (hlU : IsUnit (l : U))
    (b : Localization.AtPrime P) (u : (Localization.AtPrime P)ˣ)
    {s : O} (hs : s ^ l = i b ^ l * i u) (hu : IsUnit (s ^ l)) (n : ℕ) :
    ∃ a : Localization.AtPrime P, i a - s ∈ maximalIdeal O ^ n := by
  let A := Localization.AtPrime P
  have hb : IsUnit (i b) :=
    (isUnit_pow_iff hl.ne').mp (isUnit_of_mul_isUnit_left (hs ▸ hu))
  obtain ⟨d,hd⟩ := hb
  let z := (↑d⁻¹ : O) * s
  have hz : z ^ l = i u := by
    dsimp [z]
    rw [mul_pow,hs,← hd,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
  have hz' : z ^ l ∈ i.range := ⟨u,hz.symm⟩
  have hlA : IsUnit (l : A) := by simpa using hlU.map (algebraMap U A)
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp (hlA.mul u.isUnit)
  have hc' : (l : O) * z ^ l * i c = 1 := by
    rw [hz,← map_natCast i,← map_mul,← map_mul,hc,map_one]
  have aux (j : ℕ) : ∃ a ∈ i.range, a - z ∈ maximalIdeal O ^ (j+1) := by
    induction j with
    | zero => simpa only [Nat.zero_add,pow_one] using first_local_approx hU P i hi hl hz'
    | succ j ih =>
      obtain ⟨a,ha,haz⟩ := ih
      exact ⟨_, i.range.add_mem ha (i.range.mul_mem (i.range.mul_mem
        (i.range.sub_mem hz' (i.range.pow_mem ha l)) ha) ⟨c,rfl⟩),
        improve hl hc' (Nat.succ_pos _) haz⟩
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := aux n
  have hd' := (maximalIdeal O ^ n).mul_mem_left (d : O)
    (Ideal.pow_le_pow_right (Nat.le_succ n) ha)
  rw [mul_sub,show (d : O) * z = s by
    dsimp [z]
    rw [← mul_assoc,Units.mul_inv,one_mul],hd,← map_mul] at hd'
  exact ⟨b*a,hd'⟩

theorem horizontal_approximation {A : Subalgebra R O} {d : Oˣ} {l : ℕ}
    {F s : O} (hl : 0 < l) (hF : IsUnit F) (hs : s ^ l = F)
    (h : Horizontal A d l F) (n : ℕ) :
    ∃ a ∈ sections A d, a - s ∈ maximalIdeal O ^ n := by
  let z := (↑d⁻¹ : O) * s
  let I := clearing A (maximalIdeal O ^ n) z
  have hi : I = ⊤ := by
    by_contra hne
    obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hne
    have hred : ∀ g : A, (g : O) ∈ maximalIdeal O → g ∈ P := by
      intro g hg
      apply hP.isPrime.mem_of_pow_mem n
      apply hIP
      refine ⟨0, ?_⟩
      change (0 : O) - (g : O) ^ n * z ∈ maximalIdeal O ^ n
      rw [zero_sub]
      exact (maximalIdeal O ^ n).neg_mem
        ((maximalIdeal O ^ n).mul_mem_right z (Ideal.pow_mem_pow hg n))
    obtain ⟨hA,hlA,T,hT,hk,f,t,w,hf,hr,ht,hker,hw,J,hJ⟩ := h
    have hn : NormalReduction A.toSubring := by
      refine ⟨T,inferInstance,inferInstance,fun x => ⟨?_,?_⟩⟩
      · intro hx
        obtain ⟨a,ha⟩ := hf ⟨x,hx⟩
        exact ⟨a,a.property,by rw [← hr,ha]⟩
      · rintro ⟨a,ha,rfl⟩
        change residue O ((⟨a,ha⟩ : A) : O) ∈ T
        rw [← hr]
        exact (f ⟨a,ha⟩).property
    have hp : t ∈ P := by
      apply hred
      rw [← residue_eq_zero_iff,← hr]
      have hft : f t = 0 := RingHom.mem_ker.mp (by rw [hker];exact Ideal.mem_span_singleton_self t)
      rw [hft]
      rfl
    have hu : IsUnit (w : O) := by rw [hw]; exact ((d⁻¹).isUnit.pow l).mul hF
    have hnw : f w ≠ 0 := by
      intro e
      apply (residue_ne_zero_iff_isUnit _).mpr hu
      rw [← hr,e]
      rfl
    obtain ⟨b,u,he⟩ := horizontal_localization f hf t ht hker P hp w hnw hl J hJ
    let M := Localization.AtPrime P
    have hden : ∀ g : P.primeCompl, IsUnit (A.val.toRingHom g.val) :=
      fun g => Classical.byContradiction fun hn => g.property (hred _ hn)
    let i : M →+* O := IsLocalization.lift hden
    have hi' (a : A) : i (algebraMap A M a) = a := IsLocalization.lift_eq hden a
    have hz : z ^ l = (w : O) := by
      dsimp [z]
      rw [hw,mul_pow,hs]
    have hz' : z ^ l = i b ^ l * i u := by
      rw [← map_pow,← map_mul, he,hi',hz]
    obtain ⟨a,ha⟩ := local_approximation hn P i hi' hl hlA b u hz' (hz.symm ▸ hu) n
    obtain ⟨⟨x,g⟩,hg⟩ := IsLocalization.surj P.primeCompl a
    change a * algebraMap A M g.val = algebraMap A M x at hg
    have hga : (g.val : O) * i a = x := by
      rw [mul_comm,← hi' g.val,← map_mul,hg,hi']
    apply g.property
    apply hIP
    refine ⟨x,?_⟩
    change (x : O) - (g.val : O) * z ∈ maximalIdeal O ^ n
    rw [← hga,← mul_sub]
    exact (maximalIdeal O ^ n).mul_mem_left _ ha
  have one : (1 : A) ∈ I := by rw [hi]; trivial
  obtain ⟨a,ha⟩ := one
  change (a : O) - 1 * ((↑d⁻¹ : O) * s) ∈ maximalIdeal O ^ n at ha
  refine ⟨(d : O) * a, ⟨a.val, a.property, rfl⟩, ?_⟩
  have he := (maximalIdeal O ^ n).mul_mem_left (d : O) ha
  rwa [one_mul, mul_sub, ← mul_assoc, Units.mul_inv, one_mul] at he

end HorizontalCharts

section Overlap

variable {R O : Type*} [CommRing R] [CommRing O] [Algebra R O]

/-- Saturation is needed on the overlap where poles on both sides are
allowed. It amounts to injectivity of reduction after dividing out the
uniformiser. -/
def Saturated (t : R) (M : Submodule R O) : Prop :=
  ∀ z : O, t • z ∈ M → z ∈ M

theorem Saturated.pow {t : R} {M : Submodule R O} (h : Saturated t M) (n : ℕ)
    {z : O} (hz : t ^ n • z ∈ M) : z ∈ M := by
  induction n with
  | zero => simpa only [pow_zero, one_smul] using hz
  | succ n ih =>
    rw [pow_succ', mul_smul] at hz
    exact ih (h _ hz)

/-- A convenient criterion on an affine coordinate ring. -/
theorem saturated_of_reduction [IsLocalRing O] [IsDomain O] (A : Subalgebra R O)
    {t : R} (ht : algebraMap R O t ≠ 0) (hm : algebraMap R O t ∈ maximalIdeal O)
    (h : ∀ a : A, residue O a = 0 → ∃ b : A, t • b = a) :
    Saturated t A.toSubmodule := by
  intro z hz
  let a : A := ⟨t • z, hz⟩
  have he : residue O (a : O) = 0 := by
    change residue O (t • z) = 0
    rw [Algebra.smul_def, map_mul, (residue_eq_zero_iff _).mpr hm, zero_mul]
  obtain ⟨b, hb⟩ := h a he
  have hb' : t • (b : O) = t • z := congrArg Subtype.val hb
  rw [Algebra.smul_def, Algebra.smul_def] at hb'
  have he' : (b : O) = z := mul_left_cancel₀ ht hb'
  rw [← he']
  exact b.property


end Overlap

section BoundedTorsion

variable {R : Type*} [CommRing R]

/-- A single precision loss works for all powers of t. -/
theorem torsion_bound {M : Type*} [AddCommGroup M] [Module R M] (t : R)
    (V : Submodule R M) (hno : IsNoetherian R (M ⧸ V)) :
    ∃ c : ℕ, ∀ z : M, ∀ n : ℕ, t ^ (n + c) • z ∈ V → t ^ c • z ∈ V := by
  let K : ℕ →o Submodule R (M ⧸ V) := {
    toFun := fun n => LinearMap.ker (LinearMap.lsmul R (M ⧸ V) (t ^ n))
    monotone' := by
      intro n m h z hz
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      change t ^ n • z = 0 at hz
      change t ^ (n + r) • z = 0
      rw [add_comm, pow_add, mul_smul, hz, smul_zero] }
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.mpr hno K
  have hmem (z : M) (k : ℕ) : V.mkQ z ∈ K k ↔ t ^ k • z ∈ V := by
    change t ^ k • V.mkQ z = 0 ↔ _
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨c, fun z n h => ?_⟩
  rw [← hmem, hc (n + c) (Nat.le_add_left _ _), hmem]
  exact h

variable {O : Type*} [CommRing O] [Algebra R O] [IsLocalRing O]

/-- Both chart approximations can be requested at precision n+c.
After correcting them by chart sections of order n, they agree exactly. -/
theorem common_approx_overlap {A B W : Submodule R O} {t : R}
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (hsat : Saturated t W) (hle : A ⊔ B ≤ W)
    (hno : IsNoetherian R (W ⧸ (A ⊔ B).comap W.subtype)) :
    ∃ c : ℕ, ∀ (n : ℕ) (s : O),
      (∃ a ∈ A, a - s ∈ maximalIdeal O ^ (n + c)) →
      (∃ b ∈ B, b - s ∈ maximalIdeal O ^ (n + c)) →
      ∃ z ∈ A ⊓ B, z - s ∈ maximalIdeal O ^ n := by
  obtain ⟨c, hc⟩ := torsion_bound t _ hno
  refine ⟨c, ?_⟩
  rintro n s ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
  have e : a - b ∈ maximalIdeal O ^ (n + c) := by
    rw [show a - b = (a - s) - (b - s) by abel]
    exact sub_mem ea eb
  rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at e
  obtain ⟨w, hw⟩ := e
  have eq : a - b = t ^ (n + c) • w := by rw [Algebra.smul_def, map_pow, hw]
  have hdiff : t ^ (n + c) • w ∈ A ⊔ B := by
    rw [← eq]
    exact sub_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
  have hw' : w ∈ W := hsat.pow _ (hle hdiff)
  have hc' : t ^ c • w ∈ A ⊔ B := hc ⟨w, hw'⟩ n hdiff
  obtain ⟨u, hu, v, hv, euv⟩ := Submodule.mem_sup.mp hc'
  rw [pow_add, mul_smul, ← euv, smul_add] at eq
  have he : a - t ^ n • u = b + t ^ n • v := by
    apply sub_eq_zero.mp
    calc
      _ = (a - b) - (t ^ n • u + t ^ n • v) := by abel
      _ = 0 := sub_eq_zero.mpr eq
  refine ⟨a - t ^ n • u, ⟨A.sub_mem ha (A.smul_mem _ hu), ?_⟩, ?_⟩
  · rw [he]
    exact B.add_mem hb (B.smul_mem _ hv)
  · rw [sub_right_comm]
    apply sub_mem (Ideal.pow_le_pow_right (Nat.le_add_right n c) ea)
    rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Algebra.smul_def, map_pow]
    exact dvd_mul_right _ _


end BoundedTorsion
section LaurentBound

variable {R O : Type*} [CommRing R] [IsNoetherianRing R] [CommRing O] [Algebra R O]

theorem finite_cokernel {U W V : Submodule R O} (hle : U ≤ W) (hv : V.FG)
    (hw : W ≤ U ⊔ V) : IsNoetherian R (W ⧸ U.comap W.subtype) := by
  let D := V ⊓ W
  let T := U.comap W.subtype
  haveI : IsNoetherian R D := isNoetherian_of_fg_of_noetherian _ (hv.of_le inf_le_left)
  let j : D →ₗ[R] W := Submodule.inclusion inf_le_right
  apply isNoetherian_of_surjective (T.mkQ.comp j)
  apply LinearMap.range_eq_top.mpr
  intro z
  obtain ⟨w, rfl⟩ := T.mkQ_surjective z
  obtain ⟨u, hu, v, hv', he⟩ := Submodule.mem_sup.mp (hw w.property)
  have hwv : v ∈ W := by
    rw [show v = w.val - u by rw [← he]; abel]
    exact W.sub_mem w.property (hle hu)
  refine ⟨⟨v, hv', hwv⟩, ?_⟩
  apply (Submodule.Quotient.eq T).mpr
  change v - w.val ∈ U
  rw [← he, show v - (u + v) = -u by abel]
  exact U.neg_mem hu

/-- Outside one finite Laurent window the positive and negative
monomials already belong to opposite chart modules. -/
theorem laurent_cokernel {A B W : Submodule R O} (hle : A ⊔ B ≤ W)
    (x : Oˣ) (S : Set O) (hs : S.Finite)
    (hgen : W ≤ Submodule.span R {w | ∃ z ∈ S, ∃ n : ℕ,
      w = (x : O) ^ n * z ∨ w = (↑x⁻¹ : O) ^ n * z})
    (N : ℕ)
    (hpos : ∀ z ∈ S, ∀ n : ℕ, N ≤ n → (x : O) ^ n * z ∈ A)
    (hneg : ∀ z ∈ S, ∀ n : ℕ, N ≤ n → (↑x⁻¹ : O) ^ n * z ∈ B) :
    IsNoetherian R (W ⧸ (A ⊔ B).comap W.subtype) := by
  letI := hs.fintype
  let pos : S × Fin N → O := fun p => (x : O) ^ p.2.val * p.1.val
  let neg : S × Fin N → O := fun p => (↑x⁻¹ : O) ^ p.2.val * p.1.val
  have hf := (Set.finite_range pos).union (Set.finite_range neg)
  apply finite_cokernel hle (Submodule.fg_span hf)
  refine hgen.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨z, hz, n, rfl | rfl⟩
  · rcases le_or_gt N n with hn | hn
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (hpos z hz n hn))
    · exact Submodule.mem_sup_right
        (Submodule.subset_span (Or.inl ⟨(⟨z, hz⟩, ⟨n, hn⟩), rfl⟩))
  · rcases le_or_gt N n with hn | hn
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hneg z hz n hn))
    · exact Submodule.mem_sup_right
        (Submodule.subset_span (Or.inr ⟨(⟨z, hz⟩, ⟨n, hn⟩), rfl⟩))

end LaurentBound

section Algebraisation
variable {R O : Type} [CommRing R] [CommRing O] [IsDomain O]
    [Algebra R O] [HenselianLocalRing O] [TopologicalSpace O] [T2Space O] [ContinuousAdd O]

/-- A vertically normalised quotient reducing to one, with ℓ-divisible
divisor on the generic fibre, has a global root on the chart. -/
theorem inertia_lift (S : Type*) [CommRing S] [Algebra R S] [Algebra S O]
    [IsScalarTower R S O] [TopologicalSpace S] [CompactSpace S] [ContinuousSMul S O]
    {l : ℕ} (hl : 0 < l) (hl' : IsUnit (l : O))
    {F : O} (hF : residue O F = 1) (A B : Subalgebra R O) (d e : Oˣ)
    (t : R) (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (hadic : IsAdic (maximalIdeal O))
    (W : Submodule R O) (hsat : Saturated t W)
    (hle : sections A d ⊔ sections B e ≤ W)
    (hno : IsNoetherian R (W ⧸ (sections A d ⊔ sections B e).comap W.subtype))
    (hfg : (sections A d ⊓ sections B e).FG)
    (ha : Horizontal A d l F) (hb : Horizontal B e l F) :
    ∃ s ∈ Submodule.span S ((sections A d ⊓ sections B e : Submodule R O) : Set O),
      s ^ l = F := by
  have hu : IsUnit F := (residue_ne_zero_iff_isUnit _).mp (by rw [hF]; exact one_ne_zero)
  obtain ⟨s,hs,_⟩ := lift_unit hl hl' hu
    (show (1 : ResidueField O) ^ l = residue O F by rw [one_pow,hF])
  refine ⟨s, ?_, hs⟩
  obtain ⟨c,hc⟩ := common_approx_overlap ht hsat hle hno
  let M := (sections A d ⊓ sections B e : Submodule R O)
  have hspan : (Submodule.span S (M : Set O)).FG := hfg.span
  have hclosed := (Submodule.isCompact_of_fg hspan).isClosed
  apply hclosed.closure_subset
  rw [mem_closure_iff]
  intro U hU hsu
  obtain ⟨n,_,hn⟩ := (hadic.hasBasis_nhds s).mem_iff.mp (hU.mem_nhds hsu)
  obtain ⟨a,ha',he'⟩ := hc n s (horizontal_approximation hl hu hs ha (n+c))
    (horizontal_approximation hl hu hs hb (n+c))
  exact ⟨a,hn ⟨a-s,he',by change s + (a-s) = a; abel⟩,Submodule.subset_span ha'⟩

end Algebraisation

/-- Scalar extension of an arithmetic lattice lies in every subring
containing the lattice and the completed constants. -/
theorem span_subring {S O : Type*} [CommRing S] [CommRing O] [Algebra S O]
    (A : Subring O) (hs : ∀ r : S, algebraMap S O r ∈ A) {T : Set O}
    (ht : T ⊆ A) {x : O} (hx : x ∈ Submodule.span S T) : x ∈ A := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact ht hz
  | zero => exact A.zero_mem
  | add z t _ _ hz ht' => exact A.add_mem hz ht'
  | smul r z _ hz => rw [Algebra.smul_def]; exact A.mul_mem (hs r) hz

section Descent

open scoped TensorProduct

variable {k B E C V : Type*} [Field k] [CommRing B] [Algebra k B]
    [Field E] [Algebra k E] [Field C] [Algebra k C] [IsAlgClosed C]
    [CommRing V] [Algebra k V]

/- A root expressed using finitely many completed constants already
gives a root after extending the constants to any algebraically closed
field. The original function retains its prescribed embedding. -/
set_option maxHeartbeats 900000 in
theorem descend_tensor (β : B →ₐ[k] V) (γ : C →ₐ[k] V)
    (l : ℕ) (f : B) (s : B ⊗[k] E) (hs : s ^ l = f ⊗ₜ[k] (1 : E)) :
    ∃ z : V, z ^ l = β f := by
  obtain ⟨n, a, b, he⟩ := TensorProduct.exists_sum_tmul_eq s
  let T := Algebra.adjoin k (Set.range b)
  haveI : Algebra.FiniteType k T :=
    Algebra.FiniteType.adjoin_of_finite (R := k) (Set.finite_range b)
  let b' (i : Fin n) : T := ⟨b i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let s' : B ⊗[k] T := ∑ i, a i ⊗ₜ[k] b' i
  let j := Algebra.TensorProduct.map (AlgHom.id k B) T.val
  have hj : Function.Injective j := by
    have e : j.toLinearMap =
        TensorProduct.map (LinearMap.id : B →ₗ[k] B) T.val.toLinearMap := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul x y => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    change Function.Injective j.toLinearMap
    rw [e]
    exact TensorProduct.map_injective_of_flat_flat _ _ (fun _ _ h => h)
      (fun _ _ h => Subtype.ext h)
  have hs' : s' ^ l = f ⊗ₜ[k] (1 : T) := by
    apply hj
    have hjs : j s' = s := by
      unfold s'
      rw [map_sum, he]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [map_pow, hjs, hs] <;> rfl
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI := Ideal.Quotient.field m
  haveI : Module.Finite k (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (T ⧸ m)
  haveI : Module.IsTorsionFree k (T ⧸ m) := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Algebra.IsIntegral k (T ⧸ m) := Algebra.IsIntegral.of_finite _ _
  haveI : Algebra.IsAlgebraic k (T ⧸ m) := Algebra.IsIntegral.isAlgebraic
  let e : (T ⧸ m) →ₐ[k] C := IsAlgClosed.lift
  let u := γ.comp (e.comp (Ideal.Quotient.mkₐ k m))
  let w := Algebra.TensorProduct.lift β u (fun _ _ => Commute.all _ _)
  refine ⟨w s', ?_⟩
  rw [← map_pow, hs']
  change β f * u 1 = β f
  rw [map_one, mul_one]

/-- For the two charts it suffices to take G as the inverse image of
the tensor algebra of arithmetic functions and completed constants. -/
theorem compare_tensor (β : B →ₐ[k] V) (γ : C →ₐ[k] V)
    {O W : Type*} [CommRing O] [CommRing W] (ι : O →+* W) (j : B ⊗[k] E →+* W)
    (hj : Function.Injective j) (l : ℕ) (f : B) (F : O)
    (hf : ι F = j (f ⊗ₜ[k] (1 : E)))
    (h : ∃ s ∈ j.range.comap ι, s ^ l = F) : ∃ z : V, z ^ l = β f := by
  obtain ⟨s, hs, hpow⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, j u = ι s := hs
  apply descend_tensor β γ l f u
  apply hj
  rw [map_pow, hu, ← map_pow, hpow, hf]

end Descent

section BasisIndependence

open IsLocalRing Module
open scoped WithZero TensorProduct

variable {R O : Type*} [CommRing R] [CommRing O] [IsLocalRing O] [Algebra R O]
    {M : Submodule R O} {t : R} {ι : Type*} [Fintype ι]

/-- A saturated lattice has an independent reduction. -/
theorem residue_coordinates (b : Basis ι R M) (hs : Saturated t M)
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (c : ι → R) (hc : (∑ i, algebraMap R O (c i) * (b i : O)) ∈ maximalIdeal O) :
    ∀ i, algebraMap R O (c i) ∈ maximalIdeal O := by
  let z : M := ∑ i, c i • b i
  have he : (z : O) = ∑ i, algebraMap R O (c i) * (b i : O) := by
    change M.subtype (∑ i, c i • b i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,Algebra.smul_def]
    rfl
  rw [← he,ht,Ideal.mem_span_singleton] at hc
  obtain ⟨y,hy⟩ := hc
  rw [← Algebra.smul_def] at hy
  have hym := hs y (by rw [← hy]; exact z.property)
  have hz : z = t • (⟨y,hym⟩ : M) := Subtype.ext hy
  intro i
  have hi : c i = t * b.repr ⟨y,hym⟩ i := by
    calc
      _ = b.repr z i := (congrFun (b.repr_sum_self c) i).symm
      _ = _ := by rw [hz,map_smul,Finsupp.smul_apply,smul_eq_mul]
  rw [hi,map_mul,ht,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

variable {S W : Type*} [Field S] [Field W]

theorem independent_constants (b : Basis ι R M) (hs : Saturated t M)
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (i : O →+* W) (hi : Function.Injective i) (γ : S →+* W)
    (v : Valuation W ℤᵐ⁰)
    (lift : ∀ s : S, v (γ s) ≤ 1 → ∃ a : O, i a = γ s ∧
      ∃ r : R, algebraMap R O r - a ∈ maximalIdeal O)
    (c : ι → S) (hc : ∑ j, γ (c j) * i (b j) = 0) :
    ∀ j, c j = 0 := by
  classical
  intro j
  by_contra hn
  obtain ⟨k,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun d => v (γ (c d))) ⟨j, Finset.mem_univ _⟩
  have hj : 0 < v (γ (c j)) := zero_lt_iff.mpr (v.ne_zero_iff.mpr (by
    intro h
    exact hn (γ.injective (h.trans (map_zero _).symm))))
  have hk := hj.trans_le (hmax j (Finset.mem_univ j))
  have hk0 : c k ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at hk
    exact lt_irrefl _ hk
  have rel (d : ι) : v (γ (c d / c k)) ≤ 1 := by
    rw [map_div₀, map_div₀, div_le_one₀ hk]
    exact hmax d (Finset.mem_univ d)
  choose a ha r hr using fun d => lift (c d / c k) (rel d)
  have ha0 : ∑ d, a d * (b d : O) = 0 := by
    apply hi
    rw [map_sum,map_zero]
    calc
      _ = ∑ d, (γ (c d) * i (b d)) / γ (c k) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_mul,ha,map_div₀,div_mul_eq_mul_div]
      _ = 0 := by rw [← Finset.sum_div, hc, zero_div]
  have hm : (∑ d, algebraMap R O (r d) * (b d : O)) ∈ maximalIdeal O := by
    have hmem : (∑ d, (algebraMap R O (r d) - a d) * (b d : O)) ∈ maximalIdeal O :=
      (maximalIdeal O).sum_mem (fun d _ => (maximalIdeal O).mul_mem_right _ (hr d))
    simpa only [sub_mul, Finset.sum_sub_distrib, ha0, sub_zero] using hmem
  have ha1 : a k = 1 := by
    apply hi
    rw [ha, div_self hk0, map_one, map_one]
  have hbad := (maximalIdeal O).sub_mem (residue_coordinates b hs ht r hm k) (hr k)
  rw [sub_sub_cancel,ha1] at hbad
  exact (inferInstance : (maximalIdeal O).IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr hbad)

end BasisIndependence

section TensorInjection

open IsLocalRing Module
open scoped WithZero TensorProduct

variable {R O S W K B : Type} [CommRing R] [CommRing O] [IsLocalRing O]
    [Algebra R O] [Field S] [Field W] [Field K] [Field B] [Algebra K S] [Algebra K B]

/-- Injectivity over the completed constants follows by clearing a common
denominator into a saturated lattice for each finite list of functions. -/
theorem tensor_injective {t : R}
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (i : O →+* W) (hi : Function.Injective i) (γ : S →+* W) (β : B →+* W)
    (v : Valuation W ℤᵐ⁰)
    (lift : ∀ s : S, v (γ s) ≤ 1 → ∃ a : O, i a = γ s ∧
      ∃ r : R, algebraMap R O r - a ∈ maximalIdeal O)
    (lattice : ∀ n : ℕ, ∀ f : Fin n → B, ∃ (M : Submodule R O)
      (ι : Type) (_ : Fintype ι) (b : Basis ι R M) (u : ι → B) (d : B)
      (c : Fin n → ι → K), Saturated t M ∧ d ≠ 0 ∧
      (∀ r, i (b r) = β (u r)) ∧ ∀ k, d * f k = ∑ r, c k r • u r)
    (j : B ⊗[K] S →+* W)
    (hj : ∀ a s, j (a ⊗ₜ[K] s) = β a * γ s) : Function.Injective j := by
  classical
  suffices h : ∀ x, j x = 0 → x = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (h _ (by rw [map_sub,hxy,sub_self]))
  intro x hx
  obtain ⟨n,f,a,ha⟩ := TensorProduct.exists_sum_tmul_eq x
  obtain ⟨M,ι,fi,b,u,d,c,hs,hd,hu,hc⟩ := lattice n f
  let y := (d ⊗ₜ[K] (1 : S)) * x
  let z : ι → S := fun r => ∑ k, c k r • a k
  have hy : y = ∑ r, u r ⊗ₜ[K] z r := by
    unfold y z
    rw [ha,Finset.mul_sum]
    simp_rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,hc,
      TensorProduct.sum_tmul,TensorProduct.smul_tmul,TensorProduct.tmul_sum]
    exact Finset.sum_comm
  have hy0 : j y = 0 := by unfold y; rw [map_mul,hx,mul_zero]
  have hsum : ∑ r, γ (z r) * i (b r) = 0 := by
    rw [← hy0, hy, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hj,hu,mul_comm]
  have hz := independent_constants b hs ht i hi γ v lift z hsum
  have hvan : y = 0 := by rw [hy]; simp [hz]
  calc
    x = (d⁻¹ ⊗ₜ[K] (1 : S)) * y := by
      unfold y
      rw [← mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,inv_mul_cancel₀ hd,
        one_mul,← Algebra.TensorProduct.one_def,one_mul]
    _ = 0 := by rw [hvan,mul_zero]

end TensorInjection

section ArithmeticLattice

open IsLocalRing Module

variable {R O W K B : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing O] [IsLocalRing O] [Algebra R O] [Module.IsTorsionFree R O]
    [Field W] [Field K] [Field B] [Algebra R K] [Algebra K B]

theorem lattice_basis {t : R} (i : O →+* W) (β : B →+* W)
    (hc : ∀ r : R, i (algebraMap R O r) =
      β (algebraMap K B (algebraMap R K r)))
    {n : ℕ} (f : Fin n → B) (M : Submodule R O) (d : B)
    (hs : Saturated t M) (hfg : M.FG) (hd : d ≠ 0)
    (ha : ∀ x : M, ∃ u : B, i x = β u)
    (hf : ∀ k, ∃ x : M, i x = β (d * f k)) :
    ∃ (N : Submodule R O) (ι : Type) (_ : Fintype ι) (b : Basis ι R N)
      (u : ι → B) (e : B) (c : Fin n → ι → K), Saturated t N ∧ e ≠ 0 ∧
      (∀ r, i (b r) = β (u r)) ∧ ∀ k, e * f k = ∑ r, c k r • u r := by
  classical
  letI : Module.Finite R M := Module.Finite.iff_fg.mpr hfg
  obtain ⟨m,b⟩ : Σ m : ℕ, Basis (Fin m) R M := Module.basisOfFiniteTypeTorsionFree'
  choose u hu using fun r => ha (b r)
  choose x hx using hf
  let c := fun k r => algebraMap R K (b.repr (x k) r)
  refine ⟨M,Fin m,inferInstance,b,u,d,c,hs,hd,hu,?_⟩
  intro k
  apply β.injective
  rw [← hx,map_sum]
  calc
    _ = i (M.subtype (∑ r, b.repr (x k) r • b r)) := by rw [b.sum_repr]; rfl
    _ = _ := by
      rw [map_sum,map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul,Algebra.smul_def,map_mul,hc,Algebra.smul_def,map_mul]
      exact congrArg (β (algebraMap K B (c k r)) * ·) (hu r)

end ArithmeticLattice

section ChartFractions

open IsLocalRing Module

variable {R O W B : Type} [CommRing R] [CommRing O] [Algebra R O] [IsDomain O]
    [Field W] [Field B]

structure ChartFractions (U : Subalgebra R O) (i : O →+* W) (β : B →+* W) : Prop where
  arith : ∀ u ∈ U, ∃ y, i u = β y
  clear : ∀ f : B, ∃ u ∈ U, u ≠ 0 ∧ ∃ v ∈ U, i v = i u * β f

theorem ChartFractions.list {U : Subalgebra R O} {i : O →+* W} {β : B →+* W}
    (h : ChartFractions U i β) {n : ℕ} (f : Fin n → B) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ k, ∃ v ∈ U, i v = i u * β (f k) := by
  classical
  choose u hu hn v hv he using fun k => h.clear (f k)
  refine ⟨∏ k, u k, U.prod_mem fun k _ => hu k,
    Finset.prod_ne_zero_iff.mpr fun k _ => hn k, ?_⟩
  intro k
  let d := ∏ a ∈ Finset.univ.erase k, u a
  have hd : d ∈ U := U.prod_mem fun a _ => hu a
  refine ⟨d * v k,U.mul_mem hd (hv k),?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), map_mul, he,
    map_mul, mul_assoc]


theorem Saturated.sections {U : Subalgebra R O} {t : R} (h : Saturated t U.toSubmodule)
    (d : Oˣ) : Saturated t (KummerGood.sections U d) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hx
  change (d : O) * y = t • x at he
  refine ⟨(↑d⁻¹ : O) * x, h _ ?_, ?_⟩
  · have he' : t • ((↑d⁻¹ : O) * x) = y := by
      rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, ← he,
        ← mul_assoc,Units.inv_mul,one_mul]
    rw [he']
    exact hy
  · change (d : O) * ((↑d⁻¹ : O) * x) = _
    rw [← mul_assoc,Units.mul_inv,one_mul]

variable [IsDiscreteValuationRing O]

theorem ChartFractions.units {U : Subalgebra R O} {i : O →+* W} {β : B →+* W}
    (h : ChartFractions U i β) {t : R}
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t}) (hi : Function.Injective i)
    (hs : Saturated t U.toSubmodule) {n : ℕ} (f : Fin n → B) (x : Fin n → O)
    (hx : ∀ k, i (x k) = β (f k)) :
    ∃ d : Oˣ, (d : O) ∈ U ∧ ∀ k, (d : O) * x k ∈ U := by
  obtain ⟨u,hu,hn,he⟩ := h.list f
  obtain ⟨a,d,hd⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ht)
  have hd' : t ^ a • (d : O) = u := by
    rw [Algebra.smul_def,map_pow,mul_comm,← hd]
  refine ⟨d,hs.pow a (by rw [hd']; exact hu), ?_⟩
  intro k
  obtain ⟨v,hv,hv'⟩ := he k
  have hvx : u * x k = v := hi (by rw [map_mul,hx,hv'])
  apply hs.pow a
  rw [Algebra.smul_def,← mul_assoc,← Algebra.smul_def,hd',hvx]
  exact hv

variable {K : Type} [Field K] [Algebra R K] [Algebra K B] [IsDomain R]
    [IsPrincipalIdealRing R] [Module.IsTorsionFree R O]

theorem chart_basis {U V : Subalgebra R O} {i : O →+* W} {β : B →+* W}
    (hU : ChartFractions U i β) (hV : ChartFractions V i β)
    {t : R} (ht : maximalIdeal O = Ideal.span {algebraMap R O t}) (hi : Function.Injective i)
    (hsU : Saturated t U.toSubmodule) (hsV : Saturated t V.toSubmodule)
    (hfg : ∀ d : Oˣ, (sections U 1 ⊓ sections V d).FG)
    (hc : ∀ r : R, i (algebraMap R O r) = β (algebraMap K B (algebraMap R K r)))
    (n : ℕ) (f : Fin n → B) :
    ∃ (N : Submodule R O) (ι : Type) (_ : Fintype ι) (b : Basis ι R N)
      (u : ι → B) (e : B) (c : Fin n → ι → K), Saturated t N ∧ e ≠ 0 ∧
      (∀ r, i (b r) = β (u r)) ∧ ∀ k, e * f k = ∑ r, c k r • u r := by
  obtain ⟨u,hu,hun,he⟩ := hU.list f
  obtain ⟨d,hd⟩ := hU.arith u hu
  have hd0 : d ≠ 0 := by
    intro h
    apply hun
    apply hi
    rw [hd,h,map_zero,map_zero]
  choose x hx hh using he
  have hx' (k) : i (x k) = β (d * f k) := by rw [map_mul,hh,hd]
  obtain ⟨e,_,he'⟩ := hV.units ht hi hsV (fun k => d * f k) x hx'
  let M := sections U 1 ⊓ sections V e⁻¹
  have hs : Saturated t M := fun z hz =>
    ⟨hsU.sections 1 _ hz.1,hsV.sections e⁻¹ _ hz.2⟩
  refine lattice_basis i β hc f M d hs (hfg e⁻¹) hd0 ?_ ?_
  · intro a
    obtain ⟨y,hy,hy'⟩ := a.property.1
    change ((1 : Oˣ) : O) * y = a.val at hy'
    rw [← hy',Units.val_one,one_mul]
    exact hU.arith y hy
  · intro k
    have hmem : x k ∈ M := by
      refine ⟨⟨x k,hx k,?_⟩,⟨(e : O) * x k,he' k,?_⟩⟩
      · change ((1 : Oˣ) : O) * x k = _
        rw [Units.val_one,one_mul]
      · change (↑e⁻¹ : O) * ((e : O) * x k) = _
        rw [← mul_assoc,Units.inv_mul,one_mul]
    exact ⟨⟨x k,hmem⟩,hx' k⟩

end ChartFractions

section AuxiliaryDescent

open scoped TensorProduct

variable {k A B E C V O W : Type} [Field k] [Field A] [Algebra k A]
    [Field B] [Algebra A B] [FiniteDimensional A B] [Algebra k B] [IsScalarTower k A B]
    [Field E] [Algebra k E] [Field C] [Algebra k C] [IsAlgClosed C]
    [Field V] [Algebra k V] [Algebra A V] [IsScalarTower k A V]
    [CommRing O] [CommRing W]

/-- Descend from the vertical completion to the original geometric
function field. The auxiliary cover may disconnect over the geometric
constants. Taking its full algebra norm still has degree prime to ℓ. -/
theorem compare_cover (γ : C →ₐ[k] V)
    (ι : O →+* W) (j : B ⊗[k] E →+* W) (hj : Function.Injective j)
    {l : ℕ} (hl : l.Prime) (hd : Nat.Coprime (Module.finrank A B) l) (f : A) (hf : f ≠ 0) (F : O)
    (he : ι F = j (algebraMap A B f ⊗ₜ[k] (1 : E)))
    (h : ∃ s ∈ j.range.comap ι, s ^ l = F) :
    ∃ z : V, z ^ l = algebraMap A V f := by
  let β := (Algebra.TensorProduct.includeRight : B →ₐ[A] V ⊗[A] B).restrictScalars k
  let δ := (Algebra.TensorProduct.includeLeft : V →ₐ[k] V ⊗[A] B).comp γ
  obtain ⟨s,hs⟩ := compare_tensor β δ ι j hj l _ F he h
  have he' : β (algebraMap A B f) = algebraMap V (V ⊗[A] B) (algebraMap A V f) :=
    (Algebra.TensorProduct.includeRight : B →ₐ[A] V ⊗[A] B).commutes f
  have rank : Module.finrank V (V ⊗[A] B) = Module.finrank A B :=
    Module.finrank_baseChange
  have hf' : algebraMap A V f ≠ 0 := by
    intro hz
    exact hf ((algebraMap A V).injective (hz.trans (map_zero _).symm))
  exact KummerAuxiliary.descend (L := V ⊗[A] B) hl
    (by rw [rank]; exact hd) hf' s (hs.trans he')

end AuxiliaryDescent

section ArithmeticComparison

open IsLocalRing Module
open scoped TensorProduct WithZero

variable {R O W E k A B C V : Type}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Algebra R O] [Module.IsTorsionFree R O] [TopologicalSpace O] [T2Space O] [ContinuousAdd O]
    [Field W] [Field k] [Algebra R k] [Field A] [Algebra k A]
    [Field B] [Algebra A B] [FiniteDimensional A B] [Algebra k B] [IsScalarTower k A B]
    [Field E] [Algebra k E] [Field C] [Algebra k C] [IsAlgClosed C]
    [Field V] [Algebra k V] [Algebra A V] [IsScalarTower k A V]

/- The integral arithmetic comparison. Both charts use the same
vertical completion. The lift of roots uses no assumed global
lifting map on the Jacobian or the characters. -/
set_option maxHeartbeats 900000 in
theorem integral_comparison (S : Type) [CommRing S] [Algebra R S] [Algebra S O]
    [IsScalarTower R S O] [TopologicalSpace S] [CompactSpace S] [ContinuousSMul S O]
    [Algebra S E] (δ : C →ₐ[k] V)
    (i : O →+* W) (hi : Function.Injective i) (γ : E →+* W) (β : B →+* W)
    (hc : ∀ r : R, i (algebraMap R O r) = β (algebraMap k B (algebraMap R k r)))
    (hγ : ∀ r : S, i (algebraMap S O r) = γ (algebraMap S E r))
    (j : B ⊗[k] E →+* W) (hj : ∀ a s, j (a ⊗ₜ[k] s) = β a * γ s)
    (v : Valuation W ℤᵐ⁰)
    (lift : ∀ s : E, v (γ s) ≤ 1 → ∃ a : O, i a = γ s ∧
      ∃ r : R, algebraMap R O r - a ∈ maximalIdeal O)
    {l : ℕ} (hl : l.Prime) (hd : Nat.Coprime (Module.finrank A B) l) (hl' : IsUnit (l : O))
    (f : A) (hf : f ≠ 0) (F : O) (he : i F = β (algebraMap A B f))
    (hF : residue O F = 1)
    (U T : Subalgebra R O) (hU : ChartFractions U i β) (hT : ChartFractions T i β)
    (t : R) (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (hadic : IsAdic (maximalIdeal O)) (hsU : Saturated t U.toSubmodule)
    (hsT : Saturated t T.toSubmodule)
    (hfg : ∀ d e : Oˣ, (sections U d ⊓ sections T e).FG)
    (d e : Oˣ) (hd' : ∃ b : B, i (d : O) = β b)
    (A₀ : Submodule R O) (hsat : Saturated t A₀)
    (hle : sections U d ⊔ sections T e ≤ A₀)
    (hno : IsNoetherian R (A₀ ⧸ (sections U d ⊔ sections T e).comap A₀.subtype))
    (ha : Horizontal U d l F) (hb : Horizontal T e l F) :
    ∃ z : V, z ^ l = algebraMap A V f := by
  have hinj := tensor_injective ht i hi γ β v lift
    (chart_basis hU hT ht hi hsU hsT (hfg 1) hc) j hj
  refine compare_cover δ i j hinj hl hd f hf F (by rw [hj,map_one,mul_one,he]) ?_
  obtain ⟨s,hmem,hs⟩ := inertia_lift S hl.pos hl' hF U T d e t ht hadic
    A₀ hsat hle hno (hfg d e) ha hb
  refine ⟨s,span_subring _ ?_ ?_ hmem,hs⟩
  · intro r
    exact ⟨(1 : B) ⊗ₜ[k] algebraMap S E r,by rw [hj,map_one,one_mul,hγ]⟩
  · intro x hx
    obtain ⟨u,hu,hu'⟩ := hx.1
    change (d : O) * u = x at hu'
    obtain ⟨b,hb'⟩ := hd'
    obtain ⟨c,hc'⟩ := hU.arith u hu
    exact ⟨(b * c) ⊗ₜ[k] (1 : E),by
      rw [← hu', hj,map_one,mul_one,map_mul,map_mul,hb',hc']⟩

end ArithmeticComparison

section ConstantClosure

open IsLocalRing Filter Topology
open scoped Pointwise

variable {R O : Type} [CommRing R] [IsLocalRing R] [CommRing O] [IsLocalRing O]
    [Algebra R O] [UniformSpace O] [IsUniformAddGroup O] [IsTopologicalRing O]

/-- Only the completed constants have to be compact. The residue field
of the ambient vertical valuation is allowed to be infinite. -/
theorem compact_constants [CompleteSpace O] [IsNoetherianRing R]
    [Finite (ResidueField R)] (h : IsAdic (maximalIdeal O))
    [IsLocalHom (algebraMap R O)] :
    CompactSpace (⊥ : Subalgebra R O).topologicalClosure := by
  apply isCompact_iff_compactSpace.mp
  rw [Subalgebra.topologicalClosure_coe]
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  apply totallyBounded_iff_subset_finite_iUnion_nhds_zero.mpr
  intro U hu
  obtain ⟨n,_,hn⟩ := h.hasBasis_nhds_zero.mem_iff.mp hu
  let I := maximalIdeal R ^ n
  haveI : Finite (R ⧸ maximalIdeal R) := inferInstanceAs (Finite (ResidueField R))
  haveI : Finite (R ⧸ I) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
  let ϕ := Ideal.Quotient.mk I
  choose f hf using (Ideal.Quotient.mk_surjective (I := I))
  let c := fun x : R ⧸ I => algebraMap R O (f x)
  refine ⟨Set.range c,Set.finite_range c,?_⟩
  intro x hx
  obtain ⟨r,rfl⟩ := (show x ∈ Set.range (algebraMap R O) from hx)
  refine Set.mem_iUnion₂.mpr ⟨c (ϕ r), Set.mem_range_self _,
    algebraMap R O r - c (ϕ r), hn ?_, ?_⟩
  · have he : r - f (ϕ r) ∈ maximalIdeal R ^ n :=
      Ideal.Quotient.eq.mp (hf (ϕ r)).symm
    have hh := Ideal.mem_map_of_mem (algebraMap R O) he
    rw [Ideal.map_pow,map_sub] at hh
    exact (Ideal.pow_right_mono (map_maximalIdeal_le (algebraMap R O)) n) hh
  · change c (ϕ r) + (algebraMap R O r - c (ϕ r)) = _
    abel

variable [IsDomain O] [IsDiscreteValuationRing O] [IsLocalHom (algebraMap R O)]

private theorem coefficient_approx {t : R}
    (hr : maximalIdeal R = Ideal.span {t})
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (h : IsAdic (maximalIdeal O)) (n : ℕ) (x : O)
    (hx : algebraMap R O t ^ n * x ∈ (⊥ : Subalgebra R O).topologicalClosure) :
    ∃ r : R, residue O (algebraMap R O r) = residue O x := by
  have hmem : ∃ r, algebraMap R O r - algebraMap R O t ^ n * x ∈ maximalIdeal O ^ (n+1) := by
    let z := algebraMap R O t ^ n * x
    have hcl : z ∈ closure ((⊥ : Subalgebra R O) : Set O) := hx
    obtain ⟨a,⟨b,hb,hba⟩,ha⟩ := mem_closure_iff_nhds.mp hcl _
      ((h.hasBasis_nhds z).mem_of_mem (i := n+1) trivial)
    obtain ⟨r,hr'⟩ := (show a ∈ Set.range (algebraMap R O) from ha)
    change z + b = a at hba
    refine ⟨r,?_⟩
    rw [hr',← hba]
    change z + b - z ∈ _
    rwa [add_sub_cancel_left]
  clear hx
  induction n with
  | zero =>
    obtain ⟨r,he⟩ := hmem
    rw [pow_zero,one_mul,Nat.zero_add,pow_one] at he
    exact ⟨r,sub_eq_zero.mp (by rw [← map_sub]; exact (residue_eq_zero_iff _).mpr he)⟩
  | succ n ih =>
    obtain ⟨r,he⟩ := hmem
    let p := algebraMap R O t
    have hp : Irreducible p := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ht
    rw [ht,Ideal.span_singleton_pow,Ideal.mem_span_singleton, pow_succ' _ (n+1),
      pow_succ' _ n, mul_assoc] at he
    obtain ⟨u,hu⟩ := he
    have hr' : r ∈ maximalIdeal R := by
      rw [← maximalIdeal_comap (algebraMap R O),Ideal.mem_comap, ht,Ideal.mem_span_singleton]
      apply (dvd_sub_left (dvd_mul_right p (p ^ n * x))).mp
      exact ⟨(p * p ^ n) * u,by rw [hu,mul_assoc p (p * p ^ n) u]⟩
    rw [hr,Ideal.mem_span_singleton] at hr'
    obtain ⟨s,rfl⟩ := hr'
    refine ih ⟨s,?_⟩
    rw [ht,Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ' _ n]
    refine ⟨u,mul_left_cancel₀ hp.ne_zero ?_⟩
    rw [map_mul, ← mul_sub, mul_assoc] at hu
    exact hu

theorem fraction_residue {t : R}
    (hr : maximalIdeal R = Ideal.span {t})
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t}) (h : IsAdic (maximalIdeal O))
    {a b : O} (hb : b ≠ 0) (hb' : b ∈ (⊥ : Subalgebra R O).topologicalClosure)
    (ha : b * a ∈ (⊥ : Subalgebra R O).topologicalClosure) :
    ∃ r : R, algebraMap R O r - a ∈ maximalIdeal O := by
  obtain ⟨n,d,hd⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ht)
  rw [hd,mul_comm] at hb'
  rw [hd,mul_comm (d : O),mul_assoc] at ha
  obtain ⟨c,hc⟩ := coefficient_approx hr ht h n _ hb'
  obtain ⟨r,hr'⟩ := coefficient_approx hr ht h n _ ha
  have hunit : IsUnit c := by
    rw [← isUnit_map_iff (algebraMap R O), ← residue_ne_zero_iff_isUnit,hc]
    exact (residue_ne_zero_iff_isUnit _).mpr d.isUnit
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp hunit
  refine ⟨s*r,?_⟩
  rw [← residue_eq_zero_iff, map_sub,sub_eq_zero,map_mul,map_mul, hr',map_mul,
    ← mul_assoc,← hc, ← map_mul (residue O) (algebraMap R O s) (algebraMap R O c),
    ← map_mul (algebraMap R O) s c,mul_comm s c,hs,map_one,map_one,one_mul]

open scoped WithZero

theorem constants_lift {t : R}
    (hr : maximalIdeal R = Ideal.span {t})
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t}) (h : IsAdic (maximalIdeal O))
    {E W : Type} [Field E] [Field W]
    [Algebra (⊥ : Subalgebra R O).topologicalClosure E]
    [IsFractionRing (⊥ : Subalgebra R O).topologicalClosure E]
    (i : O →+* W) (hi : Function.Injective i) (γ : E →+* W)
    (hγ : ∀ r : (⊥ : Subalgebra R O).topologicalClosure, i r = γ (algebraMap _ E r))
    (v : Valuation W ℤᵐ⁰) (hv : ∀ w : W, v w ≤ 1 → ∃ a, i a = w)
    (s : E) (hs : v (γ s) ≤ 1) :
    ∃ a : O, i a = γ s ∧ ∃ r : R, algebraMap R O r - a ∈ maximalIdeal O := by
  obtain ⟨a,ha⟩ := hv _ hs
  refine ⟨a,ha,?_⟩
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective
    (⊥ : Subalgebra R O).topologicalClosure s
  have hy0 : (y : O) ≠ 0 := by
    intro h0
    exact (nonZeroDivisors.ne_zero hy) (Subtype.ext h0)
  have hx : (y : O) * a = x := by
    have hi0 : i y ≠ 0 := fun e => hy0 (hi (e.trans (map_zero i).symm))
    apply hi
    rw [map_mul,ha,map_div₀,← hγ,← hγ, mul_div_cancel₀ _ hi0]
  exact fraction_residue hr ht h hy0 y.property (by rw [hx]; exact x.property)

end ConstantClosure

section VerticalComparison

open IsLocalRing Module
open scoped TensorProduct WithZero

variable {R O W k A B C V : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Algebra R O] [Module.IsTorsionFree R O] [IsLocalHom (algebraMap R O)]
    [UniformSpace O] [T2Space O] [IsUniformAddGroup O] [IsTopologicalRing O] [CompleteSpace O]
    [Field W] [Field k] [Algebra R k] [IsFractionRing R k] [Field A] [Algebra k A]
    [Field B] [Algebra A B] [FiniteDimensional A B] [Algebra k B] [IsScalarTower k A B]
    [Field C] [Algebra k C] [IsAlgClosed C]
    [Field V] [Algebra k V] [Algebra A V] [IsScalarTower k A V]

set_option maxHeartbeats 1600000 in
theorem vertical_comparison (δ : C →ₐ[k] V)
    (i : O →+* W) (hi : Function.Injective i) (β : B →+* W)
    (hc : ∀ r : R, i (algebraMap R O r) = β (algebraMap k B (algebraMap R k r)))
    (v : Valuation W ℤᵐ⁰) (hv : ∀ w : W, v w ≤ 1 → ∃ a, i a = w)
    {l : ℕ} (hl : l.Prime) (hd : Nat.Coprime (Module.finrank A B) l) (hl' : IsUnit (l : O))
    (f : A) (hf : f ≠ 0) (F : O) (he : i F = β (algebraMap A B f))
    (hF : residue O F = 1)
    (U T : Subalgebra R O) (hU : ChartFractions U i β) (hT : ChartFractions T i β)
    (t : R) (hr : maximalIdeal R = Ideal.span {t})
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (hadic : IsAdic (maximalIdeal O)) (hsU : Saturated t U.toSubmodule)
    (hsT : Saturated t T.toSubmodule)
    (hfg : ∀ d e : Oˣ, (sections U d ⊓ sections T e).FG)
    (d e : Oˣ) (hd' : ∃ b : B, i (d : O) = β b)
    (A₀ : Submodule R O) (hsat : Saturated t A₀)
    (hle : sections U d ⊔ sections T e ≤ A₀)
    (hno : IsNoetherian R (A₀ ⧸ (sections U d ⊔ sections T e).comap A₀.subtype))
    (ha : Horizontal U d l F) (hb : Horizontal T e l F) :
    ∃ z : V, z ^ l = algebraMap A V f := by
  let S := (⊥ : Subalgebra R O).topologicalClosure
  haveI : CompactSpace S := compact_constants hadic
  let E := FractionRing S
  let m : S →+* W := i.comp S.val.toRingHom
  have hm : Function.Injective m := fun _ _ he => Subtype.ext (hi he)
  let γ : E →+* W := IsFractionRing.lift hm
  have hγ : ∀ r : S, i r = γ (algebraMap S E r) :=
    fun r => (IsFractionRing.lift_algebraMap hm r).symm
  let q : R →+* E := (algebraMap S E).comp (algebraMap R S)
  have hq : Function.Injective q := by
    intro r s eq
    have h : algebraMap R S r = algebraMap R S s := IsFractionRing.injective S E eq
    have h' : algebraMap R O r = algebraMap R O s := congrArg Subtype.val h
    exact IsFractionRing.injective R k ((algebraMap k B).injective (β.injective
      ((hc r).symm.trans ((congrArg i h').trans (hc s)))))
  let η : k →+* E := IsFractionRing.lift hq
  let w := β.comp (algebraMap k B)
  letI : Algebra k E := η.toAlgebra
  letI : Algebra k W := w.toAlgebra
  have comm (a : k) : γ (η a) = w a := by
    have base (r : R) : γ (η (algebraMap R k r)) = w (algebraMap R k r) := by
      have h : η (algebraMap R k r) = q r := IsFractionRing.lift_algebraMap hq _
      rw [h]
      exact (hγ (algebraMap R S r)).symm.trans (hc r)
    obtain ⟨r,s,_,rfl⟩ := IsFractionRing.div_surjective R a
    rw [map_div₀,map_div₀,map_div₀,base,base]
  let β' : B →ₐ[k] W := { β with commutes' := fun _ => rfl }
  let γ' : E →ₐ[k] W := { γ with commutes' := comm }
  let j := Algebra.TensorProduct.lift β' γ' (fun _ _ => Commute.all _ _)
  exact integral_comparison S δ i hi γ β hc hγ j.toRingHom (fun _ _ => rfl) v
    (constants_lift hr ht hadic i hi γ hγ v hv) hl hd hl' f hf F he hF U T hU hT
    t ht hadic hsU hsT hfg d e hd' A₀ hsat hle hno ha hb

end VerticalComparison

section GenericDivisors

open IsLocalRing IsDedekindDomain
open scoped WithZero

variable {R k B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field k] [Algebra R k] [IsFractionRing R k] [Field B] [Algebra k B]

/-- Divisibility of all geometric orders is intrinsic to the
arithmetic function field and pulls back to any finite cover. -/
def Divisible (k : Type) [Field k] [Algebra k B] (l : ℕ) (f : B) : Prop :=
  ∀ v : Valuation B ℤᵐ⁰,
    (∀ c : k, c ≠ 0 → v (algebraMap k B c) = 1) →
    ∃ n : ℤ, v f = WithZero.exp (n * (l : ℤ))

theorem Divisible.pull {A : Type} [Field A] [Algebra k A] [Algebra A B]
    [IsScalarTower k A B] {l : ℕ} {f : A} (h : Divisible k l f) :
    Divisible k l (algebraMap A B f) := by
  intro v hv
  exact h (v.comap (algebraMap A B)) fun c hc => by
    rw [Valuation.comap_apply,← IsScalarTower.algebraMap_apply]
    exact hv c hc

theorem Divisible.scale {l : ℕ} {f : B} (h : Divisible k l f) (c : k) (hc : c ≠ 0) :
    Divisible k l (algebraMap k B c * f) := by
  intro v hv
  rw [v.map_mul,hv c hc,one_mul]
  exact h v hv

variable {U : Type} [CommRing U] [IsDomain U] [Algebra R U]
    [Algebra U B] [IsFractionRing U B]

private theorem constant_unit {t : R} (ht : maximalIdeal R = Ideal.span {t})
    {D : Type} [CommRing D] [Algebra U D] [IsLocalization.Away (algebraMap R U t) D]
    (r : R) (hr : r ≠ 0) : IsUnit (algebraMap U D (algebraMap R U r)) := by
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ht)
  rw [hu,map_mul,map_mul,map_pow,map_pow]
  exact ((u.isUnit.map (algebraMap R U)).map _).mul
    ((IsLocalization.Away.algebraMap_isUnit (algebraMap R U t)).pow n)

theorem generic_trivial {t : R} (ht : maximalIdeal R = Ideal.span {t})
    (hc : ∀ r : R, algebraMap U B (algebraMap R U r) =
      algebraMap k B (algebraMap R k r))
    {D : Type} [CommRing D] [IsDedekindDomain D] [Algebra U D]
    [IsLocalization.Away (algebraMap R U t) D]
    [Algebra D B] [IsScalarTower U D B] [IsFractionRing D B]
    (v : HeightOneSpectrum D) (c : k) (h : c ≠ 0) :
    v.valuation B (algebraMap k B c) = 1 := by
  have val (r : R) (hr : r ≠ 0) :
      v.valuation B (algebraMap k B (algebraMap R k r)) = 1 := by
    rw [← hc,IsScalarTower.algebraMap_apply U D B,v.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr
      (v.asIdeal.notMem_of_isUnit (constant_unit ht r hr))
  obtain ⟨r,s,hs,rfl⟩ := IsFractionRing.div_surjective R c
  have hr : r ≠ 0 := by
    intro h0
    exact h (by rw [h0,map_zero,zero_div])
  rw [map_div₀,map_div₀,val r hr,val s (nonZeroDivisors.ne_zero hs),div_one]

theorem generic_power {t : R} (ht : maximalIdeal R = Ideal.span {t})
    (hc : ∀ r : R, algebraMap U B (algebraMap R U r) =
      algebraMap k B (algebraMap R k r))
    (ht' : algebraMap R U t ≠ 0) [IsDedekindDomain (Localization.Away (algebraMap R U t))]
    {l : ℕ} {f : B} (h : Divisible k l f) (hf : f ≠ 0)
    (w d : U) (hd : d ≠ 0)
    (he : algebraMap U B w = algebraMap U B d ^ l * f) :
    let D := Localization.Away (algebraMap R U t)
    ∃ J : Ideal D, J ^ l = Ideal.span {algebraMap U D w} := by
  let D := Localization.Away (algebraMap R U t)
  have hinj := IsFractionRing.injective U B
  have hunit : IsUnit (algebraMap U B (algebraMap R U t)) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr ht')
  letI : Algebra D B := (IsLocalization.Away.lift (algebraMap R U t) hunit : D →+* B).toAlgebra
  haveI : IsScalarTower U D B := IsScalarTower.of_algebraMap_eq
    fun x => (IsLocalization.Away.lift_eq _ hunit x).symm
  haveI : IsFractionRing D B := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (algebraMap R U t)) D B
  have hd' := (map_ne_zero_iff _ hinj).mpr hd
  have hn : algebraMap U D w ≠ 0 := by
    intro h0
    have hm : algebraMap U B w = 0 := by
      rw [IsScalarTower.algebraMap_apply U D B,h0,map_zero]
    exact mul_ne_zero (pow_ne_zero _ hd') hf (he.symm.trans hm)
  apply KummerHorizontal.ideal_power hn
  intro v
  rw [← v.valuation_of_algebraMap (K := B)]
  change ∃ k : ℤ, v.valuation B (algebraMap D B (algebraMap U D w)) = WithZero.exp (k * (l : ℤ))
  rw [← IsScalarTower.algebraMap_apply U D B,he]
  exact KummerArithmetic.clear_power _ hd' (h _ (generic_trivial ht hc v))

end GenericDivisors

section RegularCharts

open IsLocalRing

variable {R O W k B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R O]
    [Field W] [Field k] [Algebra R k] [IsFractionRing R k]
    [Field B] [Algebra k B]

/-- A chart before any Kummer function has been chosen. Its generic
and special fibres are normal curves, with the stated function fields. -/
structure Regular (t : R) (U : Subalgebra R O) [Algebra U B] (i : O →+* W) (β : B →+* W) :
    Prop where
  noeth : IsNoetherianRing U
  fraction : IsFractionRing U B
  compatible : ∀ x : U, i x = β (algebraMap U B x)
  generic : IsDedekindDomain (Localization.Away (algebraMap R U t))
  special : ∃ (T : Subalgebra ℤ (ResidueField O)) (_ : IsDedekindDomain T)
    (_ : IsFractionRing T (ResidueField O)) (f : U →+* T),
    Function.Surjective f ∧ (∀ x : U, (f x : ResidueField O) = residue O x) ∧
    RingHom.ker f = Ideal.span {algebraMap R U t}

variable {U : Subalgebra R O} [Algebra U B] {t : R} {i : O →+* W} {β : B →+* W}

theorem Regular.fractions (h : Regular t U i β) : ChartFractions U i β := by
  haveI := h.fraction
  refine ⟨fun u hu => ⟨_,h.compatible ⟨u,hu⟩⟩,?_⟩
  intro f
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective U f
  have hn := nonZeroDivisors.ne_zero hy
  refine ⟨y,y.property,fun e => hn (Subtype.ext e),x,x.property,?_⟩
  rw [h.compatible,h.compatible,← map_mul,
    mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy)]

theorem Regular.saturation (h : Regular t U i β)
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t}) :
    Saturated t U.toSubmodule := by
  have hirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ht
  obtain ⟨T,hT,hk,f,_,hr,hker⟩ := h.special
  apply saturated_of_reduction U hirr.ne_zero (by rw [ht];exact Ideal.mem_span_singleton_self _)
  intro x hx
  have hm : x ∈ RingHom.ker f := RingHom.mem_ker.mpr (Subtype.ext ((hr x).trans hx))
  rw [hker,Ideal.mem_span_singleton] at hm
  obtain ⟨b,hb⟩ := hm
  exact ⟨b,by rw [Algebra.smul_def,← hb]⟩

theorem Regular.horizontal (h : Regular t U i β)
    (hr : maximalIdeal R = Ideal.span {t})
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t})
    (hc : ∀ r : R, i (algebraMap R O r) =
      β (algebraMap k B (algebraMap R k r)))
    {l : ℕ} (hl : 0 < l) (hu : IsUnit (l : R))
    (f : B) (hf : f ≠ 0) (hrd : Divisible k l f)
    (F : O) (he : i F = β f) (u : Oˣ)
    (hu' : (u : O) ∈ U) (huF : (u : O) * F ∈ U) :
    Horizontal U u⁻¹ l F := by
  have hw : (u : O) ^ l * F ∈ U := by
    rw [show (u : O) ^ l = (u : O) ^ (l-1) * (u : O) by
      rw [← pow_succ,Nat.sub_add_cancel hl],mul_assoc]
    exact U.mul_mem (U.pow_mem hu' _) huF
  obtain ⟨T,hT,hk,φ,hφ,hres,hker⟩ := h.special
  have ht' : algebraMap R U t ≠ 0 := fun eq =>
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ht).ne_zero (congrArg Subtype.val eq)
  let w : U := ⟨_,hw⟩
  let a : U := ⟨(u : O),hu'⟩
  have hc' (r : R) : algebraMap U B (algebraMap R U r) =
      algebraMap k B (algebraMap R k r) :=
    β.injective ((h.compatible (algebraMap R U r)).symm.trans (hc r))
  have ha : a ≠ 0 := fun eq => u.ne_zero (congrArg Subtype.val eq)
  have he' : algebraMap U B w = algebraMap U B a ^ l * f := by
    apply β.injective
    rw [map_mul,map_pow,← h.compatible,← h.compatible,← he,← map_pow,← map_mul]

  haveI := h.fraction
  haveI := h.generic
  refine ⟨h.noeth,?_, T,hT,hk,φ,
    algebraMap R U t,w,hφ,hres,ht',hker,?_,generic_power hr hc' ht' hrd hf w a ha he'⟩
  · simpa only [map_natCast] using hu.map (algebraMap R U)
  · rw [inv_inv]

end RegularCharts

section FiniteLarge

open scoped Polynomial

variable {R K W : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K]
    [Algebra R K] [Algebra R[X] K] [IsScalarTower R R[X] K] [IsFractionRing R[X] K]
    [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

theorem finite_large {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    [Module R P] [Module R Q] [Module R[X] P] [Module R[X] Q]
    [IsScalarTower R R[X] P] [IsScalarTower R R[X] Q]
    [Module.Finite R[X] P] [Module.Finite R[X] Q]
    (f : P →ₗ[R] W) (g : Q →ₗ[R] W)
    (hf : ∀ z, f ((Polynomial.X : R[X]) • z) = algebraMap R[X] K Polynomial.X • f z)
    (hg : ∀ z, g ((Polynomial.X : R[X]) • z) = (algebraMap R[X] K Polynomial.X)⁻¹ • g z) :
    (LinearMap.range f ⊓ LinearMap.range g).FG := by
  classical
  obtain ⟨G,hG⟩ := KummerLattice.orbit_of_finite f _ hf
  obtain ⟨H,hH⟩ := KummerLattice.orbit_of_finite g _ hg
  let S := (G ∪ H : Finset W)
  let V := Submodule.span K (S : Set W)
  haveI : Module.Finite K V := Module.Finite.span_of_finite K S.finite_toSet
  have hle (x : K) (T : Finset W) (hT : T ⊆ S) :
      KummerLattice.orbit R x T ≤ V.restrictScalars R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,n,rfl⟩
    exact V.smul_mem _ (Submodule.subset_span (hT ha))
  let f' : P →ₗ[R] V := f.codRestrict (V.restrictScalars R)
    (fun p => hle _ G Finset.subset_union_left (hG ⟨p,rfl⟩))
  let g' : Q →ₗ[R] V := g.codRestrict (V.restrictScalars R)
    (fun q => hle _ H Finset.subset_union_right (hH ⟨q,rfl⟩))
  have hn := KummerLattice.finite_charts (Module.finBasis K V) f' g'
    (fun p => Subtype.ext (hf p)) (fun q => Subtype.ext (hg q))
  let j := (V.restrictScalars R).subtype
  have hm := hn.map j
  apply hm.of_le
  rintro w ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  have eq : g' q = f' p := Subtype.ext (hq.trans hp.symm)
  exact ⟨f' p,⟨⟨p,rfl⟩,⟨q,eq⟩⟩,hp⟩



end FiniteLarge

section FiniteCharts

open scoped Polynomial

variable {R O W : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing O] [Algebra R O] [Field W]

theorem chart_sections (i : O →+* W) (hi : Function.Injective i)
    (x : Oˣ) (hx : Transcendental R (x : O))
    (U T : Subalgebra R O)
    [Module R[X] U] [Module R[X] T]
    [IsScalarTower R R[X] U] [IsScalarTower R R[X] T]
    [Module.Finite R[X] U] [Module.Finite R[X] T]
    (hu : ∀ a : U, (((Polynomial.X : R[X]) • a : U) : O) = (x : O) * a)
    (ht : ∀ b : T, (((Polynomial.X : R[X]) • b : T) : O) = (↑x⁻¹ : O) * b)
    (d e : Oˣ) :
    (sections U d ⊓ sections T e).FG := by
  let K := FractionRing R[X]
  let f := i.comp (Polynomial.aeval (x : O) : R[X] →ₐ[R] O).toRingHom
  have hf : Function.Injective f := hi.comp (transcendental_iff_injective.mp hx)
  let η : K →+* W := IsFractionRing.lift hf
  letI : Algebra R W := (i.comp (algebraMap R O)).toAlgebra
  letI : Algebra K W := η.toAlgebra
  haveI : IsScalarTower R K W := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change i (algebraMap R O r) = η (algebraMap R K r)
    rw [IsScalarTower.algebraMap_apply R R[X] K]
    exact ((IsFractionRing.lift_algebraMap hf _).trans
      (show f (algebraMap R R[X] r) = i (algebraMap R O r) by
        exact congrArg i ((Polynomial.aeval (x : O) : R[X] →ₐ[R] O).commutes r))).symm
  let j : O →ₐ[R] W := { i with commutes' := fun _ => rfl }
  let u := j.toLinearMap.comp ((LinearMap.mul R O (d : O)).comp U.val.toLinearMap)
  let v := j.toLinearMap.comp ((LinearMap.mul R O (e : O)).comp T.val.toLinearMap)
  have hX : algebraMap K W (algebraMap R[X] K Polynomial.X) = i x := by
    change η (algebraMap R[X] K Polynomial.X) = _
    exact (IsFractionRing.lift_algebraMap hf _).trans
      (congrArg i (Polynomial.aeval_X (R := R) (x : O)))
  have hX' : algebraMap K W (algebraMap R[X] K Polynomial.X)⁻¹ = i (↑x⁻¹ : O) := by
    rw [map_inv₀,hX]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul,Units.mul_inv,map_one])
  have hup (a : U) : u ((Polynomial.X : R[X]) • a) = algebraMap R[X] K Polynomial.X • u a := by
    rw [Algebra.smul_def,hX]
    change i ((d : O) * (((Polynomial.X : R[X]) • a : U) : O)) = i x * i ((d : O) * a)
    rw [hu,← map_mul,mul_left_comm]
  have htp (b : T) : v ((Polynomial.X : R[X]) • b) = (algebraMap R[X] K Polynomial.X)⁻¹ • v b := by
    rw [Algebra.smul_def,hX']
    change i ((e : O) * (((Polynomial.X : R[X]) • b : T) : O)) = i (↑x⁻¹ : O) * i ((e : O) * b)
    rw [ht,← map_mul,mul_left_comm]
  have hm := finite_large u v hup htp
  apply Submodule.fg_of_fg_map_injective j.toLinearMap hi
  rw [Submodule.map_inf j.toLinearMap hi]
  have heq (A : Subalgebra R O) (a : Oˣ) :
      LinearMap.range (j.toLinearMap.comp ((LinearMap.mul R O (a : O)).comp A.val.toLinearMap)) =
      (sections A a).map j.toLinearMap := by
    rw [LinearMap.range_comp,LinearMap.range_comp]
    have hA : LinearMap.range A.val.toLinearMap = A.toSubmodule :=
      Submodule.range_subtype A.toSubmodule
    rw [hA] <;> rfl
  rw [← heq U d,← heq T e]
  exact hm

end FiniteCharts

section LaurentOverlap

open scoped Polynomial

variable {R O : Type} [CommRing R] [CommRing O] [Algebra R O]

theorem chart_generators (U : Subalgebra R O) [Module R[X] U] [IsScalarTower R R[X] U]
    [Module.Finite R[X] U] (x : O)
    (hu : ∀ a : U, (((Polynomial.X : R[X]) • a : U) : O) = x * a) :
    ∃ S : Set O, S.Finite ∧ S ⊆ U ∧
      U.toSubmodule ≤ Submodule.span R {w | ∃ z ∈ S, ∃ n : ℕ, w = x ^ n * z} := by
  classical
  obtain ⟨G,hG⟩ := Module.Finite.fg_top (R := R[X]) (M := U)
  let S := ((↑) : U → O) '' (G : Set U)
  let M := Submodule.span R {w | ∃ z ∈ S, ∃ n : ℕ, w = x ^ n * z}
  have hx (z : O) (hz : z ∈ M) : x * z ∈ M := by
    unfold M at hz
    induction hz using Submodule.span_induction with
    | mem a h =>
      obtain ⟨b,hb,n,rfl⟩ := h
      exact Submodule.subset_span ⟨b,hb,n+1,by rw [pow_succ',mul_assoc]⟩
    | zero => rw [mul_zero]; exact M.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact M.add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def,mul_left_comm,← Algebra.smul_def]
      exact M.smul_mem _ ha
  have hp (a : U) (ha : (a : O) ∈ M) (p : R[X]) : ((p • a : U) : O) ∈ M := by
    induction p using Polynomial.induction_on with
    | C r =>
      change (((algebraMap R R[X] r) • a : U) : O) ∈ M
      rw [IsScalarTower.algebraMap_smul]
      exact M.smul_mem _ ha
    | add p q hp hq =>
      rw [add_smul]
      exact M.add_mem hp hq
    | monomial n r ih =>
      rw [pow_succ',mul_left_comm,mul_smul,hu]
      exact hx _ ih
  refine ⟨S,G.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact a.property
  · intro z hz
    suffices ∀ a : U, (a : O) ∈ M from this ⟨z,hz⟩
    intro a
    have ha : a ∈ Submodule.span R[X] (G : Set U) := by rw [hG]; trivial

    induction ha using Submodule.span_induction with
    | mem a h => exact Submodule.subset_span ⟨a,⟨a,h,rfl⟩,0,by rw [pow_zero,one_mul]⟩
    | zero => exact M.zero_mem
    | add _ _ _ _ ha hb => exact M.add_mem ha hb
    | smul p a _ ha => exact hp a ha p

theorem further {U : Subalgebra R O} {x z : O} (hx : x ∈ U)
    {n : ℕ} (hz : x ^ n * z ∈ U) {m : ℕ} (hm : n ≤ m) :
    x ^ m * z ∈ U := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm,pow_add,mul_assoc]
  exact U.mul_mem (U.pow_mem hx a) hz

def overlap (U : Subalgebra R O) (x d : Oˣ) (hx : (x : O) ∈ U) : Submodule R O where
  carrier := {z | ∃ n : ℕ, (x : O) ^ n * ((↑d⁻¹ : O) * z) ∈ U}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨max m n,?_⟩
    rw [mul_add,mul_add]
    exact U.add_mem (further hx hm (le_max_left _ _)) (further hx hn (le_max_right _ _))
  smul_mem' := by
    rintro r a ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [Algebra.smul_def,mul_left_comm (↑d⁻¹ : O),mul_left_comm]
    exact U.mul_mem (U.algebraMap_mem r) hm

theorem overlap_saturated {U : Subalgebra R O} {t : R} (hs : Saturated t U.toSubmodule)
    (x d : Oˣ) (hx : (x : O) ∈ U) : Saturated t (overlap U x d hx) := by
  rintro a ⟨n,hn⟩
  refine ⟨n,hs _ ?_⟩
  rw [Algebra.smul_def,mul_left_comm (↑d⁻¹ : O),mul_left_comm] at hn
  rw [Algebra.smul_def]
  exact hn

theorem cover_overlap {U T : Subalgebra R O}
    (x d : Oˣ) (hx : (x : O) ∈ U) (a : ℕ)
    (ht : ∀ b ∈ T, ∃ n : ℕ, (x : O) ^ n * b ∈ U) :
    sections U d ⊔ sections T (d * x^a) ≤ overlap U x d hx := by
  refine sup_le ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨0,?_⟩
    change (x : O) ^ 0 * ((↑d⁻¹ : O) * ((d : O) * u)) ∈ U
    rwa [pow_zero,one_mul,← mul_assoc,Units.inv_mul,one_mul]
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨n,hn⟩ := ht v hv
    refine ⟨n,?_⟩
    change (x : O) ^ n * ((↑d⁻¹ : O) * (((d * x^a : Oˣ) : O) * v)) ∈ U
    rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc (d : O),← mul_assoc (↑d⁻¹ : O),
      Units.inv_mul,one_mul,mul_left_comm]
    exact U.mul_mem (U.pow_mem hx a) hn

theorem inverse_pow_mul (x : Oˣ) (n : ℕ) : (↑x⁻¹ : O) ^ n * (x : O) ^ n = 1 := by
  rw [← mul_pow,Units.inv_mul,one_pow]

theorem overlap_span {U : Subalgebra R O}
    (x d : Oˣ) (hx : (x : O) ∈ U) (S : Set O)
    (hS : U.toSubmodule ≤ Submodule.span R {w | ∃ z ∈ S, ∃ n : ℕ, w = (x : O)^n * z}) :
    overlap U x d hx ≤ Submodule.span R
      {w | ∃ z ∈ ((d : O) * ·) '' S, ∃ n : ℕ,
        w = (x : O)^n * z ∨ w = (↑x⁻¹ : O)^n * z} := by
  let W := Submodule.span R {w | ∃ z ∈ ((d : O) * ·) '' S, ∃ n : ℕ,
      w = (x : O)^n * z ∨ w = (↑x⁻¹ : O)^n * z}
  rintro z ⟨n,hn⟩
  let f := LinearMap.mul R O ((d : O) * (↑x⁻¹ : O) ^ n)
  suffices h : U.toSubmodule ≤ W.comap f by
    have he : f ((x : O)^n * ((↑d⁻¹ : O) * z)) = z := by
      change (d : O) * (↑x⁻¹ : O)^n * _ = _
      rw [mul_assoc,← mul_assoc ((↑x⁻¹ : O)^n),inverse_pow_mul,one_mul,← mul_assoc,Units.mul_inv,one_mul]
    exact he ▸ (show f ((x : O)^n * ((↑d⁻¹ : O) * z)) ∈ W from h hn)
  refine hS.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨y,hy,m,rfl⟩
  change f ((x : O)^m * y) ∈ W
  apply Submodule.subset_span
  refine ⟨(d : O) * y,⟨y,hy,rfl⟩,?_⟩
  change ∃ k : ℕ, (d : O) * (↑x⁻¹ : O)^n * ((x : O)^m * y) = (x : O)^k * ((d : O)*y) ∨
    (d : O) * (↑x⁻¹ : O)^n * ((x : O)^m * y) = (↑x⁻¹ : O)^k * ((d : O)*y)
  rcases le_total n m with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨k,Or.inl (by
      rw [pow_add,mul_assoc,mul_assoc ((x : O)^n),← mul_assoc ((↑x⁻¹ : O)^n),
        inverse_pow_mul,one_mul,mul_left_comm])⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨k,Or.inr (by
      rw [Nat.add_comm,pow_add,mul_assoc,mul_assoc ((↑x⁻¹ : O)^k),
        ← mul_assoc ((↑x⁻¹ : O)^m),inverse_pow_mul,one_mul,mul_left_comm])⟩

theorem overlap_cokernel [IsNoetherianRing R] {U T : Subalgebra R O}
    [Module R[X] U] [IsScalarTower R R[X] U] [Module.Finite R[X] U]
    (x d : Oˣ) (hx : (x : O) ∈ U) (hy : (↑x⁻¹ : O) ∈ T)
    (hu : ∀ z : U, (((Polynomial.X : R[X]) • z : U) : O) = (x : O) * z)
    (ht : ∀ b ∈ U, ∃ n : ℕ, (↑x⁻¹ : O)^n * b ∈ T)
    (ht' : ∀ b ∈ T, ∃ n : ℕ, (x : O)^n * b ∈ U) (a : ℕ) :
    let W := overlap U x d hx
    IsNoetherian R (W ⧸ (sections U d ⊔ sections T (d * x^a)).comap W.subtype) := by
  classical
  obtain ⟨S,hS,hU,hgen⟩ := chart_generators U x hu
  letI := hS.fintype
  choose m hm using fun z : S => ht z.val (hU z.property)
  let N := Finset.univ.sup m
  refine laurent_cokernel (cover_overlap x d hx a ht') x (((d : O) * ·) '' S) (hS.image _)
    (overlap_span x d hx S hgen) N ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩ n _
    refine ⟨(x : O)^n * z,U.mul_mem (U.pow_mem hx n) (hU hz),?_⟩
    exact mul_left_comm _ _ _
  · rintro _ ⟨z,hz,rfl⟩ n hn
    have hle : m ⟨z,hz⟩ ≤ n :=
      (Finset.le_sup (f := m) (Finset.mem_univ _)).trans hn
    have hzn : (↑x⁻¹ : O)^n * z ∈ T := further hy (hm ⟨z,hz⟩) hle
    refine ⟨(↑x⁻¹ : O)^a * ((↑x⁻¹ : O)^n * z),T.mul_mem (T.pow_mem hy a) hzn,?_⟩
    change ((d * x^a : Oˣ) : O) * _ = _
    rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc,← mul_assoc ((x : O)^a),
      mul_comm ((x : O)^a),inverse_pow_mul,one_mul,mul_left_comm]

end LaurentOverlap

section GeometricComparison

open IsLocalRing Module
open scoped WithZero Polynomial

variable {R O W k A B C V : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Algebra R O] [Module.IsTorsionFree R O] [IsLocalHom (algebraMap R O)]
    [UniformSpace O] [T2Space O] [IsUniformAddGroup O] [IsTopologicalRing O] [CompleteSpace O]
    [Field W] [Field k] [Algebra R k] [IsFractionRing R k] [Field A] [Algebra k A]
    [Field B] [Algebra A B] [FiniteDimensional A B] [Algebra k B] [IsScalarTower k A B]
    [Field C] [Algebra k C] [IsAlgClosed C]
    [Field V] [Algebra k V] [Algebra A V] [IsScalarTower k A V]

/- An arithmetic cover with regular reduction over the two polynomial
charts preserves Kummer classes of sufficiently large prime order.
The bound on the cover degree is needed only for descent by the norm. -/
set_option maxHeartbeats 1800000 in
theorem regular_comparison (δ : C →ₐ[k] V)
    (i : O →+* W) (hi : Function.Injective i) (β : B →+* W)
    (hc : ∀ r : R, i (algebraMap R O r) = β (algebraMap k B (algebraMap R k r)))
    (v : Valuation W ℤᵐ⁰) (hv : ∀ w : W, v w ≤ 1 → ∃ a, i a = w)
    (t : R) (hr : maximalIdeal R = Ideal.span {t})
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t}) (hadic : IsAdic (maximalIdeal O))
    (x : Oˣ) (hx : Transcendental R (x : O))
    (U T : Subalgebra R O) [Algebra U B] [Algebra T B]
    [Module R[X] U] [Module R[X] T]
    [IsScalarTower R R[X] U] [IsScalarTower R R[X] T]
    [Module.Finite R[X] U] [Module.Finite R[X] T]
    (hu : ∀ a : U, (((Polynomial.X : R[X]) • a : U) : O) = (x : O) * a)
    (hw : ∀ b : T, (((Polynomial.X : R[X]) • b : T) : O) = (↑x⁻¹ : O) * b)
    (hU : Regular t U i β) (hT : Regular t T i β)
    (htu : ∀ b ∈ T, ∃ n : ℕ, (x : O)^n * b ∈ U)
    (hut : ∀ b ∈ U, ∃ n : ℕ, (↑x⁻¹ : O)^n * b ∈ T)
    {l : ℕ} (hl : l.Prime) (hd : Nat.Coprime (Module.finrank A B) l) (hl' : IsUnit (l : R))
    (f : A) (hf : f ≠ 0) (hdiv : Divisible k l f)
    (F : O) (he : i F = β (algebraMap A B f)) (hF : residue O F = 1) :
    ∃ z : V, z ^ l = algebraMap A V f := by
  have hx' : (x : O) ∈ U := by
    have h := hu (1 : U)
    rw [Subalgebra.coe_one,mul_one] at h
    exact h ▸ (((Polynomial.X : R[X]) • (1 : U) : U)).property
  have hy' : (↑x⁻¹ : O) ∈ T := by
    have h := hw (1 : T)
    rw [Subalgebra.coe_one,mul_one] at h
    exact h ▸ (((Polynomial.X : R[X]) • (1 : T) : T)).property
  have hnf : algebraMap A B f ≠ 0 := (map_ne_zero_iff _ (algebraMap A B).injective).mpr hf
  obtain ⟨u,h₁,h₂⟩ := hU.fractions.units ht hi (hU.saturation ht)
    (fun _ : Fin 1 => algebraMap A B f) (fun _ => F) (fun _ => he)
  obtain ⟨m,hm⟩ := hut _ h₁
  obtain ⟨n,hn⟩ := hut _ (h₂ 0)
  let a := max m n
  let d := u⁻¹
  have hu₁ : (↑(d * x^a)⁻¹ : O) ∈ T := by
    unfold d
    rw [mul_inv_rev,← inv_pow,inv_inv,Units.val_mul,Units.val_pow_eq_pow_val]
    exact further hy' hm (le_max_left m n)
  have hu₂ : (↑(d * x^a)⁻¹ : O) * F ∈ T := by
    unfold d
    rw [mul_inv_rev,← inv_pow,inv_inv,Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc]
    exact further hy' hn (le_max_right m n)
  have ha := hU.horizontal hr ht hc hl.pos hl' _ hnf hdiv.pull F he u h₁ (h₂ 0)
  have hb := hT.horizontal hr ht hc hl.pos hl' _ hnf hdiv.pull F he _ hu₁ hu₂
  rw [inv_inv] at hb
  obtain ⟨b,hb'⟩ := hU.fractions.arith _ h₁
  have hd' : i (d : O) = β b⁻¹ := by
    rw [map_inv₀,← hb']
    exact (inv_eq_of_mul_eq_one_right (by
      rw [← map_mul]
      exact (congrArg i (Units.mul_inv u)).trans (map_one _))).symm
  have hlO : IsUnit (l : O) := by simpa only [map_natCast] using hl'.map (algebraMap R O)
  exact vertical_comparison δ i hi β hc v hv hl hd hlO f hf F he hF U T
    hU.fractions hT.fractions t hr ht hadic (hU.saturation ht) (hT.saturation ht)
    (chart_sections i hi x hx U T hu hw) d (d * x^a) ⟨b⁻¹,hd'⟩
    (overlap U x d hx') (overlap_saturated (hU.saturation ht) x d hx')
    (cover_overlap x d hx' a htu) (overlap_cokernel x d hx' hy' hu hut htu a) ha hb

end GeometricComparison

section DVRCompletion

open IsLocalRing

variable {D : Type} [CommRing D] [IsLocalRing D]

theorem unit_factor [IsHausdorff (maximalIdeal D) D] {p : D}
    (hp : maximalIdeal D = Ideal.span {p}) {x : D} (hx : x ≠ 0) :
    ∃ n : ℕ, Associated (p^n) x := by
  by_contra h
  have all (n : ℕ) : p^n ∣ x := by
    induction n with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      have hz' : z ∈ maximalIdeal D := by
        intro hu
        obtain ⟨u,hu⟩ := hu
        exact h ⟨n,u,by rw [hu,← hz]⟩
      rw [hp,Ideal.mem_span_singleton] at hz'
      obtain ⟨b,hb⟩ := hz'
      exact ⟨b,by rw [hz,hb,pow_succ,mul_assoc]⟩
  apply hx
  apply IsHausdorff.haus' (I := maximalIdeal D) x
  intro n
  simpa only [SModEq.zero,smul_eq_mul,Ideal.mul_top,hp,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] using all n

theorem domain_of_uniformizer [IsHausdorff (maximalIdeal D) D] {p : D}
    (hp : maximalIdeal D = Ideal.span {p}) (hn : ∀ n : ℕ, p ^ n ≠ 0) : IsDomain D := by
  haveI : NoZeroDivisors D := by
    constructor
    intro a b hab
    by_contra! h
    obtain ⟨n,u,rfl⟩ := unit_factor hp h.1
    obtain ⟨m,v,rfl⟩ := unit_factor hp h.2
    apply hn (n+m)
    rw [pow_add]
    have he : p^n * p^m * ((u * v : Dˣ) : D) = 0 := by
      rw [Units.val_mul,mul_mul_mul_comm,hab]
    apply (u*v).isUnit.mul_left_inj.mp
    rwa [zero_mul]
  exact NoZeroDivisors.to_isDomain _

theorem dvr_of_uniformizer [IsHausdorff (maximalIdeal D) D] [IsDomain D] {p : D}
    (hp : maximalIdeal D = Ideal.span {p}) (hn : p ≠ 0) : IsDiscreteValuationRing D := by
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨p,IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal p hn hp,
      fun {_} h => unit_factor hp h⟩

theorem henselian_of_complete [IsAdicComplete (maximalIdeal D) D] : HenselianLocalRing D := by
  refine { is_henselian := ?_ }
  intro f hf a ha hd
  exact HenselianRing.is_henselian f hf a ha (hd.map (Ideal.Quotient.mk _))

variable [IsDomain D] [IsDiscreteValuationRing D]

theorem completed_dvr {p : D} (hp : maximalIdeal D = Ideal.span {p}) :
    let O := AdicCompletion (maximalIdeal D) D
    Function.Injective (algebraMap D O) ∧
    maximalIdeal O = Ideal.span {algebraMap D O p} ∧
    ∃ _ : IsDomain O, IsDiscreteValuationRing O := by
  let O := AdicCompletion (maximalIdeal D) D
  have hi : Function.Injective (algebraMap D O) :=
    AdicCompletion.of_injective (maximalIdeal D) D
  have hm : maximalIdeal O = Ideal.span {algebraMap D O p} := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact (congrArg (Ideal.map (algebraMap D O)) hp).trans (by
      rw [Ideal.map_span,Set.image_singleton])
  have hn : algebraMap D O p ≠ 0 := (map_ne_zero_iff _ hi).mpr
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hp).ne_zero
  haveI : IsDomain O := domain_of_uniformizer hm fun n => by
    rw [← map_pow]
    exact (map_ne_zero_iff _ hi).mpr
      (pow_ne_zero _ ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hp).ne_zero)
  exact ⟨hi,hm,inferInstance,dvr_of_uniformizer hm hn⟩

end DVRCompletion

section CompletionMaps

open IsLocalRing IsDedekindDomain
open scoped WithZero

theorem vertical_integer (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field W] [Algebra O W] [IsFractionRing O W] :
    ∃ v : Valuation W ℤᵐ⁰, ∀ w : W, v w ≤ 1 → ∃ a : O, algebraMap O W a = w := by
  let P : HeightOneSpectrum O :=
    ⟨maximalIdeal O, inferInstance, IsDiscreteValuationRing.not_a_field O⟩
  refine ⟨P.valuation W,?_⟩
  intro w hw
  obtain ⟨n,d,hd⟩ := P.exists_primeCompl_mul_eq_of_integer w hw
  have hu : IsUnit d.val := Classical.byContradiction fun h => d.property h
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp hu
  exact ⟨n*s,by rw [map_mul,← hd,mul_assoc,← map_mul,hs,map_one,mul_one]⟩

variable {D O : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [CommRing O] [IsDomain O] [Algebra D O]

theorem completed_embedding (B W : Type)
    [Field B] [Algebra D B] [IsFractionRing D B]
    [Field W] [Algebra O W] [IsFractionRing O W] (hi : Function.Injective (algebraMap D O)) :
    ∃ β : B →+* W, ∀ u : D, algebraMap O W (algebraMap D O u) = β (algebraMap D B u) := by
  let j : D →+* W := (algebraMap O W).comp (algebraMap D O)
  have hj : Function.Injective j := (IsFractionRing.injective O W).comp hi
  exact ⟨IsFractionRing.lift hj,fun u => (IsFractionRing.lift_algebraMap hj u).symm⟩

end CompletionMaps

section ResidueTransport

open IsLocalRing
open scoped nonZeroDivisors Polynomial

private theorem dedekind_transfer {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    [IsDedekindDomain A] (e : A ≃+* B) : IsDedekindDomain B := by
  haveI : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  haveI : Ring.DimensionLEOne B := Ring.DimensionLEOne.of_ringEquiv e.symm
  haveI : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv e
  exact (isDedekindDomain_iff B (FractionRing B)).mpr
    ⟨inferInstance,inferInstance,inferInstance,
      fun {_} => (isIntegrallyClosed_iff (FractionRing B)).mp inferInstance⟩

private theorem fraction_subalgebra {K : Type} [Field K] (V : Subalgebra ℤ K)
    (h : ∀ z : K, ∃ a ∈ V, ∃ b ∈ V, b ≠ 0 ∧ z * b = a) : IsFractionRing V K := by
  apply (isLocalization_iff V⁰ K).mpr
  refine ⟨?_,?_,?_⟩
  · intro y
    exact isUnit_iff_ne_zero.mpr fun e => nonZeroDivisors.ne_zero y.property (Subtype.ext e)
  · intro z
    obtain ⟨a,ha,b,hb,hb',he⟩ := h z
    have hb0 : (⟨b,hb⟩ : V) ≠ 0 := fun e => hb' (congrArg Subtype.val e)
    exact ⟨(⟨a,ha⟩,⟨⟨b,hb⟩,mem_nonZeroDivisors_of_ne_zero hb0⟩),he⟩
  · intro a b hab
    exact ⟨1,by rw [show a = b from Subtype.ext hab]⟩

variable {R L O : Type} [CommRing R] [CommRing L] [Algebra R L]
    [CommRing O] [IsLocalRing O] [Algebra R O]

/-- The special fibre is transported by the actual embedding into the
vertical completion. Surjectivity is required only after taking fractions. -/
theorem special_transfer (j : L →ₐ[R] O) (hj : Function.Injective j) (t : R)
    [IsDedekindDomain (L ⧸ Ideal.span {algebraMap R L t})]
    (hker : ∀ b : L, residue O (j b) = 0 ↔ algebraMap R L t ∣ b)
    (hres : ∀ z : ResidueField O, ∃ a b : L, residue O (j b) ≠ 0 ∧
      z * residue O (j b) = residue O (j a)) :
    let U := j.range
    ∃ (T : Subalgebra ℤ (ResidueField O)) (_ : IsDedekindDomain T)
      (_ : IsFractionRing T (ResidueField O)) (f : U →+* T),
      Function.Surjective f ∧ (∀ x : U, (f x : ResidueField O) = residue O x) ∧
      RingHom.ker f = Ideal.span {algebraMap R U t} := by
  let U := j.range
  let e : L ≃ₐ[R] U := AlgEquiv.ofInjective j hj
  let u : L →+* ResidueField O := (residue O).comp j.toRingHom
  let T := u.toIntAlgHom.range
  have hk : RingHom.ker u = Ideal.span {algebraMap R L t} := by
    ext b
    rw [RingHom.mem_ker,Ideal.mem_span_singleton]
    exact hker b
  haveI : IsDedekindDomain (L ⧸ RingHom.ker u) := by rw [hk];infer_instance
  haveI : IsDedekindDomain T := dedekind_transfer (RingHom.quotientKerEquivRange u)
  haveI : IsFractionRing T (ResidueField O) := fraction_subalgebra T fun z => by
    obtain ⟨a,b,hb,he⟩ := hres z
    exact ⟨u a,⟨a,rfl⟩,u b,⟨b,rfl⟩,hb,he⟩
  let f : U →+* T := u.toIntAlgHom.rangeRestrict.toRingHom.comp e.symm.toRingHom
  have hf (b : U) : (f b : ResidueField O) = residue O b := by
    obtain ⟨a,rfl⟩ := e.surjective b
    change residue O (j (e.symm (e a))) = residue O (j a)
    rw [e.symm_apply_apply]
  refine ⟨T,inferInstance,inferInstance,f,
    u.toIntAlgHom.rangeRestrict_surjective.comp e.symm.surjective,hf,?_⟩
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,← e.commutes]
  constructor
  · intro hz
    have hz' : residue O (j a) = 0 := (hf (e a)).symm.trans (congrArg Subtype.val hz)
    exact map_dvd e ((hker a).mp hz')
  · intro hd
    have hd' := map_dvd e.symm hd
    rw [e.symm_apply_apply,e.symm_apply_apply] at hd'
    exact Subtype.ext ((hf (e a)).trans ((hker a).mpr hd'))

end ResidueTransport

section ChartTransport

open IsLocalRing
open scoped Polynomial

variable {R O L W B : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R O]
    [Field W] [Field B] [CommRing L] [IsDomain L] [Algebra R L]
    [Algebra R[X] L] [IsScalarTower R R[X] L] [Module.Finite R[X] L]
    [Algebra L B] [IsFractionRing L B]

/- Give the image in the vertical completion its polynomial module and
fraction field structures without choosing coordinates on the normalisation. -/
set_option maxHeartbeats 650000 in
theorem chart_transport (j : L →ₐ[R] O) (hj : Function.Injective j) (t : R)
    [IsDedekindDomain (Localization.Away (algebraMap R L t))]
    [IsDedekindDomain (L ⧸ Ideal.span {algebraMap R L t})]
    (hker : ∀ b : L, residue O (j b) = 0 ↔ algebraMap R L t ∣ b)
    (hres : ∀ z : ResidueField O, ∃ a b : L, residue O (j b) ≠ 0 ∧
      z * residue O (j b) = residue O (j a))
    (i : O →+* W) (β : B →+* W) (hi : ∀ a, i (j a) = β (algebraMap L B a)) :
    let U := j.range
    ∃ (_ : Algebra U B) (_ : Algebra R[X] U) (_ : IsScalarTower R R[X] U)
      (_ : Module.Finite R[X] U), Regular t U i β ∧
      ∀ u : U, (((Polynomial.X : R[X]) • u : U) : O) = j (algebraMap R[X] L Polynomial.X) * u := by
  let U := j.range
  let e : L ≃ₐ[R] U := AlgEquiv.ofInjective j hj
  letI : Algebra U B := ((algebraMap L B).comp e.symm.toRingHom).toAlgebra
  letI : Algebra R[X] U := (e.toRingHom.comp (algebraMap R[X] L)).toAlgebra
  haveI : IsScalarTower R R[X] U := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R U r = e (algebraMap R[X] L (algebraMap R R[X] r))
    rw [← IsScalarTower.algebraMap_apply, e.commutes]
  let g : L →ₐ[R[X]] U := { e.toRingHom with commutes' := fun _ => rfl }
  haveI : Module.Finite R[X] U := Module.Finite.of_surjective g.toLinearMap e.surjective
  haveI : IsFractionRing U B := IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv (fun _ => rfl)
  have hg : IsDedekindDomain (Localization.Away (algebraMap R U t)) := by
    let a := algebraMap R L t
    let b := algebraMap R U t
    let ε := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers a)
      (T := Submonoid.powers b) (Localization.Away a) (Localization.Away b) e.toRingEquiv
      (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers (e.commutes t))
    haveI : IsDomain (Localization.Away b) := ε.symm.injective.isDomain ε.symm.toRingHom
    exact dedekind_transfer ε
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨IsNoetherianRing.of_finite R[X] U,inferInstance,?_,hg,special_transfer j hj t hker hres⟩,?_⟩
  · intro u
    obtain ⟨a,rfl⟩ := e.surjective u
    change i (j a) = β (algebraMap L B (e.symm (e a)))
    rw [e.symm_apply_apply,hi]
  · intro u
    rw [Algebra.smul_def]
    rfl

end ChartTransport

section VerticalFrame

open IsLocalRing

variable {R O L M W B : Type} [CommRing R] [CommRing O] [IsLocalRing O] [Algebra R O]
    [Field W] [Field B] [CommRing L] [IsDomain L] [Algebra R L]
    [Algebra L B] [IsFractionRing L B]

structure VerticalFrame (t : R) (i : O →+* W) (β : B →+* W) (j : L →ₐ[R] O) : Prop where
  compatible : ∀ a, i (j a) = β (algebraMap L B a)
  kernel : ∀ a, residue O (j a) = 0 ↔ algebraMap R L t ∣ a
  fractions : ∀ z : ResidueField O, ∃ a b : L, residue O (j b) ≠ 0 ∧
    z * residue O (j b) = residue O (j a)

variable {t : R} {i : O →+* W} {β : B →+* W} {j : L →ₐ[R] O}

theorem VerticalFrame.injective (h : VerticalFrame t i β j) : Function.Injective j := by
  intro a b e
  exact IsFractionRing.injective L B (β.injective
    ((h.compatible a).symm.trans ((congrArg i e).trans (h.compatible b))))

variable [CommRing M] [IsDomain M] [Algebra R M] [Algebra M B] [IsFractionRing M B]

/- The opposite chart embeds into the same completed valuation ring.
Clearing powers of the base coordinate on the overlap gives surjectivity
on residue fractions. -/
set_option maxHeartbeats 750000 in
theorem VerticalFrame.opposite (h : VerticalFrame t i β j) (hi : Function.Injective i)
    (hc : ∀ r : R, algebraMap L B (algebraMap R L r) = algebraMap M B (algebraMap R M r))
    (x : L) (y : M) (hxy : algebraMap L B x * algebraMap M B y = 1)
    (u : Oˣ) (hu : j x = u)
    (hml : ∀ b : M, ∃ n : ℕ, ∃ a : L, algebraMap L B x ^ n * algebraMap M B b =
      algebraMap L B a)
    (hlm : ∀ a : L, ∃ n : ℕ, ∃ b : M, algebraMap M B y ^ n * algebraMap L B a =
      algebraMap M B b)
    [IsDomain (M ⧸ Ideal.span {algebraMap R M t})] :
    ∃ j' : M →ₐ[R] O, VerticalFrame t i β j' ∧ j' y = u⁻¹ ∧
      (∀ b : M, ∃ n : ℕ, (u : O)^n * j' b ∈ j.range) ∧
      (∀ a : L, ∃ n : ℕ, (↑u⁻¹ : O)^n * j a ∈ j'.range) := by
  have hix : i (u : O) = β (algebraMap L B x) := hu ▸ h.compatible x
  have hiy : i (↑u⁻¹ : O) = β (algebraMap M B y) := by
    apply (u.isUnit.map i).mul_right_inj.mp
    rw [← map_mul,Units.mul_inv,map_one,hix,← map_mul,hxy,map_one]
  have ex (b : M) : ∃ w : O, i w = β (algebraMap M B b) := by
    obtain ⟨n,a,ha⟩ := hml b
    refine ⟨(↑u⁻¹ : O)^n * j a,?_⟩
    rw [map_mul,map_pow,hiy,h.compatible,← ha,← map_pow,← map_mul,← mul_assoc,
      ← mul_pow,mul_comm _ (algebraMap L B x),hxy,one_pow,one_mul]
  choose f hf using ex
  let j' : M →ₐ[R] O := {
    toFun := f
    map_zero' := hi (by rw [hf,map_zero,map_zero,map_zero])
    map_one' := hi (by rw [hf,map_one,map_one,map_one])
    map_add' := fun a b => hi (by rw [hf,map_add,map_add,map_add,hf,hf])
    map_mul' := fun a b => hi (by rw [hf,map_mul,map_mul,map_mul,hf,hf])
    commutes' := fun r => hi (by rw [hf,← hc,← h.compatible,j.commutes]) }
  have hj' (a : M) : i (j' a) = β (algebraMap M B a) := hf a
  have hy : j' y = (↑u⁻¹ : O) := hi ((hj' y).trans hiy.symm)
  have intoL (b : M) : ∃ n : ℕ, (u : O)^n * j' b ∈ j.range := by
    obtain ⟨n,a,ha⟩ := hml b
    refine ⟨n,a,?_⟩
    change j a = (u : O)^n * j' b
    apply hi
    rw [h.compatible,← ha,map_mul,map_pow,map_mul,map_pow,hix,hj']
  have intoM (a : L) : ∃ n : ℕ, (↑u⁻¹ : O)^n * j a ∈ j'.range := by
    obtain ⟨n,b,hb⟩ := hlm a
    refine ⟨n,b,?_⟩
    change j' b = (↑u⁻¹ : O)^n * j a
    apply hi
    rw [hj',← hb,map_mul,map_pow,map_mul,map_pow,hiy,h.compatible]
  have more {a : L} {n : ℕ} (ha : (↑u⁻¹ : O)^n * j a ∈ j'.range)
      (m : ℕ) : (↑u⁻¹ : O)^(m+n) * j a ∈ j'.range := by
    rw [pow_add,mul_assoc]
    exact j'.range.mul_mem (j'.range.pow_mem ⟨y,hy⟩ m) ha
  have hπ : residue O (algebraMap R O t) = 0 := by
    rw [← j.commutes]
    exact (h.kernel _).mpr dvd_rfl
  refine ⟨j',⟨hj',?_,?_⟩,hy,intoL,intoM⟩
  · intro b
    constructor
    · intro hz
      obtain ⟨n,a,ha⟩ := intoL b
      change j a = (u : O)^n * j' b at ha
      obtain ⟨c,hc'⟩ := (h.kernel a).mp (by rw [ha,map_mul,hz,mul_zero])
      obtain ⟨m,hm⟩ := intoM c
      obtain ⟨d,hd⟩ := more hm n
      change j' d = (↑u⁻¹ : O)^(n+m) * j c at hd
      have he : y^m * b = algebraMap R M t * d := by
        apply IsFractionRing.injective M B
        apply β.injective
        rw [← hj',← hj']
        apply congrArg i
        rw [map_mul,map_pow,hy,map_mul,hd,j'.commutes]
        rw [hc',map_mul,j.commutes] at ha
        rw [mul_left_comm (algebraMap R O t),ha,add_comm n m,pow_add,mul_assoc,
          ← mul_assoc ((↑u⁻¹ : O)^n),← mul_pow,Units.inv_mul,one_pow,one_mul]
      let P : Ideal M := Ideal.span {algebraMap R M t}
      have hP : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).mp inferInstance
      have hu' : y ∉ P := by
        intro h'
        obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp h'
        apply ((u⁻¹).isUnit.map (residue O)).ne_zero
        rw [← hy,hz',map_mul,j'.commutes,map_mul,hπ,zero_mul]
      have hp : y^m*b ∈ P := Ideal.mem_span_singleton.mpr ⟨d,he⟩
      exact Ideal.mem_span_singleton.mp
        ((hP.mem_or_mem hp).resolve_left fun hy' => hu' (hP.mem_of_pow_mem _ hy'))
    · rintro ⟨a,rfl⟩
      rw [map_mul,j'.commutes,map_mul,hπ,zero_mul]
  · intro z
    obtain ⟨a,b,hb,he⟩ := h.fractions z
    obtain ⟨n,ha⟩ := intoM a
    obtain ⟨m,hb'⟩ := intoM b
    obtain ⟨c,hc'⟩ := more ha m
    obtain ⟨d,hd⟩ := more hb' n
    change j' c = (↑u⁻¹ : O)^(m+n) * j a at hc'
    change j' d = (↑u⁻¹ : O)^(n+m) * j b at hd
    refine ⟨c,d,?_,?_⟩
    · rw [hd,map_mul,map_pow]
      exact mul_ne_zero (pow_ne_zero _ (((u⁻¹).isUnit.map (residue O)).ne_zero)) hb
    · rw [hd,hc',add_comm n m,map_mul,map_mul,mul_left_comm z,he]

end VerticalFrame

section ChartLocalisation

open IsLocalRing
open scoped nonZeroDivisors

theorem at_prime_fraction {L : Type} [CommRing L] [IsDomain L]
    (P : Ideal L) [P.IsPrime] (B : Type) [Field B] [Algebra L B] [IsFractionRing L B] :
    let D := Localization.AtPrime P
    ∃ (_ : Algebra D B) (_ : IsScalarTower L D B), IsFractionRing D B := by
  let D := Localization.AtPrime P
  letI : Algebra D B := IsLocalization.localizationAlgebraOfSubmonoidLe D B
    P.primeCompl L⁰ P.primeCompl_le_nonZeroDivisors
  haveI : IsScalarTower L D B := IsLocalization.localization_isScalarTower_of_submonoid_le
    D B P.primeCompl L⁰ P.primeCompl_le_nonZeroDivisors
  exact ⟨inferInstance,inferInstance,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl D B⟩

theorem chart_local {L : Type} [CommRing L] [IsDomain L] [IsNoetherianRing L]
    (P : Ideal L) [P.IsPrime] (p : L) (hP : P = Ideal.span {p}) (hp : p ≠ 0) :
    let D := Localization.AtPrime P
    maximalIdeal D = Ideal.span {algebraMap L D p} ∧ IsDiscreteValuationRing D := by
  let D := Localization.AtPrime P
  have hm : maximalIdeal D = Ideal.span {algebraMap L D p} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
    exact (congrArg (Ideal.map (algebraMap L D)) hP).trans (by
      rw [Ideal.map_span,Set.image_singleton])
  have hpr : (maximalIdeal D).IsPrincipal := ⟨_,hm⟩
  haveI : IsPrincipalIdealRing D :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain D).out 0 4).mpr hpr
  refine ⟨hm,{ not_a_field' := ?_ }⟩
  rw [hm]
  intro hzero
  apply hp
  apply IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  rw [map_zero]
  exact Ideal.span_singleton_eq_bot.mp hzero

end ChartLocalisation

section FirstChart

open IsLocalRing

variable {R L D O W B : Type} [CommRing R] [CommRing L] [IsDomain L] [Algebra R L]
    [CommRing D] [IsLocalRing D] [Algebra L D]
    [CommRing O] [IsLocalRing O] [Algebra R O] [Field W] [Field B] [Algebra L B]

theorem VerticalFrame.of_localisation
    (P : Ideal L) [P.IsPrime] [IsLocalization.AtPrime D P] (t : R)
    (hP : P = Ideal.span {algebraMap R L t})
    (j : L →ₐ[R] O) (χ : D →+* O) [IsLocalHom χ]
    (hj : ∀ a : L, j a = χ (algebraMap L D a))
    (hr : Function.Surjective (ResidueField.map χ))
    (i : O →+* W) (β : B →+* W) (hc : ∀ a, i (j a) = β (algebraMap L B a)) :
    VerticalFrame t i β j := by
  have key (a : L) : residue O (j a) = 0 ↔ a ∈ P := by
    rw [hj,residue_eq_zero_iff,← Ideal.mem_comap,IsLocalRing.maximalIdeal_comap]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff D P a
  refine ⟨hc,fun a => ?_,?_⟩
  · exact (key a).trans (by rw [hP,Ideal.mem_span_singleton])
  · intro z
    obtain ⟨w,rfl⟩ := hr z
    obtain ⟨x,rfl⟩ := residue_surjective w
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj P.primeCompl x
    change x * algebraMap L D b.val = algebraMap L D a at he
    refine ⟨a,b.val,(key b.val).not.mpr b.property,?_⟩
    rw [ResidueField.map_residue,hj,hj,← map_mul,← map_mul,he]

theorem VerticalFrame.lift_unit [IsFractionRing L B] {t : R}
    {i : O →+* W} {β : B →+* W} {j : L →ₐ[R] O} (hi : Function.Injective i)
    (h : VerticalFrame t i β j) {b d : L} (hb : ¬ (algebraMap R L t ∣ b))
    {s : B} (he : algebraMap L B b * (s - 1) =
      algebraMap L B (algebraMap R L t * d)) :
    ∃ F : O, i F = β s ∧ residue O F = 1 := by
  have hu : IsUnit (j b) := (residue_ne_zero_iff_isUnit _).mp ((h.kernel b).not.mpr hb)
  obtain ⟨u,hu'⟩ := hu.exists_right_inv
  refine ⟨1 + u * j (algebraMap R L t * d),?_,?_⟩
  · rw [map_add,map_one,map_mul,h.compatible,← he,map_mul,← h.compatible,← mul_assoc,
      ← map_mul,mul_comm u,hu',map_one,one_mul,map_sub,map_one,add_comm,sub_add_cancel]
  · have hz := (h.kernel _).mpr (dvd_mul_right (algebraMap R L t) d)
    rw [map_add,map_one,map_mul,hz,mul_zero,add_zero]

end FirstChart

section GenericFibre

open IsLocalRing
open scoped Polynomial nonZeroDivisors

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing L] [IsDomain L] [Algebra R L] [Algebra R[X] L] [IsScalarTower R R[X] L]
    [Module.Finite R[X] L] [IsIntegrallyClosed L]

/- The polynomial base after inverting the uniformiser has dimension one.
Integrality of the chart survives this base change. -/
set_option maxHeartbeats 800000 in
theorem generic_dedekind (t : R) (ht : maximalIdeal R = Ideal.span {t})
    (hi : Function.Injective (algebraMap R[X] L)) :
    IsDedekindDomain (Localization.Away (algebraMap R L t)) := by
  let k := FractionRing R
  letI : Algebra R[X] k[X] := Polynomial.algebra R k
  let M : Submonoid R[X] := R⁰.map Polynomial.C
  haveI : IsLocalization M k[X] := Polynomial.isLocalization R⁰ k
  let D := Localization.Away (algebraMap R L t)
  have ht0 := ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ht).ne_zero
  have hn : algebraMap R L t ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R R[X] L]
    exact (map_ne_zero_iff _ hi).mpr (Polynomial.C_ne_zero.mpr ht0)
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hn
  haveI : IsDomain D := IsLocalization.isDomain_of_le_nonZeroDivisors D hle
  haveI : IsNoetherianRing L := IsNoetherianRing.of_finite R[X] L
  haveI : IsIntegrallyClosed D := isIntegrallyClosed_of_isLocalization D _ hle
  letI algD : Algebra R[X] D := ((algebraMap L D).comp (algebraMap R[X] L)).toAlgebra
  letI : SMul R[X] D := algD.toSMul
  haveI : IsScalarTower R[X] L D := IsScalarTower.of_algebraMap_eq' rfl
  have hu : ∀ a : M, IsUnit (algebraMap R[X] D a) := by
    rintro ⟨_,r,hr,rfl⟩
    change IsUnit (algebraMap L D (algebraMap R[X] L (Polynomial.C r)))
    rw [Polynomial.C_eq_algebraMap,← IsScalarTower.algebraMap_apply R R[X] L]
    exact constant_unit ht r (nonZeroDivisors.ne_zero hr)
  letI : Algebra k[X] D := (IsLocalization.lift (S := k[X]) hu).toAlgebra
  haveI : IsScalarTower R[X] k[X] D :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
  have ht' : IsUnit (algebraMap R[X] k[X] (Polynomial.C t)) :=
    IsLocalization.map_units k[X] (⟨Polynomial.C t,t,mem_nonZeroDivisors_of_ne_zero ht0,rfl⟩ : M)
  have hmap : algebraMap k[X] D (algebraMap R[X] k[X] (Polynomial.C t)) =
      algebraMap L D (algebraMap R L t) := by
    rw [← IsScalarTower.algebraMap_apply R[X] k[X] D]
    exact congrArg (algebraMap L D) (IsScalarTower.algebraMap_apply R R[X] L t).symm
  haveI : Algebra.IsIntegral k[X] D := by
    constructor
    intro z
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (algebraMap R L t) z
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv'.mp (ht'.pow n)
    have hv := congrArg (algebraMap k[X] D) hr
    rw [map_mul,map_pow,hmap,map_one] at hv
    apply IsIntegral.of_mul_unit hv
    rw [ha]
    exact ((Algebra.IsIntegral.isIntegral (R := R[X]) a).algebraMap (B := D)).tower_top
  haveI : Ring.DimensionLEOne D := Ring.DimensionLEOne.of_isIntegral k[X] D
  exact (isDedekindDomain_iff D (FractionRing D)).mpr
    ⟨inferInstance,inferInstance,inferInstance,
      fun {_} => (isIntegrallyClosed_iff (FractionRing D)).mp inferInstance⟩

end GenericFibre

section Coordinates

open IsLocalRing
open scoped Polynomial

variable {R L O : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing L] [IsDomain L] [Algebra R L] [Algebra R[X] L] [IsScalarTower R R[X] L]
    [CommRing O] [Algebra R O]

theorem coordinate_free (j : L →ₐ[R] O) (hj : Function.Injective j)
    (hi : Function.Injective (algebraMap R[X] L)) :
    Transcendental R (j (algebraMap R[X] L Polynomial.X)) := by
  rw [transcendental_iff_injective]
  have he : Polynomial.aeval (R := R) (j (algebraMap R[X] L Polynomial.X)) =
      j.comp (IsScalarTower.toAlgHom R R[X] L) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    rfl
  rw [he]
  exact hj.comp hi

/-- A prime above the generic point of the special affine line rules
out divisibility of its parameter by the uniformiser in the chart. -/
theorem coordinate_unit [Module.Finite R[X] L] (t : R) (ht : maximalIdeal R = Ideal.span {t})
    (hi : Function.Injective (algebraMap R[X] L)) :
    ¬ (algebraMap R L t ∣ algebraMap R[X] L Polynomial.X) := by
  let f := Polynomial.mapRingHom (residue R)
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have hs : RingHom.ker (algebraMap R[X] L) ≤ RingHom.ker f := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  obtain ⟨Q,_,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ hs
  have ht0 : residue R t = 0 :=
    (residue_eq_zero_iff _).mpr (by rw [ht];exact Ideal.mem_span_singleton_self _)
  have hm : algebraMap R L t ∈ Q := by
    rw [IsScalarTower.algebraMap_apply R R[X] L,← Ideal.mem_comap,hq,RingHom.mem_ker]
    change Polynomial.map (residue R) (Polynomial.C t) = 0
    rw [Polynomial.map_C,ht0,Polynomial.C_0]
  intro hd
  obtain ⟨b,hb⟩ := hd
  have hx : Polynomial.X ∈ RingHom.ker f := by
    rw [← hq,Ideal.mem_comap,hb]
    exact Q.mul_mem_right b hm
  rw [RingHom.mem_ker] at hx
  exact Polynomial.X_ne_zero (by simpa only [f,Polynomial.coe_mapRingHom,Polynomial.map_X] using hx)

theorem local_of_uniformiser [IsLocalRing O] (t : R) (ht : maximalIdeal R = Ideal.span {t})
    (hs : maximalIdeal O = Ideal.span {algebraMap R O t}) : IsLocalHom (algebraMap R O) := by
  apply ((IsLocalRing.local_hom_TFAE _).out 0 2).mpr
  rw [ht,hs,Ideal.map_span,Set.image_singleton] <;> exact le_rfl

end Coordinates

/-!
# The two normal affine charts agree after inverting the parameter

A monic equation on the first chart has coefficients in R[T].
Expressing T as the inverse parameter on the second chart clears
all coefficients at once. The new leading coefficient times the
element is integral on the second chart and hence belongs to it.
-/

noncomputable section
namespace NormalChart

open Polynomial
open scoped Polynomial.Bivariate

variable {R L L' B : Type} [CommRing R] [CommRing L] [CommRing L'] [CommRing B]

theorem clear_parameter (f : R[X] →+* B) (g : L' →+* B) (x : L')
    (hc : ∀ c : R, ∃ c' : L', g c' = f (C c)) (hx : f X * g x = 1) (p : R[X]) :
    ∃ n : ℕ, ∃ y : L', g y = g x ^ n * f p := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    obtain ⟨d,hd⟩ := hc c
    refine ⟨n,d,?_⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,hd,
      mul_comm (g x ^ n),mul_assoc,← mul_pow,hx,one_pow,mul_one]
  | add p q hp hq =>
    obtain ⟨s,y,hy⟩ := hp
    obtain ⟨t,z,hz⟩ := hq
    refine ⟨s+t, x^t * y + x^s * z, ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hy,hz,map_add,pow_add]
    ring

theorem clear_equation (f : R[X] →+* B) (g : L' →+* B) (x : L')
    (hc : ∀ c : R, ∃ c' : L', g c' = f (C c)) (hx : f X * g x = 1) (p : R[X][Y]) :
    ∃ n : ℕ, ∃ q : L'[X], q.map g = C (g x ^ n) * p.map f := by
  classical
  choose a b hb using fun i => clear_parameter f g x hc hx (p.coeff i)
  let n := p.support.sup a
  refine ⟨n, (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr ?_)⟩
  intro i
  rw [coeff_C_mul,coeff_map]
  by_cases hi : i ∈ p.support
  · have h : a i ≤ n := Finset.le_sup hi
    refine ⟨x^(n - a i) * b i, ?_⟩
    rw [map_mul,map_pow,hb,← mul_assoc,← pow_add,Nat.sub_add_cancel h]
  rw [Polynomial.notMem_support_iff.mp hi,map_zero,mul_zero]
  exact ⟨0,map_zero _⟩

variable [Algebra R[X] L] [Algebra R[X] L'] [Algebra L B] [Algebra L' B]

theorem overlap [Algebra.IsIntegral R[X] L]
    [IsDomain L'] [IsDomain B] [IsFractionRing L' B] [IsIntegrallyClosed L']
    (hc : ∀ c : R, algebraMap L B (algebraMap R[X] L (C c)) =
      algebraMap L' B (algebraMap R[X] L' (C c)))
    (hx : algebraMap L B (algebraMap R[X] L X) *
      algebraMap L' B (algebraMap R[X] L' X) = 1) (z : L) :
    ∃ n : ℕ, ∃ w : L', algebraMap L' B (algebraMap R[X] L' X) ^ n *
      algebraMap L B z = algebraMap L' B w := by
  let f := (algebraMap L B).comp (algebraMap R[X] L)
  let g := algebraMap L' B
  let x := algebraMap R[X] L' X
  obtain ⟨p,hp,he⟩ := Algebra.IsIntegral.isIntegral (R := R[X]) z
  obtain ⟨n,q,hq⟩ := clear_equation f g x
    (fun c => ⟨algebraMap R[X] L' (C c),(hc c).symm⟩) hx p
  have hz : (p.map f).eval (algebraMap L B z) = 0 := by
    rw [eval_map]
    change p.eval₂ ((algebraMap L B).comp (algebraMap R[X] L)) (algebraMap L B z) = _
    rw [← hom_eval₂,he,map_zero]
  have hz' : aeval (algebraMap L B z) q = 0 := by
    rw [aeval_def,← eval_map]
    change (q.map g).eval (algebraMap L B z) = _
    rw [hq,eval_mul,hz,mul_zero]
  have hin := isIntegral_leadingCoeff_smul q (algebraMap L B z) hz'
  rw [Algebra.smul_def] at hin
  have hm : g q.leadingCoeff = g x ^ n := by
    rw [← leadingCoeff_map_of_injective (IsFractionRing.injective L' B),hq,
      (hp.map f).leadingCoeff_C_mul]
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hin
  exact ⟨n,w,by rw [hw,show algebraMap L' B q.leadingCoeff = _ from hm]⟩

end NormalChart
end

section FrameComparison

open IsLocalRing Module
open scoped WithZero Polynomial

variable {R O W k A B C V : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Algebra R O] [Module.IsTorsionFree R O] [IsLocalHom (algebraMap R O)]
    [UniformSpace O] [T2Space O] [IsUniformAddGroup O] [IsTopologicalRing O] [CompleteSpace O]
    [Field W] [Field k] [Algebra R k] [IsFractionRing R k] [Field A] [Algebra k A]
    [Field B] [Algebra A B] [FiniteDimensional A B] [Algebra k B] [IsScalarTower k A B]
    [Field C] [Algebra k C] [IsAlgClosed C]
    [Field V] [Algebra k V] [Algebra A V] [IsScalarTower k A V]

variable {L M : Type} [CommRing L] [IsDomain L] [IsIntegrallyClosed L]
    [CommRing M] [IsDomain M] [IsIntegrallyClosed M]
    [Algebra R L] [Algebra R[X] L] [IsScalarTower R R[X] L] [Module.Finite R[X] L]
    [Algebra R M] [Algebra R[X] M] [IsScalarTower R R[X] M] [Module.Finite R[X] M]
    [Algebra L B] [IsFractionRing L B] [Algebra M B] [IsFractionRing M B]

set_option maxHeartbeats 1600000 in
theorem framed_comparison (δ : C →ₐ[k] V)
    (t : R) (hr : maximalIdeal R = Ideal.span {t})
    [IsDedekindDomain (L ⧸ Ideal.span {algebraMap R L t})]
    [IsDedekindDomain (M ⧸ Ideal.span {algebraMap R M t})]
    (hin : Function.Injective (algebraMap R[X] L)) (hin' : Function.Injective (algebraMap R[X] M))
    (hc : ∀ r : R, algebraMap L B (algebraMap R L r) = algebraMap k B (algebraMap R k r))
    (hc' : ∀ r : R, algebraMap M B (algebraMap R M r) = algebraMap k B (algebraMap R k r))
    (hxy : algebraMap L B (algebraMap R[X] L Polynomial.X) *
      algebraMap M B (algebraMap R[X] M Polynomial.X) = 1)
    {l : ℕ} (hl : l.Prime) (hd : Nat.Coprime (Module.finrank A B) l) (hl' : IsUnit (l : R))
    (f : A) (hf : f ≠ 0) (hdiv : Divisible k l f)
    (b d : L) (hb : ¬ (algebraMap R L t ∣ b))
    (he : algebraMap L B b * (algebraMap A B f - 1) =
      algebraMap L B (algebraMap R L t * d))
    (i : O →+* W) (hi : Function.Injective i) (β : B →+* W)
    (j : L →ₐ[R] O) (h : VerticalFrame t i β j)
    (ht : maximalIdeal O = Ideal.span {algebraMap R O t}) (hadic : IsAdic (maximalIdeal O))
    (v : Valuation W ℤᵐ⁰) (hv : ∀ w : W, v w ≤ 1 → ∃ a, i a = w) :
    ∃ z : V, z ^ l = algebraMap A V f := by
  have comp (r : R) : algebraMap L B (algebraMap R L r) = algebraMap M B (algebraMap R M r) :=
    (hc r).trans (hc' r).symm
  have cp (r : R) : algebraMap L B (algebraMap R[X] L (Polynomial.C r)) =
      algebraMap M B (algebraMap R[X] M (Polynomial.C r)) := by
    rw [Polynomial.C_eq_algebraMap,← IsScalarTower.algebraMap_apply R R[X] L,
      ← IsScalarTower.algebraMap_apply R R[X] M]
    exact comp r
  have compat (r : R) : i (algebraMap R O r) = β (algebraMap k B (algebraMap R k r)) := by
    rw [← j.commutes,h.compatible,hc]
  let x := algebraMap R[X] L Polynomial.X
  let y := algebraMap R[X] M Polynomial.X
  have hu : IsUnit (j x) := (residue_ne_zero_iff_isUnit _).mp
    ((h.kernel _).not.mpr (coordinate_unit t hr hin))
  obtain ⟨u,hu⟩ := hu
  have htrans : Transcendental R (u : O) := by
    rw [hu]
    exact coordinate_free j h.injective hin
  obtain ⟨j',h',hy,ml,lm⟩ := h.opposite hi comp x y hxy u hu.symm
    (NormalChart.overlap (fun r => (cp r).symm) ((mul_comm _ _).trans hxy))
    (NormalChart.overlap cp hxy)
  haveI := generic_dedekind t hr hin
  haveI := generic_dedekind t hr hin'
  obtain ⟨uB,uP,ut,uf,gu,ux⟩ :=
    chart_transport j h.injective t h.kernel h.fractions i β h.compatible
  obtain ⟨vB,vP,vt,vf,gv,vy⟩ :=
    chart_transport j' h'.injective t h'.kernel h'.fractions i β h'.compatible
  obtain ⟨F,hF,hres⟩ := h.lift_unit hi hb he
  refine regular_comparison δ i hi β compat v hv t hr ht hadic u htrans j.range j'.range
    ?_ ?_ gu gv ?_ ?_ hl hd hl' f hf hdiv F hF hres
  · intro a
    rw [ux,hu]
  · intro b'
    rw [vy]
    exact congrArg (fun z : O => z * b'.val) hy
  · rintro _ ⟨a,rfl⟩
    exact ml a
  · rintro _ ⟨a,rfl⟩
    exact lm a

end FrameComparison

section CompleteVertical

open IsLocalRing Module
open scoped WithZero Polynomial

variable {R k A B C V : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [Field k] [Algebra R k] [IsFractionRing R k] [Field A] [Algebra k A]
    [Field B] [Algebra A B] [FiniteDimensional A B] [Algebra k B] [IsScalarTower k A B]
    [Field C] [Algebra k C] [IsAlgClosed C]
    [Field V] [Algebra k V] [Algebra A V] [IsScalarTower k A V]

variable {L M : Type} [CommRing L] [IsDomain L] [IsIntegrallyClosed L]
    [CommRing M] [IsDomain M] [IsIntegrallyClosed M]
    [Algebra R L] [Algebra R[X] L] [IsScalarTower R R[X] L] [Module.Finite R[X] L]
    [Algebra R M] [Algebra R[X] M] [IsScalarTower R R[X] M] [Module.Finite R[X] M]
    [Algebra L B] [IsFractionRing L B] [Algebra M B] [IsFractionRing M B]

set_option maxHeartbeats 1900000 in
theorem complete_comparison (δ : C →ₐ[k] V)
    (t : R) (hr : maximalIdeal R = Ideal.span {t})
    [IsDedekindDomain (L ⧸ Ideal.span {algebraMap R L t})]
    [IsDedekindDomain (M ⧸ Ideal.span {algebraMap R M t})]
    (hin : Function.Injective (algebraMap R[X] L)) (hin' : Function.Injective (algebraMap R[X] M))
    (hc : ∀ r : R, algebraMap L B (algebraMap R L r) = algebraMap k B (algebraMap R k r))
    (hc' : ∀ r : R, algebraMap M B (algebraMap R M r) = algebraMap k B (algebraMap R k r))
    (hxy : algebraMap L B (algebraMap R[X] L Polynomial.X) *
      algebraMap M B (algebraMap R[X] M Polynomial.X) = 1)
    {l : ℕ} (hl : l.Prime) (hd : Nat.Coprime (Module.finrank A B) l) (hl' : IsUnit (l : R))
    (f : A) (hf : f ≠ 0) (hdiv : Divisible k l f)
    (b d : L) (hb : ¬ (algebraMap R L t ∣ b))
    (he : algebraMap L B b * (algebraMap A B f - 1) =
      algebraMap L B (algebraMap R L t * d))
    (P : Ideal L) [P.IsPrime] (hP : P = Ideal.span {algebraMap R L t})
    (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra L D]
    [IsLocalization.AtPrime D P] [Algebra D B] [IsScalarTower L D B] [IsFractionRing D B]
    (hp : maximalIdeal D = Ideal.span {algebraMap L D (algebraMap R L t)}) :
    ∃ z : V, z ^ l = algebraMap A V f := by
  let O := AdicCompletion (maximalIdeal D) D
  obtain ⟨hdinj,hm,hdo,hDVR⟩ := completed_dvr hp
  let W := FractionRing O
  let i := algebraMap O W
  let χ := algebraMap D O
  let q := χ.comp (algebraMap L D)
  letI : Algebra R O := (q.comp (algebraMap R L)).toAlgebra
  let j : L →ₐ[R] O := {q with commutes' := fun _ => rfl}
  have ht : maximalIdeal O = Ideal.span {algebraMap R O t} := hm
  have hi : Function.Injective i := IsFractionRing.injective O W
  obtain ⟨β,hβ⟩ := completed_embedding B W (O := O) (D := D) hdinj
  have comp (a : L) : i (j a) = β (algebraMap L B a) := by
    rw [IsScalarTower.algebraMap_apply L D B]
    exact hβ _
  have h := VerticalFrame.of_localisation P t hP j χ (fun _ => rfl)
    (AdicCompletion.residueField_map_bijective D).surjective i β comp
  haveI : Module.IsTorsionFree R O := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro a b' e
    apply IsFractionRing.injective R k
    apply (algebraMap k B).injective
    rw [← hc,← hc]
    exact β.injective ((comp (algebraMap R L a)).symm.trans
      ((congrArg i e).trans (comp (algebraMap R L b'))))
  haveI : IsLocalHom (algebraMap R O) := local_of_uniformiser t hr ht
  letI : WithIdeal O := ⟨maximalIdeal O⟩
  have had : IsAdic (maximalIdeal O) := rfl
  obtain ⟨hcomp,hsep⟩ := had.isAdicComplete_iff.mp inferInstance
  haveI : HenselianLocalRing O := henselian_of_complete
  obtain ⟨v,hv⟩ := vertical_integer O W
  exact framed_comparison δ t hr hin hin' hc hc' hxy hl hd hl' f hf hdiv b d hb he
    i hi β j h ht had v hv

end CompleteVertical

section RegularModels

open IsLocalRing Module
open scoped WithZero Polynomial

variable {R k A B C V : Type}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    [Field k] [Algebra R k] [IsFractionRing R k] [Field A] [Algebra k A]
    [Field B] [Algebra A B] [FiniteDimensional A B] [Algebra k B] [IsScalarTower k A B]
    [Field C] [Algebra k C] [IsAlgClosed C]
    [Field V] [Algebra k V] [Algebra A V] [IsScalarTower k A V]

variable {L M : Type} [CommRing L] [IsDomain L] [IsIntegrallyClosed L]
    [CommRing M] [IsDomain M] [IsIntegrallyClosed M]
    [Algebra R L] [Algebra R[X] L] [IsScalarTower R R[X] L] [Module.Finite R[X] L]
    [Algebra R M] [Algebra R[X] M] [IsScalarTower R R[X] M] [Module.Finite R[X] M]
    [Algebra L B] [IsFractionRing L B] [Algebra M B] [IsFractionRing M B]

set_option maxHeartbeats 1300000 in
theorem normal_comparison (δ : C →ₐ[k] V)
    (t : R) (hr : maximalIdeal R = Ideal.span {t})
    [IsDedekindDomain (L ⧸ Ideal.span {algebraMap R L t})]
    [IsDedekindDomain (M ⧸ Ideal.span {algebraMap R M t})]
    (hin : Function.Injective (algebraMap R[X] L)) (hin' : Function.Injective (algebraMap R[X] M))
    (hc : ∀ r : R, algebraMap L B (algebraMap R L r) = algebraMap k B (algebraMap R k r))
    (hc' : ∀ r : R, algebraMap M B (algebraMap R M r) = algebraMap k B (algebraMap R k r))
    (hxy : algebraMap L B (algebraMap R[X] L Polynomial.X) *
      algebraMap M B (algebraMap R[X] M Polynomial.X) = 1)
    {l : ℕ} (hl : l.Prime) (hd : Nat.Coprime (Module.finrank A B) l) (hl' : IsUnit (l : R))
    (f : A) (hf : f ≠ 0) (hdiv : Divisible k l f)
    (c : k) (hc₀ : c ≠ 0) (b d : L) (hb : ¬ (algebraMap R L t ∣ b))
    (he : algebraMap L B b * (algebraMap k B c * algebraMap A B f - 1) =
      algebraMap L B (algebraMap R L t * d)) :
    ∃ z : V, z ^ l = algebraMap A V f := by
  haveI : IsNoetherianRing L := IsNoetherianRing.of_finite R[X] L
  let π := algebraMap R L t
  let P : Ideal L := Ideal.span {π}
  haveI : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).mp inferInstance
  have hp : π ≠ 0 := by
    change algebraMap R L t ≠ 0
    rw [IsScalarTower.algebraMap_apply R R[X] L]
    exact (map_ne_zero_iff _ hin).mpr (Polynomial.C_ne_zero.mpr
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hr).ne_zero)
  obtain ⟨hD,hDVR⟩ := chart_local P π rfl hp
  obtain ⟨alg,tower,frac⟩ := at_prime_fraction P B
  let g := algebraMap k A c * f
  have hg : g ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ (algebraMap k A).injective).mpr hc₀) hf
  have he' : algebraMap L B b * (algebraMap A B g - 1) =
      algebraMap L B (π * d) := by
    unfold g
    rw [map_mul,← IsScalarTower.algebraMap_apply]
    exact he
  obtain ⟨w,hw⟩ := complete_comparison δ t hr hin hin' hc hc' hxy hl hd hl'
    g hg (hdiv.scale c hc₀) b d hb he' P rfl (Localization.AtPrime P) hD
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k C c) hl.pos
  have hu' : δ u ^ l = algebraMap k V c := by
    rw [← map_pow,hu,δ.commutes]
  have hcn : algebraMap k V c ≠ 0 := (map_ne_zero_iff _ (algebraMap k V).injective).mpr hc₀
  refine ⟨w / δ u,?_⟩
  rw [div_pow,hw,hu']
  unfold g
  rw [map_mul,← IsScalarTower.algebraMap_apply,mul_div_cancel_left₀ _ hcn]

end RegularModels

end KummerGood

namespace KummerTower

theorem prime_to {l d : ℕ} (hl : l.Prime) (h : 3 < l) (hd : d ∣ 144) : d.Coprime l := by
  apply Nat.Coprime.symm
  apply hl.coprime_iff_not_dvd.mpr
  intro hld
  have he := hld.trans hd
  rw [show (144 : ℕ) = 2^4 * 3^2 by decide] at he
  rcases hl.dvd_mul.mp he with h₂ | h₃
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < l)
      (hl.dvd_of_dvd_pow h₂)
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) h (hl.dvd_of_dvd_pow h₃)

end KummerTower

section NumberFieldComparison

open NumberField IsLocalRing
open scoped Polynomial

theorem KummerGood.constant_extension
    {K A B : Type} [Field K] [NumberField K] [Field A] [Algebra K A]
    [Field B] [Algebra A B] [Algebra K B] [IsScalarTower K A B]
    (P : Ideal (𝓞 K)) [P.IsPrime]
    {R : Type} [CommRing R] [Algebra (𝓞 K) R] [IsLocalization.AtPrime R P]
    [Algebra R K] [IsScalarTower (𝓞 K) R K]
    {L : Type} [CommRing L] [Algebra R L] [Algebra L B]
    (h : ∀ x : 𝓞 K, algebraMap L B (algebraMap R L (algebraMap (𝓞 K) R x)) =
      algebraMap A B (algebraMap K A (x : K))) :
    ∀ r : R, algebraMap L B (algebraMap R L r) = algebraMap K B (algebraMap R K r) := by
  have he : (algebraMap L B).comp (algebraMap R L) =
      (algebraMap K B).comp (algebraMap R K) := by
    apply IsLocalization.ringHom_ext P.primeCompl
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply]
    rw [h,← IsScalarTower.algebraMap_apply (𝓞 K) R K,← IsScalarTower.algebraMap_apply K A B] <;> rfl
  exact RingHom.congr_fun he

open KummerGood

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro K _ _ P hP hp l hl h3 hmod A _ _ f hf hdiv R B _ _ _ t ht hd i good
  intro L M _ _ _ _ _ _ hL hM hxy c b d hc hb he V _ _ _ _ C hC
  obtain ⟨domL,closedL,fracL,finiteL,injL,redL,cL⟩ := hL
  obtain ⟨domM,closedM,fracM,finiteM,injM,redM,cM⟩ := hM
  haveI : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hp _
  haveI : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hp
  haveI : Finite (ResidueField R) := inferInstanceAs (Finite P.ResidueField)
  obtain ⟨rk,tow,frac⟩ := at_prime_fraction P K
  letI : Algebra K B := i.toAlgebra
  haveI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra R L := ((algebraMap R[X] L).comp Polynomial.C).toAlgebra
  letI : Algebra R M := ((algebraMap R[X] M).comp Polynomial.C).toAlgebra
  haveI : IsScalarTower R R[X] L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsDedekindDomain (L ⧸ Ideal.span {algebraMap R L t}) := redL
  haveI : IsDedekindDomain (M ⧸ Ideal.span {algebraMap R M t}) := redM
  have hu : IsUnit (l : R) := by
    have hn : (l : 𝓞 K) ∈ P.primeCompl := by
      intro h
      exact hmod (by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr h :
        Ideal.Quotient.mk P (l : 𝓞 K) = 0))
    simpa only [map_natCast] using
      (IsLocalization.AtPrime.isUnit_to_map_iff R P (l : 𝓞 K)).mpr hn
  have cL' := constant_extension (K := K) (A := A) (R := R) (L := L) (B := B) P cL
  have cM' := constant_extension (K := K) (A := A) (R := R) (L := M) (B := B) P cM
  exact normal_comparison C.val t ht injL injM cL' cM' hxy hl.out
    (KummerTower.prime_to hl.out h3 hd) hu f hf hdiv c hc b d hb he

end NumberFieldComparison
