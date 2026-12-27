import OMAStatements.S_mo_263319

/-!
# Schematic closure of a generic maximal torus

Credit: @PythonProgrammer77. The trace-form idea also occurs in project notes
by @magician-blue. Earlier notes of @alinamuliak suggest attacking the
special fibre at the identity. The proof here uses a polynomial contraction
and the Krull intersection theorem. It works without a dimension comparison.

The two inputs are the reductive group structure facts H1 and H2.
All geometry of the closure and all lifting arguments are proved below.
The final sections on countable models let both inputs live in Type 0.
-/

namespace OMA.R_mo_263319_R1

noncomputable section
namespace TorusClosure
open IsLocalRing Polynomial
universe u v w

variable {R : Type u} [CommRing R] [HenselianLocalRing R]
    {A : Type v} [CommRing A] {S : Type w} [CommRing S]

/-- A point of a standard étale chart lifts after any lift of the coefficients. -/
lemma liftPair [Algebra A R] [Algebra A (ResidueField R)]
    (r : R →ₐ[A] ResidueField R) (hr : ∀ a, r a = residue R a)
    (P : StandardEtalePair A) (y : ResidueField R) (hy : P.HasMap y) :
    ∃ x : R, P.HasMap x ∧ r x = y := by
  have unit : ∀ x : R, IsUnit (r x) → IsUnit x := by
    intro x hx
    rw [← residue_ne_zero_iff_isUnit, ← hr]
    exact hx.ne_zero
  obtain ⟨b, hb⟩ := residue_surjective y
  rw [← hr] at hb
  have hz : (P.f.map (algebraMap A R)).eval b ∈ maximalIdeal R := by
    rw [eval_map, ← aeval_def, ← residue_eq_zero_iff, ← hr, ← aeval_algHom_apply, hb]
    exact hy.1
  have hd : IsUnit ((P.f.map (algebraMap A R)).derivative.eval b) := by
    rw [derivative_map, eval_map, ← aeval_def]
    apply unit
    rw [← aeval_algHom_apply, hb]
    exact hy.isUnit_derivative_f P
  obtain ⟨x, hx, hm⟩ := HenselianLocalRing.is_henselian _ (P.monic_f.map _) b hz hd
  rw [← residue_eq_zero_iff, ← hr, map_sub, sub_eq_zero, hb] at hm
  refine ⟨x, ⟨?_, unit _ ?_⟩, hm⟩
  · rwa [IsRoot, eval_map, ← aeval_def] at hx
  · rw [← aeval_algHom_apply, hm]
    exact hy.2

lemma liftStandard [Algebra A S] [Algebra.IsStandardEtale A S]
    (h : A →+* R) (y : S →+* ResidueField R)
    (hy : ∀ a, y (algebraMap A S a) = residue R (h a)) :
    ∃ x : S →+* R, (∀ a, x (algebraMap A S a) = h a) ∧ ∀ s, residue R (x s) = y s := by
  let := h.toAlgebra
  let := ((residue R).comp h).toAlgebra
  let r : R →ₐ[A] ResidueField R := { residue R with commutes' := fun _ => rfl }
  let g : S →ₐ[A] ResidueField R := { y with commutes' := hy }
  let E := Classical.choice (inferInstance : Nonempty (StandardEtalePresentation A S))
  let P := E.P
  let z := g.comp E.equivRing.symm.toAlgHom
  obtain ⟨x, hx, he⟩ := liftPair r (fun _ => rfl) P _ (P.hasMap_X.map z)
  have eq : r.comp (P.lift x hx) = z := by
    apply P.hom_ext
    rw [AlgHom.comp_apply, P.lift_X, he]
  let f := (P.lift x hx).comp E.equivRing.toAlgHom
  refine ⟨f.toRingHom, f.commutes, fun s => ?_⟩
  change r.comp (P.lift x hx) (E.equivRing s) = g s
  rw [eq]
  change g (E.equivRing.symm (E.equivRing s)) = _
  rw [E.equivRing.symm_apply_apply]

open MvPolynomial in
lemma liftOverFree [Algebra R S] (n : ℕ) [Algebra (MvPolynomial (Fin n) R) S]
    [IsScalarTower R (MvPolynomial (Fin n) R) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) R) S]
    (y : S →+* ResidueField R) (hy : ∀ a, y (algebraMap R S a) = residue R a) :
    ∃ x : S →ₐ[R] R, ∀ s, residue R (x s) = y s := by
  let B := MvPolynomial (Fin n) R
  let g := y.comp (algebraMap B S)
  choose b hb using fun i : Fin n => residue_surjective (g (MvPolynomial.X i))
  let h := eval₂Hom (RingHom.id R) b
  have he : g = (residue R).comp h := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, RingHom.comp_apply, show h (MvPolynomial.C r) = r from eval₂Hom_C _ _ _]
      rw [← hy r, IsScalarTower.algebraMap_apply R B S]
      rfl
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, show h (MvPolynomial.X i) = b i from eval₂Hom_X' _ _ _]
      exact (hb i).symm
  obtain ⟨x, hx, e⟩ := liftStandard h y (fun a => DFunLike.congr_fun he a)
  refine ⟨{ x with commutes' := ?_ }, e⟩
  intro r
  change x (algebraMap R S r) = r
  rw [IsScalarTower.algebraMap_apply R B S, hx]
  exact eval₂Hom_C _ _ _

lemma liftAt [Algebra R S] [Algebra.FinitePresentation R S] (y : S →ₐ[R] ResidueField R)
    [(RingHom.ker y.toRingHom).IsPrime]
    [Algebra.IsSmoothAt R (RingHom.ker y.toRingHom)] :
    ∃ x : S →ₐ[R] R, ∀ s, residue R (x s) = y s := by
  obtain ⟨f, hf, n, a, b, c⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R := R) (p := RingHom.ker y.toRingHom)
  let T := Localization.Away f
  have hu : IsUnit (y.toRingHom f) := isUnit_iff_ne_zero.mpr hf
  let z : T →+* ResidueField R := IsLocalization.Away.lift f hu
  have hz (s : S) : z (algebraMap S T s) = y s :=
    IsLocalization.Away.lift_eq f hu s
  obtain ⟨x, hx⟩ := liftOverFree n z (by
    intro r
    rw [IsScalarTower.algebraMap_apply R S T, hz, y.commutes]
    rfl)
  exact ⟨x.comp (IsScalarTower.toAlgHom R S T), fun s => (hx _).trans (hz s)⟩

lemma liftSmooth [Algebra R S] [Algebra.Smooth R S] (y : S →ₐ[R] ResidueField R) :
    ∃ x : S →ₐ[R] R, ∀ s, residue R (x s) = y s := by
  have hp := RingHom.ker_isPrime y.toRingHom
  have hs : Algebra.IsSmoothAt R (RingHom.ker y.toRingHom) := by
    change (⟨_, hp⟩ : PrimeSpectrum S) ∈ Algebra.smoothLocus R S
    rw [Algebra.smoothLocus_eq_univ]
    exact Set.mem_univ _
  exact liftAt y

end TorusClosure
end

noncomputable section
namespace TorusClosure
open OMA.S_mo_263319 IsLocalRing MvPolynomial
universe u

variable {R : Type u} [CommRing R] {n : ℕ}

lemma points_eval {A : Type u} [CommRing A] [Algebra R A] (C : Ideal (Coord n R))
    (y : Mat n A) (hy : y ∈ points C (algebraMap R A)) :
    ∃ z : (Coord n R ⧸ C) →ₐ[R] A, ∀ i j, z (Ideal.Quotient.mk C (X (i,j))) = y i j := by
  let f := aeval (R := R) (fun ij : Fin n × Fin n => y ij.1 ij.2)
  have h : ∀ t ∈ C, f t = 0 := fun t ht => hy t ht
  refine ⟨Ideal.Quotient.liftₐ C f h, fun i j => ?_⟩
  change f (X (i,j)) = _
  exact aeval_X _ _

lemma eval_points {A : Type u} [CommRing A] [Algebra R A] (C : Ideal (Coord n R))
    (z : (Coord n R ⧸ C) →ₐ[R] A) :
    (Matrix.of fun i j => z (Ideal.Quotient.mk C (X (i,j)))) ∈ points C (algebraMap R A) := by
  let f := z.comp (Ideal.Quotient.mkₐ R C)
  have e : aeval (fun ij => f (X ij)) = f := by ext i; simp
  intro t ht
  change aeval (fun ij => f (X ij)) t = 0
  rw [e]
  change z (Ideal.Quotient.mk C t) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]

lemma liftPoints [HenselianLocalRing R] (C : Ideal (Coord n R))
    (hs : Algebra.Smooth R (Coord n R ⧸ C))
    (y : Mat n (ResidueField R)) (hy : y ∈ points C (residue R)) :
    ∃ x ∈ points C (RingHom.id R), x.map (residue R) = y := by
  obtain ⟨z, hz⟩ := points_eval C y hy
  obtain ⟨t, ht⟩ := liftSmooth z
  refine ⟨_, eval_points C t, ?_⟩
  ext i j
  exact (ht _).trans (hz i j)

end TorusClosure
end

noncomputable section
namespace TorusClosure
open MvPolynomial
universe u v w
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] {σ : Type w}

lemma mem_vars_iff (f : MvPolynomial σ R) :
    f ∈ idealOfVars σ R ↔ constantCoeff f = 0 := by
  simpa [constantCoeff_eq, Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] using mem_pow_idealOfVars_iff' 1 f

lemma shift_zero (x : σ → R) (f : MvPolynomial σ R) :
    constantCoeff (bind₁ (fun i => X i + C (x i)) f) = eval x f := by
  rw [← eval_zero, ← aeval_eq_eval, aeval_bind₁]
  simp [aeval_eq_eval]

lemma mem_power_iff (x : σ → R) (n : ℕ) (f : MvPolynomial σ R) :
    f ∈ RingHom.ker (eval x) ^ n ↔
      bind₁ (fun i => X i + C (x i)) f ∈ idealOfVars σ R ^ n := by
  let s := bind₁ (fun i => X i + C (x i))
  let t := bind₁ (fun i => X i - C (x i))
  have hu : (RingHom.ker (eval x)).map s ≤ idealOfVars σ R := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    rw [Ideal.mem_comap, mem_vars_iff, shift_zero]
    exact hg
  have hv : (idealOfVars σ R).map t ≤ RingHom.ker (eval x) := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, ← aeval_eq_eval]
    rw [mem_vars_iff, ← eval_zero, ← aeval_eq_eval] at hg
    simpa [t, aeval_bind₁] using hg
  constructor
  · intro h
    exact ((Ideal.map_pow s _ n).le.trans (pow_le_pow_left' hu n)) (Ideal.mem_map_of_mem s h)
  · intro h
    have ht := ((Ideal.map_pow t _ n).le.trans (pow_le_pow_left' hv n)) (Ideal.mem_map_of_mem t h)
    simpa [t, bind₁_bind₁] using ht

lemma mem_power_map_iff (φ : R →+* A) (hφ : Function.Injective φ)
    (x : σ → R) (n : ℕ) (f : MvPolynomial σ R) :
    map φ f ∈ RingHom.ker (eval (φ ∘ x)) ^ n ↔ f ∈ RingHom.ker (eval x) ^ n := by
  rw [mem_power_iff, mem_power_iff, mem_pow_idealOfVars_iff', mem_pow_idealOfVars_iff']
  have eq := map_bind₁ φ (fun i => X i + C (x i)) f
  simp only [map_add, map_X, map_C] at eq
  simp only [Function.comp_def, ← eq, coeff_map, map_eq_zero_iff _ hφ]

lemma order_bound [IsDomain R] (g : MvPowerSeries σ R) (d : ℕ) (hd : g.order ≤ d) (m : ℕ) :
    (g ^ m).order ≤ ↑(d * m) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.mul_zero]
    simpa using MvPowerSeries.order_le (f := (1 : MvPowerSeries σ R)) (d := 0) (by simp)
  | succ m ih =>
    rw [pow_succ, MvPowerSeries.order_mul, Nat.mul_succ, Nat.cast_add]
    exact add_le_add ih hd

lemma power_reflect [IsDomain R] (x : σ → R) (n m : ℕ) (f : MvPolynomial σ R)
    (hf : f ^ m ∈ RingHom.ker (eval x) ^ (n * m + 1)) :
    f ∈ RingHom.ker (eval x) ^ n := by
  rw [mem_power_iff, map_pow, mem_pow_idealOfVars_iff'] at hf
  rw [mem_power_iff, mem_pow_idealOfVars_iff']
  let g := bind₁ (fun i => X i + C (x i)) f
  let F : MvPowerSeries σ R := g
  have he : ↑(n * m + 1 : ℕ) ≤ (F ^ m).order := by
    apply MvPowerSeries.le_order
    intro d hd
    change MvPowerSeries.coeff d ((g : MvPowerSeries σ R) ^ m) = _
    rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
    exact hf d (by exact_mod_cast hd)
  intro d hd
  by_contra hc
  have ho : F.order ≤ ↑(Finsupp.degree d) := by
    apply MvPowerSeries.order_le
    simpa [F, g] using hc
  have hu := he.trans (order_bound F n (ho.trans (by exact_mod_cast hd.le)) m)
  exact Nat.not_succ_le_self (n * m) (by exact_mod_cast hu)

end TorusClosure
end

noncomputable section
namespace TorusClosure
open MvPolynomial
universe u v w z
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] {σ : Type w}
    {K : Type z} [CommRing K]

/-- An endomorphism fixing a closed subscheme that contracts its defining ideal
by one order at a time, iterated to arbitrary order. -/
lemma iterate_growth (J m : Ideal R) (s : R →+* R)
    (hm : m.map s ≤ m) (hJ : J.map s ≤ m * J) (n : ℕ) :
    J.map (s ^ n) ≤ m ^ n * J := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (Ideal.map_id J).le
  | succ n ih =>
    rw [pow_succ', RingHom.mul_def, ← Ideal.map_map]
    refine (Ideal.map_mono ih).trans ?_
    rw [Ideal.map_mul, Ideal.map_pow, pow_succ, mul_assoc]
    exact mul_le_mul' (pow_le_pow_left' hm _) hJ

lemma eval_specialize (φ : R →+* A) (x : σ → R) (f : MvPolynomial σ R) :
    (eval <| φ ∘ x) (map φ f) = φ (eval x f) := by
  have h : (eval <| φ ∘ x).comp (map φ) = φ.comp (eval x) := by
    apply ringHom_ext <;> simp [Function.comp]
  exact DFunLike.congr_fun h f

lemma vars_map_le (φ : R →+* A) (x : σ → R) :
    (RingHom.ker (eval x)).map (map φ) ≤ RingHom.ker (eval <| φ ∘ x) := by
  refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
  rw [Ideal.mem_comap, RingHom.mem_ker, eval_specialize, RingHom.mem_ker.mp hg, map_zero]

lemma iterate_mod (s : R →+* R) (I : Ideal R) (hs : ∀ x, s x - x ∈ I) (n : ℕ) (x : R) :
    (s ^ n) x - x ∈ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    simpa only [sub_add_sub_cancel] using I.add_mem (hs ((s ^ n) x)) ih

lemma map_subst (φ : R →+* A) (s : σ → MvPolynomial σ R) (n : ℕ)
    (f : MvPolynomial σ R) :
    map φ (((bind₁ s).toRingHom ^ n) f) =
      ((bind₁ (fun i => map φ (s i))).toRingHom ^ n) (map φ f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' _ n, RingHom.mul_def, RingHom.mul_def, RingHom.comp_apply,
      RingHom.comp_apply]
    exact (map_bind₁ φ s _).trans (congrArg (bind₁ _) ih)

lemma subst_mod (I : Ideal (MvPolynomial σ R)) (s : σ → MvPolynomial σ R)
    (hs : ∀ i, s i - X i ∈ I) (f : MvPolynomial σ R) :
    bind₁ s f - f ∈ I := by
  have he : (Ideal.Quotient.mkₐ R I).comp (bind₁ s) = Ideal.Quotient.mkₐ R I := by
    ext i
    rw [AlgHom.comp_apply, bind₁_X_right]
    exact Ideal.Quotient.eq.mpr (hs i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he f)

lemma krull_witness [IsNoetherianRing R] (I m : Ideal R) (f : R)
    (hf : ∀ n : ℕ, f ∈ m ^ n ⊔ I) :
    ∃ r ∈ m, (1 - r) * f ∈ I := by
  let q := Ideal.Quotient.mk I
  have h : q f ∈ ⨅ n : ℕ, (m.map q) ^ n • (⊤ : Ideal (R ⧸ I)) := by
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
    exact Ideal.mem_quotient_iff_mem_sup.mpr (hf n)
  obtain ⟨r, hr⟩ := ((m.map q).mem_iInf_smul_pow_eq_bot_iff (q f)).mp h
  obtain ⟨r', hr', er⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp r.prop
  refine ⟨r', hr', Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q ((1 - r') * f) = 0
  rw [map_mul, map_sub, map_one, er, sub_mul, one_mul, sub_eq_zero]
  exact hr.symm

lemma subst_specialize (φ : R →+* A) (s : σ → MvPolynomial σ R)
    (I : Ideal (MvPolynomial σ R)) (hs : ∀ i, s i - X i ∈ I)
    (n : ℕ) (f : MvPolynomial σ A) :
    ((bind₁ fun i => map φ (s i)).toRingHom ^ n) f - f ∈ I.map (map φ) := by
  apply iterate_mod _ _ _ _
  apply subst_mod
  intro i
  simpa using Ideal.mem_map_of_mem (map φ) (hs i)

lemma power_specialize (φ : R →+* A) (x : σ → R)
    (s : σ → MvPolynomial σ R) (I : Ideal (MvPolynomial σ R))
    (n : ℕ) (h : ∀ f ∈ I, ((bind₁ s).toRingHom ^ n) f ∈ RingHom.ker (eval x) ^ n) :
    (I.map (map φ)).map ((bind₁ fun i => map φ (s i)).toRingHom ^ n)
      ≤ RingHom.ker (eval <| φ ∘ x) ^ n := by
  rw [Ideal.map_map]
  refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
  rw [Ideal.mem_comap, RingHom.comp_apply, ← map_subst]
  have he := Ideal.mem_map_of_mem (map φ) (h g hg)
  rw [Ideal.map_pow] at he
  exact pow_le_pow_left' (vars_map_le φ x) n he

lemma power_descend (φ : R →+* K) (hφ : Function.Injective φ) (x : σ → R)
    (s : σ → MvPolynomial σ R) (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial σ K))
    (hI : I.map (map φ) ≤ J)
    (hJ : J ≤ RingHom.ker (eval <| φ ∘ x))
    (hs : ∀ i, s i - X i ∈ I)
    (hd : J.map (bind₁ fun i => map φ (s i)) ≤ RingHom.ker (eval <| φ ∘ x) * J)
    (n : ℕ) (f : MvPolynomial σ R) (hf : f ∈ I) :
    ((bind₁ s).toRingHom ^ n) f ∈ RingHom.ker (eval x) ^ n := by
  let t := (bind₁ fun i => map φ (s i)).toRingHom
  let m := RingHom.ker (eval <| φ ∘ x)
  have hm : m.map t ≤ m := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    have he := subst_specialize φ s I hs 1 g
    rw [pow_one] at he
    change t g ∈ m
    simpa only [sub_add_cancel] using m.add_mem (hJ (hI he)) hg
  rw [← mem_power_map_iff φ hφ, map_subst]
  exact Ideal.mul_le_left (iterate_growth J m t hm hd n
    (Ideal.mem_map_of_mem _ (hI (Ideal.mem_map_of_mem (map φ) hf))))

/-- Infinitesimal contraction in the generic fibre forces reducedness near
the section in any field fibre, by iterating a single polynomial map. -/
lemma reduced_at_section [IsDomain A] [IsNoetherianRing A] [Finite σ]
    (φ : R →+* K) (hφ : Function.Injective φ) (ψ : R →+* A) (x : σ → R)
    (s : σ → MvPolynomial σ R) (I : Ideal (MvPolynomial σ R))
    (J : Ideal (MvPolynomial σ K))
    (hI : I.map (map φ) ≤ J)
    (hJ : J ≤ RingHom.ker (eval <| φ ∘ x))
    (hs : ∀ i, s i - X i ∈ I)
    (hd : J.map (bind₁ fun i => map φ (s i)) ≤ RingHom.ker (eval <| φ ∘ x) * J)
    (f : MvPolynomial σ A) (hf : f ∈ (I.map (map ψ)).radical) :
    ∃ a : MvPolynomial σ A, (eval <| ψ ∘ x) a ≠ 0 ∧ a * f ∈ I.map (map ψ) := by
  obtain ⟨k, hk⟩ := hf
  let B := I.map (map ψ)
  let v := ψ ∘ x
  have h (n : ℕ) : f ∈ RingHom.ker (eval v) ^ n ⊔ B := by
    let t := (bind₁ fun i => map ψ (s i)).toRingHom ^ (n * k + 1)
    have ht : t (f ^ k) ∈ RingHom.ker (eval v) ^ (n * k + 1) :=
      power_specialize ψ x s I _ (power_descend φ hφ x s I J hI hJ hs hd _)
        (Ideal.mem_map_of_mem _ hk)
    rw [map_pow] at ht
    have hl : t f ∈ RingHom.ker (eval v) ^ n ⊔ B :=
      (show RingHom.ker (eval v) ^ n ≤ _ from le_sup_left) (power_reflect v n k _ ht)
    have hr : t f - f ∈ RingHom.ker (eval v) ^ n ⊔ B :=
      (show B ≤ _ from le_sup_right) (subst_specialize ψ s I hs _ _)
    simpa using (RingHom.ker (eval v) ^ n ⊔ B).sub_mem hl hr
  obtain ⟨r, hr, hu⟩ := krull_witness B _ f h
  exact ⟨1 - r, by simp [RingHom.mem_ker.mp hr, v], hu⟩

end TorusClosure
end

noncomputable section
namespace TorusClosure
open MvPolynomial
universe u v w
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] {σ : Type w}

lemma linear_part_injective (R : Type u) [CommRing R] [Algebra R A]
    (I m : Ideal A) (hI : I ≤ m)
    [Algebra.FormallySmooth R (A ⧸ I)] :
    I ⊓ m ^ 2 ≤ m * I := by
  let q := Ideal.Quotient.mk (m * I)
  let p := Ideal.Quotient.mk I
  let g := Ideal.Quotient.factorₐ R (show m * I ≤ I from Ideal.mul_le_right)
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective (show m * I ≤ I from Ideal.mul_le_right)
  have hn : IsNilpotent (RingHom.ker g.toRingHom) := by
    refine ⟨2, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor (show m * I ≤ I from Ideal.mul_le_right)) ^ 2 = ⊥
    rw [Ideal.Quotient.factor_ker, sq, ← Ideal.map_mul]
    apply bot_unique
    refine Ideal.map_le_iff_le_comap.mpr (le_trans (mul_le_mul' hI (le_refl I)) ?_)
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let y := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R (A ⧸ I)) g hg hn
  have hr (a : A) : ∃ b : A, q b = y (p a) ∧ b - a ∈ I := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y (p a))
    refine ⟨b, hb, Ideal.Quotient.eq.mp ?_⟩
    change g (q b) = p a
    rw [show q b = _ from hb]
    exact Algebra.FormallySmooth.liftOfSurjective_apply _ g hg hn _
  have eq (t : A) (ht : t ∈ m ^ 2) : y (p t) = q t := by
    rw [sq] at ht
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro a ha b hb
      obtain ⟨a', ea, ha'⟩ := hr a
      obtain ⟨b', eb, hb'⟩ := hr b
      rw [map_mul, map_mul, ← ea, ← eb, ← map_mul]
      apply Ideal.Quotient.eq.mpr
      have h : b' ∈ m := by simpa using m.add_mem (hI hb') hb
      rw [show a' * b' - a * b = b' * (a' - a) + a * (b' - b) by ring]
      exact (m * I).add_mem (Ideal.mul_mem_mul h ha') (Ideal.mul_mem_mul ha hb')
    · intro a b ha hb
      rw [map_add, map_add, map_add, ha, hb]
  intro t ht
  have e := eq t ht.2
  rw [show p t = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ht.1, map_zero] at e
  exact Ideal.Quotient.eq_zero_iff_mem.mp e.symm

lemma contraction_of_differential (I : Ideal (MvPolynomial σ R))
    (x : σ → R) (hI : I ≤ RingHom.ker (eval x))
    [Algebra.FormallySmooth R (MvPolynomial σ R ⧸ I)]
    (s : σ → MvPolynomial σ R) (hs : ∀ i, s i - X i ∈ I)
    (hd : ∀ f ∈ I, bind₁ s f ∈ RingHom.ker (eval x) ^ 2) :
    I.map (bind₁ s) ≤ RingHom.ker (eval x) * I := by
  refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
  have hi : bind₁ s f ∈ I := by simpa using I.add_mem (subst_mod I s hs f) hf
  exact linear_part_injective R I _ hI (show bind₁ s f ∈ _ from ⟨hi, hd f hf⟩)

end TorusClosure
end

noncomputable section
namespace TorusClosure
universe u v
variable {K : Type u} [Field K] [IsAlgClosed K] {A : Type v} [CommRing A] [Algebra K A]

lemma point_of_maximal (K : Type u) [Field K] [IsAlgClosed K] [Algebra K A]
    [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    ∃ y : A →ₐ[K] K, ∀ a, y a = 0 ↔ a ∈ m := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let g : (A ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ K m), fun a => ?_⟩
  change g (Ideal.Quotient.mk m a) = 0 ↔ _
  rw [map_eq_zero_iff g g.injective, Ideal.Quotient.eq_zero_iff_mem]

lemma reduced_of_transitive [Algebra.FiniteType K A] (x : A →ₐ[K] K)
    (hs : ∀ y : A →ₐ[K] K, ∃ e : A ≃ₐ[K] A, ∀ f, y (e f) = x f)
    (hr : ∀ b : A, IsNilpotent b → ∃ r : A, x r ≠ 0 ∧ r * b = 0) :
    IsReduced A := by
  constructor
  intro b hb
  by_contra h
  let I : Ideal A :=
    { carrier := {a | a * b = 0}
      add_mem' := fun {a c} ha hc => by
        change a * b = 0 at ha
        change c * b = 0 at hc
        change (a+c)*b=0
        rw [add_mul, ha, hc, add_zero]
      zero_mem' := zero_mul _
      smul_mem' := fun r a ha => by
        change a * b = 0 at ha
        change r*a*b=0
        rw [mul_assoc, ha, mul_zero] }
  have hI : I ≠ ⊤ := fun e => h (by simpa using (show (1 : A) * b = 0 from
    (show (1 : A) ∈ I by rw [e]; exact Submodule.mem_top)))
  obtain ⟨m, hm, hl⟩ := I.exists_le_maximal hI
  obtain ⟨y, hy⟩ := point_of_maximal K m
  obtain ⟨e, he⟩ := hs y
  obtain ⟨r, hn, hr⟩ := hr _ (hb.map e.symm)
  apply hn
  rw [← he, hy]
  apply hl
  change e r * b = 0
  simpa using congrArg e hr

lemma some_smooth_open (K : Type u) [Field K] [IsAlgClosed K] (A : Type v) [CommRing A]
    [Algebra K A] [Algebra.FinitePresentation K A] [Nontrivial A] [IsReduced A] :
    ∃ (f : A) (x : A →ₐ[K] K), x f ≠ 0 ∧ Algebra.Smooth K (Localization.Away f) := by
  obtain ⟨p, hp⟩ := (⊥ : Ideal A).nonempty_minimalPrimes bot_ne_top
  have := hp.1.1
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization _ hp _
  have : Algebra.IsSmoothAt K p := by
    let : Field (Localization.AtPrime p) := Ring.KrullDimLE.isField_of_isReduced.toField
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨f, hf, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K p
  have : Nontrivial (Localization.Away f) :=
    (IsLocalization.Away.lift f (S := Localization.Away f)
      (IsLocalization.map_units (Localization.AtPrime p) (⟨f, hf⟩ : p.primeCompl))).domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Localization.Away f)
  obtain ⟨y, _⟩ := point_of_maximal K m
  refine ⟨f, y.comp (IsScalarTower.toAlgHom K A _), ?_, hs⟩
  exact ((IsLocalization.Away.algebraMap_isUnit f (S := Localization.Away f)).map y).ne_zero

lemma smooth_of_transitive [Algebra.FinitePresentation K A] [IsReduced A]
    (x₀ : A →ₐ[K] K)
    (ht : ∀ x y : A →ₐ[K] K, ∃ e : A ≃ₐ[K] A, ∀ f, y (e f) = x f) :
    Algebra.Smooth K A := by
  have : Nontrivial A := x₀.toRingHom.domain_nontrivial
  obtain ⟨f, x, hx, hf⟩ := some_smooth_open K A
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun p => ?_), inferInstance⟩
  obtain ⟨m, hm, hl⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  obtain ⟨y, hy⟩ := point_of_maximal K m
  obtain ⟨e, he⟩ := ht x y
  have h : Algebra.Smooth K (Localization.Away (e f)) :=
    .of_equiv (IsLocalization.algEquivOfAlgEquiv (Localization.Away f)
      (Localization.Away (e f)) e (Submonoid.map_powers e f))
  have hne : e f ∉ p.asIdeal := fun h => hx ((he _).symm.trans ((hy _).mpr (hl h)))
  exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth (R := K) (f := e f)).mpr h hne

end TorusClosure
end

noncomputable section
namespace TorusClosure
open OMA.S_mo_263319 MvPolynomial
universe u
variable {n : ℕ} {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

lemma points_extend (I : Ideal (Coord n R)) (φ : R →+* A) (ψ : A →+* B) :
    points (I.map (map φ)) ψ = points I (ψ.comp φ) := by
  ext x
  change I.map (map φ) ≤ RingHom.ker (eval₂Hom ψ (fun ij => x ij.1 ij.2)) ↔
    I ≤ RingHom.ker (eval₂Hom (ψ.comp φ) (fun ij => x ij.1 ij.2))
  rw [Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun J => I ≤ J) (Ideal.ext fun f => by
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    exact iff_of_eq (congrArg (· = 0) (eval₂_map φ _ ψ f))))

lemma points_post (I : Ideal (Coord n R)) (φ : R →+* A) (ψ : A →+* B)
    {x : Mat n A} (hx : x ∈ points I φ) :
    x.map ψ ∈ points I (ψ.comp φ) := by
  intro f hf
  have he := congrArg ψ (hx f hf)
  rw [eval₂_comp_left, map_zero] at he
  exact he

lemma universal_mem (I : Ideal (Coord n R)) :
    (Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j))) ∈ points I (algebraMap R _) :=
  eval_points I (AlgHom.id R _)

lemma universal_ext [Algebra R A] (I : Ideal (Coord n R))
    {f g : (Coord n R ⧸ I) →ₐ[R] A} (h : ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map f = ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map g) :
    f = g := by
  apply Ideal.Quotient.algHom_ext R
  ext ⟨i,j⟩
  exact congrArg (fun M => M i j) h

lemma universal_move (I : Ideal (Coord n R))
    (h : GroupLaw (points I (algebraMap R (Coord n R ⧸ I))))
    (g : Mat n R) (hg : g ∈ points I (RingHom.id R)) :
    ∃ t : (Coord n R ⧸ I) →ₐ[R] (Coord n R ⧸ I),
      ∀ (A : Type u) [CommRing A] [Algebra R A] (z : (Coord n R ⧸ I) →ₐ[R] A),
        ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map (z.comp t) = g.map (algebraMap R A) * ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map z := by
  have hg' := points_post I (RingHom.id R) (algebraMap R (Coord n R ⧸ I)) hg
  rw [RingHom.comp_id] at hg'
  have hp := h.2.2 _ hg' _ (universal_mem I)
  obtain ⟨t, ht⟩ := points_eval I _ hp
  refine ⟨t, fun A _ _ z => ?_⟩
  have he : ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map t = g.map (algebraMap R _) * (Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j))) := Matrix.ext ht
  have h' := congrArg (fun m => Matrix.map m z) he
  rw [Matrix.map_mul, Matrix.map_map (M := g)] at h'
  have hh : z ∘ algebraMap R (Coord n R ⧸ I) = algebraMap R A := funext z.commutes
  rw [hh] at h'
  exact h'

lemma translate_equiv (I : Ideal (Coord n R)) (h₀ : GroupLaw (points I (RingHom.id R)))
    (h : GroupLaw (points I (algebraMap R (Coord n R ⧸ I))))
    (g : Mat n R) (hg : g ∈ points I (RingHom.id R)) :
    ∃ e : (Coord n R ⧸ I) ≃ₐ[R] (Coord n R ⧸ I),
      ∀ z : (Coord n R ⧸ I) →ₐ[R] R,
        ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map (z.comp e.toAlgHom) = g * ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map z := by
  obtain ⟨d, hi⟩ := h₀.2.1 g hg
  obtain ⟨a, ha⟩ := universal_move I h g hg
  obtain ⟨b, hb⟩ := universal_move I h _ hi
  have A : ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map a = g.map (algebraMap R _) * (Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j))) := by
    simpa using ha _ (AlgHom.id R _)
  have B : ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map b = g.adjugate.map (algebraMap R _) * (Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j))) := by
    simpa using hb _ (AlgHom.id R _)
  have e : a.comp b = AlgHom.id R _ := by
    apply universal_ext I
    rw [hb, A, ← mul_assoc, ← Matrix.map_mul, Matrix.adjugate_mul, d, one_smul]
    simp
  have e' : b.comp a = AlgHom.id R _ := by
    apply universal_ext I
    rw [ha, B, ← mul_assoc, ← Matrix.map_mul, Matrix.mul_adjugate, d, one_smul]
    simp
  refine ⟨AlgEquiv.ofAlgHom a b e e', fun z => ?_⟩
  change ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map (z.comp a) = _
  rw [ha]
  rfl

lemma transitive (I : Ideal (Coord n R))
    (h₀ : GroupLaw (points I (RingHom.id R)))
    (h : GroupLaw (points I (algebraMap R (Coord n R ⧸ I))))
    (x y : (Coord n R ⧸ I) →ₐ[R] R) :
    ∃ e : (Coord n R ⧸ I) ≃ₐ[R] (Coord n R ⧸ I), ∀ f, y (e f) = x f := by
  obtain ⟨d, hi⟩ := h₀.2.1 _ (eval_points I y)
  obtain ⟨e, he⟩ := translate_equiv I h₀ h _ (h₀.2.2 _ (eval_points I x) _ hi)
  have hxy : y.comp e.toAlgHom = x := by
    apply universal_ext I
    rw [he]
    change (((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map x * (((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map y).adjugate) * ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map y = _
    change (((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map y).det = 1 at d
    rw [mul_assoc, Matrix.adjugate_mul, d, one_smul, mul_one]
  exact ⟨e, DFunLike.congr_fun hxy⟩

end TorusClosure
end

noncomputable section
namespace TorusClosure
open OMA.S_mo_263319 MvPolynomial TensorProduct
universe u
variable {K B : Type u} [Field K] [CommRing B] [Algebra K B]

lemma tensor_separate
    (hB : ∀ b : B, (∀ x : B →ₐ[K] K, x b = 0) → b = 0)
    (z : B ⊗[K] B)
    (hz : ∀ x y : B →ₐ[K] K, Algebra.TensorProduct.productMap x y z = 0) : z = 0 := by
  classical
  let E := Module.Free.chooseBasis K B
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := B) E
  let f (y : B →ₐ[K] K) := Algebra.TensorProduct.productMap (AlgHom.id K B)
    ((Algebra.ofId K B).comp y)
  have hy (y : B →ₐ[K] K) : f y z = 0 := by
    apply hB
    intro x
    have eq : x.comp (f y) = Algebra.TensorProduct.productMap x y := by
      ext <;> simp [f, Algebra.TensorProduct.productMap]
    exact (DFunLike.congr_fun eq z).trans (hz x y)
  apply e.injective
  rw [map_zero]
  ext i
  apply hB
  intro y
  have eq (w : B ⊗[K] B) : y (e w i) = E.repr (f y w) i := by
    induction w with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul a b =>
      rw [show e (a ⊗ₜ[K] b) i = E.repr a i • b from
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply E _ _ _]
      simp [f, Algebra.TensorProduct.productMap, mul_comm, smul_eq_mul]
      rw [mul_comm a, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [eq z, hy, map_zero, Finsupp.zero_apply]

variable {n : ℕ} {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]

lemma points_hom [Algebra R A] [Algebra R D] (I : Ideal (Coord n R)) (u : A →ₐ[R] D)
    {x : Mat n A} (hx : x ∈ points I (algebraMap R A)) :
    x.map u ∈ points I (algebraMap R D) := by
  have hh := points_post I _ u.toRingHom hx
  rw [show u.toRingHom.comp (algebraMap R A) = algebraMap R D from u.comp_algebraMap] at hh
  exact hh

lemma group_descent (I : Ideal (Coord n R))
    (h₀ : (1 : Mat n R) ∈ points I (RingHom.id R))
    (h₁ : ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).det = 1 ∧
      ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).adjugate ∈ points I (algebraMap R _))
    (h₂ : let B := Coord n R ⧸ I
          let l : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeLeft
          let r : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeRight
          ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map l * ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map r ∈ points I (algebraMap R _))
    [Algebra R A] : GroupLaw (points I (algebraMap R A)) := by
  have he (x : Mat n A) (hx : x ∈ points I (algebraMap R A)) :
      ∃ z : (Coord n R ⧸ I) →ₐ[R] A, ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map z = x := by
    obtain ⟨z, hz⟩ := points_eval I x hx
    exact ⟨z, Matrix.ext hz⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := points_post I _ (algebraMap R A) h₀
    rwa [RingHom.comp_id, Matrix.map_one _ (map_zero _) (map_one _)] at h
  · intro x hx
    obtain ⟨z, rfl⟩ := he x hx
    constructor
    · change (z.toRingHom.mapMatrix ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j))))).det = 1
      rw [← RingHom.map_det, h₁.1, map_one]
    · rw [show (((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map z).adjugate = ((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).adjugate.map z from
        (z.toRingHom.map_adjugate _).symm]
      exact points_hom I z h₁.2
  · intro x hx y hy
    obtain ⟨a, rfl⟩ := he x hx
    obtain ⟨b, rfl⟩ := he y hy
    have h := points_hom I (Algebra.TensorProduct.productMap a b) h₂
    rw [Matrix.map_mul (f := Algebra.TensorProduct.productMap a b), Matrix.map_map, Matrix.map_map] at h
    simpa [Algebra.TensorProduct.productMap, Function.comp_def] using h

end TorusClosure
end

noncomputable section
namespace TorusClosure
open OMA.S_mo_263319 MvPolynomial TensorProduct
universe u

variable {n : ℕ} {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]

lemma points_test (I : Ideal (Coord n R)) [Algebra R A] [Algebra R D]
    (H : ∀ a : A, (∀ y : A →ₐ[R] D, y a = 0) → a = 0)
    (x : Mat n A) (hx : ∀ y : A →ₐ[R] D, x.map y ∈ points I (algebraMap R D)) :
    x ∈ points I (algebraMap R A) := by
  intro f hf
  apply H
  intro y
  change y.toRingHom (eval₂ (algebraMap R A) _ f) = 0
  rw [eval₂_comp_left, show y.toRingHom.comp _ = _ from y.comp_algebraMap]
  exact hx y f hf

lemma group_test (I : Ideal (Coord n R)) [Algebra R A] [Algebra R D]
    (H : ∀ a : A, (∀ y : A →ₐ[R] D, y a = 0) → a = 0)
    (G : GroupLaw (points I (algebraMap R D))) :
    GroupLaw (points I (algebraMap R A)) := by
  refine ⟨points_test I H _ (fun y => ?_), ?_, ?_⟩
  · rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact G.1
  · intro x hx
    refine ⟨?_, points_test I H _ (fun y => ?_)⟩
    · apply sub_eq_zero.mp
      apply H
      intro y
      rw [map_sub, map_one, sub_eq_zero]
      change y.toRingHom x.det = 1
      rw [RingHom.map_det]
      exact (G.2.1 _ (points_hom I y hx)).1
    · rw [show x.adjugate.map y = (x.map y).adjugate from y.toRingHom.map_adjugate x]
      exact (G.2.1 _ (points_hom I y hx)).2
  · intro x hx z hz
    apply points_test I H
    intro y
    rw [Matrix.map_mul (f := y)]
    exact G.2.2 _ (points_hom I y hx) _ (points_hom I y hz)

lemma group_two_tests (I : Ideal (Coord n R))
    (h₀ : GroupLaw (points I (algebraMap R R)))
    (h₁ : GroupLaw (points I (algebraMap R (Coord n R ⧸ I))))
    (h₂ : GroupLaw (points I (algebraMap R ((Coord n R ⧸ I) ⊗[R] (Coord n R ⧸ I)))))
    [Algebra R A] : GroupLaw (points I (algebraMap R A)) := by
  refine group_descent I h₀.1 (h₁.2.1 _ (universal_mem I)) ?_
  have hl := points_hom (D := (Coord n R ⧸ I) ⊗[R] (Coord n R ⧸ I)) I (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := Coord n R ⧸ I)
    (B := Coord n R ⧸ I)) (universal_mem I)
  have hr := points_hom (D := (Coord n R ⧸ I) ⊗[R] (Coord n R ⧸ I)) I (Algebra.TensorProduct.includeRight (R := R) (B := Coord n R ⧸ I)
    (A := Coord n R ⧸ I)) (universal_mem I)
  have hz := h₂.2.2 _ hl _ hr
  exact hz

lemma flat_group_test (I : Ideal (Coord n R)) [Algebra R D]
    (hinj : Function.Injective (algebraMap R D))
    (hD : ∀ (E : Type u) [CommRing E] [Algebra D E],
      GroupLaw (points I ((algebraMap D E).comp (algebraMap R D))))
    [Algebra R A] [Module.Flat R A] : GroupLaw (points I (algebraMap R A)) := by
  let E := D ⊗[R] A
  have H := hD E
  rw [← IsScalarTower.algebraMap_eq R D E] at H
  apply group_test I _ H
  intro a ha
  let r : A →ₐ[R] E := Algebra.TensorProduct.includeRight
  have hi : Function.Injective r := Algebra.TensorProduct.includeRight_injective hinj
  exact hi ((ha r).trans (map_zero r).symm)

lemma flat_group (I : Ideal (Coord n R)) [Algebra R D]
    (hinj : Function.Injective (algebraMap R D))
    (hD : ∀ (E : Type u) [CommRing E] [Algebra D E],
      GroupLaw (points I ((algebraMap D E).comp (algebraMap R D))))
    [Module.Flat R (Coord n R ⧸ I)] [Algebra R A] : GroupLaw (points I (algebraMap R A)) :=
  group_two_tests I (flat_group_test I hinj hD) (flat_group_test I hinj hD)
    (flat_group_test I hinj hD)

variable {K : Type u} [Field K] [IsAlgClosed K]

lemma points_separate (I : Ideal (Coord n K)) (hI : I.IsRadical)
    (b : Coord n K ⧸ I) (hb : ∀ x : (Coord n K ⧸ I) →ₐ[K] K, x b = 0) : b = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.eq_zero_iff_mem, ← hI.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  refine mem_vanishingIdeal_iff.mpr fun z hz => ?_
  exact hb (Ideal.Quotient.liftₐ I (aeval z) (mem_zeroLocus_iff.mp hz))

lemma reduced_group (I : Ideal (Coord n K)) (hI : I.IsRadical)
    (hG : GroupLaw (points I (RingHom.id K))) [Algebra K A] :
    GroupLaw (points I (algebraMap K A)) := by
  refine group_two_tests I hG (group_test I (points_separate I hI) hG) ?_
  apply group_test I _ (show GroupLaw (points I (algebraMap K K)) from hG)
  exact fun b hb => tensor_separate (points_separate I hI) b fun x y =>
    hb (Algebra.TensorProduct.productMap x y)

lemma smooth_reduced_group (I : Ideal (Coord n K)) (hI : I.IsRadical)
    (hG : GroupLaw (points I (RingHom.id K))) :
    Algebra.Smooth K (Coord n K ⧸ I) := by
  have := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  obtain ⟨x, _⟩ := points_eval I (1 : Mat n K) hG.1
  have : Algebra.FinitePresentation K (Coord n K ⧸ I) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact smooth_of_transitive x (transitive I hG (reduced_group I hI hG))

end TorusClosure
end

noncomputable section
namespace TorusClosure
open MvPolynomial TensorProduct
open scoped nonZeroDivisors
universe u v
variable {σ : Type v} {R F K : Type u} [CommRing R]

lemma quotientBase (D : Type u) [CommRing D] [Algebra R D] (I : Ideal (MvPolynomial σ R)) :
    Nonempty (D ⊗[R] (MvPolynomial σ R ⧸ I) ≃ₐ[D]
      (MvPolynomial σ D ⧸ I.map (map (algebraMap R D)))) := by
  let e := algebraTensorAlgEquiv (σ := σ) R D
  let r : MvPolynomial σ R →ₐ[R] D ⊗[R] MvPolynomial σ R := Algebra.TensorProduct.includeRight
  have he : e.toRingEquiv.toRingHom.comp r.toRingHom = map (algebraMap R D) := by
    apply RingHom.ext
    intro p
    change e (1 ⊗ₜ[R] p) = _
    simp only [e, algebraTensorAlgEquiv_tmul, one_smul]
  exact ⟨(Algebra.TensorProduct.tensorQuotientEquiv (R := R) D _ D I).trans
    (Ideal.quotientEquivAlg _ _ e (by
      change _ = (I.map r.toRingHom).map e.toRingEquiv.toRingHom
      rw [Ideal.map_map, he]))⟩

variable [Field F] [Algebra R F] [IsFractionRing R F]

lemma generic_ideal (J : Ideal (MvPolynomial σ F)) :
    (J.comap (map (algebraMap R F))).map (map (algebraMap R F)) = J := by
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := R) (S := F)
  simpa only [Ideal.under, MvPolynomial.algebraMap_def] using
    IsLocalization.map_under (R⁰.map <| C (σ := σ)) (MvPolynomial σ F) J

lemma closure_flat [IsDomain R] [IsPrincipalIdealRing R] (J : Ideal (MvPolynomial σ F)) :
    Module.Flat R (MvPolynomial σ R ⧸ J.comap (map (algebraMap R F))) := by
  have h : Module.IsTorsionFree R (MvPolynomial σ F ⧸ J) :=
    Module.IsTorsionFree.comap (algebraMap R F)
      (fun r hr => by
        rw [isRegular_iff_ne_zero, map_ne_zero_iff _ (IsFractionRing.injective R F)]
        exact isRegular_iff_ne_zero.mp hr)
      (fun r x => IsScalarTower.algebraMap_smul F r x)
  let e := mapAlgHom (σ := σ) (Algebra.ofId R F)
  let t := Ideal.quotientMapₐ J e (le_refl _)
  have hi : Function.Injective t := Ideal.quotientMap_injective
  have ht : Module.IsTorsionFree R (MvPolynomial σ R ⧸ J.comap (map (algebraMap R F))) :=
    Function.Injective.moduleIsTorsionFree t hi (fun r m => map_smul t r m)
  infer_instance

lemma geometric_generic [Field K] [Algebra F K] [Algebra R K] [IsScalarTower R F K]
    (J : Ideal (MvPolynomial σ F)) :
    (J.comap (map (algebraMap R F))).map (map (algebraMap R K)) =
      J.map (map (algebraMap F K)) := by
  have he : map (σ := σ) (algebraMap R K) =
      (map (algebraMap F K)).comp (map (algebraMap R F)) := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, MvPolynomial.map_map, IsScalarTower.algebraMap_eq R F K]
  rw [he, ← Ideal.map_map, generic_ideal]

end TorusClosure
end

noncomputable section
namespace TorusClosure
open OMA.S_mo_263319 MvPolynomial TensorProduct IsLocalRing
universe u
variable {R K A : Type u} [CommRing R] [Field K] [Algebra R K] [CommRing A]
    {σ : Type} {n : ℕ}

lemma fiber_smooth [Algebra R A] (p : Ideal R) [p.IsPrime] (hp : RingHom.ker (algebraMap R K) = p)
    [Algebra.Smooth K (K ⊗[R] A)] :
    Algebra.FormallySmooth p.ResidueField (p.Fiber A) := by
  have h : p.primeCompl ≤ Submonoid.comap (algebraMap R K) (IsUnit.submonoid K) := by
    intro x hx
    exact isUnit_iff_ne_zero.mpr fun hx' => hx (hp ▸ (show x ∈ RingHom.ker (algebraMap R K) from hx'))
  let t := Ideal.ResidueField.lift p (algebraMap R K) hp.ge h
  let := t.toAlgebra
  have : IsScalarTower R p.ResidueField K :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (Ideal.ResidueField.lift_algebraMap p _ hp.ge h x).symm
  let e := Algebra.TensorProduct.cancelBaseChange R p.ResidueField K K A
  have : Algebra.Smooth K (K ⊗[p.ResidueField] (p.Fiber A)) := .of_equiv e.symm
  have : Algebra.Smooth p.ResidueField (p.Fiber A) :=
    .of_smooth_tensorProduct_of_faithfullyFlat K
  exact this.formallySmooth

lemma two_fibers [IsDomain R] [IsDiscreteValuationRing R] [Finite σ]
    (h : Function.Injective (algebraMap R K)) (I : Ideal (MvPolynomial σ R))
    [Module.Flat R (MvPolynomial σ R ⧸ I)]
    (hg : Algebra.Smooth K (MvPolynomial σ K ⧸ I.map (map (algebraMap R K))))
    (hk : Algebra.Smooth (ResidueField R)
      (MvPolynomial σ (ResidueField R) ⧸ I.map (map (residue R)))) :
    Algebra.Smooth R (MvPolynomial σ R ⧸ I) := by
  have : Algebra.FinitePresentation R (MvPolynomial σ R ⧸ I) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply Algebra.Smooth.of_formallySmooth_fiber
  intro p hp
  by_cases he : p = ⊥
  · have : Algebra.Smooth K (K ⊗[R] (MvPolynomial σ R ⧸ I)) :=
      .of_equiv (quotientBase K I).some.symm
    exact fiber_smooth (K := K) p ((RingHom.injective_iff_ker_eq_bot _).mp h |>.trans he.symm)
  · rw [← IsLocalRing.ResidueField.algebraMap_eq R] at hk
    have : Algebra.Smooth (ResidueField R) (ResidueField R ⊗[R] (MvPolynomial σ R ⧸ I)) :=
      .of_equiv (quotientBase (ResidueField R) I).some.symm
    exact fiber_smooth (K := ResidueField R) p
      (ker_residue.trans (eq_maximalIdeal (hp.isMaximal he)).symm)

lemma group_on_special [IsLocalRing R] (I : Ideal (Coord n R))
    (H : ∀ (D : Type u) [CommRing D] [Algebra R D], GroupLaw (points I (algebraMap R D)))
    [Algebra (ResidueField R) A] :
    GroupLaw (points (I.map (map (residue R))) (algebraMap (ResidueField R) A)) := by
  rw [points_extend]
  let := ((algebraMap (ResidueField R) A).comp (residue R)).toAlgebra
  exact H A

lemma special_smooth [IsLocalRing R] [IsAlgClosed (ResidueField R)] (I : Ideal (Coord n R))
    (H : ∀ (D : Type u) [CommRing D] [Algebra R D], GroupLaw (points I (algebraMap R D)))
    (hr : let J := I.map (map (residue R))
          ∀ f ∈ J.radical, ∃ a : Coord n (ResidueField R),
            (eval fun ij => (1 : Mat n (ResidueField R)) ij.1 ij.2) a ≠ 0 ∧ a * f ∈ J) :
    Algebra.Smooth (ResidueField R)
      (Coord n (ResidueField R) ⧸ I.map (map (residue R))) := by
  let J := I.map (map (residue R))
  have hG : GroupLaw (points J (RingHom.id (ResidueField R))) := group_on_special I H
  apply smooth_reduced_group J _ hG
  rw [Ideal.isRadical_iff_quotient_reduced]
  let x := (1 : Mat n (ResidueField R))
  let F := aeval (R := ResidueField R) (fun ij : Fin n × Fin n => x ij.1 ij.2)
  let z := Ideal.Quotient.liftₐ J F (fun f hf => hG.1 f hf)
  apply reduced_of_transitive z (transitive J hG (group_on_special I H) z)
  intro b hb
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨m, hm⟩ := hb
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
  obtain ⟨a, ha, haf⟩ := hr f ⟨m, hm⟩
  exact ⟨Ideal.Quotient.mk J a, ha, by rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact haf⟩

end TorusClosure
end

noncomputable section
namespace TorusClosure
open MvPolynomial
universe u v
variable {R : Type u} [CommRing R] {σ : Type v} [Fintype σ]

lemma split_coordinates [IsDomain R] [IsPrincipalIdealRing R]
    (I : Ideal (MvPolynomial σ R)) [Module.IsTorsionFree R (MvPolynomial σ R ⧸ I)]
    (U : σ → MvPolynomial σ R) :
    ∃ V : σ → MvPolynomial σ R, (∀ i, V i - U i ∈ I) ∧
      (∀ w : σ → R, (∑ i, w i • U i) ∈ I → ∑ i, w i • V i = 0) ∧
      (∀ m : Ideal (MvPolynomial σ R), (∀ i, U i ∈ m) → ∀ i, V i ∈ m) := by
  let L : (σ → R) →ₗ[R] MvPolynomial σ R := (Pi.basisFun R σ).constr R U
  let d := (Ideal.Quotient.mkₐ R I).toLinearMap.comp L
  obtain ⟨p, hp⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  let T := L.comp (p.comp d.rangeRestrict)
  let V := fun i => T (Pi.basisFun R σ i)
  have hsum (g : (σ → R) →ₗ[R] MvPolynomial σ R) (w : σ → R) :
      (∑ i, w i • g (Pi.basisFun R σ i)) = g w := by
    simpa only [Pi.basisFun_repr, map_sum, map_smul] using congrArg g ((Pi.basisFun R σ).sum_repr w)
  have hL (i : σ) : L (Pi.basisFun R σ i) = U i := (Pi.basisFun R σ).constr_basis R U i
  have hU (w : σ → R) : ∑ i, w i • U i = L w := by
    simpa only [hL] using hsum L w
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i
    rw [← Ideal.Quotient.eq, ← hL i]
    have h := DFunLike.congr_fun hp (d.rangeRestrict (Pi.basisFun R σ i))
    exact congrArg Subtype.val h
  · intro w hw
    rw [hU, ← Ideal.Quotient.eq_zero_iff_mem] at hw
    have h0 : d.rangeRestrict w = 0 := Subtype.ext hw
    rw [show (∑ i, w i • V i) = T w from hsum T w]
    change L (p (d.rangeRestrict w)) = _
    rw [h0, map_zero, map_zero]
  · intro m hm i
    change L (p (d.rangeRestrict (Pi.basisFun R σ i))) ∈ m
    rw [← hU]
    exact m.sum_mem (fun j _ => m.smul_of_tower_mem _ (hm j))

lemma taylor_linear (x : σ → R) (f : MvPolynomial σ R) :
    f - C (eval x f) - ∑ i, (eval x (pderiv i f)) • (X i - C (x i))
      ∈ RingHom.ker (eval x) ^ 2 := by
  classical
  let m := RingHom.ker (eval x)
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    convert (m ^ 2).add_mem hf hg using 1
    abel
  | mul_X f j hf =>
    let v := fun i => (X i - C (x i) : MvPolynomial σ R)
    let a := eval x f
    let d := fun i => eval x (pderiv i f)
    have hx : v j ∈ m := by simp [m, v]
    have he : f - C a ∈ m := by simp [a, m]
    have h₁ : (f - C a) * v j ∈ m ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul he hx
    have h₂ := (m ^ 2).mul_mem_left (C (x j)) hf
    have de (i : σ) : eval x (pderiv i (f * X j)) • v i =
        C (x j) * (d i • v i) + if i = j then a • v j else 0 := by
      by_cases hij : i = j
      · subst i
        simp [d, a, smul_eq_C_mul]
        ring
      · simp [pderiv_X_of_ne (Ne.symm hij), hij, d, smul_eq_C_mul]
        ring
    change f * X j - C _ - (∑ i, eval x (pderiv i (f * X j)) • v i) ∈ m ^ 2
    simp_rw [de, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j), map_mul, eval_X, map_mul]
    change C (x j) * (f - C a - ∑ i, d i • v i) ∈ m ^ 2 at h₂
    convert (m ^ 2).add_mem h₁ h₂ using 1
    rw [smul_eq_C_mul, show v j = X j - C (x j) from rfl]
    dsimp only [a]
    ring

end TorusClosure
end

noncomputable section
namespace TorusClosure
open MvPolynomial
universe u v
variable {R K : Type u} [CommRing R] [CommRing K] {σ : Type v}

lemma substitution [Fintype σ] (x : σ → R) (U V : σ → MvPolynomial σ R)
    (hU : ∀ i, U i - (X i - C (x i)) ∈ RingHom.ker (eval x) ^ 2)
    (I : Ideal (MvPolynomial σ R)) (hI : I ≤ RingHom.ker (eval x))
    (hV : ∀ i, V i - U i ∈ I)
    (f : MvPolynomial σ R) (hf : f ∈ I)
    (hv : ∑ i, eval x (pderiv i f) • V i = 0) :
    bind₁ (fun i => X i + (V i - U i)) f ∈ RingHom.ker (eval x) ^ 2 := by
  let m := RingHom.ker (eval x)
  let s := fun i => X i + (V i - U i)
  let t := bind₁ s
  have hs (i : σ) : s i - X i ∈ I := by simpa [s] using hV i
  have ht : m.map t ≤ m := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
    change t g ∈ m
    simpa using m.add_mem (hI (subst_mod I s hs g)) hg
  have hl := Ideal.mem_map_of_mem t (taylor_linear x f)
  rw [Ideal.map_pow] at hl
  replace hl : _ ∈ m ^ 2 := pow_le_pow_left' ht 2 hl
  have h0 : eval x f = 0 := hI hf
  rw [h0, map_zero, sub_zero, map_sub, map_sum] at hl
  have h (i : σ) :
      t (eval x (pderiv i f) • (X i - C (x i))) =
        eval x (pderiv i f) • V i - eval x (pderiv i f) • (U i - (X i - C (x i))) := by
    rw [map_smul, ← smul_sub, map_sub, show t (X i) = s i from bind₁_X_right _ _,
      show t (C (x i)) = C (x i) from t.commutes _]
    dsimp [s]
    congr 1
    abel
  simp_rw [h, Finset.sum_sub_distrib, hv, zero_sub, sub_neg_eq_add] at hl
  have hr : (∑ i, eval x (pderiv i f) • (U i - (X i - C (x i)))) ∈ m ^ 2 :=
    (m ^ 2).sum_mem fun i _ => (m ^ 2).smul_of_tower_mem _ (hU i)
  simpa using (m ^ 2).sub_mem hl hr

lemma exists_substitution [Fintype σ] [IsDomain R] [IsPrincipalIdealRing R]
    (x : σ → R) (U : σ → MvPolynomial σ R)
    (I : Ideal (MvPolynomial σ R)) (hI : I ≤ RingHom.ker (eval x))
    [Module.IsTorsionFree R (MvPolynomial σ R ⧸ I)]
    (hU : ∀ i, U i - (X i - C (x i)) ∈ RingHom.ker (eval x) ^ 2 ⊔ I)
    (hT : ∀ f ∈ I, (∑ i, eval x (pderiv i f) • U i) ∈ I) :
    ∃ s : σ → MvPolynomial σ R, (∀ i, s i - X i ∈ I) ∧
      ∀ f ∈ I, bind₁ s f ∈ RingHom.ker (eval x) ^ 2 := by
  choose a ha b hb hab using fun i => Submodule.mem_sup.mp (hU i)
  let W := fun i => U i - b i
  have hw (i : σ) : W i - (X i - C (x i)) ∈ RingHom.ker (eval x) ^ 2 := by
    dsimp only [W]
    rw [sub_right_comm, ← hab, add_sub_cancel_right]
    exact ha i
  obtain ⟨V, hV, ht, _⟩ := split_coordinates I W
  refine ⟨fun i => X i + (V i - W i), fun i => ?_, fun f hf =>
    substitution x W V hw I hI hV f hf (ht _ ?_)⟩
  · simpa using hV i
  · simp only [W, smul_sub, Finset.sum_sub_distrib]
    exact I.sub_mem (hT f hf) (I.sum_mem fun i _ => I.smul_of_tower_mem _ (hb i))

lemma contraction_after_extension
    (φ : R →+* K) (x : σ → R) (I : Ideal (MvPolynomial σ R))
    (hI : I ≤ RingHom.ker (eval x))
    [Algebra.FormallySmooth K (MvPolynomial σ K ⧸ I.map (map φ))]
    (s : σ → MvPolynomial σ R) (hs : ∀ i, s i - X i ∈ I)
    (hd : ∀ f ∈ I, bind₁ s f ∈ RingHom.ker (eval x) ^ 2) :
    (I.map (map φ)).map (bind₁ fun i => map φ (s i)) ≤
      RingHom.ker (eval <| φ ∘ x) * I.map (map φ) := by
  apply contraction_of_differential _ _ ((Ideal.map_mono hI).trans (vars_map_le φ x))
  · intro i
    simpa using Ideal.mem_map_of_mem (map φ) (hs i)
  · change I.map (map φ) ≤ (RingHom.ker (eval <| φ ∘ x) ^ 2).comap
      (bind₁ fun i => map φ (s i))
    refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, ← map_bind₁]
    have he := Ideal.mem_map_of_mem (map φ) (hd f hf)
    rw [Ideal.map_pow] at he
    exact pow_le_pow_left' (vars_map_le φ x) 2 he

end TorusClosure
end

noncomputable section
namespace TorusClosure
open OMA.S_mo_263319 MvPolynomial TensorProduct
universe u
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {n : ℕ}

lemma eval_universal (I : Ideal (Coord n R)) (f : Coord n R) :
    eval₂ (algebraMap R (Coord n R ⧸ I)) (fun ij => (Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j))) ij.1 ij.2) f =
      Ideal.Quotient.mk I f := by
  have h : eval₂Hom (algebraMap R (Coord n R ⧸ I)) (fun ij => (Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j))) ij.1 ij.2) =
      Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C]
      rfl
    · intro i
      rw [eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h f

lemma eval_after_universal {D : Type u} [CommRing D] [Algebra R D]
    (I : Ideal (Coord n R)) (f : Coord n R) (r : (Coord n R ⧸ I) →ₐ[R] D) :
    r (Ideal.Quotient.mk I f) =
    eval₂ (algebraMap R D) (fun ij => (((Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j)))).map r) ij.1 ij.2) f := by
  rw [← eval_universal]
  have e := eval₂_comp_left r.toRingHom (algebraMap R (Coord n R ⧸ I))
    (fun ij => (Matrix.of fun (i j : Fin n) => Ideal.Quotient.mk I (X (i,j))) ij.1 ij.2) f
  rw [show r.toRingHom.comp _ = _ from r.comp_algebraMap] at e
  exact e

lemma embed_flat (h : Function.Injective (algebraMap R K))
    (A : Type u) [CommRing A] [Algebra R A] [Module.Flat R A] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra K B)
      (_ : IsScalarTower R K B) (r : A →ₐ[R] B), Function.Injective r := by
  exact ⟨K ⊗[R] A, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.TensorProduct.includeRight, Algebra.TensorProduct.includeRight_injective h⟩

lemma mem_of_extension (h : Function.Injective (algebraMap R K))
    (I : Ideal (Coord n R)) [Module.Flat R (Coord n R ⧸ I)] (f : Coord n R)
    (hf : map (algebraMap R K) f ∈ I.map (map (algebraMap R K))) :
    f ∈ I := by
  obtain ⟨B, _, _, _, _, r, hi⟩ := embed_flat h (Coord n R ⧸ I)
  have he := points_hom (D := B) I r (universal_mem I)
  rw [IsScalarTower.algebraMap_eq R K B, ← points_extend] at he
  have hz := he _ hf
  rw [eval₂_map, ← IsScalarTower.algebraMap_eq R K B] at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  rw [map_zero]
  exact (eval_after_universal (D := B) I f r).trans hz

lemma vanish [IsAlgClosed K] (h : Function.Injective (algebraMap R K))
    (I : Ideal (Coord n R)) [Module.Flat R (Coord n R ⧸ I)]
    (hI : (I.map (map (algebraMap R K))).IsRadical)
    (f : Coord n R)
    (hf : ∀ x ∈ points I (algebraMap R K),
      eval₂ (algebraMap R K) (fun ij => x ij.1 ij.2) f = 0) : f ∈ I := by
  apply mem_of_extension h I
  rw [← hI.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  let x : Mat n K := Matrix.of fun i j => z (i,j)
  have hx : x ∈ points I (algebraMap R K) := by
    rw [← RingHom.id_comp (algebraMap R K), ← points_extend]
    exact mem_zeroLocus_iff.mp hz
  rw [aeval_eq_eval, eval_map]
  exact hf x hx

lemma from_tangent [IsAlgClosed K] (h : Function.Injective (algebraMap R K))
    (I : Ideal (Coord n R)) [Module.Flat R (Coord n R ⧸ I)]
    (hI : (I.map (map (algebraMap R K))).IsRadical)
    (U : Fin n × Fin n → Coord n R)
    (hU : ∀ x ∈ points I (algebraMap R K), Tangent (points I (algebraMap R K))
      (Matrix.of fun i j => eval₂ (algebraMap R K) (fun ab => x ab.1 ab.2) (U (i,j))))
    (f : Coord n R) (hf : f ∈ I) :
    (∑ i, (eval fun ab => (1 : Mat n R) ab.1 ab.2) (pderiv i f) • U i) ∈ I := by
  apply vanish h I hI
  intro x hx
  have h' := hU x hx (map (algebraMap R K) f) (fun y hy => by
    rw [eval_map]
    exact hy f hf)
  have hv : (fun ab : Fin n × Fin n => (1 : Mat n K) ab.1 ab.2) =
      (algebraMap R K) ∘ (fun ab => (1 : Mat n R) ab.1 ab.2) := by
    funext ab
    exact congrArg (fun M => M ab.1 ab.2)
      (Matrix.map_one (n := Fin n) (algebraMap R K) (map_zero _) (map_one _)).symm
  change eval₂Hom (algebraMap R K) (fun ab : Fin n × Fin n => x ab.1 ab.2) _ = 0
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  rw [smul_eq_C_mul, map_mul, eval₂Hom_C, pderiv_map, hv, eval_specialize, mul_comm]
  rfl

end TorusClosure
end

noncomputable section
namespace TorusClosure
open OMA.S_mo_263319 MvPolynomial IsLocalRing
universe u
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {n : ℕ}

lemma identity_section (h : Function.Injective (algebraMap R K))
    (I : Ideal (Coord n R)) (hg : (1 : Mat n K) ∈ points I (algebraMap R K)) :
    I ≤ RingHom.ker (eval fun ij => (1 : Mat n R) ij.1 ij.2) := by
  intro f hf
  rw [RingHom.mem_ker]
  apply h
  rw [map_zero, ← eval_specialize, eval_map]
  have e := Matrix.map_one (n := Fin n) (algebraMap R K) (map_zero _) (map_one _)
  change eval₂ (algebraMap R K) (fun ij => (Matrix.map (1 : Mat n R) (algebraMap R K)) ij.1 ij.2) f = 0
  rw [e]
  exact hg f hf

variable [IsDomain R] [IsDiscreteValuationRing R] [IsAlgClosed K]

lemma special_reduced (h : Function.Injective (algebraMap R K))
    (I : Ideal (Coord n R)) [Module.Flat R (Coord n R ⧸ I)]
    (hI : (I.map (map (algebraMap R K))).IsRadical)
    (hG : GroupLaw (points I (algebraMap R K)))
    (hS : Algebra.Smooth K (Coord n K ⧸ I.map (map (algebraMap R K))))
    (U : Fin n × Fin n → Coord n R)
    (h0 : ∀ i, U i - (X i - C ((1 : Mat n R) i.1 i.2)) ∈
      RingHom.ker (eval fun ij => (1 : Mat n R) ij.1 ij.2) ^ 2 ⊔ I)
    (hU : ∀ x ∈ points I (algebraMap R K), Tangent (points I (algebraMap R K))
      (Matrix.of fun i j => eval₂ (algebraMap R K) (fun ab => x ab.1 ab.2) (U (i,j)))) :
    let J := I.map (map (residue R))
    ∀ f ∈ J.radical, ∃ a : Coord n (ResidueField R),
      (eval fun ij => (1 : Mat n (ResidueField R)) ij.1 ij.2) a ≠ 0 ∧ a * f ∈ J := by
  let x := fun ij : Fin n × Fin n => (1 : Mat n R) ij.1 ij.2
  have hx := identity_section h I hG.1
  obtain ⟨s, hs, hd⟩ := exists_substitution x U I hx h0 (from_tangent h I hI U hU)
  have he : (residue R) ∘ x = (fun ij => (1 : Mat n (ResidueField R)) ij.1 ij.2) := by
    funext ij
    exact congrArg (fun M => M ij.1 ij.2)
      (Matrix.map_one (n := Fin n) (residue R) (map_zero _) (map_one _))
  intro J f hf
  have hz := reduced_at_section _ h (residue R) x s I _ le_rfl
    ((Ideal.map_mono hx).trans (vars_map_le _ x)) hs
    (contraction_after_extension (algebraMap R K) x I hx s hs hd) f hf
  rw [he] at hz
  exact hz

lemma smooth_criterion [IsAlgClosed (ResidueField R)] (h : Function.Injective (algebraMap R K))
    (I : Ideal (Coord n R)) [Module.Flat R (Coord n R ⧸ I)]
    (hI : (I.map (map (algebraMap R K))).IsRadical)
    (hG : GroupLaw (points I (algebraMap R K)))
    (U : Fin n × Fin n → Coord n R)
    (h0 : ∀ i, U i - (X i - C ((1 : Mat n R) i.1 i.2)) ∈
      RingHom.ker (eval fun ij => (1 : Mat n R) ij.1 ij.2) ^ 2 ⊔ I)
    (hU : ∀ x ∈ points I (algebraMap R K), Tangent (points I (algebraMap R K))
      (Matrix.of fun i j => eval₂ (algebraMap R K) (fun ab => x ab.1 ab.2) (U (i,j)))) :
    Algebra.Smooth R (Coord n R ⧸ I) := by
  have hg : GroupLaw (points (I.map (map (algebraMap R K))) (RingHom.id K)) := by
    rwa [points_extend, RingHom.id_comp]
  have hs := smooth_reduced_group _ hI hg
  have ht (D : Type u) [CommRing D] [Algebra K D] :
      GroupLaw (points I ((algebraMap K D).comp (algebraMap R K))) := by
    rw [← points_extend]
    exact reduced_group _ hI hg
  exact two_fibers h I hs (special_smooth I (fun _ _ _ => flat_group I h ht)
    (special_reduced h I hI hG hs U h0 hU))

end TorusClosure
end

noncomputable section
namespace TorusClosure
open OMA.S_mo_263319
universe u
variable {n : ℕ} {K : Type u} [Field K]

lemma torus_conjugation {S : Set (Mat n K)} (h : Torus S)
    (t : Mat n K) (ht : t ∈ S) (x : Mat n K) (hx : x ∈ S) :
    t * x * t.adjugate = x := by
  obtain ⟨B, d, hB⟩ := h.2.2
  have he : (B * t * B.adjugate) * (B * x * B.adjugate) =
      (B * x * B.adjugate) * (B * t * B.adjugate) := by
    rw [← (hB _ ht).diagonal_diag, ← (hB _ hx).diagonal_diag]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp [mul_comm]
  have hc := congrArg (fun z => B.adjugate * z * B) he
  have hh (a b : Mat n K) :
      B.adjugate * (B * a * B.adjugate * (B * b * B.adjugate)) * B =
        (B.det ^ 3) • (a * b) := by
    simp only [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
    rw [mul_assoc _ B.adjugate B, Matrix.adjugate_mul]
    simp only [Matrix.mul_smul, mul_one]
    rw [mul_assoc _ B.adjugate B, Matrix.adjugate_mul]
    simp [smul_smul, pow_succ, mul_assoc]
  rw [hh, hh] at hc
  have he' : t * x = x * t := by
    ext i j
    exact mul_left_cancel₀ (pow_ne_zero 3 d) (congrArg (fun M => M i j) hc)
  rw [he', mul_assoc, Matrix.mul_adjugate, (h.1.2.1 _ ht).1, one_smul, mul_one]

end TorusClosure
end

noncomputable section
namespace TorusSmall
open Filter
universe u v w
variable {D : Type u}

/-- A filter on countable subsets supporting simultaneous choices over the
selected parameters. Constructed by closing under countable witnesses. -/
lemma small_filter (D : Type u) :
    ∃ F : Filter (Set D), F.NeBot ∧ (∀ᶠ s in F, s.Countable) ∧
      (∀ x : D, ∀ᶠ s in F, x ∈ s) ∧
      (∀ P : ℕ → Set D → Prop, (∀ n, ∀ᶠ s in F, P n s) → ∀ᶠ s in F, ∀ n, P n s) ∧
      (∀ P : D → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ x ∈ s, P x s) := by
  let F : Filter (Set D) :=
    { sets := {P | ∃ f : Set D → Set D, (∀ s, s.Countable → (f s).Countable) ∧
        ∀ z : ℕ → Set D, Monotone z → (∀ n, f (z n) ⊆ z (n+1)) →
          (⋃ n, z n).Countable → ⋃ n, z n ∈ P}
      univ_sets := ⟨id,fun _ h => h,fun _ _ _ _ => trivial⟩
      sets_of_superset := by
        rintro _ _ ⟨f,hf,h⟩ le
        exact ⟨f,hf,fun z hz h' hc => le (h z hz h' hc)⟩
      inter_sets := by
        rintro _ _ ⟨f,hf,h⟩ ⟨g,hg,h'⟩
        refine ⟨fun s => f s ∪ g s,fun s hs => (hf s hs).union (hg s hs),?_⟩
        intro z hz hc hu
        exact ⟨h z hz (fun n => Set.Subset.trans Set.subset_union_left (hc n)) hu,
          h' z hz (fun n => Set.Subset.trans Set.subset_union_right (hc n)) hu⟩ }
  refine ⟨F, ?_, ⟨id, fun _ h => h, fun _ _ _ h => h⟩, ?_, ?_, ?_⟩
  · rw [Filter.neBot_iff]
    intro hb
    have hm : (∅ : Set (Set D)) ∈ F := by rw [hb]; exact Filter.mem_bot
    obtain ⟨f,hf,h⟩ := hm
    let z : ℕ → Set D := Nat.rec ∅ (fun _ s => s ∪ f s)
    have hz : Monotone z := monotone_nat_of_le_succ fun _ => Set.subset_union_left
    have hc : ∀ n, (z n).Countable := by
      intro n
      induction n with
      | zero => exact Set.countable_empty
      | succ n ih => exact ih.union (hf _ ih)
    exact h z hz (fun _ => Set.subset_union_right) (Set.countable_iUnion hc)
  · intro x
    exact ⟨fun _ => {x},fun _ _ => Set.countable_singleton x,
      fun z _ hz _ => Set.mem_iUnion.mpr ⟨1,hz 0 rfl⟩⟩
  · intro P h
    have hv (i : ℕ) : ∃ f : Set D → Set D, (∀ s, s.Countable → (f s).Countable) ∧
        ∀ z : ℕ → Set D, Monotone z → (∀ n, f (z n) ⊆ z (n+1)) →
          (⋃ n, z n).Countable → P i (⋃ n, z n) := h i
    choose f hf hi using hv
    refine ⟨fun s => ⋃ i, f i s,fun s hs => Set.countable_iUnion fun i => hf i s hs,?_⟩
    intro z hz hc hu i
    exact hi i z hz (fun n => (Set.subset_iUnion _ i).trans (hc n)) hu
  · intro P h
    have hv (x : D) : ∃ f : Set D → Set D, (∀ s, s.Countable → (f s).Countable) ∧
        ∀ z : ℕ → Set D, Monotone z → (∀ n, f (z n) ⊆ z (n+1)) →
          (⋃ n, z n).Countable → P x (⋃ n, z n) := h x
    choose f hf hi using hv
    refine ⟨fun s => ⋃ x ∈ s, f x s,fun s hs => hs.biUnion fun x _ => hf x s hs,?_⟩
    intro z hz hc hu x hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    have he : (⋃ m, z (n+m)) = ⋃ m, z m := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun m => Set.subset_iUnion z (n+m)) ?_
      exact Set.iUnion_subset fun m =>
        (hz (Nat.le_add_left m n)).trans (Set.subset_iUnion (fun j => z (n+j)) m)
    rw [← he]
    refine hi x (fun m => z (n+m)) (fun _ _ h => hz (Nat.add_le_add_left h _)) ?_ (he.symm ▸ hu)
    intro m y hy
    exact hc (n+m) (Set.mem_iUnion₂.mpr ⟨x,hz (Nat.le_add_right n m) hn,hy⟩)

variable {ι : Type v} {F : Filter ι} {X : Type u}

lemma all_small
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    {α : Type w} [Countable α] {P : α → ι → Prop}
    (h : ∀ x, ∀ᶠ i in F, P x i) : ∀ᶠ i in F, ∀ x, P x i := by
  cases isEmpty_or_nonempty α with
  | inl h => exact Eventually.of_forall fun _ x => (h.false x).elim
  | inr h' =>
    obtain ⟨f,hf⟩ := exists_surjective_nat α
    exact (hω (fun n => P (f n)) (fun n => h _)).mono fun _ hp x => by
      obtain ⟨n,rfl⟩ := hf x
      exact hp n

lemma eventually_choose [F.NeBot] {B : Type w} {p : ι → B → Prop}
    (h : ∀ᶠ i in F, ∃ b, p i b) : ∃ f : ι → B, ∀ᶠ i in F, p i (f i) := by
  classical
  obtain ⟨i,b,_⟩ := h.exists
  let f := fun i => if t : ∃ y, p i y then t.choose else b
  exact ⟨f,h.mono fun i hi => by simp only [f,dif_pos hi];exact hi.choose_spec⟩

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter
open MvPolynomial OMA.S_mo_263319
universe u v w z
variable {ι : Type v} {F : Filter ι} {X : Type u} {Y : ι → Type w} {σ : Type z}
    {f : (i : ι) → Y i → X}

lemma diag_pi
    (hd : ∀ P : X → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (f i y) i)
    [Finite σ] {P : (σ → X) → ι → Prop}
    (h : ∀ x, ∀ᶠ i in F, P x i) :
    ∀ᶠ i in F, ∀ y : σ → Y i, P (f i ∘ y) i := by
  classical
  suffices aux : ∀ n : ℕ, ∀ Q : (Fin n → X) → ι → Prop, (∀ x, ∀ᶠ i in F, Q x i) →
      ∀ᶠ i in F, ∀ y : Fin n → Y i, Q (f i ∘ y) i by
    let e := Finite.equivFin σ
    filter_upwards [aux _ (fun x => P (x ∘ e)) (fun x => h _)] with i hi y
    simpa [Function.comp_def] using hi (y ∘ e.symm)
  intro n
  induction n with
  | zero =>
    intro Q hQ
    filter_upwards [hQ Fin.elim0] with i hi y
    rwa [Subsingleton.elim (f i ∘ y) Fin.elim0]
  | succ n ih =>
    intro Q hQ
    have hh (x : X) := ih (fun a => Q (Fin.cons x a)) (fun _ => hQ _)
    filter_upwards [hd _ hh] with i hi y
    have he : Fin.cons (f i (y 0)) (f i ∘ (fun j => y j.succ)) = f i ∘ y := by
      funext j
      cases j using Fin.cases <;> simp [Function.comp_def]
    exact he ▸ hi (y 0) (fun j => y j.succ)

lemma in_pi
    (hin : ∀ x, ∀ᶠ i in F, x ∈ Set.range (f i))
    [Finite σ] (x : σ → X) :
    ∀ᶠ i in F, x ∈ Set.range (fun y : σ → Y i => f i ∘ y) := by
  filter_upwards [eventually_all.mpr (fun j => hin (x j))] with i hi
  choose y hy using hi
  exact ⟨y, funext hy⟩

variable {R : Type u} [CommRing R] {A : ι → Type w} [∀ i, CommRing (A i)]
    {r : ∀ i, A i →+* R}

lemma in_matrix
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    {n : ℕ} (x : Mat n R) :
    ∀ᶠ i in F, ∃ y : Mat n (A i), y.map (r i) = x := by
  filter_upwards [in_pi (f := fun i => r i) hr
    (fun ij : Fin n × Fin n => x ij.1 ij.2)] with i hi
  obtain ⟨y,hy⟩ := hi
  exact ⟨Matrix.of fun a b => y (a,b), Matrix.ext fun a b => congrFun hy (a,b)⟩

lemma diag_matrix
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {n : ℕ} {P : Mat n R → ι → Prop} (h : ∀ x, ∀ᶠ i in F, P x i) :
    ∀ᶠ i in F, ∀ y : Mat n (A i), P (y.map (r i)) i := by
  have hh (x : Fin n × Fin n → R) := h (Matrix.of fun a b => x (a,b))
  filter_upwards [diag_pi (f := fun i => r i) dr hh] with i hi y
  exact hi (fun ij => y ij.1 ij.2)

lemma in_poly
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    {τ : Type} (p : MvPolynomial τ R) :
    ∀ᶠ i in F, ∃ q : MvPolynomial τ (A i), MvPolynomial.map (r i) q = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [hr a] with i hi
    obtain ⟨b, rfl⟩ := hi
    exact ⟨C b, map_C _ _⟩
  | add a b ha hb =>
    filter_upwards [ha,hb] with i ha hb
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | mul_X a j ha =>
    filter_upwards [ha] with i ha
    obtain ⟨a', rfl⟩ := ha
    exact ⟨a' * X j, by rw [map_mul, map_X]⟩

lemma diag_poly
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {τ : Type} [Countable τ] {P : MvPolynomial τ R → ι → Prop}
    (h : ∀ p, ∀ᶠ i in F, P p i) :
    ∀ᶠ i in F, ∀ q : MvPolynomial τ (A i), P (MvPolynomial.map (r i) q) i := by
  classical
  have aux (s : Finset (τ →₀ ℕ)) :
      ∀ᶠ i in F, ∀ q : MvPolynomial τ (A i),
        P (MvPolynomial.map (r i) (∑ a ∈ s, monomial a (coeff a q))) i := by
    have hh (x : s → R) := h (∑ a : s, monomial a.val (x a))
    filter_upwards [diag_pi (f := fun i => r i) dr hh] with i hi q
    rw [map_sum, ← Finset.sum_attach]
    simpa [Function.comp_def, map_monomial] using hi (fun a => coeff a.val q)
  filter_upwards [all_small hω aux] with i hi q
  simpa only [support_sum_monomial_coeff] using hi q.support q

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
open MvPolynomial OMA.S_mo_263319
universe u v
variable {ι : Type v} {F : Filter ι} {n : ℕ}
    {K : Type u} [Field K] {E : ι → Type} [∀ i, Field (E i)]
    {r : ∀ i, E i →+* K}

lemma diag_ideals
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {P : Ideal (Coord n K) → ι → Prop}
    (h : ∀ p, ∀ᶠ i in F, P p i) :
    ∀ᶠ i in F, ∀ I : Ideal (Coord n (E i)), P (I.map (map (r i))) i := by
  have aux (m : ℕ) : ∀ᶠ i in F, ∀ f : Fin m → Coord n (E i),
      P (Ideal.span (Set.range (map (r i) ∘ f))) i :=
    diag_pi (f := fun i => map (σ := Fin n × Fin n) (r i)) (fun _ => diag_poly hω dr)
      (fun f => h (Ideal.span (Set.range f)))
  filter_upwards [all_small hω aux] with i hi I
  obtain ⟨m,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  change Ideal.span (Set.range f) = I at hf
  rw [← hf, Ideal.map_span, ← Set.range_comp]
  exact hi m f

lemma extension_eval {L : Type} [Field L] (j : L →+* K)
    (x : Mat n L) (f : Coord n L) :
    (eval fun ab => (x.map j) ab.1 ab.2) (map j f) =
      j ((eval fun ab => x ab.1 ab.2) f) := by
  rw [eval_map]
  exact (eval₂_comp_left j (RingHom.id L) (fun ab => x ab.1 ab.2) f).symm

lemma extension_points {L : Type} [Field L] (j : L →+* K)
    (x : Mat n L) (I : Ideal (Coord n L)) :
    x.map j ∈ points (I.map (map j)) (RingHom.id K) ↔ x ∈ points I (RingHom.id L) := by
  change I.map (map j) ≤ RingHom.ker (eval fun ab => (x.map j) ab.1 ab.2) ↔
    I ≤ RingHom.ker (eval fun ab => x ab.1 ab.2)
  rw [Ideal.map_le_iff_le_comap]
  apply iff_of_eq
  congr 1
  ext f
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, extension_eval,
    map_eq_zero_iff _ j.injective]

lemma reflect_mem {L : Type} [Field L] [IsAlgClosed L] (j : L →+* K)
    (I : Ideal (Coord n L)) (hI : I.IsPrime) (p : Coord n L)
    (hp : map j p ∈ I.map (map j)) : p ∈ I := by
  rw [← hI.isRadical.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := L)]
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  let x : Mat n L := Matrix.of fun a b => z (a,b)
  have hx : x ∈ points I (RingHom.id L) := mem_zeroLocus_iff.mp hz
  have hh := (extension_points j x I).mpr hx _ hp
  change (eval fun ab => (x.map j) ab.1 ab.2) (map j p) = 0 at hh
  rw [extension_eval, map_eq_zero_iff _ j.injective] at hh
  exact hh

lemma preserve_prime
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (ha : ∀ᶠ i in F, IsAlgClosed (E i))
    :
    ∀ᶠ i in F, ∀ I : Ideal (Coord n (E i)), I.IsPrime → (I.map (map (r i))).IsPrime := by
  have aux (J : Ideal (Coord n K)) :
      ∀ᶠ i in F, ∀ I : Ideal (Coord n (E i)), I.IsPrime → J = I.map (map (r i)) → J.IsPrime := by
    by_cases hJ : J.IsPrime
    · exact Eventually.of_forall fun _ _ _ _ => hJ
    by_cases ht : J = ⊤
    · filter_upwards [ha] with i hi I hI he
      have h1 : map (r i) (1 : Coord n (E i)) ∈ I.map (map (r i)) := by
        rw [← he, ht]
        exact Submodule.mem_top
      exact (hI.ne_top (I.eq_top_iff_one.mpr (reflect_mem _ _ hI _ h1))).elim
    obtain ⟨p,q,hpq,hp,hq⟩ : ∃ p q, p*q ∈ J ∧ p ∉ J ∧ q ∉ J := by
      by_contra! hh
      exact hJ ⟨ht,fun {p q} h => or_iff_not_imp_left.mpr (hh p q h)⟩
    filter_upwards [ha, in_poly hr p, in_poly hr q] with i hi hp' hq' I hI he
    obtain ⟨a,rfl⟩ := hp'
    obtain ⟨b,rfl⟩ := hq'
    subst J
    rw [← map_mul] at hpq
    rcases hI.mem_or_mem (reflect_mem _ _ hI _ hpq) with h|h
    · exact (hp (Ideal.mem_map_of_mem _ h)).elim
    · exact (hq (Ideal.mem_map_of_mem _ h)).elim
  filter_upwards [diag_ideals hω dr aux] with i hi I hI
  exact hi I I hI rfl

lemma restrict_irreducible
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {G : Set (Mat n K)} (h : IrreducibleSet G) :
    ∀ᶠ i in F, IrreducibleSet {x : Mat n (E i) | x.map (r i) ∈ G} := by
  obtain ⟨J,hJ,rfl⟩ := h
  have hx (x : Mat n K) : ∀ᶠ i in F, (∀ g : Coord n (E i), map (r i) g ∈ J →
      (eval fun ab => x ab.1 ab.2) (map (r i) g) = 0) → x ∈ points J (RingHom.id K) := by
    by_cases hh : x ∈ points J (RingHom.id K)
    · exact Eventually.of_forall fun _ _ => hh
    change ¬ ∀ g ∈ J, (eval fun ab => x ab.1 ab.2) g = 0 at hh
    push Not at hh
    obtain ⟨g,hg,he⟩ := hh
    filter_upwards [in_poly hr g] with i hi h
    obtain ⟨f,rfl⟩ := hi
    exact (he (h _ hg)).elim
  filter_upwards [diag_matrix dr hx] with i hi
  refine ⟨J.comap (map (r i)), Ideal.comap_isPrime _ _, ?_⟩
  ext x
  constructor
  · intro h g hg
    have hz : (eval fun ab => (x.map (r i)) ab.1 ab.2) (map (r i) g) = 0 := h _ hg
    rw [extension_eval, map_eq_zero_iff _ (r i).injective] at hz
    exact hz
  · intro h
    apply hi x
    intro g hg
    rw [extension_eval, map_eq_zero_iff _ (r i).injective]
    exact h _ hg

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
open MvPolynomial OMA.S_mo_263319
universe u v
variable {ι : Type v} {F : Filter ι} {n : ℕ}
    {K : Type u} [Field K] {E : ι → Type} [∀ i, Field (E i)]
    {r : ∀ i, E i →+* K}

lemma lift_irreducible
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (ha : ∀ᶠ i in F, IsAlgClosed (E i))
    {P : Set (Mat n K) → ι → Prop}
    (h : ∀ S, ∀ᶠ i in F, P S i) :
    ∀ᶠ i in F, ∀ U : Set (Mat n (E i)), IrreducibleSet U →
      ∃ S, IrreducibleSet S ∧ U = {x | x.map (r i) ∈ S} ∧ P S i := by
  have hh (I : Ideal (Coord n K)) := h (points I (RingHom.id K))
  filter_upwards [diag_ideals hω dr hh, preserve_prime (n := n) hω hr dr ha] with i hi hp U hu
  obtain ⟨J,hJ,rfl⟩ := hu
  exact ⟨_, ⟨_,hp J hJ,rfl⟩, Set.ext fun x => (extension_points (r i) x J).symm, hi J⟩

lemma test_points
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (P : Mat n K → Prop) :
    ∀ᶠ i in F, (∀ x : Mat n (E i), P (x.map (r i))) → ∀ x, P x := by
  by_cases h : ∀ x, P x
  · exact Eventually.of_forall fun _ _ => h
  push Not at h
  obtain ⟨x,hx⟩ := h
  filter_upwards [in_matrix hr x] with i hi g
  obtain ⟨y,rfl⟩ := hi
  exact (hx (g y)).elim

lemma test_pairs
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (P : Mat n K → Mat n K → Prop) :
    ∀ᶠ i in F, (∀ x y : Mat n (E i), P (x.map (r i)) (y.map (r i))) → ∀ x y, P x y := by
  by_cases h : ∀ x y, P x y
  · exact Eventually.of_forall fun _ _ => h
  push Not at h
  obtain ⟨x,y,hx⟩ := h
  filter_upwards [in_matrix hr x, in_matrix hr y] with i hi hj g
  obtain ⟨x',rfl⟩ := hi
  obtain ⟨y',rfl⟩ := hj
  exact (hx (g x' y')).elim

lemma mat_inj {L : Type} [Field L] (f : L →+* K) {x y : Mat n L}
    (h : x.map f = y.map f) : x = y := by
  ext a b
  exact f.injective (congrArg (fun z => z a b) h)

lemma restrict_group {L : Type} [Field L] (f : L →+* K) {G : Set (Mat n K)}
    (h : GroupLaw G) : GroupLaw {x : Mat n L | x.map f ∈ G} := by
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.map (1 : Mat n L) f ∈ G
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h.1
  · intro x hx
    obtain ⟨d, ha⟩ := h.2.1 _ hx
    constructor
    · apply f.injective
      rw [RingHom.map_det, map_one]
      exact d
    · change f.mapMatrix x.adjugate ∈ G
      rw [RingHom.map_adjugate]
      exact ha
  · intro x hx y hy
    change (x*y).map f ∈ G
    rw [Matrix.map_mul (f := f)]
    exact h.2.2 _ hx _ hy

lemma lift_group
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (G : Set (Mat n K)) :
    ∀ᶠ i in F, GroupLaw {x : Mat n (E i) | x.map (r i) ∈ G} → GroupLaw G := by
  filter_upwards [test_points hr (fun x => x ∈ G → x.det = 1 ∧ x.adjugate ∈ G),
    test_pairs hr (fun x y => x ∈ G → y ∈ G → x * y ∈ G)] with i hu hv h
  refine ⟨?_,hu ?_,fun x hx y hy => hv ?_ x y hx hy⟩
  · simpa using (show Matrix.map (1 : Mat n (E i)) (r i) ∈ G from h.1)
  · intro x hx
    obtain ⟨d,a⟩ := h.2.1 x hx
    change (r i).mapMatrix x.adjugate ∈ G at a
    rw [RingHom.map_adjugate] at a
    exact ⟨((r i).map_det x).symm.trans ((congrArg (r i) d).trans (map_one _)),a⟩
  · intro a b ha hb
    rw [← Matrix.map_mul (f := r i)]
    exact h.2.2 a ha b hb

lemma lift_subset
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (S T : Set (Mat n K)) :
    ∀ᶠ i in F, {x : Mat n (E i) | x.map (r i) ∈ S} ⊆ {x | x.map (r i) ∈ T} → S ⊆ T := by
  filter_upwards [test_points hr (fun x => x ∈ S → x ∈ T)] with i hi h x hx
  exact hi (fun _ hx => h hx) x hx

lemma restrict_reductive
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (ha : ∀ᶠ i in F, IsAlgClosed (E i))
    {G : Set (Mat n K)} (h : ReductiveFiber G) :
    ∀ᶠ i in F, ReductiveFiber {x : Mat n (E i) | x.map (r i) ∈ G} := by
  have aux (S : Set (Mat n K)) :
      ∀ᶠ i in F, IrreducibleSet S →
        let H := {x : Mat n (E i) | x.map (r i) ∈ G}
        let U := {x : Mat n (E i) | x.map (r i) ∈ S}
        U ⊆ H → GroupLaw U →
        (∀ g ∈ H, ∀ x ∈ U, g * x * g.adjugate ∈ U) →
        (∀ x ∈ U, IsNilpotent (x - 1)) → ∀ x ∈ U, x = 1 := by
    filter_upwards [lift_group hr S, lift_subset hr S G,
      test_pairs hr (fun g x => g ∈ G → x ∈ S → g * x * g.adjugate ∈ S),
      test_points hr (fun x => x ∈ S → IsNilpotent (x - 1))] with i hg hs hn hu
    intro hS H U le law nor uni x hx
    have hnor : ∀ g ∈ G, ∀ y ∈ S, g * y * g.adjugate ∈ S := by
      intro g hG y hy
      refine hn ?_ g y hG hy
      intro a b ha hb
      have he : (r i).mapMatrix (a*b*a.adjugate) ∈ S := nor a ha b hb
      rw [map_mul, map_mul, RingHom.map_adjugate] at he
      exact he
    have huni : ∀ y ∈ S, IsNilpotent (y-1) := by
      apply hu
      intro y hy
      have he := (uni y hy).map (r i).mapMatrix
      rw [map_sub, map_one] at he
      exact he
    apply mat_inj (r i)
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h.2 S (hs le) (hg law) hS hnor huni _ hx
  filter_upwards [restrict_irreducible hr dr h.1, lift_irreducible hω hr dr ha aux] with i hi hj
  refine ⟨hi,fun U le law ir => ?_⟩
  obtain ⟨S,hS,rfl,hs⟩ := hj U ir
  exact hs hS le law

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
open MvPolynomial OMA.S_mo_263319
universe u v
variable {ι : Type v} {F : Filter ι} {n : ℕ}
    {K : Type u} [Field K] {E : ι → Type} [∀ i, Field (E i)]
    {r : ∀ i, E i →+* K}

lemma diag_map {L : Type} [Field L] (j : L →+* K) (B x : Mat n L) :
    (B.map j * x.map j * (B.map j).adjugate).IsDiag ↔
    (B * x * B.adjugate).IsDiag := by
  change (j.mapMatrix B * j.mapMatrix x * (j.mapMatrix B).adjugate).IsDiag ↔ _
  rw [← RingHom.map_adjugate, ← map_mul, ← map_mul]
  constructor
  · intro h a b hab
    exact (map_eq_zero_iff j j.injective).mp (h hab)
  · intro h a b hab
    exact (map_eq_zero_iff j j.injective).mpr (h hab)

lemma restrict_torus
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {S : Set (Mat n K)} (h : Torus S) :
    ∀ᶠ i in F, Torus {x : Mat n (E i) | x.map (r i) ∈ S} := by
  obtain ⟨B,d,hB⟩ := h.2.2
  filter_upwards [restrict_irreducible hr dr h.2.1, in_matrix hr B] with i hi hj
  obtain ⟨b,rfl⟩ := hj
  refine ⟨restrict_group (r i) h.1,hi,b,?_,fun x hx => (diag_map (r i) b x).mp (hB _ hx)⟩
  intro e
  exact d (((r i).map_det b).symm.trans ((congrArg (r i) e).trans (map_zero _)))

lemma lift_torus
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (S : Set (Mat n K)) :
    ∀ᶠ i in F, IrreducibleSet S → Torus {x : Mat n (E i) | x.map (r i) ∈ S} → Torus S := by
  have h (B : Mat n K) := test_points hr (fun x => x ∈ S → (B*x*B.adjugate).IsDiag)
  filter_upwards [lift_group hr S, diag_matrix dr h] with i hi hj ir ht
  obtain ⟨b,d,hb⟩ := ht.2.2
  refine ⟨hi ht.1,ir,b.map (r i),?_,hj b (fun x hx => (diag_map _ _ _).mpr (hb x hx))⟩
  change ((r i).mapMatrix b).det ≠ 0
  rwa [← RingHom.map_det, map_ne_zero_iff _ (r i).injective]

lemma restrict_maximal
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (ha : ∀ᶠ i in F, IsAlgClosed (E i))
    {G S : Set (Mat n K)} (h : MaxTorus G S) :
    ∀ᶠ i in F, MaxTorus {x : Mat n (E i) | x.map (r i) ∈ G} {x | x.map (r i) ∈ S} := by
  have aux (U : Set (Mat n K)) :
      ∀ᶠ i in F, IrreducibleSet U →
        Torus {x : Mat n (E i) | x.map (r i) ∈ U} →
        {x : Mat n (E i) | x.map (r i) ∈ S} ⊆ {x | x.map (r i) ∈ U} →
        {x : Mat n (E i) | x.map (r i) ∈ U} ⊆ {x | x.map (r i) ∈ G} → U ⊆ S := by
    filter_upwards [lift_torus hr dr U, lift_subset hr S U, lift_subset hr U G] with i ht hs hg
    exact fun ir t a b => h.2.2 U (ht ir t) (hs a) (hg b)
  filter_upwards [restrict_torus hr dr h.2.1, lift_irreducible hω hr dr ha aux] with i ht hu
  refine ⟨fun _ hx => h.1 hx, ht, ?_⟩
  intro U t a b
  obtain ⟨T,hT,rfl,hh⟩ := hu U t.2.1
  exact fun _ hx => hh hT t a b hx

lemma tangent_eval {L : Type} [Field L] (j : L →+* K) (x : Mat n L) (p : Coord n L) :
    (∑ ab : Fin n × Fin n, (x.map j) ab.1 ab.2 *
       (eval fun cd => (1 : Mat n K) cd.1 cd.2) (pderiv ab (map j p))) =
    j (∑ ab : Fin n × Fin n, x ab.1 ab.2 *
       (eval fun cd => (1 : Mat n L) cd.1 cd.2) (pderiv ab p)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ab _
  rw [map_mul, pderiv_map, ← extension_eval, Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

lemma poly_vanish
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (G : Set (Mat n K)) (p : Coord n K) :
    ∀ᶠ i in F, (∀ x : Mat n (E i), x.map (r i) ∈ G →
      (eval fun ab => (x.map (r i)) ab.1 ab.2) p = 0) →
        ∀ x ∈ G, (eval fun ab => x ab.1 ab.2) p = 0 :=
  test_points hr (fun x => x ∈ G → (eval fun ab => x ab.1 ab.2) p = 0)

lemma tangent_iff
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (G : Set (Mat n K)) :
    ∀ᶠ i in F, ∀ x : Mat n (E i),
      Tangent {y | y.map (r i) ∈ G} x ↔ Tangent G (x.map (r i)) := by
  have h (x : Mat n K) :
      ∀ᶠ i in F, (∀ a : Mat n (E i), a.map (r i) = x →
        Tangent {y | y.map (r i) ∈ G} a → Tangent G x) := by
    by_cases hx : Tangent G x
    · exact Eventually.of_forall fun _ _ _ _ => hx
    unfold Tangent at hx
    push Not at hx
    obtain ⟨p,hp,he⟩ := hx
    filter_upwards [in_poly hr p] with i hi a e ht
    obtain ⟨q,rfl⟩ := hi
    subst x
    apply (he _).elim
    rw [tangent_eval, map_eq_zero_iff _ (r i).injective]
    apply ht
    intro y hy
    have hq := hp _ hy
    rw [extension_eval, map_eq_zero_iff _ (r i).injective] at hq
    exact hq
  filter_upwards [diag_matrix dr h, diag_poly hω dr (poly_vanish hr G)] with i hi hj x
  refine ⟨hi x x rfl, ?_⟩
  intro ht p hp
  have he := ht (map (r i) p) (hj p fun y hy => by
    rw [extension_eval, map_eq_zero_iff _ (r i).injective]
    exact hp y hy)
  rwa [tangent_eval, map_eq_zero_iff _ (r i).injective] at he

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
open MvPolynomial OMA.S_mo_263319
universe u v
variable {ι : Type v} {F : Filter ι} {n : ℕ}
    {K : Type u} [Field K] {E : ι → Type} [∀ i, Field (E i)]
    {r : ∀ i, E i →+* K}

lemma roots_finite {G S : Set (Mat n K)} (hS : GroupLaw S) : Finite (roots G S) := by
  classical
  let Φ := roots G S
  choose x hx _ he using fun a : Φ => a.prop.2
  have hz (a : Φ) (t : S) : t.val * x a * t.val.adjugate = (a.val t : K) • x a := by
    rw [he, Matrix.smul_mul, mul_assoc, Matrix.mul_adjugate, (hS.2.1 _ t.prop).1, one_smul, mul_one]
  suffices LinearIndependent K x from this.finite
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro g hg
    have ht (t : S) :
        (∑ b ∈ s, (g b * ((b.val t : K) - a.val t)) • x b) = 0 := by
      have hh := congrArg (fun M => t.val * M * t.val.adjugate) hg
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hz,
        mul_zero, zero_mul] at hh
      have hh' := congrArg (fun M => (a.val t : K) • M) hg
      simp only [Finset.smul_sum, smul_zero] at hh'
      have h := sub_eq_zero.mpr (hh.trans hh'.symm)
      rw [← Finset.sum_sub_distrib, Finset.sum_insert ha] at h
      simpa [mul_sub, sub_smul, mul_smul, smul_comm (a.val t : K)] using h
    have h0 : ∀ b ∈ s, g b = 0 := by
      intro b hb
      have hn : b.val ≠ a.val := fun e => ha (Subtype.ext e ▸ hb)
      obtain ⟨t,hne⟩ := Function.ne_iff.mp hn
      exact (mul_eq_zero.mp (ih _ (ht t) b hb)).resolve_right
        (sub_ne_zero.mpr fun e => hne (Units.ext e))
    rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun b hb => by rw [h0 b hb, zero_smul]),add_zero] at hg
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hh
    · exact (smul_eq_zero.mp hg).resolve_right (hx _)
    · exact h0 b hh

lemma map_mat_smul {L : Type} [Field L] (j : L →+* K) (a : L) (x : Mat n L) :
    (a • x).map j = j a • x.map j := by
  ext i k
  exact map_mul j _ _

lemma map_mat_ne {L : Type} [Field L] (j : L →+* K) (x : Mat n L) :
    x.map j ≠ 0 ↔ x ≠ 0 := by
  have h : Function.Injective (fun a : Mat n L => a.map j) := fun _ _ => mat_inj j
  exact (map_ne_zero_iff j.mapMatrix h)

lemma eigen_unique {S : Set (Mat n K)} (hS : GroupLaw S)
    {X : Mat n K} (hx : X ≠ 0) (t : S) {a b : Kˣ}
    (ha : t.val * X = (a : K) • (X * t.val))
    (hb : t.val * X = (b : K) • (X * t.val)) : a = b := by
  have h : X * t.val ≠ 0 := by
    intro e
    apply hx
    simpa [mul_assoc, Matrix.mul_adjugate, (hS.2.1 _ t.prop).1] using
      congrArg (fun y => y * t.val.adjugate) e
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← ha, ← hb, sub_self] :
    ((a : K) - b) • (X * t.val) = 0)).resolve_right h))

lemma diagonal_units
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (S : Set (Mat n K)) (χ : S → Kˣ) :
    ∀ᶠ i in F, ∀ t : {x : Mat n (E i) | x.map (r i) ∈ S},
      ∃ a : (E i)ˣ, Units.map (r i).toMonoidHom a = χ ⟨t.val.map (r i),t.prop⟩ := by
  classical
  let g : Mat n K → Kˣ := fun t => if h : t ∈ S then χ ⟨t,h⟩ else 1
  have h (t : Mat n K) := hr (g t : K)
  filter_upwards [diag_matrix dr h] with i hi t
  obtain ⟨a,ha⟩ := hi t.val
  have he : r i a = (χ ⟨t.val.map (r i),t.prop⟩ : K) := by
    simpa only [g,dif_pos (show t.val.map (r i) ∈ S from t.prop)] using ha
  exact ⟨Units.mk0 a (fun e => (χ _).ne_zero (he.symm.trans (by rw [e,map_zero]))),Units.ext he⟩

lemma test_character
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (S : Set (Mat n K)) (χ ψ : S → Kˣ) :
    ∀ᶠ i in F, (∀ t : {x : Mat n (E i) | x.map (r i) ∈ S},
      χ ⟨t.val.map (r i), t.prop⟩ = ψ ⟨t.val.map (r i), t.prop⟩) → χ = ψ := by
  by_cases h : χ = ψ
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨t,ht⟩ := Function.ne_iff.mp h
  filter_upwards [in_matrix hr t.val] with i hi h
  obtain ⟨a,ha⟩ := hi
  have he : a.map (r i) ∈ S := ha.symm ▸ t.prop
  have et : (⟨a.map (r i),he⟩ : S) = t := Subtype.ext ha
  exact (ht (by simpa only [et] using h ⟨a,he⟩)).elim

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
open MvPolynomial OMA.S_mo_263319
universe u v
variable {ι : Type v} {F : Filter ι} {n : ℕ}
    {K : Type u} [Field K] {E : ι → Type} [∀ i, Field (E i)]
    {r : ∀ i, E i →+* K}

lemma lift_roots
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {G S : Set (Mat n K)} (hS : GroupLaw S) :
    ∀ᶠ i in F, let S' := {x : Mat n (E i) | x.map (r i) ∈ S}
               let G' := {x : Mat n (E i) | x.map (r i) ∈ G}
               ∀ χ : roots G' S', ∃ ψ : roots G S, ∀ t : S',
                 Units.map (r i).toMonoidHom (χ.val t) = ψ.val ⟨t.val.map (r i),t.prop⟩ := by
  have h (X : Mat n K) := test_points hr (fun t => t ∈ S →
    ∃ a : Kˣ, t * X = (a : K) • (X * t))
  filter_upwards [diag_matrix dr h, tangent_iff hω hr dr G] with i hi ht
  intro S' G' χ
  obtain ⟨x,hx,hxg,he⟩ := χ.prop.2
  let X := x.map (r i)
  have hX : X ≠ 0 := (map_mat_ne _ x).mpr hx
  have hu (t : S') : t.val.map (r i) * X =
      (Units.map (r i).toMonoidHom (χ.val t) : Kˣ).val • (X * t.val.map (r i)) := by
    have eq := congrArg (fun z => Matrix.map z (r i)) (he t)
    rw [Matrix.map_mul (f := r i), map_mat_smul, Matrix.map_mul (f := r i)] at eq
    exact eq
  have H : ∀ t : S, ∃ a : Kˣ, t.val * X = (a : K) • (X * t.val) :=
    fun t => hi x (fun y hy => ⟨_,hu ⟨y,hy⟩⟩) _ t.prop
  choose ψ hψ using H
  have eq (t : S') : Units.map (r i).toMonoidHom (χ.val t) = ψ ⟨t.val.map (r i),t.prop⟩ :=
    eigen_unique hS hX _ (hu t) (hψ _)
  have hn : ψ ≠ 1 := by
    intro e
    apply χ.prop.1
    funext t
    apply Units.ext
    apply (r i).injective
    change (Units.map (r i).toMonoidHom (χ.val t)).val = r i 1
    rw [eq, e, map_one]
    rfl
  exact ⟨⟨ψ,hn,X,hX,(ht x).mp hxg,hψ⟩,eq⟩

lemma restrict_roots
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {G S : Set (Mat n K)} (χ : roots G S) :
    ∀ᶠ i in F, let S' := {x : Mat n (E i) | x.map (r i) ∈ S}
               let G' := {x : Mat n (E i) | x.map (r i) ∈ G}
               ∃ ψ : roots G' S', ∀ t : S',
                 Units.map (r i).toMonoidHom (ψ.val t) = χ.val ⟨t.val.map (r i),t.prop⟩ := by
  obtain ⟨x,hx,hxg,he⟩ := χ.prop.2
  filter_upwards [in_matrix hr x, tangent_iff hω hr dr G, diagonal_units hr dr S χ.val,
    test_character hr S χ.val 1] with i hi ht hu hc
  intro S' G'
  obtain ⟨a,rfl⟩ := hi
  choose ψ hψ using hu
  have hn : ψ ≠ 1 := by
    intro e
    apply χ.prop.1
    apply hc
    intro t
    rw [← hψ, e]
    exact map_one _
  refine ⟨⟨ψ,hn,a,(map_mat_ne _ _).mp hx,(ht a).mpr hxg,?_⟩,hψ⟩
  intro t
  apply mat_inj (r i)
  rw [Matrix.map_mul (f := r i), map_mat_smul, Matrix.map_mul (f := r i)]
  rw [show r i ((ψ t : (E i)ˣ) : E i) =
    (χ.val ⟨t.val.map (r i),t.prop⟩ : K) from congrArg Units.val (hψ t)]
  exact he ⟨t.val.map (r i),t.prop⟩

lemma roots_equiv
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {G S : Set (Mat n K)} (hS : GroupLaw S) :
    ∀ᶠ i in F, let S' := {x : Mat n (E i) | x.map (r i) ∈ S}
               let G' := {x : Mat n (E i) | x.map (r i) ∈ G}
               ∃ e : roots G' S' ≃ roots G S, ∀ (χ : roots G' S') (t : S'),
                 Units.map (r i).toMonoidHom (χ.val t) = (e χ).val ⟨t.val.map (r i),t.prop⟩ := by
  have := roots_finite (G := G) hS
  have H (x y : roots G S) := test_character hr S x.val y.val
  filter_upwards [lift_roots (G := G) hω hr dr hS,
    all_small hω (fun x : roots G S => restrict_roots hω hr dr x),
    all_small hω (fun x => all_small hω (H x))] with i hl hr' he
  intro S' G'
  choose e h using hl
  have hi : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    funext t
    apply Units.map_injective (f := (r i).toMonoidHom) (r i).injective
    rw [h, h, hab]
  have hs : Function.Surjective e := by
    intro b
    obtain ⟨a,ha⟩ := hr' b
    exact ⟨a,Subtype.ext (he _ _ (fun t => (h a t).symm.trans (ha t)))⟩
  exact ⟨Equiv.ofBijective e ⟨hi,hs⟩,h⟩

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
open MvPolynomial OMA.S_mo_263319
universe u v
variable {ι : Type v} {F : Filter ι} {n : ℕ}
    {K : Type u} [Field K] {E : ι → Type} [∀ i, Field (E i)]
    {r : ∀ i, E i →+* K}

lemma saturation {X : Type u} {Y : Type} (e : Y ≃ X) (a : X → X → ℤ) (p : ℕ)
    (h : ∀ Ψ : Set X, ∀ v : X → ℤ, (p : ℤ) • v ∈ Submodule.span ℤ (a '' Ψ) →
      v ∈ Submodule.span ℤ (a '' Ψ)) (Ψ : Set Y) (v : Y → ℤ)
    (hv : (p : ℤ) • v ∈ Submodule.span ℤ ((fun x y => a (e x) (e y)) '' Ψ)) :
    v ∈ Submodule.span ℤ ((fun x y => a (e x) (e y)) '' Ψ) := by
  let L := LinearEquiv.funCongrLeft ℤ ℤ e
  have he : Submodule.span ℤ ((fun x y => a (e x) (e y)) '' Ψ) =
      Submodule.map L.toLinearMap (Submodule.span ℤ (a '' (e '' Ψ))) := by
    rw [Submodule.map_span, Set.image_image, Set.image_image]
    rfl
  rw [he,Submodule.mem_map] at hv ⊢
  obtain ⟨u,hu,eq⟩ := hv
  obtain ⟨w,rfl⟩ := L.surjective v
  have hw : u = (p : ℤ) • w := L.injective (eq.trans (map_smul L _ _).symm)
  exact ⟨w,h _ _ (hw ▸ hu),rfl⟩

lemma root_strings
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {G S : Set (Mat n K)} (hS : GroupLaw S) :
    ∀ᶠ i in F, let S' := {x : Mat n (E i) | x.map (r i) ∈ S}
               let G' := {x : Mat n (E i) | x.map (r i) ∈ G}
               ∃ e : roots G' S' ≃ roots G S, ∀ a b : roots G' S',
                 {m : ℤ | a.val * b.val ^ m ∈ insert 1 (roots G' S')} =
                   {m : ℤ | (e a).val * (e b).val ^ m ∈ insert 1 (roots G S)} := by
  have := roots_finite (G := G) hS
  have hc (a b : roots G S) (m : ℤ) (c : ↥(insert (1 : S → Kˣ) (roots G S) : Set (S → Kˣ))) :=
    test_character hr S (a.val * b.val ^ m) c.val
  filter_upwards [roots_equiv (G := G) hω hr dr hS, all_small hω fun a =>
    all_small hω fun b => all_small hω fun m => all_small hω (hc a b m)] with i hi ht
  intro S' G'
  obtain ⟨e,he⟩ := hi
  refine ⟨e,fun a b => ?_⟩
  let j := Units.map (r i).toMonoidHom
  let t : S' → S := fun x => ⟨x.val.map (r i),x.prop⟩
  ext m
  let f := a.val * b.val ^ m
  let g := (e a).val * (e b).val ^ m
  have hfg (x : S') : j (f x) = g (t x) := by
    simp only [f,g,j,t,Pi.mul_apply,Pi.pow_apply,map_mul,map_zpow,he]
  change f ∈ insert 1 (roots G' S') ↔ g ∈ insert 1 (roots G S)
  constructor
  · intro hf
    rcases Set.mem_insert_iff.mp hf with h|h
    · left
      apply ht (e a) (e b) m ⟨1,Set.mem_insert _ _⟩
      intro x
      exact (hfg x).symm.trans (by rw [h];exact map_one _)
    · let c : roots G' S' := ⟨f,h⟩
      have hh : g = (e c).val := ht (e a) (e b) m
        ⟨(e c).val,Set.mem_insert_of_mem _ (e c).prop⟩ (fun x => (hfg x).symm.trans (he c x))
      rw [hh]
      exact Set.mem_insert_of_mem _ (e c).prop
  · intro hg
    have hj : Function.Injective j := Units.map_injective (f := (r i).toMonoidHom) (r i).injective
    rcases Set.mem_insert_iff.mp hg with h|h
    · left
      funext x
      apply hj
      rw [hfg,h]
      exact (map_one _).symm
    · obtain ⟨c,hc⟩ := e.surjective ⟨g,h⟩
      have hh : f = c.val := by
        funext x
        apply hj
        exact (hfg x).trans (by
          have hz := he c x
          rw [hc] at hz
          exact hz.symm)
      rw [hh]
      exact Set.mem_insert_of_mem _ c.prop

lemma restrict_good
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (ha : ∀ᶠ i in F, IsAlgClosed (E i))
    {G : Set (Mat n K)} {p : ℕ} (h : VeryGood G p) :
    ∀ᶠ i in F, VeryGood {x : Mat n (E i) | x.map (r i) ∈ G} p := by
  obtain ⟨S,hS,a,hs,ha'⟩ := h
  filter_upwards [restrict_maximal hω hr dr ha hS, root_strings (G := G) hω hr dr hS.2.1.1]
    with i hm he
  obtain ⟨e,he⟩ := he
  refine ⟨_,hm,fun x y => a (e x) (e y),?_,saturation e a p ha'⟩
  intro b c
  rw [he]
  exact hs _ _

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
universe u v
variable {ι : Type v} {F : Filter ι}
    {R : Type u} [CommRing R] {A : ι → Type} [∀ i, CommRing (A i)]
    {r : ∀ i, A i →+* R}

open IsDiscreteValuationRing IsLocalRing Polynomial

lemma diag_univar
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    {P : R[X] → ι → Prop} (h : ∀ p, ∀ᶠ i in F, P p i) :
    ∀ᶠ i in F, ∀ q : (A i)[X], P (q.map (r i)) i := by
  have aux (n : ℕ) :
      ∀ᶠ i in F, ∀ q : (A i)[X],
        P ((∑ a ∈ Finset.range n, C (q.coeff a) * X ^ a : (A i)[X]).map (r i)) i := by
    have hh (x : (Finset.range n) → R) := h (∑ a : Finset.range n, C (x a) * X ^ a.val)
    filter_upwards [diag_pi (f := fun i => r i) dr hh] with i hh' q
    rw [Polynomial.map_sum, ← Finset.sum_attach]
    simpa [Function.comp_def] using hh' (fun a => q.coeff a.val)
  filter_upwards [hω _ aux] with i hi' q
  simpa only [← Polynomial.as_sum_range_C_mul_X_pow q] using hi' (q.natDegree+1) q

lemma alg_closed {K : Type u} [Field K] [IsAlgClosed K] {E : ι → Type} [∀ i, Field (E i)]
    {f : ∀ i, E i →+* K}
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (he : ∀ x, ∀ᶠ i in F, x ∈ Set.range (f i))
    (de : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (f i y) i) :
    ∀ᶠ i in F, IsAlgClosed (E i) := by
  have aux (p : K[X]) : ∀ᶠ i in F, p.degree ≠ 0 → ∃ a : E i, p.eval (f i a) = 0 := by
    by_cases h : p.degree = 0
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p h
    filter_upwards [he a] with i h' _
    obtain ⟨b,rfl⟩ := h'
    exact ⟨b,ha⟩
  filter_upwards [diag_univar hω de aux] with i h
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  obtain ⟨a,ha⟩ := h p (by
    rw [degree_map_eq_of_injective (f i).injective]
    exact ne_of_gt (degree_pos_of_irreducible hp))
  rw [eval_map, eval₂_hom, map_eq_zero_iff _ (f i).injective] at ha
  exact ⟨a,ha⟩

lemma reflect_dvd
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (hi : ∀ i, Function.Injective (r i))
    :
    ∀ᶠ i in F, ∀ a b, r i a ∣ r i b → a ∣ b := by
  have aux (a b : R) : ∀ᶠ i in F, a ∣ b → ∃ c, b = a * r i c := by
    by_cases h : a ∣ b
    · obtain ⟨c,rfl⟩ := h
      filter_upwards [hr c] with i h' _
      obtain ⟨d,rfl⟩ := h'
      exact ⟨d,rfl⟩
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [dr _ fun a => dr _ (aux a)] with i hh a b h
  obtain ⟨c,hc⟩ := hh a b h
  exact ⟨c, hi _ (hc.trans (map_mul _ _ _).symm)⟩

lemma unit_iff {S : Type} [CommRing S] {f : S →+* R}
    (h : ∀ a b, f a ∣ f b → a ∣ b) (a : S) :
    IsUnit (f a) ↔ IsUnit a := by
  rw [isUnit_iff_dvd_one, isUnit_iff_dvd_one]
  exact ⟨fun ha => h _ _ (by rwa [map_one]),fun ha => by simpa using map_dvd f ha⟩

lemma dvr
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (hi : ∀ i, Function.Injective (r i))
    [IsDomain R] [IsDiscreteValuationRing R] [∀ i, IsDomain (A i)] :
    ∀ᶠ i in F, IsDiscreteValuationRing (A i) := by
  obtain ⟨p,hp⟩ := exists_irreducible R
  filter_upwards [hr p, reflect_dvd hr dr hi] with i hh hd
  obtain ⟨q,rfl⟩ := hh
  have hl : IsLocalRing (A i) := by
    apply IsLocalRing.of_nonunits_add
    intro a b ha hb
    change ¬IsUnit (a+b)
    rw [← unit_iff hd, map_add]
    exact (IsLocalRing.maximalIdeal R).add_mem (show r i a ∈ IsLocalRing.maximalIdeal R from
      fun h => ha ((unit_iff hd _).mp h)) (fun h => hb ((unit_iff hd _).mp h))
  have hpid : IsPrincipalIdealRing (A i) := by
    constructor
    intro I
    let s := (fun a => addVal R (r i a)) '' (I : Set (A i))
    obtain ⟨_,⟨a,ha,rfl⟩,hm⟩ := wellFounded_lt.has_min s ⟨_,0,I.zero_mem,rfl⟩
    refine ⟨a,le_antisymm (fun b hb => ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))⟩
    apply Ideal.mem_span_singleton.mpr
    apply hd
    exact addVal_le_iff_dvd.mp (le_of_not_gt (hm _ ⟨b,hb,rfl⟩))
  refine ⟨?_⟩
  intro e
  have hq : q ∈ IsLocalRing.maximalIdeal (A i) := fun h => hp.not_isUnit (h.map (r i))
  rw [e,Ideal.mem_bot] at hq
  exact hp.ne_zero (by rw [hq,map_zero])

lemma hensel
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (hi : ∀ i, Function.Injective (r i))
    [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [∀ i, IsDomain (A i)] :
    ∀ᶠ i in F, HenselianLocalRing (A i) := by
  have aux (p : R[X]) (a : R) : ∀ᶠ i in F,
      p.Monic → ¬IsUnit (p.eval a) → IsUnit (p.derivative.eval a) →
        ∃ b, p.IsRoot (r i b) ∧ ¬IsUnit (r i b - a) := by
    by_cases h : p.Monic ∧ ¬IsUnit (p.eval a) ∧ IsUnit (p.derivative.eval a)
    · obtain ⟨b,hb,hb'⟩ := HenselianLocalRing.is_henselian p h.1 a h.2.1 h.2.2
      filter_upwards [hr b] with i hi' _ _ _
      obtain ⟨b,rfl⟩ := hi'
      exact ⟨b,hb,hb'⟩
    · exact Eventually.of_forall fun _ m n e => (h ⟨m,n,e⟩).elim
  filter_upwards [dvr hr dr hi, reflect_dvd hr dr hi,
    diag_univar hω dr (fun p => dr _ (aux p))] with i dv hd h
  constructor
  intro p hm a ha hu
  have he := h p a (hm.map _)
  rw [derivative_map, eval_map, eval₂_hom, eval_map, eval₂_hom,
    unit_iff hd, unit_iff hd] at he
  obtain ⟨b,hb,hb'⟩ := he ha hu
  rw [IsRoot, eval_map, eval₂_hom, map_eq_zero_iff _ (hi i)] at hb
  rw [← map_sub, unit_iff hd] at hb'
  exact ⟨b,hb,hb'⟩

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
universe u
variable {D : Type u} {F : Filter (Set D)}

lemma diag_injection
    (hd : ∀ P : D → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ x ∈ s, P x s)
    {X : Type u} {a : X → D} (ha : Function.Injective a)
    {P : X → Set D → Prop} (h : ∀ x, ∀ᶠ s in F, P x s) :
    ∀ᶠ s in F, ∀ x, a x ∈ s → P x s := by
  have aux (d : D) : ∀ᶠ s in F, ∀ x, a x = d → P x s := by
    by_cases hh : d ∈ Set.range a
    · obtain ⟨y,rfl⟩ := hh
      exact (h y).mono fun _ hp x he => ha he |>.symm ▸ hp
    · exact Eventually.of_forall fun _ x hx => (hh ⟨x,hx⟩).elim
  filter_upwards [hd _ aux] with s hs x hx
  exact hs _ hx x rfl

lemma subring_small
    (hi : ∀ x : D, ∀ᶠ s in F, x ∈ s)
    (hd : ∀ P : D → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ x ∈ s, P x s)
    {R : Type u} [CommRing R] {a : R → D} (ha : Function.Injective a) :
    ∀ᶠ s in F, ∃ T : Subring R, (T : Set R) = a ⁻¹' s := by
  have h (f : R → R → R) := diag_injection hd ha fun x =>
    diag_injection hd ha fun y => hi (a (f x y))
  filter_upwards [hi (a 0), hi (a 1), diag_injection hd ha (fun x => hi (a (-x))),
    h (·+·), h (·*·)] with s h₀ h₁ hn hadd hmul
  exact ⟨{ carrier := a ⁻¹' s
           zero_mem' := h₀
           one_mem' := h₁
           neg_mem' := fun {x} => hn x
           add_mem' := fun {x y} hx hy => hadd x hx y hy
           mul_mem' := fun {x y} hx hy => hmul x hx y hy },rfl⟩

lemma range_properties
    (hi : ∀ x : D, ∀ᶠ s in F, x ∈ s)
    (hd : ∀ P : D → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ x ∈ s, P x s)
    {X : Type u} {a : X → D} (ha : Function.Injective a)
    {Y : Set D → Type} (f : ∀ s, Y s → X)
    (h : ∀ᶠ s in F, Set.range (f s) = a ⁻¹' s) :
    (∀ x, ∀ᶠ s in F, x ∈ Set.range (f s)) ∧
    (∀ P : X → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ y, P (f s y) s) := by
  constructor
  · intro x
    filter_upwards [h,hi (a x)] with s hs hx
    rwa [hs]
  · intro P hp
    filter_upwards [h,diag_injection hd ha hp] with s hs hh y
    exact hh _ (show f s y ∈ a ⁻¹' s by rw [← hs];exact ⟨y,rfl⟩)

variable [F.NeBot]
lemma ring_models
    (hc : ∀ᶠ s in F, s.Countable)
    (hi : ∀ x : D, ∀ᶠ s in F, x ∈ s)
    (hd : ∀ P : D → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ x ∈ s, P x s)
    {R : Type u} [CommRing R] {a : R → D} (ha : Function.Injective a) :
    ∃ (A : Set D → Type) (_ : ∀ s, CommRing (A s)) (r : ∀ s, A s →+* R),
      (∀ s, Function.Injective (r s)) ∧
      (∀ x, ∀ᶠ s in F, x ∈ Set.range (r s)) ∧
      (∀ P : R → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ y, P (r s y) s) := by
  let B := Σ V : Type, Σ _ : CommRing V, {r : V →+* R // Function.Injective r}
  have h : ∀ᶠ s in F, ∃ b : B, Set.range b.2.2.val = a ⁻¹' s := by
    filter_upwards [hc, subring_small hi hd ha] with s hs h
    obtain ⟨T,hT⟩ := h
    have : Countable T := Set.Countable.to_subtype (by rw [hT];exact hs.preimage ha)
    let e := (equivShrink.{0} T).symm
    let _ := e.commRing
    let j : Shrink.{0} T →+* R := T.subtype.comp e.ringEquiv.toRingHom
    refine ⟨⟨_,_,j,Subtype.val_injective.comp e.injective⟩,?_⟩
    change Set.range (Subtype.val ∘ e) = _
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_coe,hT]
  obtain ⟨b,hb⟩ := eventually_choose h
  exact ⟨fun s => (b s).1,fun s => (b s).2.1,fun s => (b s).2.2.val,fun s => (b s).2.2.prop,
    range_properties hi hd ha (fun s => (b s).2.2.val) hb⟩

lemma field_models
    (hc : ∀ᶠ s in F, s.Countable)
    (hi : ∀ x : D, ∀ᶠ s in F, x ∈ s)
    (hd : ∀ P : D → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ x ∈ s, P x s)
    {K : Type u} [Field K] {a : K → D} (ha : Function.Injective a) :
    ∃ (E : Set D → Type) (_ : ∀ s, Field (E s)) (r : ∀ s, E s →+* K),
      (∀ x, ∀ᶠ s in F, x ∈ Set.range (r s)) ∧
      (∀ P : K → Set D → Prop, (∀ x, ∀ᶠ s in F, P x s) → ∀ᶠ s in F, ∀ y, P (r s y) s) := by
  let B := Σ V : Type, Σ _ : Field V, V →+* K
  have h : ∀ᶠ s in F, ∃ b : B, Set.range b.2.2 = a ⁻¹' s := by
    filter_upwards [hc, subring_small hi hd ha,
      diag_injection hd ha (fun x => hi (a x⁻¹))] with s hs h hh
    obtain ⟨T,hT⟩ := h
    have hinv : ∀ x ∈ T, x⁻¹ ∈ T := by
      intro x hx
      change x ∈ (T : Set K) at hx
      rw [hT] at hx
      change x⁻¹ ∈ (T : Set K)
      rw [hT]
      exact hh x hx
    let L : Subfield K := ⟨T,fun {x} => hinv x⟩
    have hL : (L : Set K) = a ⁻¹' s := hT
    have : Countable L := Set.Countable.to_subtype (by rw [hL];exact hs.preimage ha)
    let e := (equivShrink.{0} L).symm
    let _ := e.field
    let j : Shrink.{0} L →+* K := L.subtype.comp e.ringEquiv.toRingHom
    refine ⟨⟨_,_,j⟩,?_⟩
    change Set.range (Subtype.val ∘ e) = _
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_coe,hL]
  obtain ⟨b,hb⟩ := eventually_choose h
  exact ⟨fun s => (b s).1,fun s => (b s).2.1,fun s => (b s).2.2,
    range_properties hi hd ha (fun s => (b s).2.2) hb⟩

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
universe u v
variable {ι : Type v} {F : Filter ι}
    {R : Type u} [CommRing R] {A : ι → Type} [∀ i, CommRing (A i)]
    {r : ∀ i, A i →+* R}

open IsLocalRing
variable {K : Type u} [Field K] {E : ι → Type} [∀ i, Field (E i)] {j : ∀ i, E i →+* K}

lemma restrict_map
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (hj : ∀ x, ∀ᶠ i in F, x ∈ Set.range (j i))
    (f : R →+* K) :
    ∀ᶠ i in F, ∃ g : A i →+* E i, (j i).comp g = f.comp (r i) := by
  filter_upwards [dr _ (fun x => hj (f x))] with i h
  choose g hg using h
  have h0 : g 0 = 0 := (j i).injective (by rw [hg,map_zero,map_zero,map_zero])
  have h1 : g 1 = 1 := (j i).injective (by rw [hg,map_one,map_one,map_one])
  have hp (x y) : g (x+y) = g x + g y := by
    apply (j i).injective
    simp only [hg,map_add]
  have hm (x y) : g (x*y) = g x * g y := by
    apply (j i).injective
    simp only [hg,map_mul]
  exact ⟨⟨⟨⟨g,h1⟩,hm⟩,h0,hp⟩, RingHom.ext hg⟩

lemma restrict_surj
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dj : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (j i y) i)
    {f : R →+* K} (hf : Function.Surjective f) :
    ∀ᶠ i in F, ∀ g : A i →+* E i, (j i).comp g = f.comp (r i) → Function.Surjective g := by
  choose a ha using hf
  filter_upwards [dj _ (fun y => hr (a y))] with i h g hg y
  obtain ⟨x,hx⟩ := h y
  refine ⟨x,(j i).injective ?_⟩
  rw [← RingHom.comp_apply, hg,RingHom.comp_apply,hx,ha]

lemma restrict_residue
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (hi : ∀ i, Function.Injective (r i))
    (hj : ∀ x, ∀ᶠ i in F, x ∈ Set.range (j i))
    (dj : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (j i y) i)
    (f : R →+* K) (hf : Function.Surjective f)
    (hunit : ∀ x, f x ≠ 0 ↔ IsUnit x) :
    ∀ᶠ i in F, ∃ g : A i →+* E i, (j i).comp g = f.comp (r i) ∧
      Function.Surjective g ∧ ∀ x, g x ≠ 0 ↔ IsUnit x := by
  filter_upwards [restrict_map dr hj f, restrict_surj hr dj hf,
    reflect_dvd hr dr hi] with i h hs hd
  obtain ⟨g,hg⟩ := h
  refine ⟨g,hg,hs g hg,fun x => ?_⟩
  rw [← map_ne_zero_iff (j i) (j i).injective, ← RingHom.comp_apply, hg, RingHom.comp_apply,
    hunit, unit_iff hd]

lemma restrict_inj
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (hi : ∀ i, Function.Injective (r i))
    (hj : ∀ x, ∀ᶠ i in F, x ∈ Set.range (j i))
    {f : R →+* K} (hf : Function.Injective f) :
    ∀ᶠ i in F, ∃ g : A i →+* E i, (j i).comp g = f.comp (r i) ∧ Function.Injective g := by
  filter_upwards [restrict_map dr hj f] with i h
  obtain ⟨g,hg⟩ := h
  refine ⟨g,hg,fun x y hxy => hi i (hf ?_)⟩
  change f.comp (r i) x = f.comp (r i) y
  rw [← hg,RingHom.comp_apply,RingHom.comp_apply,hxy]

end TorusSmall
end

noncomputable section
namespace TorusSmall
open Filter hiding map
universe u v
variable {ι : Type v} {F : Filter ι}
    {R : Type u} [CommRing R] {A : ι → Type} [∀ i, CommRing (A i)]
    {r : ∀ i, A i →+* R}

open MvPolynomial OMA.S_mo_263319
open scoped TensorProduct
lemma quotientChange {σ : Type} {B : Type} [CommRing B] (D : Type u) [CommRing D] [Algebra B D] (I : Ideal (MvPolynomial σ B)) :
    Nonempty (D ⊗[B] (MvPolynomial σ B ⧸ I) ≃ₐ[D]
      (MvPolynomial σ D ⧸ I.map (map (algebraMap B D)))) := by
  let e := algebraTensorAlgEquiv (σ := σ) B D
  let r : MvPolynomial σ B →ₐ[B] D ⊗[B] MvPolynomial σ B := Algebra.TensorProduct.includeRight
  have he : e.toRingEquiv.toRingHom.comp r.toRingHom = map (algebraMap B D) := by
    apply RingHom.ext
    intro p
    change e (1 ⊗ₜ[B] p) = _
    simp only [e, algebraTensorAlgEquiv_tmul, one_smul]
  exact ⟨(Algebra.TensorProduct.tensorQuotientEquiv (R := B) D _ D I).trans
    (Ideal.quotientEquivAlg _ _ e (by
      change _ = (I.map r.toRingHom).map e.toRingEquiv.toRingHom
      rw [Ideal.map_map, he]))⟩

variable {n : ℕ}

lemma descend_smooth [IsDomain R] [IsLocalRing R]
    {B : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (f : B →+* R) (hf : Function.Injective f) (hd : ∀ x y, f x ∣ f y → x ∣ y)
    (I : Ideal (Coord n B)) (hs : Algebra.Smooth R (Coord n R ⧸ I.map (map f))) :
    Algebra.Smooth B (Coord n B ⧸ I) := by
  let := f.toAlgebra
  have : Module.IsTorsionFree B R := Module.IsTorsionFree.comap f
    (fun x hx => by
      rw [isRegular_iff_ne_zero, map_ne_zero_iff f hf]
      exact isRegular_iff_ne_zero.mp hx) (fun _ _ => rfl)
  have : IsLocalHom (algebraMap B R) := ⟨fun x hx => (unit_iff hd x).mp hx⟩
  have : Module.FaithfullyFlat B R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨e⟩ := quotientChange R I
  have : Algebra.Smooth R (Coord n R ⧸ I.map (map (algebraMap B R))) := hs
  have : Algebra.Smooth R (R ⊗[B] (Coord n B ⧸ I)) := .of_equiv e.symm
  exact .of_smooth_tensorProduct_of_faithfullyFlat R

lemma model_ideal
    (hr : ∀ x, ∀ᶠ i in F, x ∈ Set.range (r i))
    [IsNoetherianRing R] (I : Ideal (Coord n R)) :
    ∀ᶠ i in F, (I.comap (map (r i))).map (map (r i)) = I := by
  obtain ⟨m,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  change Ideal.span (Set.range f) = I at hf
  filter_upwards [eventually_all.mpr (fun k => in_poly hr (f k))] with i hi
  refine le_antisymm Ideal.map_comap_le ?_
  rw [← hf]
  apply Ideal.span_le.mpr
  rintro _ ⟨k,rfl⟩
  obtain ⟨p,hp⟩ := hi k
  have he : p ∈ (Ideal.span (Set.range f)).comap (map (r i)) := by
    rw [Ideal.mem_comap,hp]
    exact Ideal.subset_span ⟨k,rfl⟩
  exact hp ▸ Ideal.mem_map_of_mem (map (r i)) he

lemma point_change {K : Type u} [Field K] {B L : Type} [CommRing B] [Field L]
    (f : R →+* K) (r : B →+* R) (j : L →+* K) (g : B →+* L)
    (he : j.comp g = f.comp r) (x : Mat n L) (p : Coord n B) :
    j (eval₂ g (fun ab => x ab.1 ab.2) p) =
    eval₂ f (fun ab => (x.map j) ab.1 ab.2) (map r p) := by
  rw [eval₂_comp_left,he,eval₂_map]
  rfl

lemma model_points {K : Type u} [Field K] {B L : Type} [CommRing B] [Field L]
    (f : R →+* K) (r : B →+* R) (j : L →+* K) (g : B →+* L)
    (he : j.comp g = f.comp r) (I : Ideal (Coord n B)) :
    points I g = {x : Mat n L | x.map j ∈ points (I.map (map r)) f} := by
  ext x
  change I ≤ RingHom.ker (eval₂Hom g (fun ab => x ab.1 ab.2)) ↔
    I.map (map r) ≤ RingHom.ker (eval₂Hom f (fun ab => (x.map j) ab.1 ab.2))
  rw [Ideal.map_le_iff_le_comap]
  apply iff_of_eq
  congr 1
  ext p
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← map_eq_zero_iff _ j.injective]
  exact iff_of_eq (congrArg (· = 0) (point_change f r j g he x p))

end TorusSmall
end

section
open OMA.S_mo_263319 IsLocalRing MvPolynomial

/-- Integral quasi-logarithms on reductive models over small Henselian DVRs.
The geometric generic field and the algebraically closed residue field are
given explicitly. Only the restriction of the differential to the model is prescribed. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R], IsDiscreteValuationRing R →
  HenselianLocalRing R →
  ∀ (K k : Type) [Field K] [Field k] [IsAlgClosed K] [IsAlgClosed k]
    (f : R →+* K), Function.Injective f →
    ∀ g : R →+* k, Function.Surjective g → (∀ x, g x ≠ 0 ↔ IsUnit x) →
    ∀ (p : ℕ) [CharP k p], p.Prime →
    ∀ (n : ℕ), 0 < n → ∀ I : Ideal (Coord n R),
      Algebra.Smooth R (Coord n R ⧸ I) →
      GroupLaw (points I f) → ReductiveFiber (points I f) →
      GroupLaw (points I g) → ReductiveFiber (points I g) → VeryGood (points I g) p →
      ∃ U : Fin n × Fin n → Coord n R,
        (∀ i, U i - (X (R := R) i - C ((1 : Mat n R) i.1 i.2)) ∈
          RingHom.ker (eval fun ij : Fin n × Fin n => (1 : Mat n R) ij.1 ij.2) ^ 2 ⊔ I) ∧
        let G := points I f
        let L := fun x : Mat n K => Matrix.of fun i j =>
          eval₂ f (fun ab => x ab.1 ab.2) (U (i,j))
        (∀ x ∈ G, Tangent G (L x)) ∧
          ∀ t ∈ G, ∀ x ∈ G, L (t * x * t.adjugate) = t * L x * t.adjugate

/-- The Lie centralizer of a maximal torus in a connected reductive group
over an algebraically closed field is the Lie algebra of the torus. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (G S : Set (Mat n K)),
    GroupLaw G → ReductiveFiber G → MaxTorus G S →
      ∀ X : Mat n K, Tangent G X → (∀ t ∈ S, t * X * t.adjugate = X) → Tangent S X
end

noncomputable section
open OMA.S_mo_263319 TorusSmall Filter
universe u

lemma central_transfer (h : H2) (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)
    (G S : Set (Mat n K)) (hg : GroupLaw G) (hr : ReductiveFiber G)
    (hs : MaxTorus G S) (X : Mat n K) (ht : Tangent G X)
    (hc : ∀ t ∈ S, t * X * t.adjugate = X) : Tangent S X := by
  obtain ⟨F,_,ha,hb,hω,hd⟩ := small_filter K
  obtain ⟨E,_,r,he,de⟩ := field_models ha hb hd (Function.injective_id (α := K))
  have hal := alg_closed hω he de
  obtain ⟨i,hi,hi₁,hi₂,hi₃,hi₄,x,hx⟩ :=
    (hal.and ((restrict_reductive hω he de hal hr).and
      ((restrict_maximal hω he de hal hs).and
        ((tangent_iff hω he de G).and ((tangent_iff hω he de S).and
          (in_matrix he X)))))).exists
  subst X
  apply (hi₄ x).mp
  apply h (E i) n _ _ (restrict_group (r i) hg) hi₁ hi₂ x ((hi₃ x).mpr ht)
  intro t hts
  apply mat_inj (r i)
  change (r i).mapMatrix (t*x*t.adjugate) = (r i).mapMatrix x
  rw [map_mul,map_mul,RingHom.map_adjugate]
  exact hc _ hts
end

noncomputable section
namespace TorusSmall
open Filter hiding map
universe u v
variable {ι : Type v} {F : Filter ι}
    {R : Type u} [CommRing R] {A : ι → Type} [∀ i, CommRing (A i)]
    {r : ∀ i, A i →+* R}

open OMA.S_mo_263319 MvPolynomial
variable {n : ℕ} {K : Type u} [Field K] {E : ι → Type} [∀ i, Field (E i)] {j : ∀ i, E i →+* K}

lemma order_change {B : Type} [CommRing B] (f : B →+* R)
    (I : Ideal (Coord n B)) (W : Fin n × Fin n → Coord n B)
    (h : ∀ i, W i - (X (R := B) i - C ((1 : Mat n B) i.1 i.2)) ∈
      RingHom.ker (eval fun ij => (1 : Mat n B) ij.1 ij.2) ^ 2 ⊔ I) (i : Fin n × Fin n) :
    map f (W i) - (X (R := R) i - C ((1 : Mat n R) i.1 i.2)) ∈
      RingHom.ker (eval fun ij => (1 : Mat n R) ij.1 ij.2) ^ 2 ⊔ I.map (map f) := by
  let v := fun ij : Fin n × Fin n => (1 : Mat n B) ij.1 ij.2
  have he : f ∘ v = fun ij => (1 : Mat n R) ij.1 ij.2 := by
    funext ij
    exact congrArg (fun M => M ij.1 ij.2) (Matrix.map_one (n := Fin n) f (map_zero _) (map_one _))
  have hv := TorusClosure.vars_map_le f v
  rw [he] at hv
  have ht := Ideal.mem_map_of_mem (map f) (h i)
  rw [Ideal.map_sup, Ideal.map_pow, map_sub, map_sub, map_X, map_C,
    show f ((1 : Mat n B) i.1 i.2) = (1 : Mat n R) i.1 i.2 from congrFun he i] at ht
  exact (sup_le_sup (pow_le_pow_left' hv 2) le_rfl) ht

lemma coords_transfer
    (hω : ∀ P : ℕ → ι → Prop, (∀ n, ∀ᶠ i in F, P n i) → ∀ᶠ i in F, ∀ n, P n i)
    (dr : ∀ P : R → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (r i y) i)
    (hj : ∀ x, ∀ᶠ i in F, x ∈ Set.range (j i))
    (dj : ∀ P : K → ι → Prop, (∀ x, ∀ᶠ i in F, P x i) → ∀ᶠ i in F, ∀ y, P (j i y) i)
    (f : R →+* K) (G : Set (Mat n K)) :
    ∀ᶠ i in F, ∀ g : A i →+* E i, (j i).comp g = f.comp (r i) →
      ∀ W : Fin n × Fin n → Coord n (A i),
        let H := {x : Mat n (E i) | x.map (j i) ∈ G}
        let M := fun x : Mat n (E i) => Matrix.of fun a b =>
          eval₂ g (fun ab => x ab.1 ab.2) (W (a,b))
        let L := fun x : Mat n K => Matrix.of fun a b =>
          eval₂ f (fun ab => x ab.1 ab.2) (map (r i) (W (a,b)))
        (∀ x ∈ H, Tangent H (M x)) →
        (∀ t ∈ H, ∀ x ∈ H, M (t * x * t.adjugate) = t * M x * t.adjugate) →
        (∀ x ∈ G, Tangent G (L x)) ∧
          ∀ t ∈ G, ∀ x ∈ G, L (t * x * t.adjugate) = t * L x * t.adjugate := by
  have aux (U : Fin n × Fin n → Coord n R) :=
    let L := fun x : Mat n K => Matrix.of fun a b =>
      eval₂ f (fun ab => x ab.1 ab.2) (U (a,b))
    (test_points hj (fun x => x ∈ G → Tangent G (L x))).and
      (test_pairs hj (fun t x => t ∈ G → x ∈ G → L (t*x*t.adjugate) = t * L x * t.adjugate))
  filter_upwards [tangent_iff hω hj dj G,
      diag_pi (f := fun i => map (σ := Fin n × Fin n) (r i))
        (fun _ => diag_poly hω dr) aux] with i ht hu g he W H M L hm hc
  have eq (x : Mat n (E i)) : (M x).map (j i) = L (x.map (j i)) :=
    Matrix.ext fun a b => point_change f (r i) (j i) g he x (W (a,b))
  refine ⟨(hu W).1 ?_,fun t ht' x hx => (hu W).2 ?_ t x ht' hx⟩
  · intro x hx
    change Tangent G (L (x.map (j i)))
    rw [← eq]
    exact (ht (M x)).mp (hm x hx)
  · intro t x ht' hx
    have e := congrArg ((j i).mapMatrix) (hc t ht' x hx)
    rw [map_mul, map_mul] at e
    change L ((j i).mapMatrix t * (j i).mapMatrix x * ((j i).mapMatrix t).adjugate) =
      (j i).mapMatrix t * L (x.map (j i)) * ((j i).mapMatrix t).adjugate
    rw [← RingHom.map_adjugate, ← map_mul, ← map_mul, ← eq x]
    rw [RingHom.mapMatrix_apply, ← eq]
    exact e

end TorusSmall
end

noncomputable section
open TorusSmall
open Filter hiding map
open OMA.S_mo_263319 IsLocalRing MvPolynomial
universe u

/- Existence of an integral quasi-logarithm for a reductive model in very good
residual characteristic. The linear term is prescribed only on the model.
Equivariance and Lie algebra membership are tested on geometric generic points. -/
set_option maxHeartbeats 2000000 in
lemma logarithm_transfer (h : H1) :
  ∀ (R : Type u) [CommRing R] [IsDomain R], IsDiscreteValuationRing R →
  ∀ h : HenselianLocalRing R, letI := h
  ∀ [IsAlgClosed (ResidueField R)] (p : ℕ) [CharP (ResidueField R) p], p.Prime →
  ∀ (n : ℕ), 0 < n → ∀ I : Ideal (Coord n R), ReductiveModel I →
    VeryGood (points I (residue R)) p →
      let K := AlgebraicClosure (FractionRing R)
      let G := points I (algebraMap R K)
      ∃ U : Fin n × Fin n → Coord n R,
        (∀ i, U i - (X (R := R) i - C ((1 : Mat n R) i.1 i.2)) ∈
          RingHom.ker (eval fun ij : Fin n × Fin n => (1 : Mat n R) ij.1 ij.2) ^ 2 ⊔ I) ∧
        let L := fun x : Mat n K => Matrix.of fun i j =>
          eval₂ (algebraMap R K) (fun ab => x ab.1 ab.2) (U (i,j))
        (∀ x ∈ G, Tangent G (L x)) ∧
          ∀ g ∈ G, ∀ x ∈ G, L (g * x * g.adjugate) = g * L x * g.adjugate := by
  intro R _ _ hR hH
  let := hH
  intro _ p _ hp n hn I hI hgood K G
  let k := ResidueField R
  let f := algebraMap R K
  let g := residue R
  have hf : Function.Injective f := by
    dsimp [f]
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  let D := R ⊕ K ⊕ k
  obtain ⟨F,hne,cs,inc,hω,di⟩ := small_filter D
  obtain ⟨A,_,r,ir,hr,dr⟩ := ring_models cs inc di
    (show Function.Injective (Sum.inl : R → D) from Sum.inl_injective)
  obtain ⟨E,_,j,hj,dj⟩ := field_models cs inc di
    (show Function.Injective (fun x : K => (Sum.inr (Sum.inl x) : D)) from
      Sum.inr_injective.comp Sum.inl_injective)
  obtain ⟨B,_,b,hb,db⟩ := field_models cs inc di
    (show Function.Injective (fun x : k => (Sum.inr (Sum.inr x) : D)) from
      Sum.inr_injective.comp Sum.inr_injective)
  have : ∀ s, IsDomain (A s) := fun s => (ir s).isDomain _
  have ae := alg_closed hω hj dj
  have ab := alg_closed hω hb db
  have hr₀ := dvr hr dr ir
  have hh := hensel hω hr dr ir
  have h₁ := restrict_inj dr ir hj hf
  have h₂ := restrict_residue hr dr ir hb db g residue_surjective residue_ne_zero_iff_isUnit
  have h₃ := restrict_reductive hω hj dj ae hI.2.2.2
  have h₄ := restrict_reductive hω hb db ab hI.2.2.1
  have h₅ := restrict_good hω hb db ab hgood
  have h₆ := coords_transfer hω dr hj dj f G
  have h₇ := model_ideal hr I
  have h₈ := reflect_dvd hr dr ir
  obtain ⟨s,hd,hhe,aE,aB,hf',hg',hred,hred',hvg,hu,he,hdv⟩ :=
    (hr₀.and (hh.and (ae.and (ab.and (h₁.and (h₂.and (h₃.and (h₄.and
      (h₅.and (h₆.and (h₇.and h₈))))))))))).exists
  obtain ⟨f₀,ef,hf₀⟩ := hf'
  obtain ⟨g₀,eg,hg₀,hunit⟩ := hg'
  have : CharP (B s) p := ⟨fun m => by
    rw [← map_eq_zero_iff (b s) (b s).injective, map_natCast, CharP.cast_eq_zero_iff k p]⟩
  let J := I.comap (map (r s))
  have hs : Algebra.Smooth (A s) (Coord n (A s) ⧸ J) := by
    apply descend_smooth (r s) (ir s) hdv
    rw [show J.map (map (r s)) = I from he]
    exact hI.1
  have e₁ := model_points f (r s) (j s) f₀ ef J
  have e₂ := model_points g (r s) (b s) g₀ eg J
  rw [show J.map (map (r s)) = I from he] at e₁ e₂
  have ht := h (A s) hd hhe (E s) (B s) f₀ hf₀ g₀ hg₀ hunit p hp n hn J hs
  rw [e₁,e₂] at ht
  obtain ⟨W,hw,hm,hc⟩ := ht (restrict_group _ (hI.2.1 K f)) hred
    (restrict_group _ (hI.2.1 k g)) hred' hvg
  refine ⟨fun a => map (r s) (W a),fun a => ?_, hu f₀ ef W hm hc⟩
  have hw' := order_change (r s) J W hw a
  rwa [show J.map (map (r s)) = I from he] at hw'
end

open OMA.S_mo_263319 MvPolynomial
open TorusClosure

theorem main : H1 → H2 → type_of% @OMA.S_mo_263319.main := by
  intro h₁ h₂ R _ _ hR h
  let := h
  intro _ p _ hp n hn I hI hgood J hJ
  let F := FractionRing R
  let K := AlgebraicClosure F
  let G := points I (algebraMap R K)
  let S := points J (algebraMap F K)
  let A := J.comap (map (algebraMap R F))
  have hφ : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective R F)
  have hf : Module.Flat R (Coord n R ⧸ A) := closure_flat J
  have he : A.map (map (algebraMap R K)) = J.map (map (algebraMap F K)) :=
    geometric_generic J
  have hr : (A.map (map (algebraMap R K))).IsRadical := he.symm ▸ hJ.1
  have hs : points A (algebraMap R K) = S := by
    calc
      _ = points (A.map (map (algebraMap R K))) (RingHom.id K) := by
        rw [points_extend, RingHom.id_comp]
      _ = S := by rw [he, points_extend, RingHom.id_comp]
  have hm : MaxTorus G S := by
    dsimp only [G]
    rw [IsScalarTower.algebraMap_eq R F K]
    exact hJ.2
  have hl : I ≤ A := by
    intro f hf'
    apply vanish hφ A hr
    rw [hs]
    exact fun y hy => hm.1 hy f hf'
  obtain ⟨U, hU, ht, hc⟩ := logarithm_transfer h₁ R hR h p hp n hn I hI hgood
  have gS := hm.2.1.1
  have hsm : Algebra.Smooth R (Coord n R ⧸ A) := by
    refine smooth_criterion hφ A hr (hs.symm ▸ gS) U
      (fun i => (sup_le_sup_left hl _) (hU i)) ?_
    rw [hs]
    intro x hx
    apply central_transfer h₂ K n G S (hI.2.1 K (algebraMap R K)) hI.2.2.2 hm _ (ht x (hm.1 hx))
    intro t hts
    rw [← hc t (hm.1 hts) x (hm.1 hx), torus_conjugation hm.2.1 t hts x hx]
  exact ⟨hsm, liftPoints A hsm⟩

end OMA.R_mo_263319_R1
