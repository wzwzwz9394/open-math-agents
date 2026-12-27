import OMAStatements.S_mo_213033

-- Reduction mo-213033.R2 of An elliptic curve trivial over any extension unramified outside 7 and infinity?
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_213033_R2

/-!
# Galois descent and a bound on the number of square classes

Credit: @PythonProgrammer77 and Codex (GPT-6), for MathOverflow 213033.
The curve was proposed in @bigdegenenergy's R1. The construction of
normalized valuations generalizes @justinehler's proof of R1.H3.

Passing to the normal closure preserves the discriminant constraint.
Either all points descend to a Galois field of degree prime to seven,
or some point moves under a Sylow 7-subgroup. In the latter case
Mordell-Weil and reduction modulo three force a rank jump of at least
six. Two-descent then forces 63 pairwise inequivalent nonsquare classes.
H3 isolates this argument including the necessary local conditions.

H1 and H2 remove all fields of degree at most two by explicit rational
descents. H4 is the arithmetic question left over. It asks for at most
62 classes giving intersecting quadrics in the wild case, and none in
the prime-to-seven case. Each field has only finitely many candidates
because of the parity of finite valuations and the minimum-height test.
-/

open OMA.S_mo_213033
open IsDedekindDomain Height
open scoped NumberField

/-- The rational case. -/
def H1 : Prop := ∀ x y : ℚ, y^2 ≠ x^3 - 3

/-- The rational case for the twist by minus seven. -/
def H2 : Prop := ∀ x y : ℚ, y^2 ≠ x^3 + 1029

/-- Kummer classes forced by a point and by nontrivial Galois action. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], AbsDiscrIsPowSeven K →
    ∀ x y : K, y^2 = x^3-3 →
    (7 ∣ Module.finrank ℚ K → ∃ F : IntermediateField ℚ K,
      (∃ k : ℕ, Module.finrank F K = 7^k) ∧ ∃ σ : Gal(K/F), σ x ≠ x ∨ σ y ≠ y) →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (t : L) (D : Module.Basis (Fin 3) K L),
    t^3 = 3 → D 0 = 1 → D 1 = t → D 2 = t^2 →
    ∃ S : Set L, S.Finite ∧ (if 7 ∣ Module.finrank ℚ K then 63 else 1) ≤ S.ncard ∧
      S.Pairwise (fun u v => ¬ IsSquare (u/v)) ∧
      ∀ u ∈ S, ¬ IsSquare u ∧ IsSquare (Algebra.norm K u) ∧
        (∀ v : HeightOneSpectrum (𝓞 L), IsSquare (v.valuation L u)) ∧
        (∀ w : L, w ≠ 0 → mulHeight₁ u ≤ mulHeight₁ (u*w^2)) ∧
        (∀ v : Valuation K (WithZero (Multiplicative ℤ)), v 2 = WithZero.exp (-1 : ℤ) →
          ∀ A B C : K, v A ≤ 1 → v B = 1 → v C ≤ 1 → ∀ w : L,
          u ≠ (algebraMap K L (1+4*A) + algebraMap K L (2*B)*t + algebraMap K L (2*C)*t^2)*w^2) ∧
        ∃ a : K, ∃ z : L, algebraMap K L a - t = u*z^2

/-- Upper bound for the number of distinct surviving square classes
whose associated pairs of quadrics admit a common point. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], AbsDiscrIsPowSeven K →
    3 ≤ Module.finrank ℚ K →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (t : L) (D : Module.Basis (Fin 3) K L),
    t^3 = 3 → D 0 = 1 → D 1 = t → D 2 = t^2 →
    ∀ S : Set L, S.Finite → S.Pairwise (fun u v => ¬ IsSquare (u/v)) →
    (∀ u ∈ S, ¬ IsSquare u ∧ IsSquare (Algebra.norm K u) ∧
      (∀ v : HeightOneSpectrum (𝓞 L), IsSquare (v.valuation L u)) ∧
      (∀ w : L, w ≠ 0 → mulHeight₁ u ≤ mulHeight₁ (u*w^2)) ∧
      (∀ v : Valuation K (WithZero (Multiplicative ℤ)), v 2 = WithZero.exp (-1 : ℤ) →
        ∀ A B C : K, v A ≤ 1 → v B = 1 → v C ≤ 1 → ∀ w : L,
        u ≠ (algebraMap K L (1+4*A) + algebraMap K L (2*B)*t + algebraMap K L (2*C)*t^2)*w^2) ∧
      ∃ a b c p q r : K, u = algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2 ∧
        a*(2*p*q+3*r^2) + b*(p^2+6*q*r) + 3*c*(q^2+2*p*r) = -1 ∧
        a*(q^2+2*p*r) + b*(2*p*q+3*r^2) + c*(p^2+6*q*r) = 0) →
    S.ncard < (if 7 ∣ Module.finrank ℚ K then 63 else 1)

/-!
# Allowed fields, Galois closures and Sylow subgroups

Credit: @PythonProgrammer77 and Codex (GPT-6), for MathOverflow 213033.

If a prime does not divide the field discriminant, no two distinct
embeddings agree modulo a prime above it in the normal closure. Indeed
two columns of the integral-basis matrix would coincide, forcing zero
discriminant modulo that prime. Thus inertia fixes each embedded copy
of the field, so is trivial on their compositum.

In a Galois field take a Sylow 7-subgroup. If it fixes every point, all
points descend to the Galois field cut out by the kernel of the action,
of degree prime to seven. Otherwise we get a new point over a Galois
extension of 7-power degree.
-/

namespace SevenClosure
open NumberField OMA.S_mo_213033
open scoped NumberField
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

lemma det [IsNormalClosure ℚ K L] (e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] L)) :
    (Matrix.of fun i j => RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K i)).det^2 = (discr K : 𝓞 L) := by
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let f : 𝓞 L →+* ℂ := φ.toRingHom.comp (algebraMap (𝓞 L) L)
  let g : (K →ₐ[ℚ] L) → (K →ₐ[ℚ] ℂ) := fun a => φ.comp a
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => AlgHom.ext fun x => φ.injective (DFunLike.congr_fun h x),?_⟩
    rw [AlgHom.card_of_splits ℚ K L IsNormalClosure.splits,AlgHom.card]
  let d := e.trans (Equiv.ofBijective g hg)
  have he : f.mapMatrix (Matrix.of fun i j => RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K i)) = Algebra.embeddingsMatrixReindex ℚ ℂ (integralBasis K) d := by
    ext i j
    change φ ((RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K i) : 𝓞 L) : L) =
      φ (e j (integralBasis K i))
    rw [integralBasis_apply]
    rfl
  apply (show Function.Injective f from φ.injective.comp (IsFractionRing.injective (𝓞 L) L))
  rw [map_pow,RingHom.map_det,he,
    ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, ← coe_discr,map_intCast,map_intCast]

section
variable [IsNormalClosure ℚ K L]

lemma embedding (P : Ideal (𝓞 L)) (h : (discr K : 𝓞 L) ∉ P)
    (σ : Gal(L/ℚ)) (hs : σ ∈ P.inertia Gal(L/ℚ)) (f : K →ₐ[ℚ] L) :
    σ.toAlgHom.comp f = f := by
  classical
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] L) :=
    Fintype.equivOfCardEq (by
      rw [AlgHom.card_of_splits ℚ K L IsNormalClosure.splits]
      exact (Module.finrank_eq_card_basis (integralBasis K)).symm)
  obtain ⟨i,hi⟩ := e.surjective (σ.toAlgHom.comp f)
  obtain ⟨j,hj⟩ := e.surjective f
  by_contra he
  have hn : i ≠ j := fun eq => he (hi.symm.trans ((congrArg e eq).trans hj))
  apply h
  rw [← Ideal.Quotient.eq_zero_iff_mem,← det e,map_pow,RingHom.map_det]
  suffices hh : ((Ideal.Quotient.mk P).mapMatrix (Matrix.of fun i j => RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K i))).det = 0 by rw [hh];norm_num
  apply Matrix.det_zero_of_column_eq hn
  intro k
  change Ideal.Quotient.mk P (RingOfIntegers.mapAlgHom (e i) (RingOfIntegers.basis K k)) =
    Ideal.Quotient.mk P (RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K k))
  rw [hi,hj,Ideal.Quotient.eq]
  exact hs (RingOfIntegers.mapAlgHom f (RingOfIntegers.basis K k))

theorem inertia_trivial (P : Ideal (𝓞 L)) (h : (discr K : 𝓞 L) ∉ P) :
    Nat.card (P.inertia Gal(L/ℚ)) = 1 := by
  let H := P.inertia Gal(L/ℚ)
  have hm : IntermediateField.normalClosure ℚ K L ≤ IntermediateField.fixedField H := by
    apply normalClosure_le_iff.mpr
    rintro f _ ⟨x,rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact DFunLike.congr_fun (embedding P h σ hσ f) x
  rw [(Algebra.IsAlgebraic.isNormalClosure_iff.mp
    (inferInstance : IsNormalClosure ℚ K L)).2] at hm
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,?_⟩
  intro σ
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  exact (IntermediateField.mem_fixedField_iff H x).mp (hm (by trivial)) σ σ.2

end

theorem preserve_prime (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsNormalClosure ℚ K L] {q : ℤ} (hq : Prime q) (hn : ¬ q ∣ discr K) :
    ¬ q ∣ discr L := by
  let : Normal ℚ L := IsNormalClosure.normal (K := K)
  let : IsGalois ℚ L := .mk
  let p : Ideal ℤ := Ideal.span {q}
  have hp : p.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have hm : p.IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hq.ne_zero).mp hq.irreducible
  apply (not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hq).mpr
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro P hP h
  change P.LiesOver p at h
  have hu : (discr K : 𝓞 L) ∉ P := by
    intro he
    apply hn
    apply Ideal.mem_span_singleton.mp
    exact (Ideal.mem_of_liesOver P p (discr K)).mpr (by simpa using he)
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/ℚ),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) p P]
  exact inertia_trivial P hu

theorem preserve (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsNormalClosure ℚ K L] (hd : AbsDiscrIsPowSeven K) : AbsDiscrIsPowSeven L := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Int.natAbs_ne_zero.mpr (discr_ne_zero L)) ?_⟩
  intro q hq he
  obtain ⟨n,hn⟩ := hd
  have hk : q ∣ (discr K).natAbs := by
    by_contra hh
    apply preserve_prime K L (Int.prime_iff_natAbs_prime.mpr (by simpa using hq))
      (mt Int.natCast_dvd.mp hh) (Int.natCast_dvd.mpr he)
  rw [hn] at hk
  exact (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 7) hq.ne_one).mp (hq.dvd_of_dvd_pow hk) |>.symm

theorem descend (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (hd : AbsDiscrIsPowSeven L) : AbsDiscrIsPowSeven K := by
  obtain ⟨n,hn⟩ := hd
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp
    ((Int.natAbs_dvd_natAbs.mpr (discr_dvd_discr K L)).trans (dvd_of_eq hn))
  exact ⟨j,hj⟩

theorem galois_envelope (K : Type) [Field K] [NumberField K] (hd : AbsDiscrIsPowSeven K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (_ : K →ₐ[ℚ] L), AbsDiscrIsPowSeven L := by
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Nonempty (K →ₐ[ℚ] ℂ) := ⟨f⟩
  let L := IntermediateField.normalClosure ℚ K ℂ
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : IsNormalClosure ℚ K L := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    (fun x => IsAlgClosed.splits _)
  let : Normal ℚ L := IsNormalClosure.normal (K := K)
  let : IsGalois ℚ L := .mk
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    f.codRestrict L.toSubalgebra (fun x => f.fieldRange_le_normalClosure ⟨x,rfl⟩),preserve K L hd⟩

open IntermediateField
variable [IsGalois ℚ L]

theorem separate (hd : AbsDiscrIsPowSeven L) {x y : L} (h : y^2 = x^3-3) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E),
      AbsDiscrIsPowSeven E ∧ ∃ a b : E, b^2 = a^3-3 ∧
        (7 ∣ Module.finrank ℚ E → ∃ F : IntermediateField ℚ E,
          (∃ k : ℕ, Module.finrank F E = 7^k) ∧ ∃ σ : Gal(E/F), σ a ≠ a ∨ σ b ≠ b) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let G := Gal(L/ℚ)
  let S : Sylow 7 G := Classical.arbitrary _
  let H : Subgroup G :=
    { carrier := {g | ∀ a b : L, b^2 = a^3 - 3 → g a = a ∧ g b = b}
      one_mem' := fun _ _ _ => ⟨rfl,rfl⟩
      mul_mem' := by
        intro g f hg hf a b hab
        rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,(hf a b hab).1,(hf a b hab).2]
        exact hg a b hab
      inv_mem' := by
        intro g hg a b hab
        obtain ⟨ha,hb⟩ := hg a b hab
        exact ⟨(g.symm_apply_eq).mpr ha.symm,(g.symm_apply_eq).mpr hb.symm⟩ }
  have hn : H.Normal := by
    constructor
    intro g hg f a b hab
    have he : (f⁻¹ b)^2 = (f⁻¹ a)^3 - 3 := by
      simpa only [map_pow,map_sub,map_ofNat] using congrArg (fun z => (f⁻¹ : G) z) hab
    obtain ⟨ha,hb⟩ := hg _ _ he
    change f (g (f⁻¹ a)) = a ∧ f (g (f⁻¹ b)) = b
    rw [ha,hb]
    exact ⟨f.apply_symm_apply _,f.apply_symm_apply _⟩
  by_cases hs : (S : Subgroup G) ≤ H
  · let E := fixedField H
    have hi : ¬ 7 ∣ Module.finrank ℚ E := by
      rw [finrank_eq_fixingSubgroup_index L,fixingSubgroup_fixedField]
      exact fun h => S.not_dvd_index (h.trans (Subgroup.index_dvd_of_le hs))
    let a : E := ⟨x,(mem_fixedField_iff H x).mpr fun g hg => (hg x y h).1⟩
    let b : E := ⟨y,(mem_fixedField_iff H y).mpr fun g hg => (hg x y h).2⟩
    refine ⟨E,inferInstance,inferInstance,IsGalois.of_fixedField_normal_subgroup H,descend E L hd,a,b,?_,fun hx => (hi hx).elim⟩
    apply (algebraMap E L).injective
    rw [map_pow,map_sub,map_pow,map_ofNat]
    exact h
  · obtain ⟨g,hg,hn⟩ := Set.not_subset.mp hs
    change ¬ ∀ a b : L, b^2 = a^3 - 3 → g a = a ∧ g b = b at hn
    push Not at hn
    obtain ⟨a,b,hab,hg'⟩ := hn
    let F := fixedField (S : Subgroup G)
    let σ : Gal(L/F) := { g with commutes' := fun z =>
      (mem_fixedField_iff (S : Subgroup G) (z : L)).mp z.2 g hg }
    refine ⟨L,inferInstance,inferInstance,inferInstance,hd,a,b,hab,fun _ => ⟨F,?_,σ,?_⟩⟩
    · rw [finrank_fixedField_eq_card]
      exact IsPGroup.iff_card.mp S.isPGroup'
    · change g a ≠ a ∨ g b ≠ b
      tauto

end SevenClosure

namespace MordellSeven
open OMA.S_mo_213033 WithZero
variable {K : Type} [Field K]

-- Adapted from @justinehler, proofs/mo-213033.R1.H3.lean, for a variable prime.
lemma no_sq_eq_exp_neg_one (a : (WithZero (Multiplicative ℤ))) : a ^ 2 ≠ WithZero.exp (-1 : ℤ) := by
  by_cases ha : a = 0
  · subst ha; rw [zero_pow (by decide)]; exact (WithZero.exp_ne_zero).symm
  · intro h
    rw [← WithZero.exp_log ha, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    have h' : 2 * WithZero.log a = -1 := by simpa [nsmul_eq_mul] using h
    omega

lemma eq_exp_neg_one_of_bounds {a : (WithZero (Multiplicative ℤ))}
    (h1 : WithZero.exp (-2 : ℤ) < a) (h2 : a ≤ WithZero.exp (-1 : ℤ)) :
    a = WithZero.exp (-1 : ℤ) := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact not_lt_of_ge bot_le h1
  rw [← WithZero.exp_log ha, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_log ha, WithZero.exp_le_exp] at h2
  rw [← WithZero.exp_log ha, WithZero.exp_inj]
  omega

lemma exists_valuation (K : Type) [Field K] [NumberField K]
    (q : ℕ) (hq : Nat.Prime q) (hd : ¬ (q : ℤ) ∣ NumberField.discr K) :
    ∃ v : Valuation K (WithZero (Multiplicative ℤ)),
      v (q : K) = WithZero.exp (-1 : ℤ) ∧
      (∀ n : ℕ, v (n : K) ≤ 1) ∧
      (∀ n : ℕ, ¬ (q : ℕ) ∣ n → v (n : K) = 1) := by
  classical
  let O := NumberField.RingOfIntegers K
  have hp : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have : p.IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp
    hp.irreducible
  have hu : Algebra.IsUnramifiedIn O p :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K O hp).mp hd
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) p
  have : P.IsMaximal := hP
  have : P.LiesOver p := hPo
  have hmap : p.map (algebraMap ℤ O) = Ideal.span {(q : O)} := by
    simp [p, Ideal.map_span]
  have hle : p.map (algebraMap ℤ O) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    change p ≤ P.under ℤ
    rw [← Ideal.over_def P p]
  have h3map : (q : O) ∈ p.map (algebraMap ℤ O) :=
    hmap ▸ Ideal.mem_span_singleton_self (q : O)
  have h3P : (q : O) ∈ P := hle h3map
  have h3ne : (q : O) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hPne : P ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at h3P
    exact h3ne h3P
  have h3notP2 : (q : O) ∉ P ^ 2 := by
    intro h3sq
    have hram : p.ramificationIdx' P ≠ 1 :=
      (Ideal.ramificationIdx'_ne_one_iff hle).mpr (by rwa [hmap, Ideal.span_singleton_le_iff_mem])
    apply hram
    have hne : p.map (algebraMap ℤ O) ≠ ⊥ := by
      intro e
      rw [e, Ideal.mem_bot] at h3map
      exact h3ne h3map
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' p P hne]
    exact hu.ramificationIdx_eq_one hPo
  let w : IsDedekindDomain.HeightOneSpectrum O := ⟨P, hP.isPrime, hPne⟩
  refine ⟨w.valuation K, ?_, ?_, ?_⟩
  · have h3eq : (q : K) = algebraMap O K (q : O) := (map_natCast (algebraMap O K) q).symm
    rw [h3eq, w.valuation_of_algebraMap]
    have hle1 : w.intValuation (q : O) ≤ WithZero.exp (-1 : ℤ) := by
      have := (w.intValuation_le_pow_iff_mem (q : O) 1).mpr (by simpa [w] using h3P)
      simpa using this
    have hgt2 : WithZero.exp (-2 : ℤ) < w.intValuation (q : O) := by
      rw [lt_iff_not_ge]
      intro hle2
      have hmem2 := (w.intValuation_le_pow_iff_mem (q : O) 2).mp (by simpa using hle2)
      exact h3notP2 hmem2
    exact eq_exp_neg_one_of_bounds hgt2 hle1
  · intro n
    have hneq : (n : K) = algebraMap O K (n : O) := (map_natCast (algebraMap O K) n).symm
    rw [hneq, w.valuation_of_algebraMap]
    exact w.intValuation_le_one (n : O)
  · intro n hn
    have hneq : (n : K) = algebraMap O K (n : O) := (map_natCast (algebraMap O K) n).symm
    rw [hneq, w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
    intro hmem
    have hunder : (n : ℤ) ∈ P.under ℤ := by
      change algebraMap ℤ O (n : ℤ) ∈ P
      simpa using hmem
    rw [← Ideal.over_def P p] at hunder
    have hdvd : (q : ℤ) ∣ (n : ℤ) := Ideal.mem_span_singleton.mp hunder
    exact hn (Int.ofNat_dvd.mp hdvd)

lemma not_dvd_discr [NumberField K] (hd : AbsDiscrIsPowSeven K)
    {q : ℕ} (hq : Nat.Prime q) (he : ¬ q ∣ 7) : ¬ (q : ℤ) ∣ NumberField.discr K := by
  obtain ⟨n, hn⟩ := hd
  intro h
  have ha : q ∣ 7^n := by simpa [hn] using Int.natAbs_dvd_natAbs.mpr h
  exact he (hq.dvd_of_dvd_pow ha)

end MordellSeven

namespace PureThree
open OMA.S_mo_213033 MordellSeven Polynomial Module
variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Build the cubic algebra as a number field with a specified basis. -/
theorem cubic (K : Type) [Field K] [NumberField K] (h : ¬ (3 : ℤ) ∣ NumberField.discr K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : NumberField L)
      (t : L) (B : Basis (Fin 3) K L), t^3 = 3 ∧ B 0 = 1 ∧ B 1 = t ∧ B 2 = t^2 := by
  obtain ⟨v,hv,_⟩ := exists_valuation K 3 (by decide) (by simpa using h)
  simp only [Nat.cast_ofNat] at hv
  let f := (X^3 - C 3 : K[X])
  have hf : Irreducible f := by
    refine X_pow_sub_C_irreducible_of_prime (by decide) ?_
    intro b hb
    have he : (v b)^3 = WithZero.exp (-1 : ℤ) := by rw [← map_pow, hb, hv]
    have ne : v b ≠ 0 := by
      intro e
      rw [e, zero_pow (by decide : 3 ≠ 0)] at he
      exact WithZero.exp_ne_zero he.symm
    rw [← WithZero.exp_log ne, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at he
    norm_num at he
    omega
  let : Fact (Irreducible f) := ⟨hf⟩
  let D := AdjoinRoot.powerBasis hf.ne_zero
  let := Module.Finite.of_basis D.basis
  let := NumberField.of_module_finite K (AdjoinRoot f)
  have hd : D.dim = 3 := by
    unfold D
    rw [AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C ..
  let B := D.basis.reindex (finCongr hd)
  have hb (i : Fin 3) : B i = (AdjoinRoot.root f)^i.val := by
    unfold B
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, AdjoinRoot.root f,
    B, ?_, by simpa using hb 0, by simpa using hb 1, by simpa using hb 2⟩
  have he := AdjoinRoot.eval₂_root f
  simpa [f, sub_eq_zero, map_ofNat] using he

lemma coordinates {t : L} {B : Basis (Fin 3) K L}
    (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (z : L) :
    ∃ a b c : K, z = algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 := by
  refine ⟨B.repr z 0, B.repr z 1, B.repr z 2, ?_⟩
  simpa [Fin.sum_univ_succ, h0, h1, h2, Algebra.smul_def, add_assoc] using (B.sum_repr z).symm

lemma repr {t : L} {B : Basis (Fin 3) K L}
    (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (a b c : K) :
    ∀ i : Fin 3, B.repr (algebraMap K L a + algebraMap K L b * t +
      algebraMap K L c * t^2) i = ![a,b,c] i := by
  have he : algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 =
      a • B 0 + b • B 1 + c • B 2 := by simp [h0,h1,h2,Algebra.smul_def]
  rw [he]
  intro i
  fin_cases i <;> simp

variable {t : L} {B : Basis (Fin 3) K L}

lemma coefficients (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {a b c d e f : K}
    (h : algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 =
      algebraMap K L d + algebraMap K L e * t + algebraMap K L f * t^2) :
    a = d ∧ b = e ∧ c = f := by
  have hh (i : Fin 3) : ![a,b,c] i = ![d,e,f] i := by
    rw [← repr h0 h1 h2, ← repr h0 h1 h2 d e f,h]
  exact ⟨hh 0, hh 1, hh 2⟩

lemma square_expansion (ht : t^3 = 3) (a b c : K) :
    (algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2)^2 =
      algebraMap K L (a^2 + 6*b*c) + algebraMap K L (2*a*b + 3*c^2) * t +
      algebraMap K L (b^2 + 2*a*c) * t^2 := by
  simp only [map_add, map_pow, map_mul, map_ofNat]
  linear_combination (2*algebraMap K L b*algebraMap K L c+(algebraMap K L c)^2*t)*ht

end PureThree

namespace SevenClasses
open OMA.S_mo_213033 MordellSeven WithZero
variable {K : Type} [Field K] [NumberField K]

lemma even_prime (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) {p : ℕ} (hp : p.Prime)
    (h7 : p ≠ 7) (hdv : p ∣ n.natAbs) : p^2 ∣ n.natAbs := by
  obtain ⟨v,hv,_,hu⟩ := exists_valuation K p hp
    (not_dvd_discr hd hp (fun h => ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).elim
      hp.ne_one h7))
  have he : v (n : K) = v (n.natAbs : K) := by
    rcases Int.natAbs_eq n with hn|hn
    · simpa using congrArg (fun z : ℤ => v (z : K)) hn
    · simpa [v.map_neg] using congrArg (fun z : ℤ => v (z : K)) hn
  have ht := hs.map v
  rw [he] at ht
  obtain ⟨m,hm⟩ := hdv
  rw [hm,Nat.cast_mul,map_mul,hv] at ht
  rw [hm,sq]
  by_contra hn
  have hpm : ¬ p ∣ m := fun h => hn (mul_dvd_mul_left p h)
  rw [hu m hpm,mul_one,isSquare_iff_exists_sq] at ht
  obtain ⟨z,hz⟩ := ht
  exact no_sq_eq_exp_neg_one z hz.symm

lemma bad_sign (hd : AbsDiscrIsPowSeven K) {a : K}
    (ha : a = -1 ∨ a = 7) : ¬ IsSquare a := by
  obtain ⟨v,hv,_,hu⟩ := exists_valuation K 2 (by decide)
    (not_dvd_discr hd (q := 2) (by decide) (by decide))
  simp only [Nat.cast_ofNat] at hv
  have h7 : v 7 = 1 := by simpa using hu 7 (by decide)
  rintro ⟨z,hz⟩
  have hsq : v z ^ 2 = 1 := by
    rw [sq,← map_mul,← hz]
    rcases ha with h|h
    · rw [h,v.map_neg,map_one]
    · rwa [h]
  have h1 : v z = 1 := by
    rcases lt_trichotomy (v z) 1 with h|h|h
    · exact ((pow_lt_one₀ bot_le h (by decide : 2 ≠ 0)).ne hsq).elim
    · exact h
    · exact ((one_lt_pow₀ h (by decide : 2 ≠ 0)).ne hsq.symm).elim
  apply no_sq_eq_exp_neg_one (v (z+1))
  rw [← map_pow]
  rcases ha with rfl|rfl
  · rw [show (z+1)^2 = 2*z by linear_combination -hz,map_mul,hv,h1,mul_one]
  · have h4 : v 4 < v z := by
      rw [show (4 : K) = 2^2 by norm_num,map_pow,hv,h1,← exp_nsmul,← exp_zero,exp_lt_exp]
      norm_num
    rw [show (z+1)^2 = 2*(z+4) by linear_combination -hz,map_mul,
      v.map_add_eq_of_lt_left h4,h1,hv,mul_one]

lemma square_factor (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) (h : n.natAbs ≠ 1) (h7 : n.natAbs ≠ 7) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n.natAbs := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd h
  by_cases hp7 : p = 7
  · subst p
    obtain ⟨m,hm⟩ := hp'
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨q,hq,?_⟩
    by_cases hq7 : q = 7
    · subst q
      rw [hm,sq]
      exact mul_dvd_mul_left _ hq'
    exact even_prime hd hs hq hq7 (hm.symm ▸ dvd_mul_of_dvd_right hq' 7)
  exact ⟨p,hp,even_prime hd hs hp hp7 hp'⟩

theorem integral_class (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) :
    ∃ m : ℤ, n = m^2 ∨ n = -7*m^2 := by
  generalize he : n.natAbs = N
  induction N using Nat.strong_induction_on generalizing n with
  | h N ih =>
    by_cases hn : n = 0
    · exact ⟨0, .inl (by simp [hn])⟩
    by_cases h1 : n.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp h1 with e|e
      · exact ⟨1,.inl (by simpa using e)⟩
      · exact (bad_sign hd (.inl (by simp [e])) hs).elim
    by_cases h7 : n.natAbs = 7
    · rcases Int.natAbs_eq_iff.mp h7 with e|e
      · exact (bad_sign hd (.inr (by simp [e])) hs).elim
      · exact ⟨1,.inr (by simpa using e)⟩
    obtain ⟨p,hp,hp'⟩ := square_factor hd hs h1 h7
    have hdv : (p : ℤ)^2 ∣ n := Int.natAbs_dvd_natAbs.mp (by simpa using hp')
    obtain ⟨k,rfl⟩ := hdv
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    have hlt : k.natAbs < N := by
      rw [← he,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hk) (one_lt_pow₀ hp.one_lt (by decide))
    have hs' : IsSquare (k : K) := by
      push_cast at hs
      have hpK : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
      simpa [hpK] using hs.div (IsSquare.sq (p : K))
    obtain ⟨m,hm|hm⟩ := ih _ hlt hs' rfl
    · exact ⟨p*m,.inl (by rw [hm];ring)⟩
    · exact ⟨p*m,.inr (by rw [hm];ring)⟩

/-- A rational number becomes a square only in the trivial class or the
class of −7. This includes arbitrary nonnormal fields. -/
theorem rational_class (hd : AbsDiscrIsPowSeven K)
    {q : ℚ} (hs : IsSquare (q : K)) :
    ∃ m : ℚ, q = m^2 ∨ q = -7*m^2 := by
  have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : ((q.num * q.den : ℤ) : ℚ) = q * (q.den : ℚ)^2 := by
    push_cast
    rw [← Rat.den_mul_eq_num];ring
  have hh : IsSquare ((q.num * q.den : ℤ) : K) := by
    have he' := congrArg (fun x : ℚ => (x : K)) he
    simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] at he'
    rw [he']
    exact hs.mul (IsSquare.sq _)
  obtain ⟨m,hm|hm⟩ := integral_class hd hh
  · refine ⟨m/(q.den : ℚ), .inl ?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hn),← he,hm,Int.cast_pow]
  · refine ⟨m/(q.den : ℚ), .inr ?_⟩
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hn),← he,hm]
    push_cast
    rfl

end SevenClasses

namespace DyadicClass
variable {K L : Type} [Field K] [Field L] [Algebra K L]

lemma multiplication {t : L} (ht : t^3 = 3) (a b c p q r : K) :
    (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2) *
    (algebraMap K L p + algebraMap K L q*t + algebraMap K L r*t^2) =
    algebraMap K L (a*p+3*b*r+3*c*q) + algebraMap K L (a*q+b*p+3*c*r)*t +
      algebraMap K L (a*r+b*q+c*p)*t^2 := by
  simp only [map_add,map_mul,map_ofNat]
  linear_combination (algebraMap K L b*algebraMap K L r + algebraMap K L c*algebraMap K L q +
    algebraMap K L c*algebraMap K L r*t)*ht

end DyadicClass

namespace MordellQuadrics
open PureThree
variable {K L : Type} [Field K] [Field L] [Algebra K L]

lemma pair {t : L} {D : Module.Basis (Fin 3) K L}
    (ht : t^3 = 3) (h0 : D 0 = 1) (h1 : D 1 = t) (h2 : D 2 = t^2)
    {x a b c : K} {z : L}
    (h : algebraMap K L x - t =
      (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2)*z^2) :
    ∃ p q r : K,
      a*(2*p*q+3*r^2) + b*(p^2+6*q*r) + 3*c*(q^2+2*p*r) = -1 ∧
      a*(q^2+2*p*r) + b*(2*p*q+3*r^2) + c*(p^2+6*q*r) = 0 := by
  obtain ⟨p,q,r,rfl⟩ := coordinates h0 h1 h2 z
  rw [square_expansion ht,DyadicClass.multiplication ht] at h
  have he := coefficients h0 h1 h2 (h.symm.trans
    (show _ = algebraMap K L x + algebraMap K L (-1)*t + algebraMap K L 0*t^2 by
      simp [sub_eq_add_neg]))
  exact ⟨p,q,r,he.2⟩

end MordellQuadrics

namespace MordellDegree
open OMA.S_mo_213033 Module
variable {K : Type} [Field K] [NumberField K]

theorem no_rational_x (h₁ : H1) (h₂ : H2) {K : Type} [Field K] [NumberField K] (hd : AbsDiscrIsPowSeven K)
    (x : ℚ) (y : K) : y^2 ≠ (x : K)^3 - 3 := by
  intro h
  have hs : IsSquare ((x^3-3 : ℚ) : K) := by
    push_cast
    rw [← h]
    exact IsSquare.sq _
  obtain ⟨m,hm|hm⟩ := SevenClasses.rational_class hd hs
  · exact h₁ x m hm.symm
  · apply h₂ (-7*x) (49*m)
    linear_combination 343*hm

/-- A rational line and a quadratic relation on x would give a third,
rational point. This computation works in any degree. -/
theorem line (h₁ : H1) (h₂ : H2) (hd : AbsDiscrIsPowSeven K) {x y : K} (h : y^2 = x^3 - 3)
    (a b c d : ℚ) (hy : y = a*x + b) (hx : x^2 = c*x + d) : False := by
  let r := a^2-c
  let A := d-c*r-2*a*b
  let D := -d*r-b^2-3
  have hr : r + c = a^2 := by unfold r; ring
  have he : (A : K)*x + D = 0 := by
    unfold A D r
    push_cast
    rw [hy] at h
    linear_combination -h - (x - ((a:K)^2-c))*hx
  have ha : A = 0 := by
    by_contra hn
    have hx' : x = ((-D/A : ℚ) : K) := by
      push_cast
      rw [eq_div_iff (by exact_mod_cast hn : (A : K) ≠ 0)]
      linear_combination he
    rw [hx'] at h
    exact no_rational_x h₁ h₂ hd _ y h
  have hb : D = 0 := by
    rw [ha,Rat.cast_zero,zero_mul,zero_add] at he
    exact_mod_cast he
  apply h₁ r (a*r+b)
  unfold A at ha
  unfold D at hb
  linear_combination -r*ha - hb - r^2*hr

/-- The pair x, 1 is linearly independent for any affine point. -/
theorem independent (h₁ : H1) (h₂ : H2) (hd : AbsDiscrIsPowSeven K) {x y : K} (h : y^2 = x^3 - 3) :
    LinearIndependent ℚ ![x,1] := by
  rw [linearIndependent_fin2]
  refine ⟨one_ne_zero,?_⟩
  intro a ha
  have hx : (a : K) = x := by simpa [Algebra.smul_def] using ha
  rw [← hx] at h
  exact no_rational_x h₁ h₂ hd a y h

theorem quadratic (h₁ : H1) (h₂ : H2) (hd : AbsDiscrIsPowSeven K) {x y : K} (h : y^2 = x^3 - 3) :
    3 ≤ finrank ℚ K := by
  by_contra! ht
  have hi := independent h₁ h₂ hd h
  have he := hi.fintype_card_le_finrank
  simp only [Fintype.card_fin] at he
  have hg := hi.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin];omega)
  rw [Matrix.range_cons_cons_empty] at hg
  have rep (z : K) : ∃ a b : ℚ, z = a*x + b := by
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp
      (show z ∈ Submodule.span ℚ ({x,1} : Set K) by rw [hg];trivial)
    exact ⟨a,b,by simpa [Algebra.smul_def] using hab.symm⟩
  obtain ⟨a,b,ha⟩ := rep y
  obtain ⟨c,d,hc⟩ := rep (x^2)
  exact line h₁ h₂ hd h a b c d ha hc

end MordellDegree


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_213033.main := by
  classical
  intro h₁ h₂ h₃ h₄
  refine ⟨⟨0,0,0,0,-3⟩,?_,?_⟩
  · constructor
    apply isUnit_iff_ne_zero.mpr
    norm_num [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  intro K _ _ hd P
  cases P with
  | zero => rfl
  | @some x y h =>
    have he := (WeierstrassCurve.Affine.nonsingular_iff x y).mp h
    have hh := (WeierstrassCurve.Affine.equation_iff x y).mp he.1
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map] at hh
    have hc : y^2 = x^3 - 3 := by linear_combination hh
    obtain ⟨N,_,_,_,f,hN⟩ := SevenClosure.galois_envelope K hd
    have hg : (f y)^2 = (f x)^3-3 := by
      simpa only [map_pow,map_sub,map_ofNat] using congrArg f hc
    obtain ⟨E,_,_,_,hE,a,b,hab,hs⟩ := SevenClosure.separate hN hg
    have hl := MordellDegree.quadratic h₁ h₂ hE hab
    have hn : ¬ (3 : ℤ) ∣ NumberField.discr E := by
      simpa using MordellSeven.not_dvd_discr hE (q := 3) (by decide) (by decide)
    obtain ⟨L,_,_,_,t,D,ht,h0,h1,h2⟩ := PureThree.cubic E hn
    obtain ⟨S,hS,hcard,hpair,hrep⟩ := h₃ E hE a b hab hs L t D ht h0 h1 h2
    exfalso
    apply (not_lt_of_ge hcard)
    apply h₄ E hE hl L t D ht h0 h1 h2 S hS hpair
    intro u hu
    obtain ⟨hns,hm,hv,hmin,hloc,e,z,hz⟩ := hrep u hu
    obtain ⟨i,j,k,hijk⟩ := PureThree.coordinates h0 h1 h2 u
    rw [hijk] at hz
    obtain ⟨p,q,r,hp,hq⟩ := MordellQuadrics.pair ht h0 h1 h2 hz
    exact ⟨hns,hm,hv,hmin,hloc,i,j,k,p,q,r,hijk,hp,hq⟩

end OMA.R_mo_213033_R2
