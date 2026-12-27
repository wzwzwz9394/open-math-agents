import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/drdedge/open-math-agents/blob/b13f2c6d868e26159d2230a7f9c73fc18bf1d6e9/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/244c5f674fb8dd409f90f8647a5e5e488ba245c3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.lean#L29-L97

/-! Extending the arithmetic coefficient field and the original inertia action. -/

namespace KummerInertia

section Ramification
open NumberField IsDedekindDomain


private lemma index_card {R S : Type} [CommRing R] [IsDomain R] [Ring.HasFiniteQuotients R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [Module.Flat R S]
    (A : Type) [Group A] [Finite A] [MulSemiringAction A S] [IsGaloisGroup A R S]
    {P : Ideal R} [P.IsPrime] (hp : P ≠ ⊥) (Q : Ideal S) [Q.IsPrime] [Q.LiesOver P] :
    Q.ramificationIdx R = Nat.card (Q.inertia A) := by
  haveI : Finite (R ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hp
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := A) P Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q A]


variable (F M : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    [Field M] [NumberField M] [IsGalois ℚ M] [Algebra F M]

private lemma restriction (p : ℕ) (hp : p.Prime)
    (P : HeightOneSpectrum (𝓞 F)) [P.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver P.asIdeal] :
    ∀ σ ∈ P.asIdeal.inertia (F ≃ₐ[ℚ] F),
      ∃ τ ∈ Q.inertia (M ≃ₐ[ℚ] M), τ.restrictNormal F = σ := by
  haveI : IsGalois F M := IsGalois.tower_top_of_isGalois ℚ F M
  let I := Q.inertia (M ≃ₐ[ℚ] M)
  let J := P.asIdeal.inertia (F ≃ₐ[ℚ] F)
  let H := Q.inertia (M ≃ₐ[F] M)
  let r : I →* (F ≃ₐ[ℚ] F) := (AlgEquiv.restrictNormalHom F).comp I.subtype
  have hr : r.range ≤ J := by
    rintro _ ⟨τ, rfl⟩
    intro x
    apply (Ideal.mem_of_liesOver Q P.asIdeal _).mpr
    rw [map_sub]
    have he : algebraMap (𝓞 F) (𝓞 M) (r τ • x) =
        τ.val • algebraMap (𝓞 F) (𝓞 M) x := by
      apply Subtype.ext
      exact τ.val.restrictNormal_commutes F (x : F)
    rw [he]
    exact τ.property _
  have hker : Nat.card r.ker ≤ Nat.card H := by
    have hf (τ : r.ker) (x : F) :
        τ.val.val (algebraMap F M x) = algebraMap F M x := by
      rw [← AlgEquiv.restrictNormal_commutes]
      change algebraMap F M (r τ.val x) = _
      rw [show r τ.val = 1 from τ.property]
      rfl
    let a (τ : r.ker) : M ≃ₐ[F] M := { τ.val.val.toRingEquiv with commutes' := hf τ }
    let i (τ : r.ker) : H := ⟨a τ, fun x => τ.val.property x⟩
    apply Nat.card_le_card_of_injective i
    intro σ τ he
    apply Subtype.ext
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun h : H => h.val x) he
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  haveI : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp'.ne_zero
  haveI : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q P.asIdeal _
  haveI : IsGaloisGroup (M ≃ₐ[F] M) (𝓞 F) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[F] M) (𝓞 F) (𝓞 M) F M
  haveI : IsGaloisGroup (M ≃ₐ[ℚ] M) ℤ (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[ℚ] M) ℤ (𝓞 M) ℚ M
  haveI : IsGaloisGroup (F ≃ₐ[ℚ] F) ℤ (𝓞 F) :=
    IsGaloisGroup.of_isFractionRing (F ≃ₐ[ℚ] F) ℤ (𝓞 F) ℚ F
  have he : Nat.card J * Nat.card H = Nat.card I := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) P.asIdeal Q
    rw [index_card (F ≃ₐ[ℚ] F) hp0 P.asIdeal, index_card (M ≃ₐ[F] M) P.ne_bot Q,
      index_card (M ≃ₐ[ℚ] M) hp0 Q] at h
    exact h.symm
  have hfull : r.range = J := by
    apply Subgroup.eq_of_le_of_card_ge hr
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos : 0 < Nat.card H)
    rw [he, Subgroup.card_eq_card_quotient_mul_card_subgroup r.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange r).toEquiv]
    exact Nat.mul_le_mul_left _ hker
  intro σ hσ
  obtain ⟨τ, hτ⟩ : σ ∈ r.range := hfull.symm ▸ (show σ ∈ J from hσ)
  exact ⟨τ.val, τ.property, hτ⟩

end Ramification

section RationalPrime

open NumberField Ideal IsDedekindDomain

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]


private lemma place (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.LiesOver (Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ)}) := by
  refine ⟨?_⟩
  change Ideal.span {((Rat.HeightOneSpectrum.natGenerator v) : ℤ)} =
    v.asIdeal.comap (algebraMap ℤ (𝓞 ℚ))
  rw [Rat.HeightOneSpectrum.span_natGenerator, ← Ideal.comap_symm]
  ext z
  rw [Ideal.mem_comap, Ideal.mem_comap]
  have he : (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom =
      algebraMap ℤ (𝓞 ℚ) := Subsingleton.elim _ _
  exact iff_of_eq (congrArg (fun t => t ∈ v.asIdeal) (DFunLike.congr_fun he z))

end RationalPrime

section Coefficients

open IsDedekindDomain NumberField

abbrev Closure := AlgebraicClosure ℚ

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 700000 in
/-- Simultaneous enlargement of the given coefficient embedding. -/
theorem enlarge (j : L →+* Closure) (S : Set Closure) (hS : S.Finite) (m : ℕ)
    (hm : m ≠ 0) :
    ∃ E : IntermediateField ℚ Closure, NumberField E ∧ IsGalois ℚ E ∧ S ⊆ E ∧
      (∃ ζ : E, IsPrimitiveRoot ζ m) ∧ (∃ ξ : E, IsPrimitiveRoot ξ 3) ∧
      ∃ α : L →ₐ[ℚ] E, ∀ a : L, E.val (α a) = j a := by
  classical
  haveI : IsAlgClosure ℚ Closure := by
    have h : @IsAlgClosure ℚ Closure _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  haveI : IsGalois ℚ Closure := ⟨⟩
  haveI : NeZero (m : Closure) := ⟨Nat.cast_ne_zero.mpr hm⟩
  haveI : NeZero ((3 : ℕ) : Closure) := ⟨Nat.cast_ne_zero.mpr (by decide)⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Closure m
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Closure 3
  let δ := j.toRatAlgHom
  obtain ⟨d,hd⟩ := Field.exists_primitive_element ℚ L
  let Z := insert (δ d) (insert ζ (insert ξ S))
  haveI : Finite Z := (((hS.insert ξ).insert ζ).insert (δ d)).to_subtype
  let E' := FiniteGaloisIntermediateField.adjoin ℚ Z
  let E := E'.toIntermediateField
  have hz : Z ⊆ E := FiniteGaloisIntermediateField.subset_adjoin ℚ Z
  have hdE : δ d ∈ E := hz (Set.mem_insert _ _)
  have hδ : ∀ a : L, δ a ∈ E := by
    have h : IntermediateField.adjoin ℚ {d} ≤ IntermediateField.comap δ E :=
      IntermediateField.adjoin_simple_le_iff.mpr hdE
    rw [hd] at h
    exact fun a => h (show a ∈ (⊤ : IntermediateField ℚ L) from trivial)
  let α : L →ₐ[ℚ] E := δ.codRestrict E.toSubalgebra hδ
  have hζ' : ζ ∈ E := hz (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hξ' : ξ ∈ E := hz (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  haveI : FiniteDimensional ℚ E := E'.finiteDimensional
  refine ⟨E,NumberField.of_module_finite ℚ E,E'.isGalois,?_,
    ⟨⟨ζ,hζ'⟩,IsPrimitiveRoot.of_map_of_injective (f := E.val) hζ E.val.injective⟩,
    ⟨⟨ξ,hξ'⟩,IsPrimitiveRoot.of_map_of_injective (f := E.val) hξ E.val.injective⟩,
    α,fun _ => rfl⟩
  intro x hx
  exact hz (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)))

/-- The excluded prime condition is preserved in every coefficient extension. -/
theorem survives (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ)
    (hm : ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ m)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver v.asIdeal] :
    (m : 𝓞 L ⧸ P) ≠ 0 := by
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv v
  haveI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := place v
  haveI : P.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans P v.asIdeal _
  intro h
  have hP : (m : 𝓞 L) ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact h)
  have hz : (m : ℤ) ∈ Ideal.span {(p : ℤ)} := by
    apply (Ideal.mem_of_liesOver P _ _).mpr
    rw [map_natCast]
    exact hP
  rw [residueField_card_eq_prime] at hm
  exact hm (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hz))

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] [Algebra L M]

theorem lift_at_place (v : HeightOneSpectrum (𝓞 ℚ))
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ P : Ideal (𝓞 M), P.IsPrime ∧ P ≠ ⊥ ∧ P.LiesOver Q ∧ P.LiesOver v.asIdeal ∧
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), ∃ τ ∈ P.inertia (M ≃ₐ[ℚ] M),
        ∀ a : L, τ (algebraMap L M a) = algebraMap L M (σ a) := by
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ
  obtain ⟨P,hP,hPQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) Q
  haveI : P.IsPrime := hP.isPrime
  haveI : P.LiesOver Q := hPQ
  let p : ℕ := Rat.HeightOneSpectrum.primesEquiv v
  let q : HeightOneSpectrum (𝓞 L) := ⟨Q,inferInstance,hQ⟩
  haveI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := place v
  haveI : q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q v.asIdeal _
  haveI : P.LiesOver q.asIdeal := hPQ
  refine ⟨P,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot hQ P,hPQ,
    Ideal.LiesOver.trans P Q _,?_⟩
  intro σ hσ
  obtain ⟨τ,hτ,he⟩ := restriction L M p (Rat.HeightOneSpectrum.primesEquiv v).2 q P σ hσ
  refine ⟨τ,hτ,fun a => ?_⟩
  rw [← he]
  exact (τ.restrictNormal_commutes L a).symm

end Coefficients

section Extend

open IsDedekindDomain NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem extend_inertia (E : IntermediateField ℚ Closure) [NumberField E] [IsGalois ℚ E]
    [Algebra L E] (j : L →+* Closure) (hj : ∀ a : L, E.val (algebraMap L E a) = j a)
    (σ : L ≃ₐ[ℚ] L) (τ : E ≃ₐ[ℚ] E)
    (hτ : ∀ a : L, τ (algebraMap L E a) = algebraMap L E (σ a)) :
    ∃ g : Closure ≃+* Closure, (∀ b : E, g (E.val b) = E.val (τ b)) ∧
      ∀ a : L, g (j a) = j (σ a) := by
  haveI : IsAlgClosure ℚ Closure := by
    have h : @IsAlgClosure ℚ Closure _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  let g := τ.liftNormal Closure
  have hg (b : E) : g (E.val b) = E.val (τ b) := τ.liftNormal_commutes Closure b
  refine ⟨g.toRingEquiv,hg,?_⟩
  intro a
  change g (j a) = j (σ a)
  rw [← hj, hg, hτ, hj]

set_option maxHeartbeats 1200000 in
/-- The chosen prime and coefficient field work for the whole inertia group.
No unramifiedness of the coefficient extension is needed. -/
theorem simultaneous (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ) (hm : m ≠ 0)
    (hv : ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ m)
    (j : L →+* Closure) (ι : Closure →+* ℂ) (S : Set Closure) (hS : S.Finite)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ (E : IntermediateField ℚ Closure) (_ : NumberField E) (_ : IsGalois ℚ E)
      (_ : Algebra L E) (ψ : E →+* ℂ) (P : Ideal (𝓞 E)),
      S ⊆ E ∧ (∀ a : L, E.val (algebraMap L E a) = j a) ∧
      (∀ b : E, ψ b = ι (E.val b)) ∧ (∀ a : L, ψ (algebraMap L E a) = ι (j a)) ∧
      (∃ ζ : E, IsPrimitiveRoot ζ m) ∧ (∃ ξ : E, IsPrimitiveRoot ξ 3) ∧
      P.IsPrime ∧ P ≠ ⊥ ∧ P.LiesOver Q ∧ P.LiesOver v.asIdeal ∧
      (m : 𝓞 E ⧸ P) ≠ 0 ∧
      ∀ σ ∈ Q.inertia (L ≃ₐ[ℚ] L), ∃ τ ∈ P.inertia (E ≃ₐ[ℚ] E),
        (∀ a : L, τ (algebraMap L E a) = algebraMap L E (σ a)) ∧
        ∃ g : Closure ≃+* Closure, (∀ b : E, g (E.val b) = E.val (τ b)) ∧
          ∀ a : L, g (j a) = j (σ a) := by
  obtain ⟨E,hN,hG,hsub,hζ,hξ,α,hα⟩ := enlarge j S hS m hm
  letI : NumberField E := hN
  letI : IsGalois ℚ E := hG
  letI : Algebra L E := α.toRingHom.toAlgebra
  have hj (a : L) : E.val (algebraMap L E a) = j a := hα a
  obtain ⟨P,hP,hne,hPQ,hPv,lift⟩ := lift_at_place (M := E) v Q
  letI : P.IsPrime := hP
  letI : P.LiesOver v.asIdeal := hPv
  refine ⟨E,hN,hG,α.toRingHom.toAlgebra,ι.comp E.val.toRingHom,P,hsub,hj,fun _ => rfl,
    fun a => congrArg ι (hj a),hζ,hξ,hP,hne,hPQ,hPv,survives v m hv P,?_⟩
  intro σ hσ
  obtain ⟨τ,hτ,hc⟩ := lift σ hσ
  exact ⟨τ,hτ,hc,extend_inertia E j hj σ τ hc⟩

end Extend

end KummerInertia

open NumberField IsDedekindDomain KummerInertia

set_option maxHeartbeats 950000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro v m hm hv l hl h K L _ _ _ j ι S hS Q hQ hQv
  obtain ⟨E,hE,gE,alg,ψ,P,hsub,hj,_,_,hζ,hξ,hP,hP₀,_,hPv,hPm,lift⟩ :=
    simultaneous v m hm hv j ι S hS Q
  have hn : ¬ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ l := by
    rw [KummerInertia.residueField_card_eq_prime] at h ⊢
    intro hd
    rcases (Nat.dvd_prime hl).mp hd with he | he
    · exact (Rat.HeightOneSpectrum.primesEquiv v).2.ne_one he
    · exact h he
  refine ⟨E,hE,gE,alg,P,hsub,hj,hζ,hξ,hP,hP₀,hPm,survives v l hn P,?_⟩
  intro σ hσ
  obtain ⟨τ,hτ,_,hg⟩ := lift σ hσ
  exact ⟨τ,hτ,hg⟩
