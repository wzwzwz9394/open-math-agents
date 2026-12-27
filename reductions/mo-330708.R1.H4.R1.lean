import OMAReductions.R_mo_330708_R1

/-!
# Finding a transposition by a filtered trace

Credit: @PythonProgrammer77. Parent reduction by @SirMacke.
The cusp construction in the parent is separated from the local
geometry of that cusp. No Galois action on a special fibre, choice
of a decomposition group, or assertion of simple ramification is
assumed.

H1 asks for a divisorial specialization of a generic marked plane
section to a section with a simple cusp and two nodes. All the
other marked planes are simply written in a common affine chart.
There are no regularity or distinctness requirements on their
specializations. The slope z is an arbitrary nonzero relative
weight of the two other marks in the kernel of the Hessian.
The cubic test allows all quadratic corrections tangent to the
fixed plane. Such corrections have no effect in a null direction.

H2 is local geometry. There is a pole of the derivative of a marked
coordinate in some regular coefficient direction. Distinct planes
can specialize together only at the cuspidal plane, with at most two
in that fibre. The two assertions involve neither a choice of
inertia element nor a lower bound of two on that fibre.

The proof below produces a single automorphism which changes the
marked coordinate while preserving all the plane reductions. It
uses a trace over the entire finite tuple orbit. A squared factor
eliminates each undesired conjugate together with its derivative.
The residual trace over coincident reductions has unit weight in
characteristic zero. This forces the desired motion.
-/

namespace OMA.R_mo_330708_R1_H4_R1
open OMA.S_mo_330708 IsLocalRing

section
open MvPolynomial Function Matrix

/-- Existence of a divisorial degeneration. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d →
  let K := GenericSurfaceField k d
  let E := AlgebraicClosure K
  let T := TritangentPlanes k d
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : CharZero (ResidueField R)) (_ : Algebra k R) (_ : Algebra.EssFiniteType k R)
    (f : R →ₐ[k] E) (c : Monom4 d → R) (a : Monom4 d) (P : T)
    (U : T → Fin 4 → R) (V : T → Fin 3 → Fin 4 → R) (m : T → Fin 3 → R),
  let L := ResidueField R
  let r := residue R
  let F := ∑ t, monomial (monom4Exp t) (c t)
  let G := MvPolynomial.map r F
  let u := r ∘ U P
  let v i := r ∘ V P i
  let b := r ∘ m P
  let H i := of fun l j => eval (v i) (pderiv j (pderiv l G))
  Injective f ∧ f ∘ c = algebraMap K E ∘ algebraMap (MvPolynomial (Monom4 d) k) K ∘ X ∧
  AlgebraicIndependent k (fun i : {j // j ≠ a} => r (c i)) ∧
  Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (r ∘ c))) L ∧
  (∀ Q, U Q 0 = 1) ∧ (∀ Q i, V Q i 0 = 1) ∧
  (∀ Q, ∃ h, Projectivization.mk _ (f ∘ U Q) h = Q.val) ∧
  (∀ Q, Injective (V Q)) ∧
  (∀ Q i, U Q ⬝ᵥ V Q i = 0 ∧ eval (V Q i) F = 0 ∧
    ∀ l, eval (V Q i) (pderiv l F) = m Q i * U Q l) ∧
  Injective v ∧
  Surjective (mulVec (of ![b 0 • v 0,b 1 • v 1,b 2 • v 2,Pi.single 0 1])) ∧
  (∃ z s : L, z ≠ 0 ∧ vecMul (v 1 + z • v 2) (H 0) = s • u) ∧
  ∃ j, ∀ i, ∀ (x : Fin 4 → L) (l : L), x 0 = 0 → u ⬝ᵥ x = 0 → (H i).mulVec x = l • u → x ≠ 0 →
    i = 0 ∧ x j ≠ 0 ∧ ∀ y : Fin 4 → L, y 0 = 0 → u ⬝ᵥ y = 0 →
    let B := Polynomial.C (R := L)
    let Z : Polynomial L := Polynomial.X
    let γ t := B (v i t) + Z * B (x t) + Z ^ 2 * B (y t)
    (eval₂Hom B γ G).coeff 3 ≠ 0

/-- Differential and fibre bounds, with the elementary chart compatibilities. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d →
  let K := GenericSurfaceField k d
  let E := AlgebraicClosure K
  let T := TritangentPlanes k d
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero (ResidueField R)] [Algebra k R] [Algebra.EssFiniteType k R]
    (f : R →ₐ[k] E) (c : Monom4 d → R) (a : Monom4 d) (P : T)
    (U : T → Fin 4 → R) (V : T → Fin 3 → Fin 4 → R) (m : T → Fin 3 → R),
  let L := ResidueField R
  let r := residue R
  let F := ∑ t, monomial (monom4Exp t) (c t)
  let G := MvPolynomial.map r F
  let u := r ∘ U P
  let v i := r ∘ V P i
  let b := r ∘ m P
  let H i := of fun l j => eval (v i) (pderiv j (pderiv l G))
  (Injective f ∧ f ∘ c = algebraMap K E ∘ algebraMap (MvPolynomial (Monom4 d) k) K ∘ X ∧
  AlgebraicIndependent k (fun i : {j // j ≠ a} => r (c i)) ∧
  Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (r ∘ c))) L ∧
  (∀ Q, U Q 0 = 1) ∧ (∀ Q i, V Q i 0 = 1) ∧
  (∀ Q, ∃ h, Projectivization.mk _ (f ∘ U Q) h = Q.val) ∧
  (∀ Q, Injective (V Q)) ∧
  (∀ Q i, U Q ⬝ᵥ V Q i = 0 ∧ eval (V Q i) F = 0 ∧
    ∀ l, eval (V Q i) (pderiv l F) = m Q i * U Q l) ∧
  Injective v ∧
  Surjective (mulVec (of ![b 0 • v 0,b 1 • v 1,b 2 • v 2,Pi.single 0 1])) ∧
  (∃ z s : L, z ≠ 0 ∧ vecMul (v 1 + z • v 2) (H 0) = s • u) ∧
  ∃ j, ∀ i, ∀ (x : Fin 4 → L) (l : L), x 0 = 0 → u ⬝ᵥ x = 0 → (H i).mulVec x = l • u → x ≠ 0 →
    i = 0 ∧ x j ≠ 0 ∧ ∀ y : Fin 4 → L, y 0 = 0 → u ⬝ᵥ y = 0 →
    let B := Polynomial.C (R := L)
    let Z : Polynomial L := Polynomial.X
    let γ t := B (v i t) + Z * B (x t) + Z ^ 2 * B (y t)
    (eval₂Hom B γ G).coeff 3 ≠ 0) →
  let g := tritangentAction k d
  Finite T ∧ (∀ (σ : E ≃ₐ[K] E) Q, σ ∘ f ∘ U Q = f ∘ U (g σ Q)) ∧
  (∀ σ : E ≃ₐ[K] E, ∃ i, σ ∘ f ∘ V P 0 = f ∘ V (g σ P) i) ∧
  (∃ D : Derivation k E E, ∃ j, (∀ i, D (f (c i)) ∈ f.range) ∧ D (f (V P 0 j)) ∉ f.range) ∧
  (∀ Q W, Q ≠ W → r ∘ U Q = r ∘ U W → r ∘ U Q = u) ∧
  ∀ Q W, Q ≠ P → W ≠ P → r ∘ U Q = u → r ∘ U W = u → Q = W

end

noncomputable section
open IsLocalRing
variable {k R E Y : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E] [Fintype Y]

lemma adjust_trace (f : R →ₐ[k] E) (D : Derivation k E E) (B : Submonoid (Y → R))
    (w : Y → R) (v : Y → E) (h : (∀ b ∈ B, (∑ y, (f (w y) * D (f (b y)) + v y * f (b y))) ∈ f.range)) (u : Y → R)
    (hu : u ∈ B) (a : R) :
    ∀ b ∈ B, (∑ y, (f ((u y - a)*w y) * D (f (b y)) +
      ((f (u y)-f a)*v y + f (w y)*D (f (u y))) * f (b y))) ∈ f.range := by
  intro b hb
  have he := sub_mem (h (u*b) (B.mul_mem hu hb))
    (mul_mem (show f a ∈ f.range from ⟨a,rfl⟩) (h b hb))
  rw [Finset.mul_sum,← Finset.sum_sub_distrib] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [Pi.mul_apply,map_mul,map_sub,Derivation.leibniz,smul_eq_mul]
  ring

lemma filter_trace [IsLocalRing R] (f : R →ₐ[k] E) (D : Derivation k E E)
    (B : Submonoid (Y → R)) (o : Y)
    (ht : ∀ b ∈ B, D (∑ y, f (b y)) ∈ f.range) (s : Finset Y)
    (hs : ∀ y ∈ s, ¬ (∀ b ∈ B, residue R (b y) = residue R (b o))) :
    ∃ (w : Y → R) (v : Y → E), (∀ b ∈ B, (∑ y, (f (w y) * D (f (b y)) + v y * f (b y))) ∈ f.range) ∧
      (∀ y ∈ s, w y = 0 ∧ v y = 0) ∧ residue R (w o) ≠ 0 ∧
      ∀ y, (∀ b ∈ B, residue R (b y) = residue R (b o)) → residue R (w y) = residue R (w o) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,0,?_,by simp,by simp,by simp⟩
    intro b hb
    simpa [map_sum] using ht b hb
  | insert i s hi ih =>
    obtain ⟨w,v,h,hz,hn,he⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    have h' := hs i (Finset.mem_insert_self i s)
    push Not at h'
    obtain ⟨u,hu,hne⟩ := h'
    have h₁ := adjust_trace f D B w v h u hu (u i)
    have h₂ := adjust_trace f D B _ _ h₁ u hu (u i)
    refine ⟨_,_,h₂,fun y hy => ?_,?_,fun y hy => ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · simp
      · simp [(hz y hy).1,(hz y hy).2]
    · simp [hn,sub_ne_zero.mpr hne.symm]
    · simp only [map_mul,map_sub,he y hy,hy u hu]
end
noncomputable section
open IsLocalRing
variable {k R E Y : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E] [Fintype Y]
  [IsLocalRing R] [CharZero (ResidueField R)]

theorem trace_moves (f : R →ₐ[k] E) (D : Derivation k E E)
    (B : Submonoid (Y → R)) (o : Y)
    (ht : ∀ b ∈ B, D (∑ y, f (b y)) ∈ f.range)
    (x : Y → R) (hx : x ∈ B) (hp : D (f (x o)) ∉ f.range) :
    ∃ y, (∀ b ∈ B, residue R (b y) = residue R (b o)) ∧ x y ≠ x o := by
  classical
  by_contra! hn
  let s := Finset.univ.filter (fun y => ¬ (∀ b ∈ B, residue R (b y) = residue R (b o)))
  obtain ⟨w,v,h,hz,hw,he⟩ := filter_trace f D B o ht s (fun y hy => (Finset.mem_filter.mp hy).2)
  have hz' (y) (hy : ¬ (∀ b ∈ B, residue R (b y) = residue R (b o))) : w y = 0 ∧ v y = 0 :=
    hz y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  have hu : IsUnit (∑ y, w y) := by
    let t := Finset.univ.filter (fun y => ∀ b ∈ B, residue R (b y) = residue R (b o))
    have h₀ : o ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => rfl⟩
    have h₁ : (∑ y, residue R (w y)) = ∑ _y ∈ t, residue R (w o) := by
      rw [← Finset.sum_filter_of_ne (p := fun y => ∀ b ∈ B, residue R (b y) = residue R (b o)) (by
        intro y _ hne
        by_contra hy
        exact hne (by rw [(hz' y hy).1,map_zero]))]
      exact Finset.sum_congr rfl (fun y hy => he y (Finset.mem_filter.mp hy).2)
    rw [← residue_ne_zero_iff_isUnit,map_sum,h₁,Finset.sum_const,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨o,h₀⟩).ne') hw
  have hr : f (∑ y, w y) * D (f (x o)) ∈ f.range := by
    have hh := sub_mem (h x hx) (mul_mem (show f (x o) ∈ f.range from ⟨_,rfl⟩)
      (h 1 B.one_mem))
    rw [Finset.mul_sum,← Finset.sum_sub_distrib] at hh
    rw [map_sum,Finset.sum_mul]
    convert hh using 1
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : (∀ b ∈ B, residue R (b y) = residue R (b o))
    · simp [hn y hy,mul_comm]
    · simp [(hz' y hy).1,(hz' y hy).2]
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at hr
  apply hp
  have h₁ := mul_mem (show f (↑u⁻¹ : R) ∈ f.range from ⟨_,rfl⟩) hr
  rwa [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul] at h₁
end
noncomputable section
open IsLocalRing
variable {k R E F I : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]
  [Field F] [Algebra F E] [Algebra.IsAlgebraic F E] [Finite I]

lemma tuple_finite (F : Type) [Field F] [Algebra F E] [Algebra.IsAlgebraic F E] (z : I → E) :
    (MulAction.orbit (E ≃ₐ[F] E) z).Finite := by
  classical
  let p := fun i => (minpoly F (z i)).aroots E
  have h : (Set.pi Set.univ (fun i => {a | a ∈ p i})).Finite :=
    Set.Finite.pi (fun i => (p i).toFinset.finite_toSet.subset (by intro a ha;exact Multiset.mem_toFinset.mpr ha))
  apply h.subset
  rintro _ ⟨σ,rfl⟩ i _
  change σ (z i) ∈ (minpoly F (z i)).aroots E
  rw [Polynomial.mem_aroots,Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  exact ⟨minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic (z i)).isIntegral,rfl⟩

variable [IsLocalRing R] [CharZero (ResidueField R)]

lemma trace_automorphism (f : R →ₐ[k] E) (hf : Function.Injective f)
    (D : Derivation k E E)
    (hfix : ∀ t, (∀ σ : E ≃ₐ[F] E, σ (f t) = f t) → D (f t) ∈ f.range)
    (z : I → R) (hz : ∀ (σ : E ≃ₐ[F] E) i, σ (f (z i)) ∈ f.range)
    (j : I) (hp : D (f (z j)) ∉ f.range) :
    ∃ σ : E ≃ₐ[F] E, σ (f (z j)) ≠ f (z j) ∧
      ∀ i, ∃ t, f t = σ (f (z i)) ∧ residue R t = residue R (z i) := by
  classical
  let G := E ≃ₐ[F] E
  let Y := ↥(MulAction.orbit G (f ∘ z))
  have : Fintype Y := (tuple_finite F (f ∘ z)).fintype
  let o : Y := ⟨_,MulAction.mem_orbit_self _⟩
  let B : Submonoid (Y → R) :=
    { carrier := {b | ∀ (σ : E ≃ₐ[F] E) y, f (b (σ • y)) = σ (f (b y))}
      one_mem' := by intro σ y;simp
      mul_mem' := by intro a b ha hb σ y;simp [ha σ y,hb σ y] }
  have ht : ∀ b ∈ B, D (∑ y, f (b y)) ∈ f.range := by
    intro b hb
    rw [← map_sum]
    apply hfix
    intro σ
    rw [map_sum,map_sum σ]
    exact (Finset.sum_congr rfl (fun y _ => (hb σ y).symm)).trans
      (Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm Y) (fun y => f (b y)))
  have hu (i) (y : Y) : ∃ t, f t = y.val i := by
    obtain ⟨y,⟨σ,rfl⟩⟩ := y
    exact hz σ i
  choose b hb using hu
  have h₀ (i) : b i o = z i := hf (hb i o)
  have h₁ (i) : b i ∈ B := by
    intro σ y
    rw [hb,hb]
    rfl
  obtain ⟨y,hy,hm⟩ := trace_moves f D B o ht (b j) (h₁ j) (by rwa [h₀])
  obtain ⟨y,⟨σ,rfl⟩⟩ := y
  refine ⟨σ,?_,fun i => ⟨_,hb i _,(hy _ (h₁ i)).trans (congrArg _ (h₀ i))⟩⟩
  intro he
  apply hm
  rw [h₀]
  exact hf ((hb j _).trans he)
end
noncomputable section
open Polynomial
variable {k R E F : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]
  [Field F] [Algebra F E]

lemma regular_inv (f : R →ₐ[k] E) (D : Derivation k E E) {x : E} (hx : (x ∈ f.range ∧ D (x) ∈ f.range))
    (hi : x⁻¹ ∈ f.range) : (x⁻¹ ∈ f.range ∧ D (x⁻¹) ∈ f.range) := by
  refine ⟨hi,?_⟩
  rw [D.leibniz_inv,smul_eq_mul]
  exact mul_mem (neg_mem (pow_mem hi _)) hx.2

lemma regular_simple (f : R →ₐ[k] E) (D : Derivation k E E)
    (ha : ∀ a, (algebraMap F E a ∈ f.range ∧ D (algebraMap F E a) ∈ f.range))
    (t : E) (ht : (t ∈ f.range ∧ D (t) ∈ f.range)) (x : E) (hx : x ∈ f.range)
    (h : x ∈ IntermediateField.adjoin F {t}) : (x ∈ f.range ∧ D (x) ∈ f.range) := by
  let Areg : Subalgebra k E := {
    carrier := {x | x ∈ f.range ∧ D x ∈ f.range}
    algebraMap_mem' r := ⟨f.range.algebraMap_mem _,by rw [D.map_algebraMap];exact zero_mem _⟩
    add_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨add_mem hx hy,by rw [map_add];exact add_mem hx' hy'⟩
    mul_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨mul_mem hx hy,by
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')⟩ }
  classical
  change x ∈ Areg
  change ∀ a, algebraMap F E a ∈ Areg at ha
  change t ∈ Areg at ht
  have he (p : F[X]) : aeval t p ∈ Areg := by
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C];exact ha _
    | add p q hp hq => rw [map_add];exact add_mem hp hq
    | monomial n a _ => rw [map_mul,aeval_C,map_pow,aeval_X];exact mul_mem (ha a) (pow_mem ht _)
  obtain ⟨p,q,hpq⟩ := (IntermediateField.mem_adjoin_simple_iff F x).mp h
  by_cases hn : aeval t q = 0
  · rw [hpq,hn,div_zero];exact zero_mem _
  let g := EuclideanDomain.gcd p q
  obtain ⟨a,ha'⟩ : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b,hb'⟩ : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hg : aeval t g ≠ 0 := left_ne_zero_of_mul (show aeval t g * aeval t b ≠ 0 by
    rwa [← map_mul,← hb'])
  have hq : aeval t b ≠ 0 := right_ne_zero_of_mul (show aeval t g * aeval t b ≠ 0 by
    rwa [← map_mul,← hb'])
  have hh : x = aeval t a / aeval t b := by
    rw [hpq,ha',hb',map_mul,map_mul,mul_div_mul_left _ _ hg]
  have h₀ : aeval t g = aeval t p * aeval t (EuclideanDomain.gcdA p q) +
      aeval t q * aeval t (EuclideanDomain.gcdB p q) := by
    rw [← map_mul,← map_mul,← map_add,← EuclideanDomain.gcd_eq_gcd_ab]
  have hi : (aeval t b)⁻¹ ∈ f.range := by
    have hid : (aeval t b)⁻¹ = x * aeval t (EuclideanDomain.gcdA p q) +
        aeval t (EuclideanDomain.gcdB p q) := by
      apply mul_left_cancel₀ hn
      rw [mul_add,← mul_assoc,show aeval t q*x = aeval t p by rw [hpq,mul_div_cancel₀ _ hn],
        ← h₀,hb',map_mul,mul_inv_cancel_right₀ hq]
    rw [hid]
    exact add_mem (mul_mem hx (he _).1) (he _).1
  rw [hh,div_eq_mul_inv]
  exact Areg.mul_mem (he _) (regular_inv f D (he _) hi)
end
noncomputable section
open MvPolynomial IsLocalRing
variable {k R E I J : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]
  [IsLocalRing R]

omit [IsLocalRing R] in
lemma map_special {A : Type} [CommRing A] [Algebra k A] (f : R →ₐ[k] A) (z : I → R)
    (p : MvPolynomial I k) : f (aeval z p) = aeval (f ∘ z) p := by
  have h : f.comp (aeval z) = aeval (f ∘ z) := by ext;simp
  exact DFunLike.congr_fun h p

lemma regular_field (f : R →ₐ[k] E) (D : Derivation k E E)
    (v : I → R) (hi : AlgebraicIndependent k (residue R ∘ v))
    (hv : ∀ i, D (f (v i)) ∈ f.range)
    (x : E) (hx : x ∈ IntermediateField.adjoin k (Set.range (f ∘ v))) : (x ∈ f.range ∧ D (x) ∈ f.range) := by
  let Areg : Subalgebra k E := {
    carrier := {x | x ∈ f.range ∧ D x ∈ f.range}
    algebraMap_mem' r := ⟨f.range.algebraMap_mem _,by rw [D.map_algebraMap];exact zero_mem _⟩
    add_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨add_mem hx hy,by rw [map_add];exact add_mem hx' hy'⟩
    mul_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨mul_mem hx hy,by
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')⟩ }
  change x ∈ Areg
  have hp (p : MvPolynomial I k) : aeval (f ∘ v) p ∈ Areg := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C];exact (Areg).algebraMap_mem a
    | add p q hp hq => rw [map_add];exact add_mem hp hq
    | mul_X p i ih =>
      rw [map_mul,aeval_X]
      exact mul_mem ih ⟨⟨_,rfl⟩,hv i⟩
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_range_iff k (f ∘ v) x).mp hx
  rw [div_eq_mul_inv]
  refine Areg.mul_mem (hp _) (regular_inv f D (hp _) ?_)
  by_cases hq : q = 0
  · rw [hq,map_zero,inv_zero];exact zero_mem _
  have hu : IsUnit (aeval v q) := by
    rw [← residue_ne_zero_iff_isUnit]
    have he := map_special (IsScalarTower.toAlgHom k R (ResidueField R)) v q
    change residue R (aeval v q) = aeval (residue R ∘ v) q at he
    rw [he]
    exact (map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp hi)).mpr hq
  rw [← map_special]
  obtain ⟨u,hu⟩ := hu
  rw [← hu]
  exact ⟨↑u⁻¹,by simp⟩

lemma regular_divisor (f : R →ₐ[k] E) (D : Derivation k E E)
    (c : I → R) (hc : ∀ i, D (f (c i)) ∈ f.range)
    (a : I) (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => residue R (c i)))
    (x : E) (hx : x ∈ f.range) (he : x ∈ IntermediateField.adjoin k (Set.range (f ∘ c))) :
    D x ∈ f.range := by
  let v := fun i : {j // j ≠ a} => c i
  let A := IntermediateField.adjoin k (Set.range (f ∘ v))
  have hr : ∀ b, (algebraMap A E b ∈ f.range ∧ D (algebraMap A E b) ∈ f.range) :=
    fun b => regular_field f D v hi (fun i => hc i) _ b.property
  have h₁ : x ∈ IntermediateField.adjoin A {f (c a)} := by
    change x ∈ (IntermediateField.adjoin A {f (c a)}).restrictScalars k
    unfold A
    rw [IntermediateField.adjoin_adjoin_left]
    refine IntermediateField.adjoin_le_iff.mpr ?_ he
    rintro _ ⟨i,rfl⟩
    apply IntermediateField.subset_adjoin
    by_cases h : i = a
    · subst i;exact Or.inr rfl
    · exact Or.inl ⟨⟨i,h⟩,rfl⟩
  exact (regular_simple f D hr (f (c a)) ⟨⟨_,rfl⟩,hc a⟩ x hx h₁).2
end
noncomputable section
open MvPolynomial OMA.S_mo_330708 IsLocalRing
variable {k R : Type} [Field k] [CharZero k] {d : ℕ}

lemma fixed_generic (x : (AlgebraicClosure (GenericSurfaceField k d)))
    (h : ∀ σ : (AlgebraicClosure (GenericSurfaceField k d)) ≃ₐ[GenericSurfaceField k d] (AlgebraicClosure (GenericSurfaceField k d)), σ x = x) :
    x ∈ IntermediateField.adjoin k (Set.range ((algebraMap (GenericSurfaceField k d) (AlgebraicClosure (GenericSurfaceField k d)) ∘
      (algebraMap (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) ∘ MvPolynomial.X)))) := by
  let A := MvPolynomial (Monom4 d) k
  let F := GenericSurfaceField k d
  let E := (AlgebraicClosure (GenericSurfaceField k d))
  let B := IntermediateField.adjoin k (Set.range ((algebraMap (GenericSurfaceField k d) (AlgebraicClosure (GenericSurfaceField k d)) ∘
      (algebraMap (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) ∘ MvPolynomial.X))))
  have h₁ : x ∈ (⊥ : IntermediateField F E) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField F E),
      IntermediateField.mem_fixedField_iff]
    exact fun σ _ => h σ
  obtain ⟨y,rfl⟩ := IntermediateField.mem_bot.mp h₁
  have hp (p : A) : algebraMap F E (algebraMap A F p) ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have he : algebraMap F E (algebraMap A F (C a)) = algebraMap k E a := by
        rw [IsScalarTower.algebraMap_apply k F E,IsScalarTower.algebraMap_apply k A F,
          MvPolynomial.algebraMap_eq]
      rw [he]
      exact B.algebraMap_mem a
    | add p q h₁ h₂ => rw [map_add,map_add];exact add_mem h₁ h₂
    | mul_X p i ih =>
      rw [map_mul,map_mul]
      exact mul_mem ih (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩)
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective A y
  rw [map_div₀]
  exact B.div_mem (hp p) (hp q)

variable [CommRing R] [Algebra k R] [IsLocalRing R] [CharZero (ResidueField R)]
theorem generic_motion (f : R →ₐ[k] (AlgebraicClosure (GenericSurfaceField k d))) (hf : Function.Injective f)
    (c : Monom4 d → R) (hc : f ∘ c = (algebraMap (GenericSurfaceField k d) (AlgebraicClosure (GenericSurfaceField k d)) ∘
      (algebraMap (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) ∘ MvPolynomial.X)))
    (a : Monom4 d) (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => residue R (c i)))
    (D : Derivation k ((AlgebraicClosure (GenericSurfaceField k d))) ((AlgebraicClosure (GenericSurfaceField k d))))
    (hD : ∀ i, D (f (c i)) ∈ f.range)
    {I : Type} [Finite I] (z : I → R)
    (hz : ∀ (σ : (AlgebraicClosure (GenericSurfaceField k d)) ≃ₐ[GenericSurfaceField k d] (AlgebraicClosure (GenericSurfaceField k d))) i, σ (f (z i)) ∈ f.range)
    (j : I) (hp : D (f (z j)) ∉ f.range) :
    ∃ σ : (AlgebraicClosure (GenericSurfaceField k d)) ≃ₐ[GenericSurfaceField k d] (AlgebraicClosure (GenericSurfaceField k d)), σ (f (z j)) ≠ f (z j) ∧
      ∀ i, ∃ t, f t = σ (f (z i)) ∧ residue R t = residue R (z i) := by
  apply trace_automorphism f hf D _ z hz j hp
  intro t ht
  apply regular_divisor f D c hD a hi _ (show f t ∈ f.range from ⟨t,rfl⟩)
  rw [hc]
  exact fixed_generic _ ht
end

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_mo_330708_R1.H4 := by
  intro h₁ h₂ k _ _ d hd
  obtain ⟨R,rR,rd,rv,rc,rk,re,f,c,a,P,X,V,m,H⟩ := h₁ k d hd
  obtain ⟨hfin,hx,hv,⟨D,j,hD,hj⟩,hl,hs⟩ := h₂ k d hd R f c a P X V m H
  have hf := H.1
  have hsep := H.2.2.2.2.2.2.2.2.2.1
  let z : (TritangentPlanes k d × Fin 4) ⊕ Fin 4 → R :=
    Sum.elim (fun t => X t.1 t.2) (V P 0)
  have hz (σ : AlgebraicClosure (GenericSurfaceField k d) ≃ₐ[GenericSurfaceField k d]
      AlgebraicClosure (GenericSurfaceField k d)) (t) : σ (f (z t)) ∈ f.range := by
    rcases t with ⟨Q,i⟩|i
    · exact ⟨X (tritangentAction k d σ Q) i,(congrFun (hx σ Q) i).symm⟩
    · obtain ⟨l,hl⟩ := hv σ
      exact ⟨V (tritangentAction k d σ P) l i,(congrFun hl i).symm⟩
  obtain ⟨σ,hσ,hr⟩ := generic_motion f hf c H.2.1 a H.2.2.1 D hD z hz (.inr j) hj
  let g := tritangentAction k d σ
  have hm : g P ≠ P := by
    intro he
    obtain ⟨l,hl⟩ := hv σ
    change σ ∘ f ∘ V P 0 = f ∘ V (g P) l at hl
    rw [he] at hl
    have hh : l = 0 := by
      apply hsep
      funext i
      obtain ⟨t,ht,h⟩ := hr (.inr i)
      have heq : t = V P l i := hf (ht.trans (congrFun hl i))
      subst t
      exact h
    subst l
    exact hσ (congrFun hl j)
  have eq (Q) : residue R ∘ X Q = residue R ∘ X (g Q) := by
    funext i
    obtain ⟨t,ht,h⟩ := hr (.inl (Q,i))
    have heq : t = X (g Q) i := hf (ht.trans (congrFun (hx σ Q) i))
    subst t
    exact h.symm
  refine ⟨σ,P,g P,Ne.symm hm,rfl,?_,fun W h h' => ?_⟩
  · by_contra hn
    have he : g (g P) = g P :=
      hs _ _ hn hm ((eq (g P)).symm.trans (eq P).symm) (eq P).symm
    exact hm (g.injective he)
  · by_contra hn
    exact h' (hs _ _ h hm (hl _ _ (Ne.symm hn) (eq W)) (eq P).symm)

end OMA.R_mo_330708_R1_H4_R1
