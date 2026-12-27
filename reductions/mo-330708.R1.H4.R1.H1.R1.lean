import OMAReductions.R_mo_330708_R1_H4_R1

/-!
# A single marked specialization suffices

Credit: @PythonProgrammer77. The original group reduction is due to @SirMacke.
This splits the last geometric input to the filtered trace argument.

* The first step concerns just one marked plane. It asks for a finite type
  coordinate ring with a codimension one specialization. The Hessian and
  cubic tests are stated over any field realizing the given prime so that
  one can evaluate them in a larger residue field.
* The second step is independent of tritangents. Dominate the centre by a
  discrete valuation ring in a finite extension. For any prescribed finite
  list of fractions it must contain the fraction or its inverse.
* The last step controls the affine chart. It requires only the null row
  of the Hessian at one of the marks. A finite list of fractions can be
  chosen before the valuation, for instance all coordinate ratios of
  representatives of the planes and contacts. A coordinate of positive
  valuation that is stationary under perturbations by multiples of a
  plane squared forces the limiting plane to be the marked plane.
-/

namespace OMA.R_mo_330708_R1_H4_R1_H1_R1
open OMA.S_mo_330708 IsLocalRing MvPolynomial Function Matrix

def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d →
  let K := GenericSurfaceField k d
  let E := AlgebraicClosure K
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
    (f : A →ₐ[k] E) (p : Ideal A) (c : Monom4 d → A) (a : Monom4 d)
    (U : Fin 4 → A) (V : Fin 3 → Fin 4 → A) (m : Fin 3 → A),
  let F := ∑ t, monomial (monom4Exp t) (c t)
  Injective f ∧ f ∘ c = algebraMap K E ∘ algebraMap (MvPolynomial (Monom4 d) k) K ∘ X ∧
  p.IsPrime ∧ p ≠ ⊥ ∧ AlgebraicIndependent k (fun i : {j // j ≠ a} => Ideal.Quotient.mk p (c i)) ∧
  U 0 = 1 ∧ (∀ i, V i 0 = 1) ∧
  (∀ i, U ⬝ᵥ V i = 0 ∧ eval (V i) F = 0 ∧
    ∀ l, eval (V i) (pderiv l F) = m i * U l) ∧
  ∀ (L : Type) [Field L] (r : A →+* L), RingHom.ker r = p →
  let G := MvPolynomial.map r F
  let u := r ∘ U
  let v i := r ∘ V i
  let b := r ∘ m
  let H i := of fun l j => eval (v i) (pderiv j (pderiv l G))
  Injective v ∧
  Surjective (mulVec (of ![b 0 • v 0,b 1 • v 1,b 2 • v 2,Pi.single 0 1])) ∧
  (∃ z s : L, z ≠ 0 ∧ vecMul (v 1 + z • v 2) (H 0) = s • u) ∧
  ∃ j, ∀ i, ∀ (x : Fin 4 → L) (l : L), x 0 = 0 → u ⬝ᵥ x = 0 → (H i).mulVec x = l • u → x ≠ 0 →
    i = 0 ∧ x j ≠ 0 ∧ ∀ y : Fin 4 → L, y 0 = 0 → u ⬝ᵥ y = 0 →
    let B := Polynomial.C (R := L)
    let Z : Polynomial L := Polynomial.X
    let γ t := B (v i t) + Z * B (x t) + Z ^ 2 * B (y t)
    (eval₂Hom B γ G).coeff 3 ≠ 0

def H2 : Prop :=
  ∀ (k E I : Type) [Field k] [CharZero k] [Field E] [Algebra k E] [Finite I]
    (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (f : A →ₐ[k] E) (p : Ideal A) (c : I → A) (a : I),
  Injective f → IsTranscendenceBasis k (f ∘ c) → p.IsPrime → p ≠ ⊥ →
  AlgebraicIndependent k (fun i : {j // j ≠ a} => Ideal.Quotient.mk p (c i)) →
  ∀ S : Set E, S.Finite →
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : CharZero (ResidueField R)) (_ : Algebra k R) (_ : Algebra.EssFiniteType k R)
    (g : A →ₐ[k] R) (h : R →ₐ[k] E),
  Injective h ∧ h.comp g = f ∧ RingHom.ker ((residue R).comp g.toRingHom) = p ∧
  Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue R ∘ g ∘ c))) (ResidueField R) ∧
  ∀ x ∈ S, x ∈ h.range ∨ x⁻¹ ∈ h.range

def H3 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d →
  let K := GenericSurfaceField k d
  let E := AlgebraicClosure K
  ∃ S : Set E, S.Finite ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero (ResidueField R)] [Algebra k R] [Algebra.EssFiniteType k R]
    (f : R →ₐ[k] E) (c : Monom4 d → R) (a : Monom4 d),
  let L := ResidueField R
  let r := residue R
  let F := ∑ t, monomial (monom4Exp t) (c t)
  let G := MvPolynomial.map r F
  Injective f → f ∘ c = algebraMap K E ∘ algebraMap (MvPolynomial (Monom4 d) k) K ∘ X →
  AlgebraicIndependent k (fun i : {j // j ≠ a} => r (c i)) →
  Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (r ∘ c))) L →
  (∀ x ∈ S, x ∈ f.range ∨ x⁻¹ ∈ f.range) →
  ∀ (u : Fin 4 → L) (v : Fin 3 → Fin 4 → L) (b : Fin 3 → L),
  u 0 = 1 → (∀ i, v i 0 = 1) → Injective v →
  (∀ i, u ⬝ᵥ v i = 0 ∧ eval (v i) G = 0 ∧
    ∀ l, eval (v i) (pderiv l G) = b i * u l) →
  Surjective (mulVec (of ![b 0 • v 0,b 1 • v 1,b 2 • v 2,Pi.single 0 1])) →
  (∃ z s : L, z ≠ 0 ∧ vecMul (v 1 + z • v 2)
    (of fun l j => eval (v 0) (pderiv j (pderiv l G))) = s • u) →
  ∀ Q : TritangentPlanes k d, ∃ (U : Fin 4 → R) (V : Fin 3 → Fin 4 → R) (m : Fin 3 → R),
    U 0 = 1 ∧ (∀ i, V i 0 = 1) ∧
    (∃ h, Projectivization.mk _ (f ∘ U) h = Q.val) ∧ Injective V ∧
    ∀ i, U ⬝ᵥ V i = 0 ∧ eval (V i) F = 0 ∧
      ∀ l, eval (V i) (pderiv l F) = m i * U l

lemma coeff_basis (k : Type) [Field k] (d : ℕ) : IsTranscendenceBasis k (algebraMap (GenericSurfaceField k d) (AlgebraicClosure (GenericSurfaceField k d)) ∘ algebraMap (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) ∘ X) := by
  have : Algebra.IsAlgebraic (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) := by
    exact IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic (GenericSurfaceField k d) (GenericSurfaceField k d))
  have hb : IsTranscendenceBasis k (algebraMap (MvPolynomial (Monom4 d) k)
      (GenericSurfaceField k d) ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Monom4 d) k).algebraMap_comp
  exact hb.algebraMap_comp

lemma transport {A B : Type} [CommRing A] [CommRing B] (r : A →+* B)
    (F : MvPolynomial (Fin 4) A) (u v : Fin 4 → A) (m : A)
    (h : u ⬝ᵥ v = 0 ∧ eval v F = 0 ∧ ∀ l, eval v (pderiv l F) = m * u l) :
    (r ∘ u) ⬝ᵥ (r ∘ v) = 0 ∧ eval (r ∘ v) (MvPolynomial.map r F) = 0 ∧
    ∀ l, eval (r ∘ v) (pderiv l (MvPolynomial.map r F)) = r m * r (u l) :=
  ⟨by rw [← r.map_dotProduct,h.1,map_zero],
    by rw [← map_eval,h.2.1,map_zero],
    fun l => by rw [pderiv_map,← map_eval,h.2.2,map_mul]⟩

lemma base_change {A B : Type} [CommRing A] [CommRing B] (r : A →+* B)
    {d : ℕ} (c : Monom4 d → A) :
    MvPolynomial.map r (∑ t, monomial (monom4Exp t) (c t)) =
    ∑ t, monomial (monom4Exp t) ((r ∘ c) t) := by
  simp [map_sum,map_monomial]

lemma independent_lift {A L k I : Type} [CommRing A] [Field k] [Field L] [Algebra k A] [Algebra k L]
    (p : Ideal A) (x : I → A) (s : A →ₐ[k] L) (hk : RingHom.ker s = p)
    (hi : AlgebraicIndependent k (Ideal.Quotient.mk p ∘ x)) :
    AlgebraicIndependent k (s ∘ x) := by
  have he {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (w : MvPolynomial I k) : f (aeval x w) = aeval (f ∘ x) w := by
    have h : f.comp (aeval x) = aeval (f ∘ x) := by ext;simp
    exact DFunLike.congr_fun h w
  rw [algebraicIndependent_iff_injective_aeval] at *
  intro u v huv
  rw [← he,← he] at huv
  have hm : aeval x u - aeval x v ∈ p := by
    rw [← hk,RingHom.mem_ker,map_sub,huv,sub_self]
  apply hi
  change aeval ((Ideal.Quotient.mkₐ k p) ∘ x) u = aeval ((Ideal.Quotient.mkₐ k p) ∘ x) v
  rw [← he,← he]
  exact Ideal.Quotient.eq.mpr hm

lemma marked_plane {k : Type} [Field k] {d : ℕ}
    {A : Type} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] AlgebraicClosure (GenericSurfaceField k d)) (hf : Injective f) (c : Monom4 d → A)
    (h : f ∘ c = algebraMap (GenericSurfaceField k d) _ ∘
      algebraMap (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) ∘ X)
    (u : Fin 4 → A) (v : Fin 3 → Fin 4 → A) (m : Fin 3 → A)
    (hu : u 0 = 1) (hv : ∀ i, v i 0 = 1) (hi : Injective v)
    (ht : ∀ i, u ⬝ᵥ v i = 0 ∧ eval (v i) (∑ t, monomial (monom4Exp t) (c t)) = 0 ∧
      ∀ l, eval (v i) (pderiv l (∑ t, monomial (monom4Exp t) (c t))) = m i * u l) :
    ∃ P : TritangentPlanes k d, ∃ h, Projectivization.mk _ (f ∘ u) h = P.val := by
  let E := AlgebraicClosure (GenericSurfaceField k d)
  have hu' : f ∘ u ≠ 0 := by
    intro e
    have h₀ : f (u 0) = 0 := congrFun e 0
    rw [hu,map_one] at h₀
    exact one_ne_zero h₀
  have hv' (i) : f ∘ v i ≠ 0 := by
    intro e
    have h₀ : f (v i 0) = 0 := congrFun e 0
    rw [hv,map_one] at h₀
    exact one_ne_zero h₀
  let P := Projectivization.mk E (f ∘ u) hu'
  let q i := Projectivization.mk E (f ∘ v i) (hv' i)
  have hq : Injective q := by
    intro i j e
    obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp e
    have hh : b = 1 := by simpa [hv] using congrFun hb 0
    rw [hh,one_smul] at hb
    exact hi (funext fun l => hf (congrFun hb.symm l))
  have he : MvPolynomial.map f.toRingHom (∑ t, monomial (monom4Exp t) (c t)) =
      genericSurfaceBar k d := by
    rw [base_change, genericSurfaceBar,genericSurface,base_change]
    change (∑ t, monomial (monom4Exp t) ((f ∘ c) t)) = _
    rw [h]
    rfl
  have hm (i) : IsTangentAt (genericSurfaceBar k d) P (q i) := by
    have hh := transport f.toRingHom _ _ _ _ (ht i)
    rw [he] at hh
    exact ⟨_,_,hu',hv' i,rfl,rfl,hh.1,hh.2.1,_,hh.2.2⟩
  exact ⟨⟨P,q 0,q 1,q 2,hq.ne (by decide),hq.ne (by decide),hq.ne (by decide),
    hm 0,hm 1,hm 2⟩,hu',rfl⟩

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_330708_R1_H4_R1.H1 := by
  classical
  intro h₁ h₂ h₃ k _ _ d hd
  let K := GenericSurfaceField k d
  let E := AlgebraicClosure K
  let T := TritangentPlanes k d
  obtain ⟨A,_,_,_,f,p,c,a,U,V,m,hf,hc,hp,hp',hi,hu,hv,ht,hgeom⟩ := h₁ k d hd
  obtain ⟨S,hs,hchart⟩ := h₃ k d hd
  obtain ⟨R,rr,rd,rv,rz,ra,rt,g,h,hh,hg,hk,ha,hs'⟩ :=
    h₂ k E _ A f p c a hf (by rw [hc]; exact coeff_basis k d) hp hp' hi S hs
  let r := residue R
  let s := r.comp g.toRingHom
  let F := ∑ t, monomial (monom4Exp t) (c t)
  let G := ∑ t, monomial (monom4Exp t) ((g ∘ c) t)
  have hG : MvPolynomial.map g.toRingHom F = G := base_change _ _
  have he : MvPolynomial.map r G = MvPolynomial.map s F := by
    rw [← hG,MvPolynomial.map_map]
  have hi' : AlgebraicIndependent k (fun i : {j // j ≠ a} => r (g (c i))) :=
    independent_lift p (fun i : {j // j ≠ a} => c i)
      ((IsScalarTower.toAlgHom k R (ResidueField R)).comp g) hk hi
  have hc' : h ∘ g ∘ c = algebraMap K E ∘ algebraMap (MvPolynomial (Monom4 d) k) K ∘ X := by
    change (h.comp g) ∘ c = _
    rw [hg,hc]
  obtain ⟨hinj,hfull,hrow,hjet⟩ := hgeom _ s hk
  have hv' : Injective (fun i => g ∘ V i) := by
    intro i j hij
    exact hinj (congrArg (r ∘ ·) hij)
  have hT (i) : (g ∘ U) ⬝ᵥ (g ∘ V i) = 0 ∧ eval (g ∘ V i) G = 0 ∧
      ∀ l, eval (g ∘ V i) (pderiv l G) = g (m i) * g (U l) := by
    rw [← hG]
    exact transport g.toRingHom _ _ _ _ (ht i)
  obtain ⟨P,hP⟩ := marked_plane h hh (g ∘ c) hc' (g ∘ U) (fun i => g ∘ V i)
    (g ∘ m) (by simp [hu]) (by simp [hv]) hv' hT
  have hall := hchart R h (g ∘ c) a hh hc' hi' ha hs' (s ∘ U) (fun i => s ∘ V i)
    (s ∘ m) (by simp [hu]) (by simp [hv]) hinj
  change (∀ i, _ ∧ eval _ (MvPolynomial.map r G) = _ ∧ _) → _ at hall
  rw [he] at hall
  have hall' := hall (fun i => transport s _ _ _ _ (ht i)) hfull hrow
  have hchoose (Q : T) :
      ∃ (x : Fin 4 → R) (y : Fin 3 → Fin 4 → R) (b : Fin 3 → R),
        x 0 = 1 ∧ (∀ i, y i 0 = 1) ∧ (∃ e, Projectivization.mk _ (h ∘ x) e = Q.val) ∧ Injective y ∧
        (∀ i, x ⬝ᵥ y i = 0 ∧ eval (y i) G = 0 ∧ ∀ l, eval (y i) (pderiv l G) = b i * x l) ∧
        (Q = P → x = g ∘ U ∧ y = (fun i => g ∘ V i) ∧ b = g ∘ m) := by
    by_cases hq : Q = P
    · subst Q
      exact ⟨_,_,_,by simp [hu],by simp [hv],hP,hv',hT,fun _ => ⟨rfl,rfl,rfl⟩⟩
    obtain ⟨x,y,b,hx,hy,hq',hi'',ht'⟩ := hall' Q
    exact ⟨x,y,b,hx,hy,hq',hi'',ht',fun e => (hq e).elim⟩
  choose x y b hx hy hq hj hc₁ hP' using hchoose
  refine ⟨R,rr,rd,rv,rz,ra,rt,h,g ∘ c,a,P,x,y,b,hh,hc',hi',ha,hx,hy,hq,hj,hc₁,?_⟩
  obtain ⟨e₁,e₂,e₃⟩ := hP' P rfl
  rw [e₁,e₂,e₃]
  unfold G r at he
  rw [he]
  exact ⟨hinj,hfull,hrow,hjet⟩

end OMA.R_mo_330708_R1_H4_R1_H1_R1
