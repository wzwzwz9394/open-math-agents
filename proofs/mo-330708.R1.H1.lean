import OMAReductions.R_mo_330708_R1

/-!
# Finiteness of tritangent planes by differentiation

Credit: @PythonProgrammer77. I thank @SirMacke for the parent reduction
and the observation about algebraic independence of the coefficients.

Derivations prescribing the first variations of the coefficients exist
in arbitrary characteristic zero extensions by formal smoothness.
Differentiating the contact equations shows that the variations of
the three contact values come from varying the plane. Interpolation
makes these three values arbitrary. Thus the normalized plane is rigid
over the original field, even after further field extension.
An infinite sequence would give a new plane in an ultrapower.
-/


noncomputable section
namespace Tri
open MvPolynomial TrivSqZeroExt
variable {k L : Type} [Field k] [Field L] [Algebra k L]

lemma smooth_field [CharZero L] : Algebra.FormallySmooth k L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k L
  have := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

lemma smooth_lift (B : Subalgebra k L) [Algebra.FormallySmooth B L]
    (f : B →ₐ[k] TrivSqZeroExt L L) (hf : ∀ b, (f b).fst = b.val) :
    ∃ D : Derivation k L L, ∀ b : B, D b.val = (f b).snd := by
  let : Algebra B (TrivSqZeroExt L L) := f.toAlgebra
  let g : TrivSqZeroExt L L →ₐ[B] L :=
    { (fstHom k L L).toRingHom with commutes' := hf }
  have h₁ : Function.Surjective g := fst_surjective
  have h₂ : IsNilpotent (RingHom.ker g.toRingHom) := ⟨2,kerIdeal_sq L L⟩
  let u := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B L) g h₁ h₂
  have hu (x : L) : (u x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id B L) g h₁ h₂ x
  have he (b : B) : u b.val = f b := u.commutes b
  have hc (a : k) : u (algebraMap k L a) = algebraMap k (TrivSqZeroExt L L) a :=
    (he (algebraMap k B a)).trans (f.commutes a)
  let D : Derivation k L L :=
    { toFun := fun x => (u x).snd
      map_add' := by intro x y;rw [map_add];rfl
      map_smul' := by
        intro a x
        change (u (a • x)).snd = a • (u x).snd
        rw [Algebra.smul_def,map_mul,hc,← Algebra.smul_def]
        rfl
      map_one_eq_zero' := by change (u 1).snd = 0;rw [map_one];rfl
      leibniz' := by
        intro x y
        change (u (x*y)).snd = x • (u y).snd + y • (u x).snd
        rw [map_mul,snd_mul,hu,hu,op_smul_eq_smul] }
  exact ⟨D,fun b => congrArg TrivSqZeroExt.snd (he b)⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem prescribe [CharZero L] {ι : Type} (x : ι → L) (hx : AlgebraicIndependent k x)
    (v : ι → L) : ∃ D : Derivation k L L, ∀ i, D (x i) = v i := by
  let B := Algebra.adjoin k (Set.range x)
  let F := IntermediateField.adjoin k (Set.range x)
  have : Algebra.FormallySmooth B F := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallySmooth F L := smooth_field
  have : Algebra.FormallySmooth B L := .comp B F L
  let u := hx.aevalEquiv
  let p : MvPolynomial ι k →ₐ[k] TrivSqZeroExt L L := aeval (fun i => inl (x i) + inr (v i))
  let f : B →ₐ[k] TrivSqZeroExt L L := p.comp u.symm.toAlgHom
  have hp : (fstHom k L L).comp p = aeval x := by
    ext i;rw [AlgHom.comp_apply];unfold p;rw [aeval_X,aeval_X];simp
  have hf (b : B) : (f b).fst = b.val := by
    obtain ⟨w,rfl⟩ := u.surjective b
    change (fstHom k L L) (p (u.symm (u w))) = _
    rw [u.symm_apply_apply,← AlgHom.comp_apply,hp]
    rfl
  obtain ⟨D,hD⟩ := smooth_lift B f hf
  refine ⟨D,fun i => ?_⟩
  have h : (u (X i)).val = x i := aeval_X x i
  rw [← h,hD]
  change (p (u.symm (u (X i)))).snd = _
  rw [u.symm_apply_apply]
  unfold p
  rw [aeval_X]
  simp
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}

def form (c : Monom4 d → L) : MvPolynomial (Fin 4) L :=
  ∑ i, monomial (monom4Exp i) (c i)

lemma form_map {E : Type} [Field E] (c : Monom4 d → L) (j : L →+* E) :
    MvPolynomial.map j (form c) = form (fun i => j (c i)) := by
  simp [form,map_sum,map_monomial]

lemma derive_eval (D : Derivation k L L) (p : MvPolynomial (Fin 4) L) (v : Fin 4 → L) :
    D (eval v p) = eval v (AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom p) +
      ∑ i : Fin 4, D (v i)*eval v (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : (AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (C a : MvPolynomial (Fin 4) L) :
        MvPolynomial (Fin 4) L) = C (D a) := by
      ext m;rw [coeff_addMonoidAlgebraMap,coeff_C,coeff_C];split <;> simp
    rw [he];simp
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,AddMonoidAlgebra.map_add,map_add]
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    have he : (AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (p * X j) :
        MvPolynomial (Fin 4) L) = AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      rw [coeff_addMonoidAlgebraMap,coeff_mul_X',coeff_mul_X']
      split <;> simp [coeff_addMonoidAlgebraMap]
    rw [map_mul,eval_X,D.leibniz,smul_eq_mul,smul_eq_mul,hp,he,map_mul,eval_X]
    have h : (∑ i : Fin 4, D (v i) * eval v p * eval v (pderiv i (X j))) = D (v j)*eval v p := by
      trans ∑ i : Fin 4, if i = j then D (v i)*eval v p else 0
      · apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = j
        · subst i;simp
        · simp [pderiv_X_of_ne (Ne.symm hi),hi]
      simp
    simp only [pderiv_mul,map_add,map_mul,eval_X,mul_add,← mul_assoc,Finset.sum_add_distrib,
      ← Finset.sum_mul,h]
    ring

lemma form_derivative (D : Derivation k L L) (c : Monom4 d → L) (v : Fin 4 → L) :
    D (eval v (form c)) = eval v (form (fun i => D (c i))) +
      ∑ i : Fin 4, D (v i)*eval v (pderiv i (form c)) := by
  rw [derive_eval]
  congr 2
  unfold form
  rw [AddMonoidAlgebra.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext m
  rw [coeff_addMonoidAlgebraMap,coeff_monomial,coeff_monomial]
  split <;> simp
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ}

lemma index_unique {a b : Monom4 d} (h : monom4Exp a = monom4Exp b) : a = b := by
  apply Subtype.ext
  ext i
  exact DFunLike.congr_fun h i

lemma index_exists (m : Fin 4 →₀ ℕ) (h : m.degree = d) :
    ∃ a : Monom4 d, monom4Exp a = m := by
  have hm (i) : m i ≤ d := by
    rw [← h,Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let a : Fin 4 → Fin (d+1) := fun i => ⟨m i,Nat.lt_succ_of_le (hm i)⟩
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_four] at h
  refine ⟨⟨a,h⟩,?_⟩
  ext i;rfl

lemma form_eq (p : MvPolynomial (Fin 4) L) (hp : p.IsHomogeneous d) :
    form (d := d) (fun i => coeff (monom4Exp i) p) = p := by
  classical
  ext m
  unfold form
  rw [coeff_sum]
  by_cases h : m.degree = d
  · obtain ⟨i,rfl⟩ := index_exists m h
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [coeff_monomial,if_neg]
      exact fun h => hb (index_unique h)
    · simp
  rw [hp.coeff_eq_zero h]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial]
  split
  · rename_i he
    change coeff (monom4Exp i) p = 0
    rw [he,hp.coeff_eq_zero h]
  · rfl

lemma separating_linear (v w : Fin 4 → L) (hw : w ≠ 0)
    (hne : ∀ a : L, a • w ≠ v) :
    ∃ p : MvPolynomial (Fin 4) L, p.IsHomogeneous 1 ∧ eval w p = 0 ∧ eval v p ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hne (v i / w i))
  refine ⟨C (w i)*X j-C (w j)*X i,
    ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)),
    by simp [mul_comm],?_⟩
  simp only [map_sub,map_mul,eval_C,eval_X,ne_eq,sub_eq_zero]
  intro h
  apply hj
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact (div_eq_iff hi).mpr (by rw [mul_comm (v i),← h,mul_comm])

lemma separating_triple (hd : 2 ≤ d) (v w z : Fin 4 → L)
    (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hw' : ∀ a : L, a • w ≠ v) (hz' : ∀ a : L, a • z ≠ v) :
    ∃ p : Monom4 d → L, eval v (form p) ≠ 0 ∧ eval w (form p) = 0 ∧ eval z (form p) = 0 := by
  obtain ⟨p,hp,hpw,hpv⟩ := separating_linear v w hw hw'
  obtain ⟨q,hq,hqz,hqv⟩ := separating_linear v z hz hz'
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let g := p*q*(X i)^(d-2)
  have hh : g.IsHomogeneous d := by
    have h := (hp.mul hq).mul ((isHomogeneous_X L i).pow (d-2))
    rwa [show 1+1+1*(d-2) = d by omega] at h
  refine ⟨fun i => coeff (monom4Exp i) g,?_⟩
  rw [form_eq _ hh]
  simp [g,hpw,hqz,hpv,hqv,pow_ne_zero _ hi]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}

def Contact (c : Monom4 d → L) (u v : Fin 4 → L) (a : L) : Prop :=
  u ⬝ᵥ v = 0 ∧ eval v (form c) = 0 ∧
  ∀ i, eval v (pderiv i (form c)) = a * u i

lemma contact_variation (D : Derivation k L L) (c : Monom4 d → L)
    (u v : Fin 4 → L) (a : L) (h : Contact c u v a) :
    (a • v) ⬝ᵥ (fun i => D (u i)) = eval v (form (fun i => D (c i))) := by
  have h₁ := congrArg D h.1
  rw [dotProduct,map_sum,map_zero] at h₁
  simp only [D.leibniz,smul_eq_mul,Finset.sum_add_distrib] at h₁
  have h₂ := form_derivative D c v
  rw [h.2.1,map_zero] at h₂
  have he : (∑ i, D (v i) * eval v (pderiv i (form c))) =
      a * ∑ i, u i * D (v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.2.2];ring
  rw [he] at h₂
  rw [smul_dotProduct,smul_eq_mul,dotProduct]
  linear_combination a*h₁ + h₂

lemma interpolate (hd : 2 ≤ d) (x y z : Fin 4 → L) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : ∀ i j : Fin 3, i ≠ j → ∀ a : L, a • ![x,y,z] j ≠ ![x,y,z] i)
    (a b c : L) :
    ∃ q : Monom4 d → L, eval x (form q) = a ∧ eval y (form q) = b ∧ eval z (form q) = c := by
  obtain ⟨p,h₁,h₂,h₃⟩ := separating_triple hd x y z hx hy hz (h 0 1 (by decide)) (h 0 2 (by decide))
  obtain ⟨q,h₄,h₅,h₆⟩ := separating_triple hd y x z hy hx hz (h 1 0 (by decide)) (h 1 2 (by decide))
  obtain ⟨r,h₇,h₈,h₉⟩ := separating_triple hd z x y hz hx hy (h 2 0 (by decide)) (h 2 1 (by decide))
  let A := a / eval x (form p)
  let B := b / eval y (form q)
  let E := c / eval z (form r)
  let P := fun i => A*p i+B*q i+E*r i
  have he : form P = C A * form p + C B * form q + C E * form r := by
    simp only [P,form,map_add,Finset.sum_add_distrib,Finset.mul_sum,C_mul_monomial]
  refine ⟨P,?_⟩
  simp only [he,map_mul,map_add,eval_C,h₂,h₃,h₅,h₆,h₈,h₉,mul_zero,zero_add,add_zero]
  exact ⟨div_mul_cancel₀ a h₁,div_mul_cancel₀ b h₄,div_mul_cancel₀ c h₇⟩

lemma variation_surjective [CharZero L] (hd : 2 ≤ d) (c : Monom4 d → L)
    (hi : AlgebraicIndependent k c) (u : Fin 4 → L) (v : Fin 3 → Fin 4 → L) (a : Fin 3 → L)
    (hv : ∀ j, v j ≠ 0)
    (h : ∀ i j, i ≠ j → ∀ b : L, b • v j ≠ v i)
    (ht : ∀ i, Contact c u (v i) (a i))
    (r : Fin 4) (hr : u r = 1) :
    Function.Surjective (Matrix.mulVec (Matrix.of ![a 0 • v 0,a 1 • v 1,a 2 • v 2,Pi.single r 1])) := by
  intro b
  have h' : ![v 0,v 1,v 2] = v := by funext i;fin_cases i <;> rfl
  obtain ⟨p,hp,hq,hs⟩ := interpolate hd (v 0) (v 1) (v 2) (hv 0) (hv 1) (hv 2)
    (by rw [h'];exact h) (b 0) (b 1) (b 2)
  obtain ⟨D,hD⟩ := prescribe c hi p
  let w := fun i => D (u i)
  refine ⟨w + b 3 • u,?_⟩
  have hw (i) : (a i • v i) ⬝ᵥ (w + b 3 • u) = eval₂ (RingHom.id L) (v i) (form p) := by
    have hh : (a i • v i) ⬝ᵥ w = eval₂ (RingHom.id L) (v i) (form p) := by
      rw [← show (fun j => D (c j)) = p from funext hD]
      exact contact_variation D c u _ _ (ht i)
    rw [dotProduct_add,hh,dotProduct_smul,smul_dotProduct,dotProduct_comm (v i), (ht i).1,
      smul_zero,smul_zero,add_zero]
  funext i
  fin_cases i
  · exact (hw 0).trans hp
  · exact (hw 1).trans hq
  · exact (hw 2).trans hs
  · change Pi.single r (1 : L) ⬝ᵥ (w+b 3 • u) = b 3
    simp [single_dotProduct,w,hr]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] {d : ℕ}

lemma contact_fixed (D : Derivation k L L) (c : Monom4 d → L) (hc : ∀ i, D (c i) = 0)
    (u v : Fin 4 → L) (a : L) (h : Contact c u v a) :
    (a • v) ⬝ᵥ (fun i => D (u i)) = 0 := by
  rw [contact_variation D c u v a h]
  simp [form,hc]

lemma normalized_rigid [CharZero L] (hd : 2 ≤ d) (c : Monom4 d → L)
    (hi : AlgebraicIndependent k c) (u : Fin 4 → L) (v : Fin 3 → Fin 4 → L) (a : Fin 3 → L)
    (hv : ∀ j, v j ≠ 0)
    (h : ∀ i j, i ≠ j → ∀ b : L, b • v j ≠ v i)
    (ht : ∀ i, Contact c u (v i) (a i))
    (r : Fin 4) (hr : u r = 1) (A : Type) [Field A] [Algebra A L]
    (D : Derivation A L L) (hc : ∀ i, D (c i) = 0) (i : Fin 4) : D (u i) = 0 := by
  have h₁ := variation_surjective hd c hi u v a hv h ht r hr
  have h₂ := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp h₁)
  suffices (fun j => D (u j)) = 0 from congrFun this i
  apply h₂
  rw [Matrix.mulVec_zero]
  funext j
  fin_cases j
  · exact contact_fixed D c hc u _ _ (ht 0)
  · exact contact_fixed D c hc u _ _ (ht 1)
  · exact contact_fixed D c hc u _ _ (ht 2)
  · change Pi.single r (1 : L) ⬝ᵥ (fun j => D (u j)) = 0
    simp [single_dotProduct,hr]

lemma fixed_in_base [CharZero L] [IsAlgClosed k] (x : L)
    (h : ∀ D : Derivation k L L, D x = 0) : ∃ a : k, algebraMap k L a = x := by
  have ha : IsAlgebraic k x := by
    by_contra hn
    have hh : AlgebraicIndependent k (fun _ : Unit => x) :=
      algebraicIndependent_unique_type_iff.mpr hn
    obtain ⟨D,hD⟩ := prescribe _ hh (fun _ => 1)
    exact zero_ne_one ((h D).symm.trans (hD ()))
  have hx : x ∈ algebraicClosure k L := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L)] at hx
  exact hx

lemma plane_coords [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    [CharZero M] [IsAlgClosed L] (hd : 2 ≤ d) (c : Monom4 d → L)
    (hi : AlgebraicIndependent k c) (u : Fin 4 → M) (v : Fin 3 → Fin 4 → M) (a : Fin 3 → M)
    (hv : ∀ j, v j ≠ 0)
    (h : ∀ i j, i ≠ j → ∀ b : M, b • v j ≠ v i)
    (ht : ∀ i, Contact (fun j => algebraMap L M (c j)) u (v i) (a i))
    (r : Fin 4) (hr : u r = 1) (i : Fin 4) : ∃ b : L, algebraMap L M b = u i := by
  have hi' := hi.map' (f := IsScalarTower.toAlgHom k L M) (algebraMap L M).injective
  exact fixed_in_base _ fun D => normalized_rigid hd _ hi' u v a hv h ht r hr L D
    (fun j => D.map_algebraMap (c j)) i
end Tri
end

noncomputable section
namespace Tri
open Filter MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ}


def embed : L →+* (Germ (hyperfilter ℕ : Filter ℕ) L) := (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (algebraMap L (ℕ → L))

def liftVec (v : ℕ → Fin 4 → L) : Fin 4 → (Germ (hyperfilter ℕ : Filter ℕ) L) := fun i => ↑(fun j => v j i)

omit [Field L] in
lemma liftVec_eq (v w : ℕ → Fin 4 → L) (h : liftVec v = liftVec w) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), v n = w n := by
  have h' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, v n i = w n i :=
    eventually_all.mpr fun i => Germ.coe_eq.mp (congrFun h i)
  exact h'.mono fun _ h => funext h

lemma liftVec_ne (v : ℕ → Fin 4 → L) (h : ∀ n, v n ≠ 0) : liftVec v ≠ 0 := by
  intro e
  obtain ⟨n,hn⟩ := (liftVec_eq v (fun _ => 0) e).exists
  exact h n hn

lemma liftVec_sep (v w : ℕ → Fin 4 → L) (h : ∀ n, ∀ a : L, a • w n ≠ v n)
    (a : (Germ (hyperfilter ℕ : Filter ℕ) L)) : a • liftVec w ≠ liftVec v := by
  induction a using Germ.inductionOn with
  | h f =>
    intro e
    obtain ⟨n,hn⟩ := (liftVec_eq (fun i => f i • w i) v e).exists
    exact h n (f n) hn

lemma lift_eval (v : ℕ → Fin 4 → L) (p : MvPolynomial (Fin 4) L) :
    eval₂ (RingHom.id (Germ (hyperfilter ℕ : Filter ℕ) L)) (liftVec v) (MvPolynomial.map embed p) = (↑(fun j => eval₂ (RingHom.id L) (v j) p) : (Germ (hyperfilter ℕ : Filter ℕ) L)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C,eval₂_C];rfl
  | add p q hp hq => simp only [map_add,eval₂_add,hp,hq];rfl
  | mul_X p i hp => simp only [map_mul,map_X,eval₂_mul,eval₂_X,hp];rfl

lemma lift_contact (c : Monom4 d → L)
    (u v : ℕ → Fin 4 → L) (a : ℕ → L) (h : ∀ n, Contact c (u n) (v n) (a n)) :
    Contact (fun i => embed (c i)) (liftVec u) (liftVec v) (↑a : (Germ (hyperfilter ℕ : Filter ℕ) L)) := by
  refine ⟨?_,?_,?_⟩
  · have he : liftVec u ⬝ᵥ liftVec v = (↑(fun n => u n ⬝ᵥ v n) : (Germ (hyperfilter ℕ : Filter ℕ) L)) := by
      simp only [dotProduct,Fin.sum_univ_four]
      rfl
    rw [he];simp only [fun n => (h n).1];rfl
  · rw [← form_map c embed,← eval₂_id,lift_eval]
    simp only [eval₂_id,fun n => (h n).2.1]
    rfl
  intro i
  rw [← form_map c embed,pderiv_map,← eval₂_id,lift_eval]
  simp only [eval₂_id,fun n => (h n).2.2 i]
  rfl
end Tri
end

noncomputable section
namespace Tri
open Filter MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero L] [IsAlgClosed L] {d : ℕ}


lemma no_sequence (hd : 2 ≤ d) (c : Monom4 d → L) (hi : AlgebraicIndependent k c)
    (u : ℕ → Fin 4 → L) (hu : Function.Injective u)
    (hr : ∀ n, ∃ i, u n i = 1)
    (v : ℕ → Fin 3 → Fin 4 → L) (a : ℕ → Fin 3 → L)
    (hv : ∀ n j, v n j ≠ 0)
    (h : ∀ n i j, i ≠ j → ∀ b : L, b • v n j ≠ v n i)
    (ht : ∀ n i, Contact c (u n) (v n i) (a n i)) : False := by
  let j : L →+* (Germ (hyperfilter ℕ : Filter ℕ) L) := embed
  let : Algebra L (Germ (hyperfilter ℕ : Filter ℕ) L) := j.toAlgebra
  let : Algebra k (Germ (hyperfilter ℕ : Filter ℕ) L) := (j.comp (algebraMap k L)).toAlgebra
  have hT := IsScalarTower.of_algebraMap_eq (R := k) (S := L) (A := (Germ (hyperfilter ℕ : Filter ℕ) L)) (fun _ => rfl)
  have : CharZero (Germ (hyperfilter ℕ : Filter ℕ) L) := ⟨fun m n h => Nat.cast_injective (R := L) (j.injective (by rw [map_natCast,map_natCast];exact h))⟩
  obtain ⟨r,hr'⟩ : ∃ r, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), u n r = 1 :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall hr)
  have hr'' : liftVec u r = 1 := Germ.coe_eq.mpr hr'
  let w := fun i => liftVec (fun n => v n i)
  let b := fun i => (↑(fun n => a n i) : (Germ (hyperfilter ℕ : Filter ℕ) L))
  have hw (i) : w i ≠ 0 := liftVec_ne _ (fun n => hv n i)
  have hs (i j) (hij : i ≠ j) (x : (Germ (hyperfilter ℕ : Filter ℕ) L)) : x • w j ≠ w i :=
    liftVec_sep _ _ (fun n => h n i j hij) x
  have ht' (i) : Contact (fun l => j (c l)) (liftVec u) (w i) (b i) :=
    lift_contact c u _ _ (fun n => ht n i)
  choose z hz using plane_coords (M := (Germ (hyperfilter ℕ : Filter ℕ) L)) hd c hi (liftVec u) w b hw hs ht' r hr''
  have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), z = u n :=
    liftVec_eq (fun _ => z) u (funext hz)
  obtain ⟨n,hn⟩ := he.exists
  obtain ⟨m,hm,hm'⟩ :=
    (he.and ((eventually_cofinite_ne n).filter_mono hyperfilter_le_cofinite)).exists
  exact hm' (hu (hm.symm.trans hn))
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] {d : ℕ}

lemma normalized_plane (H : ProjPlane L) :
    ∃ u : Fin 4 → L, ∃ hu : u ≠ 0, Projectivization.mk L u hu = H ∧ ∃ i, u i = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, H.rep i ≠ 0 := Function.ne_iff.mp H.rep_nonzero
  let u := (H.rep i)⁻¹ • H.rep
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero hi) H.rep_nonzero
  exact ⟨u,hu,((Projectivization.mk_eq_mk_iff' L _ _ hu H.rep_nonzero).mpr
    ⟨(H.rep i)⁻¹,rfl⟩).trans H.mk_rep,i,inv_mul_cancel₀ hi⟩

lemma contact_rep (c : Monom4 d → L) (u : Fin 4 → L) (hu : u ≠ 0)
    (p : ProjPoint L) (hp : IsTangentAt (form c) (Projectivization.mk L u hu) p) :
    ∃ v : Fin 4 → L, ∃ h : v ≠ 0, Projectivization.mk L v h = p ∧ ∃ a, Contact c u v a := by
  obtain ⟨w,v,hw,hv,he,hv',h₁,h₂,a,h₃⟩ := hp
  obtain ⟨b,rfl⟩ := (Projectivization.mk_eq_mk_iff' L _ _ hw hu).mp he
  have hb : b ≠ 0 := by intro h;apply hw;rw [h,zero_smul]
  refine ⟨v,hv,hv',a*b,?_,h₂,fun i => ?_⟩
  · change b • u ⬝ᵥ v = 0 at h₁
    rw [smul_dotProduct,smul_eq_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hb
  · rw [h₃,Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma triple_rep (c : Monom4 d → L) (u : Fin 4 → L) (hu : u ≠ 0)
    (h : IsTritangentPlane (form c) (Projectivization.mk L u hu)) :
    ∃ (v : Fin 3 → Fin 4 → L) (a : Fin 3 → L), (∀ i, v i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ b : L, b • v j ≠ v i) ∧ ∀ i, Contact c u (v i) (a i) := by
  obtain ⟨p,q,r,hpq,hpr,hqr,hp,hq,hr⟩ := h
  let x := ![p,q,r]
  have ht (i) : IsTangentAt (form c) (Projectivization.mk L u hu) (x i) := by
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  have hh : Function.Injective x := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x,hpq,hpr,hqr,Ne.symm hpq,Ne.symm hpr,Ne.symm hqr]
  choose v hv he ha using fun i => contact_rep c u hu (x i) (ht i)
  choose a h₁ using ha
  refine ⟨v,a,hv,?_,h₁⟩
  intro i j hij b hb
  exact hij (hh (by rw [← he i,← he j];exact
    (Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr ⟨b,hb⟩))

theorem finite_planes [Algebra k L] [CharZero L] [IsAlgClosed L]
    (hd : 2 ≤ d) (c : Monom4 d → L) (hi : AlgebraicIndependent k c) :
    Finite {H : ProjPlane L // IsTritangentPlane (form c) H} := by
  by_contra hn
  let T := {H : ProjPlane L // IsTritangentPlane (form c) H}
  have : Infinite T := ⟨hn⟩
  let s : ℕ ↪ T := Infinite.natEmbedding _
  choose u hu he hr using fun n => normalized_plane (s n).val
  have hiu : Function.Injective u := by
    intro m n h
    apply s.injective
    apply Subtype.ext
    rw [← he m,← he n]
    exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr ⟨1,by rw [one_smul,h]⟩
  have ht (n) : IsTritangentPlane (form c) (Projectivization.mk L (u n) (hu n)) := by
    rw [he n];exact (s n).property
  choose v a hv h ht' using fun n => triple_rep c (u n) (hu n) (ht n)
  exact no_sequence hd c hi u hiu hr v a hv h ht'
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708

-- The coefficient independence observation was suggested in @SirMacke's notes.
lemma generic_independent (k : Type) [Field k] (d : ℕ) :
    ∃ c : Monom4 d → AlgebraicClosure (GenericSurfaceField k d),
      AlgebraicIndependent k c ∧ genericSurfaceBar k d = form c := by
  let R := MvPolynomial (Monom4 d) k
  let F := GenericSurfaceField k d
  let L := AlgebraicClosure F
  let a := IsScalarTower.toAlgHom k R F
  let g := IsScalarTower.toAlgHom k F L
  have ha : Function.Injective a := IsFractionRing.injective _ _
  refine ⟨_,((MvPolynomial.algebraicIndependent_X (Monom4 d) k).map' ha).map' g.injective,?_⟩
  exact form_map _ _

theorem tritangent_finite (k : Type) [Field k] [CharZero k] (d : ℕ) (hd : 2 ≤ d) :
    Finite (TritangentPlanes k d) := by
  obtain ⟨c,hc,he⟩ := generic_independent k d
  unfold TritangentPlanes
  rw [he]
  exact finite_planes hd c hc
end Tri
end

theorem OMA.solution : OMA.R_mo_330708_R1.H1 := by
  intro k _ _ d hd
  exact Tri.tritangent_finite k d (by omega)
