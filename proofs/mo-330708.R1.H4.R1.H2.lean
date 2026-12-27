import OMAReductions.R_mo_330708_R1_H4_R1

/-!
# Geometry at a divisorial degeneration of a tritangent plane

Credit: @PythonProgrammer77. Original reduction by @SirMacke.
The starting generic variations and finiteness arguments are from my
PRs 382727 and 382853. The conormal viewpoint and the use of test forms
are inspired by the notes of @Cameron-Lyons and @Loungeless respectively.

There are three main arguments.

1. At a cusp the derivative of a contact coordinate has a pole in
   a direction in which all coefficient derivatives are regular.
   Perturb by a form vanishing at the three marks but with nonzero
   slope in the null direction of the Hessian.

2. If two planes coalesce, perturb by a multiple of their product.
   Both plane velocities are zero. A derivation killing a nonzero
   element of positive valuation descends to the residue field in
   this situation. Testing the resulting conormal on multiples of
   the limiting plane squared recovers the cuspidal plane.

3. The special section has no fourth contact. The primitive chord
   rules out coalescence of two marks. Order the three marks by
   specialization. A system with a one-dimensional tangent space
   and three distinct lifts would admit a nonconstant second-order
   arc by integral interpolation. The cubic term excludes this arc.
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

end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
abbrev V4 (L : Type) := Fin 4 → L
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}

structure Triple (c : Monom4 d → L) where
  u : V4 L
  v : Fin 3 → V4 L
  a : Fin 3 → L
  r : Fin 4
  hr : u r = 1
  hv : ∀ i, v i ≠ 0
  sep : ∀ i j, i ≠ j → ∀ b : L, b • v j ≠ v i
  touch : ∀ i, Contact c u (v i) (a i)

namespace Triple
variable (T : Triple c)

lemma hu : T.u ≠ 0 := fun he => zero_ne_one ((congrFun he T.r).symm.trans T.hr)
def plane : ProjPlane L := Projectivization.mk L T.u T.hu

def frame : Matrix (Fin 4) (Fin 4) L :=
  Matrix.of ![T.a 0 • T.v 0,T.a 1 • T.v 1,T.a 2 • T.v 2,Pi.single T.r 1]

def Full : Prop := Function.Surjective T.frame.mulVec

lemma full [CharZero L] (hd : 2 ≤ d) (hi : AlgebraicIndependent k c) : T.Full :=
  variation_surjective hd c hi T.u T.v T.a T.hv T.sep T.touch T.r T.hr

lemma frame_inj (h : T.Full) : Function.Injective T.frame.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp h)

lemma prescribe_rows (h : T.Full) (t : Fin 3 → L) :
    ∃ x : V4 L, ∀ i, T.a i * (T.v i ⬝ᵥ x) = t i := by
  obtain ⟨x,hx⟩ := h ![t 0,t 1,t 2,0]
  refine ⟨x,fun i => ?_⟩
  rw [← smul_eq_mul,← smul_dotProduct]
  fin_cases i
  · exact congrFun hx 0
  · exact congrFun hx 1
  · exact congrFun hx 2

lemma ha (h : T.Full) (i) : T.a i ≠ 0 := by
  obtain ⟨x,hx⟩ := T.prescribe_rows h (fun _ => 1)
  exact left_ne_zero_of_mul ((hx i).trans_ne one_ne_zero)

lemma dual (h : T.Full) (t : Fin 3 → L) : ∃ x : V4 L, ∀ i, T.v i ⬝ᵥ x = t i := by
  obtain ⟨x,hx⟩ := T.prescribe_rows h (fun i => T.a i * t i)
  exact ⟨x,fun i => mul_left_cancel₀ (T.ha h i) (hx i)⟩

lemma annihilator (h : T.Full) (w : V4 L) (hw : ∀ i, w ⬝ᵥ T.v i = 0) :
    w = w T.r • T.u := by
  apply T.frame_inj h
  have he (i) : (T.a i • T.v i) ⬝ᵥ w = (T.a i • T.v i) ⬝ᵥ (w T.r • T.u) := by
    rw [smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_comm,hw,
      dotProduct_comm,(T.touch i).1,smul_zero,smul_zero,smul_zero]
  funext j
  fin_cases j
  · exact he 0
  · exact he 1
  · exact he 2
  · change Pi.single T.r (1 : L) ⬝ᵥ w = Pi.single T.r (1 : L) ⬝ᵥ (w T.r • T.u)
    simp [T.hr]

lemma stationary (h : T.Full) (D : Derivation k L L)
    (he : ∀ i, eval₂ (RingHom.id L) (T.v i) (form (fun j => D (c j))) = 0) :
    ∀ j, D (T.u j) = 0 := by
  have hw := T.annihilator h (fun j => D (T.u j)) (by
    intro i
    have h' := (contact_variation D c T.u _ _ (T.touch i)).trans (he i)
    rw [smul_dotProduct,smul_eq_mul,dotProduct_comm] at h'
    exact (mul_eq_zero.mp h').resolve_left (T.ha h i))
  rw [T.hr,Derivation.map_one_eq_zero,zero_smul] at hw
  exact fun j => congrFun hw j
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
abbrev Forms (L : Type) [Field L] := MvPolynomial (Fin 4) L
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}

abbrev ev (v : V4 L) := eval v
def grad (p : Forms L) (v : V4 L) : V4 L := fun j => eval v (pderiv j p)
def lin (u : V4 L) : Forms L := ∑ i, C (u i) * X i

lemma lin_hom (u : V4 L) : (lin u).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

lemma lin_val (u v : V4 L) : eval v (lin u) = v ⬝ᵥ u := by
  rw [dotProduct_comm]
  simp [lin,map_sum,dotProduct]

lemma lin_grad (u v : V4 L) : grad (lin u) v = u := by
  funext i
  unfold grad lin
  rw [map_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp

lemma grad_mul (p q : Forms L) (v : V4 L) :
    grad (p*q) v = eval v p • grad q v + eval v q • grad p v := by
  ext i
  simp [grad]

lemma grad_smul (p : Forms L) (x : L) (v : V4 L) :
    grad (C x*p) v = x • grad p v := by
  ext i
  simp [grad]

lemma grad_radial {p : Forms L} (hp : p.IsHomogeneous d) (v : V4 L) :
    v ⬝ᵥ grad p v = d * eval v p := by
  have h := congrArg (eval v) hp.sum_X_mul_pderiv
  simpa [map_sum,nsmul_eq_mul,grad,dotProduct] using h

def hess (p : Forms L) (v : V4 L) :=
  Matrix.of (fun i j => eval v (pderiv j (pderiv i p)))

lemma hess_radial {p : Forms L} (hp : p.IsHomogeneous d) (v : V4 L) :
    (hess p v).mulVec v = ((d-1 : ℕ) : L) • grad p v := by
  funext i
  exact (dotProduct_comm _ _).trans (grad_radial (hp.pderiv (i := i)) v)

lemma derive_grad (D : Derivation k L L) (c : Monom4 d → L) (v : V4 L) :
    (fun i => D (grad (form c) v i)) = grad (form (fun i => D (c i))) v +
      (hess (form c) v).mulVec (fun i => D (v i)) := by
  funext i
  have he : AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (pderiv i (form c)) =
      pderiv i (form (fun i => D (c i))) := by
    have hf (m) : D (coeff m (form c)) = coeff m (form (fun i => D (c i))) := by
      simp only [form,coeff_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [coeff_monomial,coeff_monomial]
      split <;> simp
    ext m
    rw [coeff_addMonoidAlgebraMap,coeff_pderiv,coeff_pderiv]
    change D (_ * _) = _
    rw [Derivation.leibniz,map_add,Derivation.map_natCast,Derivation.map_one_eq_zero,hf]
    simp [mul_comm]
  unfold grad
  rw [derive_eval,he,Pi.add_apply,Matrix.mulVec,dotProduct_comm]
  rfl
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ} {c : Monom4 d → L}

lemma four_rows (u b w z p : V4 L)
    (h₀ : ∀ a t : L, ∃ x, u ⬝ᵥ x = a ∧ b ⬝ᵥ x = t)
    (h₁ : ∀ a t : L, ∃ x, u ⬝ᵥ x = 0 ∧ b ⬝ᵥ x = 0 ∧ w ⬝ᵥ x = a ∧ z ⬝ᵥ x = t)
    (hu : u ⬝ᵥ p = 0) (hb : b ⬝ᵥ p = 0) (hw : w ⬝ᵥ p = 0) (hz : z ⬝ᵥ p = 0) :
    p = 0 := by
  let M := Matrix.of ![u,b,w,z]
  have hs : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨x,hx,hx'⟩ := h₀ (y 0) (y 1)
    obtain ⟨v,h₁,h₂,h₃,h₄⟩ := h₁ (y 2 - w ⬝ᵥ x) (y 3 - z ⬝ᵥ x)
    refine ⟨x+v,?_⟩
    funext i
    fin_cases i
    · change u ⬝ᵥ (x+v) = y 0
      rw [dotProduct_add,hx,h₁,add_zero]
    · change b ⬝ᵥ (x+v) = y 1
      rw [dotProduct_add,hx',h₂,add_zero]
    · change w ⬝ᵥ (x+v) = y 2
      rw [dotProduct_add,h₃];ring
    · change z ⬝ᵥ (x+v) = y 3
      rw [dotProduct_add,h₄];ring
  apply Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  rw [Matrix.mulVec_zero]
  funext i
  fin_cases i
  · exact hu
  · exact hb
  · exact hw
  · exact hz

lemma independent_pair (u b : V4 L) (r : Fin 4) (hr : u r = 1)
    (h : b ≠ b r • u) (a t : L) : ∃ x, u ⬝ᵥ x = a ∧ b ⬝ᵥ x = t := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [Pi.smul_apply,smul_eq_mul] at hj
  let y := (t-b r*a) / (b j-b r*u j)
  refine ⟨Pi.single r (a-u j*y) + Pi.single j y,?_,?_⟩
  · rw [dotProduct_add,dotProduct_single,dotProduct_single,hr];ring
  · rw [dotProduct_add,dotProduct_single,dotProduct_single]
    have he : y * (b j - b r*u j) = t - b r*a := div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
    linear_combination he

lemma form_hom (c : Monom4 d → L) : (form c).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i _
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_four]
  exact i.property

namespace Triple
variable (T : Triple c)

def hrow (i j : Fin 3) : V4 L := Matrix.vecMul (T.v j) (hess (form c) (T.v i))

lemma hrow_radial (i j : Fin 3) : T.hrow i j ⬝ᵥ T.v i = 0 := by
  unfold hrow
  rw [← Matrix.dotProduct_mulVec,hess_radial (form_hom c)]
  have he : grad (form c) (T.v i) = T.a i • T.u := funext (T.touch i).2.2
  rw [he,dotProduct_smul,dotProduct_smul,dotProduct_comm,(T.touch j).1,smul_zero,smul_zero]

lemma hrow_variation {k : Type} [Field k] [Algebra k L]
    (D : Derivation k L L) (hD : ∀ j, D (T.u j) = 0) (i j : Fin 3) :
    T.hrow i j ⬝ᵥ (fun l => D (T.v i l)) =
      -(T.v j ⬝ᵥ grad (form (fun m => D (c m))) (T.v i)) := by
  have he := derive_grad D c (T.v i)
  have hf : (fun l => D (grad (form c) (T.v i) l)) = D (T.a i) • T.u := by
    ext l
    rw [grad,(T.touch i).2.2,Derivation.leibniz,hD,smul_zero,zero_add,
      Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [hf] at he
  unfold hrow
  rw [← Matrix.dotProduct_mulVec,eq_sub_iff_add_eq'.mpr he.symm,
    dotProduct_sub,dotProduct_smul,dotProduct_comm,(T.touch j).1,smul_zero,zero_sub]
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ} {c : Monom4 d → L}

lemma rescale {p : Forms L} (hp : p.IsHomogeneous d) (v : V4 L) (t : L) :
    ev (t • v) p = t^d * eval v p := by
  rw [← form_eq p hp,form,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : (monom4Exp i).degree = d := by
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_four]
    exact i.property
  simp only [ev,eval_monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finsupp.prod_mul]
  have ht : (monom4Exp i).prod (fun _ e => t^e) = t^d := by
    rw [Finsupp.prod,Finset.prod_pow_eq_pow_sum]
    exact congrArg (t ^ ·) hd
  rw [ht]
  ring

lemma rescale_grad {p : Forms L} (hp : p.IsHomogeneous d) (v : V4 L) (t : L) :
    grad p (t • v) = t^(d-1) • grad p v := funext fun j => rescale (hp.pderiv (i := j)) v t

namespace Triple
variable (T W : Triple c)

lemma disjoint (hT : T.Full) (hne : T.plane ≠ W.plane) (i j) (t : L) :
    t • W.v j ≠ T.v i := by
  intro ht
  have he := rescale_grad (form_hom c) (W.v j) t
  rw [ht,show grad (form c) (T.v i) = T.a i • T.u from funext (T.touch i).2.2,
    show grad (form c) (W.v j) = W.a j • W.u from funext (W.touch j).2.2] at he
  apply hne
  apply (Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr
  use (T.a i)⁻¹ * (t^(d-1)*W.a j)
  rw [mul_smul,mul_smul,← he,inv_smul_smul₀ (T.ha hT i)]

lemma linear_cut (h : T.Full) (p : V4 L) (hp : p ≠ 0) (hu : T.u ⬝ᵥ p = 0) :
    ∃ (j : Fin 3) (x : V4 L), p ⬝ᵥ x ≠ 0 ∧ ∀ i, i ≠ j → T.v i ⬝ᵥ x = 0 := by
  obtain ⟨r,hr⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
  choose w hw using fun j : Fin 3 => T.dual h (fun i => if i = j then T.v i r else 0)
  let g := (Pi.single r 1 : V4 L) - ∑ i, w i
  have hg : ∀ i, g ⬝ᵥ T.v i = 0 := by
    intro i
    rw [dotProduct_comm]
    simp [g,dotProduct_sub,dotProduct_sum,hw]
  have hg' : g ⬝ᵥ p = 0 := by
    rw [T.annihilator h g hg,smul_dotProduct,hu,smul_zero]
  have he : ∃ j, p ⬝ᵥ w j ≠ 0 := by
    by_contra! hn
    rw [dotProduct_comm] at hg'
    simp [g,dotProduct_sub,dotProduct_sum,hn,hr] at hg'
  obtain ⟨j,hj⟩ := he
  exact ⟨j,w j,hj,fun i hi => by rw [hw,if_neg hi]⟩

lemma quad_cut (h : T.Full) (p : V4 L) (hp : p ≠ 0) (hu : T.u ⬝ᵥ p = 0)
    (hs : ∀ j, ∀ t : L, t • T.v j ≠ p) :
    ∃ q : Forms L, q.IsHomogeneous 2 ∧ eval p q ≠ 0 ∧ ∀ j, ev (T.v j) q = 0 := by
  obtain ⟨j,x,hx,he⟩ := T.linear_cut h p hp hu
  obtain ⟨f,hf,hj,hp'⟩ := separating_linear p (T.v j) (T.hv j) (hs j)
  refine ⟨lin x*f,(lin_hom _).mul hf,by rw [map_mul,lin_val];exact mul_ne_zero hx hp',?_⟩
  intro i
  by_cases hi : i = j
  · subst i;simp [ev,hj]
  · simp [ev,lin_val,he i hi]
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ} {c : Monom4 d → L}

namespace Triple
variable (T : Triple c)

lemma fixed_dot {k : Type} [Field k] [Algebra k L] (D : Derivation k L L)
    (u v : V4 L) (hu : ∀ i, D (u i) = 0) (h : u ⬝ᵥ v = 0) :
    u ⬝ᵥ (fun i => D (v i)) = 0 := by
  have he := congrArg D h
  simpa [dotProduct,map_sum,Derivation.leibniz,hu] using he
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] {d : ℕ}

abbrev Closure (k : Type) [Field k] (d : ℕ) := AlgebraicClosure (GenericSurfaceField k d)

def coeffs (k : Type) [Field k] (d : ℕ) : Monom4 d → Closure k d :=
  algebraMap (GenericSurfaceField k d) (Closure k d) ∘
    (algebraMap (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) ∘ X)

lemma coeff_basis (k : Type) [Field k] (d : ℕ) : IsTranscendenceBasis k (coeffs k d) := by
  have : Algebra.IsAlgebraic (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) := by
    exact IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic (GenericSurfaceField k d) (GenericSurfaceField k d))
  have hb : IsTranscendenceBasis k (algebraMap (MvPolynomial (Monom4 d) k)
      (GenericSurfaceField k d) ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Monom4 d) k).algebraMap_comp
  exact hb.algebraMap_comp

end Tri
end

noncomputable section
namespace Tri
open IsLocalRing IsDiscreteValuationRing
variable {k R : Type} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CharZero (ResidueField R)] [Algebra k R]

lemma reduce_uniformizer (D : Derivation k R R) (z : R) (hz : z ≠ 0)
    (hm : residue R z = 0) (hd : D z = 0) {p : R} (hp : Irreducible p) :
    residue R (D p) = 0 := by
  obtain ⟨n,u,h⟩ := eq_unit_mul_pow_irreducible hz hp
  have hu : residue R (u : R) ≠ 0 := ((isUnit_iff_ne_zero).mp (u.isUnit.map (residue R)))
  have h₀ : residue R p = 0 := by
    rw [residue_eq_zero_iff,hp.maximalIdeal_eq]
    exact Ideal.subset_span rfl
  cases n with
  | zero => rw [h,pow_zero,mul_one] at hm;exact (hu hm).elim
  | succ n =>
    rw [h,Derivation.leibniz,Derivation.leibniz_pow,Nat.succ_sub_one,nsmul_eq_mul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul] at hd
    have h₁ : (u : R) * (↑(n+1 : ℕ) * D p) + p * D u = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
      rw [mul_zero,← hd,pow_succ]
      ring
    have h₂ := congrArg (residue R) h₁
    rw [map_add,map_mul,map_mul,map_natCast,map_mul,h₀,zero_mul,add_zero,map_zero] at h₂
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hu)).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

lemma reduce_ideal (D : Derivation k R R) (z : R) (hz : z ≠ 0)
    (hm : residue R z = 0) (hd : D z = 0) (x : R) (hx : residue R x = 0) :
    residue R (D x) = 0 := by
  obtain ⟨p,hp⟩ := exists_irreducible R
  have h₀ : residue R p = 0 := by
    rw [residue_eq_zero_iff,hp.maximalIdeal_eq]
    exact Ideal.subset_span rfl
  rw [residue_eq_zero_iff,hp.maximalIdeal_eq,Ideal.mem_span_singleton] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,h₀,
    reduce_uniformizer D z hz hm hd hp,zero_mul,mul_zero,add_zero]
end Tri
end

noncomputable section
namespace Tri
open IsLocalRing IsDiscreteValuationRing
variable {k R E : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]

lemma restrict_der (f : R →ₐ[k] E) (hf : Function.Injective f) (D : Derivation k E E)
    (h : ∀ x, D (f x) ∈ Set.range f) :
    ∃ d : Derivation k R R, ∀ x, f (d x) = D (f x) := by
  choose g hg using h
  let d : Derivation k R R :=
    { toFun := g
      map_add' := by
        intro a b
        apply hf
        rw [hg,map_add,map_add,map_add,hg,hg]
      map_smul' := by
        intro a b
        apply hf
        simp [hg]
      map_one_eq_zero' := by
        change g 1 = 0
        apply hf
        rw [hg,map_one,Derivation.map_one_eq_zero,map_zero]
      leibniz' := by
        intro a b
        change g (a*b) = a • g b + b • g a
        apply hf
        simp [hg,Derivation.leibniz] }
  exact ⟨d,hg⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
  {ι : Type} (c : ι → R)

lemma reduce_der (D : Derivation k R R) (z : R) (hz : z ≠ 0)
    (hm : residue R z = 0) (hd : D z = 0)
    (hκ : ∀ d : Derivation k (ResidueField R) (ResidueField R),
      (∀ i, d (residue R (c i)) = 0) → ∀ x, d x = 0)
    (hc : ∀ i, residue R (D (c i)) = 0) (x : R) : residue R (D x) = 0 := by
  let f := IsScalarTower.toAlgHom k R (ResidueField R)
  have hs : Function.Surjective f := residue_surjective
  have hi : ∀ y, f y = 0 → f (D y) = 0 := reduce_ideal D z hz hm hd
  let d := Derivation.liftOfSurjective hs hi
  have h (y) : d (residue R y) = residue R (D y) :=
    Derivation.liftOfSurjective_apply hs hi y
  exact (h x).symm.trans (hκ d (fun i => (h _).trans (hc i)) _)
end Tri
end

noncomputable section
namespace Tri
open IsLocalRing IsDiscreteValuationRing
variable {k R E ι : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]
  [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]

lemma lower_bound (f : R →ₐ[k] E) (hf : Function.Injective f) (D : Derivation k E E)
    (z : R) (hz : z ≠ 0) (hm : residue R z = 0) (hd : D (f z) = 0)
    (c : ι → R) (hκ : ∀ d : Derivation k (ResidueField R) (ResidueField R),
      (∀ i, d (residue R (c i)) = 0) → ∀ x, d x = 0)
    (hc : ∀ i, D (f (c i)) ∈ Set.range f) {p : R} (hp : Irreducible p) (n : ℕ)
    (hb : ∀ x, (f p)^n * D (f x) ∈ Set.range f) : ∀ x, D (f x) ∈ Set.range f := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    obtain ⟨d,he⟩ := restrict_der f hf ((f p)^(n+1) • D) hb
    have he' (x) : f (d x) = (f p)^(n+1) * D (f x) := he x
    have hz' : d z = 0 := by
      apply hf
      rw [he',hd,mul_zero,map_zero]
    have h₀ : residue R p = 0 := by
      rw [residue_eq_zero_iff,hp.maximalIdeal_eq]
      exact Ideal.subset_span rfl
    have hc' (i) : residue R (d (c i)) = 0 := by
      obtain ⟨y,hy⟩ := hc i
      have heq : d (c i) = p^(n+1)*y := by
        apply hf
        rw [he',map_mul,map_pow,hy]
      rw [heq,map_mul,map_pow,h₀,zero_pow (Nat.succ_ne_zero _),zero_mul]
    apply ih
    intro x
    have hx := reduce_der c d z hz hm hz' hκ hc' x
    rw [residue_eq_zero_iff,hp.maximalIdeal_eq,Ideal.mem_span_singleton] at hx
    obtain ⟨y,hy⟩ := hx
    refine ⟨y,?_⟩
    apply mul_left_cancel₀ ((map_ne_zero_iff _ hf).mpr hp.ne_zero)
    rw [← map_mul,← hy,he',pow_succ',mul_assoc]

lemma stationary_dvr (f : R →ₐ[k] E) (hf : Function.Injective f) (D : Derivation k E E)
    (z : R) (hz : z ≠ 0) (hm : residue R z = 0) (hd : D (f z) = 0)
    (c : ι → R) (hκ : ∀ d : Derivation k (ResidueField R) (ResidueField R),
      (∀ i, d (residue R (c i)) = 0) → ∀ x, d x = 0)
    (hc : ∀ i, D (f (c i)) ∈ Set.range f)
    (hb : ∃ a : R, a ≠ 0 ∧ ∀ x, f a * D (f x) ∈ Set.range f) :
    ∃ d : Derivation k (ResidueField R) (ResidueField R),
      ∀ x, ∃ y, f y = D (f x) ∧ residue R y = d (residue R x) := by
  obtain ⟨a,ha,hb⟩ := hb
  obtain ⟨p,hp⟩ := exists_irreducible R
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible ha hp
  have hg := lower_bound f hf D z hz hm hd c hκ hc hp n (by
    intro x
    obtain ⟨y,hy⟩ := hb x
    refine ⟨(↑u⁻¹ : R)*y,?_⟩
    rw [map_mul,hy,map_mul,map_pow,← mul_assoc,← mul_assoc,← map_mul,
      Units.inv_mul,map_one,one_mul])
  obtain ⟨d,he⟩ := restrict_der f hf D hg
  have hz' : d z = 0 := hf ((he z).trans (hd.trans (map_zero f).symm))
  let g := IsScalarTower.toAlgHom k R (ResidueField R)
  have hs : Function.Surjective g := residue_surjective
  have hi : ∀ y, g y = 0 → g (d y) = 0 := reduce_ideal d z hz hm hz'
  exact ⟨Derivation.liftOfSurjective hs hi,fun x => ⟨d x,he x,
    (Derivation.liftOfSurjective_apply hs hi x).symm⟩⟩
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}
namespace Triple
variable (T : Triple c)

lemma plane_speed (ht : T.Full) (D : Derivation k L L) (i : Fin 3) :
    T.v i ⬝ᵥ (fun j => D (T.u j)) = ev (T.v i) (form (fun m => D (c m))) / T.a i := by
  have h := contact_variation D c _ _ _ (T.touch i)
  rw [smul_dotProduct,smul_eq_mul,mul_comm] at h
  exact (eq_div_iff (T.ha ht i)).mpr h

end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}
namespace Triple
variable (T : Triple c)

def Allows (k : Type) [Field k] [Algebra k L] (c : Monom4 d → L) (x : V4 L) : Prop :=
  ∀ a b : V4 L, ∃ D : Derivation k L L,
    form (fun m => D (c m)) = lin x * lin x * lin a ^ (d-3) * lin b

end Triple
end Tri
end

noncomputable section
namespace Tri
open Polynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero E]

lemma derivative_mem (D : Derivation k E E) (s : Set E) (S : IntermediateField k E)
    (hs : s ⊆ S) (V : Submodule S E) (h : ∀ y ∈ s, D y ∈ V)
    (x : E) (hx : x ∈ S) (ha : IsAlgebraic (IntermediateField.adjoin k s) x) :
    D x ∈ V := by
  let A := IntermediateField.adjoin k s
  have hle : A ≤ S := IntermediateField.adjoin_le_iff.mpr hs
  have hm {a b : E} (hu : a ∈ S) (hv : b ∈ V) : a*b ∈ V := V.smul_mem (⟨a,hu⟩ : S) hv
  have hg {y : E} (hy : y ∈ A) : D y ∈ V := by
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy => exact h y hy
    | algebraMap r => rw [D.map_algebraMap];exact zero_mem _
    | add a b _ _ ha hb => rw [map_add];exact add_mem ha hb
    | inv a ha ih =>
      rw [Derivation.leibniz_inv,smul_eq_mul]
      exact hm (neg_mem (pow_mem (S.inv_mem (hle ha)) _)) ih
    | mul a b ha hb ia ib =>
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (hm (hle ha) ib) (hm (hle hb) ia)
  have hpoly (p : A[X]) :
      D (aeval x p) - aeval x (derivative p) * D x ∈ V := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [aeval_C,derivative_C,map_zero,zero_mul,sub_zero]
      exact hg a.property
    | add p q hp hq =>
      rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
      exact add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
        map_mul (aeval x) _ X,map_mul (aeval x) _ X,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      convert hm hx ih using 1
      ring
  have hv := hpoly (minpoly A x)
  rw [minpoly.aeval,map_zero,zero_sub,neg_mem_iff] at hv
  have hn := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval A x)
  have he (p : A[X]) : aeval x p ∈ S := by
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C];exact hle a.property
    | add p q hp hq => rw [map_add];exact add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
      exact mul_mem ih hx
  have hz := hm (S.inv_mem (he (derivative (minpoly A x)))) hv
  change aeval x (derivative (minpoly A x)) ≠ 0 at hn
  rwa [inv_mul_cancel_left₀ hn] at hz
end Tri
end

noncomputable section
namespace Tri
variable {k E R ι : Type} [Field k] [Field E] [Algebra k E] [CommRing R] [IsDomain R]
  [Algebra k R]

lemma kill_algebraic [CharZero E] (x : ι → E)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) E)
    (D : Derivation k E E) (h : ∀ i, D (x i) = 0) (y) : D y = 0 := by
  apply derivative_mem D (Set.range x) (⊤ : IntermediateField k E) (by simp)
    (⊥ : Submodule (⊤ : IntermediateField k E) E) _ y (by simp) (ha.isAlgebraic y)
  rintro _ ⟨i,rfl⟩
  exact h i

lemma clear_one (f : R →ₐ[k] E) {x : E} (hx : x ∈ IntermediateField.adjoin k (Set.range f)) :
    ∃ a : R, a ≠ 0 ∧ f a * x ∈ Set.range f := by
  have hle : Algebra.adjoin k (Set.range f) ≤ f.range := Algebra.adjoin_le (fun _ h => h)
  obtain ⟨r,hr,s,hs,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h : s = 0
  · exact ⟨1,one_ne_zero,0,by simp [h]⟩
  obtain ⟨a,rfl⟩ := hle hs
  refine ⟨a,fun he => h (by rw [he,map_zero]),?_⟩
  change f a * (r / f a) ∈ Set.range f
  change f a ≠ 0 at h
  rw [mul_div_cancel₀ _ h]
  exact hle hr

lemma clear_finite (f : R →ₐ[k] E) (w : R → E)
    (h : ∀ x, w x ∈ IntermediateField.adjoin k (Set.range f)) (s : Finset R) :
    ∃ a : R, a ≠ 0 ∧ ∀ x ∈ s, f a * w x ∈ Set.range f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | insert x s _ ih =>
    obtain ⟨a,ha,y,hy⟩ := clear_one f (h x)
    obtain ⟨b,hb,hb'⟩ := ih
    refine ⟨a*b,mul_ne_zero ha hb,fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨b*y,by rw [map_mul,hy,map_mul];ring⟩
    obtain ⟨t,ht⟩ := hb' z hz
    exact ⟨a*t,by rw [map_mul,ht,map_mul,mul_assoc]⟩

lemma clear_all [CharZero E] [Algebra.EssFiniteType k R] (f : R →ₐ[k] E) (c : ι → R)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (f ∘ c))) E)
    (D : Derivation k E E) (hc : ∀ i, D (f (c i)) ∈ Set.range f) :
    ∃ a : R, a ≠ 0 ∧ ∀ x, f a * D (f x) ∈ Set.range f := by
  let S := IntermediateField.adjoin k (Set.range f)
  have hs (x) : f x ∈ S := IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩
  have h (x) : D (f x) ∈ S := by
    have hle : Set.range (f ∘ c) ⊆ S := by
      rintro _ ⟨i,rfl⟩
      exact hs _
    have hg : ∀ y ∈ Set.range (f ∘ c), D y ∈ LinearMap.range (Algebra.linearMap S E) := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨y,hy⟩ := hc i
      exact ⟨⟨_,hs y⟩,hy⟩
    obtain ⟨b,hb⟩ := derivative_mem D _ S hle _ hg (f x) (hs x) (ha.isAlgebraic _)
    rw [← hb]
    exact b.property
  obtain ⟨s,hs⟩ := (Algebra.essFiniteType_iff k R).mp inferInstance
  obtain ⟨a,ha,he⟩ := clear_finite f (fun x => D (f x)) h s
  let d := f a • D
  have hm (x) (hx : x ∈ Algebra.adjoin k (s : Set R)) : d (f x) ∈ f.range := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact he y hy
    | algebraMap r =>
      rw [AlgHom.commutes,Derivation.map_algebraMap]
      exact zero_mem _
    | add y z _ _ hy hz => rw [map_add,map_add];exact add_mem hy hz
    | mul y z _ _ hy hz =>
      rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (mul_mem ⟨y,rfl⟩ hz) (mul_mem ⟨z,rfl⟩ hy)
  refine ⟨a,ha,fun x => ?_⟩
  obtain ⟨t,ht,hu,hxt⟩ := hs x
  have h₁ := hm _ hxt
  rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h₁
  have h₂ : f t * d (f x) ∈ f.range := by
    simpa using sub_mem h₁ (mul_mem (show f x ∈ f.range from ⟨x,rfl⟩) (hm _ ht))
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨b,hb⟩ := h₂
  change f b = f (↑u : R) * d (f x) at hb
  refine ⟨(↑u⁻¹ : R)*b,?_⟩
  rw [map_mul,hb,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  rfl
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L R : Type} [Field k] [Field L] [CommRing R] [Algebra k L]
  {d : ℕ} {c : Monom4 d → L}

def testProduct (d : ℕ) (x y a b : V4 R) : MvPolynomial (Fin 4) R :=
  let l := fun v : V4 R => ∑ i, C (v i) * X i
  l x * l y * l a ^ (d-3) * l b

def testCoeff (d : ℕ) (x y a b : V4 R) (i : Monom4 d) : R :=
  coeff (monom4Exp i) (testProduct d x y a b)

lemma test_map (hd : 4 ≤ d) (f : R →+* L) (x y a b : V4 R) :
    form (f ∘ testCoeff d x y a b) =
      lin (f ∘ x) * lin (f ∘ y) * lin (f ∘ a) ^ (d-3) * lin (f ∘ b) := by
  have hp : (testProduct d x y a b).IsHomogeneous d := by
    let l := fun v : V4 R => (∑ i, C (v i) * X i : MvPolynomial (Fin 4) R)
    have hl (v) : (l v).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ =>
      (isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
    have h := (((hl x).mul (hl y)).mul ((hl a).pow (d-3))).mul (hl b)
    rwa [show 1+1+1*(d-3)+1 = d by omega] at h
  have he : MvPolynomial.map f (testProduct d x y a b) =
      lin (f ∘ x) * lin (f ∘ y) * lin (f ∘ a) ^ (d-3) * lin (f ∘ b) := by
    simp [testProduct,lin,map_sum]
  rw [← he,← form_eq _ (hp.map f)]
  simp [Function.comp_def,testCoeff,coeff_map]

lemma stationary_pair (T W : Triple c) (hT : T.Full) (hW : W.Full)
    (D : Derivation k L L) (a b : V4 L)
    (hD : form (fun j => D (c j)) = lin T.u * lin W.u * lin a ^ (d-3) * lin b) :
    ∀ i, D (T.u i - W.u i) = 0 := by
  have he (v : V4 L) (h : T.u ⬝ᵥ v = 0 ∨ W.u ⬝ᵥ v = 0) :
      eval v (form (fun j => D (c j))) = 0 := by
    rw [hD,map_mul,map_mul,map_mul,lin_val,lin_val,dotProduct_comm v T.u,
      dotProduct_comm v W.u]
    rcases h with h|h <;> simp [h]
  intro i
  rw [map_sub,T.stationary hT D (fun j => he _ (.inl (T.touch j).1)),
    W.stationary hW D (fun j => he _ (.inr (W.touch j).1)),sub_zero]
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing
variable {k E R : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
  [Algebra k R] [Algebra.EssFiniteType k R] {d : ℕ}

lemma descend_variation (f : R →ₐ[k] E) (hf : Function.Injective f) (c : Monom4 d → R)
    (hc : IsTranscendenceBasis k (f ∘ c))
    (hκ : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue R ∘ c)))
      (ResidueField R)) (D : Derivation k E E)
    (z : R) (hz : z ≠ 0) (h₀ : residue R z = 0) (hd : D (f z) = 0)
    (w : Monom4 d → R) (hw : ∀ i, D (f (c i)) = f (w i)) :
    ∃ δ : Derivation k (ResidueField R) (ResidueField R),
      ∀ i, δ (residue R (c i)) = residue R (w i) := by
  have h₁ : ∀ i, D (f (c i)) ∈ Set.range f := fun i => ⟨_,(hw i).symm⟩
  have h₂ := clear_all f c hc.isAlgebraic_field D h₁
  obtain ⟨δ,hδ⟩ := stationary_dvr f hf D z hz h₀ hd c
    (fun d h => kill_algebraic _ hκ d h) h₁ h₂
  refine ⟨δ,fun i => ?_⟩
  obtain ⟨y,hy,he⟩ := hδ (c i)
  rw [← he,hf (hy.trans (hw i))]

end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L R : Type} [Field k] [Field L] [CommRing R] [Algebra k L] {d : ℕ}

def rawForm (c : Monom4 d → R) : MvPolynomial (Fin 4) R :=
  ∑ i, monomial (monom4Exp i) (c i)

lemma raw_map (f : R →+* L) (c : Monom4 d → R) :
    MvPolynomial.map f (rawForm c) = form (f ∘ c) := by
  simp [rawForm,form,map_sum,map_monomial]

lemma map_dot (f : R →+* L) (x y : V4 R) :
    f (x ⬝ᵥ y) = (f ∘ x) ⬝ᵥ (f ∘ y) := by simp [dotProduct,map_sum]

def bilinear (c : Monom4 d → R) (p u v : V4 R) : R :=
  ∑ i, u i * ∑ j, eval p (pderiv j (pderiv i (rawForm c))) * v j

lemma map_bilinear (f : R →+* L) (c : Monom4 d → R) (p u v : V4 R) :
    f (bilinear c p u v) = (f ∘ u) ⬝ᵥ (hess (form (f ∘ c)) (f ∘ p)).mulVec (f ∘ v) := by
  simp only [bilinear,map_sum,map_mul,map_eval,← pderiv_map,raw_map]
  rfl

end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708 IsLocalRing
variable {R L : Type} [CommRing R] [IsLocalRing R] [Field L] {d : ℕ}

lemma lift_kill (p : V4 R) (hp : p 0 = 1) (u : V4 (ResidueField R))
    (h : (residue R ∘ p) ⬝ᵥ u = 0) :
    ∃ x : V4 R, p ⬝ᵥ x = 0 ∧ residue R ∘ x = u := by
  choose a ha using fun i => residue_surjective (R := R) (u i)
  have h₁ : residue R (p ⬝ᵥ a) = 0 := by rw [map_dot,show residue R ∘ a = u from funext ha,h]
  refine ⟨a - Pi.single 0 (p ⬝ᵥ a),?_,?_⟩
  · rw [dotProduct_sub,dotProduct_single,hp,one_mul,sub_self]
  · funext i
    by_cases hi : i = 0
    · subst i;simp [ha,h₁]
    · simp [hi,ha]

end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero E]
  {d : ℕ} {c : Monom4 d → E}

lemma no_fourth (hd : 2 ≤ d) (hi : AlgebraicIndependent k c) (T : Triple c)
    (p : V4 E) (hp : p 0 = 1) (hv : ∀ i, T.v i 0 = 1)
    (a : E) (ht : Contact c T.u p a) : ∃ i, p = T.v i := by
  by_contra! h
  have hT := T.full hd hi
  have hs (i) (t : E) : t • T.v i ≠ p := by
    intro he
    have hh := congrFun he 0
    rw [Pi.smul_apply,smul_eq_mul,hv,hp,mul_one] at hh
    rw [hh,one_smul] at he
    exact h i he.symm
  have hn : p ≠ 0 := by intro he;rw [he,Pi.zero_apply] at hp;exact zero_ne_one hp
  obtain ⟨g,hg,hgp,hgi⟩ := T.quad_cut hT p hn ht.1 hs
  let q := g*X 0^(d-2)
  have hq : q.IsHomogeneous d := by
    have hh := hg.mul ((isHomogeneous_X E 0).pow (d-2))
    rwa [show 2+1*(d-2) = d by omega] at hh
  obtain ⟨D,hD⟩ := prescribe _ hi (fun j => coeff (monom4Exp j) q)
  have he : form (fun i => D (c i)) = q := by
    rw [show (fun i => D (c i)) = _ from funext hD,form_eq _ hq]
  have hu := T.stationary hT D (fun i => by
    rw [he,eval₂_id,map_mul,show ev (T.v i) g = 0 from hgi i,zero_mul])
  have hf := contact_variation D c _ _ _ ht
  rw [show (fun i => D (T.u i)) = 0 from funext hu,dotProduct_zero,he] at hf
  simp [q,hp,hgp.symm] at hf

variable {F : Type} [Field F] [Algebra F E]

omit [CharZero E] in
lemma normalized_eq (x y : V4 E) (hx : x ≠ 0) (hy : y ≠ 0) (h₁ : x 0 = 1) (h₂ : y 0 = 1)
    (h : Projectivization.mk E x hx = Projectivization.mk E y hy) : x = y := by
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp h
  have he := congrFun ha 0
  rw [Pi.smul_apply,smul_eq_mul,h₁,h₂,mul_one] at he
  rw [he,one_smul] at ha
  exact ha.symm

omit [CharZero E] in
lemma image_contact (σ : E ≃ₐ[F] E) (hσ : ∀ i, σ (c i) = c i)
    (T : Triple c) (i) : Contact c (σ ∘ T.u) (σ ∘ T.v i) (σ (T.a i)) := by
  have hF : MvPolynomial.map σ.toRingHom (form c) = form c := by
    rw [form_map,show (fun i => σ.toRingHom (c i)) = c from funext hσ]
  have hm (p : Forms E) :
      ev (σ ∘ T.v i) (MvPolynomial.map σ.toRingHom p) = σ (ev (T.v i) p) :=
    (map_eval σ.toRingHom (T.v i) p).symm
  refine ⟨?_,?_,fun j => ?_⟩
  · rw [← show σ.toRingHom (T.u ⬝ᵥ T.v i) = (σ ∘ T.u) ⬝ᵥ (σ ∘ T.v i) from
      map_dot σ.toRingHom _ _,(T.touch i).1,map_zero]
  · have he := hm (form c)
    rw [hF,show ev (T.v i) (form c) = 0 from (T.touch i).2.1,map_zero] at he
    exact he
  have he := hm (pderiv j (form c))
  rw [← pderiv_map,hF,show ev (T.v i) (pderiv j (form c)) = T.a i * T.u j from
    (T.touch i).2.2 j,map_mul] at he
  exact he
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708 IsLocalRing
variable {k L : Type} [Field k] [Field L] {d : ℕ}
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

variable {R : Type} [CommRing R] [Algebra k R] [CharZero k]
abbrev Auto (k : Type) [Field k] (d : ℕ) := Closure k d ≃ₐ[GenericSurfaceField k d] Closure k d

structure Model (f : R →ₐ[k] Closure k d) (c : Monom4 d → R) where
  hd : 4 ≤ d
  hf : Function.Injective f
  hc : f ∘ c = coeffs k d
  T : TritangentPlanes k d → Triple (f ∘ c)
  X : TritangentPlanes k d → V4 R
  V : TritangentPlanes k d → Fin 3 → V4 R
  plane : ∀ P, (T P).plane = P.val
  hX : ∀ P, f ∘ X P = (T P).u
  hV : ∀ P i, f ∘ V P i = (T P).v i
  nX : ∀ P, X P 0 = 1
  nV : ∀ P i, V P i 0 = 1

namespace Model
variable {f : R →ₐ[k] Closure k d} {c : Monom4 d → R} (M : Model f c)

include M in
omit [CharZero k] in
lemma basis : IsTranscendenceBasis k (f ∘ c) := by
  rw [M.hc]
  exact coeff_basis k d

include M in
lemma finite : Finite (TritangentPlanes k d) := by
  have he : genericSurfaceBar k d = form (f ∘ c) := by rw [M.hc];exact form_map _ _
  unfold TritangentPlanes
  rw [he]
  exact finite_planes (by have := M.hd;omega) _ M.basis.1

omit [CharZero k] in
lemma normU (P) : (M.T P).u 0 = 1 := by rw [← M.hX,Function.comp_apply,M.nX,map_one]

omit [CharZero k] in
lemma normV (P i) : (M.T P).v i 0 = 1 := by rw [← M.hV,Function.comp_apply,M.nV,map_one]

omit [CharZero k] in
lemma plane_map (σ : Auto k d) (P : TritangentPlanes k d) :
    σ ∘ (M.T P).u = (M.T (tritangentAction k d σ P)).u := by
  let Q := tritangentAction k d σ P
  have hp : projMap σ (M.T P).plane = (M.T Q).plane := by rw [M.plane,M.plane];rfl
  rw [Triple.plane,projMap,Projectivization.map_mk,Triple.plane] at hp
  exact normalized_eq _ _ _ _ ((congrArg σ (M.normU P)).trans (map_one σ)) (M.normU Q) hp

lemma contact_map (σ : Auto k d) (P : TritangentPlanes k d) (i) :
    ∃ j, σ ∘ (M.T P).v i = (M.T (tritangentAction k d σ P)).v j := by
  have hσ (j) : σ ((f ∘ c) j) = (f ∘ c) j := by
    rw [M.hc]
    exact σ.commutes _
  have h := image_contact σ hσ (M.T P) i
  rw [M.plane_map] at h
  exact no_fourth (by have := M.hd;omega) M.basis.1 _ _
    ((congrArg σ (M.normV P i)).trans (map_one σ)) (M.normV _) _ h
end Model
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial IsLocalRing IsDiscreteValuationRing
variable {I R : Type} [Fintype I] [CommRing R]
def diffAt (x v : I → R) (p : MvPolynomial I R) : R :=
  ∑ i, eval x (pderiv i p) * v i

lemma diff_step (x v : I → R) (p : MvPolynomial I R) (j : I) :
    diffAt x v (p*X j) = eval x p * v j + x j * diffAt x v p := by
  classical
  have hh : ∑ i, eval x p * eval x (pderiv i (X j)) * v i = eval x p * v j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [hi.symm]
    · simp
  simp only [diffAt,pderiv_mul,map_add,map_mul,eval_X,add_mul,
    Finset.sum_add_distrib,hh,Finset.mul_sum,← mul_assoc]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _;ring

lemma first_order (x v : I → R) (t : R) (p : MvPolynomial I R) :
    ∃ w, (eval₂Hom (RingHom.id R) (x + t • v)) p = eval x p + t*diffAt x v p + t^2*w := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp [diffAt]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,?_⟩
    rw [map_add,ha,hb,map_add]
    simp only [diffAt,map_add,add_mul,Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨diffAt x v p * v j + a*x j + t*a*v j,?_⟩
    rw [map_mul,ha,eval₂Hom_X',Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,eval_X,diff_step]
    ring

variable [IsDomain R]
lemma slope_div (x v : I → R) {t : R} (ht : t ≠ 0) (p : MvPolynomial I R)
    (h : (eval₂Hom (RingHom.id R) (x + t • v)) p = eval x p) :
    t ∣ diffAt x v p := by
  obtain ⟨a,ha⟩ := first_order x v t p
  refine ⟨-a,mul_left_cancel₀ ht ?_⟩
  linear_combination h - ha

variable [IsDiscreteValuationRing R]
lemma primitive_vector (x : I → R) (hn : x ≠ 0) :
    ∃ (t : R) (v : I → R), t ≠ 0 ∧ x = t • v ∧ ∃ i, v i = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun a => addVal R (x a)) ⟨i,Finset.mem_univ _⟩
  have h (a) : x j ∣ x a := addVal_le_iff_dvd.mp (hj a (Finset.mem_univ _))
  have h₀ : x j ≠ 0 := by
    intro hz
    have ht := h i
    rw [hz,zero_dvd_iff] at ht
    exact hi ht
  choose v hv using h
  refine ⟨x j,v,h₀,funext hv,j,?_⟩
  exact mul_left_cancel₀ h₀ ((hv j).symm.trans (mul_one _).symm)

lemma dvd_residue {a b : R} (h : ¬ a ∣ b) :
    ∃ t, a = b*t ∧ residue R t = 0 := by
  obtain ⟨t,rfl⟩ := (ValuationRing.dvd_total a b).resolve_left h
  refine ⟨t,rfl,?_⟩
  by_contra hn
  obtain ⟨y,hy⟩ := (residue_ne_zero_iff_isUnit t).mp hn
  apply h
  exact ⟨↑y⁻¹,by rw [← hy,mul_assoc,Units.mul_inv,mul_one]⟩
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial IsLocalRing IsDiscreteValuationRing
variable {I R : Type} [Fintype I] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

def InFibre (P : Set (MvPolynomial I R)) (a : I → ResidueField R) (x : I → R) : Prop :=
  residue R ∘ x = a ∧ ∀ p ∈ P, eval x p = 0

def Axis (P : Set (MvPolynomial I R)) (a : I → ResidueField R) (j : I) : Prop :=
  ∀ v, (∀ p ∈ P, diffAt a v (MvPolynomial.map (residue R) p) = 0) → v j = 0 → v = 0

variable {P : Set (MvPolynomial I R)} {a : I → ResidueField R} {j : I} {x y : I → R}

lemma diff_reduce (hx : residue R ∘ x = a) (v : I → R) (p : MvPolynomial I R) :
    residue R (diffAt x v p) = diffAt a (residue R ∘ v) (MvPolynomial.map (residue R) p) := by
  simp only [diffAt,map_sum,map_mul,map_eval,hx,pderiv_map,Function.comp_apply]

lemma axis_slope (h : Axis P a j) (hx : InFibre P a x) (hy : InFibre P a y) (hne : x ≠ y) :
    ∃ (t : R) (v : I → R), t ≠ 0 ∧ residue R t = 0 ∧ y = x+t • v ∧ v j = 1 := by
  obtain ⟨t,v,ht,he,i,hi⟩ := primitive_vector (y-x) (sub_ne_zero.mpr hne.symm)
  have he' : y = x+t • v := by rw [← he,add_sub_cancel]
  have hr : residue R t = 0 := by
    have hu := congrFun he i
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hi,mul_one] at hu
    rw [← hu,map_sub,sub_eq_zero]
    exact congrFun (hy.1.trans hx.1.symm) i
  have hj : residue R (v j) ≠ 0 := by
    intro hz
    have h₁ : residue R ∘ v = 0 := by
      apply h _ _ hz
      intro p hp
      rw [← diff_reduce hx.1]
      have h₂ := slope_div x v ht p (by rw [← he',hx.2 p hp];exact hy.2 p hp)
      obtain ⟨b,hb⟩ := h₂
      rw [hb,map_mul,hr,zero_mul]
    have h' : residue R (v i) = 0 := congrFun h₁ i
    rw [hi,map_one] at h'
    exact one_ne_zero h'
  obtain ⟨u,hu⟩ := (residue_ne_zero_iff_isUnit _).mp hj
  refine ⟨t*↑u,(↑u⁻¹ : R) • v,mul_ne_zero ht u.ne_zero,by rw [map_mul,hr,zero_mul],?_,?_⟩
  · rw [mul_smul,← mul_smul (↑u : R),Units.mul_inv,one_smul,he']
  · rw [Pi.smul_apply,smul_eq_mul,← hu,Units.inv_mul]

lemma axis_div (h : Axis P a j) (hx : InFibre P a x) (z : I → R) (hz : z j = 0)
    (r : R) (hr : ∀ p ∈ P, r ∣ diffAt x z p) : ∀ i, r ∣ z i := by
  by_cases h₀ : z = 0
  · simp [h₀]
  obtain ⟨t,v,ht,rfl,i,hi⟩ := primitive_vector z h₀
  suffices r ∣ t from fun l => this.trans (dvd_mul_right _ _)
  by_contra hn
  obtain ⟨u,rfl,hu⟩ := dvd_residue hn
  have h₁ : residue R ∘ v = 0 := by
    apply h
    · intro p hp
      obtain ⟨b,hb⟩ := hr p hp
      have he : diffAt x v p = u*b := by
        apply mul_left_cancel₀ ht
        rw [← mul_assoc,← hb]
        simp only [diffAt,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _;ring
      rw [← diff_reduce hx.1,he,map_mul,hu,zero_mul]
    · rw [Pi.smul_apply,smul_eq_mul] at hz
      rw [Function.comp_apply,(mul_eq_zero.mp hz).resolve_left ht,map_zero]
  have h' : residue R (v i) = 0 := congrFun h₁ i
  rw [hi,map_one] at h'
  exact one_ne_zero h'
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial IsLocalRing
variable {I R : Type} [Fintype I] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {P : Set (MvPolynomial I R)} {a : I → ResidueField R} {j : I} {x y z : I → R}

lemma slope_at (h : Axis P a j) (hx : InFibre P a x) (hy : InFibre P a y) (hne : x ≠ y) :
    ∃ v : I → R, y j - x j ≠ 0 ∧ y = x + (y j - x j) • v ∧ v j = 1 ∧
      ∀ p ∈ P, y j - x j ∣ diffAt x v p := by
  obtain ⟨t,v,ht,_,he,hv⟩ := axis_slope h hx hy hne
  have he' : y j - x j = t := by rw [he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,mul_one];ring
  rw [he']
  refine ⟨v,ht,he,hv,fun p hp => slope_div _ _ ht _ ?_⟩
  rw [← he,hx.2 p hp]
  exact hy.2 p hp

def parabola (x v w : I → R) (t : R) (i : I) : Polynomial R :=
  Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i) +
    Polynomial.X * (Polynomial.X - Polynomial.C t) * Polynomial.C (w i)

lemma curve_from_base (h : Axis P a j) (hx : InFibre P a x) (hy : InFibre P a y)
    (hz : InFibre P a z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hd : z j - y j ∣ y j - x j) :
    ∃ (t s : R) (v w : I → R), t ≠ 0 ∧ s ≠ 0 ∧ s ≠ t ∧ residue R t = 0 ∧ residue R s = 0 ∧
      v j = 1 ∧ y = x + t • v ∧ z = x + s • v + (s*(s-t)) • w := by
  obtain ⟨v,ht,h₁,hv,hd₁⟩ := slope_at h hx hy hxy
  obtain ⟨u,hs,h₂,_,hd₂⟩ := slope_at h hx hz hxz
  obtain ⟨_,hr,_,hu,_⟩ := slope_at h hy hz hyz
  have hu' : u j = 1 := by
    have he := congrFun h₂ j
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    apply mul_left_cancel₀ hs
    linear_combination -he
  have h₃ : z j - y j ∣ z j - x j := by
    simpa using dvd_add (dvd_refl (z j-y j)) hd
  have h₄ := axis_div h hx (u-v) (by simp [hv,hu']) (z j-y j) (by
    intro p hp
    have he : diffAt x (u-v) p = diffAt x u p - diffAt x v p := by
      simp [diffAt,mul_sub,Finset.sum_sub_distrib]
    rw [he]
    exact dvd_sub (h₃.trans (hd₂ p hp)) (hd.trans (hd₁ p hp)))
  choose w hw using h₄
  have he : u-v = (z j-y j) • w := funext hw
  have eh : (z j-x j)-(y j-x j) = z j-y j := by ring
  refine ⟨y j-x j,z j-x j,v,w,ht,hs,sub_ne_zero.mp (by rw [eh];exact hr),
    by rw [map_sub,sub_eq_zero];exact congrFun (hy.1.trans hx.1.symm) j,
    by rw [map_sub,sub_eq_zero];exact congrFun (hz.1.trans hx.1.symm) j,hv,h₁,?_⟩
  conv_lhs => rw [h₂,show u = v + (z j-y j) • w by rw [← he,add_sub_cancel]]
  rw [eh,smul_add,mul_smul,add_assoc]

end Tri
end

noncomputable section
namespace Tri
open IsLocalRing Polynomial
variable {I R : Type} [CommRing R]

def substCurve (u : I → Polynomial R) := MvPolynomial.eval₂Hom C u

lemma eval_curve (u : I → Polynomial R) (p : MvPolynomial I R) (t : R) :
    eval t (substCurve u p) = MvPolynomial.eval₂Hom (RingHom.id R) (fun i => eval t (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [substCurve]
  | add p q h g => rw [map_add,eval_add,h,g,map_add]
  | mul_X p j h => rw [map_mul,eval_mul,h,map_mul,MvPolynomial.eval₂Hom_X'];simp [substCurve]

lemma map_curve {K : Type} [CommRing K] (f : R →+* K) (u : I → Polynomial R)
    (p : MvPolynomial I R) :
    (substCurve u p).map f = substCurve (fun i => (u i).map f) (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [substCurve]
  | add p q h g => rw [map_add,Polynomial.map_add,h,g,map_add,map_add]
  | mul_X p j h => rw [map_mul,Polynomial.map_mul,h,map_mul,map_mul,MvPolynomial.map_X];simp [substCurve]

variable [IsDomain R]
lemma cubic_dvd {t s : R} (ht : t ≠ 0) (hs : s ≠ 0) (hne : s ≠ t)
    (p : Polynomial R) (h₀ : eval 0 p = 0) (h₁ : eval t p = 0) (h₂ : eval s p = 0) :
    X * (X - C t) * (X - C s) ∣ p := by
  obtain ⟨p,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot 0 from h₀)
  rw [map_zero,sub_zero] at *
  rw [eval_mul,eval_X] at h₁
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot t from (mul_eq_zero.mp h₁).resolve_left ht)
  rw [eval_mul,eval_X,eval_mul,eval_sub,eval_X,eval_C] at h₂
  obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr (show q.IsRoot s from
    (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hs)).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨r,by ring⟩

variable [Fintype I] [IsDiscreteValuationRing R]
  {P : Set (MvPolynomial I R)} {a : I → ResidueField R} {j : I} {x y z : I → R}

def arc {K : Type} [CommRing K] (a v w : I → K) (i : I) : Polynomial K :=
  C (a i) + X * C (v i) + X^2 * C (w i)

def Thick (P : Set (MvPolynomial I R)) (a : I → ResidueField R) (j : I) : Prop :=
  ∃ v w, v j = 1 ∧ ∀ p ∈ P, X^3 ∣ substCurve (arc a v w) (MvPolynomial.map (residue R) p)

lemma thick_aux (h : Axis P a j) (hx : InFibre P a x) (hy : InFibre P a y)
    (hz : InFibre P a z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hd : z j - y j ∣ y j - x j) : Thick P a j := by
  obtain ⟨t,s,v,w,ht,hs,hne,hr,hr',hv,e₁,e₂⟩ := curve_from_base h hx hy hz hxy hxz hyz hd
  refine ⟨residue R ∘ v,residue R ∘ w,by simp [hv],fun p hp => ?_⟩
  have he (b) : (fun i => eval b (parabola x v w t i)) = x + b • v + (b*(b-t)) • w := by
    ext i;simp [parabola];ring
  obtain ⟨q,hq⟩ := cubic_dvd ht hs hne (substCurve (parabola x v w t) p)
    (by rw [eval_curve,he];simpa using hx.2 p hp)
    (by rw [eval_curve,he];simpa [e₁] using hy.2 p hp)
    (by rw [eval_curve,he,← e₂];exact hz.2 p hp)
  have hrw : arc a (residue R ∘ v) (residue R ∘ w) =
      fun i => (parabola x v w t i).map (residue R) := by
    ext1 i;simp [arc,parabola,hr,← hx.1,pow_two]
  rw [hrw,← map_curve,hq]
  exact ⟨q.map (residue R),by simp [hr,hr',pow_succ]⟩

theorem three_thick (h : Axis P a j) (hx : InFibre P a x) (hy : InFibre P a y)
    (hz : InFibre P a z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Thick P a j := by
  rcases ValuationRing.dvd_total (y j - x j) (z j - x j) with ht|ht
  · exact thick_aux h hz hx hy hxz.symm hyz.symm hxy (by simpa using dvd_neg.mpr ht)
  · exact thick_aux h hy hx hz hxy.symm hyz hxz (by simpa using dvd_neg.mpr ht)
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}
namespace Triple
variable (T : Triple c)

def SingularHessianW (z : L) : Prop :=
  ∃ b : L, Matrix.vecMul (T.v 1 + z • T.v 2) (hess (form c) (T.v 0)) = b • T.u

lemma conormalW (ht : T.Full) {z : L} (hh : T.SingularHessianW z) (D : Derivation k L L)
    (G : Forms L) (hG : form (fun m => D (c m)) = G) (hp : ev (T.v 0) G = 0) :
    (T.v 1 + z • T.v 2) ⬝ᵥ grad G (T.v 0) =
      T.a 0 * (ev (T.v 1) G / T.a 1 + z * (ev (T.v 2) G / T.a 2)) := by
  let du := fun j => D (T.u j)
  let dp := fun j => D (T.v 0 j)
  have h₀ : T.v 0 ⬝ᵥ du = 0 := by
    unfold du
    rw [T.plane_speed ht D,hG,hp,zero_div]
  have h₁ := congrArg D (T.touch 0).1
  rw [dotProduct,map_sum,map_zero] at h₁
  simp only [Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib] at h₁
  change T.u ⬝ᵥ dp + T.v 0 ⬝ᵥ du = 0 at h₁
  rw [h₀,add_zero] at h₁
  have h₂ := derive_grad D c (T.v 0)
  have h₃ : (fun j => D (grad (form c) (T.v 0) j)) =
      T.a 0 • du + D (T.a 0) • T.u := by
    ext j
    rw [grad,(T.touch 0).2.2,Derivation.leibniz,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    simp [du,mul_comm]
  rw [h₃,hG] at h₂
  obtain ⟨b,hb⟩ := hh
  have hz : (T.v 1 + z • T.v 2) ⬝ᵥ T.u = 0 := by
    rw [dotProduct_comm,dotProduct_add,dotProduct_smul,(T.touch 1).1,(T.touch 2).1,smul_zero,zero_add]
  have he := congrArg (fun v => (T.v 1 + z • T.v 2) ⬝ᵥ v) h₂
  change (T.v 1 + z • T.v 2) ⬝ᵥ (T.a 0 • du + D (T.a 0) • T.u) =
    (T.v 1 + z • T.v 2) ⬝ᵥ (grad G (T.v 0) + (hess (form c) (T.v 0)).mulVec dp) at he
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,hz,smul_zero,
    add_zero,Matrix.dotProduct_mulVec,hb,smul_dotProduct,h₁,smul_zero,add_zero,
    add_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at he
  unfold du at he
  rw [T.plane_speed ht D,T.plane_speed ht D,hG] at he
  exact he.symm
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}
namespace Triple
variable (T : Triple c)

lemma test_planeW (ht : T.Full) {z : L} (hh : T.SingularHessianW z) (x : V4 L)
    (h : Allows k c x) (a b : V4 L) (hb : T.v 0 ⬝ᵥ b = 0) :
    ((T.v 0 ⬝ᵥ x)^2 * (T.v 0 ⬝ᵥ a)^(d-3)) * (T.v 1 ⬝ᵥ b + z * (T.v 2 ⬝ᵥ b)) =
      T.a 0 * (((T.v 1 ⬝ᵥ x)^2 * (T.v 1 ⬝ᵥ a)^(d-3) * (T.v 1 ⬝ᵥ b)) / T.a 1 +
        z * (((T.v 2 ⬝ᵥ x)^2 * (T.v 2 ⬝ᵥ a)^(d-3) * (T.v 2 ⬝ᵥ b)) / T.a 2)) := by
  obtain ⟨D,hD⟩ := h a b
  have he := T.conormalW ht hh D _ hD (by simp [ev,lin_val,hb])
  rw [grad_mul,lin_grad] at he
  simpa only [ev,map_mul,map_pow,lin_val,hb,zero_smul,add_zero,dotProduct_smul,
    smul_eq_mul,add_dotProduct,smul_dotProduct,sq] using he

lemma recoverW {z : L} (hn : z ≠ 0) (hd : 4 ≤ d) (ht : T.Full) (hh : T.SingularHessianW z) (x : V4 L)
    (h : Allows k c x) : x = x T.r • T.u := by
  obtain ⟨u,hu⟩ := T.dual ht ![1,0,0]
  obtain ⟨v,hv⟩ := T.dual ht ![0,1,0]
  obtain ⟨w,hw⟩ := T.dual ht ![0,0,1]
  have hx : T.v 0 ⬝ᵥ x = 0 := by
    have he := T.test_planeW ht hh x h u v (hv 0)
    simpa [hu,hv,zero_pow (by omega : d-3 ≠ 0)] using he
  have hy : T.v 1 ⬝ᵥ x = 0 := by
    have he := T.test_planeW ht hh x h v v (hv 0)
    simpa [hv,hx,T.ha ht,div_eq_zero_iff] using he.symm
  have hz : T.v 2 ⬝ᵥ x = 0 := by
    have he := T.test_planeW ht hh x h w w (hw 0)
    simpa [hw,hn,hx,T.ha ht,div_eq_zero_iff] using he.symm
  apply T.annihilator ht
  intro i
  rw [dotProduct_comm]
  fin_cases i <;> assumption
end Triple
end Tri

end
noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing
variable {k E R : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
  [Algebra k R] [Algebra.EssFiniteType k R] {d : ℕ}

theorem common_limitW (hd : 4 ≤ d) (f : R →ₐ[k] E) (hf : Function.Injective f)
    (c : Monom4 d → R) (hc : IsTranscendenceBasis k (f ∘ c))
    (hκ : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue R ∘ c)))
      (ResidueField R)) (S : Triple (residue R ∘ c)) (hs : S.Full) {z : ResidueField R} (hn : z ≠ 0) (hh : S.SingularHessianW z)
    (T W : Triple (f ∘ c)) (hne : T.plane ≠ W.plane)
    (x y : V4 R) (hx : f ∘ x = T.u) (hy : f ∘ y = W.u)
    (he : residue R ∘ x = residue R ∘ y) :
    residue R ∘ x = (residue R (x S.r)) • S.u := by
  have hxy : x ≠ y := by
    intro h
    apply hne
    have hu : T.u = W.u := by rw [← hx,← hy,h]
    exact (Projectivization.mk_eq_mk_iff' E _ _ _ _).mpr ⟨1,by rw [one_smul,hu]⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hxy
  apply S.recoverW (k := k) hn hd hs hh
  intro a b
  choose u hu using fun i => residue_surjective (R := R) (a i)
  choose v hv using fun i => residue_surjective (R := R) (b i)
  let w := testCoeff d x y u v
  obtain ⟨D,hD⟩ := prescribe _ hc.1 (f ∘ w)
  have hw : form (fun i => D ((f ∘ c) i)) =
      lin T.u * lin W.u * lin (f ∘ u) ^ (d-3) * lin (f ∘ v) := by
    rw [show (fun i => D ((f ∘ c) i)) = f ∘ w from funext hD,← hx,← hy]
    exact test_map hd f.toRingHom x y u v
  have hz : D (f (x j-y j)) = 0 := by
    rw [map_sub,show f (x j) = T.u j from congrFun hx j,show f (y j) = W.u j from congrFun hy j]
    exact stationary_pair T W (T.full (by omega) hc.1) (W.full (by omega) hc.1) D _ _ hw j
  obtain ⟨δ,hδ⟩ := descend_variation f hf c hc hκ D (x j-y j) (sub_ne_zero.mpr hj)
    (by rw [map_sub,sub_eq_zero];exact congrFun he j) hz w hD
  refine ⟨δ,?_⟩
  rw [show (fun i => δ ((residue R ∘ c) i)) = residue R ∘ w from funext hδ]
  unfold w
  rw [test_map hd,← he,show residue R ∘ u = a from funext hu,show residue R ∘ v = b from funext hv]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L R : Type} [Field k] [Field L] [CommRing R] [Algebra k L] {d : ℕ}

lemma stationary_equationW {c : Monom4 d → L} (T : Triple c) (D : Derivation k L L)
    (z : L) (hD : ∀ j, D (T.u j) = 0) :
    (T.v 1 + z • T.v 2) ⬝ᵥ (hess (form c) (T.v 0)).mulVec (fun j => D (T.v 0 j)) =
      -((T.v 1 + z • T.v 2) ⬝ᵥ grad (form (fun m => D (c m))) (T.v 0)) := by
  rw [add_dotProduct,smul_dotProduct,add_dotProduct,smul_dotProduct,Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec,
    ← Triple.hrow,← Triple.hrow,T.hrow_variation D hD,T.hrow_variation D hD,neg_add,smul_neg]
end Tri

end
noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708 IsLocalRing
variable {R L : Type} [CommRing R] [IsLocalRing R] [Field L] {d : ℕ}

lemma special_probeW {c : Monom4 d → R} (S : Triple (residue R ∘ c)) (hs : S.Full) (l : R)
    (v : Fin 3 → V4 R) (hv : ∀ i, residue R ∘ v i = S.v i) (hn : ∀ i, v i 0 = 1) :
    ∃ x y b : V4 R, v 1 ⬝ᵥ x = 0 ∧ v 2 ⬝ᵥ y = 0 ∧ v 0 ⬝ᵥ b = 0 ∧
      residue R (v 0 ⬝ᵥ x) = 1 ∧ residue R (v 0 ⬝ᵥ y) = 1 ∧
      residue R ((v 1 + l • v 2) ⬝ᵥ b) = 1 := by
  obtain ⟨a,ha⟩ := S.dual hs ![1,0,0]
  obtain ⟨g,hg⟩ := S.dual hs ![0,1,0]
  obtain ⟨x,hx,h₁⟩ := lift_kill _ (hn 1) a (by rw [hv];exact ha 1)
  obtain ⟨y,hy,h₂⟩ := lift_kill _ (hn 2) a (by rw [hv];exact ha 2)
  obtain ⟨b,hb,h₃⟩ := lift_kill _ (hn 0) g (by rw [hv];exact hg 0)
  exact ⟨x,y,b,hx,hy,hb,by rw [map_dot,hv,h₁];exact ha 0,by rw [map_dot,hv,h₂];exact ha 0,
    by simp [add_dotProduct,smul_dotProduct,map_dot,hv,h₃,hg]⟩

def probeValueW (d : ℕ) (l : R) (v : Fin 3 → V4 R) (x y b : V4 R) :=
  -((v 0 ⬝ᵥ x)*(v 0 ⬝ᵥ y)*(v 0 ⬝ᵥ x)^(d-3)*((v 1+l • v 2) ⬝ᵥ b))

omit [IsLocalRing R] in
lemma probe_eqW (hd : 4 ≤ d) (f : R →+* L) (l : R) (v : Fin 3 → V4 R) (x y b : V4 R)
    (hb : v 0 ⬝ᵥ b = 0) :
    f (probeValueW d l v x y b) = -((f ∘ (v 1+l • v 2)) ⬝ᵥ
    grad (form (f ∘ testCoeff d x y x b)) (f ∘ v 0)) := by
  rw [test_map hd,grad_mul,lin_grad,show ev (f ∘ v 0) (lin (f ∘ b)) = 0 by
    rw [ev,lin_val,← map_dot,hb,map_zero],zero_smul,add_zero,dotProduct_smul,
    smul_eq_mul,probeValueW,map_neg,map_mul,map_mul,map_mul,map_pow,map_dot,map_dot,map_dot]
  simp only [map_mul,map_pow,lin_val]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708 IsLocalRing
variable {k R E : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [Field E] [CharZero E] [Algebra k E] {d : ℕ}

lemma poleW (hd : 4 ≤ d) (f : R →ₐ[k] E) (hf : Function.Injective f) (c : Monom4 d → R)
    (hi : AlgebraicIndependent k (f ∘ c))
    (T : Triple (f ∘ c)) (S : Triple (residue R ∘ c)) (hs : S.Full) {z : ResidueField R} (hh : S.SingularHessianW z)
    (u : V4 R) (hu : f ∘ u = T.u) (hu' : residue R ∘ u = S.u)
    (v : Fin 3 → V4 R) (hv : ∀ i, f ∘ v i = T.v i) (hv' : ∀ i, residue R ∘ v i = S.v i)
    (hn : ∀ i, v i 0 = 1) :
    ∃ (D : Derivation k E E) (j : Fin 4), (∀ i, D (f (c i)) ∈ f.range) ∧
      D (f (v 0 j)) ∉ f.range := by
  obtain ⟨l,hl⟩ := residue_surjective (R := R) z
  obtain ⟨x,y,b,hx,hy,hb,h₁,h₂,h₃⟩ := special_probeW S hs l v hv' hn
  obtain ⟨D,hD⟩ := prescribe _ hi (f ∘ testCoeff d x y x b)
  have hw : form (fun i => D ((f ∘ c) i)) = form (f ∘ testCoeff d x y x b) :=
    congrArg form (funext hD)
  have ht := T.full (by omega) hi
  have he : ∀ j, D (T.u j) = 0 := by
    apply T.stationary ht D
    intro i
    rw [hw]
    change eval₂ (RingHom.id E) (T.v i) (form (f.toRingHom ∘ testCoeff d x y x b)) = 0
    rw [test_map hd f.toRingHom]
    have he (i) : f.toRingHom ∘ v i = T.v i := hv i
    rw [← he]
    simp only [eval₂_id,map_mul,map_pow,lin_val,← map_dot]
    fin_cases i
    · simp [hb]
    · simp [hx]
    · simp [hy]
  have hp : ∃ j, D (f (v 0 j)) ∉ f.range := by
    by_contra! hreg
    choose w h using hreg
    have hw' : f ∘ w = fun j => D (T.v 0 j) := by
      rw [← hv]
      exact funext h
    have hd₀ : u ⬝ᵥ w = 0 := by
      apply hf
      rw [map_zero]
      have h' := map_dot f.toRingHom u w
      change f _ = (f ∘ u) ⬝ᵥ (f ∘ w) at h'
      rw [h',hu,hw']
      exact Triple.fixed_dot D _ _ he (T.touch 0).1
    have hq : bilinear c (v 0) (v 1+l • v 2) w = probeValueW d l v x y b := by
      apply hf
      change f.toRingHom _ = f.toRingHom _
      rw [map_bilinear,probe_eqW hd _ l _ _ _ _ hb]
      have hsum : f.toRingHom ∘ (v 1 + l • v 2) = T.v 1 + f l • T.v 2 := by
        rw [← hv,← hv]
        funext j
        simp [Pi.smul_apply]
      rw [hsum,show f.toRingHom ∘ v 0 = T.v 0 from hv 0,show f.toRingHom ∘ w = _ from hw']
      exact (stationary_equationW T D (f l) he).trans (by rw [hw];rfl)
    have hz := congrArg (residue R) hq
    have hsum : residue R ∘ (v 1 + l • v 2) = S.v 1 + z • S.v 2 := by
        rw [← hv',← hv',← hl]
        funext j
        simp [Pi.smul_apply]
    obtain ⟨a,ha⟩ := hh
    rw [map_bilinear,hsum,hv',Matrix.dotProduct_mulVec,ha,smul_dotProduct,← hu',
      ← map_dot,hd₀,map_zero,smul_zero] at hz
    rw [probeValueW,map_neg,map_mul,map_mul,map_mul,map_pow,h₁,h₂,h₃] at hz
    simp at hz
  obtain ⟨j,hj⟩ := hp
  exact ⟨D,j,fun i => ⟨_,(hD i).symm⟩,hj⟩
end Tri
end

noncomputable section
namespace Tri
open Polynomial
variable {I R : Type} [CommRing R]

lemma arc0 (a v w : I → R) (i : I) : (arc a v w i).coeff 0 = a i := by
  simp [arc]
lemma arc1 (a v w : I → R) (i : I) : (arc a v w i).coeff 1 = v i := by
  simp only [arc,coeff_add,coeff_C,coeff_X_pow_mul',coeff_X_mul];simp
lemma arc2 (a v w : I → R) (i : I) : (arc a v w i).coeff 2 = w i := by
  simp only [arc,coeff_add,coeff_C,coeff_X_pow_mul',coeff_X_mul];simp
lemma arc_deriv (a v w : I → R) (i : I) :
    derivative (arc a v w i) = C (v i) + X * C (2*w i) := by
  simp only [arc,pow_two,map_add,derivative_mul,derivative_C,derivative_X,map_mul,map_ofNat]
  ring

lemma mul1 (p q : Polynomial R) : (p*q).coeff 1 =
    p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.antidiagonal_succ]
lemma mul2 (p q : Polynomial R) : (p*q).coeff 2 =
    p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.antidiagonal_succ,add_assoc]

variable [Fintype I]
lemma curve_deriv (u : I → Polynomial R) (p : MvPolynomial I R) :
    derivative (substCurve u p) =
      ∑ i, substCurve u (MvPolynomial.pderiv i p) * derivative (u i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [substCurve]
  | add p q h g => simp only [map_add,h,g,add_mul,Finset.sum_add_distrib]
  | mul_X p j h =>
    have he : ∑ i, substCurve u (MvPolynomial.pderiv i (MvPolynomial.X j)) *
        derivative (u i) = derivative (u j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi;simp [hi.symm]
      · simp
    simp only [map_mul,derivative_mul,h,MvPolynomial.pderiv_mul,map_add,add_mul,
      Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,he]
    simp only [substCurve,MvPolynomial.eval₂Hom_X']
    rw [Finset.sum_mul]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro i _;ring

omit [Fintype I] in
lemma arc_const (a v w : I → R) (p : MvPolynomial I R) :
    (substCurve (arc a v w) p).coeff 0 = MvPolynomial.eval a p := by
  rw [coeff_zero_eq_eval_zero,eval_curve]
  simp [arc]

lemma arc_diff (a v w : I → R) (p : MvPolynomial I R) :
    (substCurve (arc a v w) p).coeff 1 = diffAt a v p := by
  have he := congrArg (fun q : Polynomial R => q.coeff 0) (curve_deriv (arc a v w) p)
  simpa [coeff_derivative,finsetSum_coeff,coeff_mul,arc_const,arc1,diffAt] using he
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 MvPolynomial
namespace Fold
abbrev Ind := ((Option (Fin 3)) × Fin 4) ⊕ Fin 3
variable {A R : Type} [CommRing R] [CommRing A] {d : ℕ}
def u (x : Ind → A) (j : Fin 4) := x (.inl (none,j))
def v (x : Ind → A) (i : Fin 3) (j : Fin 4) := x (.inl (some i,j))
def m (x : Ind → A) (i : Fin 3) := x (.inr i)
def pack (U : V4 A) (V : Fin 3 → V4 A) (a : Fin 3 → A) : Ind → A
  | .inl (none,j) => U j
  | .inl (some i,j) => V i j
  | .inr i => a i

def data (F : MvPolynomial (Fin 4) R) (f : R →+* A) (x : Ind → A) (ok : A → Prop) : Prop :=
  ok (u x 0 - 1) ∧ ∀ i, ok (v x i 0 - 1) ∧ ok (u x ⬝ᵥ v x i) ∧
    ok (eval₂Hom f (v x i) F) ∧
    ∀ l, ok (eval₂Hom f (v x i) (pderiv l F) - m x i*u x l)

def sys (F : MvPolynomial (Fin 4) R) : Set (MvPolynomial Ind R) :=
  {p | ∀ ok, data F C X ok → ok p}

lemma comp_eval (f : R →+* A) (x : Ind → A) (i : Fin 3) (p : MvPolynomial (Fin 4) R) :
    eval₂Hom f x (eval₂Hom C (v X i) p) = eval₂Hom f (v x i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q h g => rw [map_add,map_add,h,g,map_add]
  | mul_X p j h => rw [map_mul,map_mul,h,map_mul];simp [v]

lemma sys_iff (F : MvPolynomial (Fin 4) R) (f : R →+* A) (x : Ind → A) (ok : A → Prop) :
    (∀ p ∈ sys F, ok (eval₂Hom f x p)) ↔ data F f x ok := by
  have h : data F C X (fun p => ok (eval₂Hom f x p)) ↔ data F f x ok := by
    simp only [data,map_sub,map_one,map_mul,comp_eval]
    simp [u,v,m,dotProduct,map_sum]
  rw [← h]
  refine ⟨fun hp => ⟨hp _ (fun _ H => H.1),fun i => ⟨hp _ (fun _ H => (H.2 i).1),
    hp _ (fun _ H => (H.2 i).2.1),hp _ (fun _ H => (H.2 i).2.2.1),
    fun j => hp _ (fun _ H => (H.2 i).2.2.2 j)⟩⟩,fun H p hp => hp _ H⟩

lemma scalar_curve {L : Type} [Field L] (f : R →+* L) (x : Ind → Polynomial L)
    (p : MvPolynomial Ind R) :
    substCurve x (MvPolynomial.map f p) = eval₂Hom (Polynomial.C.comp f) x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [substCurve]
  | add p q h g => rw [map_add,map_add,h,g,map_add]
  | mul_X p j h => rw [map_mul,map_mul,h,map_mul];simp [substCurve]

lemma curve_data {L : Type} [Field L] (f : R →+* L) (x : Ind → Polynomial L)
    (F : MvPolynomial (Fin 4) R) (ok : Polynomial L → Prop)
    (h : ∀ p ∈ sys F, ok (substCurve x (MvPolynomial.map f p))) :
    data (MvPolynomial.map f F) Polynomial.C x ok := by
  simp only [scalar_curve] at h
  rw [sys_iff] at h
  simp only [data, pderiv_map] at *
  have he (i) (p : MvPolynomial (Fin 4) R) :
      eval₂Hom Polynomial.C (v x i) (MvPolynomial.map f p) =
      eval₂Hom (Polynomial.C.comp f) (v x i) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q h g => rw [map_add,map_add,h,g,map_add]
    | mul_X p j h => rw [map_mul,map_mul,h,map_mul];simp
  simp only [he]
  exact h
end Fold
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 Polynomial
namespace Fold
variable {L : Type} [Field L] {d : ℕ} {c : Monom4 d → L} (S : Triple c)

def point := pack S.u S.v S.a

def test (n : ℕ) (p : Polynomial L) : Prop := p.coeff n = 0

def jet (b w : Ind → L) (n : ℕ) :=
  data (form c) C (arc (point S) b w) (test n)

lemma jet_eq {b w : Ind → L} {n : ℕ} (h : jet S b w n) (i : Fin 3) :
    (arc S.u (u b) (u w) 0 - 1).coeff n = 0 ∧
    (arc (S.v i) (v b i) (v w i) 0 - 1).coeff n = 0 ∧
    (arc S.u (u b) (u w) ⬝ᵥ arc (S.v i) (v b i) (v w i)).coeff n = 0 ∧
    (substCurve (arc (S.v i) (v b i) (v w i)) (form c)).coeff n = 0 ∧
    ∀ j, (substCurve (arc (S.v i) (v b i) (v w i)) (MvPolynomial.pderiv j (form c))).coeff n =
      (arc S.a (m b) (m w) i * arc S.u (u b) (u w) j).coeff n := by
  refine ⟨h.1,(h.2 i).1,(h.2 i).2.1,(h.2 i).2.2.1,fun j => ?_⟩
  exact sub_eq_zero.mp ((coeff_sub _ _ n).symm.trans ((h.2 i).2.2.2 j))

lemma freeze (hs : S.Full) (hu : S.u 0 = 1) (x : V4 L) (hx : x 0 = 0)
    (h : ∀ i, x ⬝ᵥ S.v i = 0) : x = 0 := by
  have he := S.annihilator hs x h
  have hz := congrFun he 0
  rw [hx,Pi.smul_apply,smul_eq_mul,hu,mul_one] at hz
  rw [he,← hz,zero_smul]

lemma tangent (hs : S.Full) {b w : Ind → L} (h : jet S b w 1) (i : Fin 3) :
    S.u ⬝ᵥ v b i = 0 := by
  have he := (jet_eq S h i).2.2.2.1
  rw [arc_diff] at he
  simp only [diffAt,(S.touch i).2.2,mul_assoc,← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (S.ha hs i)

lemma fixed (hs : S.Full) (hu : S.u 0 = 1) {b w : Ind → L} (h : jet S b w 1) :
    u b = 0 := by
  apply freeze S hs hu
  · simpa [arc1,coeff_one] using (jet_eq S h 0).1
  intro i
  have he := (jet_eq S h i).2.2.1
  simp only [dotProduct,finsetSum_coeff,mul1,arc1,arc0,Finset.sum_add_distrib] at he
  exact (zero_add _).symm.trans ((congrArg (· + u b ⬝ᵥ S.v i) (tangent S hs h i).symm).trans he)

lemma kernel (hs : S.Full) (hu : S.u 0 = 1) {b w : Ind → L} (h : jet S b w 1)
    (i : Fin 3) : (hess (form c) (S.v i)).mulVec (v b i) = m b i • S.u := by
  funext j
  have he := (jet_eq S h i).2.2.2.2 j
  rw [arc_diff,mul1,arc1,arc1,arc0,arc0,fixed S hs hu h,Pi.zero_apply,mul_zero,zero_add] at he
  exact he

def Cusp (j : Fin 4) : Prop :=
  ∀ (i : Fin 3) (x : V4 L) (a : L), x 0 = 0 → S.u ⬝ᵥ x = 0 →
    (hess (form c) (S.v i)).mulVec x = a • S.u → x ≠ 0 →
      i = 0 ∧ x j ≠ 0 ∧ ∀ y : V4 L, y 0 = 0 → S.u ⬝ᵥ y = 0 →
        (substCurve (arc (S.v i) x y) (form c)).coeff 3 ≠ 0

lemma axis (hs : S.Full) (hu : S.u 0 = 1) {j : Fin 4} (hc : Cusp S j)
    {b w : Ind → L} (h : jet S b w 1) (hj : v b 0 j = 0) : b = 0 := by
  have hz (i) : v b i = 0 := by
    by_contra hn
    obtain ⟨rfl,he,_⟩ := hc i _ _ (by simpa [arc1,coeff_one] using (jet_eq S h i).2.1)
      (tangent S hs h i) (kernel S hs hu h i) hn
    exact he hj
  funext t
  rcases t with ⟨_|i,l⟩|i
  · exact congrFun (fixed S hs hu h) l
  · exact congrFun (hz i) l
  · have he := kernel S hs hu h i
    rw [hz,Matrix.mulVec_zero] at he
    have hh := congrFun he 0
    rw [Pi.smul_apply,smul_eq_mul,hu,mul_one] at hh
    exact hh.symm
end Fold
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 Polynomial
namespace Fold
variable {L : Type} [Field L] [CharZero L] {d : ℕ} {c : Monom4 d → L} (S : Triple c)

omit [CharZero L] in
lemma jetgrad (hu : S.u 0 = 1) (hs : S.Full) {b w : Ind → L} (h : jet S b w 1)
    (i : Fin 3) (j : Fin 4) :
    (substCurve (arc (S.v i) (v b i) (v w i)) (MvPolynomial.pderiv j (form c))).coeff 1 =
      m b i * S.u j := by
  rw [(jet_eq S h i).2.2.2.2,mul1,arc0,arc0,arc1,arc1,fixed S hs hu h,Pi.zero_apply,mul_zero,zero_add]

lemma tangent₂ (hs : S.Full) (hu : S.u 0 = 1) {b w : Ind → L} (h : jet S b w 1)
    (h' : jet S b w 2) (i : Fin 3) : S.u ⬝ᵥ v w i = 0 := by
  have he := congrArg (fun q : Polynomial L => q.coeff 1)
    (curve_deriv (arc (S.v i) (v b i) (v w i)) (form c))
  have hz := (jet_eq S h' i).2.2.2.1
  simp only [coeff_derivative,show 1+1 = (2:ℕ) from rfl,hz,zero_mul,finsetSum_coeff,mul1,
    arc_const,(S.touch i).2.2,jetgrad S hu hs h,arc_deriv,coeff_add,coeff_C] at he
  simp at he
  have hh : S.a i * 2 * (S.u ⬝ᵥ v w i) + m b i * (S.u ⬝ᵥ v b i) = 0 := by
    rw [he,dotProduct,dotProduct,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _;ring
  rw [tangent S hs h,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (S.ha hs i) (by norm_num))

lemma fixed₂ (hs : S.Full) (hu : S.u 0 = 1) {b w : Ind → L} (h : jet S b w 1)
    (h' : jet S b w 2) : u w = 0 := by
  apply freeze S hs hu
  · simpa [arc2,coeff_one] using (jet_eq S h' 0).1
  intro i
  have he := (jet_eq S h' i).2.2.1
  simp only [dotProduct,finsetSum_coeff,mul2,arc1,arc0,arc2,fixed S hs hu h,
    Pi.zero_apply,zero_mul,add_zero,Finset.sum_add_distrib] at he
  exact (zero_add _).symm.trans ((congrArg (· + u w ⬝ᵥ S.v i) (tangent₂ S hs hu h h' i).symm).trans he)

theorem no_arc (hs : S.Full) (hu : S.u 0 = 1) {j : Fin 4} (hc : Cusp S j)
    {b w : Ind → L} (h : jet S b w 1) (h' : jet S b w 2) (hj : v b 0 j = 1) : False := by
  have hb := hc 0 _ _ (by simpa [arc1,coeff_one] using (jet_eq S h 0).2.1)
    (tangent S hs h 0) (kernel S hs hu h 0) (by intro he;rw [he,Pi.zero_apply] at hj;exact zero_ne_one hj)
  apply hb.2.2 _ (by simpa [arc2,coeff_one] using (jet_eq S h' 0).2.1) (tangent₂ S hs hu h h' 0)
  have he := congrArg (fun q : Polynomial L => q.coeff 2)
    (curve_deriv (arc (S.v 0) (v b 0) (v w 0)) (form c))
  have hg (i) :
      (substCurve (arc (S.v 0) (v b 0) (v w 0)) (MvPolynomial.pderiv i (form c))).coeff 2 =
      m w 0 * S.u i := by
    rw [(jet_eq S h' 0).2.2.2.2,mul2,arc2,arc2,arc1,arc1,arc0,arc0,fixed S hs hu h,fixed₂ S hs hu h h']
    simp
  simp only [coeff_derivative,finsetSum_coeff,mul2,hg,jetgrad S hu hs h,arc_deriv,coeff_add,
    coeff_C,coeff_X_mul] at he
  simp [coeff_X] at he
  refine (mul_eq_zero.mp (he.trans ?_)).resolve_right (by norm_num)
  trans m b 0 * 2 * (S.u ⬝ᵥ v w 0) + m w 0 * (S.u ⬝ᵥ v b 0)
  · rw [dotProduct,dotProduct,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _;ring
  · rw [tangent₂ S hs hu h h',tangent S hs h,mul_zero,mul_zero,zero_add]
end Fold
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing
namespace Fold
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero (ResidueField R)] {d : ℕ} {c : Monom4 d → R} (S : Triple (residue R ∘ c))

omit [CharZero (ResidueField R)] in
lemma get_jet (b w : Ind → ResidueField R) (n : ℕ)
    (h : ∀ p ∈ sys (rawForm c), (substCurve (arc (point S) b w)
      (MvPolynomial.map (residue R) p)).coeff n = 0) : jet S b w n := by
  have he := curve_data (residue R) _ _ (test n) h
  rw [raw_map] at he
  exact he

theorem two (hs : S.Full) (hu : S.u 0 = 1) {j : Fin 4} (hc : Cusp S j)
    {x y z : Ind → R} (hx : InFibre (sys (rawForm c)) (point S) x)
    (hy : InFibre (sys (rawForm c)) (point S) y) (hz : InFibre (sys (rawForm c)) (point S) z)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  by_contra hyz
  have ha : Axis (sys (rawForm c)) (point S) (.inl (some 0,j)) := by
    intro b h hb
    apply axis S hs hu hc (w := 0) _ hb
    exact get_jet S _ _ _ (by intro p hp;rw [arc_diff];exact h p hp)
  obtain ⟨b,w,hb,he⟩ := three_thick ha hx hy hz hxy hxz hyz
  have ht (n) (hn : n < 3) : jet S b w n :=
    get_jet S _ _ _ (fun p hp => Polynomial.X_pow_dvd_iff.mp (he p hp) n hn)
  exact no_arc S hs hu hc (ht 1 (by decide)) (ht 2 (by decide)) hb
end Fold
end Tri
end

noncomputable section
namespace Tri
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
lemma double_at (p : Polynomial R) (a : R) (ha : eval a p = 0)
    (hb : eval a (derivative p) = 0) : (X - C a)^2 ∣ p := by
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from ha)
  have h : eval a q = 0 := by simpa [derivative_mul] using hb
  obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr (show q.IsRoot a from h)
  exact ⟨r,by ring⟩

lemma double_pair (p : Polynomial R) {t : R} (ht : t ≠ 0) (ha : eval 0 p = 0)
    (hb : eval 0 (derivative p) = 0) (hc : eval t p = 0) (hd : eval t (derivative p) = 0) :
    X^2 * (X - C t)^2 ∣ p := by
  obtain ⟨q,rfl⟩ := double_at _ _ ha hb
  rw [map_zero,sub_zero] at *
  have hq : eval t q = 0 := by
    rw [eval_mul,eval_pow,eval_X] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ ht)
  have hq' : eval t (derivative q) = 0 := by
    rw [derivative_mul,eval_add,eval_mul,hq,mul_zero,zero_add,eval_mul,eval_pow,eval_X] at hd
    exact (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ ht)
  exact mul_dvd_mul_left _ (double_at q t hq hq')

variable [IsLocalRing R]
lemma chord_four {t : R} (ht : t ≠ 0) (hr : residue R t = 0) (p : Polynomial R)
    (ha : eval 0 p = 0) (hb : eval 0 (derivative p) = 0)
    (hc : eval t p = 0) (hd : eval t (derivative p) = 0) :
    (p.map (residue R)).coeff 3 = 0 := by
  obtain ⟨q,hq⟩ := double_pair p ht ha hb hc hd
  refine (X_pow_dvd_iff (n := 4)).mp ?_ 3 (by decide)
  exact ⟨q.map (residue R),by rw [hq];simp [hr,← pow_add]⟩

lemma chord_two {t : R} (ht : t ≠ 0) (hr : residue R t = 0) (p : Polynomial R)
    (ha : eval 0 p = 0) (hc : eval t p = 0) : (p.map (residue R)).coeff 1 = 0 := by
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot 0 from ha)
  rw [map_zero,sub_zero] at *
  rw [eval_mul,eval_X] at hc
  obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr (show q.IsRoot t from (mul_eq_zero.mp hc).resolve_left ht)
  refine (X_pow_dvd_iff (n := 2)).mp ?_ 1 (by decide)
  exact ⟨r.map (residue R),by simp [hr,pow_two,mul_assoc]⟩

omit [IsDomain R] [IsLocalRing R] in
lemma eval_line (p b : V4 R) (F : MvPolynomial (Fin 4) R) (t : R) :
    eval t (substCurve (arc p b 0) F) =
      MvPolynomial.eval₂Hom (RingHom.id R) (p + t • b) F := by
  rw [eval_curve]
  have he : (fun i => eval t (arc p b 0 i)) = p + t • b := by
    ext i;simp [arc];ring
  rw [he]

omit [IsDomain R] [IsLocalRing R] in
lemma eval_line_deriv (p b : V4 R) (F : MvPolynomial (Fin 4) R) (t : R) :
    eval t (derivative (substCurve (arc p b 0) F)) =
      diffAt (p+t • b) b F := by
  rw [curve_deriv,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_line,arc_deriv]
  simp
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708 IsLocalRing
variable {R : Type} [CommRing R] {d : ℕ}

def Meets (F : MvPolynomial (Fin 4) R) (u p : V4 R) (a : R) : Prop :=
  u ⬝ᵥ p = 0 ∧ eval p F = 0 ∧ ∀ i, eval p (pderiv i F) = a * u i

lemma Meets.diff {F : MvPolynomial (Fin 4) R} {u p : V4 R} {a : R}
    (h : Meets F u p a) (b : V4 R) (hb : u ⬝ᵥ b = 0) : diffAt p b F = 0 := by
  simp only [diffAt,h.2.2,mul_assoc,← Finset.mul_sum]
  exact (congrArg (a * ·) hb).trans (mul_zero _)

lemma Meets.cut {F : MvPolynomial (Fin 4) R} {u p : V4 R} {a : R}
    (h : Meets F u p a) (hu : u 0 = 1) (j : Fin 4) :
    eval p (pderiv j F - C (u j) * pderiv 0 F) = 0 := by
  rw [map_sub,map_mul,eval_C,h.2.2,h.2.2,hu];ring

variable [IsDomain R] [IsDiscreteValuationRing R]

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma line_map {K : Type} [CommRing K] (f : R →+* K) (p b : V4 R) (F : MvPolynomial (Fin 4) R) :
    (substCurve (arc p b 0) F).map f = substCurve (arc (f ∘ p) (f ∘ b) 0) (MvPolynomial.map f F) := by
  rw [map_curve]
  have he : (fun i => (arc p b 0 i).map f) = arc (f ∘ p) (f ∘ b) 0 := by ext1 i;simp [arc]
  rw [he]

theorem no_collision {c : Monom4 d → R} (S : Triple (residue R ∘ c))
    {j : Fin 4} (hc : Fold.Cusp S j) {u p q : V4 R} {a a' : R} (hu : u 0 = 1)
    (hp : p 0 = 1) (hq : q 0 = 1) (he : p ≠ q) (h : Meets (rawForm c) u p a)
    (h' : Meets (rawForm c) u q a') (hh : residue R ∘ u = S.u)
    (i : Fin 3) (hr : residue R ∘ p = S.v i) (hr' : residue R ∘ q = S.v i) : False := by
  obtain ⟨t,b,ht,hb,k,hk⟩ := primitive_vector (q-p) (sub_ne_zero.mpr he.symm)
  have hv : p + t • b = q := by rw [← hb,add_sub_cancel]
  have hrt : residue R t = 0 := by
    have he := congrFun hb k
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hk,mul_one] at he
    rw [← he,map_sub,sub_eq_zero]
    exact congrFun (hr'.trans hr.symm) k
  have h₀ : b 0 = 0 := by
    have he := congrFun hb 0
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hq,hp,sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ht
  have h₁ : u ⬝ᵥ b = 0 := by
    have he := congrArg (u ⬝ᵥ ·) hb
    rw [dotProduct_sub,dotProduct_smul,h.1,h'.1,sub_self,smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ht
  have hk' : residue R ∘ b ≠ 0 := by
    intro he
    have hh : residue R (b k) = 0 := congrFun he k
    rw [hk,map_one] at hh;exact one_ne_zero hh
  have h₂ (l) : diffAt (S.v i) (residue R ∘ b) (pderiv l (form (residue R ∘ c))) =
      S.u l * diffAt (S.v i) (residue R ∘ b) (pderiv 0 (form (residue R ∘ c))) := by
    let G := pderiv l (rawForm c) - C (u l)*pderiv 0 (rawForm c)
    have hG := chord_two ht hrt (substCurve (arc p b 0) G)
      (by rw [eval_line,zero_smul,add_zero];exact h.cut hu l)
      (by rw [eval_line,hv];exact h'.cut hu l)
    unfold G at hG
    rw [line_map,hr,map_sub,map_mul,map_C,← pderiv_map,← pderiv_map,raw_map,map_sub,map_mul,
      show residue R (u l) = S.u l from congrFun hh l] at hG
    simpa only [Polynomial.coeff_sub,sub_eq_zero,substCurve,eval₂Hom_C,Polynomial.coeff_C_mul,
      show ∀ x y z : V4 (ResidueField R), ∀ p, (eval₂Hom Polynomial.C (arc x y z) p).coeff 1 =
        diffAt x y p from arc_diff] using hG
  have hg : (hess (form (residue R ∘ c)) (S.v i)).mulVec (residue R ∘ b) =
      diffAt (S.v i) (residue R ∘ b) (pderiv 0 (form (residue R ∘ c))) • S.u := by
    funext l
    exact (h₂ l).trans (mul_comm _ _)
  have hm := (hc i _ _ (by simp [h₀]) (by rw [← hh,← map_dot,h₁,map_zero]) hg hk').2.2
    0 rfl (dotProduct_zero _)
  have he := chord_four ht hrt (substCurve (arc p b 0) (rawForm c))
    (by rw [eval_line,zero_smul,add_zero];exact h.2.1)
    (by rw [eval_line_deriv,zero_smul,add_zero];exact h.diff b h₁)
    (by rw [eval_line,hv];exact h'.2.1)
    (by rw [eval_line_deriv,hv];exact h'.diff b h₁)
  rw [line_map,hr,raw_map] at he
  exact hm he
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708 IsLocalRing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {d : ℕ}
    {f : R →ₐ[k] Closure k d} {c : Monom4 d → R}
namespace Model
variable (M : Model f c) (P : TritangentPlanes k d)
def amt (i : Fin 3) : R :=
  let w := M.V P i
  eval w (pderiv 0 (rawForm c))

lemma meets (i : Fin 3) : Meets (rawForm c) (M.X P) (M.V P i) (M.amt P i) := by
  have h := (M.T P).touch i
  have hx : f.toRingHom ∘ M.X P = (M.T P).u := M.hX P
  have hv : f.toRingHom ∘ M.V P i = (M.T P).v i := M.hV P i
  refine ⟨M.hf ?_,M.hf ?_,fun j => M.hf ?_⟩
  · change f.toRingHom _ = f.toRingHom _
    rw [map_dot,hx,hv,h.1,map_zero]
  · change f.toRingHom _ = f.toRingHom _
    rw [map_eval,hv,raw_map,map_zero]
    exact h.2.1
  · change f.toRingHom _ = f.toRingHom _
    let w := (M.T P).v i
    have he (j) : eval w (pderiv j (form (f.toRingHom ∘ c))) =
        (M.T P).a i * (M.T P).u j := h.2.2 j
    unfold w at he
    unfold amt
    dsimp only
    rw [map_eval,hv,← pderiv_map,raw_map,he,map_mul,map_eval,hv,← pderiv_map,raw_map,
      he,M.normU,mul_one,show f.toRingHom (M.X P j) = (M.T P).u j from congrFun hx j]

variable [IsDomain R] [IsDiscreteValuationRing R]

lemma special (i : Fin 3) : Contact (residue R ∘ c) (residue R ∘ M.X P)
    (residue R ∘ M.V P i) (residue R (M.amt P i)) := by
  have h := M.meets P i
  refine ⟨by rw [← map_dot,h.1,map_zero],?_,fun j => ?_⟩
  · rw [← raw_map,← map_eval,h.2.1,map_zero]
  · rw [← raw_map,pderiv_map,← map_eval,h.2.2,map_mul];rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma distinct {i j} (h : i ≠ j) : M.V P i ≠ M.V P j := by
  intro he
  apply (M.T P).sep i j h 1
  rw [one_smul,← M.hV,← M.hV,he]

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma planes {P Q} (h : P ≠ Q) : M.X P ≠ M.X Q := by
  intro he
  apply h
  apply Subtype.ext
  rw [← M.plane,← M.plane,Triple.plane,Triple.plane]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  exact ⟨1,by rw [one_smul,← M.hX,← M.hX,he]⟩

variable (S : Triple (residue R ∘ c))
def Exhausts : Prop := ∀ p a, p 0 = 1 → Contact (residue R ∘ c) S.u p a → ∃ i, p = S.v i

lemma ordering {j : Fin 4} (hc : Fold.Cusp S j) (he : Exhausts S)
    (hU : residue R ∘ M.X P = S.u) :
    ∃ r : Fin 3 → Fin 3, ∀ i, residue R ∘ M.V P (r i) = S.v i := by
  choose g hg using fun l => he _ _ (show (residue R ∘ M.V P l) 0 = 1 by
    rw [Function.comp_apply,M.nV,map_one]) (hU ▸ M.special P l)
  have hi : Function.Injective g := by
    intro l n hn
    by_contra h
    exact no_collision S hc (M.nX P) (M.nV P l) (M.nV P n) (M.distinct P h)
      (M.meets P l) (M.meets P n) hU _ (hg l) (by rw [hg,hn])
  choose r hr using Finite.surjective_of_injective hi
  exact ⟨r,fun i => (hg _).trans (congrArg S.v (hr i))⟩
end Model
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing Fold
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {d : ℕ}
    [IsDomain R] [IsDiscreteValuationRing R] {f : R →ₐ[k] Closure k d} {c : Monom4 d → R}
namespace Model
variable (M : Model f c) (P : TritangentPlanes k d) (S : Triple (residue R ∘ c))

lemma lift_ordered {j : Fin 4} (hc : Cusp S j) (he : Exhausts S)
    (hU : residue R ∘ M.X P = S.u) :
    ∃ x, InFibre (sys (rawForm c)) (point S) x ∧ u x = M.X P := by
  obtain ⟨r,hr⟩ := M.ordering P S hc he hU
  let x := pack (M.X P) (fun i => M.V P (r i)) (fun i => M.amt P (r i))
  have hu : S.u 0 = 1 := by rw [← hU,Function.comp_apply,M.nX,map_one]
  have hm (i) : residue R (M.amt P (r i)) = S.a i := by
    have h := M.special P (r i)
    rw [hr,hU] at h
    have hh := h.2.2 0
    rw [(S.touch i).2.2,hu,mul_one,mul_one] at hh
    exact hh.symm
  refine ⟨x,⟨?_,?_⟩,rfl⟩
  · funext t
    rcases t with ⟨_|i,l⟩|i
    · exact congrFun hU l
    · exact congrFun (hr i) l
    · exact hm i
  apply (sys_iff (rawForm c) (RingHom.id R) x (· = 0)).mpr
  refine ⟨sub_eq_zero.mpr (M.nX P),fun i => ⟨sub_eq_zero.mpr (M.nV P (r i)),(M.meets P (r i)).1,
    (M.meets P (r i)).2.1,fun l => sub_eq_zero.mpr ((M.meets P (r i)).2.2 l)⟩⟩

end Model
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 MvPolynomial
variable {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L] {d : ℕ}
    {c : Monom4 d → L} (a : Monom4 d)

lemma span_missing
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => c i))
    (H : Forms L) (hh : H.IsHomogeneous d)
    (hn : ∀ D : Derivation k L L, form (fun i => D (c i)) ≠ H)
    (G : Forms L) (hg : G.IsHomogeneous d) :
    ∃ (D : Derivation k L L) (t : L), form (fun i => D (c i)) = G + C t * H := by
  obtain ⟨E,hE⟩ := prescribe _ hi (fun i => coeff (monom4Exp i.val) H)
  obtain ⟨D,hD⟩ := prescribe _ hi (fun i => coeff (monom4Exp i.val) G)
  have he : E (c a) ≠ coeff (monom4Exp a) H := by
    intro he
    apply hn E
    have h : (fun i => E (c i)) = fun i => coeff (monom4Exp i) H := by
      funext i
      by_cases hi : i = a
      · subst i;exact he
      · exact hE ⟨i,hi⟩
    rw [h,form_eq H hh]
  let t := (coeff (monom4Exp a) G - D (c a)) / (E (c a) - coeff (monom4Exp a) H)
  have h : (fun i => (D + t • E) (c i)) = fun i => coeff (monom4Exp i) (G + C t * H) := by
    funext i
    rw [coeff_add,coeff_C_mul]
    change D (c i) + t * E (c i) = _
    by_cases h : i = a
    · subst i
      have ht : t * (E (c a) - coeff (monom4Exp a) H) = coeff (monom4Exp a) G - D (c a) :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr he)
      linear_combination ht
    · exact congrArg₂ (· + ·) (hD ⟨i,h⟩) (congrArg (t * ·) (hE ⟨i,h⟩))
  refine ⟨D + t • E,t,?_⟩
  have ht : (C t * H).IsHomogeneous d := by simpa using (isHomogeneous_C _ t).mul hh
  rw [h,form_eq _ (hg.add ht)]

namespace Triple
variable (S : Triple c)
lemma cusp_span (hd : 4 ≤ d) (hs : S.Full) {z : L} (hh : S.SingularHessianW z)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => c i))
    (G : Forms L) (hg : G.IsHomogeneous d)
    (h : ∀ i, ev (S.v i) G = 0) (h₀ : grad G (S.v 0) = 0) :
    ∃ D : Derivation k L L, form (fun i => D (c i)) = G := by
  obtain ⟨x,hx⟩ := S.dual hs ![1,0,0]
  obtain ⟨y,hy⟩ := S.dual hs ![0,1,0]
  let H := lin x ^ (d-1) * lin y
  have hH : H.IsHomogeneous d := by
    have ht := ((lin_hom x).pow (d-1)).mul (lin_hom y)
    rwa [show 1*(d-1)+1=d by omega] at ht
  have hv (i) : ev (S.v i) H = 0 := by
    fin_cases i <;> simp [H,ev,lin_val,hx,hy,zero_pow (by omega : d-1 ≠ 0)]
  have hG : grad H (S.v 0) = y := by
    unfold H
    rw [grad_mul,lin_grad]
    simp [lin_val,hx,hy]
  have hn (D : Derivation k L L) (he : form (fun i => D (c i)) = H) : False := by
    have ht := S.conormalW hs hh D _ he (hv 0)
    rw [hG,add_dotProduct,smul_dotProduct,hy,hy,hv,hv] at ht
    simp at ht
  obtain ⟨D,t,hD⟩ := span_missing a hi H hH hn G hg
  have hv' (i) : ev (S.v i) (G + C t * H) = 0 := by rw [map_add,h,map_mul,hv,mul_zero,add_zero]
  have ht := S.conormalW hs hh D _ hD (hv' 0)
  have hg' : grad (G + C t * H) (S.v 0) = grad G (S.v 0) + t • grad H (S.v 0) := by
    ext j;simp [grad]
  rw [hg',h₀,zero_add,hG,dotProduct_smul,add_dotProduct,smul_dotProduct,hy,hy,hv',hv'] at ht
  have hz : t = 0 := by simpa using ht
  exact ⟨D,by rw [hD,hz,map_zero,zero_mul,add_zero]⟩
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero E]
  {d : ℕ} {c : Monom4 d → E}

lemma no_fourth_special (hd : 4 ≤ d) (a₀ : Monom4 d)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a₀} => c i)) (T : Triple c)
    (hT : T.Full) {z : E} (hh : T.SingularHessianW z)
    (p : V4 E) (hp : p 0 = 1) (hv : ∀ i, T.v i 0 = 1)
    (a : E) (ht : Contact c T.u p a) : ∃ i, p = T.v i := by
  by_contra! h
  have hs (i) (t : E) : t • T.v i ≠ p := by
    intro he
    have hh := congrFun he 0
    rw [Pi.smul_apply,smul_eq_mul,hv,hp,mul_one] at hh
    rw [hh,one_smul] at he
    exact h i he.symm
  have hn : p ≠ 0 := by intro he;rw [he,Pi.zero_apply] at hp;exact zero_ne_one hp
  obtain ⟨g,hg,hgp,hgi⟩ := T.quad_cut hT p hn ht.1 hs
  let q := g*g*X 0^(d-4)
  have hq : q.IsHomogeneous d := by
    have hh := (hg.mul hg).mul ((isHomogeneous_X E 0).pow (d-4))
    rwa [show 2+2+1*(d-4) = d by omega] at hh
  have hv' (i) : ev (T.v i) q = 0 := by
    unfold q
    rw [map_mul,map_mul,hgi,zero_mul,zero_mul]
  have hg' : grad q (T.v 0) = 0 := by
    unfold q
    rw [grad_mul,grad_mul,map_mul,show ev (T.v 0) g = 0 from hgi 0]
    simp
  obtain ⟨D,he⟩ := T.cusp_span a₀ hd hT hh hi q hq hv' hg'
  have hu := T.stationary hT D (fun i => by rw [he];exact hv' i)
  have hf := contact_variation D c _ _ _ ht
  rw [show (fun i => D (T.u i)) = 0 from funext hu,dotProduct_zero,he] at hf
  simp [q,hp] at hf
  exact hgp hf

end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 MvPolynomial IsLocalRing
variable {R L : Type} [CommRing R] [Field L] {d : ℕ} {c : Monom4 d → R}

def raw_triple (f : R →+* L) (x : V4 R) (v : Fin 3 → V4 R) (m : Fin 3 → R)
    (hx : x 0 = 1) (hv : ∀ i, v i 0 = 1)
    (hs : Function.Injective (fun i => f ∘ v i))
    (h : ∀ i, Meets (rawForm c) x (v i) (m i)) : Triple (f ∘ c) where
  u := f ∘ x
  v := fun i => f ∘ v i
  a := f ∘ m
  r := 0
  hr := by rw [Function.comp_apply,hx,map_one]
  hv i := by
    intro he
    have h₀ : f (v i 0) = 0 := congrFun he 0
    rw [hv,map_one] at h₀
    exact one_ne_zero h₀
  sep := by
    intro i j hij b he
    have hb := congrFun he 0
    simp [hv] at hb
    rw [hb,one_smul] at he
    exact hij (hs he.symm)
  touch i := by
    refine ⟨by rw [← map_dot,(h i).1,map_zero],?_,fun j => ?_⟩
    · rw [← raw_map,← map_eval,(h i).2.1,map_zero]
    · rw [← raw_map,pderiv_map,← map_eval,(h i).2.2,map_mul];rfl

lemma lift_inj (f : R →+* L) (hf : Function.Injective f) (v : Fin 3 → V4 R)
    (hs : Function.Injective v) : Function.Injective (fun i => f ∘ v i) := by
  intro i j he
  exact hs (funext fun l => hf (congrFun he l))
end Tri
end
noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing
namespace Model
variable {k R : Type} [Field k] [CharZero k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra k R] [Algebra.EssFiniteType k R] [CharZero (ResidueField R)] {d : ℕ}
    {f : R →ₐ[k] Closure k d} {c : Monom4 d → R} (M : Model f c) (P : TritangentPlanes k d)
    (S : Triple (residue R ∘ c))

theorem geometry {z : ResidueField R} (hn : z ≠ 0) (a : Monom4 d)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => residue R (c i)))
    (hκ : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue R ∘ c)))
      (ResidueField R)) (hs : S.Full) (hh : S.SingularHessianW z)
    (hU : residue R ∘ M.X P = S.u) (hV : ∀ i, residue R ∘ M.V P i = S.v i)
    {j : Fin 4} (hc : Fold.Cusp S j) :
    (∃ (D : Derivation k (Closure k d) (Closure k d)) (j : Fin 4),
      (∀ i, D (f (c i)) ∈ f.range) ∧ D (f (M.V P 0 j)) ∉ f.range) ∧
    (∀ Q W, Q ≠ W → residue R ∘ M.X Q = residue R ∘ M.X W → residue R ∘ M.X Q = S.u) ∧
    ∀ Q W, Q ≠ P → W ≠ P → residue R ∘ M.X Q = S.u → residue R ∘ M.X W = S.u → Q = W := by
  have hu : S.u 0 = 1 := by rw [← hU,Function.comp_apply,M.nX,map_one]
  refine ⟨poleW M.hd f M.hf c M.basis.1 (M.T P) S hs hh
    _ (M.hX P) hU _ (M.hV P) hV (M.nV P),?_,?_⟩
  · intro Q W h hr
    have hne : (M.T Q).plane ≠ (M.T W).plane := by
      rw [M.plane,M.plane]
      exact fun he => h (Subtype.ext he)
    have he := common_limitW M.hd f M.hf c M.basis hκ S hs hn hh _ _ hne
      _ _ (M.hX Q) (M.hX W) hr
    have hv := congrFun he 0
    rw [Function.comp_apply,M.nX,map_one,Pi.smul_apply,smul_eq_mul,hu,mul_one] at hv
    rw [he,← hv,one_smul]
  · intro Q W hQ hW h₁ h₂
    have hnv (i) : S.v i 0 = 1 := by rw [← hV,Function.comp_apply,M.nV,map_one]
    have he : Exhausts S := by
      intro p l hp h
      exact no_fourth_special (c := residue R ∘ c) (k := k) M.hd a hi S hs hh p hp hnv l h
    obtain ⟨x,hx,ex⟩ := M.lift_ordered P S hc he hU
    obtain ⟨y,hy,ey⟩ := M.lift_ordered Q S hc he h₁
    obtain ⟨w,hw,ew⟩ := M.lift_ordered W S hc he h₂
    have h := Fold.two S hs hu hc hx hy hw
      (fun e => M.planes hQ (by rw [← ex,← ey,e])) (fun e => M.planes hW (by rw [← ex,← ew,e]))
    by_contra hne
    exact M.planes hne (by rw [← ey,← ew,h])
end Model
end Tri
end
open Tri OMA.S_mo_330708 IsLocalRing

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_330708_R1_H4_R1.H2 := by
  intro k _ _ d hd
  dsimp only
  intro R _ _ _ _ _ _ f c a P U V m h
  obtain ⟨hf,hc,hi,hκ,hu,hv,hp,hinj,ht,hsep,hfull,⟨z,s,hz,hs⟩,j,hj⟩ := h
  have hm (Q i) : Meets (rawForm c) (U Q) (V Q i) (m Q i) := ht Q i
  let T : TritangentPlanes k d → Triple (f ∘ c) := fun Q =>
    raw_triple (c := c) f.toRingHom (U Q) (V Q) (m Q) (hu Q) (hv Q)
      (lift_inj f.toRingHom hf _ (hinj Q)) (hm Q)
  have hplane (Q) : (T Q).plane = Q.val := by
    obtain ⟨b,hb⟩ := hp Q
    exact hb
  let M : Model f c := ⟨hd,hf,hc,T,U,V,hplane,fun _ => rfl,fun _ _ => rfl,hu,hv⟩
  let S := raw_triple (c := c) (residue R) (U P) (V P) (m P) (hu P) (hv P) hsep (hm P)
  have hG : MvPolynomial.map (residue R) (rawForm c) = form (residue R ∘ c) := raw_map _ _
  have hs' : S.SingularHessianW z := by
    refine ⟨s,?_⟩
    rw [← hG]
    exact hs
  have hfold : Fold.Cusp S j := by
    unfold Fold.Cusp
    rw [← hG]
    exact hj
  refine ⟨M.finite,fun σ Q => M.plane_map σ Q,fun σ => M.contact_map σ P 0,?_⟩
  exact M.geometry P S hz a hi hκ hfull hs' rfl (fun _ => rfl) hfold
