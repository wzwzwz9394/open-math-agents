import OMAReductions.R_mo_330708_R1

/-!
# Double transitivity on the tritangent planes of a generic surface

Credit: @PythonProgrammer77. Parent reduction by @SirMacke.
The basis-extension lemma is by @UlteriorAI, with source below.
The initial variation lemmas are from my proof of H1 in PR 382727.

In a hypothetical cross incidence, the velocity of the marked point
would be confined to the intersection line when both planes are fixed
to first order. Two independent first variations of the gradient yield
a contradiction. Thus each triple avoids the opposite plane. Inserting
the opposite plane as a linear factor gives independent interpolation
of all eighteen tangential first jet components, even in degree four.

Exchange eighteen coefficients for the eighteen normalized point
coordinates. A derivation test proves that this is a transcendence
basis. Matching the two point configurations first, then matching
them with the same free coordinates fixed, gives an automorphism
fixing the generic form. Its action moves the two planes as required.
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

lemma cut (h : T.Full) (i : Fin 3) :
    ∃ f : Forms L, f.IsHomogeneous 1 ∧ ev (T.v i) f = 1 ∧
      ∀ j, j ≠ i → ev (T.v j) f = 0 := by
  obtain ⟨x,hx⟩ := T.dual h (fun j => if j = i then 1 else 0)
  exact ⟨lin x,lin_hom _,by simp [ev,lin_val,hx],fun j hj => by simp [ev,lin_val,hx,hj]⟩

lemma perturb (hd : 4 ≤ d) (h : T.Full) (i : Fin 3)
    (q : Forms L) (hq : q.IsHomogeneous 2) (hn : ev (T.v i) q ≠ 0)
    (t : Fin 3 → L) (ht : t i = 0) :
    ∃ w : Monom4 d → L, (∀ j, ev (T.v j) (form w) = 0) ∧
      (∀ p, eval p q = 0 → eval p (form w) = 0) ∧
      ∀ j, T.v j ⬝ᵥ grad (form w) (T.v i) = t j := by
  obtain ⟨x,hx⟩ := T.dual h t
  obtain ⟨f,hf,hfi,hfj⟩ := T.cut h i
  let a := (ev (T.v i) q)⁻¹
  let g := C a * q * f^(d-3) * lin x
  have hg : g.IsHomogeneous d := by
    have hh := (((isHomogeneous_C _ a).mul hq).mul (hf.pow (d-3))).mul (lin_hom x)
    rwa [show 0+2+1*(d-3)+1 = d by omega] at hh
  refine ⟨fun m => coeff (monom4Exp m) g,?_⟩
  rw [form_eq _ hg]
  have hxi : ev (T.v i) (lin x) = 0 := (lin_val _ _).trans ((hx i).trans ht)
  refine ⟨fun j => ?_,fun p hp => by simp [g,hp],fun j => ?_⟩
  · by_cases hj : j = i
    · subst j;rw [show g = _ from rfl,map_mul,hxi,mul_zero]
    · simp only [g,map_mul,map_pow,hfj j hj,zero_pow (by omega : d-3 ≠ 0),mul_zero,zero_mul]
  · have h₁ : ev (T.v i) (C a * q * f^(d-3)) = 1 := by
      rw [map_mul,map_mul,map_pow,hfi,one_pow,mul_one]
      rw [show ev (T.v i) (C a) = a from eval_C a]
      exact inv_mul_cancel₀ hn
    have h₂ : grad g (T.v i) = x := by
      unfold g
      rw [grad_mul,lin_grad]
      change ev (T.v i) _ • x + ev (T.v i) (lin x) • _ = x
      rw [h₁,hxi,one_smul,zero_smul,add_zero]
    rw [h₂,hx]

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
variable {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero L] {d : ℕ} {c : Monom4 d → L}

namespace Triple
variable (T : Triple c)

lemma fixed_cut (hd : 4 ≤ d) (hi : AlgebraicIndependent k c) (i : Fin 3)
    (q : Forms L) (hq : q.IsHomogeneous 2) (hn : ev (T.v i) q ≠ 0)
    (b : V4 L) (hb : b ⬝ᵥ T.v i = 0)
    (hfixed : ∀ D : Derivation k L L, (∀ p, eval p q = 0 →
      eval p (form (fun m => D (c m))) = 0) → ∀ j, D (b j) = 0) :
    b = b T.r • T.u := by
  by_contra hne
  have hT := T.full (by omega) hi
  let j := i+1
  let l := i+2
  have hj : i ≠ j := by unfold j;fin_cases i <;> decide
  have hl : i ≠ l := by unfold l;fin_cases i <;> decide
  have hlj : l ≠ j := by unfold l j;fin_cases i <;> decide
  apply T.hv i
  refine four_rows T.u b (T.hrow i j) (T.hrow i l) (T.v i)
    (independent_pair _ _ _ T.hr hne) ?_ (T.touch i).1 hb (T.hrow_radial i j) (T.hrow_radial i l)
  intro a t
  let f := fun r : Fin 3 => if r = j then -a else if r = l then -t else 0
  obtain ⟨w,hw₁,hw₂,hw₃⟩ := T.perturb hd hT i q hq hn f (by simp [f,hj,hl])
  obtain ⟨D,hD⟩ := prescribe c hi w
  have he : (fun m => D (c m)) = w := funext hD
  have hu := T.stationary hT D (by rw [he];exact hw₁)
  have hb' := hfixed D (by rw [he];exact hw₂)
  refine ⟨fun m => D (T.v i m),fixed_dot D _ _ hu (T.touch i).1,
    fixed_dot D _ _ hb' hb,?_,?_⟩
  · rw [T.hrow_variation D hu,he,hw₃];simp [f]
  · rw [T.hrow_variation D hu,he,hw₃];simp [f,hlj]

lemma no_cross (hd : 4 ≤ d) (hi : AlgebraicIndependent k c) (W : Triple c)
    (hne : T.plane ≠ W.plane) (i) : W.u ⬝ᵥ T.v i ≠ 0 := by
  intro hc
  have hT := T.full (by omega) hi
  have hW := W.full (by omega) hi
  obtain ⟨q,hq,hn,hs⟩ := W.quad_cut hW (T.v i) (T.hv i) hc (T.disjoint W hT hne i)
  have he := T.fixed_cut hd hi i q hq hn W.u hc
    (fun D h => W.stationary hW D (fun j => h _ (hs j)))
  exact hne ((Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr ⟨_,he.symm⟩).symm

lemma nonzero_coord (hd : 4 ≤ d) (hi : AlgebraicIndependent k c) (i r) :
    T.v i r ≠ 0 := by
  intro hr
  have hT := T.full (by omega) hi
  obtain ⟨f,hf,hfi,_⟩ := T.cut hT i
  let b : V4 L := Pi.single r 1
  have hb : b ⬝ᵥ T.v i = 0 := by simp [b,hr]
  have he := T.fixed_cut hd hi i (f*f) (hf.mul hf) (by rw [map_mul,hfi,one_mul];exact one_ne_zero)
    b hb (by intro D _ j;simp [b,Pi.single_apply];split <;> simp)
  have hne : b ≠ 0 := by intro h;simpa [b] using congrFun h r
  have h₁ : b T.r ≠ 0 := by intro h;apply hne;rw [he,h,zero_smul]
  have h₂ : T.u = (b T.r)⁻¹ • b := by
    conv_rhs => rhs;rw [he]
    rw [inv_smul_smul₀ h₁]
  obtain ⟨D,hD⟩ := prescribe c hi (fun m => coeff (monom4Exp m) (f^d))
  have hg := contact_variation D c T.u _ _ (T.touch i)
  have hu (j) : D (T.u j) = 0 := by
    rw [h₂,Pi.smul_apply,smul_eq_mul]
    simp [b,Pi.single_apply,apply_ite]
  rw [show (fun m => D (c m)) = _ from funext hD,
    form_eq _ (by simpa using hf.pow d),map_pow] at hg
  have h' : (fun j => D (T.u j)) = 0 := funext hu
  rw [h',dotProduct_zero] at hg
  change 0 = ev (T.v i) f ^ d at hg
  rw [hfi,one_pow] at hg
  exact zero_ne_one hg
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}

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

namespace Triple
variable (T : Triple c)
lemma normalize [CharZero L] (hd : 4 ≤ d) (hi : AlgebraicIndependent k c) :
    ∃ W : Triple c, W.plane = T.plane ∧ ∀ i, W.v i 0 = 1 := by
  let t := fun i => (T.v i 0)⁻¹
  have ht (i) : t i ≠ 0 := inv_ne_zero (T.nonzero_coord hd hi i 0)
  let W : Triple c :=
    { T with
      v := fun i => t i • T.v i
      a := fun i => t i ^ (d-1) * T.a i
      hv := fun i => smul_ne_zero (ht i) (T.hv i)
      sep := by
        intro i j h b hb
        apply T.sep i j h ((t i)⁻¹ * (b * t j))
        rw [mul_smul,mul_smul,hb,inv_smul_smul₀ (ht i)]
      touch := by
        intro i
        refine ⟨?_,?_,?_⟩
        · rw [dotProduct_smul,(T.touch i).1,smul_zero]
        · exact (rescale (form_hom c) (T.v i) (t i)).trans (by rw [(T.touch i).2.1,mul_zero])
        · intro j
          have he := congrFun (rescale_grad (form_hom c) (T.v i) (t i)) j
          rw [Pi.smul_apply,smul_eq_mul,show grad (form c) (T.v i) j = _ from (T.touch i).2.2 j,
            ← mul_assoc] at he
          exact he }
  exact ⟨W,rfl,fun i => inv_mul_cancel₀ (T.nonzero_coord hd hi i 0)⟩
end Triple

lemma marked_plane [CharZero L] (hd : 4 ≤ d) (hi : AlgebraicIndependent k c)
    (P : ProjPlane L) (hp : IsTritangentPlane (form c) P) :
    ∃ T : Triple c, T.plane = P ∧ ∀ i, T.v i 0 = 1 := by
  obtain ⟨u,hu,rfl,r,hr⟩ := normalized_plane P
  obtain ⟨v,a,hv,hs,ht⟩ := triple_rep c u hu hp
  exact (Triple.mk u v a r hr hv hs ht).normalize hd hi
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}

lemma linear_correction [CharZero L] (p : Forms L) (hp : p.IsHomogeneous d)
    (v : V4 L) (hv : eval v p ≠ 0) (g : V4 L) :
    ∃ x : V4 L, grad (p * lin x) v = g := by
  let b := (v ⬝ᵥ g) / ((d:L) + 1) / eval v p
  let x := (eval v p)⁻¹ • (g - b • grad p v)
  have hd : (d:L)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hx : v ⬝ᵥ x = b := by
    unfold x
    rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,grad_radial hp,
      smul_eq_mul,smul_eq_mul]
    unfold b
    field_simp
    ring
  refine ⟨x,?_⟩
  rw [grad_mul,lin_grad,lin_val,hx,show eval v p • x = _ from smul_inv_smul₀ hv _,sub_add_cancel]

lemma grad_power_zero (p : Forms L) (v : V4 L) (hp : eval v p = 0) (hd : 2 ≤ d) :
    grad (p ^ d) v = 0 := by
  ext i
  simp [grad,hp,zero_pow (by omega : d-1 ≠ 0)]

namespace Triple
variable (T W : Triple c)
lemma point_jet [CharZero L] (hd : 4 ≤ d) (hi : AlgebraicIndependent k c)
    (hne : T.plane ≠ W.plane) (i : Fin 3) (t : Fin 3 → L) :
    ∃ p : Forms L, p.IsHomogeneous d ∧
      (∀ j, T.v j ⬝ᵥ grad p (T.v i) = t j) ∧
      (∀ l, l ≠ i → grad p (T.v l) = 0) ∧
      (∀ l j, W.v j ⬝ᵥ grad p (W.v l) = 0) := by
  have hT := T.full (by omega) hi
  obtain ⟨g,hg⟩ := T.dual hT t
  obtain ⟨f,hf,hfi,hfl⟩ := T.cut hT i
  let q := f^(d-2)*lin W.u
  have hq : q.IsHomogeneous (d-1) := by
    have hh := (hf.pow (d-2)).mul (lin_hom W.u)
    rwa [show 1*(d-2)+1 = d-1 by omega] at hh
  have hn : ev (T.v i) q ≠ 0 := by
    unfold q
    rw [map_mul,map_pow,hfi,one_pow,one_mul,ev,lin_val,dotProduct_comm]
    exact T.no_cross hd hi W hne i
  obtain ⟨x,hx⟩ := linear_correction q hq (T.v i) hn g
  refine ⟨q*lin x,?_,fun j => by rw [hx,hg],?_,?_⟩
  · have hh := hq.mul (lin_hom x)
    rwa [show d-1+1 = d by omega] at hh
  · intro l hl
    have he := hfl l hl
    have h₁ := grad_power_zero (d := d-2) f (T.v l) he (by omega)
    unfold ev at he
    simp [q,grad_mul,h₁,he,zero_pow (by omega : d-2 ≠ 0)]
  · intro l j
    simp only [q,grad_mul,lin_grad,map_mul,lin_val,dotProduct_comm (W.v l) W.u,
      (W.touch l).1,mul_zero,zero_smul,zero_add,add_zero,dotProduct_smul,
      dotProduct_comm (W.v j) W.u,(W.touch j).1,smul_zero]
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
abbrev Slot := Bool × Fin 3 × Fin 3
abbrev Six (L : Type) := Bool → Fin 3 → V4 L
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}

def jet (x : Six L) (p : Forms L) (t : Slot) : L :=
  x t.1 t.2.2 ⬝ᵥ grad p (x t.1 t.2.1)

def jetLinear (x : Six L) (d : ℕ) : (Monom4 d → L) →ₗ[L] Slot → L where
  toFun b := jet x (form b)
  map_add' b c := by
    have he : form (b+c) = form b + form c := by simp [form,map_add,Finset.sum_add_distrib]
    funext t
    rw [he]
    simp [jet,grad,dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' a b := by
    have he : form (a • b) = C a * form b := by simp [form,Finset.mul_sum,C_mul_monomial]
    funext t
    simp [he,jet,grad_smul,dotProduct_smul]

lemma jet_sum {ι : Type} [Fintype ι] (x : Six L) (p : ι → Forms L) (t) :
    jet x (∑ i, p i) t = ∑ i, jet x (p i) t := by
  have hg (v) : grad (∑ i, p i) v = ∑ i, grad (p i) v := by
    ext j
    simp [grad,map_sum,Finset.sum_apply]
  rw [jet,hg,dotProduct_sum]
  rfl

def marks (T : Bool → Triple c) : Six L := fun b => (T b).v

lemma jet_vanish (T : Bool → Triple c) : jetLinear (marks T) d c = 0 := by
  funext t
  rcases t with ⟨b,i,j⟩
  change (T b).v j ⬝ᵥ grad (form c) ((T b).v i) = 0
  rw [show grad (form c) ((T b).v i) = (T b).a i • (T b).u from funext ((T b).touch i).2.2,
    dotProduct_smul,dotProduct_comm,((T b).touch j).1,smul_zero]

lemma jet_single [CharZero L] (hd : 4 ≤ d) (hi : AlgebraicIndependent k c)
    (T : Bool → Triple c) (hne : (T false).plane ≠ (T true).plane)
    (y : Slot → L) (m : Bool × Fin 3) : ∃ p : Forms L, p.IsHomogeneous d ∧
      ∀ b i j, jet (marks T) p (b,i,j) = if (b,i) = m then y (b,i,j) else 0 := by
  rcases m with ⟨a,l⟩
  have h' : (T a).plane ≠ (T (!a)).plane := by cases a;exact hne;exact hne.symm
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := (T a).point_jet (T (!a)) hd hi h' l (fun j => y (a,l,j))
  refine ⟨p,hp,fun b i j => ?_⟩
  by_cases hab : b = a
  · subst b
    by_cases hil : i = l
    · subst i;rw [if_pos rfl];exact h₁ j
    · simp [jet,marks,h₂ i hil,hil]
  · rw [if_neg (fun h => hab (congrArg Prod.fst h))]
    have he : b = (!a) := by cases b <;> cases a <;> simp_all
    subst b
    exact h₃ i j

lemma jet_onto [CharZero L] (hd : 4 ≤ d) (hi : AlgebraicIndependent k c)
    (T : Bool → Triple c) (hne : (T false).plane ≠ (T true).plane) :
    Function.Surjective (jetLinear (marks T) d) := by
  intro y
  choose p hp hy using jet_single hd hi T hne y
  have hh := IsHomogeneous.sum Finset.univ p d (fun i _ => hp i)
  refine ⟨fun i => coeff (monom4Exp i) (∑ j, p j),?_⟩
  change jet (marks T) (form _) = y
  rw [form_eq _ hh]
  funext t
  rcases t with ⟨b,i,j⟩
  simp [jet_sum,hy]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L α β : Type} [Field L] [Fintype α] [Fintype β]

lemma free_indices (J : (α → L) →ₗ[L] (β → L)) (h : Function.Surjective J) :
    ∃ (γ : Type) (_ : Fintype γ) (f : γ → α), Fintype.card β + Fintype.card γ = Fintype.card α ∧
      ∀ v, J v = 0 → (∀ j, v (f j) = 0) → v = 0 := by
  classical
  let M := LinearMap.toMatrix' J
  have hm : Function.Surjective M.mulVecLin := by
    intro y
    obtain ⟨x,rfl⟩ := h y
    exact ⟨x,LinearMap.toMatrix'_mulVec J x⟩
  have ht := LinearMap.range_eq_top.mpr hm
  rw [Matrix.range_mulVecLin] at ht
  obtain ⟨κ,a,ha,hs,hl⟩ := exists_linearIndependent' L M.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hk := Module.finrank_eq_card_basis (Module.Basis.mk hl (by rw [hs,ht]))
  rw [Module.finrank_pi] at hk
  let γ := {i : α // i ∉ Set.range a}
  refine ⟨γ,inferInstance,Subtype.val,?_,?_⟩
  · have hc := Fintype.card_congr (Equiv.sumCompl (fun i => i ∈ Set.range a))
    rw [Fintype.card_sum,← Fintype.card_congr (Equiv.ofInjective a ha),← hk] at hc
    exact hc
  intro v hv he
  have hz : ∑ i, v i • M.col i = 0 := by
    rw [← hv,← LinearMap.toMatrix'_mulVec]
    funext j
    simp [Finset.sum_apply,M,Matrix.mulVec,dotProduct,mul_comm]
  have hh : ∑ j, v (a j) • (M.col ∘ a) j = 0 := by
    rw [← hz]
    exact Fintype.sum_of_injective a ha _ _ (by
      intro i hi
      have h' : v i = 0 := he ⟨i,hi⟩
      simp [h']) (fun _ => rfl)
  have he' := Fintype.linearIndependent_iff.mp hl (v ∘ a) hh
  funext i
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j,rfl⟩ := hi
    exact he' j
  exact he ⟨i,hi⟩
end Tri
end

noncomputable section
namespace Tri
variable {k L α β : Type} [Field k] [Field L] [Algebra k L]

lemma full_basis [Fintype α] [Fintype β] (x : α → L) (hx : IsTranscendenceBasis k x)
    (z : β → L) (hc : Fintype.card β = Fintype.card α)
    (hz : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (x i)) :
    IsTranscendenceBasis k z := by
  classical
  have h := hx.isAlgebraic
  have h' : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range z)) L := by
    constructor
    intro a
    apply (h.isAlgebraic a).adjoin_of_forall_isAlgebraic
    rintro _ ⟨⟨i,rfl⟩,_⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (hz i)
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range z)
  have : Fintype s := (Set.finite_range z |>.subset hs).fintype
  have he := hb.cardinalMk_eq hx
  rw [Cardinal.mk_fintype,Cardinal.mk_fintype,Nat.cast_inj,← hc] at he
  choose f hf using fun i : s => show ∃ j, z j = i.val from hs i.property
  have hi : Function.Injective f := by
    intro i j hij
    exact Subtype.ext (by rw [← hf,← hf,hij])
  let e := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hi,he⟩)
  have heq : z = Subtype.val ∘ e.symm := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Function.comp_apply,e.symm_apply_apply]
    exact hf i
  rw [heq]
  exact IsTranscendenceBasis.comp_equiv _ hb

lemma basis_test [CharZero L] [Fintype α] [Fintype β] (x : α → L) (hx : IsTranscendenceBasis k x)
    (z : β → L) (hc : Fintype.card β = Fintype.card α)
    (ht : ∀ (K : Type) [Field K] [Algebra K L] (D : Derivation K L L),
      (∀ j, D (z j) = 0) → ∀ i, D (x i) = 0) : IsTranscendenceBasis k z := by
  apply full_basis x hx z hc
  intro i
  let K := IntermediateField.adjoin k (Set.range z)
  by_contra hn
  have h₁ : AlgebraicIndependent K (fun _ : Unit => x i) :=
    algebraicIndependent_unique_type_iff.mpr hn
  obtain ⟨D,hD⟩ := prescribe _ h₁ (fun _ => 1)
  have hz (j) : D (z j) = 0 := by
    let a : K := ⟨z j,IntermediateField.subset_adjoin k _ (Set.mem_range_self j)⟩
    exact D.map_algebraMap a
  exact zero_ne_one ((ht K D hz i).symm.trans (hD ()))
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L γ : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}

def Normal (x : Six L) : Prop := ∀ b i, x b i 0 = 1

def Free (x : Six L) (f : γ → Monom4 d) : Prop :=
  ∀ v, jetLinear x d v = 0 → (∀ j, v (f j) = 0) → v = 0

def coordinates (x : Six L) (c : Monom4 d → L) (f : γ → Monom4 d) : Slot ⊕ γ → L :=
  Sum.elim (fun t : Slot => x t.1 t.2.1 t.2.2.succ) (c ∘ f)

lemma jet_motion (D : Derivation k L L) (x : Six L) (hx : ∀ b i j, D (x b i j) = 0)
    (he : jetLinear x d c = 0) : jetLinear x d (fun i => D (c i)) = 0 := by
  funext t
  rcases t with ⟨b,i,j⟩
  change x b j ⬝ᵥ grad (form (fun i => D (c i))) (x b i) = 0
  have h₁ : x b j ⬝ᵥ grad (form c) (x b i) = 0 := congrFun he (b,i,j)
  have h₂ := Triple.fixed_dot D _ _ (hx b j) h₁
  rw [derive_grad D c (x b i),show (fun l => D (x b i l)) = 0 from funext (hx b i),
    Matrix.mulVec_zero,add_zero] at h₂
  exact h₂

lemma exchange [CharZero L] [Fintype γ] (hc : IsTranscendenceBasis k c)
    (x : Six L) (hn : Normal x) (he : jetLinear x d c = 0)
    (f : γ → Monom4 d) (hf : Free x f)
    (hs : Fintype.card Slot + Fintype.card γ = Fintype.card (Monom4 d)) :
    IsTranscendenceBasis k (coordinates x c f) := by
  refine basis_test c hc _ (by rw [Fintype.card_sum,hs]) ?_
  intro K _ _ D hD
  have hx (b i j) : D (x b i j) = 0 := by
    cases j using Fin.cases with
    | zero => rw [hn b i,Derivation.map_one_eq_zero]
    | succ r => exact hD (.inl (b,i,r))
  exact fun i => congrFun (hf _ (jet_motion D x hx he) (fun j => hD (.inr j))) i
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L γ : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {x y : Six L}

def Moves (σ : L ≃ₐ[k] L) (x y : Six L) : Prop :=
  ∀ b i j, σ (x b i j) = y b i j

lemma coordinates_move (σ : L ≃ₐ[k] L) (hx : Normal x) (hy : Normal y)
    (h : ∀ t : Slot, σ (x t.1 t.2.1 t.2.2.succ) = y t.1 t.2.1 t.2.2.succ) : Moves σ x y := by
  intro b i j
  cases j using Fin.cases with
  | zero => rw [hx b i,hy b i,map_one]
  | succ r => exact h (b,i,r)

lemma jet_map (σ : L ≃ₐ[k] L) (h : Moves σ x y) (c : Monom4 d → L) (t : Slot) :
    σ (jetLinear x d c t) = jetLinear y d (σ ∘ c) t := by
  have hx (b i) : σ.toRingHom ∘ x b i = y b i := funext (h b i)
  have hf : form (σ ∘ c) = MvPolynomial.map σ.toRingHom (form c) := (form_map c σ.toRingHom).symm
  change σ.toRingHom (jet x (form c) t) = jet y (form (σ ∘ c)) t
  rw [hf]
  simp only [jet,dotProduct,map_sum,map_mul,grad,pderiv_map,map_eval,hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h t.1 t.2.2 i]
  rfl

lemma move_kernel (σ : L ≃ₐ[k] L) (h : Moves σ x y)
    (c : Monom4 d → L) (hc : jetLinear x d c = 0) : jetLinear y d (σ ∘ c) = 0 := by
  funext t
  rw [← jet_map σ h,hc,Pi.zero_apply,map_zero]

lemma move_free (σ : L ≃ₐ[k] L) (h : Moves σ x y)
    (f : γ → Monom4 d) (hf : Free x f) : Free y f := by
  intro v hv he
  have h' : Moves σ.symm y x := by
    intro b i j
    rw [← h,AlgEquiv.symm_apply_apply]
  have hz := hf _ (move_kernel σ.symm h' _ hv) (by intro i;simp [he])
  funext i
  exact (map_eq_zero_iff _ σ.symm.injective).mp (congrFun hz i)
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708 Set

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c40b812d9fd778053816a69e583b52662fd9249/reductions/mo-130401.R1.lean#L20-L57 (via LTS Wiki)
-- Credit: @UlteriorAI
/-- Any prescribed bijection between two transcendence bases extends to an automorphism. -/
theorem extend_basis_bijection {k K ι : Type} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {x y : ι → K} (hx : IsTranscendenceBasis k x)
    (hy : IsTranscendenceBasis k y) : ∃ g : K ≃ₐ[k] K, ∀ i, g (x i) = y i := by
  let X := IntermediateField.adjoin k (range x)
  let Y := IntermediateField.adjoin k (range y)
  let e : X ≃ₐ[k] Y := hx.1.aevalEquivField.symm.trans hy.1.aevalEquivField
  have : Module.IsTorsionFree X K := .of_smul_eq_zero fun r a h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr => (algebraMap X K).injective (by simpa using hr)) id
  have : Module.IsTorsionFree Y K := .of_smul_eq_zero fun r a h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr => (algebraMap Y K).injective (by simpa using hr)) id
  have : IsAlgClosure X K := ⟨inferInstance, hx.isAlgebraic_field⟩
  have : IsAlgClosure Y K := ⟨inferInstance, hy.isAlgebraic_field⟩
  let f : K ≃+* K := IsAlgClosure.equivOfEquiv K K e.toRingEquiv
  let g : K ≃ₐ[k] K :=
    { f with
      commutes' := fun a => by
        change f (algebraMap X K (algebraMap k X a)) = algebraMap Y K (algebraMap k Y a)
        dsimp only [f]
        rw [IsAlgClosure.equivOfEquiv_algebraMap]
        exact congrArg (algebraMap Y K) (e.commutes a) }
  refine ⟨g, fun i => ?_⟩
  let z := algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.X i)
  have hxz : ((hx.1.aevalEquivField z : X) : K) = x i := by
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  have hyz : ((hy.1.aevalEquivField z : Y) : K) = y i := by
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  rw [← hxz, ← hyz]
  change f (algebraMap X K (hx.1.aevalEquivField z)) =
    algebraMap Y K (hy.1.aevalEquivField z)
  dsimp only [f]
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  change algebraMap Y K (hy.1.aevalEquivField
    (hx.1.aevalEquivField.symm (hx.1.aevalEquivField z))) =
      algebraMap Y K (hy.1.aevalEquivField z)
  rw [AlgEquiv.symm_apply_apply]

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [CharZero L]
  {d : ℕ} {c : Monom4 d → L} {x y : Six L}

lemma move_six (hc : IsTranscendenceBasis k c) (hx : Normal x) (hy : Normal y)
    (he : jetLinear x d c = 0) (he' : jetLinear y d c = 0)
    (hs : Function.Surjective (jetLinear x d)) (hs' : Function.Surjective (jetLinear y d)) :
    ∃ σ : L ≃ₐ[k] L, Moves σ x y ∧ ∀ i, σ (c i) = c i := by
  obtain ⟨γ,_,f,h₁,hf⟩ := free_indices _ hs
  obtain ⟨δ,_,g,h₂,hg⟩ := free_indices _ hs'
  let e : γ ≃ δ := Fintype.equivOfCardEq (Nat.add_left_cancel (h₁.trans h₂.symm))
  have hA := exchange hc x hx he f hf h₁
  have hB := exchange hc y hy he' g hg h₂
  have hB' := IsTranscendenceBasis.comp_equiv (Equiv.sumCongr (Equiv.refl Slot) e) hB
  obtain ⟨τ,hτ⟩ := extend_basis_bijection hA hB'
  have hm : Moves τ x y := coordinates_move τ hx hy (fun t => hτ (.inl t))
  have hf' := move_free τ hm f hf
  have hC := exchange hc y hy he' f hf' h₁
  obtain ⟨σ,hσ⟩ := extend_basis_bijection hA hC
  have hm' : Moves σ x y := coordinates_move σ hx hy (fun t => hσ (.inl t))
  have hz : σ ∘ c - c = 0 := by
    apply hf'
    · rw [map_sub,move_kernel σ hm' _ he,he',sub_zero]
    · exact fun j => sub_eq_zero.mpr (hσ (.inr j))
  exact ⟨σ,hm',fun i => congrFun (sub_eq_zero.mp hz) i⟩
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] {d : ℕ}

lemma move_plane [Algebra k L] (σ : L ≃ₐ[k] L) {c : Monom4 d → L} (T W : Triple c)
    (hw : W.Full) (h : ∀ i j, σ (T.v i j) = W.v i j) :
    projMap σ T.plane = W.plane := by
  have hb : ∀ i, vecSemilinear σ T.u ⬝ᵥ W.v i = 0 := by
    intro i
    have hh := congrArg σ (T.touch i).1
    simp only [dotProduct,map_sum,map_mul,h,map_zero] at hh
    exact hh
  have he := W.annihilator hw _ hb
  rw [Triple.plane,Triple.plane,projMap,Projectivization.map_mk]
  exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr ⟨_,he.symm⟩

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

lemma fix_generic (σ : Closure k d ≃ₐ[k] Closure k d)
    (hs : ∀ i, σ (coeffs k d i) = coeffs k d i) :
    ∃ τ : Closure k d ≃ₐ[GenericSurfaceField k d] Closure k d, ∀ x, τ x = σ x := by
  let R := MvPolynomial (Monom4 d) k
  let F := GenericSurfaceField k d
  let m := algebraMap F (Closure k d)
  let f := algebraMap R F
  have he : (σ.toRingHom.comp m).comp f = m.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have ht : m (f (C a)) = algebraMap k (Closure k d) a := by
        rw [IsScalarTower.algebraMap_apply k F (Closure k d),
          IsScalarTower.algebraMap_apply k R F,MvPolynomial.algebraMap_eq]
      change σ (m (f (C a))) = m (f (C a))
      rw [ht,AlgEquiv.commutes]
    · exact hs
  have hm : σ.toRingHom.comp m = m :=
    IsFractionRing.ringHom_ext (A := R) (fun r => DFunLike.congr_fun he r)
  exact ⟨{ σ.toRingEquiv with commutes' := fun a => DFunLike.congr_fun hm a },fun _ => rfl⟩
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k : Type} [Field k] [CharZero k] {d : ℕ}

lemma mark_both (hd : 4 ≤ d) (P Q : TritangentPlanes k d) (hpq : P ≠ Q) :
    ∃ T : Bool → Triple (coeffs k d), (T false).plane = P.val ∧ (T true).plane = Q.val ∧
      Normal (marks T) ∧ Function.Surjective (jetLinear (marks T) d) := by
  have hi := (coeff_basis k d).1
  have he : genericSurfaceBar k d = form (coeffs k d) := form_map _ _
  obtain ⟨A,hA,h₁⟩ := marked_plane hd hi P.val (by rw [← he];exact P.property)
  obtain ⟨B,hB,h₂⟩ := marked_plane hd hi Q.val (by rw [← he];exact Q.property)
  let T := fun b : Bool => if b then B else A
  refine ⟨T,hA,hB,?_,jet_onto hd hi T ?_⟩
  · intro b
    cases b
    · exact h₁
    · exact h₂
  · intro hn
    exact hpq (Subtype.ext (hA.symm.trans (hn.trans hB)))

theorem double_transitive (hd : 4 ≤ d) (P Q P' Q' : TritangentPlanes k d)
    (h : P ≠ Q) (h' : P' ≠ Q') :
    ∃ σ, tritangentAction k d σ P = P' ∧ tritangentAction k d σ Q = Q' := by
  obtain ⟨T,hP,hQ,hn,hs⟩ := mark_both hd P Q h
  obtain ⟨W,hP',hQ',hn',hs'⟩ := mark_both hd P' Q' h'
  have hc := coeff_basis k d
  obtain ⟨σ,hm,hσ⟩ := move_six hc hn hn' (jet_vanish T) (jet_vanish W) hs hs'
  obtain ⟨τ,hτ⟩ := fix_generic σ hσ
  have he (b) : projMap τ (T b).plane = (W b).plane := by
    apply move_plane τ _ _ ((W b).full (by omega) hc.1)
    intro i j
    exact (hτ _).trans (hm b i j)
  refine ⟨τ,Subtype.ext ?_,Subtype.ext ?_⟩
  · change projMap τ P.val = P'.val
    rw [← hP,← hP',he]
  · change projMap τ Q.val = Q'.val
    rw [← hQ,← hQ',he]
end Tri
end

theorem OMA.solution : OMA.R_mo_330708_R1.H3 := by
  intro k _ _ d hd
  exact Tri.double_transitive hd
