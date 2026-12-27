import OMAReductions.R_mo_330708_R1

/-!
# A lower bound for the number of tritangent planes

Credit: @PythonProgrammer77. Parent reduction by @SirMacke.

The surface X^d - Y^d + Y^(d-3) Z W (Z+W-Y) admits d distinct sections
X = sY with s^d = 1. Each is a triangle in the chart Y = 1. Its three
nodes impose independent conditions on the plane and marked points.
The Jacobian for all d triples at once is nonsingular.

For the lifting step, adjugates give polynomial derivations preserving
the equations and inducing scaled partial derivatives on parameters.
Any nonzero eliminant on this open set would yield one of lower degree.
The Nullstellensatz then provides the desired marked configurations
over the algebraic closure of the generic coefficient field.
-/


noncomputable section
namespace Tri
open MvPolynomial
variable {α β k : Type} [Field k]
abbrev SystemRing (α β k : Type) [Field k] := MvPolynomial (α ⊕ β) k

def jac (E : β → SystemRing α β k) : Matrix β β (SystemRing α β k) :=
  Matrix.of fun i j => pderiv (Sum.inr j) (E i)

variable [Fintype β] [DecidableEq β] (E : β → SystemRing α β k) (a : α)
def implicitDer : Derivation k (SystemRing α β k) (SystemRing α β k) :=
  (jac E).det • pderiv (Sum.inl a) -
    ∑ j, ((jac E).adjugate.mulVec (fun i => pderiv (Sum.inl a) (E i))) j • pderiv (Sum.inr j)

omit [Fintype β] [DecidableEq β] in
lemma der_sum {ι : Type} (s : Finset ι)
    (D : ι → Derivation k (SystemRing α β k) (SystemRing α β k)) (p : SystemRing α β k) :
    (∑ j ∈ s, D j) p = ∑ j ∈ s, D j p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi,ih]

lemma implicitDer_eq (i : β) : implicitDer E a (E i) = 0 := by
  let v := fun i => pderiv (Sum.inl a) (E i)
  have h : (jac E).mulVec ((jac E).adjugate.mulVec v) = (jac E).det • v := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp only [implicitDer,Derivation.sub_apply,der_sum,Derivation.smul_apply,smul_eq_mul,
    sub_eq_zero]
  refine (congrFun h i).symm.trans ?_
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

lemma implicitDer_param (q : MvPolynomial α k) :
    implicitDer E a (rename Sum.inl q) = (jac E).det * rename Sum.inl (pderiv a q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C b => simp [implicitDer]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq,mul_add]
  | mul_X p i hp =>
    have hx : implicitDer E a (X (Sum.inl i)) =
        (jac E).det * rename Sum.inl (pderiv a (X i)) := by
      by_cases h : i = a
      · subst i;simp [implicitDer,der_sum]
      · simp [implicitDer,der_sum,h]
    rw [map_mul,rename_X,Derivation.leibniz,Derivation.leibniz,hx,hp]
    simp only [smul_eq_mul,map_add,map_mul,rename_X]
    ring

lemma implicitDer_mem {p : SystemRing α β k} (h : p ∈ Ideal.span (Set.range E)) :
    implicitDer E a p ∈ Ideal.span (Set.range E) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [implicitDer_eq]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add];exact add_mem hx hy
  | smul b x hx ih =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
lemma totalDegree_pderiv_lt {k : Type} [Field k] {α : Type}
    {p : MvPolynomial α k} {i : α} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun d : α →₀ ℕ => d.sum fun _ e => e)
  have hc : coeff (a + Finsupp.single i 1) p ≠ 0 := by
    have hs := mem_support_iff.mp ha
    rw [coeff_pderiv] at hs
    exact left_ne_zero_of_mul hs
  have ht := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at ht
  change ((pderiv i p).support.sup _) < _
  rw [ha']
  omega

lemma eq_constant_of_pderiv_zero {k : Type} [Field k] [CharZero k] {α : Type}
    (p : MvPolynomial α k) (h : ∀ i, pderiv i p = 0) :
    p = C (coeff 0 p) := by
  classical
  ext a
  by_cases ha : a = 0
  · subst a
    simp
  · rw [coeff_C, if_neg (Ne.symm ha)]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hn
      exact ha (Finsupp.ext hn)
    let b := a - Finsupp.single i 1
    have hba : b + Finsupp.single i 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have he := congrArg (coeff b) (h i)
    rw [coeff_pderiv, coeff_zero, hba] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero (b i))

variable {α β k L : Type} [Field k] [CharZero k] [Field L]
  [Fintype β] [DecidableEq β] (E : β → SystemRing α β k)
  (r : SystemRing α β k →+* L)

lemma no_eliminant (hr : ∀ i, r (E i) = 0) (hd : r (jac E).det ≠ 0)
    (q : MvPolynomial α k) (s : SystemRing α β k) (hs : r s ≠ 0)
    (h : s * rename Sum.inl q ∈ Ideal.span (Set.range E)) : q = 0 := by
  induction q using WellFounded.induction (measure (fun q : MvPolynomial α k => q.totalDegree)).wf
      generalizing s with
  | h q ih =>
    have hq : ∀ i, pderiv i q = 0 := by
      intro i
      by_contra hn
      apply hn
      refine ih (pderiv i q) (totalDegree_pderiv_lt hn) (s^2 * (jac E).det)
        (by simp [hs,hd]) ?_
      have he := implicitDer_mem E i h
      rw [Derivation.leibniz,implicitDer_param,smul_eq_mul,smul_eq_mul] at he
      convert sub_mem (Ideal.mul_mem_left _ s he)
        (Ideal.mul_mem_left _ (implicitDer E i s) h) using 1
      ring
    have hz : r (s * rename Sum.inl q) = 0 := by
      have hle : Ideal.span (Set.range E) ≤ RingHom.ker r :=
        Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hr i)
      exact hle h
    rw [eq_constant_of_pderiv_zero q hq] at hz ⊢
    rw [map_mul,rename_C] at hz
    have he : (r.comp C) (coeff 0 q) = 0 := (mul_eq_zero.mp hz).resolve_left hs
    rw [(map_eq_zero_iff _ (r.comp C).injective).mp he,map_zero]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
variable {α β k L : Type} [Field k] [CharZero k] [Field L]
  [Fintype β] [DecidableEq β] (E : β → SystemRing α β k)
  (r : SystemRing α β k →+* L)

lemma dominant (hr : ∀ i, r (E i) = 0) (hd : r (jac E).det ≠ 0) :
    ∃ (F : Type) (_ : Field F) (g : SystemRing α β k →+* F),
      (∀ i, g (E i) = 0) ∧ (∀ h, r h ≠ 0 → g h ≠ 0) ∧
      Function.Injective (fun q : MvPolynomial α k => g (rename Sum.inl q)) := by
  let S : Submonoid (SystemRing α β k) :=
    { carrier := {x | ∃ (s : SystemRing α β k) (q : MvPolynomial α k),
                      r s ≠ 0 ∧ q ≠ 0 ∧ x = s * rename Sum.inl q}
      one_mem' := ⟨1,1,by simp,one_ne_zero,by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s,p,hs,hp,rfl⟩ ⟨t,q,ht,hq,rfl⟩
        exact ⟨s*t,p*q,by rw [map_mul];exact mul_ne_zero hs ht,mul_ne_zero hp hq,
          by rw [map_mul];ring⟩ }
  have hdis : Disjoint (Ideal.span (Set.range E) : Set (SystemRing α β k)) ↑S := by
    rw [Set.disjoint_left]
    rintro _ hj ⟨s,q,hs,hq,rfl⟩
    exact hq (no_eliminant E r hr hd q s hs hj)
  obtain ⟨P,hP,hle,hD⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  let F := FractionRing (SystemRing α β k ⧸ P)
  let g := (algebraMap _ F).comp (Ideal.Quotient.mk P)
  have hzero (x) : g x = 0 ↔ x ∈ P := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  have hn (x) (hx : x ∈ S) : g x ≠ 0 :=
    fun h => Set.disjoint_left.mp hD ((hzero x).mp h) hx
  refine ⟨F,inferInstance,g,fun i => (hzero _).mpr (hle (Ideal.subset_span ⟨i,rfl⟩)),
    fun x hx => hn x ⟨x,1,hx,one_ne_zero,by simp⟩,?_⟩
  intro p q he
  by_contra h
  apply hn (rename Sum.inl (p-q)) ⟨1,p-q,by simp,sub_ne_zero.mpr h,by simp⟩
  rw [map_sub,map_sub,sub_eq_zero]
  exact he
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
abbrev ParamField (α k : Type) [Field k] := FractionRing (MvPolynomial α k)

def genericCoeff (α k : Type) [Field k] (i : α) : AlgebraicClosure (ParamField α k) :=
  algebraMap (ParamField α k) _ (algebraMap (MvPolynomial α k) (ParamField α k) (X i))

variable {α β k L : Type} [Field k] [CharZero k] [Field L]
  [Fintype β] [DecidableEq β] (E : β → SystemRing α β k)
  (r : SystemRing α β k →+* L)

lemma implicit_lift (hr : ∀ i, r (E i) = 0) (hd : r (jac E).det ≠ 0)
    (h : SystemRing α β k) (hh : r h ≠ 0) :
    ∃ g : SystemRing α β k →+* AlgebraicClosure (ParamField α k),
      (∀ i, g (E i) = 0) ∧ g h ≠ 0 ∧ ∀ i, g (X (Sum.inl i)) = genericCoeff α k i := by
  obtain ⟨F,_,g,hg,hn,hi⟩ := dominant E r hr hd
  let K := ParamField α k
  let m := algebraMap (MvPolynomial α k) K
  let f := g.comp (rename (R := k) (Sum.inl : α → α ⊕ β)).toRingHom
  have hf : Function.Injective f := hi
  let j : K →+* F := IsFractionRing.lift hf
  let t : SystemRing α β k →+* MvPolynomial β K :=
    eval₂Hom (C.comp (m.comp C)) (Sum.elim (fun i => C (m (X i))) X)
  let y := fun i => g (X (Sum.inr i))
  let v := eval₂Hom j y
  have hj (q) : j (m q) = g (rename Sum.inl q) :=
    IsFractionRing.lift_algebraMap hf q
  have hv : v.comp t = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [t,v,hj]
    · rintro (i|i) <;> simp [t,v,y,hj]
  let P := RingHom.ker v
  have hP : t h ∉ P := by
    change v (t h) ≠ 0
    rw [← RingHom.comp_apply,hv]
    exact hn h hh
  have : P.IsPrime := RingHom.ker_isPrime v
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := AlgebraicClosure K) P,
    mem_vanishingIdeal_iff] at hP
  push Not at hP
  obtain ⟨x,hx,hne⟩ := hP
  refine ⟨(aeval x).toRingHom.comp t,fun i => ?_,hne,fun i => ?_⟩
  · apply mem_zeroLocus_iff.mp hx
    change v (t (E i)) = 0
    rw [← RingHom.comp_apply,hv,hg]
  · simp [t,genericCoeff,m,K]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
variable {α β k L : Type} [Field k] [Field L] [Algebra k L]

def freeze (k : Type) [Field k] [Algebra k L] (β : Type) (c : α → L) :
    SystemRing α β k →+* MvPolynomial β L :=
  eval₂Hom (C.comp (algebraMap k L)) (Sum.elim (fun i => C (c i)) X)

lemma freeze_partial (c : α → L) (p : SystemRing α β k) (j : β) :
    pderiv j (freeze k β c p) = freeze k β c (pderiv (Sum.inr j) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C b => simp [freeze]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    have hx : pderiv j (freeze k β c (X i)) = freeze k β c (pderiv (Sum.inr j) (X i)) := by
      cases i with
      | inl a => simp [freeze]
      | inr b =>
        by_cases h : b = j
        · subst b;simp [freeze]
        · simp [freeze,h]
    rw [map_mul,pderiv_mul,pderiv_mul,hp,hx,map_add,map_mul,map_mul]

variable [Fintype β]
def directional (u v : β → L) (p : MvPolynomial β L) : L :=
  ∑ j, eval u (pderiv j p) * v j

lemma var_X (u v : β → L) (i : β) : directional u v (X i) = v i := by
  classical
  unfold directional
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj.symm]
  · simp

lemma var_add (u v : β → L) (p q : MvPolynomial β L) :
    directional u v (p+q) = directional u v p + directional u v q := by
  simp [directional,add_mul,Finset.sum_add_distrib]

lemma var_sub (u v : β → L) (p q : MvPolynomial β L) :
    directional u v (p-q) = directional u v p - directional u v q := by
  simp [directional,sub_mul,Finset.sum_sub_distrib]

lemma var_mul (u v : β → L) (p q : MvPolynomial β L) :
    directional u v (p*q) = eval u p * directional u v q + eval u q * directional u v p := by
  simp [directional,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

lemma var_pow (u v : β → L) (p : MvPolynomial β L) (d : ℕ) :
    directional u v (p^d) = d * (eval u p) ^ (d-1) * directional u v p := by
  simp [directional,Finset.mul_sum,mul_assoc]

lemma var_one (u v : β → L) : directional u v 1 = 0 := by simp [directional]

lemma jac_test [DecidableEq β] (E : β → SystemRing α β k) (c : α → L) (u : β → L)
    (ht : ∀ v, (∀ i, directional u v (freeze k β c (E i)) = 0) → v = 0) :
    ((eval u).comp (freeze k β c)) (jac E).det ≠ 0 := by
  let r := (eval u).comp (freeze k β c)
  rw [RingHom.map_det,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  have hm (v : β → L) (h : (r.mapMatrix (jac E)).mulVec v = 0) : v = 0 := by
    refine ht v fun i => ?_
    simp only [directional,freeze_partial]
    exact congrFun h i
  intro v w h
  exact sub_eq_zero.mp (hm (v-w) (by rw [Matrix.mulVec_sub,h,sub_self]))
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [CommRing L] {d : ℕ}

def form (c : Monom4 d → L) : MvPolynomial (Fin 4) L :=
  ∑ i, monomial (monom4Exp i) (c i)

lemma form_map {E : Type} [CommRing E] (c : Monom4 d → L) (j : L →+* E) :
    MvPolynomial.map j (form c) = form (fun i => j (c i)) := by
  simp [form,map_sum,map_monomial]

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


def triangle (L : Type) [CommRing L] (d : ℕ) : MvPolynomial (Fin 4) L :=
  X 0 ^ d - X 1 ^ d + X 1 ^ (d-3) * X 2 * X 3 * (X 2 + X 3 - X 1)

lemma triangle_hom (hd : 3 ≤ d) : (triangle L d).IsHomogeneous d := by
  have h (i : Fin 4) := isHomogeneous_X (R := L) i
  have ht := ((((h 1).pow (d-3)).mul (h 2)).mul (h 3)).mul (((h 2).add (h 3)).sub (h 1))
  have hs := ((h 0).pow d).sub ((h 1).pow d)
  simp only [one_mul] at hs ht
  rw [show d - 3 + 1 + 1 + 1 = d by omega] at ht
  exact hs.add ht

def special (L : Type) [CommRing L] (d : ℕ) (i : Monom4 d) :=
  coeff (monom4Exp i) (triangle L d)

lemma form_special {T : Type} [CommRing T] (f : L →+* T) (hd : 3 ≤ d) :
    form (fun i => f (special L d i)) = triangle T d := by
  rw [← form_map,show form (special L d) = triangle L d from form_eq _ (triangle_hom hd)]
  simp [triangle]

def graph (a b c z w : L) := a + b*z + c*w
def rows (F : MvPolynomial (Fin 4) L) (a b c z w : L) : Fin 3 → L :=
  let p := ![graph a b c z w,1,z,w]
  ![eval p F, eval p (pderiv 2 F) + b * eval p (pderiv 0 F),
    eval p (pderiv 3 F) + c * eval p (pderiv 0 F)]

lemma rows_map {T : Type} [CommRing T] (f : L →+* T) (F : MvPolynomial (Fin 4) L)
    (a b c z w : L) (i) :
    f (rows F a b c z w i) = rows (MvPolynomial.map f F) (f a) (f b) (f c) (f z) (f w) i := by
  have hp : f ∘ ![graph a b c z w,1,z,w] = ![graph (f a) (f b) (f c) (f z) (f w),1,f z,f w] := by
    ext j;fin_cases j <;> simp [graph]
  fin_cases i <;> simp [rows,pderiv_map,map_eval,hp]

lemma triangle_rows (d : ℕ) (a b c z w : L) :
    rows (triangle L d) a b c z w =
    ![graph a b c z w ^ d - 1 + z*w*(z+w-1),
      w*(z+w-1)+z*w + b*(d * graph a b c z w ^ (d-1)),
      z*(z+w-1)+z*w + c*(d * graph a b c z w ^ (d-1))] := by
  ext i
  fin_cases i <;> simp [rows,triangle] <;> ring
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
abbrev Marks (d : ℕ) := Fin d × Fin 3 × Fin 3
abbrev MarkRing (k : Type) [Field k] (d : ℕ) := SystemRing (Monom4 d) (Marks d) k

variable {d : ℕ} {S : Type} [CommRing S]

def conditions (F : MvPolynomial (Fin 4) S) (x : Marks d → S) (t : Marks d) : S :=
  rows F (x (t.1,0,0)) (x (t.1,1,0)) (x (t.1,2,0))
    (x (t.1,t.2.1,1)) (x (t.1,t.2.1,2)) t.2.2

def system (k : Type) [Field k] (d : ℕ) (t : Marks d) : MarkRing k d :=
  conditions (form (d := d) (fun i => X (Sum.inl i))) (fun j => X (Sum.inr j)) t

def vertices (s : Fin d → S) (t : Marks d) : S :=
  ![![s t.1,0,0],![0,1,0],![0,0,1]] t.2.1 t.2.2

lemma system_map {k : Type} [Field k] (f : MarkRing k d →+* S) (t : Marks d) :
    f (system k d t) =
      conditions (form (d := d) (fun i => f (X (Sum.inl i)))) (fun j => f (X (Sum.inr j))) t := by
  unfold system conditions
  rw [rows_map,form_map]

lemma conditions_map {T : Type} [CommRing T] (f : S →+* T) (F : MvPolynomial (Fin 4) S)
    (x : Marks d → S) (t) :
    f (conditions F x t) = conditions (MvPolynomial.map f F) (f ∘ x) t :=
  rows_map _ _ _ _ _ _ _ _

lemma vertices_sol (s : Fin d → S) (hs : ∀ i, s i ^ d = 1) (t : Marks d) :
    conditions (triangle S d) (vertices s) t = 0 := by
  rcases t with ⟨i,j,r⟩
  unfold conditions
  rw [triangle_rows]
  fin_cases j <;> fin_cases r <;> simp [vertices,graph,hs]

lemma freeze_system {k L : Type} [Field k] [Field L] [Algebra k L] (hd : 3 ≤ d) (t : Marks d) :
    freeze k (Marks d) (special L d) (system k d t) =
      conditions (triangle (MvPolynomial (Marks d) L) d) X t := by
  rw [system_map]
  simp only [freeze,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr]
  rw [form_special C hd]

lemma system_sol {k L : Type} [Field k] [Field L] [Algebra k L]
    (hd : 3 ≤ d) (s : Fin d → L) (hs : ∀ i, s i ^ d = 1) (t : Marks d) :
    ((eval₂Hom (RingHom.id L) (vertices s)).comp (freeze k (Marks d) (special L d))) (system k d t) = 0 := by
  rw [RingHom.comp_apply,freeze_system hd,conditions_map]
  simpa [triangle,Function.comp_def] using vertices_sol s hs t
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {d : ℕ} {L : Type} [Field L] [CharZero L]

lemma motion_zero (hd : 3 ≤ d) (s : Fin d → L) (hs : ∀ i, s i ^ d = 1)
    (v : Marks d → L)
    (h : ∀ t : Marks d, directional (vertices s) v
      (conditions (triangle (MvPolynomial (Marks d) L) d) X t) = 0) : v = 0 := by
  funext t
  rcases t with ⟨i,j,r⟩
  have hd' : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs' : s i ≠ 0 := by
    intro he
    have hroot := hs i
    rw [he,zero_pow (by omega : d ≠ 0)] at hroot
    exact zero_ne_one hroot
  have he (j r : Fin 3) := h (i,j,r)
  simp only [conditions,triangle_rows,graph] at he
  have ha := he 0 0
  have hb := he 1 0
  have hc := he 2 0
  simp [var_add,var_sub,var_pow,var_mul,var_X,var_one,vertices,hs',hd'] at ha hb hc
  have h1 := he 0 1
  have h2 := he 0 2
  have h3 := he 1 1
  have h4 := he 1 2
  have h5 := he 2 1
  have h6 := he 2 2
  simp [var_add,var_sub,var_pow,var_mul,var_X,var_one,vertices] at h1 h2 h3 h4 h5 h6
  simp [ha] at hb hc
  simp [hb,hc] at h1 h2 h3 h4 h5 h6
  simp [h3,h6] at h4 h5
  change v (i,j,r) = 0
  fin_cases j <;> fin_cases r <;> assumption

lemma system_regular {k : Type} [Field k] [Algebra k L] (hd : 3 ≤ d)
    (s : Fin d → L) (hs : ∀ i, s i ^ d = 1) :
    ((eval₂Hom (RingHom.id L) (vertices s)).comp (freeze k (Marks d) (special L d))) (jac (system k d)).det ≠ 0 := by
  apply jac_test
  intro v hv
  simp only [freeze_system hd] at hv
  exact motion_zero hd s hs v hv
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {d : ℕ} {k L : Type} [Field k] [Field L]

def distinctMarks (x : Marks d → L) : Prop :=
  (∀ i, x (i,0,1) ≠ x (i,1,1) ∧ x (i,0,2) ≠ x (i,2,2) ∧ x (i,1,1) ≠ x (i,2,1)) ∧
  Function.Injective (fun i => x (i,0,0))

def differences (k : Type) [Field k] (d : ℕ) : MarkRing k d :=
  let x := fun t : Marks d => (X (Sum.inr t) : MarkRing k d)
  (∏ i : Fin d, (x (i,0,1) - x (i,1,1)) * ((x (i,0,2) - x (i,2,2)) * (x (i,1,1) - x (i,2,1)))) *
  ∏ i : Fin d, ∏ j : Fin d, if i = j then 1 else x (i,0,0) - x (j,0,0)

lemma differences_ne (f : MarkRing k d →+* L) :
    f (differences k d) ≠ 0 ↔ distinctMarks (fun i => f (X (Sum.inr i))) := by
  simp only [differences,map_mul,map_prod,apply_ite f,map_one,map_sub,mul_ne_zero_iff,
    Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const,sub_ne_zero,distinctMarks]
  refine and_congr_right fun _ => ⟨fun h i j he => ?_,fun h i j => ?_⟩
  · by_contra hn
    exact h i j (by rw [if_neg hn,sub_eq_zero];exact he)
  · split
    · exact one_ne_zero
    · rename_i hn
      exact sub_ne_zero.mpr fun he => hn (h he)

lemma vertices_distinct [Algebra k L] (s : Fin d → L) (hi : Function.Injective s) :
    ((eval₂Hom (RingHom.id L) (vertices s)).comp (freeze k (Marks d) (special L d)))
      (differences k d) ≠ 0 := by
  rw [differences_ne]
  simp [distinctMarks,freeze,vertices,hi]

lemma root_list (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (hd : 3 ≤ d) :
    ∃ s : Fin d → L, Function.Injective s ∧ ∀ i, s i ^ d = 1 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L d
  refine ⟨fun i => ζ ^ i.val,fun i j he => Fin.ext (hζ.pow_inj i.isLt j.isLt he),fun i => ?_⟩
  rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]

lemma lift_marks (k : Type) [Field k] [CharZero k] (hd : 3 ≤ d) :
    ∃ x : Marks d → AlgebraicClosure (GenericSurfaceField k d), distinctMarks x ∧
      ∀ t, conditions (genericSurfaceBar k d) x t = 0 := by
  obtain ⟨s,hi,hs⟩ := root_list (AlgebraicClosure k) hd
  obtain ⟨g,hg,hn,hc⟩ := implicit_lift (system k d) _ (system_sol hd s hs)
    (system_regular hd s hs) _ (vertices_distinct s hi)
  refine ⟨fun i => g (X (Sum.inr i)),(differences_ne _).mp hn,fun t => ?_⟩
  have he : genericSurfaceBar k d = form (genericCoeff (Monom4 d) k) := form_map _ _
  rw [he]
  specialize hg t
  rw [system_map] at hg
  simp only [hc] at hg
  exact hg
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {d : ℕ} {L : Type} [Field L]

lemma form_hom (c : Monom4 d → L) : (form c).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i _
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_four]
  exact i.property

lemma normalized_inj (i : Fin 4) {v w : Fin 4 → L} (hv : v ≠ 0) (hw : w ≠ 0)
    (h₁ : v i = 1) (h₂ : w i = 1)
    (h : Projectivization.mk L v hv = Projectivization.mk L w hw) : v = w := by
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' L _ _ hv hw).mp h
  have he := congrFun ha i
  rw [Pi.smul_apply,smul_eq_mul,h₁,h₂,mul_one] at he
  rw [he,one_smul] at ha
  exact ha.symm

lemma plane_ne (a b c : L) : ![1,-a,-b,-c] ≠ (0 : Fin 4 → L) :=
  fun h => one_ne_zero (congrFun h 0 : (1 : L) = 0)

lemma point_ne (x z w : L) : ![x,1,z,w] ≠ (0 : Fin 4 → L) :=
  fun h => one_ne_zero (congrFun h 1 : (1 : L) = 0)

def sectionPlane (a b c : L) : ProjPlane L := Projectivization.mk L _ (plane_ne a b c)
def sectionPoint (a b c z w : L) : ProjPoint L :=
  Projectivization.mk L _ (point_ne (graph a b c z w) z w)

lemma tangent_rows {F : MvPolynomial (Fin 4) L} (hf : F.IsHomogeneous d)
    (a b c z w : L) (hr : ∀ r, rows F a b c z w r = 0) :
    IsTangentAt F (sectionPlane a b c) (sectionPoint a b c z w) := by
  let p := ![graph a b c z w,1,z,w]
  let g := fun i => eval p (pderiv i F)
  have h₀ : eval p F = 0 := hr 0
  have h₂ : g 2 + b * g 0 = 0 := hr 1
  have h₃ : g 3 + c * g 0 = 0 := hr 2
  have he : ∑ i, p i * g i = 0 := by
    have hh := congrArg (eval p) hf.sum_X_mul_pderiv
    simpa [map_sum,h₀,g] using hh
  rw [Fin.sum_univ_four] at he
  change (a+b*z+c*w)*g 0+1*g 1+z*g 2+w*g 3 = 0 at he
  refine ⟨_,p,plane_ne a b c,point_ne _ _ _,rfl,rfl,?_,h₀,g 0,?_⟩
  · simp [Fin.sum_univ_four,p,graph];ring
  intro i
  change g i = g 0 * ![1,-a,-b,-c] i
  fin_cases i
  · exact (mul_one _).symm
  · change g 1 = g 0 * -a
    linear_combination he - z*h₂ - w*h₃
  · change g 2 = g 0 * -b
    linear_combination h₂
  · change g 3 = g 0 * -c
    linear_combination h₃
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {d : ℕ} {L : Type} [Field L]

lemma marked_tritangent {F : MvPolynomial (Fin 4) L} (hf : F.IsHomogeneous d)
    (x : Marks d → L) (hx : distinctMarks x) (he : ∀ t, conditions F x t = 0)
    (i : Fin d) : IsTritangentPlane F (sectionPlane (x (i,0,0)) (x (i,1,0)) (x (i,2,0))) := by
  let a := x (i,0,0)
  let b := x (i,1,0)
  let c := x (i,2,0)
  let z := fun j => x (i,j,1)
  let w := fun j => x (i,j,2)
  let p := fun j => sectionPoint a b c (z j) (w j)
  have ht (j) : IsTangentAt F (sectionPlane a b c) (p j) :=
    tangent_rows hf _ _ _ _ _ (fun r => he (i,j,r))
  have hp (j l) (h : p j = p l) : z j = z l ∧ w j = w l := by
    have h' := normalized_inj 1 (point_ne (graph a b c (z j) (w j)) (z j) (w j))
      (point_ne (graph a b c (z l) (w l)) (z l) (w l)) rfl rfl h
    exact ⟨congrFun h' 2,congrFun h' 3⟩
  obtain ⟨h₁,h₂,h₃⟩ := hx.1 i
  exact ⟨p 0,p 1,p 2,fun h => h₁ (hp _ _ h).1,fun h => h₂ (hp _ _ h).2,
    fun h => h₃ (hp _ _ h).1,ht 0,ht 1,ht 2⟩

theorem tritangent_lower (k : Type) [Field k] [CharZero k] (d : ℕ) (hd : 3 ≤ d) :
    ∃ P : Fin d → TritangentPlanes k d, Function.Injective P := by
  obtain ⟨x,hx,he⟩ := lift_marks k hd
  have hf : (genericSurfaceBar k d).IsHomogeneous d := by
    rw [show genericSurfaceBar k d = form (genericCoeff (Monom4 d) k) from form_map _ _]
    exact form_hom _
  refine ⟨fun i => ⟨_,marked_tritangent hf x hx he i⟩,?_⟩
  intro i j h
  have h' := normalized_inj 0 (plane_ne (x (i,0,0)) (x (i,1,0)) (x (i,2,0)))
    (plane_ne (x (j,0,0)) (x (j,1,0)) (x (j,2,0))) rfl rfl (congrArg Subtype.val h)
  exact hx.2 (neg_injective (congrFun h' 1))
end Tri
end

theorem OMA.solution : OMA.R_mo_330708_R1.H2 := by
  intro k _ _ d hd
  exact Tri.tritangent_lower k d (by omega)
