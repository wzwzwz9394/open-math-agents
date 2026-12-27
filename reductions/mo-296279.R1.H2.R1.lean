import OMAReductions.R_mo_296279_R1

/-!
# Stable algebras of three-variable Keller maps

Credit: @PythonProgrammer77. This builds on the reduction of @UlteriorAI,
whose differentiation lemmas are adapted below. I thank @alinamuliak for
notes on the rank split and the idea of specializing along a fixed coordinate.

First prove the gluing of plane inverses over the original field.
Next determine the stable algebra in rank one and its relative algebraic
closure in all ranks. The weighted degree argument excludes any rank-one
generator expressed in a pair of polynomial coordinates. In rank two we
prove factorial closure via relative logarithmic differentiation.
-/

namespace OMA.R_mo_296279_R1_H2_R1

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial Module
variable {k : Type} [Field k]

lemma box_independent (m : ℕ) :
    LinearIndependent k (fun i : Fin (m+1) × Fin (m+1) =>
      (X 0 : MvPolynomial (Fin 2) k) ^ i.1.val * X 1 ^ i.2.val) := by
  let e (i : Fin (m+1) × Fin (m+1)) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 i.1.val + Finsupp.single 1 i.2.val
  have he : Function.Injective e := by
    intro i j h
    apply Prod.ext
    · exact Fin.ext (by simpa [e] using DFunLike.congr_fun h 0)
    · exact Fin.ext (by simpa [e] using DFunLike.congr_fun h 1)
  have h := (basisMonomials (Fin 2) k).linearIndependent.comp e he
  simpa only [Function.comp_def,coe_basisMonomials,e,X_pow_eq_monomial,monomial_mul,one_mul] using h

lemma implicit_equation (f : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k)
    (d : ℕ) (hd : ∀ i, (f (X i)).natDegree ≤ d) :
    ∃ p : MvPolynomial (Fin 2) k, p ≠ 0 ∧ p.totalDegree ≤ 4*d+2 ∧ f p = 0 := by
  let m := 2*d+1
  let n := 2*m*d+1
  let ι := Fin (m+1) × Fin (m+1)
  let v (i : ι) : MvPolynomial (Fin 2) k := X 0 ^ i.1.val * X 1 ^ i.2.val
  have h (i : ι) : f (v i) ∈ Polynomial.degreeLT k n := by
    rw [Polynomial.mem_degreeLT]
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    apply WithBot.coe_lt_coe.mpr
    unfold v
    rw [map_mul,map_pow,map_pow]
    have h₁ := Nat.mul_le_mul (Nat.lt_succ_iff.mp i.1.isLt) (hd 0)
    have h₂ := Nat.mul_le_mul (Nat.lt_succ_iff.mp i.2.isLt) (hd 1)
    apply lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_pow_le.trans h₁) (Polynomial.natDegree_pow_le.trans h₂)))
    change m*d + m*d < 2*m*d+1
    nlinarith
  let w (i : ι) : Polynomial.degreeLT k n := ⟨_,h i⟩
  have hw : ¬ LinearIndependent k w := by
    intro h'
    have hh := h'.fintype_card_le_finrank
    rw [(Polynomial.degreeLTEquiv k n).finrank_eq,finrank_pi,Fintype.card_fin] at hh
    simp only [ι,Fintype.card_prod,Fintype.card_fin,m,n] at hh
    nlinarith
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hw
  refine ⟨∑ j, a j • v j,?_,?_,?_⟩
  · intro hz
    exact hi (Fintype.linearIndependent_iff.mp (box_independent m) a hz i)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X_pow,totalDegree_X_pow]
    have h₁ := j.1.isLt
    have h₂ := j.2.isLt
    unfold m at h₁ h₂
    omega
  · have he := congrArg (Polynomial.degreeLT k n).subtype ha
    simp only [map_sum,map_smul,map_zero] at he ⊢
    exact he
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k]

lemma axis_kernel (i : Fin 2) (p : MvPolynomial (Fin 2) k)
    (hp : (aeval (R := k) (fun j : Fin 2 => if j = i then 0 else Polynomial.X (R := k))) p = 0) : X i ∣ p := by
  let e : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k :=
    Polynomial.aeval (X (if i = 0 then 1 else 0))
  let r := e.comp ((aeval (R := k) (fun j : Fin 2 => if j = i then 0 else Polynomial.X (R := k))))
  have hd (j : Fin 2) : (X i : MvPolynomial (Fin 2) k) ∣ X j - r (X j) := by
    fin_cases i <;> fin_cases j <;> simp [r,e]
  have h : X i ∣ p - r p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => rw [show r (C a) = C a from r.commutes a,sub_self];exact dvd_zero _
    | add p q ha hb =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add ha hb
    | mul_X p j h =>
      rw [map_mul,show p * X j - r p * r (X j) =
        p * (X j - r (X j)) + (p - r p) * r (X j) by ring]
      exact dvd_add (dvd_mul_of_dvd_right (hd j) _) (dvd_mul_of_dvd_left h _)
  rwa [show r p = 0 from (congrArg e hp).trans (map_zero e),sub_zero] at h

lemma degree_of_plane_inverse
    (f : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) (hf : Function.Bijective f)
    (i : Fin 2) (d : ℕ) (hd : ∀ j, ((aeval (R := k) (fun j : Fin 2 => if j = i then 0 else Polynomial.X (R := k))) (f (X j))).natDegree ≤ d) :
    ∃ q : MvPolynomial (Fin 2) k, q.totalDegree ≤ 4*d+2 ∧ f q = X i := by
  obtain ⟨p,hp,hdeg,h⟩ := implicit_equation (((aeval (R := k) (fun j : Fin 2 => if j = i then 0 else Polynomial.X (R := k)))).comp f) d (by intro j;rw [AlgHom.comp_apply];exact hd j)
  obtain ⟨b,hb⟩ := axis_kernel i (f p) (by rw [AlgHom.comp_apply] at h;exact h)
  obtain ⟨r,rfl⟩ := hf.surjective b
  obtain ⟨q,hq⟩ := hf.surjective (X i)
  have he : p = q*r := hf.injective (by rw [hb,map_mul,hq])
  rw [he] at hdeg hp
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)] at hdeg
  exact ⟨q,by omega,hq⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k]

lemma slice_X (c : k) (i : Fin 2) : (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (X i.succ) = X i := by
  fin_cases i <;> simp [Matrix.cons_val_two]

lemma slice_partial (c : k) (i : Fin 2) (p : MvPolynomial (Fin 3) k) :
    pderiv i ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p) = (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv i.succ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a j ha =>
    rw [map_mul,pderiv_mul,ha,pderiv_mul,map_add,map_mul,map_mul]
    have e : pderiv i ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (X j)) = (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv i.succ (X j)) := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_two]
    rw [e]

lemma slice_separate [Infinite k] (p : MvPolynomial (Fin 3) k)
    (h : ∀ c, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p = 0) : p = 0 := by
  apply MvPolynomial.funext
  intro x
  let e : MvPolynomial (Fin 2) k →ₐ[k] k := aeval ![x 1,x 2]
  have he : e.comp ((aeval (R := k) (![C (x 0),X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k))) = aeval x := by
    ext j
    fin_cases j <;> simp [e,Matrix.cons_val_two]
  rw [map_zero,← aeval_eq_eval,← he,AlgHom.comp_apply,h,map_zero]

lemma slice_bound (p : MvPolynomial (Fin 3) k) :
    ∃ d : ℕ, ∀ c : k, ∀ i : Fin 2, ((aeval (R := k) (fun j : Fin 2 => if j = i then 0 else Polynomial.X (R := k))) ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p)).natDegree ≤ d := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,fun c i => ?_⟩
    simp
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max d b,fun c i => ?_⟩
    rw [map_add,map_add]
    exact Polynomial.natDegree_add_le _ _ |>.trans (max_le_max (hd c i) (hb c i))
  | mul_X p j hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,fun c i => ?_⟩
    rw [map_mul,map_mul]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hd c i) ?_)
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_two]

lemma plane_inverse (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (h : ∀ c, Function.Bijective ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))))) :
    ∃ N, ∀ c : k, ∀ i : Fin 2, ∃ q : MvPolynomial (Fin 2) k,
      q.totalDegree ≤ N ∧ (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) q = X i := by
  obtain ⟨d,hd⟩ := slice_bound (f (X 1))
  obtain ⟨b,hb⟩ := slice_bound (f (X 2))
  refine ⟨4 * max d b + 2,fun c i => degree_of_plane_inverse _ (h c) i _ ?_⟩
  intro j
  rw [aeval_X]
  fin_cases j
  · exact le_max_of_le_left (hd c i)
  · exact le_max_of_le_right (hb c i)
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k]

lemma lift_constant (p : MvPolynomial (Fin 2) k) :
    ∃ q : MvPolynomial (Fin 3) k, ∀ c : k, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) q = p := by
  let h : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval fun i => X i.succ
  refine ⟨h p,fun c => ?_⟩
  have e : ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k))).comp h = AlgHom.id _ _ := by
    ext j
    unfold h
    rw [AlgHom.comp_apply,aeval_X,slice_X]
    rfl
  exact DFunLike.congr_fun e p

lemma lift_linear (p : MvPolynomial (Fin 3) k)
    (L : MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k) :
    ∃ q : MvPolynomial (Fin 3) k, ∀ c : k, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) q = L ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p) := by
  induction p using MvPolynomial.induction_on generalizing L with
  | C a =>
    obtain ⟨q,h⟩ := lift_constant (L (C a))
    exact ⟨q,fun c => (h c).trans (congrArg L (((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k))).commutes a).symm)⟩
  | add p r hp hr =>
    obtain ⟨q,hq⟩ := hp L
    obtain ⟨s,hs⟩ := hr L
    exact ⟨q+s,fun c => by rw [map_add,hq,hs,map_add,map_add]⟩
  | mul_X p j hp =>
    cases j using Fin.cases with
    | zero =>
      obtain ⟨q,hq⟩ := hp L
      refine ⟨X 0 * q,fun c => ?_⟩
      rw [map_mul,map_mul,hq,show (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (X 0) = C c by simp,mul_comm _ (C c),
        ← smul_eq_C_mul,← smul_eq_C_mul,map_smul]
    | succ i =>
      obtain ⟨q,hq⟩ := hp (L.comp (LinearMap.mulRight k (X i)))
      exact ⟨q,fun c => by rw [hq,map_mul,slice_X];rfl⟩

lemma slice_comp (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hx : f (X 0) = X 0) (p : MvPolynomial (Fin 3) k) (c : k) :
    (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f p) = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p) := by
  have e : ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k))).comp f = ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ))))).comp ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k))) := by
    ext j
    rw [AlgHom.comp_apply,AlgHom.comp_apply]
    cases j using Fin.cases with
    | zero => rw [hx];simp
    | succ i => rw [slice_X,aeval_X]
  exact DFunLike.congr_fun e p

end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-296279.R1.lean (via LTS Wiki)
-- @UlteriorAI, chain rule and differentiation lemmas.
lemma pderiv_algHom {k : Type} [Field k] {n : ℕ}
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (p : MvPolynomial (Fin n) k) (i : Fin n) :
    pderiv i (f p) = ∑ j : Fin n, pderiv i (f (X j)) * f (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show f (C a) = C a from f.commutes a]
    simp
  | add p q hp hq =>
    simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, hp, map_add, mul_add, ← mul_assoc,
      ← Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    trans ∑ l : Fin n, if l = j then f p * pderiv i (f (X j)) else 0
    · simp
    · apply Finset.sum_congr rfl
      intro l _
      by_cases h : l = j
      · subst l
        simp [mul_comm]
      · simp [h, pderiv_X_of_ne (Ne.symm h)]

lemma totalDegree_pderiv_lt {k : Type} [Field k] {n : ℕ}
    {p : MvPolynomial (Fin n) k} {i : Fin n} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun d : Fin n →₀ ℕ => d.sum fun _ e => e)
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

lemma eq_constant_of_pderiv_zero {k : Type} [Field k] [CharZero k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (h : ∀ i, pderiv i p = 0) :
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

variable {k : Type} [Field k] [CharZero k]

lemma recover_partials :
    ∃ L M : MvPolynomial (Fin 2) k →ₗ[k] MvPolynomial (Fin 2) k,
      ∀ p, L (pderiv 0 p) + M (pderiv 1 p) + C (coeff 0 p) = p := by
  let P := MvPolynomial (Fin 2) k
  let d : P →ₗ[k] (P × P) × k :=
    ((pderiv 0).toLinearMap.prod (pderiv 1).toLinearMap).prod
      (aeval (0 : Fin 2 → k)).toLinearMap
  have he (p : P) : d p = ((pderiv 0 p,pderiv 1 p),coeff 0 p) := by
    change ((_,_),aeval _ _) = _
    rw [aeval_eq_eval,eval_zero,constantCoeff_eq]
    rfl
  have h : LinearMap.ker d = ⊥ := by
    rw [LinearMap.ker_eq_bot,injective_iff_map_eq_zero]
    intro p hp
    rw [he] at hp
    have hz : coeff 0 p = 0 := congrArg Prod.snd hp
    have hd : ∀ i, pderiv i p = 0 := by
      intro i
      fin_cases i
      · exact congrArg (fun v => v.1.1) hp
      · exact congrArg (fun v => v.1.2) hp
    exact (eq_constant_of_pderiv_zero p hd).trans (by rw [hz,map_zero])
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective d h
  let U := LinearMap.inl k (P × P) k
  refine ⟨g.comp (U.comp (LinearMap.inl k P P)),g.comp (U.comp (LinearMap.inr k P P)),?_⟩
  intro p
  have h' (q : P) : g (d q) = q := DFunLike.congr_fun hg q
  rw [← h' (C (coeff 0 p)),LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,← map_add,← map_add]
  refine Eq.trans (congrArg g ?_) (h' p)
  simp [U,he]
  apply Prod.ext <;> simp
  · exact add_zero _
  · exact zero_add _
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] [CharZero k]

lemma recover_slices (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hx : f (X 0) = X 0) (p : MvPolynomial (Fin 3) k)
    (u : k → MvPolynomial (Fin 2) k)
    (hp : ∀ c, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (u c))
    (hd : ∀ i, ∃ q : MvPolynomial (Fin 3) k, ∀ c, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) q = pderiv i (u c)) :
    ∃ q : MvPolynomial (Fin 3) k, ∀ c, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) q = u c := by
  obtain ⟨L,M,h⟩ := recover_partials (k := k)
  obtain ⟨q₀,h₀⟩ := hd 0
  obtain ⟨q₁,h₁⟩ := hd 1
  obtain ⟨s,hs⟩ := lift_linear q₀ L
  obtain ⟨t,ht⟩ := lift_linear q₁ M
  let r := s+t
  have e (c : k) : (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) r + C (coeff 0 (u c)) = u c := by
    rw [show r = s+t from rfl,map_add,hs,ht,h₀,h₁,h]
  refine ⟨r+(p-f r),fun c => ?_⟩
  rw [map_add,map_sub,hp,slice_comp f hx]
  have he : (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (u c) - (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) r) = C (coeff 0 (u c)) := by
    rw [← map_sub,sub_eq_iff_eq_add.mpr ((e c).symm.trans (add_comm _ _))]
    exact ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ))))).commutes _
  rw [he,e]

lemma glue_slices (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hx : f (X 0) = X 0)
    (hd : ∀ (p : MvPolynomial (Fin 3) k) (i : Fin 2), ∃ r : MvPolynomial (Fin 3) k,
      ∀ c : k, ∀ w : MvPolynomial (Fin 2) k, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) w →
        (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) r = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv i w))
    (N : ℕ) (p : MvPolynomial (Fin 3) k) (u : k → MvPolynomial (Fin 2) k)
    (hp : ∀ c, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (u c)) (hu : ∀ c, (u c).totalDegree < N) :
    ∃ q : MvPolynomial (Fin 3) k, ∀ c, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) q = u c := by
  induction N generalizing p u with
  | zero => exact absurd (hu 0) (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases hn : n = 0
    · refine ⟨p,fun c => ?_⟩
      have hz : u c = C (coeff 0 (u c)) := by
        apply eq_constant_of_pderiv_zero
        intro i
        by_contra h
        have := totalDegree_pderiv_lt h
        have := hu c
        omega
      rw [hp,hz]
      exact ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ))))).commutes _
    refine recover_slices f hx p u hp fun i => ?_
    obtain ⟨r,hr⟩ := hd p i
    refine ih r (fun c => pderiv i (u c)) (fun c => hr c _ (hp c)) ?_
    intro c
    by_cases he : pderiv i (u c) = 0
    · rw [he,totalDegree_zero];omega
    exact lt_of_lt_of_le (totalDegree_pderiv_lt he) (Nat.le_of_lt_succ (hu c))

lemma surjective_from_slices (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hx : f (X 0) = X 0)
    (hd : ∀ (p : MvPolynomial (Fin 3) k) (i : Fin 2), ∃ r : MvPolynomial (Fin 3) k,
      ∀ c : k, ∀ w : MvPolynomial (Fin 2) k, (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) w →
        (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) r = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv i w))
    (hb : ∀ c, Function.Bijective ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))))) : Function.Surjective f := by
  obtain ⟨N,hN⟩ := plane_inverse f hb
  have hs (j : Fin 3) : ∃ q, f q = X j := by
    cases j using Fin.cases with
    | zero => exact ⟨_,hx⟩
    | succ i =>
      choose u hu h using fun c => hN c i
      obtain ⟨q,hq⟩ := glue_slices f hx hd (N+1) (X i.succ) u
        (fun c => (slice_X c i).trans (h c).symm) (fun c => Nat.lt_succ_of_le (hu c))
      refine ⟨q,sub_eq_zero.mp (slice_separate _ fun c => ?_)⟩
      rw [map_sub,slice_comp f hx,hq,h,slice_X,sub_self]
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨_,f.commutes a⟩
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨_,map_add f a b⟩
  | mul_X p j hp =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,hb⟩ := hs j
    exact ⟨a*b,by rw [map_mul,hb]⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k]
variable (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)

lemma vertical_det (hx : f (X 0) = X 0) (hj : HasInvertibleJacobian f) :
    ∃ d : k, d ≠ 0 ∧ pderiv 1 (f (X 1)) * pderiv 2 (f (X 2)) -
      pderiv 1 (f (X 2)) * pderiv 2 (f (X 1)) = C d := by
  obtain ⟨d,hd,h⟩ := hj
  refine ⟨d,hd,?_⟩
  simpa [jacobianMatrix,Matrix.det_fin_three,hx] using h

lemma plane_jacobian (hx : f (X 0) = X 0) (hj : HasInvertibleJacobian f) (c : k) :
    HasInvertibleJacobian ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ))))) := by
  obtain ⟨d,hd,h⟩ := vertical_det f hx hj
  refine ⟨d,hd,?_⟩
  rw [jacobianMatrix,Matrix.det_fin_two]
  simp only [Matrix.of_apply,aeval_X,slice_partial,← map_mul,← map_sub]
  exact (congrArg ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k))) h).trans (((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k))).commutes d)

lemma plane_chain (c : k) (p : MvPolynomial (Fin 3) k) (q : MvPolynomial (Fin 2) k)
    (hp : (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) q) (i : Fin 2) :
    (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv i.succ p) =
      (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv i.succ (f (X 1))) * (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv 0 q) +
      (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv i.succ (f (X 2))) * (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv 1 q) := by
  rw [← slice_partial,hp,pderiv_algHom,Fin.sum_univ_two]
  simp only [aeval_X,slice_partial]
  rfl

lemma invert_two {R : Type} [CommRing R] (d a b c e : R) (h : d*(a*e-b*c)=1) (u v : R) :
    d * (e*(a*u+b*v) - b*(c*u+e*v)) = u ∧
    d * (a*(c*u+e*v) - c*(a*u+b*v)) = v := by
  constructor
  · linear_combination u * h
  · linear_combination v * h

lemma lift_plane_derivative (hx : f (X 0) = X 0) (hj : HasInvertibleJacobian f)
    (p : MvPolynomial (Fin 3) k) (i : Fin 2) :
    ∃ r : MvPolynomial (Fin 3) k, ∀ c : k, ∀ w : MvPolynomial (Fin 2) k,
      (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) p = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) w → (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) r = (aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv i w) := by
  obtain ⟨d,hd,h⟩ := vertical_det f hx hj
  have hv (c : k) :
      (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (C d⁻¹) *
      ((aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv 1 (f (X 1))) * (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv 2 (f (X 2))) -
        (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv 1 (f (X 2))) * (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv 2 (f (X 1)))) = 1 := by
    rw [← map_mul,← map_mul,← map_sub,h,← map_mul,← map_mul,inv_mul_cancel₀ hd,map_one,map_one]
  fin_cases i
  · refine ⟨C d⁻¹ * (pderiv 2 (f (X 2)) * pderiv 1 p - pderiv 1 (f (X 2)) * pderiv 2 p),?_⟩
    intro c w hp
    have a := plane_chain f c p w hp 0
    have b := plane_chain f c p w hp 1
    change (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv 1 p) = _ at a
    change (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv 2 p) = _ at b
    rw [map_mul,map_sub,map_mul,map_mul,a,b]
    exact (invert_two _ _ _ _ _ (hv c) ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv 0 w)) ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv 1 w))).1
  · refine ⟨C d⁻¹ * (pderiv 1 (f (X 1)) * pderiv 2 p - pderiv 2 (f (X 1)) * pderiv 1 p),?_⟩
    intro c w hp
    have a := plane_chain f c p w hp 0
    have b := plane_chain f c p w hp 1
    change (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv 1 p) = _ at a
    change (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (pderiv 2 p) = _ at b
    rw [map_mul,map_sub,map_mul,map_mul,a,b]
    exact (invert_two _ _ _ _ _ (hv c) ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv 0 w)) ((aeval (R := k) (fun i : Fin 2 => (aeval (R := k) (![C c,X 0,X 1] : Fin 3 → MvPolynomial (Fin 2) k)) (f (X i.succ)))) (pderiv 1 w))).2

theorem fixed_variable [CharZero k] (h : JacobianConjecture k 2)
    (hx : f (X 0) = X 0) (hj : HasInvertibleJacobian f) : Function.Surjective f :=
  surjective_from_slices f hx (lift_plane_derivative f hx hj)
    (fun c => h _ (plane_jacobian f hx hj c))
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma jac_unit (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    HasInvertibleJacobian f ↔ IsUnit (jacobianMatrix f).det := by
  simp only [HasInvertibleJacobian,MvPolynomial.isUnit_iff_eq_C_of_isReduced,isUnit_iff_ne_zero]

lemma jac_comp (f g : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    (jacobianMatrix (f.comp g)).det =
    (jacobianMatrix f).det * f (jacobianMatrix g).det := by
  have he : jacobianMatrix (f.comp g) = jacobianMatrix f *
      f.toRingHom.mapMatrix (jacobianMatrix g) := by
    apply Matrix.ext;intro i j
    exact pderiv_algHom f (g (X j)) i
  rw [he,Matrix.det_mul,← RingHom.map_det f.toRingHom]
  rfl

lemma keller_comp (f g : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : HasInvertibleJacobian f) (hg : HasInvertibleJacobian g) :
    HasInvertibleJacobian (f.comp g) := by
  rw [jac_unit,jac_comp]
  exact ((jac_unit f).mp hf).mul (((jac_unit g).mp hg).map f)

lemma keller_equiv (e : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) :
    HasInvertibleJacobian e.toAlgHom := by
  have hh : jacobianMatrix (e.toAlgHom.comp e.symm.toAlgHom) = 1 := by
    apply Matrix.ext;intro i j
    by_cases h : j = i
    · subst j
      simp [jacobianMatrix]
    · simp [jacobianMatrix,h,Ne.symm h]
  rw [jac_unit]
  have hu : IsUnit (jacobianMatrix (e.toAlgHom.comp e.symm.toAlgHom)).det := by
    rw [hh,Matrix.det_one];exact isUnit_one
  rw [jac_comp] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma surj_variables (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hs : ∀ i, ∃ q, f q = X i) : Function.Surjective f := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨_,f.commutes a⟩
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨_,map_add f a b⟩
  | mul_X p j hp =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,hb⟩ := hs j
    exact ⟨a*b,by rw [map_mul,hb]⟩

lemma affine_first [CharZero k] (h : JacobianConjecture k 2)
    (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hj : HasInvertibleJacobian f)
    (a b : k) (ha : a ≠ 0) (hx : f (X 0) = C a * X 0 + C b) :
    Function.Surjective f := by
  let g : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval ![C a⁻¹ * (X 0 - C b), X 1, X 2]
  have hg : HasInvertibleJacobian g := by
    refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
    simp [g,jacobianMatrix,Matrix.det_fin_three,Matrix.cons_val_two]
  have he : f.comp g (X 0) = X 0 := by
    rw [AlgHom.comp_apply]
    unfold g
    simp only [aeval_X,Matrix.cons_val_zero,map_mul,map_sub,hx,
      show f (C a⁻¹) = C a⁻¹ from f.commutes _,show f (C b) = C b from f.commutes _]
    rw [add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  intro p
  obtain ⟨q,hq⟩ := fixed_variable _ h he (keller_comp _ _ hj hg) p
  exact ⟨g q,hq⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] [CharZero k]

/-- The distinguished coordinate can be taken in any polynomial coordinate system. -/
theorem affine_coordinate (h : JacobianConjecture k 2)
    (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hj : HasInvertibleJacobian f)
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (a b : k) (ha : a ≠ 0) (hx : f (e (X 0)) = C a * e (X 0) + C b) :
    Function.Surjective f := by
  let g := e.symm.toAlgHom.comp (f.comp e.toAlgHom)
  have hg : HasInvertibleJacobian g :=
    keller_comp _ _ (keller_equiv e.symm) (keller_comp _ _ hj (keller_equiv e))
  have he : g (X 0) = C a * X 0 + C b := by
    change e.symm (f (e (X 0))) = _
    rw [hx,map_add,map_mul,e.symm_apply_apply,
      show e.symm (C a) = C a from e.symm.commutes a,
      show e.symm (C b) = C b from e.symm.commutes b]
  intro p
  obtain ⟨q,hq⟩ := affine_first h g hg a b ha he (e.symm p)
  exact ⟨e q,e.symm.injective hq⟩
end StableImage
end

noncomputable section
namespace StableImage
open IntermediateField Module
open scoped IntermediateField
variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]

lemma degree_tower (h : F →ₐ[k] E) (x : F) :
    finrank k⟮h x⟯ E = finrank k⟮x⟯ F * finrank h.fieldRange E := by
  have hu : k⟮h x⟯ ≤ h.fieldRange := adjoin_simple_le_iff.mpr ⟨x,rfl⟩
  rw [← relfinrank_mul_finrank_top hu]
  have he := relfinrank_map_map k⟮x⟯ ⊤ h
  rw [adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map,relfinrank_top_right] at he
  rw [he]

lemma degree_stable (h : F →ₐ[k] E) (e : F ≃ₐ[k] F) (x : F) :
    finrank k⟮h (e x)⟯ E = finrank k⟮h x⟯ E := by
  have he := relfinrank_map_map k⟮x⟯ ⊤ e.toAlgHom
  rw [adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map,
    AlgHom.fieldRange_eq_top.mpr e.surjective,relfinrank_top_right,relfinrank_top_right] at he
  rw [degree_tower,degree_tower]
  exact congrArg (· * finrank h.fieldRange E) he

variable {A : Type} [CommRing A] [IsDomain A] [Algebra k A]

lemma stable_degree (g : A →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (e : A ≃ₐ[k] A) (x : A) : (g (e x)).natDegree = (g x).natDegree := by
  let F := FractionRing A
  let v := (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).comp g
  have hv : Function.Injective v :=
    (IsFractionRing.injective (Polynomial k) (RatFunc k)).comp hg
  let h : F →ₐ[k] RatFunc k := IsFractionRing.liftAlgHom hv
  let a : F ≃ₐ[k] F := IsFractionRing.algEquivOfAlgEquiv e
  have hh (u : A) : h (algebraMap A F u) = algebraMap (Polynomial k) (RatFunc k) (g u) := by
    rw [show h = IsFractionRing.liftAlgHom hv from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  have he : a (algebraMap A F x) = algebraMap A F (e x) :=
    IsFractionRing.algEquivOfAlgEquiv_algebraMap _ _
  have hs := degree_stable h a (algebraMap A F x)
  rw [he,hh,hh,RatFunc.finrank_eq_max_natDegree,RatFunc.finrank_eq_max_natDegree] at hs
  simpa only [RatFunc.num_algebraMap,RatFunc.denom_algebraMap,Polynomial.natDegree_one,
    Nat.max_zero] using hs
end StableImage
end

noncomputable section
namespace StableImage
open Polynomial
variable {k : Type} [Field k] {A : Type} [CommRing A] [IsDomain A] [Algebra k A]

lemma degree_cancel (u v : Polynomial k) (hu : u.natDegree ≠ 0)
    (h : v.natDegree = u.natDegree) :
    ∃ c : k, c ≠ 0 ∧ (v - C c * u).natDegree < u.natDegree := by
  have hu' : u ≠ 0 := by rintro rfl;exact hu natDegree_zero
  have hv' : v ≠ 0 := by rintro rfl;exact hu (h.symm.trans natDegree_zero)
  let c := v.leadingCoeff / u.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hv') (leadingCoeff_ne_zero.mpr hu')
  refine ⟨c,hc,?_⟩
  have he : (v - C c * u).natDegree ≤ u.natDegree :=
    (natDegree_sub_le _ _).trans (max_le h.le (natDegree_C_mul_le c u))
  refine lt_of_le_of_ne he fun hd => ?_
  have hz : (v - C c * u).leadingCoeff = 0 := by
    rw [leadingCoeff,hd,coeff_sub,coeff_C_mul,← leadingCoeff,← h,← leadingCoeff]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hu')).symm
  exact hu (hd.symm.trans (by rw [leadingCoeff_eq_zero.mp hz,natDegree_zero]))

end StableImage
end

noncomputable section
namespace StableImage
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma stable_ring (f : A →ₐ[k] A) (hf : Function.Injective f) :
    ∃ (S : Subalgebra k A) (e : S ≃ₐ[k] S),
      (∀ x : S, (e x : A) = f x) ∧ (∀ x, x ∈ S ↔ ∀ n : ℕ, ∃ y, (⇑f)^[n] y = x) := by
  let S : Subalgebra k A :=
    { carrier := {x | ∀ n : ℕ, x ∈ (f^n).range}
      zero_mem' := fun n => (f^n).range.zero_mem
      one_mem' := fun n => (f^n).range.one_mem
      add_mem' := fun ha hb n => (f^n).range.add_mem (ha n) (hb n)
      mul_mem' := fun ha hb n => (f^n).range.mul_mem (ha n) (hb n)
      algebraMap_mem' := fun a n => (f^n).range.algebraMap_mem a }
  have hs (x : A) : x ∈ S ↔ ∀ n : ℕ, ∃ y, (⇑f)^[n] y = x := by
    change (∀ n : ℕ, x ∈ (f^n).range) ↔ _
    simp only [AlgHom.mem_range,AlgHom.coe_pow]
  have h (x : S) : f x ∈ S := by
    apply (hs _).mpr
    intro n
    obtain ⟨y,hy⟩ := (hs _).mp x.property n
    exact ⟨f y,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',hy]⟩
  let u := (f.comp S.val).codRestrict S h
  have hu : Function.Bijective u := by
    refine ⟨fun x y h => Subtype.ext (hf (congrArg Subtype.val h)),?_⟩
    intro x
    obtain ⟨y,hy⟩ := (hs _).mp x.property 1
    change f y = x.val at hy
    have hm : y ∈ S := by
      apply (hs _).mpr
      intro n
      obtain ⟨z,hz⟩ := (hs _).mp x.property (n+1)
      rw [Function.iterate_succ_apply'] at hz
      exact ⟨z,hf (hz.trans hy.symm)⟩
    exact ⟨⟨y,hm⟩,Subtype.ext hy⟩
  exact ⟨S,AlgEquiv.ofBijective u hu,fun _ => rfl,hs⟩

lemma stable_sequence (f : A →ₐ[k] A) (a : ℕ → A) (h : ∀ n, f (a (n+1)) = a n) :
    ∀ n : ℕ, ∃ y, (⇑f)^[n] y = a 0 := by
  intro n
  refine ⟨a n,?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,h,ih]

open MvPolynomial
lemma line_nonconstant [Infinite k] {n : ℕ} (p : MvPolynomial (Fin n) k)
    (hp : p ∉ Set.range (C : k → MvPolynomial (Fin n) k)) :
    ∃ g : MvPolynomial (Fin n) k →ₐ[k] Polynomial k, (g p).natDegree ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v, eval v p ≠ eval 0 p := by
    by_contra! h
    exact hp ⟨eval 0 p,MvPolynomial.funext fun v => by rw [eval_C,h v]⟩
  let g : MvPolynomial (Fin n) k →ₐ[k] Polynomial k :=
    aeval fun i => Polynomial.C (v i) * Polynomial.X
  have e₁ : (Polynomial.aeval (1 : k)).comp g = aeval v := by
    ext j
    simp [g]
  have e₀ : (Polynomial.aeval (0 : k)).comp g = aeval (0 : Fin n → k) := by
    ext j
    simp [g]
  refine ⟨g,fun h => hv ?_⟩
  rw [← aeval_eq_eval,← aeval_eq_eval,← e₁,← e₀,AlgHom.comp_apply,AlgHom.comp_apply,
    Polynomial.eq_C_of_natDegree_eq_zero h,Polynomial.aeval_C,Polynomial.aeval_C]
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {n : ℕ}

lemma square_taylor (I : Ideal B) (hi : I^2 = ⊥)
    (x y : Fin n → B) (hy : ∀ i, y i ∈ I) (p : MvPolynomial (Fin n) k) :
    aeval (x+y) p = aeval x p + ∑ i, aeval x (pderiv i p) * y i := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb =>
    simp only [map_add,ha,hb,add_mul,Finset.sum_add_distrib]
    ring
  | mul_X a j h =>
    have hz : (∑ i, aeval x (pderiv i a) * y i) * y j = 0 := by
      have h₁ : (∑ i, aeval x (pderiv i a) * y i) ∈ I :=
        I.sum_mem fun i _ => I.mul_mem_left _ (hy i)
      have hm := Ideal.mul_mem_mul h₁ (hy j)
      rwa [← sq,hi,Ideal.mem_bot] at hm
    have he : ∑ i, aeval x (pderiv i (a * X j)) * y i =
        (∑ i, aeval x (pderiv i a) * y i) * x j + aeval x a * y j := by
      rw [Finset.sum_mul,← Finset.sum_ite_eq' Finset.univ j (fun i => aeval x a * y i)
        |>.trans (if_pos (Finset.mem_univ _)),← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases e : i = j
      · subst i;simp;ring
      · simp [e,pderiv_X_of_ne (Ne.symm e)];ring
    rw [he,map_mul,map_mul,h,aeval_X,aeval_X,Pi.add_apply]
    linear_combination hz

lemma square_adjust (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : HasInvertibleJacobian f) (I : Ideal B) (hi : I^2 = ⊥)
    (x w : Fin n → B) (hx : ∀ i, w i - aeval x (f (X i)) ∈ I) :
    ∃ z : Fin n → B, (∀ i, z i - x i ∈ I) ∧ ∀ i, aeval z (f (X i)) = w i := by
  let M := (jacobianMatrix f).map (aeval x)
  have hu : IsUnit M.det := by
    change IsUnit (((aeval x).toRingHom.mapMatrix (jacobianMatrix f)).det)
    rw [← RingHom.map_det]
    exact ((jac_unit f).mp hf).map (aeval x)
  let v (i : Fin n) := w i - aeval x (f (X i))
  let y := Matrix.vecMul v M⁻¹
  have hy (i) : y i ∈ I := by
    change ∑ j, v j * M⁻¹ j i ∈ I
    exact I.sum_mem fun j _ => I.mul_mem_right _ (hx j)
  have eq : Matrix.vecMul y M = v := by
    unfold y
    exact (Matrix.vecMul_vecMul _ _ _).trans (by rw [Matrix.nonsing_inv_mul _ hu,Matrix.vecMul_one])
  refine ⟨x+y,fun i => by rw [Pi.add_apply,add_sub_cancel_left];exact hy i,fun i => ?_⟩
  rw [square_taylor I hi x y hy]
  have e : ∑ j, aeval x (pderiv j (f (X i))) * y j = v i := by
    exact (Finset.sum_congr rfl fun j _ => mul_comm (aeval x (pderiv j (f (X i)))) (y j)).trans
      (congrFun eq i)
  rw [e]
  exact add_sub_cancel _ _
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma keller_formally_smooth (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : HasInvertibleJacobian f) :
    Algebra.FormallySmooth f.range (MvPolynomial (Fin n) k) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I hi g
  let S := f.range
  let _ : Algebra k B := ((algebraMap S B).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w := (IsScalarTower.toAlgHom k S B).comp f.rangeRestrict
  let ρ := Ideal.Quotient.mkₐ k I
  choose x hx using fun i => Ideal.Quotient.mk_surjective (g (X i))
  have he : ρ.comp (aeval x) = g.restrictScalars k := by
    ext i
    rw [AlgHom.comp_apply,aeval_X]
    exact hx i
  have hh (i : Fin n) : w (X i) - aeval x (f (X i)) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change ρ _ = _
    rw [map_sub,sub_eq_zero]
    change ρ _ = (ρ.comp (aeval x)) _
    rw [he]
    exact ((Ideal.Quotient.mkₐ S I).commutes (f.rangeRestrict (X i))).trans
      (g.commutes (f.rangeRestrict (X i))).symm
  obtain ⟨z,hz,heq⟩ := square_adjust f hf I hi x (fun i => w (X i)) hh
  have h : (aeval z).comp f = w := by
    ext i
    exact heq i
  let u : MvPolynomial (Fin n) k →ₐ[S] B :=
    { (aeval z : MvPolynomial (Fin n) k →ₐ[k] B).toRingHom with
      commutes' := by
        rintro ⟨p,q,rfl⟩
        exact DFunLike.congr_fun h q }
  have hz' : ρ.comp (aeval z) = ρ.comp (aeval x) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X,aeval_X,← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz i)
  exact ⟨u,AlgHom.ext fun p => DFunLike.congr_fun (hz'.trans he) p⟩

lemma keller_flat (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : HasInvertibleJacobian f) :
    Module.Flat f.range (MvPolynomial (Fin n) k) := by
  have : IsNoetherianRing f.range :=
    isNoetherianRing_of_surjective _ _ f.rangeRestrict.toRingHom f.rangeRestrict_surjective
  have : Algebra.FiniteType f.range (MvPolynomial (Fin n) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation f.range (MvPolynomial (Fin n) k) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := keller_formally_smooth f hf
  have : Algebra.Smooth f.range (MvPolynomial (Fin n) k) := ⟨inferInstance,inferInstance⟩
  infer_instance
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial

lemma flat_prime_divides {R B : Type} [CommRing R] [CommRing B] [Algebra R B] [Module.Flat R B]
    {p : R} (hp : Prime p) (hu : ¬ IsUnit (algebraMap R B p)) (q : R)
    (h : algebraMap R B p ∣ algebraMap R B q) : p ∣ q := by
  by_contra hn
  obtain ⟨x,hx⟩ := h
  have he : ∑ i : Fin 2, ![p,-q] i • ![x,(1 : B)] i = 0 := by
    simp [Fin.sum_univ_two,Algebra.smul_def,hx]
  obtain ⟨m,a,y,ha,hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := ![p,-q]) (x := ![x,(1 : B)]) he
  apply hu
  apply isUnit_of_dvd_one
  change algebraMap R B p ∣ ![x,(1 : B)] 1
  rw [ha]
  refine Finset.dvd_sum fun j _ => ?_
  have hh := hy j
  simp [Fin.sum_univ_two] at hh
  have hd : p ∣ q * a 1 j := by
    rw [← sub_eq_zero.mp (by rw [sub_eq_add_neg];exact hh : p * a 0 j - q * a 1 j = 0)]
    exact dvd_mul_right _ _
  rw [Algebra.smul_def]
  exact dvd_mul_of_dvd_left (map_dvd _ ((hp.dvd_or_dvd hd).resolve_left hn)) _

variable {k : Type} [Field k] {n : ℕ}
variable (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)

lemma keller_prime_divides (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    {p : MvPolynomial (Fin n) k} (hp : Prime p)
    (q : MvPolynomial (Fin n) k) (h : f p ∣ f q) : p ∣ q := by
  have := keller_flat f hj
  let e := AlgEquiv.ofInjective f hf
  have h₁ : Prime (e p) := (MulEquiv.prime_iff e).mpr hp
  have h₂ : ¬ IsUnit (f p) := by
    intro hu
    obtain ⟨c,hc,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have hv : p = C c := hf (he.trans (f.commutes c).symm)
    exact hp.not_isUnit (hv.symm ▸ hc.map C)
  have h₃ : e p ∣ e q := flat_prime_divides (B := MvPolynomial (Fin n) k) h₁ h₂ (e q) h
  obtain ⟨t,ht⟩ := h₃
  exact ⟨e.symm t,e.injective (by rw [ht,map_mul,e.apply_symm_apply])⟩

theorem keller_divides (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (p q : MvPolynomial (Fin n) k) (h : f p ∣ f q) : p ∣ q := by
  induction p using UniqueFactorizationMonoid.induction_on_prime generalizing q with
  | h₁ =>
    rw [map_zero,zero_dvd_iff] at h
    exact zero_dvd_iff.mpr (hf (h.trans (map_zero f).symm))
  | h₂ x hx => exact hx.dvd
  | h₃ a p _ hp ih =>
    rw [map_mul] at h
    obtain ⟨u,hu⟩ := keller_prime_divides f hf hj hp q ((dvd_mul_right _ _).trans h)
    rw [hu,map_mul] at h
    have hn : f p ≠ 0 := fun e => hp.ne_zero (hf (e.trans (map_zero f).symm))
    obtain ⟨v,hv⟩ := h
    have e := mul_left_cancel₀ hn (hv.trans (mul_assoc _ _ _))
    rw [hu]
    exact mul_dvd_mul_left _ (ih u ⟨v,e⟩)
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma birational_keller {F : Type} [Field F]
    [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (h : F →+* F) (he : ∀ x, h (algebraMap (MvPolynomial (Fin n) k) F x) =
        algebraMap (MvPolynomial (Fin n) k) F (f x))
    (hs : Function.Surjective h) : Function.Surjective f := by
  let R := MvPolynomial (Fin n) k
  have hi := IsFractionRing.injective R F
  intro p
  obtain ⟨z,hz⟩ := hs (algebraMap R F p)
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R z
  have hn : f b ≠ 0 := by
    intro h₁
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) (hf (h₁.trans (map_zero f).symm))
  have hn' : algebraMap R F (f b) ≠ 0 := fun e => hn (hi (e.trans (map_zero _).symm))
  rw [map_div₀,he,he,div_eq_iff hn'] at hz
  have ht : f a = f b * p := hi (by rw [map_mul,mul_comm];exact hz)
  obtain ⟨q,hq⟩ := keller_divides f hf hj b a ⟨p,ht⟩
  rw [hq,map_mul] at ht
  exact ⟨q,mul_left_cancel₀ hn ht⟩

open IntermediateField Module
lemma finite_invariant_field {F : Type} [Field F] [Algebra k F]
    (h : F →ₐ[k] F) (M : IntermediateField k F)
    (he : M.map h = M) [FiniteDimensional M F] : Function.Surjective h := by
  have hle : M ≤ h.fieldRange := by
    rw [← he]
    rintro x ⟨y,_,rfl⟩
    exact ⟨y,rfl⟩
  have eq := relfinrank_mul_finrank_top hle
  have e := relfinrank_map_map M ⊤ h
  rw [he,← AlgHom.fieldRange_eq_map,relfinrank_top_right] at e
  rw [e] at eq
  apply AlgHom.fieldRange_eq_top.mp
  apply finrank_eq_one_iff_eq_top.mp
  exact mul_left_cancel₀ (finrank_pos (R := M) (M := F)).ne' (eq.trans (mul_one _).symm)
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial IntermediateField
variable {k : Type} [Field k] {n : ℕ}
variable {F : Type} [Field F] [Algebra k F] [Algebra (MvPolynomial (Fin n) k) F]
    [IsScalarTower k (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]

lemma finite_coordinates (M : IntermediateField k F)
    (h : ∀ i : Fin n, IsAlgebraic M (algebraMap (MvPolynomial (Fin n) k) F (X i))) :
    FiniteDimensional M F := by
  let R := MvPolynomial (Fin n) k
  let ι := algebraMap R F
  let s := Set.range fun i : Fin n => ι (X i)
  let T := IntermediateField.adjoin M s
  have ht : FiniteDimensional M T := finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (h i).isIntegral)
  have hR (q : R) : ι q ∈ T := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      have e : ι (C a) = algebraMap M F (algebraMap k M a) := by
        rw [← IsScalarTower.algebraMap_apply k M F,IsScalarTower.algebraMap_apply k R F]
        rfl
      rw [e]
      exact T.algebraMap_mem _
    | add a b ha hb => rw [map_add]; exact T.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact T.mul_mem ha (subset_adjoin M s (Set.mem_range_self i))
  refine Module.Finite.of_surjective T.val.toLinearMap fun x => ?_
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective R x
  exact ⟨⟨_,T.div_mem (hR p) (hR q)⟩,rfl⟩

lemma invariant_trans
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin n) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x : MvPolynomial (Fin n) k) = f x) :
    let ι := algebraMap (MvPolynomial (Fin n) k) F
    let M := IntermediateField.adjoin k (Set.range (fun x : S => ι x))
    ∃ i : Fin n, Transcendental M (ι (X i)) := by
  intro ι M
  let R := MvPolynomial (Fin n) k
  let u := (IsScalarTower.toAlgHom k R F).comp f
  have hu : Function.Injective u := (IsFractionRing.injective R F).comp hf
  let h : F →ₐ[k] F := IsFractionRing.liftAlgHom hu
  have hh (x : R) : h (ι x) = ι (f x) := by
    unfold h ι
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    rfl
  have hm : M.map h = M := by
    unfold M
    rw [adjoin_map]
    congr 1
    ext x
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨e w,by change ι (e w) = h (ι w);rw [he,hh]⟩
    · rintro ⟨w,rfl⟩
      refine ⟨_,⟨e.symm w,rfl⟩,?_⟩
      rw [hh,← he,e.apply_symm_apply]
  by_contra! ht
  have hA (i : Fin n) : IsAlgebraic M (ι (X i)) := by
    by_contra h'
    exact ht i h'
  have := finite_coordinates M hA
  exact ho (birational_keller f hf hj h.toRingHom hh (finite_invariant_field h M hm))
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma invariant_coordinate (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin n) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x : MvPolynomial (Fin n) k) = f x) :
    ∃ i : Fin n, Transcendental S (X i : MvPolynomial (Fin n) k) := by
  let R := MvPolynomial (Fin n) k
  let F := FractionRing R
  let ι := algebraMap R F
  let M := IntermediateField.adjoin k (Set.range fun x : S => ι x)
  let j : S →+* M := (ι.comp S.val.toRingHom).codRestrict M.toSubring fun x =>
    IntermediateField.subset_adjoin k _ (Set.mem_range_self x)
  have hi : Function.Injective j := by
    intro a b h
    apply Subtype.ext
    apply IsFractionRing.injective R F
    exact congrArg Subtype.val h
  obtain ⟨i,ht⟩ := invariant_trans (F := F) f hf hj ho S e he
  refine ⟨i,?_⟩
  rintro ⟨p,hp,hz⟩
  apply ht
  refine ⟨p.map j,fun h => hp (Polynomial.map_injective j hi (h.trans (Polynomial.map_zero j).symm)),?_⟩
  let r := IsScalarTower.toAlgHom S R F
  have heq : (algebraMap M F).comp j = algebraMap S F := by
    rw [IsScalarTower.algebraMap_eq S R F]
    rfl
  rw [Polynomial.aeval_def,Polynomial.eval₂_map,heq,← Polynomial.aeval_def]
  exact (Polynomial.aeval_algHom_apply r (X i) p).trans ((congrArg r hz).trans (map_zero r))

theorem invariant_rank (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin n) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x : MvPolynomial (Fin n) k) = f x) :
    Algebra.trdeg k S < n := by
  let R := MvPolynomial (Fin n) k
  obtain ⟨i,hi⟩ := invariant_coordinate f hf hj ho S e he
  have : Algebra.Transcendental S R := ⟨⟨_,hi⟩⟩
  have h := Cardinal.one_le_iff_pos.mpr (trdeg_pos S R)
  have hh := trdeg_add_le (R := k) (S := S) (A := R)
  rw [show Algebra.trdeg k R = (n : Cardinal) by simp [R,MvPolynomial.trdeg_of_isDomain]] at hh
  by_contra! hn
  have h' := (add_le_add hn h).trans hh
  simp at h'

theorem no_full_rank (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (v : Fin n → MvPolynomial (Fin n) k)
    (hv : ∀ j, ∀ m : ℕ, ∃ y, (⇑f)^[m] y = v j) :
    ¬ AlgebraicIndependent k v := by
  obtain ⟨S,e,he,hs⟩ := stable_ring f hf
  let w (j : Fin n) : S := ⟨v j,(hs _).mpr (hv j)⟩
  intro h
  have hw : AlgebraicIndependent k w := AlgebraicIndependent.of_comp (f := S.val) h
  have hc := hw.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at hc
  exact not_lt_of_ge hc (invariant_rank f hf hj ho S e he)
end StableImage
end

noncomputable section
namespace StableImage
open TensorProduct IntermediateField
variable {k F : Type} [Field k] [Field F] [Algebra k F]

lemma tensor_base (L : IntermediateField k F) (x : F) :
    (1 : F) ⊗ₜ[L] x = x ⊗ₜ[L] (1 : F) ↔ x ∈ L := by
  constructor
  · intro h
    let S := (Algebra.linearMap L F).range
    have h₁ : S.mkQ 1 = 0 := Submodule.Quotient.mk_eq_zero S |>.mpr ⟨1,map_one (algebraMap L F)⟩
    have e := congrArg (S.mkQ.lTensor F) h
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,h₁,TensorProduct.tmul_zero] at e
    have hz : S.mkQ x = 0 := Module.FaithfullyFlat.tensorProduct_mk_injective
      (A := L) (B := F) (F ⧸ S) (e.trans (map_zero _).symm)
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero S).mp hz
    exact hy ▸ y.property
  · intro h
    have e := TensorProduct.smul_tmul (R := L) (⟨x,h⟩ : L) (1 : F) (1 : F)
    simpa only [Algebra.smul_def,mul_one] using! e.symm

lemma detect_field (L : IntermediateField k F) :
    ∃ ρ : F ⊗[k] F →+* F ⊗[L] F, ∀ x : F,
      (1 : F) ⊗ₜ[k] x - x ⊗ₜ[k] (1 : F) ∈ RingHom.ker ρ ↔ x ∈ L := by
  let a : F →ₐ[L] F ⊗[L] F := Algebra.TensorProduct.includeLeft
  let b : F →ₐ[L] F ⊗[L] F := Algebra.TensorProduct.includeRight
  let ρ := Algebra.TensorProduct.lift (a.restrictScalars k) (b.restrictScalars k)
    (fun x y => Commute.all _ _)
  refine ⟨ρ.toRingHom,fun x => ?_⟩
  rw [RingHom.mem_ker,map_sub,sub_eq_zero]
  change ρ _ = ρ _ ↔ x ∈ L
  unfold ρ
  rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,map_one,map_one,
    one_mul,mul_one]
  exact tensor_base L x

theorem intermediate_fg [Algebra.EssFiniteType k F] (L : IntermediateField k F) : L.FG := by
  classical
  let D := F ⊗[k] F
  have : IsNoetherianRing D := Algebra.EssFiniteType.isNoetherianRing F D
  let r (x : F) : D := (1 : F) ⊗ₜ[k] x - x ⊗ₜ[k] (1 : F)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := D)
    (r '' (L : Set F))).mp (IsNoetherian.noetherian _)
  choose t ht hr using fun y : s => hs y.property
  let u := (Set.finite_range t).toFinset
  let M := IntermediateField.adjoin k (u : Set F)
  refine ⟨u,le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    exact ht y
  · obtain ⟨ρ,hρ⟩ := detect_field M
    have h : Submodule.span D (r '' (L : Set F)) ≤ RingHom.ker ρ := by
      rw [he,Submodule.span_le]
      intro y hy
      let a : s := ⟨y,hy⟩
      rw [← show r (t a) = y from hr a]
      exact (hρ _).mpr (subset_adjoin k (u : Set F) ((Set.Finite.mem_toFinset _).mpr
        (Set.mem_range_self a)))
    intro x hx
    exact (hρ x).mp (h (Submodule.subset_span ⟨x,hx,rfl⟩))
end StableImage
end

noncomputable section
namespace StableImage
open IntermediateField Module
variable {k F : Type} [Field k] [Field F] [Algebra k F]

lemma finite_relative [Algebra.EssFiniteType k F] :
    FiniteDimensional k (algebraicClosure k F) := by
  have : Algebra.EssFiniteType k (algebraicClosure k F) :=
    essFiniteType_iff.mpr (intermediate_fg _)
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

lemma invariant_closure [Algebra.EssFiniteType k F]
    (h : F →ₐ[k] F) (L : IntermediateField k F) (hl : L.map h = L) :
    let E := (algebraicClosure L F).restrictScalars k
    E.map h = E := by
  intro E
  have : Algebra.EssFiniteType L F := Algebra.EssFiniteType.of_comp k L F
  have := finite_relative (k := L) (F := F)
  have hs : L ≤ E := fun x hx => (algebraicClosure L F).algebraMap_mem (⟨x,hx⟩ : L)
  have ht : L ≤ E.map h := hl ▸ IntermediateField.map_mono h hs
  have hp : 0 < L.relfinrank E := by
    rw [relfinrank_eq_finrank_of_le hs]
    exact finrank_pos (R := L) (M := algebraicClosure L F)
  have eq := relfinrank_map_map L E h
  rw [hl] at eq
  have hd : E.map h ≤ E := by
    have h' : 0 < finrank L (extendScalars ht) := by
      rw [← relfinrank_eq_finrank_of_le ht,eq]
      exact hp
    have := FiniteDimensional.of_finrank_pos h'
    have := Algebra.IsAlgebraic.of_finite L (extendScalars ht)
    exact le_algebraicClosure L F (extendScalars ht)
  have he := relfinrank_mul_relfinrank_eq_inf_relfinrank L hd
  rw [inf_of_le_left ht,eq] at he
  exact le_antisymm hd (relfinrank_eq_one_iff.mp
    (mul_left_cancel₀ hp.ne' (he.trans (mul_one _).symm)))

lemma algebraic_in_range [Algebra.EssFiniteType k F]
    (h : F →ₐ[k] F) (L : IntermediateField k F) (hl : L.map h = L)
    (x : F) (hx : IsAlgebraic L x) (n : ℕ) : ∃ y, (⇑h)^[n] y = x := by
  let E := (algebraicClosure L F).restrictScalars k
  have he : E.map h = E := invariant_closure h L hl
  induction n generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    have hm : x ∈ E.map h := by rw [he];exact mem_algebraicClosure_iff.mpr hx
    obtain ⟨z,hz,rfl⟩ := hm
    obtain ⟨y,hy⟩ := ih z (mem_algebraicClosure_iff.mp hz)
    exact ⟨y,by rw [Function.iterate_succ_apply',hy];rfl⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma keller_preimage {F : Type} [Field F]
    [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (h : F →+* F) (he : ∀ x, h (algebraMap (MvPolynomial (Fin n) k) F x) =
        algebraMap (MvPolynomial (Fin n) k) F (f x))
    (p : MvPolynomial (Fin n) k) (z : F)
    (hz : h z = algebraMap (MvPolynomial (Fin n) k) F p) : ∃ q, f q = p := by
  let R := MvPolynomial (Fin n) k
  have hi := IsFractionRing.injective R F
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R z
  have hn : f b ≠ 0 := by
    intro h₁
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) (hf (h₁.trans (map_zero f).symm))
  have hn' : algebraMap R F (f b) ≠ 0 := fun e => hn (hi (e.trans (map_zero _).symm))
  rw [map_div₀,he,he,div_eq_iff hn'] at hz
  have ht : f a = f b * p := hi (by rw [map_mul,mul_comm];exact hz)
  obtain ⟨q,hq⟩ := keller_divides f hf hj b a ⟨p,ht⟩
  rw [hq,map_mul] at ht
  exact ⟨q,mul_left_cancel₀ hn ht⟩

lemma keller_preimage_iterate {F : Type} [Field F]
    [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (h : F →+* F) (he : ∀ x, h (algebraMap (MvPolynomial (Fin n) k) F x) =
        algebraMap (MvPolynomial (Fin n) k) F (f x))
    (p : MvPolynomial (Fin n) k) (m : ℕ) (z : F)
    (hz : (⇑h)^[m] z = algebraMap (MvPolynomial (Fin n) k) F p) :
    ∃ y, (⇑f)^[m] y = p := by
  induction m generalizing p with
  | zero => exact ⟨p,rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hz
    obtain ⟨q,hq⟩ := keller_preimage f hf hj h he p _ hz
    have ht : (⇑h)^[m] z = algebraMap (MvPolynomial (Fin n) k) F q := by
      apply h.injective
      rw [hz,he,hq]
    obtain ⟨y,hy⟩ := ih q ht
    exact ⟨y,by rw [Function.iterate_succ_apply',hy,hq]⟩

open IntermediateField
theorem invariant_algebraic (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (S : Subalgebra k (MvPolynomial (Fin n) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x : MvPolynomial (Fin n) k) = f x)
    (x : MvPolynomial (Fin n) k) (ha : IsAlgebraic S x) :
    ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x := by
  let R := MvPolynomial (Fin n) k
  let F := FractionRing R
  let ι := algebraMap R F
  let M := IntermediateField.adjoin k (Set.range fun x : S => ι x)
  have : Algebra.EssFiniteType R F :=
    Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors R)
  have := Algebra.EssFiniteType.comp k R F
  let u := (IsScalarTower.toAlgHom k R F).comp f
  have hu : Function.Injective u := (IsFractionRing.injective R F).comp hf
  let h : F →ₐ[k] F := IsFractionRing.liftAlgHom hu
  have hh (x : R) : h (ι x) = ι (f x) := by
    unfold h ι
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    rfl
  have hm : M.map h = M := by
    unfold M
    rw [adjoin_map]
    congr 1
    ext x
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨e w,by change ι (e w) = h (ι w);rw [he,hh]⟩
    · rintro ⟨w,rfl⟩
      refine ⟨_,⟨e.symm w,rfl⟩,?_⟩
      rw [hh,← he,e.apply_symm_apply]
  let j : S →+* M := (ι.comp S.val.toRingHom).codRestrict M.toSubring fun x =>
    IntermediateField.subset_adjoin k _ (Set.mem_range_self x)
  have hi : Function.Injective j := by
    intro a b h
    apply Subtype.ext
    apply IsFractionRing.injective R F
    exact congrArg Subtype.val h
  have hx : IsAlgebraic M (ι x) := by
    obtain ⟨p,hp,hz⟩ := ha
    refine ⟨p.map j,fun h => hp (Polynomial.map_injective j hi (h.trans (Polynomial.map_zero j).symm)),?_⟩
    let r := IsScalarTower.toAlgHom S R F
    have heq : (algebraMap M F).comp j = algebraMap S F := by
      rw [IsScalarTower.algebraMap_eq S R F]
      rfl
    rw [Polynomial.aeval_def,Polynomial.eval₂_map,heq,← Polynomial.aeval_def]
    exact (Polynomial.aeval_algHom_apply r x p).trans ((congrArg r hz).trans (map_zero r))

  intro m
  obtain ⟨y,hy⟩ := algebraic_in_range h M hm _ hx m
  exact keller_preimage_iterate f hf hj h.toRingHom hh x m y hy

theorem stable_algebraically_closed (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) :
    ∃ S : Subalgebra k (MvPolynomial (Fin n) k),
      (∀ x, x ∈ S ↔ ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x) ∧
      ∀ x : MvPolynomial (Fin n) k, IsAlgebraic S x → x ∈ S := by
  obtain ⟨S,e,he,hs⟩ := stable_ring f hf
  exact ⟨S,hs,fun x hx => (hs x).mpr (invariant_algebraic f hf hj S e he x hx)⟩
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma bounded_preimage (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (x : MvPolynomial (Fin n) k) (N : ℕ)
    (hb : ∀ m : ℕ, ((⇑f)^[m] x).totalDegree ≤ N) :
    ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x := by
  let T := restrictTotalDegree (Fin n) k N
  let v := fun m : ℕ => (⇑f)^[m] x
  let W := Submodule.span k (Set.range v)
  have hw : W ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact (mem_restrictTotalDegree _ _ _).mpr (hb m)
  have : FiniteDimensional k W :=
    FiniteDimensional.of_injective (Submodule.inclusion hw) (Submodule.inclusion_injective hw)
  have hm : ∀ p ∈ W, f p ∈ W := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨m,rfl⟩ := hp
      exact Submodule.subset_span ⟨m+1,Function.iterate_succ_apply' _ _ _⟩
    | zero => rw [map_zero];exact W.zero_mem
    | add p q _ _ hp hq => rw [map_add];exact W.add_mem hp hq
    | smul a p _ hp => rw [map_smul];exact W.smul_mem a hp
  let u : W →ₗ[k] W := f.toLinearMap.restrict hm
  have hu : Function.Injective u := fun p q h => Subtype.ext (hf (congrArg Subtype.val h))
  have hs := LinearMap.surjective_of_injective hu
  have he (m : ℕ) (a : W) : ∃ y, (⇑f)^[m] y = a.val := by
    induction m generalizing a with
    | zero => exact ⟨a.val,rfl⟩
    | succ m ih =>
      obtain ⟨b,rfl⟩ := hs a
      obtain ⟨y,hy⟩ := ih b
      exact ⟨y,by rw [Function.iterate_succ_apply',hy];rfl⟩
  exact fun m => he m ⟨x,Submodule.subset_span ⟨0,rfl⟩⟩

lemma affine_bound (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (x : MvPolynomial (Fin n) k) (a b : k) (h : f x = C a * x + C b) (d : k)
    (m : ℕ) : ((⇑f)^[m] (x-C d)).totalDegree ≤ x.totalDegree := by
  have e : ∃ u v : k, (⇑f)^[m] (x-C d) = C u * x + C v := by
    induction m with
    | zero => exact ⟨1,-d,by simp [sub_eq_add_neg]⟩
    | succ m ih =>
      obtain ⟨u,v,he⟩ := ih
      refine ⟨u*a,u*b+v,?_⟩
      rw [Function.iterate_succ_apply',he,map_add,map_mul,h,
        show f (C u) = C u from f.commutes _,show f (C v) = C v from f.commutes _,
        map_mul,map_add,map_mul]
      ring
  obtain ⟨u,v,he⟩ := e
  rw [he]
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by simp)) (by simp))

lemma affine_factor (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (x : MvPolynomial (Fin n) k)
    (a b : k) (h : f x = C a * x + C b) (d : k) (hd : x ≠ C d)
    (y : MvPolynomial (Fin n) k) (hy : y ∣ x-C d) :
    ∀ m : ℕ, ∃ z, (⇑f)^[m] z = y := by
  apply bounded_preimage f hf y x.totalDegree
  intro m
  have h₁ : y ≠ 0 := by
    rintro rfl
    exact hd (sub_eq_zero.mp (zero_dvd_iff.mp hy))
  obtain ⟨z,hz⟩ := hy
  have h₂ : z ≠ 0 := by
    rintro rfl
    exact hd (sub_eq_zero.mp (hz.trans (mul_zero _)))
  have hin : Function.Injective (f^m) := by rw [AlgHom.coe_pow];exact hf.iterate m
  have he (t) (ht : t ≠ 0) : (f^m) t ≠ 0 := fun e => ht (hin (e.trans (map_zero _).symm))
  have hv := affine_bound f x a b h d m
  rw [hz,← AlgHom.coe_pow,map_mul,totalDegree_mul_of_isDomain (he y h₁) (he z h₂)] at hv
  rw [← AlgHom.coe_pow]
  exact (Nat.le_add_right _ _).trans hv
end StableImage
end

noncomputable section
namespace StableImage
open Polynomial
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

lemma minimal_affine [IsDomain A] (g : A →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (e : A ≃ₐ[k] A) (hn : ∃ x, (g x).natDegree ≠ 0) :
    ∃ (x : A) (a b : k), (g x).natDegree ≠ 0 ∧
      (∀ y, (g y).natDegree ≠ 0 → (g x).natDegree ≤ (g y).natDegree) ∧ a ≠ 0 ∧
      e x = algebraMap k A a * x + algebraMap k A b := by
  classical
  let P (n : ℕ) := n ≠ 0 ∧ ∃ x, (g x).natDegree = n
  have he : ∃ n, P n := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨_,hx,x,rfl⟩
  obtain ⟨hm,x,hx⟩ := Nat.find_spec he
  have hu : (g x).natDegree ≠ 0 := hx.symm ▸ hm
  obtain ⟨a,ha,hc⟩ := degree_cancel (g x) (g (e x)) hu (stable_degree g hg e x)
  let z := e x - algebraMap k A a * x
  have hz : (g z).natDegree = 0 := by
    by_contra h
    have ht := Nat.find_min' he (show P (g z).natDegree from ⟨h,z,rfl⟩)
    unfold z at ht
    rw [map_sub,map_mul,g.commutes,show algebraMap k (Polynomial k) = C from rfl,← hx] at ht
    exact (not_lt_of_ge ht) hc
  refine ⟨x,a,(g z).coeff 0,hu,?_,ha,?_⟩
  · intro y hy
    rw [hx]
    exact Nat.find_min' he ⟨hy,y,rfl⟩
  · rw [add_comm,← sub_eq_iff_eq_add]
    apply hg
    rw [g.commutes]
    exact eq_C_of_natDegree_eq_zero hz

lemma nonunit_positive (g : A →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (x : A) (hx : x ≠ 0) (hu : ¬ IsUnit x) : (g x).natDegree ≠ 0 := by
  intro h
  have e : x = algebraMap k A ((g x).coeff 0) :=
    hg ((eq_C_of_natDegree_eq_zero h).trans (g.commutes _).symm)
  have hn : (g x).coeff 0 ≠ 0 := fun h₁ => hx (by rw [e,h₁,map_zero])
  exact hu (e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (algebraMap k A))

lemma minimal_product (g : A →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (x : A) (hn : (g x).natDegree ≠ 0)
    (hmin : ∀ y, (g y).natDegree ≠ 0 → (g x).natDegree ≤ (g y).natDegree)
    (c : k) (u v : A) (he : x - algebraMap k A c = u*v) : IsUnit u ∨ IsUnit v := by
  have h : g x - C c = g u * g v := by
    rw [← show g (algebraMap k A c) = C c from g.commutes _,← map_sub,he,map_mul]
  have hz : g u * g v ≠ 0 := by
    intro e
    have hx := sub_eq_zero.mp (h.trans e)
    exact hn (by rw [hx,natDegree_C])
  have hn' (y : A) (hy : g y ≠ 0) : y ≠ 0 := by rintro rfl;exact hy (map_zero _)
  have hu := left_ne_zero_of_mul hz
  have hv := right_ne_zero_of_mul hz
  by_contra! hh
  have hm := hmin u (nonunit_positive g hg u (hn' _ hu) hh.1)
  have hv' := nonunit_positive g hg v (hn' _ hv) hh.2
  have hd := congrArg natDegree h
  rw [natDegree_sub_C,natDegree_mul hu hv] at hd
  omega
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma stable_fibres
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (hf : Function.Injective f)
    (S : Subalgebra k (MvPolynomial (Fin n) k))
    (hs : ∀ x, x ∈ S ↔ ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x)
    (g : S →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (x : S) (hn : (g x).natDegree ≠ 0)
    (hmin : ∀ y, (g y).natDegree ≠ 0 → (g x).natDegree ≤ (g y).natDegree)
    (a b : k) (he : f x = C a * x.val + C b) :
    ∀ d : k, Irreducible (x.val - C d) := by
  have hx (c : k) : x.val ≠ C c := by
    intro h
    have h' : x = algebraMap k S c := Subtype.ext h
    apply hn
    rw [h',g.commutes,show algebraMap k (Polynomial k) = Polynomial.C from rfl,Polynomial.natDegree_C]
  intro d
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
    exact hx (c+d) (by rw [map_add];exact sub_eq_iff_eq_add.mp hc)
  · intro u v huv
    let u' : S := ⟨u,(hs u).mpr (affine_factor f hf _ a b he d (hx d) u ⟨v,huv⟩)⟩
    let v' : S := ⟨v,(hs v).mpr (affine_factor f hf _ a b he d (hx d) v
      ⟨u,huv.trans (mul_comm _ _)⟩)⟩
    have h' : x - algebraMap k S d = u' * v' := Subtype.ext huv
    rcases minimal_product g hg x hn hmin d u' v' h' with hu|hv
    · exact Or.inl (hu.map S.val)
    · exact Or.inr (hv.map S.val)

lemma stable_generator_exists (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f)
    (S : Subalgebra k (MvPolynomial (Fin n) k))
    (e : S ≃ₐ[k] S) (he : ∀ x : S, (e x).val = f x)
    (hs : ∀ x, x ∈ S ↔ ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x)
    (g : S →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (h : ∃ u, (g u).natDegree ≠ 0) :
    ∃ (x : S) (a b : k), a ≠ 0 ∧ f x = C a * x.val + C b ∧
      ∀ d : k, Irreducible (x.val - C d) := by
  obtain ⟨x,a,b,hn,hmin,ha,hx⟩ := minimal_affine g hg e h
  have he' : f x = C a * x.val + C b := by rw [← he,hx];rfl
  exact ⟨x,a,b,ha,he',stable_fibres f hf S hs g hg x hn hmin a b he'⟩
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma residue_transcendence (φ : A →ₐ[k] k) (x y : A) (hx : Prime x)
    (h₁ : φ x = 0) (h₂ : φ y = 0) (h : ¬ x ∣ y)
    (p : Polynomial k) (hp : x ∣ Polynomial.aeval y p) : p = 0 := by
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    have hz : p.coeff 0 = 0 := by
      have he := map_dvd φ hp
      rw [h₁,zero_dvd_iff,← Polynomial.aeval_algHom_apply,h₂,
        Polynomial.coe_aeval_eq_eval,← Polynomial.coeff_zero_eq_eval_zero] at he
      exact he
    obtain ⟨q,rfl⟩ := Polynomial.X_dvd_iff.mpr hz
    by_cases hq : q = 0
    · rw [hq,mul_zero]
    rw [map_mul,Polynomial.aeval_X] at hp
    have hd : (measure Polynomial.natDegree).rel q (Polynomial.X*q) := by
      change q.natDegree < (Polynomial.X*q).natDegree
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq,Polynomial.natDegree_X]
      omega
    rw [ih q hd ((hx.dvd_or_dvd hp).resolve_left h),mul_zero]

lemma axis_difference (p : MvPolynomial (Fin 2) k) :
    X 1 ∣ p - Polynomial.aeval (X 0) ((aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k))) p) := by
  apply axis_kernel
  rw [map_sub,← Polynomial.aeval_algHom_apply,show (aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k))) (X 0) = Polynomial.X (R := k) by
    simp]
  simp

variable [IsDomain A]

lemma pair_independent (φ : A →ₐ[k] k) (x y : A) (hx : Prime x)
    (h₁ : φ x = 0) (h₂ : φ y = 0) (h : ¬ x ∣ y) :
    Function.Injective (aeval ![y,x] : MvPolynomial (Fin 2) k →ₐ[k] A) := by
  let g : MvPolynomial (Fin 2) k →ₐ[k] A := aeval ![y,x]
  have e : g (X 1) = x := by simp [g]
  apply (injective_iff_map_eq_zero g).mpr
  intro p hp
  induction p using WellFounded.induction (measure totalDegree).wf with
  | h p ih =>
    have hh := map_dvd g (axis_difference p)
    rw [e,map_sub,hp,zero_sub,dvd_neg,← Polynomial.aeval_algHom_apply,
      show g (X 0) = y from by simp [g]] at hh
    have hz := residue_transcendence φ x y hx h₁ h₂ h _ hh
    obtain ⟨q,rfl⟩ := axis_kernel 1 p hz
    by_cases hq : q = 0
    · rw [hq,mul_zero]
    rw [map_mul,e] at hp
    have hd : (measure totalDegree).rel q (X 1*q) := by
      change q.totalDegree < (X 1*q).totalDegree
      rw [totalDegree_mul_of_isDomain (X_ne_zero _) hq,totalDegree_X]
      omega
    rw [ih q hd ((mul_eq_zero.mp hp).resolve_left hx.ne_zero),mul_zero]

lemma prime_divides (g : A →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (φ : A →ₐ[k] k) (x y : A) (hx : Prime x) (h₁ : φ x = 0) (h₂ : φ y = 0) : x ∣ y := by
  by_contra h
  let r : MvPolynomial (Fin 2) k →ₐ[k] A := aeval ![y,x]
  let d := Finset.univ.sup fun i : Fin 2 => (g (r (X i))).natDegree
  obtain ⟨p,hp,_,he⟩ := implicit_equation (g.comp r) d (fun i => Finset.le_sup (f :=
    fun j => (g (r (X j))).natDegree) (Finset.mem_univ i))
  have hi : Function.Injective (g.comp r) := hg.comp (pair_independent φ x y hx h₁ h₂ h)
  exact hp (hi (he.trans (map_zero _).symm))
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma quotient_closed (S : Subalgebra k A) (hs : ∀ z : A, IsAlgebraic S z → z ∈ S)
    (u v : S) (hu : u ≠ 0) (h : u.val ∣ v.val) : u ∣ v := by
  obtain ⟨r,hr⟩ := h
  have hrS : r ∈ S := by
    apply hs
    refine ⟨Polynomial.C u * Polynomial.X - Polynomial.C v,?_,?_⟩
    · intro e
      have he := congrArg (fun q => Polynomial.coeff q 1) e
      exact hu (by simpa [Polynomial.coeff_C_mul_X,Polynomial.coeff_C] using he)
    · rw [map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C]
      exact sub_eq_zero.mpr hr.symm
  exact ⟨⟨r,hrS⟩,Subtype.ext hr⟩

lemma prime_sub (S : Subalgebra k A) (hs : ∀ z : A, IsAlgebraic S z → z ∈ S)
    (u : S) (hu : Prime u.val) : Prime u := by
  have h : u ≠ 0 := fun e => hu.ne_zero (congrArg Subtype.val e)
  refine ⟨h,fun h' => hu.not_isUnit (h'.map S.val),?_⟩
  intro v w hw
  exact (hu.dvd_or_dvd (show u.val ∣ v.val * w.val from map_dvd S.val hw)).imp
    (quotient_closed S hs _ _ h) (quotient_closed S hs _ _ h)

variable [IsDomain A]

lemma generate_by_prime (g : A →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (φ : A →ₐ[k] k) (x : A) (hx : Prime (x - algebraMap k A (φ x))) (y : A) :
    ∃ q : Polynomial k, Polynomial.aeval x q = y := by
  let u := x - algebraMap k A (φ x)
  have hu : (g u).natDegree ≠ 0 := nonunit_positive g hg u hx.ne_zero hx.not_isUnit
  induction y using WellFounded.induction (measure (fun y => (g y).natDegree)).wf with
  | h y ih =>
    obtain ⟨z,hz⟩ := prime_divides g hg φ u (y - algebraMap k A (φ y)) hx
      (by simp [u]) (by simp)
    have e := sub_eq_iff_eq_add.mp hz
    by_cases h : g z = 0
    · have hz' : z = 0 := hg (h.trans (map_zero _).symm)
      rw [hz',mul_zero,zero_add] at e
      exact ⟨Polynomial.C (φ y),(Polynomial.aeval_C _ _).trans e.symm⟩
    have hd : (g z).natDegree < (g y).natDegree := by
      have hn : g u ≠ 0 := fun h' => hu (by rw [h',Polynomial.natDegree_zero])
      have h' := congrArg (fun w => (g w).natDegree) hz
      simp only [map_sub,map_mul,g.commutes,show algebraMap k (Polynomial k) =
        Polynomial.C from rfl,Polynomial.natDegree_sub_C,Polynomial.natDegree_mul hn h] at h'
      omega
    obtain ⟨q,hq⟩ := ih z hd
    refine ⟨(Polynomial.X-Polynomial.C (φ x))*q + Polynomial.C (φ y),?_⟩
    rw [map_add,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,hq,Polynomial.aeval_C]
    exact e.symm
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma stable_monogenic (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (S : Subalgebra k (MvPolynomial (Fin n) k))
    (e : S ≃ₐ[k] S) (he : ∀ x : S, (e x).val = f x)
    (hs : ∀ x, x ∈ S ↔ ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x)
    (g : S →ₐ[k] Polynomial k) (hg : Function.Injective g)
    (h : ∃ u, (g u).natDegree ≠ 0) :
    ∃ (x : S) (a b : k), a ≠ 0 ∧ f x = C a * x.val + C b ∧
      (∀ d : k, Irreducible (x.val - C d)) ∧
      ∀ y : MvPolynomial (Fin n) k, y ∈ S ↔ ∃ q : Polynomial k, Polynomial.aeval x.val q = y := by
  obtain ⟨x,a,b,ha,hx,hi⟩ := stable_generator_exists f hf S e he hs g hg h
  let φ : S →ₐ[k] k := (aeval (0 : Fin n → k)).comp S.val
  have hcl (z : MvPolynomial (Fin n) k) (hz : IsAlgebraic S z) : z ∈ S :=
    (hs z).mpr (invariant_algebraic f hf hj S e he z hz)
  have hp : Prime (x - algebraMap k S (φ x)) := prime_sub S hcl _ (hi (φ x)).prime
  refine ⟨x,a,b,ha,hx,hi,fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨q,hq⟩ := generate_by_prime g hg φ x hp ⟨y,hy⟩
    exact ⟨q,(Polynomial.aeval_algHom_apply S.val x q).trans (congrArg S.val hq)⟩
  · rintro ⟨q,rfl⟩
    rw [show x.val = S.val x from rfl,Polynomial.aeval_algHom_apply]
    exact Subtype.property _

lemma line_pair {A : Type} [CommRing A] [Algebra k A] [IsDomain A]
    (g : A →ₐ[k] Polynomial k) (u v : A) (hu : (g u).natDegree ≠ 0)
    (hv : v ≠ 0) (hz : g v = 0) : AlgebraicIndependent k ![u,v] := by
  let r : MvPolynomial (Fin 2) k →ₐ[k] A := aeval ![u,v]
  have hi : Function.Injective (Polynomial.aeval (g u) : Polynomial k →ₐ[k] Polynomial k) :=
    transcendental_iff_injective.mp ((g u).transcendental hu (by
      rw [mem_nonZeroDivisors_iff_ne_zero,Polynomial.leadingCoeff_ne_zero]
      exact fun h => hu (h.symm ▸ Polynomial.natDegree_zero)))
  have e : g.comp r = (Polynomial.aeval (g u)).comp ((aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k)))) := by
    ext i
    fin_cases i <;> simp [r,hz]
  apply (injective_iff_map_eq_zero r).mpr
  intro p hp
  induction p using WellFounded.induction (measure totalDegree).wf with
  | h p ih =>
    have h : (aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k))) p = 0 := hi (by rw [map_zero,← AlgHom.comp_apply,← e,AlgHom.comp_apply,hp,map_zero])
    obtain ⟨q,rfl⟩ := axis_kernel 1 p h
    by_cases hq : q = 0
    · rw [hq,mul_zero]
    rw [map_mul,show r (X 1) = v from by simp [r]] at hp
    have hd : (measure totalDegree).rel q (X 1*q) := by
      change q.totalDegree < (X 1*q).totalDegree
      rw [totalDegree_mul_of_isDomain (X_ne_zero _) hq,totalDegree_X]
      omega
    rw [ih q hd ((mul_eq_zero.mp hp).resolve_left hv),mul_zero]

lemma rank_two (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin 3) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x).val = f x)
    (g : S →ₐ[k] Polynomial k) (hg : ¬ Function.Injective g)
    (u : S) (hu : (g u).natDegree ≠ 0) : Algebra.trdeg k S = 2 := by
  rw [injective_iff_map_eq_zero] at hg
  push Not at hg
  obtain ⟨v,hv,hv'⟩ := hg
  have h := (line_pair g u v hu hv' hv).cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at h
  have hh := invariant_rank f hf hj ho S e he
  rw [Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at hh
  simpa using le_antisymm hh h
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

-- Adapted from @UlteriorAI's injectivity proof for the parent reduction,
-- replacing the unit determinant with the weaker nonzero determinant.
lemma jac_injective (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (hj : (jacobianMatrix f).det ≠ 0) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun p => ?_
  induction p using WellFounded.induction (measure totalDegree).wf with
  | h p ih =>
    intro hp
    have hd : (jacobianMatrix f).mulVec (fun i => f (pderiv i p)) = 0 := by
      ext i
      simp [jacobianMatrix, Matrix.mulVec, dotProduct, ← pderiv_algHom f p i, hp]
    have hdz := Matrix.mulVec_injective_of_det_ne_zero hj (hd.trans (Matrix.mulVec_zero _).symm)
    have hderiv (i : Fin n) : pderiv i p = 0 := by
      by_contra h
      exact h (ih _ (totalDegree_pderiv_lt h) (congrFun hdz i))
    have he := eq_constant_of_pderiv_zero p hderiv
    rw [he, show f (C (coeff 0 p)) = C (coeff 0 p) from f.commutes _] at hp
    exact he.trans hp

lemma plane_closed (S : Subalgebra k (MvPolynomial (Fin 3) k))
    (hx : X 0 ∈ S) (hy : X 1 ∈ S) (p : MvPolynomial (Fin 3) k) (h : pderiv 2 p = 0) :
    p ∈ S := by
  classical
  rw [as_sum p]
  apply S.sum_mem
  intro v hv
  rw [monomial_eq,Finsupp.prod]
  refine S.mul_mem (S.algebraMap_mem _) (S.prod_mem ?_)
  intro i hi
  refine S.pow_mem ?_ _
  fin_cases i
  · exact hx
  · exact hy
  · have hn : v 2 ≠ 0 := Finsupp.mem_support_iff.mp hi
    let b := v - Finsupp.single 2 1
    have hb : b + Finsupp.single 2 1 = v :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hn))
    have he := congrArg (coeff b) h
    rw [coeff_pderiv, coeff_zero, hb] at he
    exact False.elim ((mem_support_iff.mp hv)
      ((mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero (b 2))))

lemma plane_rigidity (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (hx : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = X 0)
    (hy : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = X 1)
    (p : MvPolynomial (Fin 3) k) (hp : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = p) :
    pderiv 2 p = 0 := by
  by_contra h
  apply no_full_rank f hf hj ho ![X 0,X 1,p] (by
    intro i;fin_cases i; exact hx;exact hy;exact hp)
  apply jac_injective
  simpa [jacobianMatrix,Matrix.det_fin_three,Matrix.cons_val_two] using h
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] [CharZero k]

lemma two_coordinates (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (hx : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = X 0)
    (hy : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = X 1) :
    Function.Surjective f := by
  by_contra ho
  obtain ⟨S,e,he,hs⟩ := stable_ring f hf
  have hh (i : Fin 3) (hi : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = X i) :
      pderiv 2 (f (X i)) = 0 :=
    plane_rigidity f hf hj ho hx hy _ ((hs _).mp (by
      rw [← show (e ⟨X i,(hs _).mpr hi⟩).val = f (X i) from he _]
      exact Subtype.property _))
  have hu := (jac_unit f).mp hj
  have hd : IsUnit (pderiv 2 (f (X 2))) := by
    have hd' : pderiv 2 (f (X 2)) ∣ (jacobianMatrix f).det := by
      simp only [jacobianMatrix,Matrix.det_fin_three,Matrix.of_apply,hh 0 hx,hh 1 hy]
      refine ⟨pderiv 0 (f (X 0)) * pderiv 1 (f (X 1)) -
        pderiv 0 (f (X 1)) * pderiv 1 (f (X 0)),by ring⟩
    exact isUnit_of_dvd_unit hd' hu
  obtain ⟨a,ha,heq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hd
  have hx' : X 0 ∈ f.range := hx 1
  have hy' : X 1 ∈ f.range := hy 1
  have hz' : f (X 2) - C a * X 2 ∈ f.range :=
    plane_closed _ hx' hy' _ (by simp [heq])
  have ht : C a * X 2 ∈ f.range := by
    simpa using f.range.sub_mem (show f (X 2) ∈ f.range from ⟨_,rfl⟩) hz'
  have hz : X 2 ∈ f.range := by
    have hz := f.range.mul_mem (show C a⁻¹ ∈ f.range from f.range.algebraMap_mem _) ht
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ (isUnit_iff_ne_zero.mp ha),map_one,one_mul] at hz
  apply ho
  apply surj_variables
  intro i
  fin_cases i
  · exact hx'
  · exact hy'
  · exact hz

theorem coordinate_pair (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (hx : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = e (X 0))
    (hy : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = e (X 1)) :
    Function.Surjective f := by
  let g := e.symm.toAlgHom.comp (f.comp e.toAlgHom)
  have hg : HasInvertibleJacobian g :=
    keller_comp _ _ (keller_equiv e.symm) (keller_comp _ _ hj (keller_equiv e))
  have hi : Function.Injective g := e.symm.injective.comp (hf.comp e.injective)
  have hh : Function.Semiconj e.symm f g := by
    intro p
    change e.symm (f p) = e.symm (f (e (e.symm p)))
    rw [e.apply_symm_apply]
  have h (p : MvPolynomial (Fin 3) k) (hp : ∀ m : ℕ, ∃ y, (⇑f)^[m] y = e p) (m : ℕ) :
      ∃ y, (⇑g)^[m] y = p := by
    obtain ⟨y,hy⟩ := hp m
    exact ⟨e.symm y,by rw [← hh.iterate_right m y,hy,e.symm_apply_apply]⟩
  intro p
  obtain ⟨q,hq⟩ := two_coordinates g hi hg (h _ hx) (h _ hy) (e.symm p)
  exact ⟨e q,e.symm.injective hq⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

lemma plane_intersection (S T : Subalgebra k A) (hs : ∀ x : A, IsAlgebraic S x → x ∈ S)
    (ht : Algebra.trdeg k T ≤ 2) (h : ¬ T ≤ S) : Algebra.trdeg k ↥(S ⊓ T) < 2 := by
  let B := S ⊓ T
  have hb : B ≤ T := inf_le_right
  let : Algebra B T := (Subalgebra.inclusion hb).toAlgebra
  have : IsScalarTower k B T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B T A := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul B T := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (Subalgebra.inclusion_injective hb)
  have : Nontrivial A := by
    by_contra! h'
    apply h
    intro x _
    rw [Subsingleton.elim x 0]
    exact S.zero_mem
  have : Algebra.Transcendental B T := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (T : Set A) ⊆ S from h)
    refine ⟨⟨⟨x,hx⟩,fun ha => hx' (hs x ?_)⟩⟩
    exact (ha.algHom (IsScalarTower.toAlgHom B T A)).tower_top_of_subalgebra_le inf_le_left
  have hp := Cardinal.one_le_iff_pos.mpr (trdeg_pos B T)
  have hh := (trdeg_add_le (R := k) (S := B) (A := T)).trans ht
  by_contra! hn
  have h' := (add_le_add hn hp).trans hh
  norm_num at h'

theorem stable_plane_rank [CharZero k]
    (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin 3) k))
    (hs : ∀ x, x ∈ S ↔ ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x)
    (hc : ∀ x : MvPolynomial (Fin 3) k, IsAlgebraic S x → x ∈ S)
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k) :
    Algebra.trdeg k ↥(S ⊓ (aeval ![e (X 0),e (X 1)] :
      MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k).range) < 2 := by
  let g : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k := aeval ![e (X 0),e (X 1)]
  apply plane_intersection S g.range hc
  · have h := trdeg_le_of_surjective _ g.rangeRestrict_surjective
    simpa [MvPolynomial.trdeg_of_isDomain] using h
  · intro hh
    exact ho (coordinate_pair f hf hj e ((hs _).mp (hh ⟨X 0,by simp [g]⟩))
      ((hs _).mp (hh ⟨X 1,by simp [g]⟩)))
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma partial_degree {p : MvPolynomial (Fin n) k} {i : Fin n}
    (hp : pderiv i p ≠ 0) (z : Fin n) :
    (pderiv i p).degreeOf z + (if z = i then 1 else 0) ≤ p.degreeOf z := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup]
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
    (fun v : Fin n →₀ ℕ => v z)
  rw [he]
  have hc := mem_support_iff.mp ha
  rw [coeff_pderiv] at hc
  have hl := Finset.le_sup (f := fun v : Fin n →₀ ℕ => v z)
    (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  simpa [Finsupp.single_apply,eq_comm] using hl

lemma partial_zero [CharZero k] (p : MvPolynomial (Fin n) k) (z : Fin n) :
    pderiv z p = 0 ↔ p.degreeOf z = 0 := by
  constructor
  · intro h
    rw [degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro v hv
    by_contra! hn
    let b := v - Finsupp.single z 1
    have hb : b + Finsupp.single z 1 = v :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hn)
    have he := congrArg (coeff b) h
    rw [coeff_pderiv,coeff_zero,hb] at he
    exact (mem_support_iff.mp hv)
      ((mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero (b z)))
  · intro h
    by_contra hn
    simpa [h] using partial_degree hn z

lemma minor_bound [NeZero n] (p q : MvPolynomial (Fin n) k) (i : Fin n)
    (h : pderiv 0 p * pderiv i q - pderiv i p * pderiv 0 q ≠ 0) :
    (pderiv 0 p * pderiv i q - pderiv i p * pderiv 0 q).degreeOf 0 + 1 ≤
      p.degreeOf 0 + q.degreeOf 0 := by
  by_cases h₁ : pderiv 0 p * pderiv i q = 0
  · rw [h₁,zero_sub] at h ⊢
    rw [degreeOf_neg]
    have h₂ := neg_ne_zero.mp h
    have a := partial_degree (left_ne_zero_of_mul h₂) 0
    have b := partial_degree (right_ne_zero_of_mul h₂) 0
    have c := degreeOf_mul_le 0 (pderiv i p) (pderiv 0 q)
    simp only [↓reduceIte] at b
    omega
  have a := partial_degree (left_ne_zero_of_mul h₁) 0
  have b := partial_degree (right_ne_zero_of_mul h₁) 0
  have c := degreeOf_mul_le 0 (pderiv 0 p) (pderiv i q)
  simp only [↓reduceIte] at a
  by_cases h₂ : pderiv i p * pderiv 0 q = 0
  · rw [h₂,sub_zero]
    omega
  have d := partial_degree (left_ne_zero_of_mul h₂) 0
  have e := partial_degree (right_ne_zero_of_mul h₂) 0
  have f := degreeOf_mul_le 0 (pderiv i p) (pderiv 0 q)
  have g := degreeOf_sub_le 0 (pderiv 0 p * pderiv i q) (pderiv i p * pderiv 0 q)
  simp only [↓reduceIte] at e
  omega
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k]
variable (p q : MvPolynomial (Fin 3) k)
lemma pair_chain (u : MvPolynomial (Fin 2) k) (i : Fin 3) :
    pderiv i (aeval ![p,q] u) =
      pderiv i p * aeval ![p,q] (pderiv 0 u) +
      pderiv i q * aeval ![p,q] (pderiv 1 u) := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add u v hu hv => simp only [map_add,hu,hv];ring
  | mul_X u j hu =>
    rw [map_mul,pderiv_mul,hu]
    fin_cases j <;> simp <;> ring

lemma minor_chain (u : MvPolynomial (Fin 2) k) (i : Fin 3) :
    pderiv 0 p * pderiv i (aeval ![p,q] u) - pderiv i p * pderiv 0 (aeval ![p,q] u) =
      (pderiv 0 p * pderiv i q - pderiv i p * pderiv 0 q) *
        aeval ![p,q] (pderiv 1 u) := by
  rw [pair_chain,pair_chain]
  ring

lemma has_minor [CharZero k] (r : MvPolynomial (Fin 3) k)
    (hj : (pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q) * pderiv 2 r -
          (pderiv 0 p * pderiv 2 q - pderiv 2 p * pderiv 0 q) * pderiv 1 r +
          (pderiv 1 p * pderiv 2 q - pderiv 2 p * pderiv 1 q) * pderiv 0 r ≠ 0)
    (hp : 0 < p.degreeOf 0) :
    ∃ i : Fin 3, pderiv 0 p * pderiv i q - pderiv i p * pderiv 0 q ≠ 0 := by
  by_contra! h
  have hn : pderiv 0 p ≠ 0 := fun e => hp.ne' ((partial_zero _ _).mp e)
  have hv : pderiv 1 p * pderiv 2 q - pderiv 2 p * pderiv 1 q = 0 := by
    apply (mul_eq_zero.mp (show pderiv 0 p * (pderiv 1 p * pderiv 2 q -
      pderiv 2 p * pderiv 1 q) = 0 from by
        linear_combination pderiv 1 p * h 2 - pderiv 2 p * h 1)).resolve_left hn
  exact hj (by rw [h,h,hv];ring)

lemma euler_bound (hm : 0 < p.degreeOf 0)
    (hn : ∃ i : Fin 3, pderiv 0 p * pderiv i q - pderiv i p * pderiv 0 q ≠ 0)
    (u : MvPolynomial (Fin 2) k) (c : k) :
    (aeval ![p,q] (X 1 * pderiv 1 u - C c * u)).degreeOf 0 + 1 ≤
      (aeval ![p,q] u).degreeOf 0 + (p.degreeOf 0 + q.degreeOf 0) := by
  obtain ⟨i,hi⟩ := hn
  have h : (aeval ![p,q] (pderiv 1 u)).degreeOf 0 + 1 ≤
      p.degreeOf 0 + (aeval ![p,q] u).degreeOf 0 := by
    by_cases hz : aeval ![p,q] (pderiv 1 u) = 0
    · rw [hz,degreeOf_zero];omega
    have hb := minor_bound p (aeval ![p,q] u) i
      (by rw [minor_chain]; exact mul_ne_zero hi hz)
    rw [minor_chain,degreeOf_mul_eq hi hz] at hb
    omega
  rw [map_sub,map_mul,map_mul,aeval_C,aeval_X,Matrix.cons_val_one]
  change (q * aeval ![p,q] (pderiv 1 u) - C c * aeval ![p,q] u).degreeOf 0 + 1 ≤ _
  have a := degreeOf_sub_le 0 (q * aeval ![p,q] (pderiv 1 u)) (C c * aeval ![p,q] u)
  have b := degreeOf_mul_le 0 q (aeval ![p,q] (pderiv 1 u))
  have d := degreeOf_C_mul_le (aeval ![p,q] u) 0 c
  omega
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k]
lemma coeff_euler (v : Fin 2 →₀ ℕ) (u : MvPolynomial (Fin 2) k) (i : ℕ) :
    coeff v (X 1 * pderiv 1 u - C (i : k) * u) = ((v 1 : k)-i) * coeff v u := by
  classical
  rw [coeff_sub,coeff_C_mul,sub_mul]
  congr 1
  induction u using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,mul_add,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial m a =>
    rw [X_mul_pderiv_monomial,smul_monomial,coeff_monomial,coeff_monomial]
    split
    · subst m;exact nsmul_eq_mul _ _
    · simp

lemma euler_mem [CharZero k] (v : Fin 2 →₀ ℕ) (u : MvPolynomial (Fin 2) k) (i : ℕ) :
    v ∈ (X 1 * pderiv 1 u - C (i : k) * u).support ↔ v ∈ u.support ∧ v 1 ≠ i := by
  simp only [mem_support_iff,coeff_euler,mul_ne_zero_iff,sub_ne_zero,Nat.cast_inj,ne_eq,and_comm]

variable (p q : MvPolynomial (Fin 3) k)
lemma pair_term (v : Fin 2 →₀ ℕ) (a : k) :
    aeval ![p,q] (monomial v a) = C a * (p^(v 0) * q^(v 1)) := by
  have he : v = Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1) := by
    ext i;fin_cases i <;> simp
  have h' : monomial v a = C a * (X 0^(v 0) * X 1^(v 1)) := by
    rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,← he,one_mul,C_mul_monomial,mul_one]
  rw [h',map_mul,map_mul,map_pow,map_pow,aeval_X,aeval_X,aeval_C]
  rfl

lemma pair_weight (hp : p ≠ 0) (hq : q ≠ 0) (v : Fin 2 →₀ ℕ) (a : k) (ha : a ≠ 0) :
    (aeval ![p,q] (monomial v a)).degreeOf 0 = v 0 * p.degreeOf 0 + v 1 * q.degreeOf 0 := by
  rw [pair_term,degreeOf_C_mul 0 _ (mem_nonZeroDivisors_iff_ne_zero.mpr ha),
    degreeOf_mul_eq (pow_ne_zero _ hp) (pow_ne_zero _ hq),
    degreeOf_pow_eq _ _ _ hp,degreeOf_pow_eq _ _ _ hq]

lemma unique_top (hp : p ≠ 0) (hq : q ≠ 0) (u : MvPolynomial (Fin 2) k)
    (w : (Fin 2 →₀ ℕ) → ℕ) (hw : ∀ v, w v = v 0 * p.degreeOf 0 + v 1 * q.degreeOf 0)
    (v : Fin 2 →₀ ℕ) (hv : v ∈ u.support) (hm : 0 < w v)
    (h : ∀ r ∈ u.support, r ≠ v → w r < w v) :
    (aeval ![p,q] u).degreeOf 0 = w v := by
  classical
  let t (r : Fin 2 →₀ ℕ) := aeval ![p,q] (monomial r (coeff r u))
  have ht (r) (hr : r ∈ u.support) : (t r).degreeOf 0 = w r :=
    (pair_weight p q hp hq r _ (mem_support_iff.mp hr)).trans (hw r).symm
  have h' : (∑ r ∈ u.support.erase v, t r).degreeOf 0 < (t v).degreeOf 0 := by
    rw [ht v hv]
    refine lt_of_le_of_lt (degreeOf_sum_le _ _ _) ?_
    apply (Finset.sup_lt_iff hm).mpr
    intro r hr
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    rw [ht r hr]
    exact h r hr hne
  conv_lhs => rw [as_sum u,map_sum]
  change (∑ r ∈ u.support, t r).degreeOf 0 = _
  rw [← Finset.add_sum_erase _ _ hv,degreeOf_add_eq_of_degreeOf_lt h',ht v hv]
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k] [CharZero k]

lemma exponent_gap (m n : ℕ) (hm : 0 < m) (hd : ¬ m ∣ n)
    (v r : Fin 2 →₀ ℕ) (h : r 0 * m + r 1 * n = v 0 * m + v 1 * n)
    (h₁ : r 1 ≤ v 1) (h₂ : r ≠ v) : r 1 + 2 ≤ v 1 := by
  by_contra! hh
  have he : r 1 = v 1 ∨ v 1 = r 1 + 1 := by omega
  rcases he with he|he
  · rw [he] at h
    have h' := Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h)
    exact h₂ (by ext i;fin_cases i;exact h';exact he)
  rw [he,add_mul,one_mul] at h
  have h' : r 0 * m = v 0 * m + n := by omega
  exact hd ((Nat.dvd_add_right (dvd_mul_left m (v 0))).mp
    (h' ▸ dvd_mul_left m (r 0) : m ∣ v 0 * m + n))

lemma prune_weights (p q : MvPolynomial (Fin 3) k)
    (hm : 0 < p.degreeOf 0) (hn : p.degreeOf 0 ≤ q.degreeOf 0)
    (hd : ¬ p.degreeOf 0 ∣ q.degreeOf 0)
    (hi : ∃ i : Fin 3, pderiv 0 p * pderiv i q - pderiv i p * pderiv 0 q ≠ 0)
    (w : (Fin 2 →₀ ℕ) → ℕ) (hw : ∀ v, w v = v 0 * p.degreeOf 0 + v 1 * q.degreeOf 0)
    (v : Fin 2 →₀ ℕ) (hv : 0 < w v)
    (u : MvPolynomial (Fin 2) k) (hu : v ∈ u.support)
    (h : ∀ r ∈ u.support, w r ≤ w v)
    (b : ℕ) (hb : ∀ r ∈ u.support, r ≠ v → w r = w v → r 1 + 2 ≤ b) :
    w v + min b 1 ≤ (aeval ![p,q] u).degreeOf 0 + b*q.degreeOf 0 := by
  classical
  induction b using Nat.strong_induction_on generalizing u with
  | h b ih =>
    let s := u.support.filter fun r => r ≠ v ∧ w r = w v
    by_cases hs : s.Nonempty
    · obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image s (fun r => r 1) hs
      obtain ⟨ht',hne,hwt⟩ := Finset.mem_filter.mp ht
      have ht₂ := hb t ht' hne hwt
      let a := X 1 * pderiv 1 u - C (t 1 : k) * u
      have ha : v ∈ a.support := (euler_mem ..).mpr ⟨hu,by
        intro he
        have e := exponent_gap _ _ hm hd v t (by rw [← hw,← hw,hwt]) he.ge hne
        omega⟩
      have ha' (r) (hr : r ∈ a.support) := h r ((euler_mem ..).mp hr).1
      have ha'' (r) (hr : r ∈ a.support) (hr' : r ≠ v) (he : w r = w v) : r 1 + 2 ≤ t 1 := by
        obtain ⟨hr₀,hr₁⟩ := (euler_mem ..).mp hr
        have hl := hmax r (Finset.mem_filter.mpr ⟨hr₀,hr',he⟩)
        exact exponent_gap _ _ hm hd t r (by rw [← hw,← hw,hwt,he]) hl
          (by rintro rfl;exact hr₁ rfl)
      have e := ih (t 1) (by omega) a ha ha' ha''
      have g : (aeval ![p,q] a).degreeOf 0 + 1 ≤
          (aeval ![p,q] u).degreeOf 0 + (p.degreeOf 0 + q.degreeOf 0) := euler_bound p q hm hi u _
      have l := Nat.mul_le_mul_right (q.degreeOf 0) ht₂
      rw [add_mul,two_mul] at l
      omega
    · have h' (r) (hr : r ∈ u.support) (hr' : r ≠ v) : w r < w v :=
        lt_of_le_of_ne (h r hr) (fun e => hs ⟨r,Finset.mem_filter.mpr ⟨hr,hr',e⟩⟩)
      rw [unique_top p q (ne_zero_of_degreeOf_ne_zero hm.ne')
        (ne_zero_of_degreeOf_ne_zero (hm.trans_le hn).ne') u w hw v hu hv h']
      have hl := Nat.mul_le_mul_left b (hm.trans_le hn)
      omega
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k] [CharZero k]

lemma degrees_divide (p q : MvPolynomial (Fin 3) k)
    (hm : 0 < p.degreeOf 0) (hn : p.degreeOf 0 ≤ q.degreeOf 0)
    (hi : ∃ i : Fin 3, pderiv 0 p * pderiv i q - pderiv i p * pderiv 0 q ≠ 0)
    (u : MvPolynomial (Fin 2) k) (hu : aeval ![p,q] u ∉ Set.range C)
    (h : (aeval ![p,q] u).degreeOf 0 = 0) :
    p.degreeOf 0 ∣ q.degreeOf 0 := by
  classical
  by_contra hd
  let w (v : Fin 2 →₀ ℕ) := v 0 * p.degreeOf 0 + v 1 * q.degreeOf 0
  have hv : ∃ v ∈ u.support, 0 < w v := by
    by_contra! h'
    have e : u = C (coeff 0 u) := by
      ext v
      by_cases hv : v = 0
      · subst v;simp
      rw [coeff_C,if_neg (Ne.symm hv)]
      apply notMem_support_iff.mp
      intro h₁
      have he := h' v h₁
      unfold w at he
      have h₂ := Nat.mul_le_mul_left (v 0) hm
      have h₃ := Nat.mul_le_mul_left (v 1) (hm.trans_le hn)
      apply hv
      ext i
      fin_cases i
      · change v 0 = 0;omega
      · change v 1 = 0;omega
    exact hu ⟨coeff 0 u,by symm;apply (congrArg (aeval ![p,q]) e).trans;exact aeval_C _ _⟩
  obtain ⟨r,hr,hr'⟩ := hv
  obtain ⟨t,ht,ht'⟩ := Finset.exists_max_image u.support w ⟨r,hr⟩
  obtain ⟨v,hv,hv'⟩ := Finset.exists_max_image (u.support.filter fun i => w i = w t)
    (fun i => i 1) ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨hv,e⟩ := Finset.mem_filter.mp hv
  have hw : 0 < w v := by rw [e];exact hr'.trans_le (ht' r hr)
  have he := prune_weights p q hm hn hd hi w (fun _ => rfl) v hw u hv
    (fun i hi => (ht' i hi).trans_eq e.symm) (v 1)
    (fun i hi hne he => exponent_gap _ _ hm hd v i he
      (hv' i (Finset.mem_filter.mpr ⟨hi,he.trans e⟩)) hne)
  rw [h] at he
  unfold w at hw he
  by_cases hz : v 1 = 0
  · rw [hz,zero_mul] at hw he;omega
  omega
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k]

lemma rational_constant [Infinite k] {n : ℕ}
    (x : FractionRing (MvPolynomial (Fin n) k)) (hx : IsAlgebraic k x) :
    ∃ c : k, x = algebraMap k _ c := by
  let A := MvPolynomial (Fin n) k
  let F := FractionRing A
  obtain ⟨y,hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A)).mp hx.isIntegral.tower_top
  have h : IsAlgebraic k y := by
    let j := IsScalarTower.toAlgHom k A F
    obtain ⟨p,hp,hz⟩ := hx
    refine ⟨p,hp,?_⟩
    apply IsFractionRing.injective A F
    change j _ = j 0
    rw [← Polynomial.aeval_algHom_apply,show j y = x from hy,hz,map_zero]
  by_cases hm : y ∈ Set.range (C : k → A)
  · obtain ⟨c,hc⟩ := hm
    exact ⟨c,by rw [← hy,← hc,IsScalarTower.algebraMap_apply k A F];rfl⟩
  obtain ⟨g,hg⟩ := line_nonconstant y hm
  exact False.elim (((g y).transcendental hg (by
    rw [mem_nonZeroDivisors_iff_ne_zero,Polynomial.leadingCoeff_ne_zero]
    exact fun h => hg (h.symm ▸ Polynomial.natDegree_zero))) (h.algHom g))

lemma leading_relation [Infinite k] (P Q : MvPolynomial (Fin 2) k) (hp : P ≠ 0)
    (d N : ℕ) (s : Finset (Fin 2 →₀ ℕ)) (hs : s.Nonempty)
    (a : (Fin 2 →₀ ℕ) → k) (ha : ∀ i ∈ s, a i ≠ 0)
    (he : ∀ i ∈ s, i 0 + d*i 1 = N)
    (hz : ∑ i ∈ s, C (a i) * (P^(i 0) * Q^(i 1)) = 0) :
    ∃ c : k, Q = C c * P^d := by
  classical
  let A := MvPolynomial (Fin 2) k
  let F := FractionRing A
  let j := IsScalarTower.toAlgHom k A F
  have hj : Function.Injective j := IsFractionRing.injective A F
  let t := j Q / (j P)^d
  have ht : j Q = t * (j P)^d :=
    (div_mul_cancel₀ _ (pow_ne_zero _ (fun h => hp (hj (h.trans (map_zero _).symm))))).symm
  have h : IsAlgebraic k t := by
    let r := ∑ i ∈ s, Polynomial.C (a i) * Polynomial.X^(i 1)
    refine ⟨r,?_,?_⟩
    · obtain ⟨v,hv⟩ := hs
      have hc : r.coeff (v 1) = a v := by
        unfold r
        rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem v hv,
          Polynomial.coeff_C_mul_X_pow,if_pos rfl]
        intro i hi hne
        rw [Polynomial.coeff_C_mul_X_pow]
        apply if_neg
        intro e
        have hi' := he i hi
        have hv' := he v hv
        rw [e] at hv'
        apply hne
        ext b
        fin_cases b
        · exact Nat.add_right_cancel (hi'.trans hv'.symm)
        · exact e.symm
      intro h
      exact ha v hv (by rw [← hc,h,Polynomial.coeff_zero])
    · apply (mul_eq_zero.mp (show Polynomial.aeval t r * j P^N = 0 from ?_)).resolve_right
        (pow_ne_zero _ (fun h => hp (hj (h.trans (map_zero _).symm))))
      unfold r
      rw [map_sum,Finset.sum_mul,← map_zero j,← hz,map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,map_mul,map_mul,
        map_pow,map_pow,show j (C (a i)) = algebraMap k F (a i) from j.commutes _,
        ht,mul_pow,← pow_mul,← he i hi,pow_add]
      ring
  obtain ⟨c,hc⟩ := rational_constant t h
  refine ⟨c,hj ?_⟩
  rw [ht,hc,map_mul,map_pow]
  exact congrArg (fun z => z * j P^d) (j.commutes c).symm
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k]

lemma fin_first_const (a : k) : finSuccEquiv k 2 (C a) = Polynomial.C (C a) := by
  apply (finSuccEquiv k 2).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun (finSuccEquiv_comp_C_eq_C (R := k) 2) a).symm

lemma leading_pair_term (p q : MvPolynomial (Fin 3) k) (v : Fin 2 →₀ ℕ) (a : k) :
    (finSuccEquiv k 2 (aeval ![p,q] (monomial v a))).leadingCoeff =
      C a * ((finSuccEquiv k 2 p).leadingCoeff^(v 0) *
        (finSuccEquiv k 2 q).leadingCoeff^(v 1)) := by
  rw [pair_term,map_mul,map_mul,map_pow,map_pow,fin_first_const,Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_pow,
    Polynomial.leadingCoeff_pow]

lemma top_relation (p q : MvPolynomial (Fin 3) k) (d : ℕ)
    (hp : 0 < p.degreeOf 0) (hq : 0 < q.degreeOf 0) (hd : q.degreeOf 0 = d * p.degreeOf 0)
    (u : MvPolynomial (Fin 2) k) (hu : aeval ![p,q] u ∉ Set.range C)
    (h : (aeval ![p,q] u).degreeOf 0 = 0) :
    ∃ (N : ℕ) (s : Finset (Fin 2 →₀ ℕ)), s.Nonempty ∧ (∀ i ∈ s, coeff i u ≠ 0) ∧
      (∀ i ∈ s, i 0 + d * i 1 = N) ∧
      ∑ i ∈ s, C (coeff i u) * ((finSuccEquiv k 2 p).leadingCoeff^(i 0) *
        (finSuccEquiv k 2 q).leadingCoeff^(i 1)) = 0 := by
  classical
  let w (i : Fin 2 →₀ ℕ) := i 0 + d*i 1
  have h' : u ≠ 0 := by rintro rfl;exact hu ⟨0,by rw [map_zero,map_zero]⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image u.support w (support_nonempty.mpr h')
  have hw : 0 < w v := by
    by_contra! hz
    have h₀ : u = C (coeff 0 u) := by
      ext i
      by_cases hi : i = 0
      · subst i;simp
      rw [coeff_C,if_neg (Ne.symm hi)]
      apply notMem_support_iff.mp
      intro hh
      have e := (hm i hh).trans hz
      unfold w at e
      have hd' : 0 < d := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at hd;omega
      have h₁ := Nat.mul_le_mul_right (i 1) hd'
      apply hi
      ext b
      fin_cases b
      · change i 0 = 0;omega
      · change i 1 = 0;omega
    exact hu ⟨coeff 0 u,by symm;apply (congrArg (aeval ![p,q]) h₀).trans;exact aeval_C _ _⟩
  let s := u.support.filter fun i => w i = w v
  refine ⟨w v,s,⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩,
    fun i hi => mem_support_iff.mp (Finset.mem_filter.mp hi).1,
    fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
  let t (i : Fin 2 →₀ ℕ) := finSuccEquiv k 2 (aeval ![p,q] (monomial i (coeff i u)))
  have ht (i) (hi : i ∈ u.support) : (t i).natDegree = w i * p.degreeOf 0 := by
    unfold t w
    rw [natDegree_finSuccEquiv,pair_weight _ _ (ne_zero_of_degreeOf_ne_zero hp.ne')
      (ne_zero_of_degreeOf_ne_zero hq.ne') _ _ (mem_support_iff.mp hi),hd]
    ring
  let M := w v * p.degreeOf 0
  have hh : (finSuccEquiv k 2 (aeval ![p,q] u)).coeff M = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [natDegree_finSuccEquiv,h]
    exact Nat.mul_pos hw hp
  conv_lhs at hh => rw [as_sum u,map_sum,map_sum,Polynomial.finsetSum_coeff]
  change ∑ i ∈ u.support, (t i).coeff M = 0 at hh
  rw [← hh]
  trans ∑ i ∈ s, (t i).coeff M
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    have hn : M = (t i).natDegree := by rw [ht i hi,he]
    rw [hn,← Polynomial.leadingCoeff]
    exact (leading_pair_term _ _ _ _).symm
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hne
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [ht i hi]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hm i hi)
      (fun e => hne (Finset.mem_filter.mpr ⟨hi,e⟩))) hp
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k]

lemma cancel_leading (p q : MvPolynomial (Fin 3) k) (c : k)
    (hp : 0 < p.degreeOf 0) (h : q.degreeOf 0 = p.degreeOf 0)
    (hc : (finSuccEquiv k 2 q).leadingCoeff = C c * (finSuccEquiv k 2 p).leadingCoeff) :
    (q - C c * p).degreeOf 0 < q.degreeOf 0 := by
  have hl : (q - C c * p).degreeOf 0 ≤ q.degreeOf 0 :=
    (degreeOf_sub_le _ _ _).trans (max_le le_rfl ((degreeOf_C_mul_le p 0 c).trans h.ge))
  refine lt_of_le_of_ne hl fun hd => ?_
  have hz : (finSuccEquiv k 2 (q - C c * p)).leadingCoeff = 0 := by
    rw [Polynomial.leadingCoeff,natDegree_finSuccEquiv,hd,map_sub,map_mul,fin_first_const,
      Polynomial.coeff_sub,Polynomial.coeff_C_mul,← natDegree_finSuccEquiv q,← Polynomial.leadingCoeff,
      natDegree_finSuccEquiv,h,← natDegree_finSuccEquiv p,← Polynomial.leadingCoeff,hc,sub_self]
  have he := Polynomial.leadingCoeff_eq_zero.mp hz
  rw [← natDegree_finSuccEquiv,he,Polynomial.natDegree_zero] at hd
  omega

theorem lower_degree [CharZero k] (p q : MvPolynomial (Fin 3) k)
    (hm : 0 < p.degreeOf 0) (hn : p.degreeOf 0 ≤ q.degreeOf 0)
    (hi : ∃ i : Fin 3, pderiv 0 p * pderiv i q - pderiv i p * pderiv 0 q ≠ 0)
    (u : MvPolynomial (Fin 2) k) (hu : aeval ![p,q] u ∉ Set.range C)
    (h : (aeval ![p,q] u).degreeOf 0 = 0) :
    ∃ (d : ℕ) (c : k), (q - C c * p ^ d).degreeOf 0 < q.degreeOf 0 := by
  obtain ⟨d,hd⟩ := degrees_divide p q hm hn hi u hu h
  rw [mul_comm] at hd
  obtain ⟨N,s,hs,ha,he,hz⟩ := top_relation p q d hm (hm.trans_le hn) hd u hu h
  have hp := ne_zero_of_degreeOf_ne_zero hm.ne'
  obtain ⟨c,hc⟩ := leading_relation _ _ (Polynomial.leadingCoeff_ne_zero.mpr
    (show finSuccEquiv k 2 p ≠ 0 from (map_ne_zero_iff _ (finSuccEquiv k 2).injective).mpr hp))
    d N s hs (fun i => coeff i u) ha he hz
  have hg : q.degreeOf 0 = (p ^ d).degreeOf 0 := by rw [degreeOf_pow_eq _ _ _ hp,hd]
  exact ⟨d,c,cancel_leading _ _ c ((hm.trans_le hn).trans_eq hg) hg
    (by rw [map_pow,Polynomial.leadingCoeff_pow];exact hc)⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k]
variable (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)

lemma fixed_base (h₁ : f (X 1) = X 1) (h₂ : f (X 2) = X 2)
    (p : MvPolynomial (Fin 3) k) (hp : p.degreeOf 0 = 0) : f p = p := by
  classical
  rw [as_sum p,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod,show f (C _) = C (coeff i p) from f.commutes _]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [map_pow]
  fin_cases j
  · rw [degreeOf_eq_sup] at hp
    have h := Finset.le_sup (f := fun v : Fin 3 →₀ ℕ => v 0) hi
    have e : i 0 ≠ 0 := Finsupp.mem_support_iff.mp hj
    omega
  · rw [show (⟨1,by decide⟩ : Fin 3) = 1 from rfl,h₁]
  · rw [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,h₂]

lemma plane_preserving [CharZero k] (h : JacobianConjecture k 2) (hj : HasInvertibleJacobian f)
    (hx : (f (X 0)).degreeOf 0 = 0) (hy : (f (X 1)).degreeOf 0 = 0) :
    Function.Surjective f := by
  let g : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval ![X 0,f (X 0),f (X 1)]
  let r : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval ![f (X 2),X 1,X 2]
  have e₀ : g (X 0) = X 0 := by simp [g]
  have e₁ : g (X 1) = f (X 0) := by simp [g]
  have e₂ : g (X 2) = f (X 1) := by simp [g,Matrix.cons_val_two]
  have he : (jacobianMatrix f).det = pderiv 0 (f (X 2)) * (jacobianMatrix g).det := by
    simp [jacobianMatrix,Matrix.det_fin_three,e₀,e₁,e₂,
      (partial_zero _ _).mpr hx,(partial_zero _ _).mpr hy]
    ring
  have hu := (jac_unit f).mp hj
  rw [he] at hu
  have hg := fixed_variable g h e₀ ((jac_unit g).mpr (isUnit_of_mul_isUnit_right hu))
  obtain ⟨a,ha,ha'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (isUnit_of_mul_isUnit_left hu)
  have h₁ : r (X 1) = X 1 := by simp [r]
  have h₂ : r (X 2) = X 2 := by simp [r,Matrix.cons_val_two]
  have hr : Function.Surjective r := by
    apply surj_variables
    intro i
    fin_cases i
    · let p := f (X 2) - C a * X 0
      have hp : r p = p := fixed_base r h₁ h₂ p ((partial_zero _ _).mp (by simp [p,ha']))
      refine ⟨C a⁻¹ * (X 0 - p),?_⟩
      rw [map_mul,map_sub,hp,show r (X 0) = f (X 2) by simp [r],
        show r (C a⁻¹) = C a⁻¹ from r.commutes _]
      unfold p
      rw [sub_sub_cancel,← mul_assoc,← map_mul,inv_mul_cancel₀ (isUnit_iff_ne_zero.mp ha),
        map_one,one_mul]
      rfl
    · exact ⟨X 1,h₁⟩
    · exact ⟨X 2,h₂⟩
  let j : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k := aeval ![X 2,X 0,X 1]
  have heq : r.comp g = f.comp j := by
    ext i : 1
    fin_cases i
    · change r (g (X 0)) = f (j (X 0))
      rw [e₀];simp [r,j]
    · change r (g (X 1)) = f (j (X 1))
      rw [e₁,fixed_base r h₁ h₂ _ hx];simp [j]
    · change r (g (X 2)) = f (j (X 2))
      rw [e₂,fixed_base r h₁ h₂ _ hy];simp [j,Matrix.cons_val_two]
  have hrg : Function.Surjective (r.comp g) := hr.comp hg
  rw [heq] at hrg
  intro p
  obtain ⟨q,hq⟩ := hrg p
  exact ⟨j q,hq⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k]
variable (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
variable (x : MvPolynomial (Fin 3) k)

lemma shear_plane (h : x ∈ (aeval ![e (X 0),e (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
    MvPolynomial (Fin 3) k).range) (d : ℕ) (c : k) :
    ∃ r : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
      r (X 0) = e (X 0) ∧ r (X 1) = e (X 1) - C c * e (X 0)^d ∧
      x ∈ (aeval ![r (X 0),r (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
        MvPolynomial (Fin 3) k).range := by
  let g : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval ![X 0,X 1 - C c * X 0^d,X 2]
  let j : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval ![X 0,X 1 + C c * X 0^d,X 2]
  have hg : g.comp j = AlgHom.id k _ := by
    ext i;fin_cases i <;> simp [g,j,Matrix.cons_val_two]
  have hj : j.comp g = AlgHom.id k _ := by
    ext i;fin_cases i <;> simp [g,j,Matrix.cons_val_two]
  let r := (AlgEquiv.ofAlgHom g j hg hj).trans e
  have h₀ : r (X 0) = e (X 0) := by change e (g (X 0)) = _;simp [g]
  have h₁ : r (X 1) = e (X 1) - C c * e (X 0)^d := by
    change e (g (X 1)) = _
    simp [g]
    exact e.commutes c
  refine ⟨r,h₀,h₁,?_⟩
  let t : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
    aeval ![X 0, X 1 + C c * X 0^d]
  have ht : (aeval ![r (X 0),r (X 1)]).comp t = aeval ![e (X 0),e (X 1)] := by
    ext i;fin_cases i <;> simp [t,h₀,h₁]
  obtain ⟨u,hu⟩ := h
  exact ⟨t u,(DFunLike.congr_fun ht u).trans hu⟩

lemma swap_plane (h : x ∈ (aeval ![e (X 0),e (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
    MvPolynomial (Fin 3) k).range) :
    ∃ r : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
      r (X 0) = e (X 1) ∧ r (X 1) = e (X 0) ∧
      x ∈ (aeval ![r (X 0),r (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
        MvPolynomial (Fin 3) k).range := by
  let r := (renameEquiv k (Equiv.swap (0 : Fin 3) 1)).trans e
  refine ⟨r,by simp [r],by simp [r],?_⟩
  let t : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 1,X 0]
  have ht : (aeval ![r (X 0),r (X 1)]).comp t = aeval ![e (X 0),e (X 1)] := by
    ext i;fin_cases i <;> simp [t,r]
  obtain ⟨u,hu⟩ := h
  exact ⟨t u,(DFunLike.congr_fun ht u).trans hu⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] [CharZero k]
variable (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)

lemma minor_of_keller (hj : HasInvertibleJacobian f) (hp : 0 < (f (X 0)).degreeOf 0) :
    ∃ i : Fin 3, pderiv 0 (f (X 0)) * pderiv i (f (X 1)) -
      pderiv i (f (X 0)) * pderiv 0 (f (X 1)) ≠ 0 := by
  refine has_minor _ _ (f (X 2)) ?_ hp
  have hu := ((jac_unit f).mp hj).ne_zero
  simp only [jacobianMatrix,Matrix.det_fin_three,Matrix.of_apply] at hu
  convert hu using 2
  ring

theorem minimal_pair (hj : HasInvertibleJacobian f)
    (x : MvPolynomial (Fin 3) k) (hx : f x ∉ Set.range C) (hz : (f x).degreeOf 0 = 0)
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (he : x ∈ (aeval ![e (X 0),e (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range) :
    ∃ r : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
      (f (r (X 0))).degreeOf 0 = 0 ∧
      x ∈ (aeval ![r (X 0),r (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
        MvPolynomial (Fin 3) k).range := by
  classical
  let E := MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k
  let P (r : E) := x ∈ (aeval ![r (X 0),r (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
    MvPolynomial (Fin 3) k).range
  let m (r : E) (i : Fin 3) := (f (r (X i))).degreeOf 0
  have h : ∃ d : ℕ, ∃ r : E, P r ∧ m r 0 + m r 1 = d := ⟨_,e,he,rfl⟩
  obtain ⟨g,hg,hg'⟩ := Nat.find_spec h
  obtain ⟨r,hr,hr',hl⟩ : ∃ r : E, P r ∧ m r 0 + m r 1 = Nat.find h ∧ m r 0 ≤ m r 1 := by
    rcases le_total (m g 0) (m g 1) with hh|hh
    · exact ⟨g,hg,hg',hh⟩
    obtain ⟨r,ha,hb,hr⟩ := swap_plane g x hg
    exact ⟨r,hr,by unfold m;rw [ha,hb,add_comm];exact hg',by unfold m;rw [ha,hb];exact hh⟩
  refine ⟨r,?_,hr⟩
  by_contra hn
  have hm : 0 < m r 0 := Nat.pos_of_ne_zero hn
  have hi := minor_of_keller (f.comp r.toAlgHom) (keller_comp _ _ hj (keller_equiv r)) hm
  obtain ⟨u,hu⟩ := hr
  have hh : aeval ![f (r (X 0)),f (r (X 1))] u = f x := by
    have heq : aeval ![f (r (X 0)),f (r (X 1))] = f.comp (aeval ![r (X 0),r (X 1)]) := by
      ext i;fin_cases i <;> simp
    rw [heq,AlgHom.comp_apply]
    exact congrArg f hu
  obtain ⟨d,c,hc⟩ := lower_degree (f (r (X 0))) (f (r (X 1))) hm hl hi u
    (by rw [hh];exact hx) (by rw [hh];exact hz)
  obtain ⟨t,ht,ht',hp⟩ := shear_plane r x ⟨u,hu⟩ d c
  have hmin : Nat.find h ≤ m t 0 + m t 1 := Nat.find_min' h ⟨t,hp,rfl⟩
  unfold m at hr' hmin
  rw [ht,ht',map_sub,map_mul,map_pow,show f (C c) = C c from f.commutes c] at hmin
  omega
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k]

lemma omits_variable (p q : MvPolynomial (Fin 3) k) (hp : p.degreeOf 0 = 0)
    (hq : q.degreeOf 0 = 0) (u : MvPolynomial (Fin 2) k) :
    (aeval ![p,q] u).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  induction u using MvPolynomial.induction_on with
  | C a => rw [aeval_C,show algebraMap k _ a = C a from rfl,degreeOf_C]
  | add u v hu hv =>
    rw [map_add]
    exact (degreeOf_add_le _ _ _).trans (max_le hu hv)
  | mul_X u i hu =>
    rw [map_mul,aeval_X]
    refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add hu (show (![p,q] i).degreeOf 0 ≤ 0 from ?_))
    fin_cases i
    · exact hp.le
    · exact hq.le

lemma collapse_pair (p q : MvPolynomial (Fin 3) k) (hp : p.degreeOf 0 = 0)
    (hq : q.degreeOf 0 ≠ 0) (u : MvPolynomial (Fin 2) k)
    (hu : (aeval ![p,q] u).degreeOf 0 = 0) :
    aeval ![p,q] u = Polynomial.aeval p ((aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k))) u) := by
  let g : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k := aeval ![p,q]
  have hh := map_dvd g (axis_difference u)
  rw [map_sub,← Polynomial.aeval_algHom_apply,
    show g (X 0) = p by simp [g],show g (X 1) = q by simp [g]] at hh
  have h : (Polynomial.aeval p ((aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k))) u)).degreeOf 0 = 0 := by
    have hz := omits_variable p p hp hp (Polynomial.aeval (X 0) ((aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k))) u))
    rw [← Polynomial.aeval_algHom_apply,show aeval ![p,p] (X 0) = p by simp] at hz
    exact hz
  obtain ⟨r,hr⟩ := hh
  change g u = _
  rw [← sub_eq_zero,hr]
  by_contra hn
  have he := degreeOf_sub_le 0 (g u) (Polynomial.aeval p ((aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k))) u))
  rw [hr,degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),h,
    show (g u).degreeOf 0 = 0 from hu] at he
  omega

lemma linear_parameter (x p : MvPolynomial (Fin 3) k)
    (hx : ∀ c : k, Irreducible (x - C c)) (hp : ¬ IsUnit p)
    (r : Polynomial k) (hr : Polynomial.aeval p r = x) :
    ∃ (c d : k), d ≠ 0 ∧ x = p * C d + C c := by
  let c := r.coeff 0
  obtain ⟨v,hv⟩ := Polynomial.X_dvd_iff.mpr (show (r - Polynomial.C c).coeff 0 = 0 by
    simp [c])
  have e : x - C c = p * Polynomial.aeval p v := by
    have h := congrArg (Polynomial.aeval p) hv
    rw [map_sub,hr,Polynomial.aeval_C,map_mul,Polynomial.aeval_X] at h
    exact h
  have h := ((hx c).isUnit_or_isUnit e).resolve_left hp
  obtain ⟨d,hd,h'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  rw [h'] at e
  exact ⟨c,d,isUnit_iff_ne_zero.mp hd,sub_eq_iff_eq_add.mp e⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] [CharZero k]
variable (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)

lemma noncoordinate_test (h : JacobianConjecture k 2) (hj : HasInvertibleJacobian f)
    (hf : Function.Injective f) (ho : ¬ Function.Surjective f)
    (x : MvPolynomial (Fin 3) k) (hx : ∀ c : k, Irreducible (x - C c))
    (hz : (f x).degreeOf 0 = 0)
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (he : x ∈ (aeval ![e (X 0),e (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range) :
    ∃ (r : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k) (c d : k),
      d ≠ 0 ∧ x = r (X 0) * C d + C c := by
  have hne : f x ∉ Set.range C := by
    rintro ⟨c,hc⟩
    exact (hx c).ne_zero (sub_eq_zero.mpr (hf (hc.symm.trans (f.commutes c).symm)))
  obtain ⟨r,hm,⟨u,hu⟩⟩ := minimal_pair f hj x hne hz e he
  have hn : (f (r (X 1))).degreeOf 0 ≠ 0 := by
    intro hh
    apply ho
    have hh' := plane_preserving (f.comp r.toAlgHom) h (keller_comp _ _ hj (keller_equiv r)) hm hh
    intro p
    obtain ⟨q,hq⟩ := hh' p
    exact ⟨r q,hq⟩
  have hh : aeval ![f (r (X 0)),f (r (X 1))] u = f x := by
    have heq : aeval ![f (r (X 0)),f (r (X 1))] = f.comp (aeval ![r (X 0),r (X 1)]) := by
      ext i;fin_cases i <;> simp
    rw [heq,AlgHom.comp_apply]
    exact congrArg f hu
  have hc := collapse_pair _ _ hm hn u (by rw [hh];exact hz)
  rw [hh,Polynomial.aeval_algHom_apply] at hc
  have hp : ¬ IsUnit (r (X 0)) := by
    intro hu
    have h' := hu.map r.symm
    rw [r.symm_apply_apply] at h'
    have h'' := h'.map (aeval (0 : Fin 3 → k))
    simp at h''
  exact ⟨r,linear_parameter _ _ hx hp _ (hf hc.symm)⟩

lemma affine_after_change (h : JacobianConjecture k 2) (hj : HasInvertibleJacobian f)
    (x : MvPolynomial (Fin 3) k) (a b : k) (ha : a ≠ 0) (he : f x = C a * x + C b)
    (r : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (c d : k) (hd : d ≠ 0) (hx : x = r (X 0) * C d + C c) :
    Function.Surjective f := by
  rw [hx,map_add,map_mul,show f (C d) = C d from f.commutes _,
    show f (C c) = C c from f.commutes _] at he
  apply affine_coordinate h f hj r a ((a*c+b-c)/d) ha
  apply mul_right_cancel₀ (show C d ≠ (0 : MvPolynomial (Fin 3) k) from C_ne_zero.mpr hd)
  rw [add_mul,← map_mul,div_mul_cancel₀ _ hd,map_sub,map_add,map_mul]
  linear_combination he

theorem plane_eigenfunction (h : JacobianConjecture k 2) (hj : HasInvertibleJacobian f)
    (hf : Function.Injective f)
    (x : MvPolynomial (Fin 3) k) (a b : k) (ha : a ≠ 0) (he : f x = C a * x + C b)
    (hx : ∀ c : k, Irreducible (x - C c))
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (hm : x ∈ (aeval ![e (X 0),e (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range) :
    Function.Surjective f := by
  by_contra ho
  let t := e.symm.trans (renameEquiv k (Equiv.swap (0 : Fin 3) 2))
  let g := t.toAlgHom.comp f
  have hg : HasInvertibleJacobian g := keller_comp _ _ (keller_equiv t) hj
  have hi : Function.Injective g := t.injective.comp hf
  have hs : ¬ Function.Surjective g := by
    intro hh
    apply ho
    intro p
    obtain ⟨q,hq⟩ := hh (t p)
    exact ⟨q,t.injective hq⟩
  have ht : (t x).degreeOf 0 = 0 := by
    obtain ⟨u,hu⟩ := hm
    have heq : t.toAlgHom.comp (aeval ![e (X 0),e (X 1)]) = aeval ![X 2,X 1] := by
      ext i;fin_cases i <;> simp [t,Equiv.swap_apply_def]
    have he' : t x = aeval ![X 2,X 1] u := (congrArg t hu.symm).trans (DFunLike.congr_fun heq u)
    rw [he']
    exact omits_variable (X 2) (X 1) (degreeOf_X_of_ne (by decide)) (degreeOf_X_of_ne (by decide)) u
  have hz : (g x).degreeOf 0 = 0 := by
    change (t (f x)).degreeOf 0 = 0
    rw [he,map_add,map_mul,show t (C a) = C a from t.commutes a,show t (C b) = C b from t.commutes b]
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_add_le _ _ _).trans
      (max_le ((degreeOf_C_mul_le _ _ _).trans ht.le) (degreeOf_C _ _).le)
  obtain ⟨r,c,d,hd,hr⟩ := noncoordinate_test g h hg hi hs x hx hz e hm
  exact ho (affine_after_change f h hj x a b ha he r c d hd hr)
end StableImage
end

noncomputable section
namespace StableImage
open Polynomial
variable {M F : Type} [Field M] [Field F] [Algebra M F]

lemma exists_derivative [Algebra.EssFiniteType M F] (h : Algebra.trdeg M F ≠ 0) :
    ∃ D : Derivation M F F, ∃ t, D t ≠ 0 := by
  have hn : ¬ Subsingleton (KaehlerDifferential M F) := by
    intro h'
    have := (Algebra.FormallyUnramified.iff_isSeparable M F).mp
      ((Algebra.formallyUnramified_iff M F).mpr h')
    have := Algebra.IsSeparable.isAlgebraic M F
    exact h trdeg_eq_zero
  have := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨x,hx⟩ := exists_ne (0 : KaehlerDifferential M F)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F hx
  let e := KaehlerDifferential.linearMapEquivDerivation M F (M := F)
  refine ⟨e l,?_⟩
  by_contra! h'
  have hh : e l = 0 := by ext t;exact h' t
  rw [e.injective (hh.trans (map_zero e).symm)] at hl
  exact zero_ne_one hl

lemma coefficient_derivative (D : Derivation M F F)
    (A B : IntermediateField M F) (hd : ∀ x ∈ A, D x ∈ B)
    (x : F) (hx : x ∈ B) (p : Polynomial A) :
    D (aeval x p) - aeval x (derivative p) * D x ∈ B := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_mul,sub_zero]
    exact hd _ a.property
  | add p q ha hb =>
    rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact B.add_mem ha hb
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,map_mul (aeval x) _ X,map_mul (aeval x) _ X,
      aeval_X,D.leibniz,smul_eq_mul,smul_eq_mul]
    convert B.mul_mem hx ih using 1
    ring

lemma derivative_closed [CharZero F] (D : Derivation M F F)
    (A B : IntermediateField M F) (h : A ≤ B) (hd : ∀ x ∈ A, D x ∈ B)
    [Algebra.IsAlgebraic A F] (x : F) (hx : x ∈ B) : D x ∈ B := by
  have hz := coefficient_derivative D A B hd x hx (minpoly A x)
  rw [minpoly.aeval,map_zero,zero_sub] at hz
  have hn := (Algebra.IsSeparable.isSeparable A x).aeval_derivative_ne_zero (minpoly.aeval A x)
  have hr (p : Polynomial A) : aeval x p ∈ B := by
    induction p using Polynomial.induction_on' with
    | add _ _ ha hb => rw [map_add];exact B.add_mem ha hb
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
      exact B.mul_mem (h a.property) (B.toSubalgebra.pow_mem hx n)
  have hs := B.div_mem (B.neg_mem hz) (hr (derivative (minpoly A x)))
  rwa [neg_neg,mul_div_cancel_left₀ _ hn] at hs
end StableImage
end

noncomputable section
namespace StableImage
open Polynomial IntermediateField
open scoped IntermediateField
variable {M F : Type} [Field M] [Field F] [Algebra M F]

lemma algebraic_curve (h : Algebra.trdeg M F ≤ 1) (y : F) (hy : Transcendental M y) :
    Algebra.IsAlgebraic M⟮y⟯ F := by
  let A := M⟮y⟯
  have : Algebra.Transcendental M A := by
    refine ⟨⟨⟨y,mem_adjoin_simple_self M y⟩,fun ha => hy ?_⟩⟩
    exact ha.algHom A.val
  by_contra hn
  have h₁ := Cardinal.one_le_iff_pos.mpr (trdeg_pos M A)
  have : Algebra.Transcendental A F := Algebra.transcendental_iff_not_isAlgebraic.mpr hn
  have h₂ := Cardinal.one_le_iff_pos.mpr (trdeg_pos A F)
  have hh := ((add_le_add h₁ h₂).trans (trdeg_add_le (R := M) (S := A) (A := F))).trans h
  norm_num at hh

variable [CharZero F]

lemma kills_algebraic (D : Derivation M F F) (B : IntermediateField M F)
    (hd : ∀ x ∈ B, D x = 0) (y : F) (hy : IsAlgebraic B y) : D y = 0 := by
  have h (p : Polynomial B) : D (aeval y p) = aeval y (derivative p) * D y := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [aeval_C,derivative_C,map_zero,zero_mul]
      exact hd _ a.property
    | add p q ha hb => rw [map_add,map_add,map_add,map_add,add_mul,ha,hb]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,map_mul (aeval y) _ X,
        map_mul (aeval y) _ X,aeval_X,D.leibniz,smul_eq_mul,smul_eq_mul,ih]
      ring
  have hs := (minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval B y)
  have hh := h (minpoly B y)
  rw [minpoly.aeval,map_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hs

lemma curve_constant (h : Algebra.trdeg M F ≤ 1) (D : Derivation M F F)
    (hn : ∃ t, D t ≠ 0) (y : F) (hy : D y = 0) : IsAlgebraic M y := by
  by_contra he
  have := algebraic_curve h y he
  obtain ⟨t,ht⟩ := hn
  apply ht
  apply kills_algebraic D M⟮y⟯ _ t (Algebra.IsAlgebraic.isAlgebraic _)
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx,hy]
  | algebraMap a => exact D.map_algebraMap _
  | add x y _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | inv x _ ha => rw [D.leibniz_inv,ha,smul_zero]
  | mul x y _ _ ha hb => rw [D.leibniz,ha,hb,smul_zero,smul_zero,add_zero]

lemma normalize_curve (h : Algebra.trdeg M F ≤ 1) (D : Derivation M F F)
    (hn : ∃ t, D t ≠ 0) (B : IntermediateField M F) [Algebra.IsAlgebraic B F] :
    ∃ c : F, c ≠ 0 ∧ ∀ x ∈ B, (c • D) x ∈ B := by
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ B, D y ≠ 0 := by
    by_contra! he
    obtain ⟨t,ht⟩ := hn
    exact ht (kills_algebraic D B he t (Algebra.IsAlgebraic.isAlgebraic _))
  have ht : Transcendental M y := by
    intro ha
    have h' := IsAlgebraic.extendScalars (S := ↥(⊥ : IntermediateField M F))
      (algebraMap M _).injective ha
    apply hy'
    apply kills_algebraic D ⊥ _ y h'
    intro x hx
    obtain ⟨a,rfl⟩ := mem_bot.mp hx
    exact D.map_algebraMap _
  have := algebraic_curve h y ht
  let E := (D y)⁻¹ • D
  have hb : M⟮y⟯ ≤ B := adjoin_simple_le_iff.mpr hy
  refine ⟨_,inv_ne_zero hy',derivative_closed E M⟮y⟯ B hb ?_⟩
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    change (D y)⁻¹ * D y ∈ B
    rw [inv_mul_cancel₀ hy'];exact B.one_mem
  | algebraMap a => rw [E.map_algebraMap];exact B.zero_mem
  | add x y _ _ ha hb => rw [map_add];exact B.add_mem ha hb
  | inv x hx ha =>
    rw [E.leibniz_inv,smul_eq_mul]
    exact B.mul_mem (B.neg_mem (B.toSubalgebra.pow_mem (B.inv_mem (hb hx)) 2)) ha
  | mul x y hx hy ha hy' =>
    rw [E.leibniz,smul_eq_mul,smul_eq_mul]
    exact B.add_mem (B.mul_mem (hb hx) hy') (B.mul_mem (hb hy) ha)
end StableImage
end

noncomputable section
namespace StableImage
open Polynomial
variable {M F : Type} [Field M] [Field F] [Algebra M F]

lemma log_power (D : Derivation M F F) (x w : F) (hx : D x = w*x) (i : ℕ) :
    D (x^i) = (i : F) * w * x^i := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D.leibniz,smul_eq_mul,smul_eq_mul,hx,ih,Nat.cast_succ]
    ring

lemma log_norm (D : Derivation M F F) (B : IntermediateField M F)
    (hd : ∀ a ∈ B, D a ∈ B) (x : F) (hx : x ≠ 0) (hi : IsIntegral B x)
    (w : F) (hw : w ∈ B) (he : D x = w*x) :
    ∃ (d : ℕ) (a : F), 0 < d ∧ a ∈ B ∧ a ≠ 0 ∧ D (x^d / a) = 0 := by
  let p := minpoly B x
  let d := p.natDegree
  have hn : 0 < d := minpoly.natDegree_pos hi
  let a (i : ℕ) : F := p.coeff i
  have h0 : a 0 ≠ 0 := fun h => minpoly.coeff_zero_ne_zero hi hx (Subtype.ext h)
  have h1 : a d = 1 := congrArg Subtype.val ((minpoly.monic hi).coeff_natDegree)
  have hs : ∑ i ∈ Finset.range (d+1), a i * x^i = 0 := by
    have h : aeval x p = 0 := minpoly.aeval B x
    rw [p.as_sum_range_C_mul_X_pow,map_sum] at h
    simp only [map_mul,aeval_C,map_pow,aeval_X] at h
    exact h
  let b (i : ℕ) : B := ⟨D (a i) + ((i : F) - d) * w * a i,
    B.add_mem (hd _ (p.coeff i).property) (B.mul_mem
      (B.mul_mem (B.sub_mem (B.natCast_mem _) (B.natCast_mem _)) hw) (p.coeff i).property)⟩
  have hb : (b d : F) = 0 := by
    change D (a d) + ((d : F) - d) * w * a d = 0
    simp [h1]
  have hz : ∑ i ∈ Finset.range d, (b i : F) * x^i = 0 := by
    have h : ∑ i ∈ Finset.range (d+1), (b i : F) * x^i = 0 := by
      trans D (∑ i ∈ Finset.range (d+1), a i * x^i) -
        d*w*(∑ i ∈ Finset.range (d+1), a i * x^i)
      · rw [map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change (D (a i) + ((i : F) - d) * w * a i) * x^i = _
        rw [D.leibniz,smul_eq_mul,smul_eq_mul,log_power D x w he]
        ring
      rw [hs,map_zero,mul_zero,sub_zero]
    rwa [Finset.sum_range_succ,hb,zero_mul,add_zero] at h
  let q := ∑ i ∈ Finset.range d, C (b i) * X^i
  have hq : aeval x q = 0 := by
    unfold q
    simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X]
    exact hz
  have hq' : q = 0 := by
    by_contra h
    have hh := natDegree_le_of_dvd (minpoly.dvd B x hq) h
    have hl : q.natDegree ≤ d-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      rw [C_mul_X_pow_eq_monomial]
      exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hi;omega)
    change d ≤ _ at hh
    omega
  have hb0 : b 0 = 0 := by
    have hc : q.coeff 0 = b 0 := by
      unfold q
      rw [finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
      · simp
      · intro i _ hi
        rw [coeff_C_mul_X_pow,if_neg (Ne.symm hi)]
    rw [← hc,hq',coeff_zero]
  have ha : D (a 0) = d*w*a 0 := by
    have hb' : D (a 0) + ((0 : ℕ) - (d : F)) * w * a 0 = 0 := congrArg Subtype.val hb0
    simp only [Nat.cast_zero,zero_sub,neg_mul,← sub_eq_add_neg] at hb'
    exact sub_eq_zero.mp hb'
  refine ⟨d,a 0,hn,(p.coeff 0).property,h0,?_⟩
  rw [D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_power D x w he,ha]
  ring
end StableImage
end

noncomputable section
namespace StableImage
open IntermediateField Module
variable {k F : Type} [Field k] [Field F] [Algebra k F]

lemma tail_relation (v : ℕ → F) (T : Submodule k F) [FiniteDimensional k T]
    (ht : ∀ i, v i ∈ T) :
    ∃ j : ℕ, v j ∈ Submodule.span k (v '' Set.Ici (j+1)) := by
  classical
  let W (i : ℕ) := Submodule.span k (v '' Set.Ici i)
  have h (i) : W i ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,_,rfl⟩;exact ht t
  have hi (i) : FiniteDimensional k (W i) :=
    FiniteDimensional.of_injective (Submodule.inclusion (h i)) (Submodule.inclusion_injective _)
  have he : ∃ m : ℕ, ∃ i, finrank k (W i) = m := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec he
  have hs : W (j+1) ≤ W j :=
    Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ j)))
  have hl : finrank k (W j) ≤ finrank k (W (j+1)) :=
    hj.trans_le (Nat.find_min' he ⟨j+1,rfl⟩)
  have eq := Submodule.eq_of_le_of_finrank_le hs hl
  refine ⟨j,?_⟩
  change v j ∈ W (j+1)
  rw [eq]
  exact Submodule.subset_span ⟨j,Set.self_mem_Ici,rfl⟩

variable [CharZero F]
lemma power_in_field (M B : IntermediateField k F) (hm : M ≤ B)
    (h : Algebra.trdeg M F ≤ 1)
    (hb : ∀ x : F, IsAlgebraic M x → x ∈ B) [Algebra.IsAlgebraic B F]
    (D : Derivation M F F) (hn : ∃ t, D t ≠ 0)
    (v : ℕ → F) (hv : ∀ i, v i ≠ 0) (j : ℕ) (ht : ∀ i, j+1 ≤ i → v i ∈ B)
    (hr : D (v j) / v j ∈ Submodule.span k ((fun i => D (v i) / v i) '' Set.Ici (j+1))) :
    ∃ d : ℕ, 0 < d ∧ v j ^ d ∈ B := by
  let A := extendScalars hm
  have : Algebra.IsAlgebraic A F := by
    apply Algebra.isAlgebraic_def.mpr
    intro x
    exact Algebra.IsAlgebraic.isAlgebraic (R := B) x
  obtain ⟨c,hc,hd⟩ := normalize_curve h D hn A
  let E := c • D
  have hh (x : F) (hx : x ∈ Submodule.span k ((fun i => D (v i) / v i) '' Set.Ici (j+1))) :
      c*x ∈ B := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      rw [← mul_div_assoc]
      exact B.div_mem (hd _ (ht i hi)) (ht i hi)
    | zero => rw [mul_zero];exact B.zero_mem
    | add x y _ _ a b => rw [mul_add];exact B.add_mem a b
    | smul r x _ a =>
      rw [mul_smul_comm]
      exact B.toSubalgebra.smul_mem a r
  have hw := hh _ hr
  rw [← mul_div_assoc] at hw
  obtain ⟨d,a,hp,ha,ha',hz⟩ := log_norm E A hd (v j) (hv j)
    (Algebra.IsAlgebraic.isAlgebraic _).isIntegral (E (v j)/v j) hw
    (div_mul_cancel₀ _ (hv j)).symm
  have he : ∃ t, E t ≠ 0 := by
    obtain ⟨t,ht⟩ := hn
    exact ⟨t,mul_ne_zero hc ht⟩
  have hmem := hb _ (curve_constant h E he _ hz)
  refine ⟨d,hp,?_⟩
  simpa only [div_mul_cancel₀ _ ha'] using B.mul_mem hmem ha
end StableImage
end

noncomputable section
namespace StableImage
variable {k A : Type} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]

lemma prime_log [WfDvdMonoid A] (D : Derivation k A A)
    (s : A) (hs : s ≠ 0) (hd : D s = 0) (p : A) (hp : Prime p)
    (h : p ∣ s) : p ∣ D p := by
  have hfin := FiniteMultiplicity.of_not_isUnit hp.not_isUnit hs
  obtain ⟨a,ha,hn⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨n,h₁⟩ : ∃ n, multiplicity p s = n+1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro e
    rw [e,pow_zero,one_mul] at ha
    exact hn (ha ▸ h)
  rw [h₁] at ha
  have he : p * D a + a * ((n+1 : ℕ) : A) * D p = 0 := by
    rw [ha,D.leibniz,D.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
      Nat.add_sub_cancel,smul_eq_mul,pow_succ] at hd
    apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
    rw [mul_zero]
    linear_combination hd
  have hdv : p ∣ a * ((n+1 : ℕ) : A) * D p := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hu : IsUnit (((n+1 : ℕ) : A)) := by
    simpa using (isUnit_iff_ne_zero.mpr (show ((n+1 : ℕ) : k) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)).map
      (algebraMap k A)
  exact (hp.dvd_or_dvd hdv).resolve_left (fun h' =>
    hp.not_isUnit (isUnit_of_dvd_unit ((hp.dvd_or_dvd h').resolve_left hn) hu))

lemma factor_log [UniqueFactorizationMonoid A] (D : Derivation k A A)
    (s : A) (hs : s ≠ 0) (hd : D s = 0) (x : A) (hx : x ∣ s) : x ∣ D x := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [map_zero]
  | h₂ x hunit => exact hunit.dvd
  | h₃ a p _ hp ih =>
    have ha := ih ((dvd_mul_left a p).trans hx)
    have h := prime_log D s hs hd p hp ((dvd_mul_right p a).trans hx)
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact dvd_add (mul_dvd_mul_left _ ha) (by rw [mul_comm a];exact mul_dvd_mul_right h _)
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma derivation_bound (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) :
    ∃ N : ℕ, ∀ p, (D p).totalDegree ≤ N + p.totalDegree := by
  let m (i : Fin n) := (D (X i)).totalDegree
  let N := Finset.univ.sup m
  have hs (p : MvPolynomial (Fin n) k) :
      (∑ i : Fin n, D (X i) • pderiv i) p = ∑ i : Fin n, D (X i) * pderiv i p := by
    let ev : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) →+
        MvPolynomial (Fin n) k := ⟨⟨fun d => d p,rfl⟩,fun _ _ => rfl⟩
    exact map_sum ev (fun i => D (X i) • pderiv i) _
  have hh : D = ∑ i : Fin n, (D (X i)) • pderiv i := by
    apply derivation_ext
    intro j
    rw [hs];simp [pderiv_X,Pi.single_apply]
  refine ⟨N,fun p => ?_⟩
  rw [hh,hs]
  apply totalDegree_finsetSum_le
  intro i hi
  apply (totalDegree_mul ..).trans
  apply Nat.add_le_add (Finset.le_sup (f := m) hi)
  by_cases h : pderiv i p = 0
  · rw [h,totalDegree_zero];exact Nat.zero_le _
  exact (totalDegree_pderiv_lt h).le

lemma bounded_logs [CharZero k]
    (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) :
    ∃ N : ℕ, ∀ s, s ≠ 0 → D s = 0 → ∀ x, x ∣ s →
      ∃ q ∈ restrictTotalDegree (Fin n) k N, D x = x*q := by
  obtain ⟨N,hn⟩ := derivation_bound D
  refine ⟨N,fun s hs hd x hx => ?_⟩
  obtain ⟨q,hq⟩ := factor_log D s hs hd x hx
  refine ⟨q,(mem_restrictTotalDegree ..).mpr ?_,hq⟩
  by_cases h : q = 0
  · rw [h,totalDegree_zero];exact Nat.zero_le _
  have h' := hn x
  have hn' : x ≠ 0 := by rintro rfl;exact hs (zero_dvd_iff.mp hx)
  rw [hq,totalDegree_mul_of_isDomain hn' h] at h'
  omega

lemma clear_derivative {F : Type} [Field F] [Algebra k F]
    [Algebra (MvPolynomial (Fin n) k) F] [IsScalarTower k (MvPolynomial (Fin n) k) F]
    [IsFractionRing (MvPolynomial (Fin n) k) F] (D : Derivation k F F) :
    ∃ (b : F) (E : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)),
      b ≠ 0 ∧ ∀ p, algebraMap (MvPolynomial (Fin n) k) F (E p) =
        b * D (algebraMap (MvPolynomial (Fin n) k) F p) := by
  let A := MvPolynomial (Fin n) k
  let j := algebraMap A F
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun i : Fin n => D (j (X i)))
  choose a ha using hb
  let E := mkDerivation k a
  have hi := IsFractionRing.injective A F
  refine ⟨j b,E,fun h => (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
    (hi (h.trans (map_zero _).symm)),?_⟩
  intro p
  change j (E p) = j b * D (j p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show E (C c) = 0 from E.map_algebraMap c,map_zero,
      show j (C c) = algebraMap k F c from (IsScalarTower.algebraMap_apply k A F c).symm,
      D.map_algebraMap,mul_zero]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,mul_add,hp,hq]
  | mul_X p i hp =>
    have h : j (E (X i)) = j b * D (j (X i)) := by
      rw [show E (X i) = a i from mkDerivation_X k a i]
      exact (ha i).trans (Algebra.smul_def _ _)
    rw [E.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul,
      D.leibniz,smul_eq_mul,smul_eq_mul,h,hp]
    ring
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial Module
variable {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Type} [Field F] [Algebra k F]
    [Algebra (MvPolynomial (Fin n) k) F] [IsScalarTower k (MvPolynomial (Fin n) k) F]
    [IsFractionRing (MvPolynomial (Fin n) k) F]

lemma span_logs (D : Derivation k F F) (v : ℕ → MvPolynomial (Fin n) k)
    (hv : ∀ i, ∃ s, s ≠ 0 ∧ D (algebraMap (MvPolynomial (Fin n) k) F s) = 0 ∧ v i ∣ s) :
    ∃ T : Submodule k F, FiniteDimensional k T ∧
      ∀ i, D (algebraMap (MvPolynomial (Fin n) k) F (v i)) /
        algebraMap (MvPolynomial (Fin n) k) F (v i) ∈ T := by
  let R := MvPolynomial (Fin n) k
  let j := IsScalarTower.toAlgHom k R F
  have hi : Function.Injective j := IsFractionRing.injective R F
  obtain ⟨b,E,hb,he⟩ := clear_derivative (n := n) D
  obtain ⟨N,hn⟩ := bounded_logs E
  let W := restrictTotalDegree (Fin n) k N
  let L : W →ₗ[k] F := b⁻¹ • (j.toLinearMap.comp W.subtype)
  refine ⟨L.range,inferInstance,?_⟩
  intro i
  obtain ⟨s,hs,hd,hdv⟩ := hv i
  have hv' : j (v i) ≠ 0 := by
    intro h
    have hz := hi (h.trans (map_zero _).symm)
    rw [hz,zero_dvd_iff] at hdv
    exact hs hdv
  have hs' : E s = 0 := hi (by rw [map_zero];exact (he s).trans (by rw [hd,mul_zero]))
  obtain ⟨q,hq,heq⟩ := hn s hs hs' (v i) hdv
  refine ⟨⟨q,hq⟩,?_⟩
  have hh : j (v i) * j q = b * D (j (v i)) := (map_mul j (v i) q).symm.trans
    ((congrArg j heq.symm).trans (he _))
  change b⁻¹ * j q = D (j (v i)) / j (v i)
  rw [eq_div_iff hv',mul_assoc,mul_comm (j q),hh,inv_mul_cancel_left₀ hb]

lemma descent_index [CharZero F] [Algebra.EssFiniteType k F]
    (M : IntermediateField k F) (h : Algebra.trdeg M F = 1)
    (v : ℕ → MvPolynomial (Fin n) k)
    (hv : ∀ i, ∃ s, s ≠ 0 ∧ algebraMap (MvPolynomial (Fin n) k) F s ∈ M ∧ v i ∣ s) :
    ∃ j : ℕ, ∀ B : IntermediateField k F, M ≤ B → Algebra.IsAlgebraic B F →
      (∀ x : F, IsAlgebraic M x → x ∈ B) →
      (∀ i, j+1 ≤ i → algebraMap (MvPolynomial (Fin n) k) F (v i) ∈ B) →
      ∃ d : ℕ, 0 < d ∧ algebraMap (MvPolynomial (Fin n) k) F (v j)^d ∈ B := by
  let R := MvPolynomial (Fin n) k
  let w (i : ℕ) := algebraMap R F (v i)
  have hw (i : ℕ) : w i ≠ 0 := by
    intro hh
    obtain ⟨s,hs,_,hd⟩ := hv i
    have hz := IsFractionRing.injective R F (hh.trans (map_zero _).symm)
    rw [hz,zero_dvd_iff] at hd
    exact hs hd
  have := Algebra.EssFiniteType.of_comp k M F
  obtain ⟨D,hd⟩ := exists_derivative (h.trans_ne one_ne_zero)
  obtain ⟨T,ht,ht'⟩ := span_logs (D.restrictScalars k) v (by
    intro i
    obtain ⟨s,hs,hm,hd⟩ := hv i
    exact ⟨s,hs,D.map_algebraMap (⟨_,hm⟩ : M),hd⟩)
  obtain ⟨j,hj⟩ := tail_relation (fun i => D (w i) / w i) T ht'
  exact ⟨j,fun B hm _ hb ht => power_in_field M B hm h.le hb D hd w hw j ht hj⟩
end StableImage
end

noncomputable section
namespace StableImage
open IntermediateField MvPolynomial OMA.S_mo_296279
variable {k F : Type} [Field k] [Field F] [Algebra k F]

lemma full_image_algebraic (h : Algebra.trdeg k F = 3) (g : F →ₐ[k] F) :
    Algebra.IsAlgebraic g.fieldRange F := by
  let j : F →ₐ[k] g.fieldRange := g.codRestrict g.fieldRange.toSubalgebra fun x => ⟨x,rfl⟩
  have hi : Function.Injective j := fun x y hh => g.injective (congrArg Subtype.val hh)
  have ht := trdeg_le_of_injective j hi
  by_contra hn
  have : Algebra.Transcendental g.fieldRange F :=
    Algebra.transcendental_iff_not_isAlgebraic.mpr hn
  have hh := (add_le_add ht (Cardinal.one_le_iff_pos.mpr (trdeg_pos g.fieldRange F))).trans
    (trdeg_add_le (R := k) (S := g.fieldRange) (A := F))
  rw [h] at hh
  norm_num at hh

variable [Algebra (MvPolynomial (Fin 3) k) F] [IsScalarTower k (MvPolynomial (Fin 3) k) F]
    [IsFractionRing (MvPolynomial (Fin 3) k) F]

lemma three_rank : Algebra.trdeg k F = 3 := by
  let R := MvPolynomial (Fin 3) k
  have h := trdeg_add_eq (R := k) (S := R) (A := F)
  have : Algebra.IsAlgebraic R F := by
    apply Algebra.isAlgebraic_def.mpr
    intro x
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a,?_,?_⟩
    · intro e
      have he := congrArg (fun q => Polynomial.coeff q 1) e
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hb)
        (by simpa [Polynomial.coeff_C_mul_X,Polynomial.coeff_C] using he)
    · have hb' : algebraMap R F b ≠ 0 := fun h => (mem_nonZeroDivisors_iff_ne_zero.mp hb)
        (IsFractionRing.injective R F (h.trans (map_zero _).symm))
      rw [map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,
        mul_div_cancel₀ _ hb',sub_self]
  have hz : Algebra.trdeg R F = 0 := trdeg_eq_zero
  rw [hz,add_zero] at h
  rw [← h]
  simp [R,MvPolynomial.trdeg_of_isDomain]

lemma curve_rank (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin 3) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x).val = f x) (hr : Algebra.trdeg k S = 2) :
    let ι := algebraMap (MvPolynomial (Fin 3) k) F
    let M := IntermediateField.adjoin k (Set.range fun x : S => ι x)
    Algebra.trdeg M F = 1 := by
  intro ι M
  let R := MvPolynomial (Fin 3) k
  let j : S →ₐ[k] M := ((IsScalarTower.toAlgHom k R F).comp S.val).codRestrict M.toSubalgebra
    (fun x => IntermediateField.subset_adjoin k _ (Set.mem_range_self x))
  have hi : Function.Injective j := fun _ _ h =>
    Subtype.ext (IsFractionRing.injective R F (congrArg Subtype.val h))
  have ht := trdeg_le_of_injective j hi
  obtain ⟨i,hi⟩ := invariant_trans (F := F) f hf hj ho S e he
  have : Algebra.Transcendental M F := ⟨⟨_,hi⟩⟩
  refine le_antisymm ?_ (Cardinal.one_le_iff_pos.mpr (trdeg_pos M F))
  by_contra! h
  have hl : (2 : Cardinal) ≤ Algebra.trdeg M F := by
    by_contra! h'
    have h'' : Algebra.trdeg M F < ((1 : ℕ) : Cardinal) + 1 := by norm_num;exact h'
    exact h.not_ge (by simpa using Cardinal.lt_natCast_add_one_iff.mp h'')
  have hh := (add_le_add ht hl).trans (trdeg_add_le (R := k) (S := M) (A := F))
  rw [hr,three_rank (k := k) (F := F)] at hh
  norm_num at hh
end StableImage
end

noncomputable section
namespace StableImage
open IntermediateField MvPolynomial OMA.S_mo_296279
variable {k : Type} [Field k] [CharZero k]

lemma factor_power_image (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hf : Function.Injective f) (hj : HasInvertibleJacobian f) (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin 3) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x).val = f x) (hr : Algebra.trdeg k S = 2)
    (s : S) (hs : s.val ≠ 0) (x : MvPolynomial (Fin 3) k) (hx : x ∣ s.val) :
    ∃ d : ℕ, 0 < d ∧ ∃ y, f y = x^d := by
  let R := MvPolynomial (Fin 3) k
  let F := FractionRing R
  let ι := algebraMap R F
  let M := IntermediateField.adjoin k (Set.range fun x : S => ι x)
  have : Algebra.EssFiniteType R F :=
    Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors R)
  have := Algebra.EssFiniteType.comp k R F
  let u := (IsScalarTower.toAlgHom k R F).comp f
  have hu : Function.Injective u := (IsFractionRing.injective R F).comp hf
  let h : F →ₐ[k] F := IsFractionRing.liftAlgHom hu
  have hh (x : R) : h (ι x) = ι (f x) := by
    unfold h ι
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    rfl
  have hm : M.map h = M := by
    unfold M
    rw [adjoin_map]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨e w,by change ι (e w) = h (ι w);rw [he,hh]⟩
    · rintro ⟨w,rfl⟩
      refine ⟨_,⟨e.symm w,rfl⟩,?_⟩
      rw [hh,← he,e.apply_symm_apply]
  have hp : Algebra.trdeg M F = 1 := curve_rank f hf hj ho S e he hr
  let v (i : ℕ) := (⇑f)^[i] x
  have hv (i : ℕ) : ∃ s, s ≠ 0 ∧ ι s ∈ M ∧ v i ∣ s := by
    have hv' : (⇑f)^[i] s.val ∈ S := by
      induction i with
      | zero => exact s.property
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (he ⟨_,ih⟩) ▸ (e ⟨_,ih⟩).property
    refine ⟨_,?_,IntermediateField.subset_adjoin k _ (Set.mem_range_self (⟨_,hv'⟩ : S)),?_⟩
    · intro hz
      apply hs
      apply hf.iterate i
      exact hz.trans (by rw [← AlgHom.coe_pow,map_zero])
    · simpa only [AlgHom.coe_pow] using (map_dvd (f^i) hx)
  obtain ⟨j,hj'⟩ := descent_index M hp v hv
  let B := (h^(j+1)).fieldRange
  have hB (z : F) (hz : IsAlgebraic M z) : z ∈ B := by
    obtain ⟨y,hy⟩ := algebraic_in_range h M hm z hz (j+1)
    exact ⟨y,by change (h^(j+1)) y = z;rw [AlgHom.coe_pow];exact hy⟩
  have hM : M ≤ B := fun z hz => hB z (isAlgebraic_algebraMap (⟨z,hz⟩ : M))
  have hi : Function.Semiconj ι f h := fun z => (hh z).symm
  have hv' (i : ℕ) (hl : j+1 ≤ i) : ι (v i) ∈ B := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
    refine ⟨(⇑h)^[n] (ι x),?_⟩
    change (h ^ (j+1)) _ = ι ((⇑f)^[j+1+n] x)
    rw [AlgHom.coe_pow,hi.iterate_right,Function.iterate_add_apply _ (j+1) n]
  obtain ⟨d,hd,z,hz⟩ := hj' B hM (full_image_algebraic three_rank _) hB hv'
  change (h^(j+1)) z = ι (v j)^d at hz
  rw [AlgHom.coe_pow,← map_pow] at hz
  obtain ⟨y,hy⟩ := keller_preimage_iterate f hf hj h.toRingHom hh _ _ z hz
  refine ⟨d,hd,y,hf.iterate j ?_⟩
  rw [← Function.iterate_succ_apply,hy]
  unfold v
  rw [← AlgHom.coe_pow,map_pow]
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial OMA.S_mo_296279
variable {k : Type} [Field k] {n : ℕ}
variable (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)

lemma derivative_divides (hj : HasInvertibleJacobian f)
    (x p : MvPolynomial (Fin n) k) (hx : x^2 ∣ f p) (i : Fin n) :
    x ∣ f (pderiv i p) := by
  have hd (j : Fin n) : x ∣ pderiv j (f p) := by
    obtain ⟨r,hr⟩ := hx
    rw [hr,pow_two,pderiv_mul,pderiv_mul]
    refine ⟨pderiv j x*r+pderiv j x*r+x*pderiv j r,by ring⟩
  let J := jacobianMatrix f
  let v (j : Fin n) := f (pderiv j p)
  have hv : J.mulVec v = fun j => pderiv j (f p) := by
    funext j
    exact (pderiv_algHom f p j).symm
  have hi : J⁻¹.mulVec (fun j => pderiv j (f p)) = v := by
    rw [← hv,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ((jac_unit f).mp hj),Matrix.one_mulVec]
  change x ∣ v i
  rw [← hi,Matrix.mulVec,dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hd j) _

lemma prime_factor_simple [CharZero k] (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (x p : MvPolynomial (Fin n) k) (hp : Prime p)
    (d : ℕ) (h : f p ∣ x^d) : ¬ x^2 ∣ f p := by
  intro hh
  have hd (i : Fin n) : pderiv i p = 0 := by
    have hm := h.trans (pow_dvd_pow_of_dvd (derivative_divides f hj x p hh i) d)
    rw [← map_pow] at hm
    have h' := hp.dvd_of_dvd_pow (keller_prime_divides f hf hj hp _ hm)
    by_contra hn
    obtain ⟨q,hq⟩ := h'
    have he := totalDegree_pderiv_lt hn
    rw [hq] at he hn
    rw [totalDegree_mul_of_isDomain hp.ne_zero (right_ne_zero_of_mul hn)] at he
    omega
  have he := eq_constant_of_pderiv_zero p hd
  have hc : coeff 0 p ≠ 0 := fun h => hp.ne_zero (he.trans (by rw [h,map_zero]))
  exact hp.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C)

lemma prime_in_image [CharZero k] (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (x : MvPolynomial (Fin n) k) (hx : Prime x)
    (d : ℕ) (hd : 0 < d) (y : MvPolynomial (Fin n) k) (hy : f y = x^d) :
    ∃ z, f z = x := by
  have hy' : y ≠ 0 := fun he => pow_ne_zero d hx.ne_zero (by rw [← hy,he,map_zero])
  have hu : ¬IsUnit y := by
    intro h
    apply hx.not_isUnit
    exact isUnit_of_dvd_unit (dvd_pow_self x hd.ne') (hy ▸ h.map f)
  obtain ⟨p,hp,hpy⟩ := WfDvdMonoid.exists_irreducible_factor hu hy'
  have hh : f p ∣ x^d := hy ▸ map_dvd f hpy
  obtain ⟨m,_,hm⟩ := (dvd_prime_pow hx d).mp hh
  have h₀ : m ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hm
    exact hp.not_isUnit (isUnit_of_dvd_one (keller_prime_divides f hf hj hp.prime 1
      (by rw [map_one];exact hm.dvd)))
  have h₂ : m < 2 := by
    by_contra! h
    exact prime_factor_simple f hf hj x p hp.prime d hh
      ((pow_dvd_pow x h).trans hm.symm.dvd)
  rw [show m = 1 by omega,pow_one] at hm
  obtain ⟨a,ha⟩ := hm
  obtain ⟨c,_,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp a.isUnit
  exact ⟨p * C c,by rw [map_mul,show f (C c) = C c from f.commutes _,← hc,ha]⟩
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial OMA.S_mo_296279
variable {k : Type} [Field k] [CharZero k]
variable (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)

lemma vertical_in_image (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin 3) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x).val = f x) (hr : Algebra.trdeg k S = 2)
    (s : S) (hs : s.val ≠ 0) (x : MvPolynomial (Fin 3) k) (hx : x ∣ s.val) :
    ∃ y, f y = x := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact ⟨0,map_zero _⟩
  | h₂ x hu =>
    obtain ⟨a,_,rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    exact ⟨_,f.commutes a⟩
  | h₃ a p _ hp ih =>
    obtain ⟨d,hd,y,hy⟩ := factor_power_image f hf hj ho S e he hr s hs p
      ((dvd_mul_right _ _).trans hx)
    obtain ⟨z,hz⟩ := prime_in_image f hf hj p hp d hd y hy
    obtain ⟨w,hw⟩ := ih ((dvd_mul_left _ _).trans hx)
    exact ⟨z*w,by rw [map_mul,hz,hw]⟩

theorem factorially_closed (hf : Function.Injective f) (hj : HasInvertibleJacobian f)
    (ho : ¬ Function.Surjective f)
    (S : Subalgebra k (MvPolynomial (Fin 3) k)) (e : S ≃ₐ[k] S)
    (he : ∀ x : S, (e x).val = f x) (hr : Algebra.trdeg k S = 2)
    (hs : ∀ x, x ∈ S ↔ ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x)
    (s x : MvPolynomial (Fin 3) k) (hn : s ≠ 0) (hm : s ∈ S) (hx : x ∣ s) :
    x ∈ S := by
  apply (hs x).mpr
  intro m
  induction m generalizing s x with
  | zero => exact ⟨x,rfl⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := vertical_in_image f hf hj ho S e he hr ⟨s,hm⟩ hn x hx
    let t := e.symm ⟨s,hm⟩
    have ht : f t = s := by rw [← he];unfold t;rw [e.apply_symm_apply]
    have ht₀ : t.val ≠ 0 := by intro h;apply hn;rw [← ht,h,map_zero]
    have h := keller_divides f hf hj z t (by rw [hz,ht];exact hx)
    obtain ⟨y,hy⟩ := ih t z ht₀ t.property h
    exact ⟨y,by rw [Function.iterate_succ_apply',hy,hz]⟩
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] [CharZero k]
variable (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)

lemma one_variable_source (h : JacobianConjecture k 2) (hj : HasInvertibleJacobian f)
    (hf : Function.Injective f) (ho : ¬ Function.Surjective f)
    (x : MvPolynomial (Fin 3) k) (hx : x ∉ Set.range C)
    (hz : (f x).degreeOf 0 = 0)
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (he : x ∈ (aeval ![e (X 0),e (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range) :
    ∃ (r : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k) (u : Polynomial k),
      x = Polynomial.aeval (r (X 0)) u := by
  have hne : f x ∉ Set.range C := by
    rintro ⟨c,hc⟩
    exact hx ⟨c,hf ((f.commutes c).trans hc)⟩
  obtain ⟨r,hm,⟨u,hu⟩⟩ := minimal_pair f hj x hne hz e he
  have hn : (f (r (X 1))).degreeOf 0 ≠ 0 := by
    intro hh
    apply ho
    have hh' := plane_preserving (f.comp r.toAlgHom) h (keller_comp _ _ hj (keller_equiv r)) hm hh
    intro p
    obtain ⟨q,hq⟩ := hh' p
    exact ⟨r q,hq⟩
  have hh : aeval ![f (r (X 0)),f (r (X 1))] u = f x := by
    have heq : aeval ![f (r (X 0)),f (r (X 1))] = f.comp (aeval ![r (X 0),r (X 1)]) := by
      ext i;fin_cases i <;> simp
    rw [heq,AlgHom.comp_apply]
    exact congrArg f hu
  have hc := collapse_pair _ _ hm hn u (by rw [hh];exact hz)
  rw [hh,Polynomial.aeval_algHom_apply] at hc
  exact ⟨r,(aeval (R := k) (fun j : Fin 2 => if j = 1 then 0 else Polynomial.X (R := k))) u,hf hc⟩

lemma plane_transition (h : JacobianConjecture k 2) (hj : HasInvertibleJacobian f)
    (hf : Function.Injective f) (ho : ¬ Function.Surjective f)
    (x : MvPolynomial (Fin 3) k) (hx : x ∉ Set.range C)
    (b e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (hb : x ∈ (aeval ![b (X 0),b (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range)
    (hm : f x ∈ (aeval ![e (X 0),e (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range) :
    ∃ (r : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k) (u : Polynomial k),
      x = Polynomial.aeval (r (X 0)) u := by
  let t := e.symm.trans (renameEquiv k (Equiv.swap (0 : Fin 3) 2))
  let g := t.toAlgHom.comp f
  have hg : HasInvertibleJacobian g := keller_comp _ _ (keller_equiv t) hj
  have hi : Function.Injective g := t.injective.comp hf
  have hs : ¬ Function.Surjective g := by
    intro hh
    apply ho
    intro p
    obtain ⟨q,hq⟩ := hh (t p)
    exact ⟨q,t.injective hq⟩
  have ht : (t (f x)).degreeOf 0 = 0 := by
    obtain ⟨u,hu⟩ := hm
    have heq : t.toAlgHom.comp (aeval ![e (X 0),e (X 1)]) = aeval ![X 2,X 1] := by
      ext i;fin_cases i <;> simp [t,Equiv.swap_apply_def]
    have he' : t (f x) = aeval ![X 2,X 1] u := (congrArg t hu.symm).trans (DFunLike.congr_fun heq u)
    rw [he']
    exact omits_variable (X 2) (X 1) (degreeOf_X_of_ne (by decide)) (degreeOf_X_of_ne (by decide)) u
  exact one_variable_source g h hg hi hs x hx ht b hb
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial OMA.S_mo_296279
variable {k : Type} [Field k] [CharZero k]
variable (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)

lemma one_coordinate_map (h : JacobianConjecture k 2)
    (hj : HasInvertibleJacobian f) (p q : Polynomial k)
    (hp : Polynomial.aeval (f (X 0)) p ∉ Set.range C)
    (he : Polynomial.aeval (f (X 0)) p = Polynomial.aeval (X 0) q) :
    Function.Surjective f := by
  have hn : Polynomial.aeval (f (X 0)) (Polynomial.derivative p) ≠ 0 := by
    intro hz
    apply hp
    refine ⟨_,(eq_constant_of_pderiv_zero _ ?_).symm⟩
    intro i
    rw [Derivation.map_aeval,hz,zero_smul]
  have hd (i : Fin 3) (hi : i ≠ 0) : pderiv i (f (X 0)) = 0 := by
    have e := congrArg (pderiv i) he
    rw [Derivation.map_aeval,Derivation.map_aeval,pderiv_X_of_ne (Ne.symm hi),
      smul_zero,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hn
  have hu := (jac_unit f).mp hj
  have h₀ : IsUnit (pderiv 0 (f (X 0))) := by
    apply isUnit_of_dvd_unit _ hu
    simp only [jacobianMatrix,Matrix.det_fin_three,Matrix.of_apply,hd 1 (by decide),hd 2 (by decide)]
    refine ⟨pderiv 1 (f (X 1)) * pderiv 2 (f (X 2)) -
      pderiv 2 (f (X 1)) * pderiv 1 (f (X 2)),by ring⟩
  obtain ⟨a,ha,heq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h₀
  have hc := eq_constant_of_pderiv_zero (f (X 0) - C a * X 0) (by
    intro i
    by_cases hi : i = 0
    · subst i;simp [heq]
    · simp [hd i hi,pderiv_X_of_ne (Ne.symm hi)])
  exact affine_first h f hj a _ (isUnit_iff_ne_zero.mp ha)
    ((sub_eq_iff_eq_add.mp hc).trans (add_comm _ _))

lemma univariate_transition (h : JacobianConjecture k 2) (hj : HasInvertibleJacobian f)
    (x : MvPolynomial (Fin 3) k) (hx : f x ∉ Set.range C)
    (r s : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (p q : Polynomial k) (hp : x = Polynomial.aeval (r (X 0)) p)
    (hq : f x = Polynomial.aeval (s (X 0)) q) :
    Function.Surjective f := by
  let g := s.symm.toAlgHom.comp (f.comp r.toAlgHom)
  have hg := keller_comp _ _ (keller_equiv s.symm) (keller_comp _ _ hj (keller_equiv r))
  have he : Polynomial.aeval (g (X 0)) p = s.symm (f x) := by
    change Polynomial.aeval (s.symm.toAlgHom (f (r (X 0)))) p = _
    rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply,← hp]
    rfl
  have hn : Polynomial.aeval (g (X 0)) p ∉ Set.range C := by
    rw [he]
    rintro ⟨c,hc⟩
    exact hx ⟨c,s.symm.injective ((s.symm.commutes c).trans hc)⟩
  have heq : Polynomial.aeval (g (X 0)) p = Polynomial.aeval (X 0) q := by
    rw [he,hq]
    change s.symm.toAlgHom (Polynomial.aeval (s (X 0)) q) = _
    rw [← Polynomial.aeval_algHom_apply,show s.symm.toAlgHom (s (X 0)) = X 0 from
      s.symm_apply_apply _]
  intro y
  obtain ⟨z,hz⟩ := one_coordinate_map g h hg p q hn heq (s.symm y)
  exact ⟨r z,s.symm.injective hz⟩
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial OMA.S_mo_296279
variable {k : Type} [Field k]
variable (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)

theorem three_planes [CharZero k] (h : JacobianConjecture k 2)
    (g : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hj : HasInvertibleJacobian f) (hf : Function.Injective f)
    (hj' : HasInvertibleJacobian g) (hg : Function.Injective g)
    (x : MvPolynomial (Fin 3) k) (hx : x ∉ Set.range C)
    (a b c : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (ha : x ∈ (aeval ![a (X 0),a (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range)
    (hb : f x ∈ (aeval ![b (X 0),b (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range)
    (hc : g (f x) ∈ (aeval ![c (X 0),c (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range) :
    Function.Surjective f ∨ Function.Surjective g := by
  by_contra! hn
  have hx' : f x ∉ Set.range C := by
    rintro ⟨r,hr⟩
    exact hx ⟨r,hf ((f.commutes r).trans hr)⟩
  obtain ⟨r,p,hp⟩ := plane_transition f h hj hf hn.1 x hx a b ha hb
  obtain ⟨s,q,hq⟩ := plane_transition g h hj' hg hn.2 _ hx' b c hb hc
  exact hn.1 (univariate_transition f h hj x hx' r s p q hp hq)

lemma keller_iterate (hj : HasInvertibleJacobian f) (hf : Function.Injective f)
    (ho : ¬Function.Surjective f) (n : ℕ) :
    HasInvertibleJacobian (f^(n+1)) ∧ Function.Injective (f^(n+1)) ∧
    ¬Function.Surjective (f^(n+1)) := by
  refine ⟨?_,by rw [AlgHom.coe_pow];exact hf.iterate _,?_⟩
  · induction n with
    | zero => simpa using hj
    | succ n ih =>
      rw [pow_succ']
      exact keller_comp f _ hj ih
  · intro hs
    apply ho
    intro x
    obtain ⟨y,hy⟩ := hs x
    rw [AlgHom.coe_pow,Function.iterate_succ_apply'] at hy
    exact ⟨_,hy⟩

theorem plane_visits [CharZero k] (h : JacobianConjecture k 2)
    (hj : HasInvertibleJacobian f) (hf : Function.Injective f) (ho : ¬Function.Surjective f)
    (x : MvPolynomial (Fin 3) k) (hx : x ∉ Set.range C) (m n : ℕ)
    (a b c : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (ha : x ∈ (aeval ![a (X 0),a (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range)
    (hb : (⇑f)^[m+1] x ∈ (aeval ![b (X 0),b (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range) :
    (⇑f)^[n+1] ((⇑f)^[m+1] x) ∉ (aeval ![c (X 0),c (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
      MvPolynomial (Fin 3) k).range := by
  intro hc
  obtain ⟨hj₁,h₁,hs₁⟩ := keller_iterate f hj hf ho m
  obtain ⟨hj₂,h₂,hs₂⟩ := keller_iterate f hj hf ho n
  exact hs₂ ((three_planes _ h _ hj₁ h₁ hj₂ h₂ x hx a b c ha
    (by rw [AlgHom.coe_pow];exact hb) (by rw [AlgHom.coe_pow,AlgHom.coe_pow];exact hc)).resolve_left hs₁)
end StableImage
end

noncomputable section
namespace StableImage
open IntermediateField MvPolynomial
variable {k F : Type} [Field k] [Field F] [Algebra k F]

lemma detect_transcendence [CharZero F] [Algebra.EssFiniteType k F]
    (x : F) (hx : Transcendental k x) : ∃ D : Derivation k F F, D x ≠ 0 := by
  classical
  have h : AlgebraicIndepOn k id ({x} : Set F) :=
    (algebraicIndependent_singleton_iff (⟨x,Set.mem_singleton x⟩ : ({x} : Set F))).mpr hx
  obtain ⟨s,hs,ht⟩ := exists_isTranscendenceBasis_superset h
  let i : s := ⟨x,hs (Set.mem_singleton x)⟩
  let r := ((↑) : s → F)
  let A := IntermediateField.adjoin k (r '' {i}ᶜ)
  have ht' : Transcendental A x := IntermediateField.transcendental_adjoin_iff.mpr
    (ht.1.transcendental_adjoin (show i ∉ ({i}ᶜ : Set s) by simp))
  have := Algebra.EssFiniteType.of_comp k A F
  have : Algebra.Transcendental A F := ⟨⟨x,ht'⟩⟩
  obtain ⟨D,t,hd⟩ := exists_derivative (trdeg_pos A F).ne'
  let E := D.restrictScalars k
  refine ⟨E,fun hz => hd ?_⟩
  have := ht.isAlgebraic_field
  apply kills_algebraic E (IntermediateField.adjoin k (Set.range r)) _ t
    (Algebra.IsAlgebraic.isAlgebraic _)
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    by_cases he : j = i
    · subst j;exact hz
    · have h : r j ∈ A := IntermediateField.subset_adjoin k _ ⟨j,he,rfl⟩
      exact D.map_algebraMap (⟨_,h⟩ : A)
  | algebraMap a => exact E.map_algebraMap _
  | add x y _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | inv x _ ha => rw [E.leibniz_inv,ha,smul_zero]
  | mul x y _ _ ha hb => rw [E.leibniz,ha,hb,smul_zero,smul_zero,add_zero]

lemma derivation_chain {n : ℕ} (D : Derivation k F F)
    (g : MvPolynomial (Fin n) k →ₐ[k] F) (p : MvPolynomial (Fin n) k) :
    D (g p) = ∑ i : Fin n, D (g (X i)) * g (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show g (C a) = algebraMap k F a from g.commutes a,D.map_algebraMap]
    simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,← Finset.sum_add_distrib];simp [mul_add]
  | mul_X p j hp =>
    rw [map_mul,D.leibniz,smul_eq_mul,smul_eq_mul,hp,add_comm]
    simp only [pderiv_mul,map_add,map_mul,mul_add,← mul_assoc,
      ← Finset.sum_mul,Finset.sum_add_distrib]
    rw [mul_comm (g (X j))]
    congr 1
    trans ∑ l : Fin n, if l = j then g p * D (g (X j)) else 0
    · simp
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : l = j
    · subst l;simp [mul_comm]
    · simp [h,pderiv_X_of_ne (Ne.symm h)]
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

theorem critical_polynomial (p : MvPolynomial (Fin n) k) :
    ∃ q : Polynomial k, q ≠ 0 ∧ Polynomial.aeval p q ∈
      Ideal.span (Set.range fun i => pderiv i p) := by
  let R := MvPolynomial (Fin n) k
  let J : Ideal R := Ideal.span (Set.range fun i => pderiv i p)
  let T := (nonZeroDivisors (Polynomial k)).map (Polynomial.aeval p).toMonoidHom
  by_contra! hn
  have h : Disjoint (J : Set R) T := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨q,hq,rfl⟩
    exact hn q (mem_nonZeroDivisors_iff_ne_zero.mp hq) hx
  obtain ⟨P,hP,hJ,hd⟩ := Ideal.exists_le_prime_disjoint J T h
  let A := R ⧸ P
  let F := FractionRing A
  let g := (IsScalarTower.toAlgHom k A F).comp (Ideal.Quotient.mkₐ k P)
  have hh (i) : g (pderiv i p) = 0 := by
    change algebraMap A F (Ideal.Quotient.mk P _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.subset_span (Set.mem_range_self i))),map_zero]
  have ht : Transcendental k (g p) := by
    rintro ⟨q,hq,hz⟩
    rw [Polynomial.aeval_algHom_apply] at hz
    have he : Ideal.Quotient.mk P (Polynomial.aeval p q) = 0 :=
      IsFractionRing.injective A F (hz.trans (map_zero _).symm)
    exact Set.disjoint_left.mp hd (Ideal.Quotient.eq_zero_iff_mem.mp he)
      ⟨q,mem_nonZeroDivisors_iff_ne_zero.mpr hq,rfl⟩
  have : Algebra.EssFiniteType A F :=
    Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A F
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨D,hD⟩ := detect_transcendence _ ht
  apply hD
  rw [derivation_chain]
  exact Finset.sum_eq_zero fun i _ => by rw [hh,mul_zero]
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial OMA.S_mo_296279
variable {k : Type} [Field k] {n : ℕ}
variable (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)

lemma gradient_forward (hj : HasInvertibleJacobian f)
    (x : MvPolynomial (Fin n) k) (a b : k) (he : f x = C a * x + C b)
    (p : MvPolynomial (Fin n) k) (hp : p ∈ Ideal.span (Set.range fun i => pderiv i x)) :
    f p ∈ Ideal.span (Set.range fun i => pderiv i x) := by
  let J := Ideal.span (Set.range fun i => pderiv i x)
  have hd (i : Fin n) : pderiv i (f x) ∈ J := by
    rw [he,map_add,pderiv_C,add_zero,pderiv_mul,pderiv_C,zero_mul,zero_add]
    exact J.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  let M := jacobianMatrix f
  let v (i : Fin n) := f (pderiv i x)
  have hv : M.mulVec v = fun i => pderiv i (f x) := by
    funext i
    exact (pderiv_algHom f x i).symm
  have hi : M⁻¹.mulVec (fun i => pderiv i (f x)) = v := by
    rw [← hv,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ ((jac_unit f).mp hj),Matrix.one_mulVec]
  have h : J ≤ Ideal.comap f J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change v i ∈ J
    rw [← hi,Matrix.mulVec,dotProduct]
    exact J.sum_mem fun j _ => J.mul_mem_left _ (hd j)
  exact h hp

lemma critical_return [CharZero k] (hj : HasInvertibleJacobian f)
    (x : MvPolynomial (Fin n) k) (a b : k) (he : f x = C a * x + C b)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (hp : Ideal.span (Set.range fun i => pderiv i x) ≤ P) :
    ∃ m l : ℕ, m ≠ l ∧ (⇑f)^[m] x - (⇑f)^[l] x ∈ P := by
  let R := MvPolynomial (Fin n) k
  let g := Ideal.Quotient.mkₐ k P
  let A := R ⧸ P
  obtain ⟨q,hq,h⟩ := critical_polynomial x
  have hs (m : ℕ) : (⇑f)^[m] (Polynomial.aeval x q) ∈ Ideal.span (Set.range fun i => pderiv i x) := by
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact gradient_forward f hj x a b he _ ih
  let t := q.map (algebraMap k A)
  have ht : t ≠ 0 := fun h => hq (Polynomial.map_injective _ (algebraMap k A).injective
    (h.trans (Polynomial.map_zero _).symm))
  have hr (m : ℕ) : t.IsRoot (g ((⇑f)^[m] x)) := by
    rw [Polynomial.IsRoot]
    unfold t
    rw [Polynomial.eval_map,← Polynomial.aeval_def,Polynomial.aeval_algHom_apply,
      ← AlgHom.coe_pow,Polynomial.aeval_algHom_apply,AlgHom.coe_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp (hs m))
  have : Finite {z : A // t.IsRoot z} := (Polynomial.finite_setOfPred_isRoot ht).to_subtype
  obtain ⟨m,l,hml,hh⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℕ => (⟨_,hr m⟩ : {z : A // t.IsRoot z}))
  refine ⟨m,l,hml,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val hh)
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial OMA.S_mo_296279
variable {k : Type} [Field k] [CharZero k] {n : ℕ}
variable (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)

lemma translation_smooth (hj : HasInvertibleJacobian f)
    (x : MvPolynomial (Fin n) k) (b : k) (hb : b ≠ 0)
    (he : f x = x + C b) :
    Ideal.span (Set.range fun i => pderiv i x) = ⊤ := by
  by_contra hn
  obtain ⟨P,hP,h₁⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨m,l,hml,hh⟩ := critical_return f hj x 1 b (by rw [he,map_one,one_mul]) P h₁
  have h (d : ℕ) : (⇑f)^[d] x = x + C (d*b) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply',ih,map_add,he,
        show f (C (d*b)) = C (d*b) from f.commutes _,Nat.cast_succ,add_mul,one_mul,map_add]
      ring
  rw [h,h,add_sub_add_left_eq_sub,← map_sub,← sub_mul] at hh
  have hu := (isUnit_iff_ne_zero.mpr (mul_ne_zero
    (show (m : k) - l ≠ 0 from sub_ne_zero.mpr (by exact_mod_cast hml)) hb)).map
    (C : k →+* MvPolynomial (Fin n) k)
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hh hu)

lemma scaling_critical (hj : HasInvertibleJacobian f)
    (x : MvPolynomial (Fin n) k) (a : k) (ha : Function.Injective (fun i : ℕ => a^i))
    (he : f x = C a * x) :
    x ∈ (Ideal.span (Set.range fun i => pderiv i x)).radical := by
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro P hp
  obtain ⟨hP,h₁⟩ := hp
  obtain ⟨m,l,hml,hh⟩ := critical_return f hj x a 0 (by rw [he,map_zero,add_zero]) P hP
  have h (d : ℕ) : (⇑f)^[d] x = C (a^d)*x := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply',ih,map_mul,he,
        show f (C (a^d)) = C (a^d) from f.commutes _,pow_succ,map_mul,mul_assoc]
  rw [h,h,← sub_mul,← map_sub] at hh
  refine (h₁.mem_or_mem hh).resolve_left fun h' => h₁.ne_top ?_
  exact Ideal.eq_top_of_isUnit_mem P h'
    ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ha.ne hml))).map C)
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

lemma compose_generator (p : MvPolynomial (Fin n) k) (a b : k) (ha : a ≠ 0)
    (y : MvPolynomial (Fin n) k) :
    (∃ q : Polynomial k, Polynomial.aeval p q = y) ↔
    (∃ q : Polynomial k, Polynomial.aeval (C a*p+C b) q = y) := by
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q.comp (Polynomial.C a⁻¹*(Polynomial.X - Polynomial.C b)),?_⟩
    rw [Polynomial.aeval_comp,map_mul,Polynomial.aeval_C,map_sub,Polynomial.aeval_X,
      Polynomial.aeval_C,show algebraMap k (MvPolynomial (Fin n) k) = C from rfl,
      add_sub_cancel_right,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  · rintro ⟨q,rfl⟩
    refine ⟨q.comp (Polynomial.C a*Polynomial.X+Polynomial.C b),?_⟩
    rw [Polynomial.aeval_comp,map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C]
    rfl

lemma affine_fibres (p : MvPolynomial (Fin n) k) (a b : k) (ha : a ≠ 0)
    (hp : ∀ d : k, Irreducible (p-C d)) (c : k) : Irreducible (C a*p+C b-C c) := by
  have he : C a*p+C b-C c = C a * (p - C ((c-b)/a)) := by
    rw [mul_sub,← map_mul,mul_div_cancel₀ _ ha,map_sub]
    ring
  rw [he,irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ha).map C)]
  exact hp _

lemma iterate_images (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (m : ℕ) (p : MvPolynomial (Fin n) k) :
    (∀ l : ℕ, ∃ q, (⇑(f^(m+1)))^[l] q = p) ↔
    (∀ l : ℕ, ∃ q, (⇑f)^[l] q = p) := by
  simp only [AlgHom.coe_pow,← Function.iterate_mul]
  constructor
  · intro h l
    obtain ⟨q,hq⟩ := h l
    rw [Nat.add_mul,one_mul,add_comm,Function.iterate_add_apply] at hq
    exact ⟨_,hq⟩
  · exact fun h l => h _

lemma scaling_period (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (x : MvPolynomial (Fin n) k) (a : k) (ha : a ≠ 0) (hx : f x = C a * x)
    (h : ¬Function.Injective (fun i : ℕ => a^i)) : ∃ m : ℕ, (f^(m+1)) x = x := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨m,l,he,hml⟩ := h
  obtain ⟨d,hd,hd'⟩ : ∃ d : ℕ, 0 < d ∧ a^d = 1 := by
    have aux (i j : ℕ) (hij : i < j) (e : a^i = a^j) : ∃ d : ℕ, 0 < d ∧ a^d = 1 := by
      refine ⟨j-i,by omega,mul_left_cancel₀ (pow_ne_zero i ha) ?_⟩
      rw [← pow_add,Nat.add_sub_of_le hij.le,mul_one,e]
    rcases lt_or_gt_of_ne hml with h|h
    · exact aux _ _ h he
    · exact aux _ _ h he.symm
  have hs (d : ℕ) : (f^d) x = C (a^d)*x := by
    rw [AlgHom.coe_pow]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply',ih,map_mul,hx,
        show f (C (a^d)) = C (a^d) from f.commutes _,pow_succ,map_mul,mul_assoc]
  exact ⟨d-1,by rw [Nat.sub_add_cancel hd,hs,hd',map_one,one_mul]⟩
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

lemma degree_support {A B : Type} [Field A] [Field B]
    (p : MvPolynomial (Fin n) A) (q : MvPolynomial (Fin n) B)
    (h : ∀ m, coeff m q = 0 → coeff m p = 0) : p.totalDegree ≤ q.totalDegree := by
  apply Finset.sup_le
  intro m hm
  exact le_totalDegree (mem_support_iff.mpr fun e => mem_support_iff.mp hm (h m e))

lemma projection_degree (L : K →ₗ[k] k) (p : MvPolynomial (Fin n) K) :
    totalDegree (R := k) (AddMonoidAlgebra.map L.toAddMonoidHom p : MvPolynomial (Fin n) k) ≤ p.totalDegree :=
  degree_support _ _ fun m h => by rw [coeff_addMonoidAlgebraMap,h,map_zero]

lemma base_degree (p : MvPolynomial (Fin n) k) :
    (MvPolynomial.map (algebraMap k K) p).totalDegree = p.totalDegree := by
  refine le_antisymm (degree_support _ _ fun m h => ?_) (degree_support _ _ fun m h => ?_)
  · rw [coeff_map,h,map_zero]
  · rw [coeff_map] at h
    exact (algebraMap k K).injective (h.trans (map_zero _).symm)

lemma project_scalar (L : K →ₗ[k] k) (c : K) (p : MvPolynomial (Fin n) k) :
    (AddMonoidAlgebra.map L.toAddMonoidHom (C c * MvPolynomial.map (algebraMap k K) p) :
      MvPolynomial (Fin n) k) = C (L c)*p := by
  ext m
  rw [coeff_addMonoidAlgebraMap,coeff_C_mul,coeff_map,coeff_C_mul,mul_comm c,← Algebra.smul_def]
  exact (L.map_smul _ _).trans (mul_comm _ _)

lemma substitution_base (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) :
    ∃ g : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K,
      ∀ p, g (MvPolynomial.map (algebraMap k K) p) = MvPolynomial.map (algebraMap k K) (f p) := by
  let j := MvPolynomial.map (σ := Fin n) (algebraMap k K)
  let g := aeval (R := K) (fun i => j (f (X i)))
  refine ⟨g,fun p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show f (C a) = C a from f.commutes a,map_C]
    exact g.commutes _
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_X,map_mul,map_mul]
    exact congrArg (_ * ·) (aeval_X _ _)

lemma project_substitution (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)
    (g : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
    (hg : ∀ p, g (MvPolynomial.map (algebraMap k K) p) = MvPolynomial.map (algebraMap k K) (f p))
    (L : K →ₗ[k] k) (p : MvPolynomial (Fin n) K) :
    AddMonoidAlgebra.map L.toAddMonoidHom (g p) = f (AddMonoidAlgebra.map L.toAddMonoidHom p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,AddMonoidAlgebra.map_add,AddMonoidAlgebra.map_add,map_add,hp,hq]
  | monomial m c =>
    have he : monomial m c = C c * MvPolynomial.map (algebraMap k K) (monomial m 1) := by
      rw [map_monomial,map_one,C_mul_monomial,mul_one]
    rw [he,map_mul,hg,show g (C c) = C c from g.commutes _,project_scalar,project_scalar,
      map_mul,show f (C (L c)) = C (L c) from f.commutes _]
end StableImage
end

noncomputable section
namespace StableImage
open MvPolynomial
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

lemma generator_minimal (x y : MvPolynomial (Fin n) k) (hy : y ∉ Set.range C)
    (q : Polynomial k) (hq : Polynomial.aeval x q = y) : x.totalDegree ≤ y.totalDegree := by
  let c := q.coeff 0
  obtain ⟨r,hr⟩ := Polynomial.X_dvd_iff.mpr (show (q-Polynomial.C c).coeff 0 = 0 by simp [c])
  have e := congrArg (Polynomial.aeval x) hr
  rw [map_sub,hq,Polynomial.aeval_C,map_mul,Polynomial.aeval_X] at e
  change y - C c = _ at e
  have hn : y - C c ≠ 0 := fun h => hy ⟨c,(sub_eq_zero.mp h).symm⟩
  have ht := totalDegree_sub_C_le y c
  rw [e] at hn ht
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
  omega

lemma base_nonconstant (x : MvPolynomial (Fin n) k) (hx : ∀ d : k, x ≠ C d)
    (c : K) : MvPolynomial.map (algebraMap k K) x ≠ C c := by
  intro h
  have e := base_degree (K := K) x
  rw [h,totalDegree_C] at e
  exact hx _ (totalDegree_eq_zero_iff_eq_C.mp e.symm)

lemma projection_nonconstant (k : Type) [Field k] [Algebra k K]
    (x : MvPolynomial (Fin n) K) (hx : x ∉ Set.range C) :
    ∃ L : K →ₗ[k] k, AddMonoidAlgebra.map L.toAddMonoidHom x ∉
      Set.range (C : k → MvPolynomial (Fin n) k) := by
  classical
  obtain ⟨i,hi,hc⟩ : ∃ i, i ≠ 0 ∧ coeff i x ≠ 0 := by
    by_contra! h
    apply hx
    refine ⟨coeff 0 x,?_⟩
    ext i
    by_cases hi : i = 0
    · subst i;simp
    rw [coeff_C,if_neg (Ne.symm hi),h i hi]
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one k hc
  refine ⟨L,?_⟩
  rintro ⟨a,ha⟩
  have hh := congrArg (coeff i) ha
  rw [coeff_C,if_neg (Ne.symm hi),coeff_addMonoidAlgebraMap] at hh
  exact zero_ne_one (hh.trans hL)

lemma absolute_factor_degree
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (hf : Function.Injective f)
    (x : MvPolynomial (Fin n) k)
    (hg : ∀ y, (∀ m : ℕ, ∃ z, (⇑f)^[m] z = y) → ∃ q : Polynomial k, Polynomial.aeval x q = y)
    (hx : ∀ d : k, x ≠ C d) (a b : k) (he : f x = C a*x+C b)
    (c : K) (u : MvPolynomial (Fin n) K) (hu : u ∉ Set.range C)
    (hd : u ∣ MvPolynomial.map (algebraMap k K) x - C c) :
    x.totalDegree ≤ u.totalDegree := by
  obtain ⟨L,hL⟩ := projection_nonconstant k u hu
  let p : MvPolynomial (Fin n) k := AddMonoidAlgebra.map L.toAddMonoidHom u
  have hp (m : ℕ) : ((⇑f)^[m] p).totalDegree ≤ x.totalDegree := by
    let j := MvPolynomial.map (σ := Fin n) (algebraMap k K)
    obtain ⟨g,hg'⟩ := substitution_base (K := K) (f^m)
    have hn (d : k) : (f^m) x ≠ C d := by
      intro h
      apply hx d
      have hi : Function.Injective (f^m) := by rw [AlgHom.coe_pow];exact hf.iterate _
      exact hi (h.trans ((f^m).commutes d).symm)
    have h₀ := sub_ne_zero.mpr (base_nonconstant _ hn c)
    obtain ⟨v,hv⟩ := map_dvd g hd
    rw [map_sub,hg',show g (C c) = C c from g.commutes _] at hv
    have hh := totalDegree_sub_C_le (j ((f^m) x)) c
    rw [hv] at h₀ hh
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀),
      show (j ((f^m) x)).totalDegree = _ from base_degree _] at hh
    have hb := affine_bound f x a b he 0 m
    rw [map_zero,sub_zero,← AlgHom.coe_pow] at hb
    rw [← AlgHom.coe_pow,show (f^m) p = AddMonoidAlgebra.map L.toAddMonoidHom (g u) from
      (project_substitution _ _ hg' _ _).symm]
    exact (projection_degree L (g u)).trans ((Nat.le_add_right _ _).trans (hh.trans hb))
  obtain ⟨q,hq⟩ := hg p (bounded_preimage f hf p _ hp)
  exact (generator_minimal x p hL q hq).trans (projection_degree L u)
end StableImage
end

noncomputable section
namespace StableImage
open OMA.S_mo_296279 MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

theorem absolute_fibres
    (f : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (hf : Function.Injective f)
    (x : MvPolynomial (Fin n) k)
    (hg : ∀ y, (∀ m : ℕ, ∃ z, (⇑f)^[m] z = y) → ∃ q : Polynomial k, Polynomial.aeval x q = y)
    (hx : ∀ d : k, x ≠ C d) (a b : k) (he : f x = C a*x+C b)
    (K : Type) [Field K] [Algebra k K] (c : K) :
    Irreducible (MvPolynomial.map (algebraMap k K) x - C c) := by
  have hh := base_nonconstant (K := K) x hx
  constructor
  · intro h
    obtain ⟨d,_,hd⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
    exact hh (d+c) (by rw [map_add];exact sub_eq_iff_eq_add.mp hd)
  intro u v heq
  have hn := sub_ne_zero.mpr (hh c)
  rw [heq] at hn
  have hu := left_ne_zero_of_mul hn
  have hv := right_ne_zero_of_mul hn
  by_cases h : u ∈ Set.range C
  · obtain ⟨d,rfl⟩ := h
    exact Or.inl ((isUnit_iff_ne_zero.mpr (show d ≠ 0 from fun e => hu (by rw [e,map_zero]))).map C)
  have h₁ := absolute_factor_degree f hf x hg hx a b he c u h ⟨v,heq⟩
  have h₂ := totalDegree_sub_C_le (MvPolynomial.map (algebraMap k K) x) c
  rw [heq,totalDegree_mul_of_isDomain hu hv,base_degree] at h₂
  have hz : v.totalDegree = 0 := by omega
  have hc := totalDegree_eq_zero_iff_eq_C.mp hz
  have hc' : coeff 0 v ≠ 0 := fun e => hv (by rw [hc,e,map_zero])
  exact Or.inr (hc.symm ▸ (isUnit_iff_ne_zero.mpr hc').map C)
end StableImage
end

noncomputable section
open OMA.S_mo_296279 MvPolynomial
open StableImage

/-- Exclude a fixed generator with geometrically irreducible fibres,
requiring all three variables in any polynomial coordinate system. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k], JacobianConjecture k 2 →
    ∀ f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
      HasInvertibleJacobian f → Function.Injective f → ¬Function.Surjective f →
      ∀ x : MvPolynomial (Fin 3) k, f x = x →
        (∀ K : Type, ∀ [Field K] [Algebra k K], ∀ c : K,
          Irreducible (MvPolynomial.map (algebraMap k K) x - C c)) →
        (∀ e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
          x ∉ (aeval ![e (X 0),e (X 1)] :
            MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k).range) →
        (∀ y, (∀ m : ℕ, ∃ z, (⇑f)^[m] z = y) ↔
          ∃ q : Polynomial k, Polynomial.aeval x q = y) → False

/-- Exclude translation by one on a generator with no critical points. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k], JacobianConjecture k 2 →
    ∀ f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
      HasInvertibleJacobian f → Function.Injective f → ¬Function.Surjective f →
      ∀ x : MvPolynomial (Fin 3) k, f x = x + 1 →
        Ideal.span (Set.range fun i => pderiv i x) = ⊤ →
        (∀ K : Type, ∀ [Field K] [Algebra k K], ∀ c : K,
          Irreducible (MvPolynomial.map (algebraMap k K) x - C c)) →
        (∀ e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
          x ∉ (aeval ![e (X 0),e (X 1)] :
            MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k).range) →
        (∀ y, (∀ m : ℕ, ∃ z, (⇑f)^[m] z = y) ↔
          ∃ q : Polynomial k, Polynomial.aeval x q = y) → False

/-- Exclude scaling of infinite order on a generator whose critical
values are confined to the zero fibre. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k], JacobianConjecture k 2 →
    ∀ f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
      HasInvertibleJacobian f → Function.Injective f → ¬Function.Surjective f →
      ∀ x : MvPolynomial (Fin 3) k,
        ∀ a : k, a ≠ 0 → Function.Injective (fun m : ℕ => a^m) → f x = C a*x →
        x ∈ (Ideal.span (Set.range fun i => pderiv i x)).radical →
        (∀ K : Type, ∀ [Field K] [Algebra k K], ∀ c : K,
          Irreducible (MvPolynomial.map (algebraMap k K) x - C c)) →
        (∀ e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
          x ∉ (aeval ![e (X 0),e (X 1)] :
            MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k).range) →
        (∀ y, (∀ m : ℕ, ∃ z, (⇑f)^[m] z = y) ↔
          ∃ q : Polynomial k, Polynomial.aeval x q = y) → False

/-- Exclude a factorially closed invariant algebra of rank two.
Its intersection with any coordinate plane has rank at most one.
In any orbit of nonconstant elements even two visits to such planes
preclude a third, regardless of the choices of coordinates. -/
def H4 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k], JacobianConjecture k 2 →
    ∀ f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
      HasInvertibleJacobian f → Function.Injective f → ¬Function.Surjective f →
      ∀ S : Subalgebra k (MvPolynomial (Fin 3) k), ∀ e : S ≃ₐ[k] S,
        (∀ x : S, (e x).val = f x) → Algebra.trdeg k S = 2 →
        (∀ x, x ∈ S ↔ ∀ m : ℕ, ∃ y, (⇑f)^[m] y = x) →
        (∀ x : MvPolynomial (Fin 3) k, IsAlgebraic S x → x ∈ S) →
        (∀ s x, s ≠ 0 → s ∈ S → x ∣ s → x ∈ S) →
        (∀ u : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
          Algebra.trdeg k ↥(S ⊓ (aeval ![u (X 0),u (X 1)] :
            MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k).range) < 2) →
        (∀ x : MvPolynomial (Fin 3) k, x ∈ S → x ∉ Set.range C → ∀ m n : ℕ,
          ∀ a b c : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k,
          x ∈ (aeval ![a (X 0),a (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
            MvPolynomial (Fin 3) k).range →
          (⇑f)^[m+1] x ∈ (aeval ![b (X 0),b (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
            MvPolynomial (Fin 3) k).range →
          (⇑f)^[n+1] ((⇑f)^[m+1] x) ∉ (aeval ![c (X 0),c (X 1)] :
            MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k).range) → False

variable {k : Type} [Field k] [CharZero k]

lemma scaling_case (h₁ : H1) (h₃ : H3) (h : JacobianConjecture k 2)
    (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hj : HasInvertibleJacobian f) (hf : Function.Injective f) (ho : ¬Function.Surjective f)
    (x : MvPolynomial (Fin 3) k) (a : k) (ha : a ≠ 0) (he : f x = C a*x)
    (hi : ∀ c : k, Irreducible (x-C c))
    (hg : ∀ y, (∀ m : ℕ, ∃ z, (⇑f)^[m] z = y) ↔ ∃ q : Polynomial k, Polynomial.aeval x q = y) :
    False := by
  have he' : f x = C a*x+C 0 := by rw [he,map_zero,add_zero]
  have habs := absolute_fibres f hf x (fun y => (hg y).mp)
    (fun d => sub_ne_zero.mp (hi d).ne_zero) a 0 he'
  have hn (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
      (hm : x ∈ (aeval ![e (X 0),e (X 1)] : MvPolynomial (Fin 2) k →ₐ[k]
        MvPolynomial (Fin 3) k).range) : False :=
    ho (plane_eigenfunction f h hj hf x a 0 ha he' hi e hm)
  by_cases hin : Function.Injective (fun i : ℕ => a^i)
  · exact h₃ k h f hj hf ho x a ha hin he (scaling_critical f hj x a hin he) habs hn hg
  obtain ⟨m,hm⟩ := scaling_period f x a ha he hin
  obtain ⟨hj',hf',ho'⟩ := keller_iterate f hj hf ho m
  exact h₁ k h _ hj' hf' ho' x hm habs hn (fun y => (iterate_images f m y).trans (hg y))

lemma monogenic_case (h₁ : H1) (h₂ : H2) (h₃ : H3) (h : JacobianConjecture k 2)
    (f : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k)
    (hj : HasInvertibleJacobian f) (hf : Function.Injective f) (ho : ¬Function.Surjective f)
    (x : MvPolynomial (Fin 3) k) (a b : k) (ha : a ≠ 0) (he : f x = C a*x+C b)
    (hi : ∀ c : k, Irreducible (x-C c))
    (hg : ∀ y, (∀ m : ℕ, ∃ z, (⇑f)^[m] z = y) ↔ ∃ q : Polynomial k, Polynomial.aeval x q = y) :
    False := by
  by_cases hn : a = 1
  · subst a
    rw [map_one,one_mul] at he
    by_cases hb : b = 0
    · subst b
      rw [map_zero,add_zero] at he
      exact scaling_case h₁ h₃ h f hj hf ho x 1 one_ne_zero (by rw [he,map_one,one_mul]) hi hg
    let y := C b⁻¹*x+C (0 : k)
    have hy : f y = y+1 := by
      unfold y
      rw [map_zero,add_zero,map_mul,show f (C b⁻¹) = C b⁻¹ from f.commutes _,he,
        mul_add,← map_mul,inv_mul_cancel₀ hb,map_one]
    have hy' : f y = C 1*y+C 1 := by rw [hy,map_one,one_mul]
    have hyi : ∀ c : k, Irreducible (y-C c) := affine_fibres x b⁻¹ 0 (inv_ne_zero hb) hi
    have hyg (z) := (hg z).trans (compose_generator x b⁻¹ 0 (inv_ne_zero hb) z)
    refine h₂ k h f hj hf ho y hy (translation_smooth f hj y 1 one_ne_zero
      (by rw [map_one,hy])) ?_ ?_ hyg
    · exact absolute_fibres f hf y (fun z => (hyg z).mp)
        (fun d => sub_ne_zero.mp (hyi d).ne_zero) 1 1 hy'
    · exact fun e hm => ho (plane_eigenfunction f h hj hf y 1 1 one_ne_zero hy' hyi e hm)
  let c := b/(a-1)
  have hc : a*c = b+c := by
    have e : (a-1)*c = b := mul_div_cancel₀ _ (sub_ne_zero.mpr hn)
    linear_combination e
  let y := C (1 : k)*x+C c
  have hy : f y = C a*y := by
    unfold y
    rw [map_one,one_mul,map_add,show f (C c) = C c from f.commutes _,he,
      mul_add,← map_mul,hc,map_add,add_assoc]
  exact scaling_case h₁ h₃ h f hj hf ho y a ha hy (affine_fibres _ 1 _ one_ne_zero hi)
    (fun z => (hg z).trans (compose_generator _ 1 _ one_ne_zero _))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_296279_R1.H2 := by
  intro h₁ h₂ h₃ h₄ k _ _ h f hj hf ho a ha
  by_contra hn
  obtain ⟨S,e,he,hs⟩ := stable_ring f hf
  have h₀ := (hs (a 0)).mpr (stable_sequence f a ha)
  obtain ⟨g,hg⟩ := line_nonconstant (a 0) hn
  let v := g.comp S.val
  let u : S := ⟨a 0,h₀⟩
  by_cases hi : Function.Injective v
  · obtain ⟨x,b,c,hb,hx,hir,heq⟩ := stable_monogenic f hf hj S e he hs v hi ⟨u,hg⟩
    exact monogenic_case h₁ h₂ h₃ h f hj hf ho x b c hb hx hir
      (fun y => (hs y).symm.trans (heq y))
  have hr := rank_two f hf hj ho S e he v hi u hg
  have hc (x) (hx : IsAlgebraic S x) := (hs x).mpr (invariant_algebraic f hf hj S e he x hx)
  exact h₄ k h f hj hf ho S e he hr hs hc (factorially_closed f hf hj ho S e he hr hs)
    (stable_plane_rank f hf hj ho S hs hc) (fun x _ => plane_visits f h hj hf ho x)
end

end OMA.R_mo_296279_R1_H2_R1
