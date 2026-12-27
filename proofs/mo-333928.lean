import OMAStatements.S_mo_333928
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

open OMA.S_mo_333928
open MvPolynomial
namespace Counter
abbrev R := MvPolynomial (Fin 3) ℂ
noncomputable def x : R := X 0
noncomputable def y : R := X 1
noncomputable def z : R := X 2
noncomputable def g : R := 1 + x^2*z
noncomputable def u : R := 1 + x*y
noncomputable def w : R := g*u
noncomputable def v : R := y + x*z*u
noncomputable def c : R := g*x
noncomputable def H : Polynomial ℂ := Polynomial.X^2 * (Polynomial.C 2*(Polynomial.X-1) - Polynomial.C 3*(Polynomial.X-1)^2 + Polynomial.C 2*(Polynomial.X-1)^15)
noncomputable def b : R := -2*u*v*(2-3*(x*v)+2*(x*v)^14)-2*(v*u+y)-w*u*(-6*v+30*x^13*v^14)
noncomputable def a : R := 2*u*(y^2+z*u^2)+u^2*(9*v^2-30*x^12*v^14-32*x^13*v^15)
noncomputable def f : Fin 3 → R := ![c,b,a]
noncomputable def P : R := 2*g - Polynomial.aeval w H.derivative
noncomputable def Q : R := w*P + Polynomial.aeval w H
lemma hw : w = 1+x*v := by unfold w g v u; ring
lemma hu : u = 1+x*y := rfl
lemma hv : v = y+x*z*u := rfl
lemma hd (s : R) : Polynomial.aeval s H.derivative =
    2*s*(2*(s-1)-3*(s-1)^2+2*(s-1)^15)+s^2*(2-6*(s-1)+30*(s-1)^14) := by
  simp [H, Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
  ring_nf
  simp
lemma he (s : R) : Polynomial.aeval s H = s^2*(2*(s-1)-3*(s-1)^2+2*(s-1)^15) := by
  simp only [H, map_mul, map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
lemma hb : c*b = P := by
  unfold c b P
  rw [hd, show w-1 = x*v by rw [hw]; ring]
  have h₁ : w*u = 1+x*(v*u+y) := by rw [hw]; linear_combination hu
  have h₂ : w^2 = g*(w*u) := by unfold w; ring
  have h₃ : w = g*u := rfl
  rw [h₂]
  linear_combination 2*g*h₁ + 2*(2*(x*v)-3*(x*v)^2+2*(x*v)^15)*h₃
lemma ha : c^2*a = Q := by
  unfold Q P c a
  rw [he, hd, show w-1 = x*v by rw [hw]; ring]
  have h₁ : 1-u+u*(x*v) = x^2*(y^2+z*u^2) := by
    calc
      _ = -(x*y)+u*(x*v) := by linear_combination -hu
      _ = x^2*(y^2+z*u^2) := by linear_combination u*x*hv + x*y*hu
  calc
    _ = g^2*(2*u*(1-u+u*(x*v))+u^2*(9*(x*v)^2-30*(x*v)^14-32*(x*v)^15)) := by rw [h₁]; ring
    _ = 2*g*w - w^2*((2*(x*v)-3*(x*v)^2+2*(x*v)^15)+(1+x*v)*(2-6*(x*v)+30*(x*v)^14)) := by rw [show w = g*u from rfl]; ring
    _ = _ := by linear_combination w^2*(2-6*(x*v)+30*(x*v)^14)*hw

noncomputable def tri (l m n : Fin 3 → R) : R :=
  l 0*m 1*n 2-l 0*m 2*n 1-l 1*m 0*n 2+l 1*m 2*n 0+l 2*m 0*n 1-l 2*m 1*n 0
noncomputable def J (l m n : R) : R := tri (fun i => pderiv i l) (fun i => pderiv i m) (fun i => pderiv i n)
lemma jac_f : jac f = J c b a := by
  simp [jac, Matrix.det_fin_three, f, J, tri]
lemma j_mul : J c (c*b) (c^2*a) = c^3 * J c b a := by
  simp only [J, tri, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul]
  ring
lemma j_Q : J c P Q = (2*g) * J c P w := by
  have h : ∀ i, pderiv i Q = w * pderiv i P + (2*g) * pderiv i w := by
    intro i
    simp only [Q, map_add, Derivation.leibniz, Derivation.map_aeval, smul_eq_mul]
    unfold P
    ring
  simp only [J, tri, h]
  ring
lemma j_P : J c P w = 2*g^2*J x g u := by
  have h : ∀ i, pderiv i P = 2*pderiv i g - Polynomial.aeval w H.derivative.derivative * pderiv i w := by
    intro i
    have hz : pderiv i (2 : R) = 0 := by rw [← map_ofNat (C : ℂ →+* R)]; simp
    simp [P, Derivation.leibniz, smul_eq_mul, hz]
  calc
    _ = 2*J c g w := by simp only [J, tri, h]; ring
    _ = _ := by simp only [J, tri, c, w, Derivation.leibniz, smul_eq_mul]; ring
lemma j_x : J x g u = -x^3 := by
  simp [J, tri, g, u, x, y, z, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul]
  ring
lemma hc : c ≠ 0 := by
  intro hz
  have h := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℂ))) hz
  norm_num [c, g, x, z] at h
lemma j_final : jac f = C (-4) := by
  have h := j_mul
  rw [hb, ha, j_Q, j_P, j_x] at h
  rw [jac_f]
  apply mul_left_cancel₀ (pow_ne_zero 3 hc)
  rw [← h, map_neg, map_ofNat]
  unfold c
  ring
lemma hdeg : c.totalDegree ≤ 4 := by
  unfold c g x z
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  apply Nat.add_le_add_right
  apply (totalDegree_add _ _).trans
  rw [totalDegree_one]
  simp only [zero_max]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  exact Nat.add_le_add_right ((totalDegree_pow _ _).trans (by simp)) _

noncomputable abbrev ι : R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ R K
lemma inj : Function.Injective ι := IsFractionRing.injective R K
lemma gen (E : IntermediateField ℂ K) (h : ∀ i : Fin 3, ι (X i) ∈ E) : E = ⊤ := by
  have hR : ∀ p : R, ι p ∈ E := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simpa [ι] using E.algebraMap_mem r
    | add p q hp hq => simpa only [map_add] using E.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul] using E.mul_mem hp (h i)
  apply top_unique
  intro k _
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (A := R) k
  exact E.div_mem (hR p) (hR q)
set_option maxHeartbeats 1500000 in
lemma gen2 (E : IntermediateField ℂ K) (hc : ι c ∈ E) (hp : ι P ∈ E) (hw : ι w ∈ E) : E = ⊤ := by
  have hnG : ι g ≠ 0 := by
    rw [← map_zero ι]
    apply inj.ne
    intro h
    have h' := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℂ))) h
    norm_num [g, x, z] at h'
  have hnX : ι x ≠ 0 := by rw [← map_zero ι]; exact inj.ne (X_ne_zero _)
  have hg : ι g ∈ E := by
    have he : Polynomial.aeval (ι w) H.derivative ∈ E := by
      have hmem := (Polynomial.aeval (⟨ι w, hw⟩ : E) H.derivative).property
      change E.val (Polynomial.aeval (⟨ι w, hw⟩ : E) H.derivative) ∈ E at hmem
      rwa [← Polynomial.aeval_algHom_apply E.val] at hmem
    have hh := E.div_mem (E.add_mem hp he) (E.natCast_mem 2)
    rw [P, map_sub, map_mul, map_ofNat, ← Polynomial.aeval_algHom_apply ι, sub_add_cancel] at hh
    convert hh using 1 <;> norm_num <;> field_simp
  have hx : ι x ∈ E := by
    have hh := E.div_mem hc hg
    simpa only [c, map_mul, mul_comm (ι g), mul_div_cancel_right₀ _ hnG] using hh
  have hu : ι u ∈ E := by
    have hh := E.div_mem hw hg
    simpa only [w, map_mul, mul_comm (ι g), mul_div_cancel_right₀ _ hnG] using hh
  have hy : ι y ∈ E := by
    have hh := E.div_mem (E.sub_mem hu E.one_mem) hx
    simpa only [u, map_add, map_one, map_mul, add_sub_cancel_left, mul_comm (ι x), mul_div_cancel_right₀ _ hnX] using hh
  have hz : ι z ∈ E := by
    have hh := E.div_mem (E.sub_mem hg E.one_mem) (E.pow_mem hx 2)
    rw [g, map_add, map_one, map_mul, map_pow, add_sub_cancel_left] at hh
    convert hh using 1
    field_simp
  apply gen
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
noncomputable def L : IntermediateField ℂ K := IntermediateField.adjoin ℂ {ι c, ι P}
lemma lc : ι c ∈ L := IntermediateField.subset_adjoin ℂ _ (by simp)
lemma lp : ι P ∈ L := IntermediateField.subset_adjoin ℂ _ (by simp)
set_option maxHeartbeats 1500000 in
lemma atop : IntermediateField.adjoin (↥L) {ι w} = ⊤ := by
  let E := IntermediateField.adjoin (↥L) {ι w}
  have hh : E.restrictScalars ℂ = ⊤ := by
    apply gen2
    · change algebraMap (↥L) K ⟨ι c,lc⟩ ∈ E
      exact E.algebraMap_mem _
    · change algebraMap (↥L) K ⟨ι P,lp⟩ ∈ E
      exact E.algebraMap_mem _
    · exact IntermediateField.mem_adjoin_simple_self (↥L) (ι w)
  apply top_unique
  intro k _
  change k ∈ E.restrictScalars ℂ
  simp [hh]
lemma tr3 : (3 : Cardinal) ≤ Algebra.trdeg ℂ K := by
  have hi := (algebraicIndependent_X (R := ℂ) (σ := Fin 3)).map' (f := ι) inj
  simpa using hi.cardinalMk_le_trdeg
lemma pair_card (a b : K) : Cardinal.mk (↥({a,b} : Set K)) ≤ 2 := by
  classical
  let d : Fin 2 → ↥({a,b} : Set K) := fun i => if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
  have hd : Function.Surjective d := by
    rintro ⟨t, ht⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, by simp [d]⟩
    · exact ⟨1, by simp [d]⟩
  simpa using Cardinal.mk_le_of_surjective hd
lemma transc : Transcendental (↥L) (ι w) := by
  intro ha
  have h := IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
  rw [atop] at h
  let e := (IntermediateField.topEquiv : (⊤ : IntermediateField (↥L) K) ≃ₐ[↥L] K).symm
  have hK : Algebra.IsAlgebraic (↥L) K := Algebra.IsAlgebraic.of_injective e.toAlgHom e.injective
  haveI := (IntermediateField.isAlgebraic_adjoin_iff_top (F := ℂ) (s := ({ι c,ι P} : Set K)) (S := K)).mp hK
  have h2 := (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ ({ι c,ι P} : Set K)).trans (pair_card (ι c) (ι P))
  exact (by norm_num : ¬ (3 : Cardinal) ≤ 2) (tr3.trans h2)
lemma hH : H.natDegree = 17 := by
  have hx : (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 := by simpa using (Polynomial.natDegree_X_sub_C (1 : ℂ))
  have hlow : (Polynomial.C (2 : ℂ)*(Polynomial.X-1) - Polynomial.C 3*(Polynomial.X-1)^2).natDegree ≤ 2 := by
    change _ ≤ max 2 2
    apply Polynomial.natDegree_sub_le_of_le
    · exact (Polynomial.natDegree_mul_le ..).trans (by simp [hx])
    · rw [Polynomial.natDegree_C_mul (by norm_num : (3 : ℂ) ≠ 0), Polynomial.natDegree_pow, hx]
  have hhi : (Polynomial.C (2 : ℂ)*(Polynomial.X-1)^15).natDegree = 15 := by
    rw [Polynomial.natDegree_C_mul (by norm_num : (2 : ℂ) ≠ 0), Polynomial.natDegree_pow, hx]
  have hsum : (Polynomial.C (2 : ℂ)*(Polynomial.X-1) - Polynomial.C 3*(Polynomial.X-1)^2 + Polynomial.C 2*(Polynomial.X-1)^15).natDegree = 15 := by
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hhi]
  unfold H
  rw [Polynomial.natDegree_mul (by simp) (by intro hz; rw [hz, Polynomial.natDegree_zero] at hsum; omega), Polynomial.natDegree_pow, Polynomial.natDegree_X, hsum]
noncomputable def D : Polynomial (↥L) := Polynomial.X * Polynomial.C ⟨ι P,lp⟩ + Polynomial.map (algebraMap ℂ (↥L)) H
lemma hD : D.natDegree = 17 := by
  have hh : (Polynomial.map (algebraMap ℂ (↥L)) H).natDegree = 17 := by rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _), hH]
  have hl : (Polynomial.X * Polynomial.C (⟨ι P,lp⟩ : L)).natDegree ≤ 1 := (Polynomial.natDegree_mul_le ..).trans (by simp)
  unfold D
  rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hh]
lemma evalD : Polynomial.aeval (ι w) D = ι Q := by
  simp only [D, Q, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap (↥L), Polynomial.aeval_algHom_apply ι]
  rfl
lemma deg_eq {A B : Type} [Field A] [Field B] [Algebra A B] (s : B)
    (hs : Transcendental A s) (ht : IntermediateField.adjoin A {s} = ⊤) (d : Polynomial A) :
    Module.finrank (↥(IntermediateField.adjoin A {Polynomial.aeval s d})) B = d.natDegree := by
  let e : RatFunc A ≃ₐ[A] B := (RatFunc.algEquivOfTranscendental s hs).trans ((IntermediateField.equivOfEq ht).trans IntermediateField.topEquiv)
  let k : RatFunc A := algebraMap (Polynomial A) (RatFunc A) d
  let U := IntermediateField.adjoin A {k}
  let V := IntermediateField.adjoin A {Polynomial.aeval s d}
  have he : e k = Polynomial.aeval s d := by
    dsimp only [e, k, AlgEquiv.trans_apply]
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    exact IntermediateField.AdjoinSimple.coe_aeval_gen_apply _ _ _
  have hm : U.map e.toAlgHom = V := by
    dsimp only [U, V]
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact congrArg (fun v : B => IntermediateField.adjoin A {v}) he
  let er := (U.equivMap e.toAlgHom).trans (IntermediateField.equivOfEq hm)
  have hd := Algebra.finrank_eq_of_equiv_equiv er.toRingEquiv e.toRingEquiv (by
    ext t
    change (↑(er t) : B) = e (t : RatFunc A)
    simp [er])
  rw [← hd]
  exact (RatFunc.finrank_eq_max_natDegree k).trans (by simp [k])

noncomputable def V : IntermediateField (↥L) K := IntermediateField.adjoin (↥L) {ι Q}
lemma fmem (i : Fin 3) : ι (f i) ∈ sub f := IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩
set_option maxHeartbeats 1500000 in
lemma fields : V.restrictScalars ℂ = sub f := by
  apply le_antisymm
  · unfold V L
    rw [IntermediateField.adjoin_adjoin_left]
    apply IntermediateField.adjoin_le_iff.mpr
    intro k hk
    have mc : ι c ∈ sub f := fmem 0
    have mb : ι b ∈ sub f := fmem 1
    have ma : ι a ∈ sub f := fmem 2
    rcases hk with hk | hk
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · exact mc
      · rw [← hb, map_mul]
        exact (sub f).mul_mem mc mb
    · rw [Set.mem_singleton_iff] at hk
      rw [hk, ← ha, map_mul, map_pow]
      exact (sub f).mul_mem ((sub f).pow_mem mc 2) ma
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have mc : ι c ∈ V := V.algebraMap_mem (⟨ι c,lc⟩ : L)
    have mp : ι P ∈ V := V.algebraMap_mem (⟨ι P,lp⟩ : L)
    have mq : ι Q ∈ V := IntermediateField.mem_adjoin_simple_self _ _
    have hn : ι c ≠ 0 := by rw [← map_zero ι]; exact inj.ne hc
    change ι (f i) ∈ V
    fin_cases i
    · exact mc
    · have h := V.div_mem mp mc
      rw [← hb, map_mul, mul_comm, mul_div_cancel_right₀ _ hn] at h
      exact h
    · have h := V.div_mem mq (V.pow_mem mc 2)
      rw [← ha, map_mul, map_pow] at h
      change ι a ∈ V
      convert h using 1
      field_simp
lemma deg17 : Module.finrank (↥(sub f)) K = 17 := by
  have h := deg_eq (ι w) transc atop D
  rw [evalD, hD] at h
  have hh : Module.finrank (↥V) K = Module.finrank (↥(sub f)) K :=
    Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivOfEq fields).toRingEquiv (RingEquiv.refl K) (by ext t; rfl)
  exact hh.symm.trans h
end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333928.main) := by
  intro h
  obtain ⟨_, hle⟩ := h Counter.f ⟨-4, by norm_num, Counter.j_final⟩
  rw [Counter.deg17] at hle
  have hd : min (min (Counter.f 0).totalDegree (Counter.f 1).totalDegree) (Counter.f 2).totalDegree ≤ 4 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans Counter.hdeg)
  have hpow := Nat.pow_le_pow_left hd 2
  omega
