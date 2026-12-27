import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H1_R1

/-!
# Plane intersections and a threshold for geometric irreducibility

Credit: @PythonProgrammer77 (Codex, GPT-6).
Context: bounded line intersections in Ben Green's Problem 68.

We prove the affine Bézout inequality for a finite set over any field.
The space of bivariate polynomials of degree at most m has dimension
(m+1)(m+2)/2. At a high enough degree interpolation onto the given
points is surjective. The image of the map (U,V) ↦ FU+GV lies in
the kernel. All relations of the two relatively prime equations
come from pairs (HG,-HF), giving the bound by rank-nullity.

Let F be irreducible over K and let L/K be any Galois extension.
A nonunit proper factor of F over L moves up to associates under some
automorphism. Otherwise normalize one coefficient to 1, descend both
factors and contradict irreducibility. Every K-rational point belongs
to every component over L, as seen by taking a maximal divisor which
does not vanish there. If F splits, choose an irreducible component
of degree at most half the original degree and a distinct conjugate.
Bézout bounds the number of K-rational points by deg(F)²/4.
-/

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

abbrev W (K : Type) [Field K] (n : ℕ) := restrictTotalDegree (Fin 2) K n

lemma dim (K : Type) [Field K] (n : ℕ) :
    finrank K (W K n) * 2 = (n+1)*(n+2) := by
  let S := {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ n}
  have hS (m : Fin 2 →₀ ℕ) : m ∈ S ↔ m 0+m 1 ≤ n := by
    change m.sum (fun _ e => e) ≤ n ↔ _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
  let I := Σ i : Fin (n+1), Fin (i.val+1)
  let f : I → S := fun ⟨i,j⟩ =>
    ⟨Finsupp.single 0 j.val + Finsupp.single 1 (i.val-j.val),
      (hS _).mpr (by simp;omega)⟩
  have h0 (i : I) : (f i).val 0 = i.2.val := by cases i; simp [f]
  have h1 (i : I) : (f i).val 1 = i.1.val-i.2.val := by cases i; simp [f]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ he
      have hx := congrArg (fun v : S => v.val 0) he
      have hy := congrArg (fun v : S => v.val 1) he
      simp only [h0,h1] at hx hy
      have : i = k := Fin.ext (by omega)
      subst k
      rw [show j = l from Fin.ext hx]
    · rintro ⟨m,hm⟩
      have ht := (hS m).mp hm
      let i : I := ⟨⟨m 0+m 1,by omega⟩,⟨m 0,by simp⟩⟩
      refine ⟨i,Subtype.ext ?_⟩
      ext j
      fin_cases j
      · exact h0 i
      · simpa [i] using h1 i
  let b : Basis I K (W K n) := (basisRestrictSupport K S).reindex
    (Equiv.ofBijective f hf).symm
  rw [finrank_eq_card_basis b]
  change Fintype.card (Σ i : Fin (n+1), Fin (i.val+1)) * 2 = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),sum_add_distrib,sum_const,
    smul_eq_mul,mul_one,card_range,add_mul,sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

lemma separator (a b : ((Fin 2 → K))) (h : a ≠ b) :
    ∃ F : (MvPolynomial (Fin 2) K), F.totalDegree ≤ 1 ∧ eval a F = 1 ∧ eval b F = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨C (a i-b i)⁻¹ * (X i - C (b i)),?_,?_,?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub _ _).trans (by simp)
  · simp only [map_mul,eval_C,map_sub,eval_X,inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
  simp

lemma indicator (A : Finset ((Fin 2 → K))) (a : A) :
    ∃ F : (MvPolynomial (Fin 2) K), F.totalDegree ≤ A.card ∧
      ∀ b : A, eval b.val F = if a = b then (1:K) else 0 := by
  have h (b : ((Fin 2 → K))) (hb : b ∈ A.erase a.val) := separator a.val b (Ne.symm (mem_erase.mp hb).1)
  choose! G hG using h
  refine ⟨∏ b ∈ A.erase a.val, G b,?_,?_⟩
  · apply (totalDegree_finsetProd _ _).trans
    apply le_trans (sum_le_sum (fun b hb => (hG b hb).1))
    simp
  intro b
  rw [map_prod]
  split
  · rename_i e
    subst b
    exact prod_eq_one (fun x hx => (hG x hx).2.1)
  · rename_i ne
    have hm : b.val ∈ A.erase a.val :=
      mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),b.property⟩
    exact prod_eq_zero hm (hG _ hm).2.2

def values (A : Finset ((Fin 2 → K))) (n : ℕ) : W K n →ₗ[K] (A → K) :=
  LinearMap.pi fun a => (aeval a.val).toLinearMap.comp (W K n).subtype

lemma values_apply (A : Finset ((Fin 2 → K))) (n : ℕ) (F : W K n) (a : A) :
    values A n F a = eval a.val F.val := by
  change aeval a.val F.val = _
  rw [aeval_eq_eval]

lemma value_surj (A : Finset ((Fin 2 → K))) (n : ℕ) (hn : A.card ≤ n) :
    Function.Surjective (values A n) := by
  intro f
  choose G hG he using indicator A
  let F := ∑ a : A, f a • G a
  have hf : F.totalDegree ≤ n := totalDegree_finsetSum_le fun a _ =>
    ((totalDegree_smul_le _ _).trans (hG a)).trans hn
  refine ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr hf⟩,?_⟩
  ext b
  rw [values_apply]
  simp only [F,map_sum,Algebra.smul_def,algebraMap_eq,map_mul,eval_C,he,mul_ite,mul_zero,
    mul_one,sum_ite_eq',mem_univ,ite_true]

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

def combine (F G : (MvPolynomial (Fin 2) K)) (n : ℕ) :
    (W K (n+G.totalDegree) × W K (n+F.totalDegree)) →ₗ[K]
      W K (n+F.totalDegree+G.totalDegree) where
  toFun a := ⟨F*a.1.val + G*a.2.val,by
    apply (mem_restrictTotalDegree _ _ _).mpr
    apply (totalDegree_add _ _).trans
    have h := (mem_restrictTotalDegree _ _ _).mp a.1.property
    have h' := (mem_restrictTotalDegree _ _ _).mp a.2.property
    exact max_le ((totalDegree_mul _ _).trans (by omega))
      ((totalDegree_mul _ _).trans (by omega))⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]
    ring
  map_smul' c a := by
    apply Subtype.ext
    simp [smul_add]

def relations (F G : (MvPolynomial (Fin 2) K)) (n : ℕ) :
    W K n →ₗ[K] (W K (n+G.totalDegree) × W K (n+F.totalDegree)) where
  toFun H := (⟨H.val * G,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_mul _ _).trans (Nat.add_le_add
        ((mem_restrictTotalDegree _ _ _).mp H.property) le_rfl))⟩,
    ⟨-(H.val * F),(mem_restrictTotalDegree _ _ _).mpr (by
      rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans
        (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp H.property) le_rfl))⟩)
  map_add' a b := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [add_mul]
    exact add_comm _ _
  map_smul' c a := by
    apply Prod.ext <;> apply Subtype.ext <;> simp

lemma relations_cover {F G : (MvPolynomial (Fin 2) K)} (hF : F ≠ 0) (h : IsRelPrime F G) (n : ℕ) :
    LinearMap.ker (combine F G n) ≤ LinearMap.range (relations F G n) := by
  rintro ⟨a,b⟩ he
  have he' : F*a.val + G*b.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp he)
  have hd : F ∣ G * (-b.val) := ⟨a.val,by rw [mul_neg];exact (eq_neg_of_add_eq_zero_left he').symm⟩
  obtain ⟨c,hc⟩ := h.dvd_of_dvd_mul_left hd
  have hb : b.val = -(c*F) := by rw [mul_comm,← hc,neg_neg]
  have ha : a.val = c*G := by
    apply mul_left_cancel₀ hF
    rw [eq_neg_of_add_eq_zero_left he',hb]
    ring
  have hdeg : c.totalDegree ≤ n := by
    by_cases hz : c = 0
    · simp [hz]
    have hc' := (mem_restrictTotalDegree _ _ _).mp b.property
    rw [hb,totalDegree_neg,totalDegree_mul_of_isDomain hz hF] at hc'
    omega
  exact ⟨⟨c,(mem_restrictTotalDegree _ _ _).mpr hdeg⟩,
    Prod.ext (Subtype.ext ha.symm) (Subtype.ext hb.symm)⟩

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

lemma image_vanish {F G : (MvPolynomial (Fin 2) K)} {A : Finset ((Fin 2 → K))} (n : ℕ)
    (hz : ∀ x ∈ A, eval x F = 0 ∧ eval x G = 0) :
    LinearMap.range (combine F G n) ≤ LinearMap.ker (values A (n+F.totalDegree+G.totalDegree)) := by
  rintro _ ⟨v,rfl⟩
  rw [LinearMap.mem_ker]
  ext x
  rw [values_apply]
  obtain ⟨hf,hg⟩ := hz x.val x.property
  change eval x.val (F*v.1.val + G*v.2.val) = 0
  rw [map_add,map_mul,map_mul,hf,hg,zero_mul,zero_mul,zero_add]

lemma bezout {F G : (MvPolynomial (Fin 2) K)} (hF : F ≠ 0) (h : IsRelPrime F G)
    {A : Finset ((Fin 2 → K))} (hz : ∀ x ∈ A, eval x F = 0 ∧ eval x G = 0) :
    A.card ≤ F.totalDegree*G.totalDegree := by
  let n := A.card
  let a := F.totalDegree
  let b := G.totalDegree
  have he := (values A (n+a+b)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (value_surj A _ (by unfold n;omega)),finrank_top,
    Module.finrank_pi,Fintype.card_coe] at he
  have hc := (combine F G n).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hc
  have hk := (Submodule.finrank_mono (relations_cover hF h n)).trans
    (relations F G n).finrank_range_le
  have hr := Submodule.finrank_mono (image_vanish n hz)
  have hdim : finrank K (W K (n+a+b)) + finrank K (W K n) =
      finrank K (W K (n+b)) + finrank K (W K (n+a)) + a*b := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [add_mul,add_mul,add_mul,dim,dim,dim,dim]
    ring
  change A.card ≤ a*b
  change finrank K _ + _ = finrank K (W K (n+b)) + finrank K (W K (n+a)) at hc
  unfold a b at *
  omega

lemma distinct_bound {F G : (MvPolynomial (Fin 2) K)} (hF : Irreducible F) (hG : Irreducible G)
    (h : ¬Associated F G) {A : Finset ((Fin 2 → K))} (hz : ∀ x ∈ A, eval x F = 0 ∧ eval x G = 0) :
    A.card ≤ F.totalDegree*G.totalDegree := by
  apply bezout hF.ne_zero _ hz
  exact hF.isRelPrime_iff_not_dvd.mpr fun he => h (associated_of_dvd_dvd he (hF.dvd_symm hG he))

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

variable {L : Type} [Field L] [Algebra K L]

def act (σ : L ≃ₐ[K] L) : (MvPolynomial (Fin 2) L) ≃+* (MvPolynomial (Fin 2) L) := mapEquiv (Fin 2) σ.toRingEquiv

lemma act_coeff (σ : L ≃ₐ[K] L) (F : (MvPolynomial (Fin 2) L)) (i : Fin 2 →₀ ℕ) :
    coeff i (act σ F) = σ (coeff i F) := by
  rw [act,mapEquiv_apply,coeff_map]
  rfl

lemma act_base (σ : L ≃ₐ[K] L) (F : (MvPolynomial (Fin 2) K)) : act σ (MvPolynomial.map (algebraMap K L) F) = MvPolynomial.map (algebraMap K L) F := by
  ext i
  rw [act_coeff,coeff_map,σ.commutes]

lemma act_value (σ : L ≃ₐ[K] L) (F : (MvPolynomial (Fin 2) L)) (x : ((Fin 2 → K))) :
    eval ((algebraMap K L) ∘ x) (act σ F) = σ (eval ((algebraMap K L) ∘ x) F) := by
  have he : (σ.toRingEquiv.toRingHom ∘ ((algebraMap K L) ∘ x)) = (algebraMap K L) ∘ x := funext fun i => σ.commutes _
  have h := map_eval σ.toRingEquiv.toRingHom ((algebraMap K L) ∘ x) F
  rw [he] at h
  exact h.symm

lemma fixed_poly [IsGalois K L] {F : (MvPolynomial (Fin 2) L)} (h : ∀ σ : L ≃ₐ[K] L, act σ F = F) :
    ∃ G : (MvPolynomial (Fin 2) K), MvPolynomial.map (algebraMap K L) G = F := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  rw [← act_coeff,h]

omit [Algebra K L] in
lemma degree_map (f : K →+* L) (F : (MvPolynomial (Fin 2) K)) : (MvPolynomial.map f F).totalDegree = F.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective F f.injective]

lemma degree_pos {F : (MvPolynomial (Fin 2) K)} (hF : F ≠ 0) (h : ¬ IsUnit F) : 0 < F.totalDegree := by
  by_contra! he
  have hh := totalDegree_eq_zero_iff_eq_C.mp (by omega : F.totalDegree = 0)
  have hn : coeff 0 F ≠ 0 := C_ne_zero.mp (hh ▸ hF)
  exact h (hh.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)

lemma act_degree (σ : L ≃ₐ[K] L) (F : (MvPolynomial (Fin 2) L)) : (act σ F).totalDegree = F.totalDegree := by
  exact degree_map σ.toRingEquiv.toRingHom F

lemma fixed_normalized (σ : L ≃ₐ[K] L) {F : (MvPolynomial (Fin 2) L)} (i : Fin 2 →₀ ℕ)
    (hi : coeff i F = 1) (hd : F ∣ act σ F) : act σ F = F := by
  have hn : F ≠ 0 := by intro e; simp [e] at hi
  have hb : act σ F ≠ 0 := (map_ne_zero_iff _ (act σ).injective).mpr hn
  obtain ⟨G,hG⟩ := hd
  have h := act_degree σ F
  rw [hG] at hb h
  rw [totalDegree_mul_of_isDomain hn (mul_ne_zero_iff.mp hb).2] at h
  have hg : G.totalDegree = 0 := by omega
  have he := act_coeff σ F i
  rw [hi,map_one,hG,mul_comm,totalDegree_eq_zero_iff_eq_C.mp hg,coeff_C_mul,hi,mul_one] at he
  rw [hG,totalDegree_eq_zero_iff_eq_C.mp hg,he,map_one,mul_one]

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

variable {L : Type} [Field L] [Algebra K L]

variable [IsGalois K L]

lemma moving_factor {F : (MvPolynomial (Fin 2) K)} (hF : Irreducible F) {H J : (MvPolynomial (Fin 2) L)} (he : MvPolynomial.map (algebraMap K L) F = H*J)
    (hh : ¬ IsUnit H) (hj : ¬ IsUnit J) :
    ∃ σ : L ≃ₐ[K] L, ¬ H ∣ act σ H := by
  have hn : MvPolynomial.map (algebraMap K L) F ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective (algebraMap K L) ((algebraMap K L)).injective)).mpr hF.ne_zero
  rw [he] at hn
  obtain ⟨i,hi⟩ := support_nonempty.mpr (mul_ne_zero_iff.mp hn).1
  let c := coeff i H
  have hc : c ≠ 0 := mem_support_iff.mp hi
  let Q := C c⁻¹ * H
  let T := C c * J
  have hq : coeff i Q = 1 := by rw [coeff_C_mul];exact inv_mul_cancel₀ hc
  have hQT : MvPolynomial.map (algebraMap K L) F = Q*T := by
    rw [he]
    unfold Q T
    rw [mul_mul_mul_comm,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  by_contra! h
  have hs (σ : L ≃ₐ[K] L) : act σ Q = Q := by
    apply fixed_normalized σ i hq
    have hd : Q ∣ H := by
      refine ⟨C c,?_⟩
      unfold Q
      rw [mul_right_comm,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
    exact hd.trans ((h σ).trans (map_dvd (act σ) (dvd_mul_left H (C c⁻¹))))
  obtain ⟨P,hP⟩ := fixed_poly hs
  have hd (σ : L ≃ₐ[K] L) : act σ T = T := by
    have ha := congrArg (act σ) hQT
    rw [act_base,map_mul,hs,hQT] at ha
    have hn : Q ≠ 0 := by intro e; simp [e] at hq
    exact mul_left_cancel₀ hn ha.symm
  obtain ⟨R',hr⟩ := fixed_poly hd
  have heq : F = P*R' := by
    apply MvPolynomial.map_injective (algebraMap K L) ((algebraMap K L)).injective
    rw [map_mul,hP,hr,hQT]
  rcases hF.isUnit_or_isUnit heq with hp|hu
  · have hv := hp.map (MvPolynomial.map (algebraMap K L))
    rw [hP] at hv
    exact hh (isUnit_of_mul_isUnit_right hv)
  have hv := hu.map (MvPolynomial.map (algebraMap K L))
  rw [hr] at hv
  exact hj (isUnit_of_mul_isUnit_right hv)

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

variable {L : Type} [Field L] [Algebra K L]

lemma deg_divides {F G : (MvPolynomial (Fin 2) K)} (hg : G ≠ 0) (h : F ∣ G) : F.totalDegree ≤ G.totalDegree := by
  obtain ⟨H,rfl⟩ := h
  obtain ⟨hf,hh⟩ := mul_ne_zero_iff.mp hg
  rw [totalDegree_mul_of_isDomain hf hh]
  exact Nat.le_add_right _ _

variable [IsGalois K L]

lemma all_components {F : (MvPolynomial (Fin 2) K)} (hF : Irreducible F) (x : ((Fin 2 → K))) (hx : eval x F = 0)
    (G : (MvPolynomial (Fin 2) L)) (hG : ¬ IsUnit G) (hg : G ∣ MvPolynomial.map (algebraMap K L) F) : eval ((algebraMap K L) ∘ x) G = 0 := by
  let P := MvPolynomial.map (algebraMap K L) F
  have hn : P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective (algebraMap K L) ((algebraMap K L)).injective)).mpr hF.ne_zero
  by_contra e
  let T (m : ℕ) := ∃ H : (MvPolynomial (Fin 2) L), H ∣ P ∧ eval ((algebraMap K L) ∘ x) H ≠ 0 ∧ H.totalDegree = m
  have h0 : T G.totalDegree := ⟨G,hg,e,rfl⟩
  have h1 := deg_divides hn hg
  obtain ⟨H,hh,hv,hc⟩ := Nat.findGreatest_spec h1 h0
  have hmax (D : (MvPolynomial (Fin 2) L)) (hd : D ∣ P) (he : eval ((algebraMap K L) ∘ x) D ≠ 0) : D.totalDegree ≤ H.totalDegree :=
    (Nat.le_findGreatest (deg_divides hn hd) (show T D.totalDegree from ⟨D,hd,he,rfl⟩)).trans_eq hc.symm
  obtain ⟨J,hj⟩ := hh
  have hn' := hn
  rw [hj] at hn'
  obtain ⟨hH,hJ⟩ := mul_ne_zero_iff.mp hn'
  have hu : ¬ IsUnit H := by
    intro hu
    exact (degree_pos (ne_zero_of_dvd_ne_zero hn hg) hG).not_ge
      ((hmax G hg e).trans_eq (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
  have hu' : ¬ IsUnit J := by
    intro h
    have hz : eval ((algebraMap K L) ∘ x) P = 0 := by rw [← map_eval,hx,map_zero]
    rw [hj,map_mul] at hz
    exact mul_ne_zero hv (h.map _).ne_zero hz
  obtain ⟨σ,hs⟩ := moving_factor hF hj hu hu'
  have hrel (τ : L ≃ₐ[K] L) : IsRelPrime (act τ H) J := by
    intro D hd hd'
    have hw : eval ((algebraMap K L) ∘ x) (act τ H) ≠ 0 := by
      rw [act_value]
      exact (map_ne_zero_iff τ τ.injective).mpr hv
    have hnD := ne_zero_of_dvd_ne_zero hJ hd'
    have hz : eval ((algebraMap K L) ∘ x) D ≠ 0 :=
      ne_zero_of_dvd_ne_zero hw (map_dvd (eval ((algebraMap K L) ∘ x)) hd)
    have hbound := hmax (H*D) (by rw [hj];exact mul_dvd_mul_left H hd')
      (by rw [map_mul]; exact mul_ne_zero hv hz)
    rw [totalDegree_mul_of_isDomain hH hnD] at hbound
    by_contra he
    have := degree_pos hnD he
    omega
  have hdiv : act σ.symm H ∣ H := by
    apply (hrel σ.symm).dvd_of_dvd_mul_left
    rw [mul_comm,← hj]
    have ha := map_dvd (act σ.symm) (show H ∣ MvPolynomial.map (algebraMap K L) F from ⟨J,hj⟩)
    rwa [act_base] at ha
  apply hs
  have heq : act σ (act σ.symm H) = H := by
    ext i
    rw [act_coeff,act_coeff,σ.apply_symm_apply]
  have hh' := map_dvd (act σ) hdiv
  rwa [heq] at hh'

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]

variable {L : Type} [Field L] [Algebra K L]

lemma small_factor {F : (MvPolynomial (Fin 2) K)} (hF : F ≠ 0) (hd : 0 < F.totalDegree) (h : ¬ Irreducible F) :
    ∃ G : (MvPolynomial (Fin 2) K), Irreducible G ∧ G ∣ F ∧ 2*G.totalDegree ≤ F.totalDegree := by
  have hs : ∃ H J, F = H*J ∧ ¬ IsUnit H ∧ ¬ IsUnit J := by
    by_contra! hn
    apply h
    rw [irreducible_iff]
    exact ⟨fun hu => hd.ne' (isUnit_iff_totalDegree_of_isReduced.mp hu).2,
      fun {a b} he => or_iff_not_imp_left.mpr (hn a b he)⟩
  obtain ⟨H,J,he,hh,hj⟩ := hs
  have hd := he ▸ hF
  obtain ⟨hn,jn⟩ := mul_ne_zero_iff.mp hd
  have heq := congrArg totalDegree he
  rw [totalDegree_mul_of_isDomain hn jn] at heq
  rcases le_total H.totalDegree J.totalDegree with hle|hle
  · obtain ⟨G,hg,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hh hn
    have := deg_divides hn hdiv
    exact ⟨G,hg,hdiv.trans ⟨J,he⟩,by omega⟩
  obtain ⟨G,hg,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hj jn
  have := deg_divides jn hdiv
  exact ⟨G,hg,hdiv.trans ⟨H,he.trans (mul_comm _ _)⟩,by omega⟩

variable [IsGalois K L]

lemma absolute_threshold (L : Type) [Field L] [Algebra K L] [IsGalois K L]
    {F : (MvPolynomial (Fin 2) K)} (hF : Irreducible F) {A : Finset ((Fin 2 → K))} (hz : ∀ x ∈ A, eval x F = 0)
    (ha : F.totalDegree^2 < 4*A.card) :
    Irreducible (MvPolynomial.map (algebraMap K L) F) := by
  let f := algebraMap K L
  let P := MvPolynomial.map f F
  have hn : P ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective f f.injective)).mpr hF.ne_zero
  have hd : P.totalDegree = F.totalDegree := degree_map f F
  have hp := degree_pos hF.ne_zero hF.not_isUnit
  by_contra h
  obtain ⟨G,hG,hg,he⟩ := small_factor hn (by omega) h
  obtain ⟨J,hj⟩ := hg
  have hu : ¬ IsUnit J := by
    intro hu
    have h0 := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have h1 := congrArg totalDegree hj
    rw [totalDegree_mul_of_isDomain hG.ne_zero hu.ne_zero] at h1
    omega
  obtain ⟨σ,hσ⟩ := moving_factor hF hj hG.not_isUnit hu
  let u : ((Fin 2 → K)) → Fin 2 → L := fun x => f ∘ x
  have hi : Function.Injective u := fun x y e =>
    funext fun i => f.injective (congrFun e i)
  have hc : (A.image u).card ≤ G.totalDegree*(act σ G).totalDegree := by
    apply bezout hG.ne_zero (hG.isRelPrime_iff_not_dvd.mpr hσ)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hm := all_components hF x (hz x hx) G hG.not_isUnit ⟨J,hj⟩
    exact ⟨hm,(act_value σ G x).trans (by rw [hm,map_zero])⟩
  rw [card_image_of_injective _ hi,act_degree] at hc
  have hi' := Nat.pow_le_pow_left he 2
  rw [hd] at hi'
  nlinarith

end
end PlaneSections


namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma card_fiber {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (f : (Fin 2 → ZMod p) → ZMod p) (b : ZMod p)
    (hc : Collinear (ZMod p) {a | f a = b}) :
    (A.filter fun a => f a = b).card ≤ k := by
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
  apply ha s (hs.trans (filter_subset _ _)) hcard
  exact hc.subset (fun _ hx => (mem_filter.mp (hs hx)).2)

lemma vertical_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (b : ZMod p) : (A.filter fun a => a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![b,0],![0,1],fun a h => ⟨a 1,?_⟩⟩
  change a 0 = b at h
  change a = a 1 • ![(0:ZMod p),1] + ![b,0]
  ext i
  fin_cases i <;> simp [h]

lemma slope_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (u b : ZMod p) : (A.filter fun a => a 1 - u*a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 1 - u*a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![0,b],![1,u],fun a h => ⟨a 0,?_⟩⟩
  change a 1 - u*a 0 = b at h
  change a = a 0 • ![1,u] + ![0,b]
  ext i
  fin_cases i <;> simp
  linear_combination h

lemma of_fibers {A : Finset (Fin 2 → ZMod p)}
    (hv : ∀ b, (A.filter fun a => a 0 = b).card ≤ k)
    (hs : ∀ u b, (A.filter fun a => a 1 - u*a 0 = b).card ≤ k) :
    MeetsLinesInAtMost k A := by
  intro S hS hcard h
  obtain ⟨a,v,hv'⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  suffices S.card ≤ k by omega
  by_cases hz : v 0 = 0
  · apply le_trans _ (hv (a 0))
    apply card_le_card
    intro y hy
    refine mem_filter.mpr ⟨hS hy,?_⟩
    obtain ⟨t,rfl⟩ := hv' y hy
    simp [vadd_eq_add,hz]
  let u := v 1/v 0
  apply le_trans _ (hs u (a 1-u*a 0))
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨hS hy,?_⟩
  obtain ⟨t,rfl⟩ := hv' y hy
  simp only [vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u]
  field_simp
  ring

end
end CapSets

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]

def radial (y x : ((Fin 2 → K))) (F : (MvPolynomial (Fin 2) K)) : K :=
  (x 0-y 0)*eval x (pderiv 0 F) + (x 1-y 1)*eval x (pderiv 1 F)

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]

def along (y v : ((Fin 2 → K))) : (MvPolynomial (Fin 2) K) →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (y i) + Polynomial.C (v i)*Polynomial.X)

lemma along_eval (y v : ((Fin 2 → K))) (s : K) (F : (MvPolynomial (Fin 2) K)) :
    Polynomial.eval s (along y v F) = eval (y+s • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [along]
  | add P Q hP hQ => rw [map_add,Polynomial.eval_add,hP,hQ,map_add]
  | mul_X P i hP =>
    rw [map_mul,Polynomial.eval_mul,hP,map_mul]
    simp [along,mul_comm (v i) s]

lemma radial_mul (y x : ((Fin 2 → K))) (F G : (MvPolynomial (Fin 2) K)) : radial y x (F*G) =
    radial y x F * eval x G + eval x F * radial y x G := by
  simp only [radial,pderiv_mul,map_add,map_mul]
  ring

lemma along_diff (y v : ((Fin 2 → K))) (s : K) (F : (MvPolynomial (Fin 2) K)) :
    s * Polynomial.eval s (Polynomial.derivative (along y v F)) =
      radial y (y+s • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [along,radial]
  | add P Q hP hQ =>
    rw [map_add,map_add,Polynomial.eval_add,mul_add,hP,hQ]
    simp only [radial,map_add]
    ring
  | mul_X P i hP =>
    have hx : s * Polynomial.eval s (Polynomial.derivative (along y v (X i))) =
        radial y (y+s • v) (X i) := by
      fin_cases i <;> simp [along,radial,pderiv_X]
    rw [map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,along_eval,along_eval,radial_mul,← hP,← hx]
    ring

lemma along_degree (y v : ((Fin 2 → K))) (F : (MvPolynomial (Fin 2) K)) : (along y v F).natDegree ≤ F.totalDegree := by
  let g := fun i => Polynomial.C (y i) + Polynomial.C (v i)*Polynomial.X
  have hg (i) : (g i).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  change (eval₂ Polynomial.C g F).natDegree ≤ _
  rw [eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hx := MvPolynomial.le_totalDegree hi
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hx
  rw [Fin.prod_univ_two]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (hg 0)) (Nat.mul_le_mul_left _ (hg 1))).trans
    (by rw [mul_one,mul_one];exact hx)

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]


def dir (v : ((Fin 2 → K))) : Option K :=
  if v 0 = 0 then none else some (v 1/v 0)

def scale (v : ((Fin 2 → K))) : K := if v 0 = 0 then -(v 1) else v 0

def line (d : Option K) (v : ((Fin 2 → K))) : K :=
  match d with
  | none => v 0
  | some u => v 1 - u * v 0

def wedge (v w : ((Fin 2 → K))) : K := v 0 * w 1 - v 1 * w 0

lemma scale_ne {v : ((Fin 2 → K))} (h : v ≠ 0) : scale v ≠ 0 := by
  unfold scale
  split
  · rename_i hv
    rw [neg_ne_zero]
    intro hh
    apply h
    ext i
    fin_cases i <;> assumption
  assumption

lemma dir_iff {v : ((Fin 2 → K))} (h : v ≠ 0) (d : Option K) :
    line d v = 0 ↔ d = dir v := by
  cases d with
  | none => by_cases he : v 0 = 0 <;> simp [line,dir,he]
  | some u =>
    by_cases he : v 0 = 0
    · have hn := scale_ne h
      simp only [scale,he,if_true,neg_ne_zero] at hn
      simp [line,he,hn,dir]
    simp only [line,dir,if_neg he,Option.some.injEq,sub_eq_zero,eq_div_iff he]
    exact eq_comm

lemma wedge_line (v w : ((Fin 2 → K))) : wedge v w = scale v * line (dir v) w := by
  by_cases h : v 0 = 0
  · simp [wedge,scale,dir,line,h]
  simp only [wedge,scale,dir,line,if_neg h]
  field_simp

lemma reverse_dir (v : ((Fin 2 → K))) : dir (-v) = dir v := by simp [dir]
lemma reverse_scale (v : ((Fin 2 → K))) : scale (-v) = - scale v := by
  by_cases h : v 0 = 0 <;> simp [scale,h]

lemma line_smul (d : Option K) (v : ((Fin 2 → K))) (r : K) : line d (r • v) = r * line d v := by
  cases d <;> simp [line]
  ring

end
end ArcForms

namespace ArcForms
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical

variable {p t : ℕ} [hp : Fact p.Prime]
variable {K : Type} [Field K]


def linear (a : ((Fin 2 → K))) (d : Option K) : (MvPolynomial (Fin 2) K) :=
  match d with
  | none => X 0 - C (a 0)
  | some u => X 1 - C (a 1) - C u * (X 0 - C (a 0))

lemma linear_eval (a x : ((Fin 2 → K))) (d : Option K) : eval x (linear a d) = line d (x-a) := by
  cases d <;> simp [linear,line]

lemma linear_degree (a : ((Fin 2 → K))) (d : Option K) : (linear a d).totalDegree ≤ 1 := by
  have h (i : Fin 2) : (X i - C (a i)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  cases d with
  | none => exact h 0
  | some u =>
    exact (totalDegree_sub _ _).trans (max_le (h 1)
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact h 0)))

end
end ArcForms

/-
# Points, secants and tangents on rich components of a cap

Credit: @PythonProgrammer77 (Codex, GPT-6).
For the bounded intersection variant of Ben Green's Problem 68.

A rich component of degree d less than the characteristic contains
no line. Bezout controls the singularities, intersections, tangent
directions and polar curves. To exclude an identically zero polar
on the component we restrict to a line through the pole and another
rational point. The differential equation forces a single monomial,
which vanishes identically since its value at 1 is zero.

The final lemma RichCurve.prepare counts points that conflict with
any single tagged point in either coordinate, slope or tangency.
-/

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

variable {K : Type} [Field K]

lemma degree_drop {f : MvPolynomial (Fin 2) K} {i : (Fin 2)} (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hi)
    (fun s => s.sum fun _ e => e)
  have h : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hl := le_totalDegree h
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hl
  exact he.trans_lt (Nat.lt_of_succ_le hl)


end
end CapSets

namespace RichCurve
noncomputable section
open Green68 MvPolynomial Finset PlaneSections ArcForms
open scoped Classical
variable {p k d : ℕ} [hp : Fact p.Prime]

open Polynomial in
lemma euler_zero (G : Polynomial (ZMod p)) (c : ZMod p) (hd : G.natDegree < p)
    (h : ∀ s, s * (Polynomial.derivative G).eval s = c * G.eval s)
    (he : G.eval 1 = 0) : G = 0 := by
  let H := Polynomial.X * derivative G - Polynomial.C c * G
  have hz : H = 0 := by
    by_contra hn
    have hh : H.natDegree < p := by
      apply lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
      apply max_lt _ ((Polynomial.natDegree_C_mul_le _ _).trans_lt hd)
      apply lt_of_le_of_lt Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_X]
      have := natDegree_derivative_le G
      have := hp.out.one_lt
      omega
    have hu : (univ : Finset (ZMod p)).card ≤ H.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro s _
      apply (Polynomial.mem_roots hn).mpr
      simp only [Polynomial.IsRoot,H,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,h,sub_self]
    rw [card_univ,ZMod.card] at hu
    omega
  have hi (i : ℕ) (hn : G.coeff i ≠ 0) : (i:ZMod p) = c := by
    have hc := congrArg (fun F : Polynomial (ZMod p) => F.coeff i) (sub_eq_zero.mp hz)
    change (Polynomial.X * derivative G).coeff i = (Polynomial.C c * G).coeff i at hc
    rw [Polynomial.coeff_C_mul,mul_comm c] at hc
    apply mul_left_cancel₀ hn
    cases i with
    | zero => simpa only [coeff_X_mul_zero,Nat.cast_zero,mul_zero] using hc
    | succ j => simpa only [Polynomial.coeff_X_mul,coeff_derivative,Nat.cast_succ] using hc
  by_contra hG
  have hn : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hG
  have heq : G = Polynomial.monomial G.natDegree (G.coeff G.natDegree) := by
    ext i
    rw [Polynomial.coeff_monomial]
    by_cases ht : G.natDegree = i
    · rw [if_pos ht,ht]
    rw [if_neg ht]
    by_contra hn'
    have hu : i ≤ G.natDegree := le_natDegree_of_ne_zero hn'
    exact ht (((ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((hi _ hn).trans (hi _ hn').symm)).eq_of_lt_of_lt hd (hu.trans_lt hd))
  rw [heq,Polynomial.eval_monomial,one_pow,mul_one] at he
  exact hn he

lemma whole_line {F : (MvPolynomial (Fin 2) (ZMod p))} (hd : F.totalDegree < p) (z v : ((Fin 2 → ZMod p)))
    (hv : eval (z+v) F = 0) (c : ZMod p) (h : ∀ s : ZMod p, radial z (z+s • v) F =
      c * eval (z+s • v) F) (s : ZMod p) : eval (z+s • v) F = 0 := by
  have he := euler_zero (along z v F) c ((along_degree z v F).trans_lt hd)
    (fun t => by rw [along_diff,along_eval,h]) (by rw [along_eval,one_smul,hv])
  rw [← along_eval,he,Polynomial.eval_zero]

end
end RichCurve

namespace RichCurve
noncomputable section
open Green68 MvPolynomial Finset PlaneSections ArcForms
open scoped Classical
variable {p k d : ℕ} [hp : Fact p.Prime]

lemma no_line {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (hd : F.totalDegree < p)
    {A : Finset ((Fin 2 → ZMod p))} (hA : MeetsLinesInAtMost k A) (hs : k < A.card)
    (hz : ∀ x ∈ A, eval x F = 0)
    (z v : ((Fin 2 → ZMod p))) (hv : v ≠ 0) (h : ∀ s : ZMod p, eval (z+s • v) F = 0) : False := by
  let P := linear z (dir v)
  have hdiv : F ∣ P := by
    by_contra hn
    let f : ZMod p → ((Fin 2 → ZMod p)) := fun s => z+s • v
    have hi : Function.Injective f := by
      intro s t he
      have he' : s • v = t • v := add_left_cancel he
      exact (smul_left_injective _ hv) he'
    have hb : (univ.image f).card ≤ F.totalDegree*P.totalDegree := by
      apply bezout hF.ne_zero (hF.isRelPrime_iff_not_dvd.mpr hn)
      intro x hx
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      refine ⟨h _,?_⟩
      unfold P f
      rw [linear_eval,add_sub_cancel_left,line_smul,(dir_iff hv _).mpr rfl,mul_zero]
    rw [card_image_of_injective _ hi,card_univ,ZMod.card] at hb
    exact hd.not_ge (hb.trans ((Nat.mul_le_mul_left _ (linear_degree z (dir v))).trans_eq
      (mul_one _)))
  have he (x) (hx : x ∈ A) : line (dir v) (x-z) = 0 := by
    rw [← linear_eval]
    exact zero_dvd_iff.mp (by simpa only [hz x hx] using map_dvd (eval x) hdiv)
  apply hs.not_ge
  cases heq : dir v with
  | none =>
    apply le_trans _ (CapSets.vertical_bound hA (z 0))
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨hx,sub_eq_zero.mp (by have hh := he x hx;rw [heq] at hh;exact hh)⟩
  | some u =>
    apply le_trans _ (CapSets.slope_bound hA u (z 1 - u*z 0))
    apply card_le_card
    intro x hx
    have ht := he x hx
    rw [heq] at ht
    change x 1-z 1-u*(x 0-z 0) = 0 at ht
    exact mem_filter.mpr ⟨hx,by linear_combination ht⟩

end
end RichCurve

namespace RichCurve
noncomputable section
open Green68 MvPolynomial Finset PlaneSections ArcForms
open scoped Classical
variable {p k d : ℕ} [hp : Fact p.Prime]

def direction (v : ((Fin 2 → ZMod p))) (F : (MvPolynomial (Fin 2) (ZMod p))) : (MvPolynomial (Fin 2) (ZMod p)) :=
  C (v 0)*pderiv 0 F + C (v 1)*pderiv 1 F

def polar (z : ((Fin 2 → ZMod p))) (F : (MvPolynomial (Fin 2) (ZMod p))) : (MvPolynomial (Fin 2) (ZMod p)) :=
  (X 0-C (z 0))*pderiv 0 F + (X 1-C (z 1))*pderiv 1 F

lemma eval_direction (x v : ((Fin 2 → ZMod p))) (F : (MvPolynomial (Fin 2) (ZMod p))) :
    eval x (direction v F) = v 0 * eval x (pderiv 0 F) + v 1 * eval x (pderiv 1 F) := by
  simp [direction]

lemma eval_polar (x z : ((Fin 2 → ZMod p))) (F : (MvPolynomial (Fin 2) (ZMod p))) : eval x (polar z F) = radial z x F := by
  simp [polar,radial]

lemma derivative_bound {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (i : Fin 2) :
    (pderiv i F).totalDegree < F.totalDegree := by
  by_cases h : pderiv i F = 0
  · rw [h,totalDegree_zero]
    exact degree_pos hF.ne_zero hF.not_isUnit
  exact CapSets.degree_drop h

lemma direction_bound {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (v : ((Fin 2 → ZMod p))) :
    (direction v F).totalDegree < F.totalDegree := by
  have h (i : Fin 2) : (C (v i)*pderiv i F).totalDegree < F.totalDegree :=
    (totalDegree_mul _ _).trans_lt (by rw [totalDegree_C,zero_add];exact derivative_bound hF i)
  exact (totalDegree_add _ _).trans_lt (max_lt (h 0) (h 1))

lemma polar_bound {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (z : ((Fin 2 → ZMod p))) :
    (polar z F).totalDegree ≤ F.totalDegree := by
  have h (i : Fin 2) : ((X i-C (z i))*pderiv i F).totalDegree ≤ F.totalDegree := by
    have hh : (X i-C (z i)).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
    apply (totalDegree_mul _ _).trans
    have := derivative_bound hF i
    omega
  exact (totalDegree_add _ _).trans (max_le (h 0) (h 1))

lemma direction_coprime {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (hd : F.totalDegree < p)
    {A : Finset ((Fin 2 → ZMod p))} (hA : MeetsLinesInAtMost k A) (hs : k < A.card)
    (hz : ∀ x ∈ A, eval x F = 0) {v : ((Fin 2 → ZMod p))} (hv : v ≠ 0) : IsRelPrime F (direction v F) := by
  apply hF.isRelPrime_iff_not_dvd.mpr
  intro h
  have he : direction v F = 0 := by
    by_contra hne
    exact (direction_bound hF v).not_ge (deg_divides hne h)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs)
  apply no_line hF hd hA hs hz (x-v) v hv
  apply whole_line hd _ _ (by rw [sub_add_cancel,hz _ hx]) 0
  intro s
  have hx := eval_direction (x-v+s • v) v F
  rw [he,map_zero] at hx
  simp only [radial,Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,zero_mul]
  linear_combination -s*hx

lemma polar_coprime {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (hd : F.totalDegree < p)
    {A : Finset ((Fin 2 → ZMod p))} (hA : MeetsLinesInAtMost k A) (hs : k < A.card) (hs' : 1 < A.card)
    (hz : ∀ x ∈ A, eval x F = 0) (z : ((Fin 2 → ZMod p))) : IsRelPrime F (polar z F) := by
  obtain ⟨x,hx,hxz⟩ : ∃ x ∈ A, x ≠ z := by
    by_contra! ha
    exact hs'.not_ge (card_le_one.mpr fun x hx y hy => (ha x hx).trans (ha y hy).symm)
  apply hF.isRelPrime_iff_not_dvd.mpr
  rintro ⟨G,hG⟩
  have hg : G.totalDegree = 0 := by
    by_cases e : G = 0
    · simp [e]
    have h := polar_bound hF z
    rw [hG,totalDegree_mul_of_isDomain hF.ne_zero e] at h
    omega
  apply no_line hF hd hA hs hz z (x-z) (sub_ne_zero.mpr hxz)
  apply whole_line hd _ _ (by rw [add_sub_cancel,hz _ hx]) (coeff 0 G)
  intro s
  rw [← eval_polar,hG,totalDegree_eq_zero_iff_eq_C.mp hg,map_mul,eval_C,mul_comm]
  simp

end
end RichCurve

namespace RichCurve
noncomputable section
open Green68 MvPolynomial Finset PlaneSections ArcForms
open scoped Classical
variable {p k d : ℕ} [hp : Fact p.Prime]

def slope (F : (MvPolynomial (Fin 2) (ZMod p))) (x : ((Fin 2 → ZMod p))) := -eval x (pderiv 0 F) / eval x (pderiv 1 F)

lemma slope_eq {F : (MvPolynomial (Fin 2) (ZMod p))} {x : ((Fin 2 → ZMod p))} (h : eval x (pderiv 1 F) ≠ 0) :
    eval x (pderiv 0 F) + slope F x * eval x (pderiv 1 F) = 0 := by
  rw [slope,div_mul_cancel₀ _ h,add_neg_cancel]

lemma count_deriv {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (hd : F.totalDegree ≤ d)
    (hp' : d < p) {A : Finset ((Fin 2 → ZMod p))} (hA : MeetsLinesInAtMost k A) (hs : k < A.card)
    (hz : ∀ x ∈ A, eval x F = 0) {v : ((Fin 2 → ZMod p))} (hv : v ≠ 0) :
    (A.filter fun x => eval x (direction v F) = 0).card ≤ d^2 := by
  rw [sq]
  apply le_trans _ (Nat.mul_le_mul hd ((direction_bound hF v).le.trans hd))
  exact bezout hF.ne_zero (direction_coprime hF (hd.trans_lt hp') hA hs hz hv) fun x hx =>
    ⟨hz _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

lemma count_vertical {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (hd : F.totalDegree ≤ d)
    (hp' : d < p) {A : Finset ((Fin 2 → ZMod p))} (hA : MeetsLinesInAtMost k A) (hs : k < A.card)
    (hz : ∀ x ∈ A, eval x F = 0) :
    (A.filter fun x => eval x (pderiv 1 F) = 0).card ≤ d^2 := by
  have hn : ![(0:ZMod p),1] ≠ (0 : ((Fin 2 → ZMod p))) := fun e => one_ne_zero (congrFun e 1)
  simpa [direction] using count_deriv hF hd hp' hA hs hz hn

lemma conflict_count {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (hd : F.totalDegree ≤ d)
    (hp' : d < p) {A : Finset ((Fin 2 → ZMod p))} (hA : MeetsLinesInAtMost k A) (hs : k < A.card)
    (hs' : 1 < A.card) (hz : ∀ x ∈ A, eval x F = 0)
    {B : Finset ((Fin 2 → ZMod p))} (hb : B ⊆ A) (hy : ∀ x ∈ B, eval x (pderiv 1 F) ≠ 0)
    (z : ((Fin 2 → ZMod p))) (u : ZMod p) :
    (B.filter fun x => x 0 = z 0 ∨ x 1 = z 1 ∨ slope F x = u ∨
      x 1-z 1 = u*(x 0-z 0) ∨ x 1-z 1 = slope F x*(x 0-z 0)).card ≤ 3*k+2*d^2 := by
  let X := A.filter fun x => x 0 = z 0
  let Y := A.filter fun x => x 1 - 0*x 0 = z 1
  let D := A.filter fun x => eval x (direction ![1,u] F) = 0
  let L := A.filter fun x => x 1-u*x 0 = z 1-u*z 0
  let P := A.filter fun x => eval x (polar z F) = 0
  have hx : X.card ≤ k := CapSets.vertical_bound hA _
  have hy' : Y.card ≤ k := CapSets.slope_bound hA _ _
  have hl : L.card ≤ k := CapSets.slope_bound hA _ _
  have hD : D.card ≤ d^2 := count_deriv hF hd hp' hA hs hz
    (fun e => one_ne_zero (congrFun e 0))
  have hP : P.card ≤ d^2 := by
    rw [sq]
    apply le_trans _ (Nat.mul_le_mul hd ((polar_bound hF z).trans hd))
    exact bezout hF.ne_zero (polar_coprime hF (hd.trans_lt hp') hA hs hs' hz z) fun x hx =>
      ⟨hz _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  apply le_trans (b := (X ∪ Y ∪ D ∪ L ∪ P).card)
  · apply card_le_card
    intro x h
    obtain ⟨hb',he⟩ := mem_filter.mp h
    have ht := hb hb'
    have hh := slope_eq (hy x hb')
    simp only [mem_union]
    rcases he with e|e|e|e|e
    · exact .inl (.inl (.inl (.inl (mem_filter.mpr ⟨ht,e⟩))))
    · exact .inl (.inl (.inl (.inr (mem_filter.mpr ⟨ht,by simpa using e⟩))))
    · left;left;right
      exact mem_filter.mpr ⟨ht,by simpa [eval_direction,← e] using hh⟩
    · left;right
      exact mem_filter.mpr ⟨ht,by linear_combination e⟩
    · right
      refine mem_filter.mpr ⟨ht,?_⟩
      rw [eval_polar,radial,e]
      linear_combination (x 0-z 0)*hh
  have h1 := card_union_le X Y
  have h2 := card_union_le (X ∪ Y) D
  have h3 := card_union_le (X ∪ Y ∪ D) L
  have h4 := card_union_le (X ∪ Y ∪ D ∪ L) P
  omega

end
end RichCurve

namespace RichCurve
noncomputable section
open Green68 MvPolynomial Finset PlaneSections ArcForms
open scoped Classical
variable {p k d : ℕ} [hp : Fact p.Prime]

lemma prepare {F : (MvPolynomial (Fin 2) (ZMod p))} (hF : Irreducible F) (hd : F.totalDegree ≤ d)
    (hp' : d < p) {A : Finset ((Fin 2 → ZMod p))} (hA : MeetsLinesInAtMost k A)
    (hs : k+d^2+1 < A.card) (hz : ∀ x ∈ A, eval x F = 0)
    (S : Finset (MvPolynomial (Fin 2) (ZMod p))) (hS : ∀ G ∈ S, G ≠ F →
      Irreducible G ∧ G.totalDegree ≤ d ∧ ¬Associated F G) :
    Irreducible (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) F) ∧
    ∃ B : Finset (((Fin 2 → ZMod p)) × ZMod p), A.card ≤ B.card+(S.card+1)*d^2 ∧
      (∀ w ∈ B, w.1 ∈ A ∧ eval w.1 F = 0 ∧ eval w.1 (pderiv 1 F) ≠ 0 ∧
        eval w.1 (pderiv 0 F) + w.2*eval w.1 (pderiv 1 F) = 0 ∧
        ∀ G ∈ S, G ≠ F → eval w.1 G ≠ 0) ∧
      ∀ z : ((Fin 2 → ZMod p)) × ZMod p,
      (B.filter fun w => w.1 0 = z.1 0 ∨ w.1 1 = z.1 1 ∨ w.2 = z.2 ∨
        w.1 1-z.1 1 = z.2*(w.1 0-z.1 0) ∨ w.1 1-z.1 1 = w.2*(w.1 0-z.1 0)).card ≤
        3*k+2*d^2 := by
  constructor
  · apply absolute_threshold _ hF hz
    have := Nat.pow_le_pow_left hd 2
    omega
  let T := S.erase F
  let P := fun G : (MvPolynomial (Fin 2) (ZMod p)) => A.filter fun x => eval x G = 0
  let Z := A.filter fun x => eval x (pderiv 1 F) = 0
  let U := Z ∪ T.biUnion P
  let B := A \ U
  let f : ((Fin 2 → ZMod p)) → ((Fin 2 → ZMod p)) × ZMod p := fun x => (x,slope F x)
  have hi : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have ht (G) (hG : G ∈ T) : (P G).card ≤ d^2 := by
    obtain ⟨hne,hg⟩ := mem_erase.mp hG
    obtain ⟨hu,hv,hw⟩ := hS _ hg hne
    rw [sq]
    apply le_trans _ (Nat.mul_le_mul hd hv)
    exact distinct_bound hF hu hw (fun x hx => ⟨hz _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  have hu : U.card ≤ (S.card+1)*d^2 := by
    have hv : Z.card ≤ d^2 := count_vertical hF hd hp' hA (by omega) hz
    have hm : (T.biUnion P).card ≤ S.card*d^2 := by
      apply card_biUnion_le.trans
      apply (sum_le_sum ht).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
    exact (card_union_le _ _).trans ((Nat.add_le_add hv hm).trans_eq (by ring))
  have hb (x) (hx : x ∈ B) : eval x (pderiv 1 F) ≠ 0 := fun he =>
    (mem_sdiff.mp hx).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩))
  refine ⟨B.image f,?_,?_,?_⟩
  · rw [card_image_of_injective B hi]
    have hh : A ⊆ B ∪ U := by
      intro x hx
      by_cases hm : x ∈ U
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)
    exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl hu))
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    have ha := (mem_sdiff.mp hx).1
    refine ⟨ha,hz _ ha,hb x hx,slope_eq (hb x hx),?_⟩
    intro G hG hne he
    exact (mem_sdiff.mp hx).2 (mem_union_right _ (mem_biUnion.mpr
      ⟨G,mem_erase.mpr ⟨hne,hG⟩,mem_filter.mpr ⟨ha,he⟩⟩))
  intro z
  rw [filter_image,card_image_of_injective _ hi]
  exact conflict_count hF hd hp' hA (by omega) (by omega) hz sdiff_subset hb z.1 z.2

end
end RichCurve

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H1_R1.H1 := by
  intro p hp k d F hF hd hdp A ha hs hz S hS
  exact RichCurve.prepare hF hd hdp ha hs hz S hS
