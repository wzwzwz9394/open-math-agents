import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Which carriers can occur in a support at a common node?

Three full families leave eighteen common nodes. If a carrier occurs
in a support at such a node, it meets each other family in exactly
five distinct nodes. Fewer would give a sextic separator on a complete
four-by-five grid. On the other hand, a reused carrier of size five
would force a complete four-by-six grid, impossible in degree seven.
Hence every such carrier has size six or seven and contains respectively
four or three common nodes.

The remaining alternatives are a support reusing two disjoint sevens
from one family, with its forced three-by-five rectangle and a unique
covered user of that pair, or at most
one carrier from each family in every common-node support.
The original statement is by @thatoneguy006.

Interpolation and rectangular rank arguments adapted from @drdedge,
lefttosolve2/open-math-agents PR #354602, Apache-2.0. This allows
different line sizes and coincident nodes in the original families.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

open MvPolynomial Module in
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem eligible {X : Finset (ℝ × ℝ)} (gc : IsGC 7 X) :
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 3 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, ∀ x ∈ R.biUnion id, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
        (∀ l ∈ S, line l) → S.biUnion id = X.erase x →
        (S ∩ R).card ≤ 2 ∧ ((S ∩ R).card = 2 → ((S ∩ R).biUnion id).card = 14)) →
      let Z := X \ G.biUnion M
      (∀ x ∈ Z, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 → (∀ l ∈ S, line l) →
        S.biUnion id = X.erase x → ∀ R ∈ G, ∀ l ∈ S ∩ R,
        6 ≤ l.card ∧ (l ∩ Z).card + l.card = 10 ∧ ∀ Q ∈ G, Q ≠ R → (l ∩ Q.biUnion id).card = 5) ∧
      (∀ x ∈ Z, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 → (∀ l ∈ S, line l) →
        S.biUnion id = X.erase x → ∀ R ∈ G, (S ∩ R).card = 2 →
        ∀ y ∈ R.biUnion id, ∀ T : Finset (Finset (ℝ × ℝ)), T.card = 7 → (∀ l ∈ T, line l) →
          T.biUnion id = X.erase y → S ∩ R ⊆ T → x = y) := by
  let through (u : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
  let lineSet (X : Finset (ℝ × ℝ)) (u : (ℝ × ℝ × ℝ)) := X.filter (through u)
  let DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
  let valAt (p : (ℝ × ℝ)) : (MvPolynomial (Fin 2) ℝ) →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
  let form (u : (ℝ × ℝ × ℝ)) : (MvPolynomial (Fin 2) ℝ) :=
    C u.1 * MvPolynomial.X 0 + C u.2.1 * MvPolynomial.X 1 + C u.2.2
  have form_through (u : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) :
      valAt p (form u) = 0 ↔ through u p := by
    simp [valAt, form, through]
  have form_degree (u : (ℝ × ℝ × ℝ)) : (form u).totalDegree ≤ 1 := by
    unfold form
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  let exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
    {m | m.sum (fun _ e => e) ≤ d}
  have exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
      m ∈ exps d ↔ m 0 + m 1 ≤ d := by
    simp only [exps, Set.mem_ofPred_eq]
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  let expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) := {
    toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
      ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
    invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
      rw [exps_iff]
      change ij.2.val + (ij.1.val - ij.2.val) ≤ d
      have := ij.2.isLt
      have := ij.1.isLt
      omega⟩
    left_inv m := by
      ext i
      fin_cases i <;> simp
    right_inv ij := by
      rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have e : j + (i - j) = i := by simp only at hj; omega
      simp [e]
      exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
  }
  have dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
    let E := expEquiv d
    let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
    change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
    rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
      Fintype.card_congr E, Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
    simp only [Nat.add_sub_cancel]
    rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
    omega
  let samples (A : Finset (ℝ × ℝ)) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) := {
    toFun f p := valAt p.val f.val
    map_add' f g := by
      ext p
      change valAt p.val (f.val + g.val) = _
      exact map_add _ _ _
    map_smul' a f := by
      ext p
      change valAt p.val (a • f.val) = a • valAt p.val f.val
      exact map_smul _ _ _
  }
  have interpolation_sep {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A) (x : ↥A) :
      ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
    obtain ⟨L, _, cov⟩ := h.2 x.val x.property
    let F := ∏ i : Fin n, form (L i)
    have degree : F.totalDegree ≤ n := by
      refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
        (fun i _ => form_degree (L i)))
    have hx : valAt x.val F ≠ 0 := by
      unfold F
      rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro i _
      exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
    refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
    intro y
    change valAt y.val ((valAt x.val F)⁻¹ • F) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with e
    · subst y
      exact inv_mul_cancel₀ hx
    · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
      have z : valAt y.val F = 0 := by
        unfold F
        rw [map_prod]
        exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
      rw [z, mul_zero]
  have interpolation_onto {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A) :
      Function.Surjective (samples A n) := by
    choose q hq using interpolation_sep h
    intro g
    refine ⟨∑ x : ↥A, g x • q x, ?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
    simp
  have interpolation_inj {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A) :
      Function.Injective (samples A n) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
      (interpolation_onto h)
    rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
  have vanishing_zero {n : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A) (f : (MvPolynomial (Fin 2) ℝ))
      (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
    let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
    have z : g = 0 := by
      apply interpolation_inj h
      rw [map_zero]
      exact funext fun p => hv p.val p.property
    exact congrArg Subtype.val z
  have form_ne_zero {u : (ℝ × ℝ × ℝ)} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
    intro z
    have hv (p : (ℝ × ℝ)) : through u p := (form_through u p).mp (by rw [z, map_zero])
    have c := hv (0,0)
    have a := hv (1,0)
    have b := hv (0,1)
    simp [through] at a b c
    rcases hu with ha | hb
    · apply ha
      linarith
    · apply hb
      linarith
  let proper (u : (ℝ × ℝ × ℝ)) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
  let IsLine (A S : Finset (ℝ × ℝ)) : Prop := ∃ u : (ℝ × ℝ × ℝ), proper u ∧ S = lineSet A u
  have line_sub {A S : Finset (ℝ × ℝ)} (h : IsLine A S) : S ⊆ A := by
    obtain ⟨u, _, rfl⟩ := h
    exact filter_subset _ _
  have same_direction {u v : (ℝ × ℝ × ℝ)} {x y : (ℝ × ℝ)} (ne : x ≠ y)
      (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
      u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
    unfold through at *
    by_contra nd
    apply ne
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
        linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
        linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
  have through_of_shared {u v : (ℝ × ℝ × ℝ)} {x y z : (ℝ × ℝ)} (g : proper u) (ne : x ≠ y)
      (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
      (hz : through u z) : through v z := by
    have d := same_direction ne hx hy gx gy
    unfold through at *
    rcases g with a | b
    · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
        linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
    · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
        linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
  have line_overlap {A S T : Finset (ℝ × ℝ)} (h : IsLine A S) (g : IsLine A T)
      (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
    obtain ⟨u,hu,rfl⟩ := h
    obtain ⟨v,hv,rfl⟩ := g
    apply card_le_one.mpr
    intro x hx y hy
    by_contra dif
    simp only [lineSet, mem_inter, mem_filter] at hx hy
    apply ne
    ext z
    simp only [lineSet, mem_filter]
    exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
      through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
  let IsCover (A : Finset (ℝ × ℝ)) (x : (ℝ × ℝ)) (S : Finset (Finset (ℝ × ℝ))) : Prop :=
    S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x
  let I (R : Finset (ℝ × ℝ)) (d : ℕ) : Submodule ℝ (DSpace d) :=
    LinearMap.ker (samples R d)
  have mem_I {R : Finset (ℝ × ℝ)} {d : ℕ} {f : DSpace d} :
      f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
    unfold I
    rw [LinearMap.mem_ker]
    exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
  let RectFamily (A : Finset (ℝ × ℝ)) (D : Finset (Finset (ℝ × ℝ))) : Prop :=
    D.card = 5 ∧ (∀ l ∈ D, IsLine A l ∧ 5 ≤ l.card) ∧ (D.biUnion id).card = 30
  have fam_sub {A : Finset (ℝ × ℝ)} {D : Finset (Finset (ℝ × ℝ))}
      (d : RectFamily A D) : D.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨l,hl,hx⟩ := mem_biUnion.mp hx
    exact line_sub (d.2.1 l hl).1 hx
  have rect_product {A : Finset (ℝ × ℝ)} {F : Finset (Finset (ℝ × ℝ))}
      (lines : ∀ l ∈ F, IsLine A l) :
      ∃ f : (MvPolynomial (Fin 2) ℝ), f ≠ 0 ∧ f.totalDegree ≤ F.card ∧
          ∀ p ∈ A, valAt p f = 0 ↔ p ∈ F.biUnion id := by
    have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
    choose! u hu using ea
    refine ⟨∏ t ∈ F, form (u t),
      prod_ne_zero_iff.mpr (fun t ht => form_ne_zero (hu t (lines t ht)).1),?_,?_⟩
    · refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := F) (fun t _ => form_degree (u t)))
    intro p hp
    rw [map_prod,prod_eq_zero_iff,mem_biUnion]
    constructor
    · rintro ⟨t,ht,z⟩
      refine ⟨t,ht,?_⟩
      change p ∈ t
      rw [(hu t (lines t ht)).2]
      exact mem_filter.mpr ⟨hp,(form_through _ _).mp z⟩
    · rintro ⟨t,ht,z⟩
      change p ∈ t at z
      rw [(hu t (lines t ht)).2] at z
      exact ⟨t,ht,(form_through _ _).mpr (mem_filter.mp z).2⟩
  let rect_lin {Z : Finset (ℝ × ℝ)} (F G : (MvPolynomial (Fin 2) ℝ))
      (f : F.totalDegree ≤ 4) (g : G.totalDegree ≤ 5)
      (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
      (DSpace 2 × DSpace 1) →ₗ[ℝ] ↥(I Z 6) := {
    toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
      rw [mem_restrictTotalDegree]
      have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
      have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
      exact (totalDegree_add ..).trans (max_le
        ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
        ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
      apply mem_I.mpr
      intro x hx
      change valAt x (F*q.1.val+G*q.2.val) = 0
      rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
    map_add' p q := by
      apply Subtype.ext
      apply Subtype.ext
      change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
        (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
      ring
    map_smul' a p := by
      apply Subtype.ext
      apply Subtype.ext
      change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
      rw [mul_smul_comm,mul_smul_comm,smul_add]
  }
  let RectSep (Z : Finset (ℝ × ℝ)) (x : (ℝ × ℝ)) : Prop :=
    ∃ q : DSpace 6, valAt x q.val = 1 ∧ ∀ y ∈ Z, y ≠ x → valAt y q.val = 0
  have rect_rank {A Z : Finset (ℝ × ℝ)} (h : IsGC 7 A)
      {D E : Finset (Finset (ℝ × ℝ))} (d : RectFamily A D) (e : RectFamily A E)
      (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
      {l : Finset (ℝ × ℝ)} (ld : l ∈ D)
      (zd : Z ⊆ (D.erase l).biUnion id) (ze : Z ⊆ E.biUnion id)
      (all : ∀ x ∈ Z, RectSep Z x) : Z.card ≤ 19 := by
    obtain ⟨F,nf,df,ef⟩ := rect_product (A := A) (F := D.erase l)
      (fun t ht => (d.2.1 t (mem_erase.mp ht).2).1)
    obtain ⟨G,ng,dg,eg⟩ := rect_product (A := A) (F := E) (fun t ht => (e.2.1 t ht).1)
    rw [card_erase_of_mem ld,d.1] at df
    rw [e.1] at dg
    have fz (p) (hp : p ∈ Z) := (ef p ((fam_sub e) (ze hp))).mpr (zd hp)
    have gz (p) (hp : p ∈ Z) := (eg p ((fam_sub e) (ze hp))).mpr (ze hp)
    let M := rect_lin F G df dg fz gz
    have inj : Function.Injective M := by
      apply (injective_iff_map_eq_zero _).mpr
      intro q eq
      have z : F*q.1.val + G*q.2.val = 0 :=
        congrArg (fun z : ↥(I Z 6) => z.val.val) eq
      obtain ⟨T,nt,dt,et⟩ := rect_product (A := A) (F := D) (fun t ht => (d.2.1 t ht).1)
      rw [d.1] at dt
      have zq : T*q.1.val = 0 := by
        apply vanishing_zero h
        · exact (totalDegree_mul ..).trans (Nat.add_le_add dt
            ((mem_restrictTotalDegree _ _ _).mp q.1.property))
        intro p hp
        rw [map_mul]
        by_cases pd : p ∈ D.biUnion id
        · rw [(et p hp).mpr pd,zero_mul]
        have pe : p ∈ E.biUnion id := by
          by_contra pn
          exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hp,pd⟩) (mem_sdiff.mpr ⟨hp,pn⟩)
        have nz : valAt p F ≠ 0 := by
          intro pf
          obtain ⟨t,ht,pt⟩ := mem_biUnion.mp ((ef p hp).mp pf)
          exact pd (mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,pt⟩)
        have zz := congrArg (valAt p) z
        rw [map_add,map_mul,map_mul,(eg p hp).mpr pe,zero_mul,add_zero,map_zero] at zz
        rw [(mul_eq_zero.mp zz).resolve_left nz,mul_zero]
      have a := (mul_eq_zero.mp zq).resolve_left nt
      rw [a,mul_zero,zero_add] at z
      exact Prod.ext (Subtype.ext a) (Subtype.ext ((mul_eq_zero.mp z).resolve_left ng))
    have big := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod,dim_space,dim_space] at big
    have sur : Function.Surjective (samples Z 6) := by
      have sep : ∀ x : ↥Z, ∃ q : DSpace 6, ∀ y : ↥Z,
          samples Z 6 q y = if y = x then 1 else 0 := by
        intro x
        obtain ⟨q,val,zero⟩ := all x.val x.property
        refine ⟨q,?_⟩
        intro y
        split_ifs with eq
        · subst y;exact val
        · exact zero y.val y.property (fun e => eq (Subtype.ext e))
      choose q hq using sep
      intro f
      refine ⟨∑ x : ↥Z, f x • q x, ?_⟩
      rw [map_sum]
      ext y
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
      simp
    have r := LinearMap.finrank_range_add_finrank_ker (samples Z 6)
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
    unfold I at big
    omega
  have rect_cell {A : Finset (ℝ × ℝ)} {D E R C : Finset (Finset (ℝ × ℝ))}
      (d : RectFamily A D) (e : RectFamily A E) (se : Disjoint D E)
      (rd : R ⊆ D) (ce : C ⊆ E)
      (size : R.card*C.card ≤ (R.biUnion id ∩ C.biUnion id).card)
      {r t : Finset (ℝ × ℝ)} (hr : r ∈ R) (ht : t ∈ C) :
      ∃ p ∈ r ∩ t, (∀ u ∈ R, p ∈ u → u = r) ∧ (∀ v ∈ C, p ∈ v → v = t) := by
    by_contra empty
    let V := (R ×ˢ C).erase (r,t)
    let funs := fun z : Finset (ℝ × ℝ) × Finset (ℝ × ℝ) => z.1 ∩ z.2
    have sub : R.biUnion id ∩ C.biUnion id ⊆ V.biUnion funs := by
      intro p hp
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (mem_inter.mp hp).1
      obtain ⟨b,hb,pb⟩ := mem_biUnion.mp (mem_inter.mp hp).2
      by_cases eq : (a,b) = (r,t)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        by_cases h : ∀ u ∈ R, p ∈ u → u = a
        · have g : ¬ ∀ v ∈ C, p ∈ v → v = b :=
            fun v => empty ⟨p,mem_inter.mpr ⟨pa,pb⟩,h,v⟩
          push Not at g
          obtain ⟨v,hv,pv,ne⟩ := g
          exact mem_biUnion.mpr ⟨(a,v),mem_erase.mpr ⟨fun z => ne (Prod.mk.inj z).2,
            mem_product.mpr ⟨ha,hv⟩⟩,mem_inter.mpr ⟨pa,pv⟩⟩
        push Not at h
        obtain ⟨u,hu,pu,ne⟩ := h
        exact mem_biUnion.mpr ⟨(u,b),mem_erase.mpr ⟨fun z => ne (Prod.mk.inj z).1,
          mem_product.mpr ⟨hu,hb⟩⟩,mem_inter.mpr ⟨pu,pb⟩⟩
      exact mem_biUnion.mpr ⟨(a,b),mem_erase.mpr ⟨eq,mem_product.mpr ⟨ha,hb⟩⟩,
        mem_inter.mpr ⟨pa,pb⟩⟩
    have upper (p) (hp : p ∈ V) : (funs p).card ≤ 1 := by
      obtain ⟨a,b⟩ := mem_product.mp (mem_erase.mp hp).2
      exact line_overlap (d.2.1 _ (rd a)).1 (e.2.1 _ (ce b)).1
        (fun eq => disjoint_left.mp se (rd a) (eq.symm ▸ ce b))
    have b := ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
      (sum_le_sum (s := V) upper)
    rw [sum_const,smul_eq_mul,mul_one] at b
    unfold V at b
    have pos := card_pos.mpr (show (R ×ˢ C).Nonempty from ⟨(r,t),mem_product.mpr ⟨hr,ht⟩⟩)
    rw [card_product] at pos
    rw [card_erase_of_mem (mem_product.mpr ⟨hr,ht⟩),card_product] at b
    omega

  have rect_transfer {A Z : Finset (ℝ × ℝ)} {D E R C : Finset (Finset (ℝ × ℝ))}
      (d : RectFamily A D) (e : RectFamily A E)
      (se : Disjoint D E) (rd : R ⊆ D) (ce : C ⊆ E)
      (size : R.card*C.card ≤ (R.biUnion id ∩ C.biUnion id).card)
      (count : R.card+C.card = 9) (zr : Z ⊆ R.biUnion id) (zc : Z ⊆ C.biUnion id)
      {x y : (ℝ × ℝ)} (hx : x ∈ Z) (hy : y ∈ Z) (sx : RectSep Z x)
      {r : Finset (ℝ × ℝ)} (hr : r ∈ R) (xr : x ∈ r) (yr : y ∈ r) : RectSep Z y := by
    by_cases xy : x = y
    · exact xy ▸ sx
    obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (zc hx)
    obtain ⟨c,hc,yc⟩ := mem_biUnion.mp (zc hy)
    change x ∈ b at xb
    change y ∈ c at yc
    have uniq (t) (ht : t ∈ C) : (r ∩ t).card ≤ 1 :=
      line_overlap (d.2.1 r (rd hr)).1 (e.2.1 t (ce ht)).1
        (fun eq => disjoint_left.mp se (rd hr) (eq.symm ▸ ce ht))
    have bc : c ≠ b := by
      intro eq
      subst c
      exact xy (card_le_one.mp (uniq b hb) x (mem_inter.mpr ⟨xr,xb⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    let T := R.erase r ∪ (C.erase b).erase c
    have bound : T.card ≤ 6 := by
      refine (card_union_le _ _).trans ?_
      rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
        card_erase_of_mem hb]
      have h1 := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
      have h2 := card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mem_erase.mpr ⟨bc,hc⟩⟩)
      rw [card_erase_of_mem hb] at h2
      omega
    have lines (t) (ht : t ∈ T) : IsLine A t := by
      rcases mem_union.mp ht with a | a
      · exact (d.2.1 t (rd (mem_erase.mp a).2)).1
      · exact (e.2.1 t (ce (mem_erase.mp (mem_erase.mp a).2).2)).1
    obtain ⟨q,_,dq,eq⟩ := rect_product lines
    have az : Z ⊆ A := by
      intro p hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
      exact line_sub (d.2.1 t (rd ht)).1 pt
    obtain ⟨w,hw,ur,uc⟩ := rect_cell d e se rd ce size hr hc
    have eqw : w = y := card_le_one.mp (uniq c hc) w hw y (mem_inter.mpr ⟨yr,yc⟩)
    subst w
    have nz : valAt y q ≠ 0 := by
      intro yy
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ((eq y (az hy)).mp yy)
      rcases mem_union.mp ht with a | a
      · obtain ⟨ne,rt⟩ := mem_erase.mp a
        exact ne (ur t rt yt)
      · obtain ⟨ne,ct⟩ := mem_erase.mp a
        exact ne (uc t (mem_erase.mp ct).2 yt)
    have zeros (p) (hp : p ∈ Z) (px : p ≠ x) (py : p ≠ y) : valAt p q = 0 := by
      apply (eq p (az hp)).mpr
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
      by_cases ne : t ≠ r
      · exact mem_biUnion.mpr ⟨t,mem_union_left _ (mem_erase.mpr ⟨ne,ht⟩),pt⟩
      have eqtr : t = r := not_not.mp ne
      subst t
      obtain ⟨v,hv,pv⟩ := mem_biUnion.mp (zc hp)
      have nb : v ≠ b := by
        intro right
        subst v
        exact px (card_le_one.mp (uniq b hb) p (mem_inter.mpr ⟨pt,pv⟩)
          x (mem_inter.mpr ⟨xr,xb⟩))
      have nc : v ≠ c := by
        intro right
        subst v
        exact py (card_le_one.mp (uniq c hc) p (mem_inter.mpr ⟨pt,pv⟩)
          y (mem_inter.mpr ⟨yr,yc⟩))
      exact mem_biUnion.mpr ⟨v,mem_union_right _ (mem_erase.mpr ⟨nc,mem_erase.mpr ⟨nb,hv⟩⟩),pv⟩
    obtain ⟨p,px,others⟩ := sx
    let z : DSpace 6 := ⟨q,(mem_restrictTotalDegree _ _ _).mpr (dq.trans bound)⟩
    refine ⟨(valAt y q)⁻¹ • (z - valAt x q • p),?_,?_⟩
    · change valAt y ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 1
      rw [map_smul,map_sub,map_smul,others y hy (Ne.symm xy),smul_zero,sub_zero,
        smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht ne
      change valAt t ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 0
      rw [map_smul,map_sub,map_smul]
      by_cases tx : t = x
      · subst t; simp [px]
      rw [zeros _ ht tx ne,others _ ht tx,smul_zero,sub_zero,smul_zero]

  have blank_no_use {A : Finset (ℝ × ℝ)} (h : IsGC 7 A)
      {D E : Finset (Finset (ℝ × ℝ))} (d : RectFamily A D) (e : RectFamily A E)
      (se : Disjoint D E) (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
      {l : Finset (ℝ × ℝ)} (ld : l ∈ D)
      (small : (l ∩ E.biUnion id).card ≤ 4)
      {x : (ℝ × ℝ)} (xd : x ∈ D.biUnion id) (xe : x ∈ E.biUnion id)
      {S : Finset (Finset (ℝ × ℝ))} (cov : IsCover A x S) : l ∉ S := by
    intro use
    have grid : 24 ≤ (D.biUnion id ∩ E.biUnion id).card := by
      have u := card_le_card (union_subset (fam_sub d) (fam_sub e))
      have v := card_union_add_card_inter (D.biUnion id) (E.biUnion id)
      rw [d.2.2,e.2.2] at v
      rw [h.1] at u
      omega
    let R := D.erase l
    let Z := R.biUnion id ∩ E.biUnion id
    have n : R.card = 4 := by unfold R;rw [card_erase_of_mem ld,d.1]
    have rd : R ⊆ D := erase_subset ..
    have cnt : R.card + E.card = 9 := by rw [n,e.1]
    have union : D.biUnion id = l ∪ R.biUnion id := by
      conv_lhs => rw [← insert_erase ld]
      rw [biUnion_insert]
      rfl
    have grid' : 24 ≤ (l ∩ E.biUnion id ∪ Z).card := by
      rw [union,union_inter_distrib_right] at grid
      exact grid
    have maxZ : Z.card ≤ 20 := by
      have b : Z ⊆ (R ×ˢ E).biUnion (fun p => p.1 ∩ p.2) := by
        intro y hy
        obtain ⟨r,hr,yr⟩ := mem_biUnion.mp (mem_inter.mp hy).1
        obtain ⟨t,ht,yt⟩ := mem_biUnion.mp (mem_inter.mp hy).2
        exact mem_biUnion.mpr ⟨(r,t),mem_product.mpr ⟨hr,ht⟩,mem_inter.mpr ⟨yr,yt⟩⟩
      refine (card_le_card b).trans (card_biUnion_le.trans ?_)
      have lt : ∀ p ∈ R ×ˢ E, (p.1 ∩ p.2).card ≤ 1 := by
        intro p hp
        obtain ⟨a,b⟩ := mem_product.mp hp
        exact line_overlap (d.2.1 _ (rd a)).1 (e.2.1 _ b).1
          (fun eq => disjoint_left.mp se (rd a) (eq.symm ▸ b))
      exact (sum_le_sum lt).trans (by rw [sum_const,smul_eq_mul,mul_one,card_product,n,e.1])
    have u := card_union_add_card_inter (l ∩ E.biUnion id) Z
    have size : R.card*E.card ≤ Z.card := by rw [n,e.1]; omega
    have dis : Disjoint (l ∩ E.biUnion id) Z :=
      disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have xl : x ∉ l := by
      intro px
      have b : x ∈ S.biUnion id := mem_biUnion.mpr ⟨l,use,px⟩
      rw [cov.2.2] at b
      exact notMem_erase _ _ b
    rw [union] at xd
    have xr : x ∈ R.biUnion id := (mem_union.mp xd).resolve_left xl
    have xz : x ∈ Z := mem_inter.mpr ⟨xr,xe⟩
    have sx : RectSep Z x := by
      obtain ⟨q,_,dq,eq⟩ := rect_product (F := S.erase l)
        (fun t ht => cov.2.1 t (mem_of_mem_erase ht))
      rw [card_erase_of_mem use,cov.1] at dq
      have nz : valAt x q ≠ 0 := by
        intro a
        obtain ⟨t,ht,xt⟩ := mem_biUnion.mp ((eq x ((fam_sub e) xe)).mp a)
        have inS : x ∈ S.biUnion id := mem_biUnion.mpr ⟨t,mem_of_mem_erase ht,xt⟩
        rw [cov.2.2] at inS
        exact notMem_erase _ _ inS
      refine ⟨⟨(valAt x q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
      · change valAt x ((valAt x q)⁻¹ • q) = 1
        rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
      · intro t ht neq
        have avoid : t ∉ l := fun tl => disjoint_left.mp dis
          (mem_inter.mpr ⟨tl,(mem_inter.mp ht).2⟩) ht
        have ta := (fam_sub e) (mem_inter.mp ht).2
        have z : valAt t q = 0 := by
          apply (eq t ta).mpr
          obtain ⟨r,hr,tr⟩ := mem_biUnion.mp
            (show t ∈ S.biUnion id by rw [cov.2.2]; exact mem_erase.mpr ⟨neq,ta⟩)
          exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨fun e => avoid (e ▸ tr),hr⟩,tr⟩
        change valAt t ((valAt x q)⁻¹ • q) = 0
        rw [map_smul,z,smul_zero]
    have zr : Z ⊆ R.biUnion id := inter_subset_left
    have ze : Z ⊆ E.biUnion id := inter_subset_right
    have all : ∀ y ∈ Z, RectSep Z y := by
      intro y hy
      obtain ⟨r,hr,rx⟩ := mem_biUnion.mp xr
      obtain ⟨t,ht,ty⟩ := mem_biUnion.mp (ze hy)
      obtain ⟨p,hp,_,_⟩ := rect_cell d e se rd Subset.rfl size hr ht
      obtain ⟨pr,pt⟩ := mem_inter.mp hp
      have pz : p ∈ Z := mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨r,hr,pr⟩,mem_biUnion.mpr ⟨t,ht,pt⟩⟩
      have sp := rect_transfer d e se rd Subset.rfl size cnt zr ze xz pz sx hr rx pr
      exact rect_transfer e d se.symm Subset.rfl rd
        (by rw [mul_comm,inter_comm]; exact size) (by rw [add_comm];exact cnt)
        ze zr pz hy sp ht pt ty
    have bound := rect_rank h d e apart ld zr ze all
    rw [n,e.1] at size
    omega
  have form_deg {u : (ℝ × ℝ × ℝ)} (hu : proper u) : (form u).totalDegree = 1 := by
    have d := form_degree u
    by_contra no
    have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    have eq (p : (ℝ × ℝ)) : valAt p (form u) = valAt (0,0) (form u) := by
      rw [e]
      simp [valAt]
    have a := eq (1,0)
    have b := eq (0,1)
    simp [form,valAt] at a b
    exact hu.elim (fun ha => ha a) (fun hb => hb b)
  have deg_prime {f : (MvPolynomial (Fin 2) ℝ)} (deg : f.totalDegree = 1) : Prime f := by
    refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
    have hf : f = 0 := by ext i; simpa [z] using ha i
    simp [hf] at deg
  have form_prime {u : (ℝ × ℝ × ℝ)} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
  let Eqs (A : Finset (ℝ × ℝ)) (u : Finset (ℝ × ℝ) → (ℝ × ℝ × ℝ)) : Prop :=
    ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
  have eqs_exist (A : Finset (ℝ × ℝ)) : ∃ u, Eqs A u := by
    have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
    choose! u hu using ea
    exact ⟨u,hu⟩
  let lp (u : Finset (ℝ × ℝ) → (ℝ × ℝ × ℝ)) (T : Finset (Finset (ℝ × ℝ))) : (MvPolynomial (Fin 2) ℝ) := ∏ t ∈ T, form (u t)
  have eq_mem {A : Finset (ℝ × ℝ)} {u : Finset (ℝ × ℝ) → (ℝ × ℝ × ℝ)} (hu : Eqs A u) {t : Finset (ℝ × ℝ)} (ht : IsLine A t) {p : (ℝ × ℝ)} (hp : p ∈ A) :
      valAt p (form (u t)) = 0 ↔ p ∈ t := by
    rw [form_through]
    conv_rhs => rw [(hu t ht).2]
    simp [lineSet,hp]
  have eq_zero {A : Finset (ℝ × ℝ)} {u : Finset (ℝ × ℝ) → (ℝ × ℝ × ℝ)} {T : Finset (Finset (ℝ × ℝ))} (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {p : (ℝ × ℝ)} (hp : p ∈ A) :
      valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
    rw [map_prod,prod_eq_zero_iff,mem_biUnion]
    exact exists_congr fun t => and_congr_right fun ht => eq_mem hu (lines t ht) hp
  have eq_same {A : Finset (ℝ × ℝ)} {u : Finset (ℝ × ℝ) → (ℝ × ℝ × ℝ)} {L M : Finset (ℝ × ℝ)} (hu : Eqs A u) (hl : IsLine A L) (hm : IsLine A M)
      (d : form (u L) ∣ form (u M)) : L = M := by
    have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
    ext p
    constructor
    · intro hp
      have pa := line_sub hl hp
      exact (eq_mem hu hm pa).mp (by
        obtain ⟨w,hw⟩ := d
        rw [hw,map_mul,(eq_mem hu hl pa).mpr hp,zero_mul])
    · intro hp
      have pa := line_sub hm hp
      exact (eq_mem hu hl pa).mp (by
        obtain ⟨w,hw⟩ := e
        rw [hw,map_mul,(eq_mem hu hm pa).mpr hp,zero_mul])
  have eq_dvd {A : Finset (ℝ × ℝ)} {u : Finset (ℝ × ℝ) → (ℝ × ℝ × ℝ)} {T : Finset (Finset (ℝ × ℝ))} {L : Finset (ℝ × ℝ)} (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) (hl : IsLine A L)
      (d : form (u L) ∣ lp u T) : L ∈ T := by
    obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
    exact eq_same hu hl (lines t ht) e ▸ ht
  let grid_lin {Z : Finset (ℝ × ℝ)} (F G : (MvPolynomial (Fin 2) ℝ))
      (f : F.totalDegree ≤ 4) (g : G.totalDegree ≤ 6)
      (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
      (DSpace 3 × DSpace 1) →ₗ[ℝ] ↥(I Z 7) := {
    toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
      rw [mem_restrictTotalDegree]
      have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
      have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
      exact (totalDegree_add ..).trans (max_le
        ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
        ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
      apply mem_I.mpr
      intro x hx
      change valAt x (F*q.1.val+G*q.2.val) = 0
      rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
    map_add' p q := by
      apply Subtype.ext
      apply Subtype.ext
      change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
        (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
      ring
    map_smul' a p := by
      apply Subtype.ext
      apply Subtype.ext
      change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
      rw [mul_smul_comm,mul_smul_comm,smul_add]

  }
  /- The common nodes of four and six distinct lines cannot fill a whole
  rectangle. The evaluation kernel would contain independent summands of
  dimensions ten and three. -/
  have grid_bound {A : Finset (ℝ × ℝ)} (h : IsGC 7 A)
      {D E : Finset (Finset (ℝ × ℝ))} (d : D.card = 4) (e : E.card = 6)
      (dl : ∀ l ∈ D, IsLine A l) (el : ∀ l ∈ E, IsLine A l)
      (se : Disjoint D E) : (D.biUnion id ∩ E.biUnion id).card ≤ 23 := by
    let Z := D.biUnion id ∩ E.biUnion id
    have za : Z ⊆ A := by
      intro x hx
      obtain ⟨l,hl,xl⟩ := mem_biUnion.mp (mem_inter.mp hx).1
      exact line_sub (dl l hl) xl
    obtain ⟨u,hu⟩ := eqs_exist A
    let F := lp u D
    let G := lp u E
    have nf : F ≠ 0 := prod_ne_zero_iff.mpr fun l hl => form_ne_zero (hu l (dl l hl)).1
    have df : F.totalDegree ≤ 4 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      exact (sum_le_sum (s := D) (fun t _ => form_degree (u t))).trans (by simp [d])
    have dg : G.totalDegree ≤ 6 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      exact (sum_le_sum (s := E) (fun t _ => form_degree (u t))).trans (by simp [e])
    have fz (p) (hp : p ∈ Z) := (eq_zero hu dl (za hp)).mpr (mem_inter.mp hp).1
    have gz (p) (hp : p ∈ Z) := (eq_zero hu el (za hp)).mpr (mem_inter.mp hp).2
    let M := grid_lin F G df dg fz gz
    have inj : Function.Injective M := by
      apply (injective_iff_map_eq_zero _).mpr
      intro q eq
      have z : F*q.1.val + G*q.2.val = 0 :=
        congrArg (fun z : ↥(I Z 7) => z.val.val) eq
      have dv (l) (hl : l ∈ D) : form (u l) ∣ q.2.val := by
        have m : form (u l) ∣ F := dvd_prod_of_mem _ hl
        have n : form (u l) ∣ G*q.2.val := by
          rw [eq_neg_of_add_eq_zero_right z]
          exact dvd_neg.mpr (dvd_mul_of_dvd_left m _)
        exact ((form_prime (hu l (dl l hl)).1).dvd_mul.mp n).resolve_left
          (fun g => disjoint_left.mp se hl (eq_dvd hu el (dl l hl) g))
      have a : q.2.val = 0 := by
        by_contra nz
        obtain ⟨l,hl,m,hm,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
        obtain ⟨w,hw⟩ := dv l hl
        have p := (hu l (dl l hl)).1
        have r := (hu m (dl m hm)).1
        have nw : w ≠ 0 := fun n => nz (by rw [hw,n,mul_zero])
        have mg := dv m hm
        rw [hw] at mg
        obtain ⟨t,ht⟩ := ((form_prime r).dvd_mul.mp mg).resolve_left
          (fun ml => ne (eq_same hu (dl m hm) (dl l hl) ml).symm)
        have nt : t ≠ 0 := fun n => nw (by rw [ht,n,mul_zero])
        have bd := (mem_restrictTotalDegree _ _ _).mp q.2.property
        rw [hw,totalDegree_mul_of_isDomain (form_ne_zero p) nw,form_deg p,ht,
          totalDegree_mul_of_isDomain (form_ne_zero r) nt,form_deg r] at bd
        omega
      rw [a,mul_zero,add_zero] at z
      exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nf)) (Subtype.ext a)
    have big := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod,dim_space,dim_space] at big
    have sur : Function.Surjective (samples Z 7) := by
      intro g
      obtain ⟨q,hq⟩ := interpolation_onto h (fun p => if hp : p.val ∈ Z then g ⟨p.val,hp⟩ else 0)
      refine ⟨q,?_⟩
      ext p
      have m := congrFun hq ⟨p.val,za p.property⟩
      simpa only [samples,LinearMap.coe_mk,AddHom.coe_mk,dif_pos p.property] using m
    have r := LinearMap.finrank_range_add_finrank_ker (samples Z 7)
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
    unfold I at big
    change Z.card ≤ 23
    omega
  have six_of_single {A : Finset (ℝ × ℝ)} (h : IsGC 7 A)
      {D : Finset (Finset (ℝ × ℝ))} (d : RectFamily A D)
      {x : (ℝ × ℝ)} (xd : x ∈ D.biUnion id)
      {S : Finset (Finset (ℝ × ℝ))} (cov : IsCover A x S)
      {l : Finset (ℝ × ℝ)} (ld : l ∈ D) (ls : l ∈ S) (one : (S ∩ D).card = 1) :
      6 ≤ l.card := by
    have dis : Disjoint (D.erase l) (S.erase l) := by
      apply disjoint_left.mpr
      intro t ht hs
      exact (mem_erase.mp ht).1 (card_le_one.mp one.le t
        (mem_inter.mpr ⟨mem_of_mem_erase hs,mem_of_mem_erase ht⟩) l (mem_inter.mpr ⟨ls,ld⟩))
    have b := grid_bound h (D := D.erase l) (E := S.erase l)
      (by rw [card_erase_of_mem ld,d.1]) (by rw [card_erase_of_mem ls,cov.1])
      (fun t ht => (d.2.1 t (mem_of_mem_erase ht)).1)
      (fun t ht => cov.2.1 t (mem_of_mem_erase ht)) dis
    have sub : (D.biUnion id).erase x ⊆ l ∪ ((D.erase l).biUnion id ∩ (S.erase l).biUnion id) := by
      intro y hy
      obtain ⟨ne,yd⟩ := mem_erase.mp hy
      by_cases yl : y ∈ l
      · exact mem_union_left _ yl
      refine mem_union_right _ (mem_inter.mpr ⟨?_,?_⟩)
      · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp yd
        exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yl (e ▸ yt),ht⟩,yt⟩
      · obtain ⟨t,ht,yt⟩ := mem_biUnion.mp
          (show y ∈ S.biUnion id by rw [cov.2.2]; exact mem_erase.mpr ⟨ne,(fam_sub d) yd⟩)
        exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨fun e => yl (e ▸ yt),ht⟩,yt⟩
    have low := (card_le_card sub).trans (card_union_le ..)
    rw [card_erase_of_mem xd,d.2.2] at low
    omega

  have used_long {A : Finset (ℝ × ℝ)} (h : IsGC 7 A)
      {D : Finset (Finset (ℝ × ℝ))} (d : RectFamily A D)
      {x : (ℝ × ℝ)} (xd : x ∈ D.biUnion id)
      {S : Finset (Finset (ℝ × ℝ))} (cov : IsCover A x S)
      (cap : ∀ t, IsLine A t → t.card ≤ 7)
      (few : (S ∩ D).card ≤ 2)
      (two : (S ∩ D).card = 2 → ((S ∩ D).biUnion id).card = 14)
      {l : Finset (ℝ × ℝ)} (ld : l ∈ D) (ls : l ∈ S) :
      6 ≤ l.card := by
    have hl : l ∈ S ∩ D := mem_inter.mpr ⟨ls,ld⟩
    have pos := card_pos.mpr (show (S ∩ D).Nonempty from ⟨l,hl⟩)
    by_cases one : (S ∩ D).card = 1
    · exact six_of_single h d xd cov ld ls one
    have c : (S ∩ D).card = 2 := by omega
    have b : (∑ t ∈ (S ∩ D).erase l, t.card) ≤ 7 := by
      apply le_trans (b := ∑ _t ∈ (S ∩ D).erase l, 7)
      · exact sum_le_sum fun t ht => cap _ (cov.2.1 t (mem_inter.mp (mem_of_mem_erase ht)).1)
      rw [sum_const,card_erase_of_mem hl,c,smul_eq_mul]
    have t := add_sum_erase (S ∩ D) (fun m => m.card) hl
    have v : 14 ≤ ∑ t ∈ S ∩ D, t.card := by
      rw [← two c]
      exact card_biUnion_le (t := id)
    omega

  have used_cross {A : Finset (ℝ × ℝ)} (h : IsGC 7 A)
      {D E : Finset (Finset (ℝ × ℝ))} (d : RectFamily A D) (e : RectFamily A E)
      (se : Disjoint D E) (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
      {l : Finset (ℝ × ℝ)} (ld : l ∈ D)
      {x : (ℝ × ℝ)} (xd : x ∈ D.biUnion id) (xe : x ∈ E.biUnion id)
      {S : Finset (Finset (ℝ × ℝ))} (cov : IsCover A x S) (use : l ∈ S) :
      (l ∩ E.biUnion id).card = 5 := by
    have small : (l ∩ E.biUnion id).card ≤ 5 := by
      have sub : l ∩ E.biUnion id ⊆ E.biUnion fun t => l ∩ t := by
        intro y hy
        obtain ⟨yl,yE⟩ := mem_inter.mp hy
        obtain ⟨t,ht,yt⟩ := mem_biUnion.mp yE
        exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨yl,yt⟩⟩
      apply (card_le_card sub).trans
      apply card_biUnion_le.trans
      apply le_trans (b := ∑ _t ∈ E, 1)
      · exact sum_le_sum fun t ht => line_overlap (d.2.1 l ld).1 (e.2.1 t ht).1
          (fun z => disjoint_left.mp se ld (z.symm ▸ ht))
      simp [e.1]
    exact le_antisymm small (by
      by_contra! too
      exact blank_no_use h d e se apart ld (by omega) xd xe cov use)
  have core_size {A : Finset (ℝ × ℝ)} {G : Finset (Finset (Finset (ℝ × ℝ)))}
      (g : G.card = 3) (all : ∀ D ∈ G, RectFamily A D)
      (off : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
      {D : Finset (Finset (ℝ × ℝ))} (d : D ∈ G) {l : Finset (ℝ × ℝ)} (ld : l ∈ D)
      (hits : ∀ Q ∈ G, Q ≠ D → (l ∩ Q.biUnion id).card = 5) :
      (l ∩ (A \ G.biUnion (fun Q => A \ Q.biUnion id))).card + l.card = 10 := by
    let F := fun Q : Finset (Finset (ℝ × ℝ)) => l ∩ (A \ Q.biUnion id)
    have la := line_sub ((all _ d).2.1 l ld).1
    have parts : l \ G.biUnion (fun Q => A \ Q.biUnion id) =
        l ∩ (A \ G.biUnion (fun Q => A \ Q.biUnion id)) := by
      ext p
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,la h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    have parts' : l ∩ G.biUnion (fun Q => A \ Q.biUnion id) = (G.erase D).biUnion F := by
      ext p
      constructor
      · intro hp
        obtain ⟨pl,v⟩ := mem_inter.mp hp
        obtain ⟨Q,hQ,hp⟩ := mem_biUnion.mp v
        have ne : Q ≠ D := by
          rintro rfl
          exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨l,ld,pl⟩)
        exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨ne,hQ⟩,mem_inter.mpr ⟨pl,hp⟩⟩
      intro hp
      obtain ⟨Q,hQ,hp⟩ := mem_biUnion.mp hp
      exact mem_inter.mpr ⟨(mem_inter.mp hp).1,mem_biUnion.mpr
        ⟨Q,mem_of_mem_erase hQ,(mem_inter.mp hp).2⟩⟩
    have dis : ((G.erase D) : Set (Finset (Finset (ℝ × ℝ)))).PairwiseDisjoint F := by
      intro Q hQ R hR ne
      exact (off Q (mem_of_mem_erase hQ) R (mem_of_mem_erase hR) ne).mono
        inter_subset_right inter_subset_right
    have each : ∀ Q ∈ G.erase D, (F Q).card + 5 = l.card := by
      intro Q hQ
      have e : F Q = l \ Q.biUnion id := by
        ext p
        simp only [F,mem_sdiff,mem_inter]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,la h.1,h.2⟩⟩
      rw [e,← hits Q (mem_of_mem_erase hQ) (mem_erase.mp hQ).1]
      exact card_sdiff_add_card_inter ..
    have eq := sum_congr (show G.erase D = G.erase D from rfl) each
    rw [sum_add_distrib,sum_const,sum_const,card_erase_of_mem d,g,smul_eq_mul,smul_eq_mul] at eq
    have part := card_sdiff_add_card_inter l (G.biUnion fun Q => A \ Q.biUnion id)
    rw [parts,parts',card_biUnion dis] at part
    omega
  let pair_lin {Z : Finset (ℝ × ℝ)} (F G : (MvPolynomial (Fin 2) ℝ))
      (f : F.totalDegree ≤ 3) (g : G.totalDegree ≤ 5)
      (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
      (DSpace 2 × DSpace 0) →ₗ[ℝ] ↥(I Z 5) := {
    toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
      rw [mem_restrictTotalDegree]
      have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
      have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
      exact (totalDegree_add ..).trans (max_le
        ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
        ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
      apply mem_I.mpr
      intro x hx
      change valAt x (F*q.1.val+G*q.2.val) = 0
      rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
    map_add' p q := by
      apply Subtype.ext
      apply Subtype.ext
      change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
        (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
      ring
    map_smul' a p := by
      apply Subtype.ext
      apply Subtype.ext
      change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
      rw [mul_smul_comm,mul_smul_comm,smul_add]
  }
  let PairSep (Z : Finset (ℝ × ℝ)) (x : (ℝ × ℝ)) : Prop :=
    ∃ q : DSpace 5, valAt x q.val = 1 ∧ ∀ y ∈ Z, y ≠ x → valAt y q.val = 0

  have pair_rank {A Z : Finset (ℝ × ℝ)}
      {R C : Finset (Finset (ℝ × ℝ))} (r : R.card = 3) (c : C.card = 5)
      (d : ∀ t ∈ R, IsLine A t) (e : ∀ t ∈ C, IsLine A t)
      {x : (ℝ × ℝ)} (xa : x ∈ A) (xr : x ∈ R.biUnion id) (xc : x ∉ C.biUnion id)
      (za : Z ⊆ A) (zd : Z ⊆ R.biUnion id) (ze : Z ⊆ C.biUnion id)
      (all : ∀ x ∈ Z, PairSep Z x) : Z.card ≤ 14 := by
    obtain ⟨F,nf,df,ef⟩ := rect_product d
    obtain ⟨G,_,dg,eg⟩ := rect_product e
    rw [r] at df
    rw [c] at dg
    have fz (p) (hp : p ∈ Z) := (ef p (za hp)).mpr (zd hp)
    have gz (p) (hp : p ∈ Z) := (eg p (za hp)).mpr (ze hp)
    let M := pair_lin F G df dg fz gz
    have inj : Function.Injective M := by
      apply (injective_iff_map_eq_zero _).mpr
      intro q eq
      have z : F*q.1.val + G*q.2.val = 0 :=
        congrArg (fun z : ↥(I Z 5) => z.val.val) eq
      have nx : valAt x G ≠ 0 := mt (eg x xa).mp xc
      have zz := congrArg (valAt x) z
      rw [map_add,map_mul,map_mul,(ef x xa).mpr xr,zero_mul,zero_add,map_zero] at zz
      have van := (mul_eq_zero.mp zz).resolve_left nx
      have b := (mem_restrictTotalDegree _ _ _).mp q.2.property
      have cst := (totalDegree_eq_zero_iff_eq_C (p := q.2.val)).mp (by omega)
      have a : q.2.val = 0 := by
        rw [cst] at van ⊢
        simp only [valAt,aeval_C] at van
        change coeff 0 q.2.val = 0 at van
        rw [van,map_zero]
      rw [a,mul_zero,add_zero] at z
      exact Prod.ext (Subtype.ext ((mul_eq_zero.mp z).resolve_left nf)) (Subtype.ext a)
    have big := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod,dim_space,dim_space] at big
    have sur : Function.Surjective (samples Z 5) := by
      have sep : ∀ x : ↥Z, ∃ q : DSpace 5, ∀ y : ↥Z,
          samples Z 5 q y = if y = x then 1 else 0 := by
        intro x
        obtain ⟨q,val,zero⟩ := all x.val x.property
        refine ⟨q,?_⟩
        intro y
        split_ifs with eq
        · subst y;exact val
        · exact zero y.val y.property (fun e => eq (Subtype.ext e))
      choose q hq using sep
      intro f
      refine ⟨∑ x : ↥Z, f x • q x, ?_⟩
      rw [map_sum]
      ext y
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
      simp
    have r := LinearMap.finrank_range_add_finrank_ker (samples Z 5)
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
    unfold I at big
    omega
  have pair_cell {A : Finset (ℝ × ℝ)} {D E R C : Finset (Finset (ℝ × ℝ))}
      (d : ∀ t ∈ D, IsLine A t) (e : ∀ t ∈ E, IsLine A t) (se : Disjoint D E)
      (rd : R ⊆ D) (ce : C ⊆ E)
      (size : R.card*C.card ≤ (R.biUnion id ∩ C.biUnion id).card)
      {r t : Finset (ℝ × ℝ)} (hr : r ∈ R) (ht : t ∈ C) :
      ∃ p ∈ r ∩ t, (∀ u ∈ R, p ∈ u → u = r) ∧ (∀ v ∈ C, p ∈ v → v = t) := by
    by_contra empty
    let V := (R ×ˢ C).erase (r,t)
    let funs := fun z : Finset (ℝ × ℝ) × Finset (ℝ × ℝ) => z.1 ∩ z.2
    have sub : R.biUnion id ∩ C.biUnion id ⊆ V.biUnion funs := by
      intro p hp
      obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (mem_inter.mp hp).1
      obtain ⟨b,hb,pb⟩ := mem_biUnion.mp (mem_inter.mp hp).2
      by_cases eq : (a,b) = (r,t)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        by_cases h : ∀ u ∈ R, p ∈ u → u = a
        · have g : ¬ ∀ v ∈ C, p ∈ v → v = b :=
            fun v => empty ⟨p,mem_inter.mpr ⟨pa,pb⟩,h,v⟩
          push Not at g
          obtain ⟨v,hv,pv,ne⟩ := g
          exact mem_biUnion.mpr ⟨(a,v),mem_erase.mpr ⟨fun z => ne (Prod.mk.inj z).2,
            mem_product.mpr ⟨ha,hv⟩⟩,mem_inter.mpr ⟨pa,pv⟩⟩
        push Not at h
        obtain ⟨u,hu,pu,ne⟩ := h
        exact mem_biUnion.mpr ⟨(u,b),mem_erase.mpr ⟨fun z => ne (Prod.mk.inj z).1,
          mem_product.mpr ⟨hu,hb⟩⟩,mem_inter.mpr ⟨pu,pb⟩⟩
      exact mem_biUnion.mpr ⟨(a,b),mem_erase.mpr ⟨eq,mem_product.mpr ⟨ha,hb⟩⟩,
        mem_inter.mpr ⟨pa,pb⟩⟩
    have upper (p) (hp : p ∈ V) : (funs p).card ≤ 1 := by
      obtain ⟨a,b⟩ := mem_product.mp (mem_erase.mp hp).2
      exact line_overlap (d _ (rd a)) (e _ (ce b))
        (fun eq => disjoint_left.mp se (rd a) (eq.symm ▸ ce b))
    have b := ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
      (sum_le_sum (s := V) upper)
    rw [sum_const,smul_eq_mul,mul_one] at b
    unfold V at b
    have pos := card_pos.mpr (show (R ×ˢ C).Nonempty from ⟨(r,t),mem_product.mpr ⟨hr,ht⟩⟩)
    rw [card_product] at pos
    rw [card_erase_of_mem (mem_product.mpr ⟨hr,ht⟩),card_product] at b
    omega

  have pair_transfer {A Z : Finset (ℝ × ℝ)} {D E R C : Finset (Finset (ℝ × ℝ))}
      (d : ∀ t ∈ D, IsLine A t) (e : ∀ t ∈ E, IsLine A t)
      (se : Disjoint D E) (rd : R ⊆ D) (ce : C ⊆ E)
      (size : R.card*C.card ≤ (R.biUnion id ∩ C.biUnion id).card)
      (count : R.card+C.card = 8) (zr : Z ⊆ R.biUnion id) (zc : Z ⊆ C.biUnion id)
      {x y : (ℝ × ℝ)} (hx : x ∈ Z) (hy : y ∈ Z) (sx : PairSep Z x)
      {r : Finset (ℝ × ℝ)} (hr : r ∈ R) (xr : x ∈ r) (yr : y ∈ r) : PairSep Z y := by
    by_cases xy : x = y
    · exact xy ▸ sx
    obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (zc hx)
    obtain ⟨c,hc,yc⟩ := mem_biUnion.mp (zc hy)
    change x ∈ b at xb
    change y ∈ c at yc
    have uniq (t) (ht : t ∈ C) : (r ∩ t).card ≤ 1 :=
      line_overlap (d r (rd hr)) (e t (ce ht))
        (fun eq => disjoint_left.mp se (rd hr) (eq.symm ▸ ce ht))
    have bc : c ≠ b := by
      intro eq
      subst c
      exact xy (card_le_one.mp (uniq b hb) x (mem_inter.mpr ⟨xr,xb⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    let T := R.erase r ∪ (C.erase b).erase c
    have bound : T.card ≤ 5 := by
      refine (card_union_le _ _).trans ?_
      rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
        card_erase_of_mem hb]
      have h1 := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
      have h2 := card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mem_erase.mpr ⟨bc,hc⟩⟩)
      rw [card_erase_of_mem hb] at h2
      omega
    have lines (t) (ht : t ∈ T) : IsLine A t := by
      rcases mem_union.mp ht with a | a
      · exact (d t (rd (mem_erase.mp a).2))
      · exact (e t (ce (mem_erase.mp (mem_erase.mp a).2).2))
    obtain ⟨q,_,dq,eq⟩ := rect_product lines
    have az : Z ⊆ A := by
      intro p hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
      exact line_sub (d t (rd ht)) pt
    obtain ⟨w,hw,ur,uc⟩ := pair_cell d e se rd ce size hr hc
    have eqw : w = y := card_le_one.mp (uniq c hc) w hw y (mem_inter.mpr ⟨yr,yc⟩)
    subst w
    have nz : valAt y q ≠ 0 := by
      intro yy
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ((eq y (az hy)).mp yy)
      rcases mem_union.mp ht with a | a
      · obtain ⟨ne,rt⟩ := mem_erase.mp a
        exact ne (ur t rt yt)
      · obtain ⟨ne,ct⟩ := mem_erase.mp a
        exact ne (uc t (mem_erase.mp ct).2 yt)
    have zeros (p) (hp : p ∈ Z) (px : p ≠ x) (py : p ≠ y) : valAt p q = 0 := by
      apply (eq p (az hp)).mpr
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
      by_cases ne : t ≠ r
      · exact mem_biUnion.mpr ⟨t,mem_union_left _ (mem_erase.mpr ⟨ne,ht⟩),pt⟩
      have eqtr : t = r := not_not.mp ne
      subst t
      obtain ⟨v,hv,pv⟩ := mem_biUnion.mp (zc hp)
      have nb : v ≠ b := by
        intro right
        subst v
        exact px (card_le_one.mp (uniq b hb) p (mem_inter.mpr ⟨pt,pv⟩)
          x (mem_inter.mpr ⟨xr,xb⟩))
      have nc : v ≠ c := by
        intro right
        subst v
        exact py (card_le_one.mp (uniq c hc) p (mem_inter.mpr ⟨pt,pv⟩)
          y (mem_inter.mpr ⟨yr,yc⟩))
      exact mem_biUnion.mpr ⟨v,mem_union_right _ (mem_erase.mpr ⟨nc,mem_erase.mpr ⟨nb,hv⟩⟩),pv⟩
    obtain ⟨p,px,others⟩ := sx
    let z : DSpace 5 := ⟨q,(mem_restrictTotalDegree _ _ _).mpr (dq.trans bound)⟩
    refine ⟨(valAt y q)⁻¹ • (z - valAt x q • p),?_,?_⟩
    · change valAt y ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 1
      rw [map_smul,map_sub,map_smul,others y hy (Ne.symm xy),smul_zero,sub_zero,
        smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht ne
      change valAt t ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 0
      rw [map_smul,map_sub,map_smul]
      by_cases tx : t = x
      · subst t; simp [px]
      rw [zeros _ ht tx ne,others _ ht tx,smul_zero,sub_zero,smul_zero]


  have pair_exclusion {A : Finset (ℝ × ℝ)}
      {R C : Finset (Finset (ℝ × ℝ))} (r : R.card = 3) (c : C.card = 5)
      (d : ∀ t ∈ R, IsLine A t) (e : ∀ t ∈ C, IsLine A t) (se : Disjoint R C)
      {x : (ℝ × ℝ)} (xa : x ∈ A) (xr : x ∈ R.biUnion id) (xc : x ∉ C.biUnion id)
      (sz : 15 ≤ (R.biUnion id ∩ C.biUnion id).card)
      {y : (ℝ × ℝ)} (hy : y ∈ R.biUnion id ∩ C.biUnion id) :
      ¬ PairSep (R.biUnion id ∩ C.biUnion id) y := by
    intro sy
    let Z := R.biUnion id ∩ C.biUnion id
    have za : Z ⊆ A := by
      intro p hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (mem_inter.mp hp).1
      exact line_sub (d t ht) pt
    have zr : Z ⊆ R.biUnion id := inter_subset_left
    have zc : Z ⊆ C.biUnion id := inter_subset_right
    have b : R.card * C.card ≤ Z.card := by rw [r,c];exact sz
    have all : ∀ z ∈ Z, PairSep Z z := by
      intro z hz
      obtain ⟨i,hi,yi⟩ := mem_biUnion.mp (zr hy)
      obtain ⟨j,hj,zj⟩ := mem_biUnion.mp (zc hz)
      obtain ⟨p,hp,_,_⟩ := pair_cell d e se Subset.rfl Subset.rfl b hi hj
      obtain ⟨pi,pj⟩ := mem_inter.mp hp
      have pz : p ∈ Z := mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨i,hi,pi⟩,mem_biUnion.mpr ⟨j,hj,pj⟩⟩
      have sp := pair_transfer d e se Subset.rfl Subset.rfl b (by rw [r,c]) zr zc hy pz sy hi yi pi
      exact pair_transfer e d se.symm Subset.rfl Subset.rfl
        (by rw [mul_comm,inter_comm];exact b) (by rw [r,c]) zc zr pz hz sp hj pj zj
    exact (show ¬ 15 ≤ 14 by decide) (sz.trans (pair_rank r c d e xa xr xc za zr zc all))
  have pair_user_unique {A : Finset (ℝ × ℝ)} {D P S T : Finset (Finset (ℝ × ℝ))}
      (d : RectFamily A D) (p : P.card = 2) (size : (P.biUnion id).card = 14)
      {x y : (ℝ × ℝ)} (xd : x ∈ D.biUnion id) (yd : y ∈ D.biUnion id)
      (sx : IsCover A x S) (ty : IsCover A y T)
      (ps : S ∩ D = P) (pt : P ⊆ T) : x = y := by
    by_contra ne
    have pd : P ⊆ D := ps ▸ inter_subset_right
    have s : P ⊆ S := ps ▸ inter_subset_left
    let R := D \ P
    let C := S \ P
    let Z := R.biUnion id ∩ C.biUnion id
    have r : R.card = 3 := by rw [show R = D \ P from rfl,card_sdiff_of_subset pd,d.1,p]
    have c : C.card = 5 := by rw [show C = S \ P from rfl,card_sdiff_of_subset s,sx.1,p]
    have dl : ∀ t ∈ R, IsLine A t := fun t ht => (d.2.1 _ (mem_sdiff.mp ht).1).1
    have el : ∀ t ∈ C, IsLine A t := fun t ht => sx.2.1 _ (mem_sdiff.mp ht).1
    have dis : Disjoint R C := by
      apply disjoint_left.mpr
      intro t ht hs
      exact (mem_sdiff.mp ht).2 (ps ▸ mem_inter.mpr ⟨(mem_sdiff.mp hs).1,(mem_sdiff.mp ht).1⟩)
    have xp : x ∉ P.biUnion id := by
      intro a
      obtain ⟨l,hl,xl⟩ := mem_biUnion.mp a
      have v : x ∈ S.biUnion id := mem_biUnion.mpr ⟨l,s hl,xl⟩
      rw [sx.2.2] at v
      exact notMem_erase _ _ v
    have xc : x ∉ C.biUnion id := by
      intro a
      obtain ⟨l,hl,xl⟩ := mem_biUnion.mp a
      have v : x ∈ S.biUnion id := mem_biUnion.mpr ⟨l,(mem_sdiff.mp hl).1,xl⟩
      rw [sx.2.2] at v
      exact notMem_erase _ _ v
    have lift (L : Finset (Finset (ℝ × ℝ))) (a : (ℝ × ℝ)) (ha : a ∈ L.biUnion id)
        (av : a ∉ P.biUnion id) : a ∈ (L \ P).biUnion id := by
      obtain ⟨l,hl,al⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,fun lp => av (mem_biUnion.mpr ⟨l,lp,al⟩)⟩,al⟩
    have sub : ((D.biUnion id).erase x \ P.biUnion id) ⊆ Z := by
      intro z hz
      obtain ⟨zd,zp⟩ := mem_sdiff.mp hz
      obtain ⟨zx,zd⟩ := mem_erase.mp zd
      exact mem_inter.mpr ⟨lift D z zd zp,lift S z
        (by rw [sx.2.2];exact mem_erase.mpr ⟨zx,(fam_sub d) zd⟩) zp⟩
    have b : P.biUnion id ⊆ (D.biUnion id).erase x := by
      intro a ha
      obtain ⟨t,ht,at'⟩ := mem_biUnion.mp ha
      exact mem_erase.mpr ⟨fun eq => xp (eq ▸ ha),mem_biUnion.mpr ⟨t,pd ht,at'⟩⟩
    have low := card_le_card sub
    rw [card_sdiff_of_subset b,card_erase_of_mem xd,d.2.2,size] at low
    have large : Z.card ≤ 15 := by
      have q : Z ⊆ (R ×ˢ C).biUnion (fun p => p.1 ∩ p.2) := by
        intro z hz
        obtain ⟨i,hi,zi⟩ := mem_biUnion.mp (mem_inter.mp hz).1
        obtain ⟨j,hj,zj⟩ := mem_biUnion.mp (mem_inter.mp hz).2
        exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_inter.mpr ⟨zi,zj⟩⟩
      refine (card_le_card q).trans (card_biUnion_le.trans ?_)
      have lt : ∀ q ∈ R ×ˢ C, (q.1 ∩ q.2).card ≤ 1 := by
        intro q hq
        obtain ⟨a,b⟩ := mem_product.mp hq
        exact line_overlap (dl _ a) (el _ b) (fun eq => disjoint_left.mp dis a (eq.symm ▸ b))
      exact (sum_le_sum lt).trans (by rw [sum_const,smul_eq_mul,mul_one,card_product,r,c])
    have eq : ((D.biUnion id).erase x \ P.biUnion id) = Z := by
      refine eq_of_subset_of_card_le sub ?_
      rw [card_sdiff_of_subset b,card_erase_of_mem xd,d.2.2,size]
      exact large
    have yp : y ∉ P.biUnion id := by
      intro a
      obtain ⟨l,hl,yl⟩ := mem_biUnion.mp a
      have v : y ∈ T.biUnion id := mem_biUnion.mpr ⟨l,pt hl,yl⟩
      rw [ty.2.2] at v
      exact notMem_erase _ _ v
    have yz : y ∈ Z := sub (mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm ne,yd⟩,yp⟩)
    apply pair_exclusion r c dl el dis ((fam_sub d) xd) (lift D x xd xp) xc low yz
    obtain ⟨q,_,dq,zq⟩ := rect_product (F := T \ P)
      (fun t ht => ty.2.1 t (mem_sdiff.mp ht).1)
    rw [card_sdiff_of_subset pt,ty.1,p] at dq
    have nz : valAt y q ≠ 0 := by
      intro zero
      obtain ⟨l,hl,yl⟩ := mem_biUnion.mp ((zq y ((fam_sub d) yd)).mp zero)
      have v : y ∈ T.biUnion id := mem_biUnion.mpr ⟨l,(mem_sdiff.mp hl).1,yl⟩
      rw [ty.2.2] at v
      exact notMem_erase _ _ v
    refine ⟨⟨(valAt y q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
    · change valAt y ((valAt y q)⁻¹ • q) = 1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    · intro z hz zy
      have hz' : z ∈ (D.biUnion id).erase x \ P.biUnion id := eq.symm ▸ hz
      have za := (fam_sub d) (mem_erase.mp (mem_sdiff.mp hz').1).2
      have zero : valAt z q = 0 := (zq z za).mpr
        (lift T z (by rw [ty.2.2];exact mem_erase.mpr ⟨zy,za⟩) (mem_sdiff.mp hz').2)
      change valAt z ((valAt y q)⁻¹ • q) = 0
      rw [map_smul,zero,smul_zero]

  intro line cap M G ng all priv sep use Z
  have fam : ∀ D ∈ G, RectFamily X D := by
    intro D d
    obtain ⟨ls,n,c⟩ := (all D).mp d
    exact ⟨n,fun l hl => ⟨ls _ hl,(priv D d l hl).trans (card_le_card sdiff_subset)⟩,c⟩
  have on : ∀ x ∈ Z, ∀ R ∈ G, x ∈ R.biUnion id := by
    intro x hx R hr
    by_contra n
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨R,hr,mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,n⟩⟩)
  have bound : ∀ x ∈ Z, ∀ S, IsCover X x S → ∀ R ∈ G, ∀ l ∈ S ∩ R,
      6 ≤ l.card ∧ (l ∩ Z).card + l.card = 10 ∧
        ∀ Q ∈ G, Q ≠ R → (l ∩ Q.biUnion id).card = 5 := by
    intro x hx S cov R hr l hl
    obtain ⟨ls,lr⟩ := mem_inter.mp hl
    have hit : ∀ Q ∈ G, Q ≠ R → (l ∩ Q.biUnion id).card = 5 := by
      intro Q hq ne
      obtain ⟨dis,off⟩ := sep R hr Q hq ne.symm
      exact used_cross gc (fam R hr) (fam Q hq) dis off lr
        (on x hx R hr) (on x hx Q hq) cov ls
    obtain ⟨few,two⟩ := use R hr x (on x hx R hr) S cov.1 cov.2.1 cov.2.2
    exact ⟨used_long gc (fam R hr) (on x hx R hr) cov cap few two lr ls,
      core_size ng fam (fun D hd E he ne => (sep D hd E he ne).2) hr lr hit,hit⟩
  refine ⟨fun x hx S n ls eq => bound x hx S ⟨n,ls,eq⟩,?_⟩
  intro x hx S n ls eq R hr k y hy T m lt et sub
  have xx := on x hx R hr
  have size := (use R hr x xx S n ls eq).2 k
  exact pair_user_unique (fam R hr) k size xx hy (S := S) ⟨n,ls,eq⟩ ⟨m,lt,et⟩ rfl sub

/-- A core support reuses two members of one family. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 3 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, IsGC 2 (M R) ∧ ∀ l, line l → (l ∩ M R).card ≤ 3) →
      let Z := X \ G.biUnion M
      Z.card = 18 →
      (∀ l, line l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
        (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
        (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1) →
      (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 93 →
      (∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 32) →
      let cover := fun x (S : Finset (Finset (ℝ × ℝ))) =>
        S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
      (∀ x ∈ Z, ∀ S, cover x S → ∀ R ∈ G, ∀ l ∈ S ∩ R,
        6 ≤ l.card ∧ (l ∩ Z).card + l.card = 10 ∧ ∀ Q ∈ G, Q ≠ R → (l ∩ Q.biUnion id).card = 5) →
      (∃ x ∈ Z, ∃ S, cover x S ∧ ∃ R ∈ G, (S ∩ R).card = 2 ∧
        ((S ∩ R).biUnion id).card = 14 ∧
        (∀ y ∈ R.biUnion id, ∀ T, cover y T → S ∩ R ⊆ T → x = y) ∧
        ∀ l ∈ R \ S, ∀ t ∈ S \ R, ∃ y ∈ (l ∩ t) \ (S ∩ R).biUnion id,
          (R.filter fun m => y ∈ m) = {l} ∧ (S.filter fun m => y ∈ m) = {t}) → False

/-- In every core support, each family contributes at most one line. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 3 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, IsGC 2 (M R) ∧ ∀ l, line l → (l ∩ M R).card ≤ 3) →
      let Z := X \ G.biUnion M
      Z.card = 18 →
      (∀ l, line l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
        (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
        (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1) →
      (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 93 →
      (∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 32) →
      let cover := fun x (S : Finset (Finset (ℝ × ℝ))) =>
        S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
      (∀ x ∈ Z, ∀ S, cover x S → ∀ R ∈ G, ∀ l ∈ S ∩ R,
        6 ≤ l.card ∧ (l ∩ Z).card + l.card = 10 ∧ ∀ Q ∈ G, Q ≠ R → (l ∩ Q.biUnion id).card = 5) →
      (∀ x ∈ Z, ∀ S, cover x S → ∀ R ∈ G, (S ∩ R).card ≤ 1) → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 X gc line cap triple four M G ng all priv sep comp use Z nz core cross budget per
  have res : ∀ R ∈ G, IsGC 2 (M R) ∧ ∀ l, line X l → (l ∩ M R).card ≤ 3 :=
    fun R hr => ⟨(comp R hr).1,(comp R hr).2.1⟩
  have on : ∀ x ∈ Z, ∀ R ∈ G, x ∈ R.biUnion id := by
    intro x hx R hr
    by_contra n
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨R,hr,mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,n⟩⟩)
  have elig := eligible gc cap G ng all priv sep
    (fun R hr x hx S n ls e => by
      obtain ⟨few,two,_⟩ := use R hr x hx S n ls e
      exact ⟨few,two⟩)
  have bound := fun x hx (S : Finset (Finset (ℝ × ℝ))) (cov : S.card = 7 ∧ (∀ l ∈ S, line X l) ∧ S.biUnion id = X.erase x) =>
    elig.1 x hx S cov.1 cov.2.1 cov.2.2
  apply h2 X gc cap triple four G ng all sep priv res nz core cross budget per bound
  intro x hx S cov R hr
  obtain ⟨few,two,rect⟩ := use R hr x (on x hx R hr) S cov.1 cov.2.1 cov.2.2
  by_contra! big
  have k : (S ∩ R).card = 2 := by omega
  have p := two k
  exact h1 X gc cap triple four G ng all sep priv res nz core cross budget per bound
    ⟨x,hx,S,cov,R,hr,k,p,
      fun y hy T c => elig.2 x hx S cov.1 cov.2.1 cov.2.2 R hr k y hy T c.1 c.2.1 c.2.2,
      rect (by rw [p,k])⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H3_R1
