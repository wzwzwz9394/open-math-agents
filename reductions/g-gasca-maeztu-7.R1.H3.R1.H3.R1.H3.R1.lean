import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1
import Mathlib

/-!
# Full five-line families and their six missed nodes

H1 to H4 separate one, two, three and four full families. For each
family its six missed nodes form a GC₂ set with three or four sides.
A seven-line support at a missed node includes the family. At a
covered node the support reuses at most two carriers. Two force a
disjoint pair of sevens and a 3-by-5 rectangle of private nodes.
One reused five-node carrier similarly forces a 4-by-6 rectangle.

For two families their common 24 nodes leave exactly one empty cell
or one repeated incidence in the 5-by-5 array of trace intersections.
For three or four families the total excess over 30 per family is at
most three. The remaining tasks are to rule out these configurations.

The interpolation and complementary GC argument is adapted from
proofs/g-gasca-maeztu-7.R1.H2.lean by @drdedge (#354602, Apache-2.0).
The original statement is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

open MvPolynomial in
/- The six missed nodes form a GC₂ set. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem residual {A : Finset (ℝ × ℝ)} (gc : IsGC 7 A)
    (R : Finset (Finset (ℝ × ℝ))) (width : R.card = 5)
    (size : (R.biUnion id).card = 30)
    (lines : ∀ l ∈ R, ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      l = A.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (non : ∀ l ∈ R, l.Nonempty) :
    IsGC 2 (A \ R.biUnion id) ∧
      (∀ l : Finset (ℝ × ℝ), (∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
        l = A.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) →
        (l ∩ (A \ R.biUnion id)).card ≤ 3) ∧
      (let Y := A \ R.biUnion id
       let T := Y.powerset.filter fun l => (∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
         l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) ∧ l.card = 3
       3 ≤ T.card ∧ T.card ≤ 4) ∧
      ∀ x ∈ A \ R.biUnion id, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
        (∀ l ∈ S, ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
          l = A.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) →
        S.biUnion id = A.erase x → R ⊆ S := by
  let through (u : (ℝ × ℝ × ℝ)) (p : (ℝ × ℝ)) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
  let lineSet (X : Finset (ℝ × ℝ)) (u : (ℝ × ℝ × ℝ)) := X.filter (through u)
  let DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
  let valAt (p : (ℝ × ℝ)) : (MvPolynomial (Fin 2) ℝ) →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
  let form (u : (ℝ × ℝ × ℝ)) : (MvPolynomial (Fin 2) ℝ) :=
    C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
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
  have small_vanishing (d : ℕ) (A : Finset (ℝ × ℝ)) (h : A.card < (d+2)*(d+1)/2) :
      ∃ f : (MvPolynomial (Fin 2) ℝ), f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
    by_contra hh
    have hinj : Function.Injective (samples A d) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro f hf
      by_contra hn
      apply hh
      refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
        f.property, ?_⟩
      exact fun p hp => congrFun hf ⟨p,hp⟩
    have m := LinearMap.finrank_le_finrank_of_injective hinj
    rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
    exact h.not_ge m
  have irreducible_crossing {u : (ℝ × ℝ × ℝ)} {p q : (ℝ × ℝ)}
      (hp : through u p) (hq : ¬ through u q) : Irreducible (form u) := by
    have e : (form u).totalDegree = 1 := by
      have a := (form_through _ _).mpr hp
      have b := mt (form_through _ _).mp hq
      have d := form_degree u
      by_contra hn
      have c := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
      apply b
      rw [c] at a ⊢
      simpa only [valAt, aeval_C] using a
    apply irreducible_of_totalDegree_eq_one e
    intro a ha
    apply isUnit_iff_ne_zero.mpr
    intro z
    have f : form u = 0 := by ext i; simpa [z] using ha i
    simp [f] at e
  have cp_factor {F : (MvPolynomial (Fin 2) ℝ)} (hp : Prime F) {ι : Type} (s : Finset ι)
      (g : ι → (MvPolynomial (Fin 2) ℝ)) (hd : F ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, F ∣ g i := by
    induction s using Finset.induction_on with
    | empty =>
      rw [prod_empty] at hd
      exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
    | @insert a s ha ih =>
      rw [prod_insert ha, hp.dvd_mul] at hd
      rcases hd with h | h
      · exact ⟨a, mem_insert_self .., h⟩
      obtain ⟨j,hj,h⟩ := ih h
      exact ⟨j, mem_insert_of_mem hj, h⟩
  have cp_through {u v : (ℝ × ℝ × ℝ)} (d : form u ∣ form v) {p : (ℝ × ℝ)}
      (h : through u p) : through v p := by
    have a := (form_through _ _).mpr h
    have b := map_dvd (valAt p) d
    rw [a, zero_dvd_iff] at b
    exact (form_through _ _).mp b
  have trace_factor {X : Finset (ℝ × ℝ)} {u : (ℝ × ℝ × ℝ)} {x : (ℝ × ℝ)}
      (hu : (lineSet X u).Nonempty) (hx : ¬ through u x)
      {n : ℕ} {L : Fin n → (ℝ × ℝ × ℝ)} (hL : ∀ j, ¬ through (L j) x)
      (d : form u ∣ ∏ j, form (L j)) :
      ∃ j, lineSet X (L j) = lineSet X u := by
    obtain ⟨y,hy⟩ := hu
    have hy' := (mem_filter.mp hy).2
    have hu' := irreducible_crossing hy' hx
    obtain ⟨i,_,hi⟩ := cp_factor hu'.prime univ (fun j => form (L j)) d
    have hr := hu'.dvd_symm (irreducible_crossing (cp_through hi hy') (hL i)) hi
    refine ⟨i, ?_⟩
    ext z
    simp only [lineSet, mem_filter]
    exact and_congr_right fun _ => ⟨cp_through hr, cp_through hi⟩
  let offCarriers {s : ℕ} (X : Finset (ℝ × ℝ)) (Q : Fin s → (ℝ × ℝ × ℝ)) :=
    X \ univ.biUnion (fun i => lineSet X (Q i))
  have mem_offCarriers {s : ℕ} {X : Finset (ℝ × ℝ)} {Q : Fin s → (ℝ × ℝ × ℝ)} {x : (ℝ × ℝ)} :
      x ∈ offCarriers X Q ↔ x ∈ X ∧ ∀ i, ¬ through (Q i) x := by
    simp only [offCarriers, mem_sdiff, mem_biUnion, mem_univ, true_and, lineSet, mem_filter,
      not_exists]
    apply and_congr_right
    intro h
    simp [h]
  have remove_trace_factors {s n : ℕ} {X : Finset (ℝ × ℝ)} {Q : Fin s → (ℝ × ℝ × ℝ)}
      (hdis : Function.Injective fun i => lineSet X (Q i))
      {x : (ℝ × ℝ)} {L : Fin n → (ℝ × ℝ × ℝ)} (good : ∀ j, (L j).1 ≠ 0 ∨ (L j).2.1 ≠ 0)
      (cover : ∀ p ∈ X, (∃ j, through (L j) p) ↔ p ≠ x)
      (hh : ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i)) :
      ∃ R : Fin (n-s) → (ℝ × ℝ × ℝ), (∀ i, (R i).1 ≠ 0 ∨ (R i).2.1 ≠ 0) ∧
        ∀ y ∈ offCarriers X Q, (∃ i, through (R i) y) ↔ y ≠ x := by
    choose f hf using hh
    have inj : Function.Injective f := by
      intro i j eq
      exact hdis (show lineSet X (Q i) = lineSet X (Q j) by rw [← hf, ← hf, eq])
    let U := (univ.image f)ᶜ
    have cardU : U.card = n-s := by
      simp only [U, card_compl, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    let e := (Finset.equivFinOfCardEq cardU).symm
    refine ⟨fun i => L (e i), fun _ => good _, ?_⟩
    intro y hy
    have h := (mem_offCarriers.mp hy)
    constructor
    · rintro ⟨i,hi⟩
      exact (cover y h.1).mp ⟨_,hi⟩
    intro ne
    obtain ⟨j,hj⟩ := (cover y h.1).mpr ne
    have mem : j ∈ U := by
      apply mem_compl.mpr
      intro hm
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      have hh' : y ∈ lineSet X (L (f i)) := mem_filter.mpr ⟨h.1,hj⟩
      rw [hf i] at hh'
      exact h.2 i (mem_filter.mp hh').2
    obtain ⟨i,hi⟩ := e.surjective ⟨j,mem⟩
    exact ⟨i, by change through (L (e i)) y; rw [hi]; exact hj⟩
  have cp_degree {n : ℕ} (L : Fin n → (ℝ × ℝ × ℝ)) :
      (∏ i, form (L i)).totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have cp_zero {n : ℕ} {L : Fin n → (ℝ × ℝ × ℝ)} {y : (ℝ × ℝ)}
      (h : ∃ i, through (L i) y) : valAt y (∏ i, form (L i)) = 0 := by
    obtain ⟨i,hi⟩ := h
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
  have gc_separator_multiple {X : Finset (ℝ × ℝ)} {n : ℕ} (h : IsGC n X)
      {x : (ℝ × ℝ)} {P F : (MvPolynomial (Fin 2) ℝ)} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
      (hn : F ≠ 0) (zp : ∀ y ∈ X, y ≠ x → valAt y P = 0)
      (zf : ∀ y ∈ X, y ≠ x → valAt y F = 0) : F ∣ P := by
    have nz : valAt x F ≠ 0 := by
      intro hx
      apply hn
      apply vanishing_zero h F hf
      intro y hy
      by_cases e : y = x
      · subst y; exact hx
      exact zf y hy e
    let c := valAt x P / valAt x F
    refine ⟨C c, sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)⟩
    · refine (totalDegree_sub ..).trans (max_le hp ?_)
      exact (totalDegree_mul ..).trans (by simpa using hf)
    · intro y hy
      rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
      by_cases e : y = x
      · subst y
        rw [mul_comm]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
      rw [zp y hy e, zf y hy e, zero_mul, sub_self]
  have gc_complement {X : Finset (ℝ × ℝ)} {n s : ℕ} (h : IsGC n X) (hs : s ≤ n)
      (Q : Fin s → (ℝ × ℝ × ℝ)) (hne : ∀ i, (lineSet X (Q i)).Nonempty)
      (hdis : Function.Injective fun i => lineSet X (Q i))
      (hcard : (offCarriers X Q).card = (n-s+2)*(n-s+1)/2) :
      IsGC (n-s) (offCarriers X Q) ∧
        ∀ x ∈ offCarriers X Q, ∀ L : Fin n → (ℝ × ℝ × ℝ),
          (∀ y ∈ X, (∃ i, through (L i) y) ↔ y ≠ x) →
            ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i) := by
    suffices all : ∀ x ∈ offCarriers X Q, ∀ L : Fin n → (ℝ × ℝ × ℝ),
        (∀ y ∈ X, (∃ i, through (L i) y) ↔ y ≠ x) →
          ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i) by
      refine ⟨⟨hcard,?_⟩,all⟩
      intro x hx
      obtain ⟨L,good,cov⟩ := h.2 x (mem_offCarriers.mp hx).1
      exact remove_trace_factors hdis good cov (all x hx L cov)
    intro x hx L cover
    obtain ⟨hxX,havoid⟩ := mem_offCarriers.mp hx
    have non : ∀ i, ¬ through (L i) x :=
      fun i hi => (cover x hxX).mp ⟨i,hi⟩ rfl
    have small : ((offCarriers X Q).erase x).card < (n-s+2)*(n-s+1)/2 := by
      rw [← hcard]
      exact card_erase_lt_of_mem hx
    obtain ⟨T,tn,td,tz⟩ := small_vanishing (n-s) _ small
    let B := ∏ i, form (Q i)
    have bn : B ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _ e
      exact havoid i ((form_through _ _).mp (by rw [e,map_zero]))
    have bd : (B*T).totalDegree ≤ n := by
      refine (totalDegree_mul ..).trans ?_
      exact (Nat.add_le_add (cp_degree Q) td).trans (by omega)
    have bz : ∀ y ∈ X, y ≠ x → valAt y (B*T) = 0 := by
      intro y hy ne
      rw [map_mul]
      by_cases hl : ∃ i, through (Q i) y
      · exact mul_eq_zero_of_left (cp_zero hl) _
      · apply mul_eq_zero_of_right
        exact tz _ (mem_erase.mpr ⟨ne, mem_offCarriers.mpr ⟨hy,not_exists.mp hl⟩⟩)
    have pz : ∀ y ∈ X, y ≠ x → valAt y (∏ i, form (L i)) = 0 :=
      fun y hy ne => cp_zero ((cover y hy).mpr ne)
    have dv := gc_separator_multiple h (cp_degree L) bd (mul_ne_zero bn tn) pz bz
    intro i
    apply trace_factor (hne i) (havoid i) non
    have di : form (Q i) ∣ B :=
      dvd_prod_of_mem (fun j => form (Q j)) (mem_univ i)
    exact (dvd_mul_of_dvd_left di T).trans dv
  have off_curve {n d : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A)
      (hd : d ≤ n) {f : (MvPolynomial (Fin 2) ℝ)} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
      (n-d+2)*(n-d+1)/2 ≤ (A.filter fun p => valAt p f ≠ 0).card := by
    by_contra! small
    obtain ⟨g, ng, dg, zeros⟩ := small_vanishing _ _ small
    apply mul_ne_zero hf ng
    apply vanishing_zero h
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
    intro p hp
    rw [map_mul]
    by_cases z : valAt p f = 0
    · rw [z, zero_mul]
    · rw [zeros p (mem_filter.mpr ⟨hp,z⟩), mul_zero]
  have curve_capacity {n d : ℕ} {A : Finset (ℝ × ℝ)} (h : IsGC n A)
      (hd : d ≤ n) {f : (MvPolynomial (Fin 2) ℝ)} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
      (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2 := by
    rw [← h.1, ← card_filter_add_card_filter_not (s := A) (fun p => valAt p f = 0)]
    exact Nat.add_le_add_left (off_curve h hd hf deg) _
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
  let Capped (A : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
    ∀ u : (ℝ × ℝ × ℝ), proper u → (lineSet A u).card ≤ k
  have sub_line {A S : Finset (ℝ × ℝ)} (h : IsLine A S) : S ⊆ A := by
    obtain ⟨u, _, rfl⟩ := h
    exact filter_subset _ _
  have le_line {A S : Finset (ℝ × ℝ)} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
      S.card ≤ k := by
    obtain ⟨u, g, rfl⟩ := h
    exact cap u g
  have overlap {A S T : Finset (ℝ × ℝ)} (h : IsLine A S) (g : IsLine A T)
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
    exact and_congr_right fun _ => ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
      OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
  let users (A : Finset (ℝ × ℝ)) (S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ))) (l : Finset (ℝ × ℝ)) :=
    A.filter fun y => l ∈ S y
  let smallSides (A : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) :=
    A.powerset.filter fun L => IsLine A L ∧ L.card = 3
  have mem_smallSides {A L : Finset (ℝ × ℝ)} :
      L ∈ smallSides A ↔ IsLine A L ∧ L.card = 3 := by
    simp only [smallSides, mem_filter, mem_powerset]
    exact ⟨And.right, fun h => ⟨sub_line h.1, h⟩⟩
  let SmallCover (A : Finset (ℝ × ℝ)) (x : (ℝ × ℝ)) (S : Finset (Finset (ℝ × ℝ))) : Prop :=
    S.card ≤ 2 ∧ (∀ L ∈ S, IsLine A L) ∧ S.biUnion id = A.erase x
  have small_cover_exists {A : Finset (ℝ × ℝ)} (h : IsGC 2 A) :
      ∃ S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ)), ∀ x ∈ A, SmallCover A x (S x) := by
    have ex : ∀ x ∈ A, ∃ T, SmallCover A x T := by
      intro x hx
      obtain ⟨L,g,c⟩ := h.2 x hx
      refine ⟨univ.image (fun i => lineSet A (L i)),card_image_le.trans (by simp),?_,?_⟩
      · intro T hT
        obtain ⟨i,_,rfl⟩ := mem_image.mp hT
        exact ⟨L i,g i,rfl⟩
      rw [image_biUnion]
      ext p
      simp only [id_eq,mem_biUnion,mem_univ,true_and,lineSet,mem_filter,mem_erase]
      constructor
      · rintro ⟨i,hp,hi⟩
        exact ⟨(c p hp).mp ⟨i,hi⟩,hp⟩
      · rintro ⟨ne,hp⟩
        obtain ⟨i,hi⟩ := (c p hp).mpr ne
        exact ⟨i,hp,hi⟩
    choose! S hs using ex
    exact ⟨S,hs⟩
  have small_cap {A : Finset (ℝ × ℝ)} (h : IsGC 2 A) : Capped A 3 := by
    intro u hu
    have b := curve_capacity h (by decide : 1 ≤ 2) (form_ne_zero hu) (form_degree u)
    have sub : lineSet A u ⊆ A.filter (fun p => valAt p (form u) = 0) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(form_through _ _).mpr (mem_filter.mp hx).2⟩
    exact (card_le_card sub).trans (by omega)
  have small_side_avoids {A : Finset (ℝ × ℝ)} (h : IsGC 2 A) {x : (ℝ × ℝ)} (hx : x ∈ A) :
      ∃ L ∈ smallSides A, x ∉ L := by
    obtain ⟨S,cov⟩ := small_cover_exists h
    obtain ⟨sz,lines,eq⟩ := cov x hx
    by_contra! bad
    have short (L : Finset (ℝ × ℝ)) (hl : L ∈ S x) : L.card ≤ 2 := by
      have cap := le_line (lines L hl) (small_cap h)
      by_contra big
      have xl := bad L (mem_smallSides.mpr ⟨lines L hl,by omega⟩)
      have hit : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨L,hl,xl⟩
      rw [eq] at hit
      exact notMem_erase _ _ hit
    have b := (card_biUnion_le (s := S x) (t := id)).trans (sum_le_sum short)
    rw [eq,card_erase_of_mem hx,h.1,sum_const,smul_eq_mul] at b
    omega
  have small_sides_meet {A L K : Finset (ℝ × ℝ)} (h : IsGC 2 A)
      (hl : L ∈ smallSides A) (hk : K ∈ smallSides A) : (L ∩ K).Nonempty := by
    obtain ⟨ll,lc⟩ := mem_smallSides.mp hl
    obtain ⟨kl,kc⟩ := mem_smallSides.mp hk
    have sub := union_subset (sub_line ll) (sub_line kl)
    by_contra empty
    have a := card_union_add_card_inter L K
    have zero := not_nonempty_iff_eq_empty.mp empty
    rw [zero,card_empty,lc,kc] at a
    have eq := eq_of_subset_of_card_le sub (by rw [h.1]; omega)
    obtain ⟨u,gu,el⟩ := ll
    obtain ⟨v,gv,ek⟩ := kl
    apply mul_ne_zero (form_ne_zero gu) (form_ne_zero gv)
    apply vanishing_zero h
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (form_degree u) (form_degree v))
    intro p hp
    rw [← eq,el,ek] at hp
    rw [map_mul]
    rcases mem_union.mp hp with l | k
    · exact mul_eq_zero_of_left ((form_through _ _).mpr (mem_filter.mp l).2) _
    · exact mul_eq_zero_of_right _ ((form_through _ _).mpr (mem_filter.mp k).2)
  have small_side_users {A L : Finset (ℝ × ℝ)} (hl : L ∈ smallSides A)
      {S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ))} (cov : ∀ x ∈ A, SmallCover A x (S x)) :
      users A S L = A \ L := by
    obtain ⟨ll,lc⟩ := mem_smallSides.mp hl
    ext x
    unfold users
    rw [mem_filter,mem_sdiff]
    refine and_congr_right fun hx => ?_
    obtain ⟨sz,lines,eq⟩ := cov x hx
    constructor
    · intro used xl
      have a : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨L,used,xl⟩
      rw [eq] at a
      exact notMem_erase _ _ a
    intro away
    by_contra missing
    have sub : L ⊆ (S x).biUnion (fun K => L ∩ K) := by
      intro y hy
      have a : y ∈ (S x).biUnion id := by
        rw [eq]
        exact mem_erase.mpr ⟨fun e => away (e ▸ hy),(sub_line ll) hy⟩
      obtain ⟨K,hk,yk⟩ := mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨K,hk,mem_inter.mpr ⟨hy,yk⟩⟩
    have b := ((card_le_card sub).trans card_biUnion_le).trans
      (sum_le_sum (fun K hk => overlap ll (lines K hk) (fun e => missing (e.symm ▸ hk))))
    rw [sum_const,smul_eq_mul] at b
    omega
  have small_side_user_count {A L : Finset (ℝ × ℝ)} (h : IsGC 2 A)
      (hl : L ∈ smallSides A) {S : (ℝ × ℝ) → Finset (Finset (ℝ × ℝ))}
      (cov : ∀ x ∈ A, SmallCover A x (S x)) : (users A S L).card = 3 := by
    obtain ⟨ll,lc⟩ := mem_smallSides.mp hl
    rw [small_side_users hl cov,card_sdiff_of_subset (sub_line ll),h.1,lc]
  have small_side_count {A : Finset (ℝ × ℝ)} (h : IsGC 2 A) :
      3 ≤ (smallSides A).card ∧ (smallSides A).card ≤ 4 := by
    constructor
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [h.1]; decide)
      obtain ⟨L,hl,_⟩ := small_side_avoids h hx
      obtain ⟨ll,lc⟩ := mem_smallSides.mp hl
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < L.card by omega)
      obtain ⟨K,hk,yk⟩ := small_side_avoids h ((sub_line ll) hy)
      obtain ⟨z,hz⟩ := small_sides_meet h hl hk
      obtain ⟨zl,zk⟩ := mem_inter.mp hz
      obtain ⟨M,hm,zm⟩ := small_side_avoids h ((sub_line ll) zl)
      have lk : L ≠ K := fun e => yk (e ▸ hy)
      have lm : L ≠ M := fun e => zm (e ▸ zl)
      have km : K ≠ M := fun e => zm (e ▸ zk)
      have sub : ({L,K,M} : Finset _) ⊆ smallSides A :=
        insert_subset hl (insert_subset hk (singleton_subset_iff.mpr hm))
      simpa [lk,lm,km] using card_le_card sub
    obtain ⟨S,cov⟩ := small_cover_exists h
    have cnt (L : Finset (ℝ × ℝ)) (hl : L ∈ smallSides A) : (users A S L).card = 3 :=
      small_side_user_count h hl cov
    have bound (x : (ℝ × ℝ)) (hx : x ∈ A) :
        ((smallSides A).filter fun L => L ∈ S x).card ≤ 2 := by
      refine (card_le_card ?_).trans (cov x hx).1
      exact fun L hl => (mem_filter.mp hl).2
    have double : (∑ L ∈ smallSides A, (users A S L).card) =
        ∑ x ∈ A, ((smallSides A).filter fun L => L ∈ S x).card := by
      simp only [users,card_filter]
      rw [sum_comm]
    have b := double.trans_le (sum_le_sum bound)
    rw [sum_congr rfl cnt,sum_const,sum_const,smul_eq_mul,smul_eq_mul,h.1] at b
    omega
  let e := (equivFinOfCardEq width).symm
  have find (i : Fin 5) : ∃ u : ℝ × ℝ × ℝ, (e i).val = lineSet A u := by
    obtain ⟨u,_,eq⟩ := lines _ (e i).property
    exact ⟨u,eq⟩
  choose Q eq using find
  have eqR : R.biUnion id = univ.biUnion (fun i => lineSet A (Q i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨l,hl,hx⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi⟩ := e.surjective ⟨l,hl⟩
      exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [← eq i,hi]; exact hx⟩
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨_,(e i).property,by rw [eq i]; exact hi⟩
  have sub : R.biUnion id ⊆ A := biUnion_subset.mpr fun l hl => by
    obtain ⟨u,_,rfl⟩ := lines _ hl
    exact filter_subset _ _
  have c : (A \ R.biUnion id).card = 6 := by
    rw [card_sdiff_of_subset sub,gc.1,size]
  have key := gc_complement gc (by decide : 5 ≤ 7) Q
    (fun i => by rw [← eq i]; exact non _ (e i).property)
    (fun i j ij => e.injective (Subtype.ext (by rw [eq i,eq j]; exact ij)))
    (by unfold offCarriers; rw [← eqR]; exact c)
  unfold offCarriers at key
  rw [← eqR] at key
  refine ⟨key.1,?_,small_side_count key.1,?_⟩
  · rintro l ⟨u,hu,rfl⟩
    refine (card_le_card ?_).trans (small_cap key.1 u hu)
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨b,(mem_filter.mp a).2⟩
  intro x hx S seven hs cov l hl
  let f := (equivFinOfCardEq seven).symm
  have findS (i : Fin 7) : ∃ u : ℝ × ℝ × ℝ, (f i).val = lineSet A u := by
    obtain ⟨u,_,eq⟩ := hs _ (f i).property
    exact ⟨u,eq⟩
  choose L eqL using findS
  have co : ∀ y ∈ A, (∃ i, through (L i) y) ↔ y ≠ x := by
    intro y hy
    have both : y ∈ S.biUnion id ↔ y ≠ x := by rw [cov,mem_erase,and_iff_left hy]
    rw [← both]
    constructor
    · rintro ⟨i,hi⟩
      exact mem_biUnion.mpr ⟨_,(f i).property,by rw [eqL]; exact mem_filter.mpr ⟨hy,hi⟩⟩
    · intro hit
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      obtain ⟨i,hi⟩ := f.surjective ⟨t,ht⟩
      exact ⟨i,(mem_filter.mp (show y ∈ lineSet A (L i) by rw [← eqL,hi]; exact yt)).2⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨l,hl⟩
  obtain ⟨j,hj⟩ := key.2 x hx L co i
  have hmem := (f j).property
  rw [eqL,hj,← eq,hi] at hmem
  exact hmem



/-- Incidences counted first by node and then by trace. -/
theorem incidence {α : Type} [DecidableEq α] (R : Finset (Finset α)) (A : Finset α) :
    (∑ x ∈ A, (R.filter fun l => x ∈ l).card) = ∑ l ∈ R, (l ∩ A).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← card_filter]
  simp [filter_mem_eq_inter,inter_comm]

/-- For two full families the common 24 nodes consume all but one of
the 25 available pairs of traces. Count the excess on both sides. -/
theorem cross {α : Type} [DecidableEq α] {A : Finset α}
    {R Q : Finset (Finset α)} (n : A.card = 36)
    (rs : R.biUnion id ⊆ A) (qs : Q.biUnion id ⊆ A)
    (r : R.card = 5) (q : Q.card = 5)
    (rc : (R.biUnion id).card = 30) (qc : (Q.biUnion id).card = 30)
    (apart : Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (meet : ∀ l ∈ R, ∀ t ∈ Q, (l ∩ t).card ≤ 1) :
    (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
      (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
      ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1 := by
  let B := R.biUnion id ∩ Q.biUnion id
  let deg (W : Finset (Finset α)) (x : α) := (W.filter fun l => x ∈ l).card
  have trim (W T : Finset (Finset α)) :
      (∑ x ∈ T.biUnion id, (deg W x - 1)) =
      ∑ x ∈ W.biUnion id ∩ T.biUnion id, (deg W x - 1) := by
    symm
    refine sum_subset inter_subset_right ?_
    intro x hx out
    have empty : W.filter (fun l => x ∈ l) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      exact out (mem_inter.mpr ⟨mem_biUnion.mpr ⟨l,(mem_filter.mp hl).1,
        (mem_filter.mp hl).2⟩,hx⟩)
    simp [deg,empty]
  have positive (W : Finset (Finset α)) (x : α) (hx : x ∈ W.biUnion id) :
      1 ≤ deg W x := by
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp hx
    exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,xl⟩⟩
  have size : B.card = 24 := by
    have u : R.biUnion id ∪ Q.biUnion id = A := by
      apply Subset.antisymm (union_subset rs qs)
      intro x hx
      by_contra bad
      rw [mem_union,not_or] at bad
      exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hx,bad.1⟩) (mem_sdiff.mpr ⟨hx,bad.2⟩)
    have t := card_union_add_card_inter (R.biUnion id) (Q.biUnion id)
    rw [u] at t
    unfold B
    omega

  let holes := ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card
  have grid : (∑ x ∈ B, deg R x * deg Q x) + holes = 25 := by
    have e : (∑ x ∈ B, deg R x * deg Q x) = ∑ l ∈ R, ∑ x ∈ l ∩ B, deg Q x := by
      simp only [deg,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_comm]
    unfold holes
    rw [e,card_filter,sum_product,← sum_add_distrib]
    calc
      _ = ∑ _l ∈ R, 5 := by
        refine sum_congr rfl fun l hl => ?_
        unfold deg
        rw [incidence,← sum_add_distrib]
        calc
          _ = ∑ _t ∈ Q, 1 := by
            refine sum_congr rfl fun t ht => ?_
            have same : t ∩ (l ∩ B) = l ∩ t := by
              ext x
              simp only [mem_inter]
              exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,mem_inter.mpr
                ⟨mem_biUnion.mpr ⟨l,hl,h.1⟩,mem_biUnion.mpr ⟨t,ht,h.2⟩⟩⟩⟩
            rw [same]
            by_cases d : Disjoint l t
            · simp [d,disjoint_iff_inter_eq_empty.mp d]
            · have pos : 0 < (l ∩ t).card := Nat.pos_of_ne_zero (fun z =>
                d (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)))
              have h := meet l hl t ht
              simp only [if_neg d,add_zero]
              omega
          _ = 5 := by simp [q]
      _ = 25 := by simp [r]
  have cost : (∑ x ∈ B, ((deg R x - 1) + (deg Q x - 1) + 1)) ≤ 25 := by
    refine le_trans ?_ ((Nat.le_add_right _ holes).trans grid.le)
    refine sum_le_sum fun x hx => ?_
    have a := positive R x (mem_inter.mp hx).1
    have b := positive Q x (mem_inter.mp hx).2
    have p := Nat.mul_le_mul_left (deg R x - 1) b
    have eq : (deg R x - 1) * deg Q x + deg Q x = deg R x * deg Q x := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel a]
    omega
  rw [sum_add_distrib,← card_eq_sum_ones,size] at cost
  have exactCost : (∑ x ∈ B, deg R x * deg Q x) =
      ∑ x ∈ B, ((deg R x - 1) + (deg Q x - 1) + 1) := by
    refine sum_congr rfl fun x hx => ?_
    have d : deg R x - 1 + (deg Q x - 1) ≤
        ∑ y ∈ B, ((deg R y - 1) + (deg Q y - 1)) :=
      single_le_sum (f := fun y => deg R y - 1 + (deg Q y - 1)) (fun _ _ => Nat.zero_le _) hx
    have a := positive R x (mem_inter.mp hx).1
    have b := positive Q x (mem_inter.mp hx).2
    rcases (show deg R x = 1 ∨ deg Q x = 1 by omega) with h|h
    · rw [h,one_mul]
      omega
    · rw [h,mul_one]
      omega
  rw [exactCost,sum_add_distrib,sum_add_distrib,← card_eq_sum_ones,size] at grid
  change (∑ x ∈ Q.biUnion id, (deg R x - 1)) + (∑ x ∈ R.biUnion id, (deg Q x - 1)) + holes = 1
  rw [trim R Q,trim Q R,inter_comm (Q.biUnion id)]
  unfold B at grid
  omega

/-- Sum the excess across all other families. Each node is missed at
most once. Its excess therefore appears in at least g - 2 pairs. -/
theorem budget {α : Type} [DecidableEq α] {A : Finset α}
    {G : Finset (Finset (Finset α))} (n : A.card = 36)
    (sub : ∀ R ∈ G, R.biUnion id ⊆ A) (w : ∀ R ∈ G, R.card = 5)
    (full : ∀ R ∈ G, (R.biUnion id).card = 30)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id))
    (meet : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → ∀ l ∈ R, ∀ t ∈ Q, (l ∩ t).card ≤ 1)
    (g : G.card = 3 ∨ G.card = 4) :
    (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 30*G.card + 3 ∧
      ∀ R ∈ G, (∑ l ∈ R, l.card) + G.card ≤ 35 := by
  let d (R : Finset (Finset α)) (x : α) := (R.filter fun l => x ∈ l).card - 1
  let e (R Q : Finset (Finset α)) := ∑ x ∈ Q.biUnion id, d R x
  let f (R : Finset (Finset α)) := ∑ x ∈ A, d R x
  have own (R) (hr : R ∈ G) : (∑ l ∈ R, l.card) = f R + 30 := by
    have pos : ∀ x ∈ R.biUnion id, 0 < (R.filter fun l => x ∈ l).card := by
      intro x hx
      obtain ⟨l,hl,xl⟩ := mem_biUnion.mp hx
      exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,xl⟩⟩
    have base : (∑ x ∈ R.biUnion id, d R x) = f R := by
      refine sum_subset (sub R hr) ?_
      intro x _ h
      have em : R.filter (fun l => x ∈ l) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro l hl
        exact h (mem_biUnion.mpr ⟨l,(mem_filter.mp hl).1,(mem_filter.mp hl).2⟩)
      simp [d,em]
    rw [← base,← full R hr,card_eq_sum_ones (R.biUnion id),← sum_add_distrib]
    calc
      _ = ∑ l ∈ R, (l ∩ R.biUnion id).card := by
        apply sum_congr rfl
        intro l hl
        rw [inter_eq_left.mpr (show l ⊆ R.biUnion id from
          fun x hx => mem_biUnion.mpr ⟨l,hl,hx⟩)]
      _ = _ := by
        rw [← incidence]
        exact sum_congr rfl fun x hx => (Nat.sub_add_cancel (pos x hx)).symm

  have low (R) (hr : R ∈ G) : (G.card - 2)*f R ≤ ∑ Q ∈ G.erase R, e R Q := by
    let miss (Q : Finset (Finset α)) := A \ Q.biUnion id
    have sum : (∑ Q ∈ G.erase R, ∑ x ∈ miss Q, d R x) ≤ f R := by
      have dis : (G.erase R : Set (Finset (Finset α))).PairwiseDisjoint miss :=
        fun Q hQ T hT neq => apart Q (mem_of_mem_erase hQ) T (mem_of_mem_erase hT) neq
      rw [← sum_biUnion dis]
      exact sum_le_sum_of_subset (biUnion_subset.mpr fun Q _ => sdiff_subset)
    have eq : (∑ Q ∈ G.erase R, e R Q) + (∑ Q ∈ G.erase R, ∑ x ∈ miss Q, d R x)
        = (G.card-1) * f R := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _Q ∈ G.erase R, f R := by
          apply sum_congr rfl
          intro Q hQ
          rw [add_comm]
          exact sum_sdiff (sub Q (mem_of_mem_erase hQ))
        _ = _ := by rw [sum_const,card_erase_of_mem hr,smul_eq_mul]
    rcases g with a | a <;> rw [a] at eq ⊢ <;> omega
  have cost (R) (hr : R ∈ G) (Q) (hq : Q ∈ G.erase R) : e R Q + e Q R ≤ 1 := by
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    exact (Nat.le_add_right _ _).trans (cross n (sub R hr) (sub Q hq) (w R hr) (w Q hq) (full R hr) (full Q hq)
      (apart R hr Q hq ne.symm) (meet R hr Q hq ne.symm)).le
  have each (R) (hr : R ∈ G) :
      (∑ Q ∈ G.erase R, e R Q) + (∑ Q ∈ G.erase R, e Q R) ≤ G.card - 1 := by
    have k := sum_le_sum (cost R hr)
    rwa [sum_add_distrib,← card_eq_sum_ones,card_erase_of_mem hr] at k
  have swap : (∑ R ∈ G, ∑ Q ∈ G.erase R, e R Q) =
      ∑ R ∈ G, ∑ Q ∈ G.erase R, e Q R := by
    apply Nat.add_left_cancel (n := ∑ R ∈ G, e R R)
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ R ∈ G, ∑ Q ∈ G, e R Q := sum_congr rfl fun R hr => add_sum_erase _ _ hr
      _ = ∑ R ∈ G, ∑ Q ∈ G, e Q R := sum_comm
      _ = _ := (sum_congr rfl fun R hr => add_sum_erase G (fun Q => e Q R) hr).symm
  constructor
  · have lo := sum_le_sum low
    rw [← mul_sum] at lo
    have hi := sum_le_sum each
    rw [sum_add_distrib,← swap,sum_const,smul_eq_mul] at hi
    rw [sum_congr rfl own,sum_add_distrib,sum_const,smul_eq_mul]
    rcases g with a | a <;> rw [a] at lo hi ⊢ <;> omega
  · intro R hr
    rw [own R hr]
    have lo := low R hr
    have hi := each R hr
    rcases g with a | a <;> rw [a] at lo hi ⊢ <;> omega


/-- The common part has size 36 - 6g. Every nonmember trace meets a
family in at most five nodes, hence each such family misses at least
k - 5 of the k nodes on that trace, all charged to distinct nodes. -/
theorem core {α : Type} [DecidableEq α] {A : Finset α}
    {G : Finset (Finset (Finset α))} (n : A.card = 36)
    (sub : ∀ R ∈ G, R.biUnion id ⊆ A) (w : ∀ R ∈ G, R.card = 5)
    (full : ∀ R ∈ G, (R.biUnion id).card = 30)
    (apart : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint (A \ R.biUnion id) (A \ Q.biUnion id)) :
    let Z := A \ G.biUnion (fun R => A \ R.biUnion id)
    Z.card + 6*G.card = 36 ∧
      ∀ l : Finset α, l ⊆ A → (∀ R ∈ G, l ∉ R → ∀ t ∈ R, (l ∩ t).card ≤ 1) →
      (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card := by
  intro Z
  let M := fun R : Finset (Finset α) => A \ R.biUnion id
  have dis : (↑G : Set (Finset (Finset α))).PairwiseDisjoint M :=
    fun R hr Q hq neq => apart R hr Q hq neq
  have all : G.biUnion M ⊆ A := biUnion_subset.mpr fun _ _ => sdiff_subset
  have six (R) (hr : R ∈ G) : (M R).card = 6 := by
    unfold M
    rw [card_sdiff_of_subset (sub R hr),n,full R hr]
  constructor
  · change (A \ G.biUnion M).card + 6*G.card = 36
    have upper := card_le_card all
    rw [card_sdiff_of_subset all]
    rw [card_biUnion dis,sum_congr rfl six,sum_const,smul_eq_mul,n] at upper ⊢
    omega
  intro l sl meet
  let H := G.filter fun R => l ∉ R
  have low (R) (hr : R ∈ H) : l.card - 5 ≤ (l ∩ M R).card := by
    obtain ⟨rg,miss⟩ := mem_filter.mp hr
    have small : (l \ M R).card ≤ 5 := by
      calc
        _ ≤ (R.biUnion fun t => l ∩ t).card := by
          apply card_le_card
          intro x hx
          obtain ⟨xl,out⟩ := mem_sdiff.mp hx
          have mem : x ∈ R.biUnion id := by
            by_contra bad
            exact out (mem_sdiff.mpr ⟨sl xl,bad⟩)
          obtain ⟨t,ht,xt⟩ := mem_biUnion.mp mem
          exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨xl,xt⟩⟩
        _ ≤ ∑ t ∈ R, (l ∩ t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ R, 1 := sum_le_sum (meet R rg miss)
        _ = 5 := by simp [w R rg]
    have := card_sdiff_add_card_inter l (M R)
    omega
  have estimate := sum_le_sum low
  have total := card_biUnion (s := H) (t := fun R => l ∩ M R) fun R hr Q hq ne =>
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right
      (apart R (mem_filter.mp hr).1 Q (mem_filter.mp hq).1 ne))
  rw [sum_const,smul_eq_mul,← total] at estimate
  have inc : H.biUnion (fun R => l ∩ M R) ⊆ l \ Z := by
    intro x hx
    obtain ⟨R,hr,m⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp m).1,fun z => (mem_sdiff.mp z).2
      (mem_biUnion.mpr ⟨R,(mem_filter.mp hr).1,(mem_inter.mp m).2⟩)⟩
  have bound := estimate.trans (card_le_card inc)
  have := card_sdiff_add_card_inter l Z
  change (l ∩ Z).card + H.card * (l.card - 5) ≤ l.card
  omega



/-- A support at a covered node can reuse at most two carriers.
Equality forces a disjoint pair of sevens. -/
theorem restriction {α : Type} [DecidableEq α] {A : Finset α}
    {R S : Finset (Finset α)} {x : α}
    (w : R.card = 5) (c : (R.biUnion id).card = 30)
    (hx : x ∈ R.biUnion id) (s : S.card = 7) (cov : S.biUnion id = A.erase x)
    (upper : ∀ l ∈ R, l.card ≤ 7)
    (tight : ∀ B ⊆ R, B.card ≤ 4 → (B.biUnion id).card ≤ 25)
    (flat : ∀ a ∈ R, ∀ b ∈ R, ∀ d ∈ R, a.card = 7 → b.card = 7 → d.card = 7 →
      Disjoint a b → Disjoint a d → ¬ Disjoint b d)
    (meet : ∀ l ∈ R, ∀ t ∈ S, l ≠ t → (l ∩ t).card ≤ 1)
    (rs : R.biUnion id ⊆ A) :
    (S ∩ R).card ≤ 2 ∧ ((S ∩ R).card = 2 → ((S ∩ R).biUnion id).card = 14) := by
  let B := S ∩ R
  have br : B ⊆ R := inter_subset_right
  have small : B.card ≤ 4 := by
    by_contra! big
    have e := eq_of_subset_of_card_le br (by omega)
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp hx
    rw [← e] at hl
    have f : x ∈ S.biUnion id := mem_biUnion.mpr ⟨l,(mem_inter.mp hl).1,h⟩
    rw [cov] at f
    exact notMem_erase _ _ f
  have tri : B.card = 3 → (B.biUnion id).card ≤ 20 := by
    intro k
    obtain ⟨a,b,d,_,_,_,e⟩ := card_eq_three.mp k
    rw [e] at br ⊢
    have ha := br (show a ∈ ({a,b,d} : Finset (Finset α)) by simp)
    have hb := br (show b ∈ ({a,b,d} : Finset (Finset α)) by simp)
    have hd := br (show d ∈ ({a,b,d} : Finset (Finset α)) by simp)
    have ua := upper a ha
    have ub := upper b hb
    have ud := upper d hd
    have eq1 := card_union_add_card_inter a (b ∪ d)
    have eq2 := card_union_add_card_inter b d
    simp only [biUnion_insert,singleton_biUnion,id_eq]
    by_contra! big
    have dis : Disjoint a (b ∪ d) := by
      rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
      omega
    have pair := disjoint_union_right.mp dis
    apply flat a ha b hb d hd (by omega) (by omega) (by omega) pair.1 pair.2
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    omega
  let W := (R \ S).biUnion fun l => (S \ R).biUnion fun t => l ∩ t
  have sub : (R.biUnion id).erase x ⊆ B.biUnion id ∪ W := by
    intro y hy
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    have z : y ∈ S.biUnion id := cov.symm ▸ mem_erase.mpr ⟨ne,rs h⟩
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp z
    by_cases a : l ∈ S
    · exact mem_union_left _ (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨a,hl⟩,yl⟩)
    by_cases b : t ∈ R
    · exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨ht,b⟩,yt⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨hl,a⟩,
      mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨ht,b⟩,mem_inter.mpr ⟨yl,yt⟩⟩⟩)
  have cost : W.card ≤ (5-B.card)*(7-B.card) := by
    have m := card_sdiff_add_card_inter S R
    have n := card_sdiff_add_card_inter R S
    rw [inter_comm R S] at n
    have mr : (R \ S).card = 5-B.card := by unfold B; omega
    have ms : (S \ R).card = 7-B.card := by unfold B; omega
    apply le_trans (card_biUnion_le)
    calc
      _ ≤ ∑ _l ∈ R \ S, (7-B.card) := by
        refine sum_le_sum fun l hl => ?_
        apply le_trans (card_biUnion_le)
        calc
          _ ≤ ∑ _t ∈ S \ R, 1 := by
            refine sum_le_sum fun t ht => ?_
            apply meet _ (mem_sdiff.mp hl).1 _ (mem_sdiff.mp ht).1
            exact fun e => (mem_sdiff.mp hl).2 (e.symm ▸ (mem_sdiff.mp ht).1)
          _ = _ := by simp [ms]
      _ = _ := by simp [mr]
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem hx,c] at bound
  have limit := tight B br small
  have crude : (B.biUnion id).card ≤ B.card * 7 := by
    apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _l ∈ B, 7 := sum_le_sum fun l hl => upper l (br hl)
      _ = _ := by simp
  change B.card ≤ 2 ∧ (B.card = 2 → (B.biUnion id).card = 14)
  have k : B.card ≤ 2 := by
    by_contra! bad
    rcases (show B.card = 3 ∨ B.card = 4 by omega) with h|h
    · have t := tri h
      rw [h] at cost
      omega
    · rw [h] at cost
      omega
  refine ⟨k, fun h => ?_⟩
  rw [h] at cost
  omega


/-- In the tight reuse cases the uncovered carrier nodes fill an exact
rectangle. No node in a cell is on any other unshared row or column. -/
theorem rectangle {α : Type} [DecidableEq α] {A : Finset α}
    {R S : Finset (Finset α)} {x : α}
    (w : R.card = 5) (c : (R.biUnion id).card = 30)
    (hx : x ∈ R.biUnion id) (s : S.card = 7) (cov : S.biUnion id = A.erase x)
    (meet : ∀ l ∈ R, ∀ t ∈ S, l ≠ t → (l ∩ t).card ≤ 1)
    (rs : R.biUnion id ⊆ A) :
    let P := (S ∩ R).biUnion id
    let k := (S ∩ R).card
    P.card + (5-k)*(7-k) = 29 →
    ∀ l ∈ R \ S, ∀ t ∈ S \ R, ∃ y ∈ (l ∩ t) \ P,
      (R.filter fun m => y ∈ m) = {l} ∧ (S.filter fun m => y ∈ m) = {t} := by
  intro P k tight
  let Y := ((R.biUnion id).erase x) \ P
  let I := (R \ S) ×ˢ (S \ R)
  have iy : I.card = Y.card := by
    have n := card_sdiff_add_card_inter R S
    have m := card_sdiff_add_card_inter S R
    rw [inter_comm R S] at n
    have a : (R \ S).card = 5-k := by unfold k; omega
    have b : (S \ R).card = 7-k := by unfold k; omega
    have sub : P ⊆ (R.biUnion id).erase x := by
      intro y hy
      obtain ⟨l,hl,h⟩ := mem_biUnion.mp hy
      obtain ⟨hs,hr⟩ := mem_inter.mp hl
      have u : y ∈ S.biUnion id := mem_biUnion.mpr ⟨l,hs,h⟩
      rw [cov] at u
      exact mem_erase.mpr ⟨(mem_erase.mp u).1,mem_biUnion.mpr ⟨l,hr,h⟩⟩
    unfold I Y
    rw [card_product,a,b,card_sdiff_of_subset sub,card_erase_of_mem hx,c]
    omega
  have avail (y) (hy : y ∈ Y) :
      ∃ p ∈ I, y ∈ p.1 ∩ p.2 := by
    obtain ⟨e,out⟩ := mem_sdiff.mp hy
    obtain ⟨ne,h⟩ := mem_erase.mp e
    have z : y ∈ S.biUnion id := cov.symm ▸ mem_erase.mpr ⟨ne,rs h⟩
    obtain ⟨l,hl,yl⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp z
    have a : l ∉ S := fun u => out (mem_biUnion.mpr ⟨l,mem_inter.mpr ⟨u,hl⟩,yl⟩)
    have b : t ∉ R := fun u => out (mem_biUnion.mpr ⟨t,mem_inter.mpr ⟨ht,u⟩,yt⟩)
    exact ⟨(l,t),mem_product.mpr ⟨mem_sdiff.mpr ⟨hl,a⟩,mem_sdiff.mpr ⟨ht,b⟩⟩,
      mem_inter.mpr ⟨yl,yt⟩⟩
  let T := fun y => I.filter fun p => y ∈ p.1 ∩ p.2
  have non (y) (hy : y ∈ Y) : 1 ≤ (T y).card := by
    obtain ⟨p,hp,h⟩ := avail y hy
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,h⟩⟩
  let U := fun p : Finset α × Finset α => Y.filter fun y => y ∈ p.1 ∩ p.2
  have bound (p) (hp : p ∈ I) : (U p).card ≤ 1 := by
    obtain ⟨hr,hs⟩ := mem_product.mp hp
    apply le_trans _ (meet p.1 (mem_sdiff.mp hr).1 p.2 (mem_sdiff.mp hs).1
      (fun e => (mem_sdiff.mp hr).2 (e.symm ▸ (mem_sdiff.mp hs).1)))
    exact card_le_card fun _ h => (mem_filter.mp h).2
  have eq : (∑ y ∈ Y, (T y).card) = ∑ p ∈ I, (U p).card := by
    simp only [T,U,card_filter]
    rw [sum_comm]
  have a := sum_le_sum non
  have b := sum_le_sum bound
  rw [← card_eq_sum_ones] at a b
  have one (y) (hy : y ∈ Y) : (T y).card = 1 := by
    symm
    exact (sum_eq_sum_iff_of_le non).mp (by rw [← card_eq_sum_ones]; omega) y hy
  have full (p) (hp : p ∈ I) : (U p).card = 1 :=
    (sum_eq_sum_iff_of_le bound).mp (by rw [← card_eq_sum_ones]; omega) p hp
  intro l hl t ht
  have cell : (l,t) ∈ I := mem_product.mpr ⟨hl,ht⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (U (l,t)).card by rw [full (l,t) cell]; decide)
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  have out := (mem_sdiff.mp hy).2
  have chosen : (l,t) ∈ T y := mem_filter.mpr ⟨cell,h⟩
  have uniq := card_le_one.mp (one y hy).le
  obtain ⟨yl,yt⟩ := mem_inter.mp h
  refine ⟨y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨yl,yt⟩,out⟩,?_,?_⟩
  · ext m
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,ym⟩
      have ns : m ∉ S := fun u => out (mem_biUnion.mpr ⟨m,mem_inter.mpr ⟨u,hm⟩,ym⟩)
      have f : (m,t) ∈ T y := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hm,ns⟩,ht⟩,mem_inter.mpr ⟨ym,yt⟩⟩
      exact congrArg Prod.fst (uniq _ f _ chosen)
    · rintro rfl
      exact ⟨(mem_sdiff.mp hl).1,yl⟩
  · ext m
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,ym⟩
      have nr : m ∉ R := fun u => out (mem_biUnion.mpr ⟨m,mem_inter.mpr ⟨hm,u⟩,ym⟩)
      have f : (l,m) ∈ T y := mem_filter.mpr
        ⟨mem_product.mpr ⟨hl,mem_sdiff.mpr ⟨hm,nr⟩⟩,mem_inter.mpr ⟨yl,ym⟩⟩
      exact congrArg Prod.snd (uniq _ f _ chosen)
    · rintro rfl
      exact ⟨(mem_sdiff.mp ht).1,yt⟩

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line X l → l.card ≤ 7) →
    (∀ a b c, line X a → line X b → line X c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line X l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 1 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, IsGC 2 (M R) ∧ (∀ l, line X l → (l ∩ M R).card ≤ 3) ∧
        (let T := (M R).powerset.filter fun l => line (M R) l ∧ l.card = 3
         3 ≤ T.card ∧ T.card ≤ 4) ∧
        ∀ x ∈ M R, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
          (∀ l ∈ S, line X l) → S.biUnion id = X.erase x → R ⊆ S) →
      (∀ R ∈ G, ∀ x ∈ R.biUnion id, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
        (∀ l ∈ S, line X l) → S.biUnion id = X.erase x →
        let P := (S ∩ R).biUnion id
        let k := (S ∩ R).card
        k ≤ 2 ∧ (k = 2 → P.card = 14) ∧
        (P.card + (5-k)*(7-k) = 29 → ∀ l ∈ R \ S, ∀ t ∈ S \ R,
          ∃ y ∈ (l ∩ t) \ P, (R.filter fun m => y ∈ m) = {l} ∧ (S.filter fun m => y ∈ m) = {t})) →
      let Z := X \ G.biUnion M
      Z.card = 30 →
      (∀ l, line X l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) → False

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line X l → l.card ≤ 7) →
    (∀ a b c, line X a → line X b → line X c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line X l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 2 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, IsGC 2 (M R) ∧ (∀ l, line X l → (l ∩ M R).card ≤ 3) ∧
        (let T := (M R).powerset.filter fun l => line (M R) l ∧ l.card = 3
         3 ≤ T.card ∧ T.card ≤ 4) ∧
        ∀ x ∈ M R, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
          (∀ l ∈ S, line X l) → S.biUnion id = X.erase x → R ⊆ S) →
      (∀ R ∈ G, ∀ x ∈ R.biUnion id, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
        (∀ l ∈ S, line X l) → S.biUnion id = X.erase x →
        let P := (S ∩ R).biUnion id
        let k := (S ∩ R).card
        k ≤ 2 ∧ (k = 2 → P.card = 14) ∧
        (P.card + (5-k)*(7-k) = 29 → ∀ l ∈ R \ S, ∀ t ∈ S \ R,
          ∃ y ∈ (l ∩ t) \ P, (R.filter fun m => y ∈ m) = {l} ∧ (S.filter fun m => y ∈ m) = {t})) →
      let Z := X \ G.biUnion M
      Z.card = 24 →
      (∀ l, line X l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
        (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
        (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1) → False

def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line X l → l.card ≤ 7) →
    (∀ a b c, line X a → line X b → line X c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line X l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 3 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, IsGC 2 (M R) ∧ (∀ l, line X l → (l ∩ M R).card ≤ 3) ∧
        (let T := (M R).powerset.filter fun l => line (M R) l ∧ l.card = 3
         3 ≤ T.card ∧ T.card ≤ 4) ∧
        ∀ x ∈ M R, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
          (∀ l ∈ S, line X l) → S.biUnion id = X.erase x → R ⊆ S) →
      (∀ R ∈ G, ∀ x ∈ R.biUnion id, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
        (∀ l ∈ S, line X l) → S.biUnion id = X.erase x →
        let P := (S ∩ R).biUnion id
        let k := (S ∩ R).card
        k ≤ 2 ∧ (k = 2 → P.card = 14) ∧
        (P.card + (5-k)*(7-k) = 29 → ∀ l ∈ R \ S, ∀ t ∈ S \ R,
          ∃ y ∈ (l ∩ t) \ P, (R.filter fun m => y ∈ m) = {l} ∧ (S.filter fun m => y ∈ m) = {t})) →
      let Z := X \ G.biUnion M
      Z.card = 18 →
      (∀ l, line X l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
        (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
        (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1) →
      (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 93 →
      (∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 32) → False

def H4 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line X l → l.card ≤ 7) →
    (∀ a b c, line X a → line X b → line X c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line X l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 4 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, IsGC 2 (M R) ∧ (∀ l, line X l → (l ∩ M R).card ≤ 3) ∧
        (let T := (M R).powerset.filter fun l => line (M R) l ∧ l.card = 3
         3 ≤ T.card ∧ T.card ≤ 4) ∧
        ∀ x ∈ M R, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
          (∀ l ∈ S, line X l) → S.biUnion id = X.erase x → R ⊆ S) →
      (∀ R ∈ G, ∀ x ∈ R.biUnion id, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
        (∀ l ∈ S, line X l) → S.biUnion id = X.erase x →
        let P := (S ∩ R).biUnion id
        let k := (S ∩ R).card
        k ≤ 2 ∧ (k = 2 → P.card = 14) ∧
        (P.card + (5-k)*(7-k) = 29 → ∀ l ∈ R \ S, ∀ t ∈ S \ R,
          ∃ y ∈ (l ∩ t) \ P, (R.filter fun m => y ∈ m) = {l} ∧ (S.filter fun m => y ∈ m) = {t})) →
      let Z := X \ G.biUnion M
      Z.card = 12 →
      (∀ l, line X l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
        (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
        (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1) →
      (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 123 →
      (∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 31) → False

section
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 X gc cap flat line four full G all low high priv sep
  have upper : ∀ l, line l → l.card ≤ 7 := by
    rintro l ⟨u,hu,rfl⟩
    exact cap _ _ _ hu
  have nt : ∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c := by
    rintro a b c ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ ⟨D,hD,rfl⟩ ea eb ec ab ac bc
    apply flat
    refine ⟨![A,B,D], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hA
      · exact hB
      · exact hD
    · intro i
      fin_cases i
      · exact ea
      · exact eb
      · exact ec
    · intro i j diff p hp u v
      let L := fun t : ℝ × ℝ × ℝ => X.filter fun p => t.1*p.1 + t.2.1*p.2 + t.2.2 = 0
      have dis : Disjoint (L (![A,B,D] i)) (L (![A,B,D] j)) := by
        fin_cases i <;> fin_cases j
        · exact (diff rfl).elim
        · exact ab
        · exact ac
        · exact ab.symm
        · exact (diff rfl).elim
        · exact bc
        · exact ac.symm
        · exact bc.symm
        · exact (diff rfl).elim
      exact disjoint_left.mp dis (mem_filter.mpr ⟨hp,u⟩) (mem_filter.mpr ⟨hp,v⟩)
  have ls : ∀ l, line l → l ⊆ X := by
    rintro l ⟨u,_,rfl⟩
    exact filter_subset _ _
  have meet : ∀ l t, line l → line t → l ≠ t → (l ∩ t).card ≤ 1 := by
    rintro l t ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ne
    apply card_le_one.mpr
    intro x hx y hy
    by_contra dif
    simp only [mem_inter, mem_filter] at hx hy
    apply ne
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ =>
      ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := u) (v := v) (z := z)
        hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
       OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := v) (v := u) (z := z)
        hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
  have lines : ∀ R ∈ G, ∀ l ∈ R, line l := fun R hr => ((all R).mp hr).1
  have w : ∀ R ∈ G, R.card = 5 := fun R hr => ((all R).mp hr).2.1
  have c : ∀ R ∈ G, (R.biUnion id).card = 30 := fun R hr => ((all R).mp hr).2.2
  have sub : ∀ R ∈ G, R.biUnion id ⊆ X := by
    intro R hr x hx
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp hx
    exact ls l (lines R hr l hl) h
  have apart (R) (hr : R ∈ G) (Q) (hq : Q ∈ G) (ne : R ≠ Q) := (sep R hr Q hq ne).2
  have between : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → ∀ l ∈ R, ∀ t ∈ Q, (l ∩ t).card ≤ 1 := by
    intro R hr Q hq ne l hl t ht
    apply meet l t (lines R hr l hl) (lines Q hq t ht)
    rintro rfl
    exact disjoint_left.mp (sep R hr Q hq ne).1 hl ht
  have missed (R) (hr : R ∈ G) := residual gc R (w R hr) (c R hr) (lines R hr) (by
    intro l hl
    have e : 5 ≤ l.card := (priv R hr l hl).trans (card_le_card sdiff_subset)
    exact card_pos.mp (by omega))
  have small (R) (hr : R ∈ G) (x) (hx : x ∈ R.biUnion id) (S : Finset (Finset (ℝ × ℝ)))
      (s : S.card = 7) (sl : ∀ l ∈ S, line l) (cov : S.biUnion id = X.erase x) :=
    restriction (w R hr) (c R hr) hx s cov
      (fun l hl => upper l (lines R hr l hl))
      (fun B br => four B (fun l hl => lines R hr l (br hl)))
      (fun a ha b hb d hd => nt a b d (lines R hr a ha) (lines R hr b hb) (lines R hr d hd))
      (fun l hl t ht => meet l t (lines R hr l hl) (sl t ht)) (sub R hr)
  have reuse (R) (hr : R ∈ G) (x) (hx : x ∈ R.biUnion id) (S : Finset (Finset (ℝ × ℝ)))
      (s : S.card = 7) (sl : ∀ l ∈ S, line l) (cov : S.biUnion id = X.erase x) :=
    And.intro (small R hr x hx S s sl cov).1 (And.intro (small R hr x hx S s sl cov).2
      (rectangle (w R hr) (c R hr) hx s cov
        (fun l hl t ht => meet l t (lines R hr l hl) (sl t ht)) (sub R hr)))
  obtain ⟨cz,bound⟩ := core gc.1 sub w c apart
  have lim (l) (h : line l) := bound l (ls l h) (by
    intro R hr non t ht
    apply meet l t h (lines R hr t ht)
    rintro rfl
    exact non ht)
  have pair (R) (hr : R ∈ G) (Q) (hq : Q ∈ G) (ne : R ≠ Q) :=
    cross gc.1 (sub R hr) (sub Q hq) (w R hr) (w Q hq) (c R hr) (c Q hq)
      (apart R hr Q hq ne) (between R hr Q hq ne)
  by_cases k1 : G.card = 1
  · exact h1 X gc upper nt four G k1 all priv sep missed reuse (by omega) lim
  by_cases k2 : G.card = 2
  · exact h2 X gc upper nt four G k2 all priv sep missed reuse (by omega) lim pair
  obtain ⟨tot,each⟩ := budget gc.1 sub w c apart between (by omega)
  by_cases k3 : G.card = 3
  · rw [k3] at tot
    refine h3 X gc upper nt four G k3 all priv sep missed reuse (by omega) lim pair tot ?_
    intro R hr
    have := each R hr
    omega
  have k4 : G.card = 4 := by omega
  rw [k4] at tot
  refine h4 X gc upper nt four G k4 all priv sep missed reuse (by omega) lim pair tot ?_
  intro R hr
  have := each R hr
  omega

end

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1
