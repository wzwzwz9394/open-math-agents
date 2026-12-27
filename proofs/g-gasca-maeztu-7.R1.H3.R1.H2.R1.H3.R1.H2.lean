import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @thesky1231 with OpenAI Codex assistance (GC7 and the final proof).
-- The earlier interpolation results are due to @drdedge, credited at each extract.
-- SPDX-License-Identifier: Apache-2.0

/-!
# Concurrent disjoint seven-node carriers with three residual five-node lines

The proof uses the interpolation, exchange, unmarked-line and counting lemmas
of @drdedge from the sibling reduction. Exact source ranges precede those
sections. They concern arbitrary disjoint carriers with the seven-node cap.

The argument for this step begins in namespace GC7. It constructs the
residual degree-four lattice by elementary incidence geometry, excludes the
level-three join by Pappus, bounds usage of a three-private-node transversal
by quadratic interpolation, and uses order on the additive carrier chart.
Nine projection equations and the private-node contacts give four cases.
Each of their nine branches is closed by an integer polynomial identity.
The result applies only to H2 of this reduction.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1.H1.lean#L21-L1571 (via LTS Wiki)
-- Credit: @drdedge
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
theorem cover_eq {X : Finset Point} {x : Point} {L : Fin 7 → Equation}
    (cover : ∀ p ∈ X, (∃ i, through (L i) p) ↔ p ≠ x) :
    (univ.biUnion fun i => lineSet X (L i)) = X.erase x := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, lineSet, mem_filter, mem_erase]
  constructor
  · rintro ⟨i, hp, hi⟩
    exact ⟨(cover p hp).mp ⟨i, hi⟩, hp⟩
  · rintro ⟨hne, hp⟩
    obtain ⟨i, hi⟩ := (cover p hp).mpr hne
    exact ⟨i, hp, hi⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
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
theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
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
theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem interpolation_inj {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
theorem vanishing_zero {n : ℕ} {A : Finset Point} (h : IsGC n A) (f : Curve)
    (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
  let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d : ℕ) (A : Finset Point) (h : A.card < (d+2)*(d+1)/2) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem off_curve {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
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
theorem curve_capacity {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2 := by
  rw [← h.1, ← card_filter_add_card_filter_not (s := A) (fun p => valAt p f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _
theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
theorem union_capacity {n : ℕ} {A : Finset Point} (h : IsGC n A)
    {ι : Type} (s : Finset ι) (L : ι → Equation)
    (good : ∀ i ∈ s, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e : s.card ≤ n) :
    (s.biUnion fun i => lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2 ≤ (n+2)*(n+1)/2 := by
  let f := ∏ i ∈ s, form (L i)
  have nn : f ≠ 0 := prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree : f.totalDegree ≤ s.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  obtain ⟨ha, z⟩ := mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha, ?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)
theorem exclusive_nodes {A : Finset Point} (h : IsGC 7 A)
    {x : Point} (hx : x ∈ A) {L : Fin 7 → Equation}
    (good : ∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov : ∀ y ∈ A, (∃ i, through (L i) y) ↔ y ≠ x)
    (i : Fin 7) :
    2 ≤ ((lineSet A (L i)) \ ((univ.erase i).biUnion fun j => lineSet A (L j))).card := by
  let B := (univ.erase i).biUnion fun j => lineSet A (L j)
  have en : (univ.erase i).card = 6 := by simp
  have p := union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b : B.card ≤ 33 := by unfold B; omega
  have ss : B ⊆ A.erase x := by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q : (A.erase x) \ B ⊆ lineSet A (L i) \ B := by
    intro y hy
    obtain ⟨he, no⟩ := mem_sdiff.mp hy
    obtain ⟨ne, ha⟩ := mem_erase.mp he
    obtain ⟨j,z⟩ := (cov y ha).mpr ne
    have ji : j = i := by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨a, mem_univ _⟩, mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩, no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss, card_erase_of_mem hx, h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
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
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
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
def IsCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x
theorem cover_as_sets {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A)
    {L : Fin 7 → Equation} (good : ∀ i, proper (L i))
    (cov : ∀ p ∈ A, (∃ i, through (L i) p) ↔ p ≠ x) :
    IsCover A x (univ.image (fun i => lineSet A (L i))) := by
  have inj : Function.Injective (fun i => lineSet A (L i)) := by
    intro i j eq
    change lineSet A (L i) = lineSet A (L j) at eq
    by_contra diff
    have cap := exclusive_nodes h hx good cov i
    have sub : lineSet A (L i) ⊆ ((univ.erase i).biUnion fun k => lineSet A (L k)) := by
      exact fun a ha => mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩, eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp, ?_, ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov
theorem obtain_cover {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A) :
    ∃ S, IsCover A x S := by
  obtain ⟨L,good,cov⟩ := h.2 x hx
  exact ⟨_,cover_as_sets (L := L) h hx good cov⟩
def users (A : Finset Point) (S : Point → Finset (Finset Point)) (l : Finset Point) :=
  A.filter fun y => l ∈ S y
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem irreducible_crossing {u : Equation} {p q : Point}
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
private theorem cp_factor {F : Curve} (hp : Prime F) {ι : Type} (s : Finset ι)
    (g : ι → Curve) (hd : F ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, F ∣ g i := by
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
private theorem cp_through {u v : Equation} (d : form u ∣ form v) {p : Point}
    (h : through u p) : through v p := by
  have a := (form_through _ _).mpr h
  have b := map_dvd (valAt p) d
  rw [a, zero_dvd_iff] at b
  exact (form_through _ _).mp b
theorem trace_factor {X : Finset Point} {u : Equation} {x : Point}
    (hu : (lineSet X u).Nonempty) (hx : ¬ through u x)
    {n : ℕ} {L : Fin n → Equation} (hL : ∀ j, ¬ through (L j) x)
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
noncomputable def offCarriers {s : ℕ} (X : Finset Point) (Q : Fin s → Equation) :=
  X \ univ.biUnion (fun i => lineSet X (Q i))
theorem mem_offCarriers {s : ℕ} {X : Finset Point} {Q : Fin s → Equation} {x : Point} :
    x ∈ offCarriers X Q ↔ x ∈ X ∧ ∀ i, ¬ through (Q i) x := by
  simp only [offCarriers, mem_sdiff, mem_biUnion, mem_univ, true_and, lineSet, mem_filter,
    not_exists]
  apply and_congr_right
  intro h
  simp [h]
theorem remove_trace_factors {s n : ℕ} {X : Finset Point} {Q : Fin s → Equation}
    (hdis : Function.Injective fun i => lineSet X (Q i))
    {x : Point} {L : Fin n → Equation} (good : ∀ j, (L j).1 ≠ 0 ∨ (L j).2.1 ≠ 0)
    (cover : ∀ p ∈ X, (∃ j, through (L j) p) ↔ p ≠ x)
    (hh : ∀ i, ∃ j, lineSet X (L j) = lineSet X (Q i)) :
    ∃ R : Fin (n-s) → Equation, (∀ i, (R i).1 ≠ 0 ∨ (R i).2.1 ≠ 0) ∧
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
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
private theorem cp_degree {n : ℕ} (L : Fin n → Equation) :
    (∏ i, form (L i)).totalDegree ≤ n := by
  refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
  simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => form_degree (L i)))
private theorem cp_zero {n : ℕ} {L : Fin n → Equation} {y : Point}
    (h : ∃ i, through (L i) y) : valAt y (∏ i, form (L i)) = 0 := by
  obtain ⟨i,hi⟩ := h
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
theorem gc_separator_multiple {X : Finset Point} {n : ℕ} (h : IsGC n X)
    {x : Point} {P F : Curve} (hp : P.totalDegree ≤ n) (hf : F.totalDegree ≤ n)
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
theorem gc_complement {X : Finset Point} {n s : ℕ} (h : IsGC n X) (hs : s ≤ n)
    (Q : Fin s → Equation) (hne : ∀ i, (lineSet X (Q i)).Nonempty)
    (hdis : Function.Injective fun i => lineSet X (Q i))
    (hcard : (offCarriers X Q).card = (n-s+2)*(n-s+1)/2) :
    IsGC (n-s) (offCarriers X Q) := by
  refine ⟨hcard, ?_⟩
  intro x hx
  obtain ⟨hxX,havoid⟩ := mem_offCarriers.mp hx
  obtain ⟨L,good,cov⟩ := h.2 x hxX
  have cover : ∀ y ∈ X, (∃ i, through (L i) y) ↔ y ≠ x := cov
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
  apply remove_trace_factors hdis good cover
  intro i
  apply trace_factor (hne i) (havoid i) non
  have di : form (Q i) ∣ B :=
    dvd_prod_of_mem (fun j => form (Q j)) (mem_univ i)
  exact (dvd_mul_of_dvd_left di T).trans dv
theorem gc4_of_three_sevens {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (h7 : ∀ i, (lineSet X (Q i)).card = 7)
    (hd : ∀ i j, i ≠ j → Disjoint (lineSet X (Q i)) (lineSet X (Q j))) :
    IsGC 4 (offCarriers X Q) := by
  have hne : ∀ i, (lineSet X (Q i)).Nonempty := by
    intro i
    exact card_pos.mp (by rw [h7]; decide)
  have inj : Function.Injective fun i => lineSet X (Q i) := by
    intro i j e
    by_contra n
    obtain ⟨z,hz⟩ := hne i
    change lineSet X (Q i) = lineSet X (Q j) at e
    exact disjoint_left.mp (hd i j n) hz (e ▸ hz)
  apply gc_complement h (by decide : 3 ≤ 7) Q hne inj
  have sub : univ.biUnion (fun i => lineSet X (Q i)) ⊆ X := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hi).1
  unfold offCarriers
  rw [card_sdiff_of_subset sub, card_biUnion (fun i _ j _ ne => hd i j ne), h.1]
  norm_num [h7]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
theorem no_four_disjoint_sevens {X : Finset Point} (h : IsGC 7 X)
    (Q : Fin 4 → Equation) (g : ∀ i, proper (Q i))
    (h7 : ∀ i, (lineSet X (Q i)).card = 7)
    (hd : ∀ i j, i ≠ j → Disjoint (lineSet X (Q i)) (lineSet X (Q j))) :
    False := by
  have e := union_capacity h univ Q (fun i _ => g i) (by simp)
  rw [card_biUnion (fun i _ j _ ne => hd i j ne)] at e
  norm_num [h7] at e
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def Separates (d : ℕ) (Y : Finset Point) (x : Point) (G : Curve) : Prop :=
  G.totalDegree ≤ d ∧ valAt x G ≠ 0 ∧ ∀ y ∈ Y, y ≠ x → valAt y G = 0
def CanSep (d : ℕ) (Y : Finset Point) (x : Point) : Prop :=
  ∃ G, Separates d Y x G
theorem interpolate_users {Y : Finset Point} {d : ℕ} (g : ↥Y → ℝ)
    (h : ∀ x : ↥Y, g x ≠ 0 → CanSep d Y x.val) :
    ∃ G : DSpace d, samples Y d G = g := by
  have step (x : ↥Y) : ∃ G : DSpace d, ∀ y : ↥Y,
      samples Y d G y = if y = x then g x else 0 := by
    by_cases e : g x = 0
    · exact ⟨0, fun y => by simp [e]⟩
    obtain ⟨P, hp, hx, hz⟩ := h x e
    refine ⟨⟨(g x / valAt x.val P) • P, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans hp)⟩, ?_⟩
    intro y
    change valAt y.val ((g x / valAt x.val P) • P) = _
    rw [map_smul, smul_eq_mul]
    split_ifs with he
    · subst y
      exact div_mul_cancel₀ _ hx
    · rw [hz y.val y.property (fun ee => he (Subtype.ext ee)),mul_zero]
  choose G hG using step
  refine ⟨∑ x, G x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply,hG]
  simp
theorem exists_nonuser {Y : Finset Point} {d : ℕ}
    (hcard : (d+2)*(d+1)/2 < Y.card) : ∃ x ∈ Y, ¬ CanSep d Y x := by
  by_contra! hh
  have hs : Function.Surjective (samples Y d) :=
    fun g => interpolate_users g (fun x _ => hh _ x.property)
  have : Module.Finite ℝ (DSpace d) := Module.finite_of_finrank_pos (by
    rw [dim_space]
    apply Nat.div_pos _ (by decide : 0 < 2)
    nlinarith)
  have le := LinearMap.finrank_le_finrank_of_surjective hs
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at le
  exact hcard.not_ge le
theorem second_nonuser {Y : Finset Point} {d : ℕ} {x : Point}
    (hx : x ∈ Y) (hn : ¬ CanSep d Y x) {G : Curve} (hd : G.totalDegree ≤ d)
    (hxG : valAt x G ≠ 0) :
    ∃ y ∈ Y, y ≠ x ∧ ¬ CanSep d Y y ∧ valAt y G ≠ 0 := by
  by_contra! hc
  let g : ↥Y → ℝ := fun y => if y.val = x then 0 else valAt y.val G
  have hc' (y : ↥Y) (hy : g y ≠ 0) : CanSep d Y y.val := by
    by_cases he : y.val = x
    · exact (hy (if_pos he)).elim
    by_contra hu
    apply hy
    exact (if_neg he).trans (hc y.val y.property he hu)
  obtain ⟨F,hF⟩ := interpolate_users g hc'
  have e (y : Point) (hy : y ∈ Y) : valAt y F.val = if y = x then 0 else valAt y G :=
    congrFun hF ⟨y,hy⟩
  apply hn
  refine ⟨G-F.val,(totalDegree_sub ..).trans (max_le hd
    ((mem_restrictTotalDegree _ _ _).mp F.property)),?_,?_⟩
  · rw [map_sub,e x hx,if_pos rfl,sub_zero]
    exact hxG
  intro y hy ne
  rw [map_sub,e y hy,if_neg ne,sub_self]
theorem pair_curve {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q : Point} (hp : p ∈ Y) (hq : q ∈ Y) (ne : q ≠ p)
    (hu : ¬ CanSep d Y q) :
    ∃ T : Curve, T.totalDegree ≤ d ∧ valAt p T ≠ 0 ∧
      ∀ z ∈ Y, z ≠ p → z ≠ q → valAt z T = 0 := by
  have hsize : ((Y.erase p).erase q).card < (d+2)*(d+1)/2 := by
    have qq := mem_erase.mpr ⟨ne,hq⟩
    have pos := card_pos.mpr ⟨q,qq⟩
    rw [card_erase_of_mem hp] at pos
    rw [card_erase_of_mem qq, card_erase_of_mem hp]
    omega
  obtain ⟨T, hn, hd, hz⟩ := small_vanishing d _ hsize
  have zT (z : Point) (hzy : z ∈ Y) (np : z ≠ p) (nq : z ≠ q) : valAt z T = 0 :=
    hz z (mem_erase.mpr ⟨nq,mem_erase.mpr ⟨np,hzy⟩⟩)
  refine ⟨T,hd,?_,zT⟩
  intro ep
  have eq : valAt q T = 0 := by
    by_contra eq
    apply hu
    refine ⟨T,hd,eq,?_⟩
    intro z hzy nq
    by_cases np : z = p
    · subst z; exact ep
    exact zT z hzy np nq
  apply mul_ne_zero nf hn
  apply vanishing_zero h
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left hd _).trans df)
  intro z hzx
  rw [map_mul]
  by_cases e : valAt z F = 0
  · rw [e,zero_mul]
  apply mul_eq_zero_of_right
  by_cases np : z = p
  · subst z; exact ep
  by_cases nq : z = q
  · subst z; exact eq
  exact zT z ((hy z).mpr ⟨hzx,e⟩) np nq
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem line_separates_two {p q : Point} (ne : q ≠ p) :
    ∃ L : Curve, L.totalDegree ≤ 1 ∧ valAt q L = 0 ∧ valAt p L ≠ 0 := by
  by_cases eq : q.1 = p.1
  · have e : p.2 ≠ q.2 := fun h => ne (Prod.ext eq h.symm)
    refine ⟨form (0,1,-q.2),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
    · simp [through]
    simpa only [through,zero_mul,one_mul,zero_add,← sub_eq_add_neg] using sub_ne_zero.mpr e
  refine ⟨form (1,0,-q.1),form_degree _,(form_through ..).mpr ?_,mt (form_through ..).mp ?_⟩
  · simp [through]
  simpa only [through,zero_mul,one_mul,add_zero,← sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm eq)
theorem divisor_of_pair {X : Finset Point} {n : ℕ} {Z A B G : Curve} {p q : Point}
    (h : IsGC n X) (ha : Separates n X p A) (hb : Separates n X q B)
    (da : Z ∣ A) (db : Z ∣ B) (dg : G.totalDegree ≤ n)
    (zg : ∀ y ∈ X, y ≠ p → y ≠ q → valAt y G = 0) :
    Z ∣ G := by
  let c := valAt p G / valAt p A
  have dg' : (G - C c * A).totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le dg ?_)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have nb : B ≠ 0 := fun e => hb.2.1 (by rw [e,map_zero])
  have zz : ∀ y ∈ X, y ≠ q → valAt y (G - C c * A) = 0 := by
    intro y hy nq
    rw [map_sub, map_mul, show valAt y (C c) = c by simp [valAt]]
    by_cases np : y = p
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [zg y hy np nq, ha.2.2 y hy np, mul_zero, sub_self]
  have dvd := db.trans (gc_separator_multiple h dg' hb.1 nb zz hb.2.2)
  have plus := dvd_add dvd (dvd_mul_of_dvd_right da (C c))
  rwa [sub_add_cancel] at plus
private theorem lin_prime {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro a ha
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext i; simpa [z] using ha i
  simp [e] at h
theorem common_linear_factor {X Y : Finset Point} {n d : ℕ} {F Z : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1) (dz : Z.totalDegree = 1)
    (common : ∀ x ∈ Y, ¬ CanSep d Y x → ∃ A, Separates n X x A ∧ Z ∣ A) :
    Z ∣ F := by
  by_contra nd
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := d) (by omega)
  obtain ⟨q,hq,ne,nq,_⟩ := second_nonuser hp np (G := 1) (by simp) (by simp)
  obtain ⟨A,hA,dA⟩ := common p hp np
  obtain ⟨B,hB,dB⟩ := common q hq nq
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne nq
  have dft : (F*T).totalDegree ≤ n :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
  have zft (y : Point) (yx : y ∈ X) (np' : y ≠ p) (nq' : y ≠ q) :
      valAt y (F*T) = 0 := by
    rw [map_mul]
    by_cases e : valAt y F = 0
    · rw [e,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,e⟩) np' nq',mul_zero]
  have div := divisor_of_pair h hA hB dA dB dft zft
  obtain ⟨U,rfl⟩ := ((lin_prime dz).dvd_mul.mp div).resolve_left nd
  have nz : Z*U ≠ 0 := fun e => nt (by rw [e,map_zero])
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),dz] at dt
  obtain ⟨L,dl,ql,pl⟩ := line_separates_two ne
  have deg : (L*U).totalDegree ≤ d := (totalDegree_mul ..).trans
    ((Nat.add_le_add_right dl _).trans dt)
  rw [map_mul] at nt
  have pn : valAt p (L*U) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero pl (right_ne_zero_of_mul nt)
  obtain ⟨r,hr,rp,nr,rl⟩ := second_nonuser hp np deg pn
  have rq : r ≠ q := by
    rintro rfl
    exact rl (by rw [map_mul,ql,zero_mul])
  obtain ⟨D,hD,dD⟩ := common r hr nr
  have ez := zt r hr rp rq
  rw [map_mul] at ez rl
  have zr := (mul_eq_zero.mp ez).resolve_right (right_ne_zero_of_mul rl)
  have zD := map_dvd (valAt r) dD
  rw [zr, zero_dvd_iff] at zD
  exact hD.2.1 zD
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
def jet (u : Equation) (z : Point) (P : Curve) : ℝ :=
  u.2.1 * valAt z (pderiv 0 P) - u.1 * valAt z (pderiv 1 P)
theorem jet_mul (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P*Q) = jet u z P * valAt z Q + valAt z P * jet u z Q := by
  unfold jet
  simp only [pderiv_mul,map_add,map_mul]
  ring
theorem jet_sub (u : Equation) (z : Point) (P Q : Curve) :
    jet u z (P-Q) = jet u z P - jet u z Q := by
  unfold jet
  simp only [map_sub]
  ring
theorem jet_form (u v : Equation) (z : Point) :
    jet u z (form v) = u.2.1 * v.1 - u.1 * v.2.1 := by
  simp [jet,form,pderiv_X,valAt]
theorem jet_scalar (u : Equation) (z : Point) (c : ℝ) (P : Curve) :
    jet u z (C c * P) = c * jet u z P := by
  simp only [jet,pderiv_C_mul,map_mul,show valAt z (C c) = c by simp [valAt]]
  ring
theorem line_dvd_form {u v : Equation} {z : Point}
    (hg : proper u) (hu : through u z) (hv : through v z)
    (hd : u.2.1 * v.1 - u.1 * v.2.1 = 0) :
    form u ∣ form v := by
  have ex : ∃ c : ℝ, v.1 = c*u.1 ∧ v.2.1 = c*u.2.1 := by
    rcases hg with h|h
    · refine ⟨v.1/u.1,(div_mul_cancel₀ _ h).symm,?_⟩
      field_simp
      nlinarith
    refine ⟨v.2.1/u.2.1,?_,(div_mul_cancel₀ _ h).symm⟩
    field_simp
    nlinarith
  obtain ⟨c,a,b⟩ := ex
  have e : v.2.2 = c*u.2.2 := by
    unfold through at hu hv
    rw [a,b] at hv
    linear_combination hv - c*hu
  refine ⟨C c, ?_⟩
  unfold form
  rw [a,b,e,map_mul,map_mul,map_mul]
  ring
theorem nonuser_jet {X Y : Finset Point} {n d : ℕ} {F : Curve}
    (h : IsGC n X) (nf : F ≠ 0) (df : F.totalDegree + d ≤ n)
    (hy : ∀ z, z ∈ Y ↔ z ∈ X ∧ valAt z F ≠ 0)
    (hc : Y.card = (d+2)*(d+1)/2 + 1)
    {p q z : Point} {u : Equation} {A B : Curve}
    (hp : p ∈ Y) (hq : q ∈ Y) (ne : p ≠ q) (np : ¬ CanSep d Y p) (nq : ¬ CanSep d Y q)
    (ha : Separates n X p A) (hb : Separates n X q B)
    (fz : valAt z F = 0) (jf : jet u z F = 0) (ja : jet u z A = 0) :
    jet u z B = 0 := by
  obtain ⟨T,dt,nt,zt⟩ := pair_curve h nf df hy hc hp hq ne.symm nq
  let a := valAt p (F*T) / valAt p A
  let G := F*T - C a*A
  have gd : G.totalDegree ≤ n := by
    refine (totalDegree_sub ..).trans (max_le ?_ ?_)
    · exact (totalDegree_mul ..).trans ((Nat.add_le_add_left dt _).trans df)
    exact (totalDegree_mul ..).trans (by simpa using ha.1)
  have gz (y : Point) (yx : y ∈ X) (n : y ≠ q) : valAt y G = 0 := by
    unfold G
    rw [map_sub,map_mul (valAt y) (C a),show valAt y (C a) = a by simp [valAt]]
    by_cases e : y = p
    · subst y; exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha.2.1).symm
    rw [ha.2.2 y yx e,mul_zero,sub_zero,map_mul]
    by_cases yy : valAt y F = 0
    · rw [yy,zero_mul]
    rw [zt y ((hy y).mpr ⟨yx,yy⟩) e n,mul_zero]
  have ng : valAt q G ≠ 0 := by
    unfold G
    rw [map_sub,map_mul (valAt q) (C a),ha.2.2 _ ((hy q).mp hq).1 ne.symm,mul_zero,
      sub_zero,map_mul]
    apply mul_ne_zero ((hy q).mp hq).2
    intro eq
    apply np
    refine ⟨T,dt,nt,?_⟩
    intro y yy ee
    by_cases e : y = q
    · subst y; exact eq
    exact zt y yy ee e
  let b := valAt q B / valAt q G
  have eq : B = C b * G := by
    refine sub_eq_zero.mp (vanishing_zero h _ ?_ ?_)
    · refine (totalDegree_sub ..).trans (max_le hb.1 ?_)
      exact (totalDegree_mul ..).trans (by simpa using gd)
    intro y yx
    rw [map_sub,map_mul,show valAt y (C b) = b by simp [valAt]]
    by_cases yy : y = q
    · subst y
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ng).symm
    rw [hb.2.2 y yx yy,gz y yx yy,mul_zero,sub_self]
  rw [eq,jet_scalar]
  unfold G
  rw [jet_sub,jet_mul,jet_scalar,jf,fz,ja]
  ring
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem sep_of_cover {Y : Finset Point} {n : ℕ} {p : Point} (hp : p ∈ Y)
    (L : Fin n → Equation) (cov : ∀ y ∈ Y, (∃ i, through (L i) y) ↔ y ≠ p) :
    Separates n Y p (∏ i, form (L i)) := by
  refine ⟨(totalDegree_finsetProd univ (fun i => form (L i))).trans ?_,?_,?_⟩
  · simpa using (sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => form_degree (L i)))
  · rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _ e
    exact ((cov p hp).mp ⟨i,(form_through ..).mp e⟩) rfl
  intro y hy ne
  obtain ⟨i,hi⟩ := (cov y hy).mpr ne
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) ((form_through ..).mpr hi)
theorem simple_hits {X : Finset Point} {u : Equation} {p : Point}
    (g : proper u) (hu : (lineSet X u).card = 7) (hp : ¬ through u p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p)
    (nom : ∀ j, lineSet X (L j) ≠ lineSet X u) :
    (∀ j, ∃ y ∈ lineSet X u, through (L j) y) ∧
    ∀ z ∈ lineSet X u, ∃! j, through (L j) z := by
  let S := lineSet X u
  have sel (y : ↥S) : ∃ j, through (L j) y.val := by
    obtain ⟨hy,huy⟩ := mem_filter.mp y.property
    apply (cover y.val hy).mpr
    rintro he
    exact hp (he ▸ huy)
  choose f hf using sel
  have one (j : Fin 7) (x y : ↥S) (a : through (L j) x.val) (b : through (L j) y.val) :
      x = y := by
    have h1 : IsLine X (lineSet X (L j)) := ⟨_,good j,rfl⟩
    have h2 : IsLine X S := ⟨_,g,rfl⟩
    have h := h1.overlap h2 (nom j)
    apply Subtype.ext
    exact card_le_one.mp h x.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp x.property).1,a⟩,x.property⟩) y.val
      (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp y.property).1,b⟩,y.property⟩)
  have inj : Function.Injective f := by
    intro x y hxy
    exact one (f x) x y (hf x) (by rw [hxy];exact hf y)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa [S] using hu⟩).2
  constructor
  · intro j
    obtain ⟨x,rfl⟩ := sur j
    exact ⟨x.val,x.property,hf x⟩
  intro z hz
  let t : ↥S := ⟨z,hz⟩
  refine ⟨f t,hf t,?_⟩
  intro j hj
  obtain ⟨x,rfl⟩ := sur j
  exact congrArg f (one (f x) x t (hf x) hj)
theorem nonuser_omits_carriers {X : Finset Point} (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {p : Point} (hp : p ∈ offCarriers X Q)
    (hn : ¬ CanSep 4 (offCarriers X Q) p)
    {L : Fin 7 → Equation} (good : ∀ j, proper (L j))
    (cover : ∀ y ∈ X, (∃ j, through (L j) y) ↔ y ≠ p) :
    ∀ i j, lineSet X (L j) ≠ lineSet X (Q i) := by
  let used (i : Fin 3) := ∃ j, lineSet X (L j) = lineSet X (Q i)
  have force (i k : Fin 3) (d : Disjoint (lineSet X (Q i)) (lineSet X (Q k)))
      (hk : used k) : used i := by
    by_contra hu
    have hits := (simple_hits (properQ i) (rich i) ((mem_offCarriers.mp hp).2 i)
      good cover (not_exists.mp hu)).1
    obtain ⟨j,hj⟩ := hk
    obtain ⟨y,hy,ly⟩ := hits j
    apply disjoint_left.mp d hy
    rw [← hj]
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,ly⟩
  intro i j he
  have h1 : used 1 := by
    by_cases e : i = 1
    · subst i; exact ⟨j,he⟩
    exact force 1 i (missing i e).symm ⟨j,he⟩
  have allused (k : Fin 3) : used k := by
    by_cases e : k = 1
    · subst k; exact h1
    exact force k 1 (missing k e) h1
  obtain ⟨R,_,cov⟩ := remove_trace_factors inj good cover allused
  exact hn ⟨_,sep_of_cover hp R cov⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem nonuser_tangent {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {z : Point} (hz : z ∈ lineSet X (Q 0)) {p : Point}
    (hp : p ∈ offCarriers X Q) (np : ¬ CanSep 4 (offCarriers X Q) p) :
    ∃ (u : Equation) (R : Curve), proper u ∧ through u z ∧
      (∀ i, lineSet X u ≠ lineSet X (Q i)) ∧ valAt z R ≠ 0 ∧
        Separates 7 X p (form u * R) := by
  obtain ⟨hpX,hpQ⟩ := mem_offCarriers.mp hp
  obtain ⟨L,good,cov⟩ := h.2 p hpX
  have nom := nonuser_omits_carriers Q properQ rich inj missing hp np good cov
  have uniq := (simple_hits (properQ 0) (rich 0) (hpQ 0) good cov (nom 0)).2 z hz
  obtain ⟨i,hi,hu⟩ := uniq
  let R := ∏ j ∈ univ.erase i, form (L j)
  refine ⟨L i,R,good i,hi,fun k => nom k i,?_,?_⟩
  · unfold R
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj e
    exact (mem_erase.mp hj).1 (hu j ((form_through ..).mp e))
  unfold R
  rw [mul_prod_erase _ (fun j => form (L j)) (mem_univ i)]
  exact sep_of_cover hpX L cov
theorem off_three_card {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1)))
    {z : Point} (h0 : z ∈ lineSet X (Q 0)) (h2 : z ∈ lineSet X (Q 2)) :
    (offCarriers X Q).card = 16 := by
  let A := lineSet X (Q 0)
  let B := lineSet X (Q 1)
  let D := lineSet X (Q 2)
  have U : univ.biUnion (fun i => lineSet X (Q i)) = (A ∪ D) ∪ B := by
    ext y
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hy⟩
      fin_cases i
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
      · exact Or.inl (Or.inr hy)
    rintro ((ha|hd)|hb)
    · exact ⟨0,ha⟩
    · exact ⟨2,hd⟩
    · exact ⟨1,hb⟩
  have sub : (A ∪ D) ∪ B ⊆ X := by
    rw [← U]
    intro y hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hj).1
  have di : Disjoint (A ∪ D) B := disjoint_union_left.mpr
    ⟨missing 0 (by decide),missing 2 (by decide)⟩
  have ha : IsLine X A := ⟨_,properQ 0,rfl⟩
  have hd : IsLine X D := ⟨_,properQ 2,rfl⟩
  have i : (A ∩ D).card = 1 :=
    Nat.le_antisymm (ha.overlap hd (fun e => (by decide : (0:Fin 3) ≠ 2) (inj e)))
      (card_pos.mpr ⟨z,mem_inter.mpr ⟨h0,h2⟩⟩)
  have tot := card_union_add_card_inter A D
  have aq : A.card = 7 := rich 0
  have bq : B.card = 7 := rich 1
  have dq : D.card = 7 := rich 2
  unfold offCarriers
  rw [U,card_sdiff_of_subset sub,card_union_of_disjoint di,h.1]
  omega
theorem missing_transitive {X : Finset Point} (h : IsGC 7 X) (Q : Fin 3 → Equation)
    (properQ : ∀ i, proper (Q i))
    (rich : ∀ i, (lineSet X (Q i)).card = 7)
    (inj : Function.Injective fun i => lineSet X (Q i))
    (missing : ∀ i, i ≠ 1 → Disjoint (lineSet X (Q i)) (lineSet X (Q 1))) :
    Disjoint (lineSet X (Q 0)) (lineSet X (Q 2)) := by
  apply disjoint_left.mpr
  intro z h0 h2
  let Y := offCarriers X Q
  let F := ∏ i, form (Q i)
  have nf : F ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => form_ne_zero (properQ i))
  have df : F.totalDegree + 4 ≤ 7 := by
    have deg : F.totalDegree ≤ 3 := by
      refine (totalDegree_finsetProd univ (fun i => form (Q i))).trans ?_
      simpa using (sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => form_degree (Q i)))
    omega
  have hy (y : Point) : y ∈ Y ↔ y ∈ X ∧ valAt y F ≠ 0 := by
    simp [Y,F,mem_offCarriers,map_prod,prod_ne_zero_iff,form_through]
  have hc : Y.card = (4+2)*(4+1)/2 + 1 :=
    off_three_card h Q properQ rich inj missing h0 h2
  obtain ⟨p,hp,np⟩ := exists_nonuser (Y := Y) (d := 4) (by omega)
  obtain ⟨u,R,g,hz,miss,nz,sep⟩ := nonuser_tangent h Q properQ rich inj missing h0 hp np
  have u0 := (form_through _ _).mpr hz
  have z0 := (form_through _ _).mpr (mem_filter.mp h0).2
  have z2 := (form_through _ _).mpr (mem_filter.mp h2).2
  have fz : valAt z F = 0 := by unfold F;rw [Fin.prod_univ_three,map_mul,map_mul,z0];ring
  have jf : jet u z F = 0 := by
    unfold F
    rw [Fin.prod_univ_three,jet_mul,jet_mul,map_mul,z0,z2]
    ring
  have ju : jet u z (form u * R) = 0 := by
    rw [jet_mul,jet_form,u0]
    ring
  have nup : valAt p (form u) ≠ 0 := by
    have hn := sep.2.1
    rw [map_mul] at hn
    exact left_ne_zero_of_mul hn
  have du : (form u).totalDegree = 1 := by
    have d := form_degree u
    by_contra ne
    have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
    apply nup
    rw [e] at u0 ⊢
    simpa only [valAt,aeval_C] using u0
  have dv : form u ∣ F := by
    apply common_linear_factor h nf df hy hc du
    intro q hq nq
    by_cases eq : p = q
    · subst q; exact ⟨_,sep,dvd_mul_right ..⟩
    obtain ⟨v,S,_,vz,_,ns,sq⟩ := nonuser_tangent h Q properQ rich inj missing h0 hq nq
    have jv := nonuser_jet h nf df hy hc hp hq eq np nq sep sq fz jf ju
    rw [jet_mul,jet_form,(form_through _ _).mpr vz,zero_mul,add_zero] at jv
    have d := line_dvd_form g hz vz ((mul_eq_zero.mp jv).resolve_right ns)
    exact ⟨_,sq,dvd_mul_of_dvd_left d _⟩
  have uu : (lineSet X u).Nonempty := ⟨z,mem_filter.mpr ⟨(mem_filter.mp h0).1,hz⟩⟩
  obtain ⟨i,e⟩ := trace_factor uu (mt (form_through ..).mpr nup)
    (mem_offCarriers.mp hp).2 dv
  exact miss i e.symm
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
def SevenTrace (X A : Finset Point) : Prop := IsLine X A ∧ A.card = 7
def MissEq (A B : Finset Point) : Prop := A = B ∨ Disjoint A B
theorem MissEq.symm {A B : Finset Point} (e : MissEq A B) : MissEq B A :=
  e.elim (fun a => Or.inl a.symm) (fun b => Or.inr b.symm)
theorem MissEq.trans_gc7 {X A B D : Finset Point} (h : IsGC 7 X)
    (ha : SevenTrace X A) (hb : SevenTrace X B) (hd : SevenTrace X D)
    (ea : MissEq A B) (ed : MissEq B D) : MissEq A D := by
  by_cases ab : A = B
  · subst B; exact ed
  by_cases bd : B = D
  · subst D; exact ea
  by_cases ad : A = D
  · exact Or.inl ad
  have dab := ea.resolve_left ab
  have dbd := ed.resolve_left bd
  obtain ⟨⟨a,ga,ta⟩,ca⟩ := ha
  obtain ⟨⟨b,gb,tb⟩,cb⟩ := hb
  obtain ⟨⟨d,gd,td⟩,cd⟩ := hd
  let Q : Fin 3 → Equation := ![a,b,d]
  have qa : lineSet X (Q 0) = A := ta.symm
  have qb : lineSet X (Q 1) = B := tb.symm
  have qd : lineSet X (Q 2) = D := td.symm
  have g (i : Fin 3) : proper (Q i) := by fin_cases i <;> assumption
  have seven (i : Fin 3) : (lineSet X (Q i)).card = 7 := by
    fin_cases i
    · exact (congrArg Finset.card qa).trans ca
    · exact (congrArg Finset.card qb).trans cb
    · exact (congrArg Finset.card qd).trans cd
  have inj : Function.Injective fun i => lineSet X (Q i) := by
    intro i j e
    change lineSet X (Q i) = lineSet X (Q j) at e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ab (qa.symm.trans (e.trans qb)))
      | exact False.elim (ab (qa.symm.trans (e.symm.trans qb)))
      | exact False.elim (bd (qb.symm.trans (e.trans qd)))
      | exact False.elim (bd (qb.symm.trans (e.symm.trans qd)))
      | exact False.elim (ad (qa.symm.trans (e.trans qd)))
      | exact False.elim (ad (qa.symm.trans (e.symm.trans qd)))
  have missing (i : Fin 3) (ne : i ≠ 1) :
      Disjoint (lineSet X (Q i)) (lineSet X (Q 1)) := by
    rw [qb]
    fin_cases i
    · exact qa.symm ▸ dab
    · exact (ne rfl).elim
    · exact qd.symm ▸ dbd.symm
  have m := missing_transitive h Q g seven inj missing
  rw [qa,qd] at m
  exact Or.inr m
theorem seven_class_size {X A : Finset Point} (h : IsGC 7 X) (ha : SevenTrace X A)
    (family : Finset (Finset Point)) (valid : ∀ B ∈ family, SevenTrace X B)
    (same : ∀ B ∈ family, MissEq A B) : family.card ≤ 3 := by
  by_contra! many
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (show 4 ≤ family.card by omega)
  let e := (equivFinOfCardEq card).symm
  have mem (i : Fin 4) : (e i).val ∈ family := sub (e i).property
  have find (i : Fin 4) : ∃ u : Equation, proper u ∧ (e i).val = lineSet X u :=
    (valid _ (mem i)).1
  choose Q g eq using find
  apply no_four_disjoint_sevens h Q g
  · intro i
    rw [← eq i]
    exact (valid _ (mem i)).2
  intro i j ne
  rw [← eq i,← eq j]
  have m := MissEq.trans_gc7 h (valid _ (mem i)) ha (valid _ (mem j))
    (same _ (mem i)).symm (same _ (mem j))
  exact m.resolve_left (fun h' => ne (e.injective (Subtype.ext h')))
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem maximal_users_general {A : Finset Point} (h : IsGC 7 A)
    {S : Point → Finset (Finset Point)} (cov : ∀ y ∈ A, IsCover A y (S y))
    {D : Finset (Finset Point)} (size : D.card ≤ 7)
    (lines : ∀ l ∈ D, IsLine A l ∧ l.Nonempty)
    (rich : (A \ D.biUnion id).card = (7-D.card+2)*(7-D.card+1)/2)
    (x : Point) (hx : x ∈ A \ D.biUnion id) : D ⊆ S x := by
  obtain ⟨xa,avoid⟩ := mem_sdiff.mp hx
  have hs := cov x xa
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  have lt (t) (ht : t ∈ D) := (hu t (lines t ht).1).2
  let e := (Finset.equivFinOfCardEq hs.1).symm
  let L : Fin 7 → Equation := fun i => u (e i).val
  have ls (i : Fin 7) : (e i).val = lineSet A (L i) :=
    (hu _ (hs.2.1 _ (e i).property)).2
  have av (t) (ht : t ∈ D) : ¬ through (u t) x := by
    intro m
    have hit : x ∈ t := by rw [lt t ht]; exact mem_filter.mpr ⟨xa,m⟩
    exact avoid (mem_biUnion.mpr ⟨t,ht,hit⟩)
  have al (i : Fin 7) : ¬ through (L i) x := by
    intro m
    have hit : x ∈ (e i).val := by rw [ls i]; exact mem_filter.mpr ⟨xa,m⟩
    have bad : x ∈ (S x).biUnion id := mem_biUnion.mpr ⟨_,(e i).property,hit⟩
    rw [hs.2.2] at bad
    exact notMem_erase _ _ bad
  have small : ((A \ D.biUnion id).erase x).card < (7-D.card+2)*(7-D.card+1)/2 := by
    rw [← rich]
    exact card_erase_lt_of_mem hx
  obtain ⟨T,tn,td,tz⟩ := small_vanishing (7-D.card) _ small
  let B := ∏ t ∈ D, form (u t)
  have bn : B ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro t ht he
    exact av t ht ((form_through _ _).mp (by rw [he,map_zero]))
  have bd : (B*T).totalDegree ≤ 7 := by
    have b : B.totalDegree ≤ D.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      simpa using (sum_le_sum (s := D) (fun t _ => form_degree (u t)))
    exact (totalDegree_mul ..).trans ((Nat.add_le_add b td).trans (by omega))
  have bz : ∀ y ∈ A, y ≠ x → valAt y (B*T) = 0 := by
    intro y hy ne
    rw [map_mul]
    by_cases hit : y ∈ D.biUnion id
    · apply mul_eq_zero_of_left
      obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
      change y ∈ t at yt
      rw [lt t ht] at yt
      unfold B
      rw [map_prod]
      exact prod_eq_zero ht ((form_through _ _).mpr (mem_filter.mp yt).2)
    exact mul_eq_zero_of_right _ (tz _ (mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,hit⟩⟩))
  have pd : (∏ i, form (L i)).totalDegree ≤ 7 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin 7))) (fun i _ => form_degree (L i)))
  have pz : ∀ y ∈ A, y ≠ x → valAt y (∏ i, form (L i)) = 0 := by
    intro y hy ne
    have hit : y ∈ (S x).biUnion id := by rw [hs.2.2]; exact mem_erase.mpr ⟨ne,hy⟩
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp hit
    obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
    have m : y ∈ (e i).val := by rw [hi]; exact yt
    rw [ls i] at m
    rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr (mem_filter.mp m).2)
  have dv := gc_separator_multiple h pd bd (mul_ne_zero bn tn) pz bz
  intro t ht
  have di : form (u t) ∣ B := dvd_prod_of_mem (fun j => form (u j)) ht
  have nt : (lineSet A (u t)).Nonempty := by rw [← lt t ht]; exact (lines t ht).2
  obtain ⟨i,eq⟩ := trace_factor nt (av t ht) al ((dvd_mul_of_dvd_left di T).trans dv)
  rw [lt t ht,← eq,← ls i]
  exact (e i).property
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
structure SevenTriple (X : Finset Point) (D : Finset (Finset Point)) : Prop where
  size : D.card = 3
  seven : ∀ L ∈ D, SevenTrace X L
  apart : ∀ L ∈ D, ∀ K ∈ D, L ≠ K → Disjoint L K
theorem SevenTriple.gc4 {X : Finset Point} {D : Finset (Finset Point)}
    (d : SevenTriple X D) (h : IsGC 7 X) :
    IsGC 4 (X \ D.biUnion id) := by
  let e := (equivFinOfCardEq d.size).symm
  have find (i : Fin 3) : ∃ u : Equation, proper u ∧ (e i).val = lineSet X u :=
    (d.seven _ (e i).property).1
  choose Q _ eq using find
  have size (i) : (lineSet X (Q i)).card = 7 := by
    rw [← eq i]
    exact (d.seven _ (e i).property).2
  have apart (i j) (ne : i ≠ j) : Disjoint (lineSet X (Q i)) (lineSet X (Q j)) := by
    rw [← eq i, ← eq j]
    exact d.apart _ (e i).property _ (e j).property (fun a => ne (e.injective (Subtype.ext a)))
  have eqD : D.biUnion id = univ.biUnion (fun i => lineSet X (Q i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨L,hL,hx⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi⟩ := e.surjective ⟨L,hL⟩
      exact mem_biUnion.mpr ⟨i,mem_univ _,by rw [← eq i,hi]; exact hx⟩
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨_,(e i).property,by rw [← eq i] at hi; exact hi⟩
  rw [eqD]
  exact gc4_of_three_sevens h Q size apart
theorem SevenTriple.cross {X L : Finset Point} {D : Finset (Finset Point)}
    (d : SevenTriple X D) (h : IsGC 7 X) (l : SevenTrace X L) (outside : L ∉ D)
    {K : Finset Point} (hk : K ∈ D) : (L ∩ K).card = 1 := by
  have ne : L ≠ K := fun e => outside (e.symm ▸ hk)
  have up := l.1.overlap (d.seven K hk).1 ne
  have pos : 0 < (L ∩ K).card := by
    by_contra! zero
    have dis : Disjoint K L := by
      rw [Finset.disjoint_left]
      exact fun {x} hx hx' => (Nat.not_lt.mpr zero)
        (card_pos.mpr ⟨x,mem_inter.mpr ⟨hx',hx⟩⟩)
    have cap := seven_class_size h (d.seven K hk) (insert L D)
      (fun B hB => by
        rcases mem_insert.mp hB with rfl | hb
        · exact l
        · exact d.seven _ hb)
      (fun B hB => by
        rcases mem_insert.mp hB with rfl | hb
        · exact Or.inr dis
        · by_cases k : K = B
          · exact Or.inl k
          · exact Or.inr (d.apart _ hk _ hb k))
    rw [card_insert_of_notMem outside,d.size] at cap
    omega
  omega
theorem SevenTriple.four {X L : Finset Point} {D : Finset (Finset Point)}
    (d : SevenTriple X D) (h : IsGC 7 X) (l : SevenTrace X L) (outside : L ∉ D) :
    IsLine (X \ D.biUnion id) (L \ D.biUnion id) ∧ (L \ D.biUnion id).card = 4 := by
  constructor
  · obtain ⟨u,g,hu⟩ := l.1
    refine ⟨u,g,?_⟩
    rw [hu]
    ext x
    simp only [lineSet,mem_sdiff,mem_filter]
    tauto
  · have split : L ∩ D.biUnion id = D.biUnion (fun K => L ∩ K) := by
      ext x
      simp only [mem_inter,mem_biUnion,id_eq]
      constructor
      · rintro ⟨xl,K,hk,xk⟩
        exact ⟨K,hk,xl,xk⟩
      · rintro ⟨K,hk,xl,xk⟩
        exact ⟨xl,K,hk,xk⟩
    have pair : ∀ K ∈ D, ∀ M ∈ D, K ≠ M → Disjoint (L ∩ K) (L ∩ M) :=
      fun K hk M hm ne => (d.apart K hk M hm ne).mono inter_subset_right inter_subset_right
    have tally := card_sdiff_add_card_inter L (D.biUnion id)
    rw [split,card_biUnion (fun K hk M hm ne => pair K hk M hm ne),
      sum_congr rfl (fun K hk => d.cross h l outside hk),sum_const,d.size,l.2] at tally
    norm_num at tally
    omega
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
open Finset
open scoped Classical
private theorem covered_away {X K xset : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (line : IsLine X K)
    (absent : K ∉ W) (T : Finset (Finset Point))
    (sub : xset ⊆ K) (away : x ∉ xset)
    (miss : ∀ M ∈ W, M ∈ T → Disjoint K M) :
    xset.card ≤ (W \ T).card := by
  have inside : xset ⊆ (W \ T).biUnion (fun M => K ∩ M) := by
    intro y hy
    have yk := sub hy
    have yw : y ∈ W.biUnion id := by
      rw [cov.2.2]
      exact mem_erase.mpr ⟨fun e => away (e ▸ hy),line.sub yk⟩
    obtain ⟨M,hm,ym⟩ := mem_biUnion.mp yw
    have nt : M ∉ T := fun mt => disjoint_left.mp (miss M hm mt) yk ym
    exact mem_biUnion.mpr ⟨M,mem_sdiff.mpr ⟨hm,nt⟩,mem_inter.mpr ⟨yk,ym⟩⟩
  have ones : ∀ M ∈ W \ T, (K ∩ M).card ≤ 1 := by
    intro M hm
    have m := (mem_sdiff.mp hm).1
    exact line.overlap (cov.2.1 M m) (fun e => absent (e.symm ▸ m))
  have c := ((card_le_card inside).trans card_biUnion_le).trans (sum_le_sum ones)
  simpa using c
private theorem cover_avoids_target {X M : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (hm : M ∈ W) : x ∉ M := by
  intro hx
  have m : x ∈ W.biUnion id := mem_biUnion.mpr ⟨M,hm,hx⟩
  rw [cov.2.2] at m
  exact notMem_erase _ _ m
private theorem hits_seven {X K M : Finset Point} {x : Point}
    {W : Finset (Finset Point)} (cov : IsCover X x W) (k : SevenTrace X K)
    (absent : K ∉ W) (off : x ∉ K) (hm : M ∈ W) : ∃ y ∈ K, y ∈ M := by
  by_contra! missing
  have b := covered_away cov k.1 absent {M} (Subset.refl K) off
    (fun N _ hn => by
      rw [mem_singleton.mp hn]
      exact disjoint_left.mpr missing)
  rw [card_sdiff_of_subset (singleton_subset_iff.mpr hm),cov.1,card_singleton,k.2] at b
  omega
theorem SevenTriple.inside_hits {X K : Finset Point} {x : Point}
    {D W : Finset (Finset Point)} (d : SevenTriple X D)
    (cov : IsCover X x W) (hk : K ∈ D) (hx : x ∈ K) :
    Disjoint W D ∧ ∀ M ∈ W, 2 ≤ (M ∩ D.biUnion id).card := by
  have nk : K ∉ W := fun kw => cover_avoids_target cov kw hx
  have b := covered_away cov (d.seven _ hk).1 nk D (erase_subset x K) (notMem_erase x K)
    (fun M hm md => d.apart K hk M md (fun e => nk (e.symm ▸ hm)))
  rw [card_erase_of_mem hx,(d.seven _ hk).2] at b
  have cap := card_sdiff_add_card_inter W D
  rw [cov.1] at cap
  have up : (W ∩ D).card ≤ 1 := by omega
  have count : 1 < (D.erase K).card := by rw [card_erase_of_mem hk,d.size]; decide
  obtain ⟨A,ha,B,hb,ne⟩ := one_lt_card.mp count
  obtain ⟨ak,ad⟩ := mem_erase.mp ha
  obtain ⟨bk,bd⟩ := mem_erase.mp hb
  have ab := d.apart A ad B bd ne
  have xa : x ∉ A := disjoint_left.mp (d.apart K hk A ad ak.symm) hx
  have xb : x ∉ B := disjoint_left.mp (d.apart K hk B bd bk.symm) hx
  have na : A ∉ W := by
    intro aw
    have nb : B ∉ W := fun bw => ne (card_le_one.mp up A (mem_inter.mpr ⟨aw,ad⟩)
      B (mem_inter.mpr ⟨bw,bd⟩))
    obtain ⟨y,yb,ya⟩ := hits_seven cov (d.seven B bd) nb xb aw
    exact disjoint_left.mp ab ya yb
  have dis : Disjoint W D := by
    apply disjoint_left.mpr
    intro M mw md
    obtain ⟨y,ya,ym⟩ := hits_seven cov (d.seven A ad) na xa mw
    exact disjoint_left.mp (d.apart A ad M md (fun e => na (e.symm ▸ mw))) ya ym
  refine ⟨dis,?_⟩
  intro M mw
  have nb : B ∉ W := fun bw => disjoint_left.mp dis bw bd
  obtain ⟨y,ya,ym⟩ := hits_seven cov (d.seven A ad) na xa mw
  obtain ⟨z,zb,zm⟩ := hits_seven cov (d.seven B bd) nb xb mw
  exact one_lt_card.mpr ⟨y,mem_inter.mpr ⟨ym,mem_biUnion.mpr ⟨A,ad,ya⟩⟩,
    z,mem_inter.mpr ⟨zm,mem_biUnion.mpr ⟨B,bd,zb⟩⟩,
    fun e => disjoint_left.mp ab ya (e.symm ▸ zb)⟩
theorem SevenTriple.ten_users {X L : Finset Point} {D : Finset (Finset Point)}
    (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    {S : Point → Finset (Finset Point)} (cov : ∀ x ∈ X, IsCover X x (S x))
    (line : IsLine X L) (five : (L \ D.biUnion id).card = 5) :
    (L ∩ D.biUnion id).card ≤ 1 ∧
      users X S L = (X \ D.biUnion id) \ L ∧ (users X S L).card = 10 := by
  have out : L ∉ D := by
    intro ld
    have sub : L ⊆ D.biUnion id := fun _ hx => mem_biUnion.mpr ⟨L,ld,hx⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at five
    omega
  have six : L.card ≤ 6 := by
    have b := line.le cap
    by_contra! big
    have eq := (d.four h ⟨line,by omega⟩ out).2
    omega
  have count := card_sdiff_add_card_inter L (D.biUnion id)
  have narrow : (L ∩ D.biUnion id).card ≤ 1 := by omega
  let R := X \ D.biUnion id
  have num : (R \ L).card = 10 := by
    have sub : L \ D.biUnion id ⊆ R := by
      intro y hy
      exact mem_sdiff.mpr ⟨line.sub (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
    have eq : R \ L = R \ (L \ D.biUnion id) := by
      ext y
      simp only [R,mem_sdiff]
      tauto
    have rc : R.card = 15 := (d.gc4 h).1
    rw [eq,card_sdiff_of_subset sub,rc,five]
  have eq : users X S L = R \ L := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨xx,xl⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xx,?_⟩,cover_avoids_target (cov x xx) xl⟩
      intro bad
      obtain ⟨K,hk,xk⟩ := mem_biUnion.mp bad
      have big := (d.inside_hits (cov x xx) hk xk).2 L xl
      omega
    · intro x hx
      have sz : (insert L D).card = 4 := by rw [card_insert_of_notMem out,d.size]
      have lines : ∀ M ∈ insert L D, IsLine X M ∧ M.Nonempty := by
        intro M hm
        rcases mem_insert.mp hm with rfl | md
        · exact ⟨line,card_pos.mp (by omega)⟩
        · exact ⟨(d.seven _ md).1,card_pos.mp (by rw [(d.seven _ md).2];decide)⟩
      have e : X \ (insert L D).biUnion id = R \ L := by
        ext y
        simp only [R,mem_sdiff,biUnion_insert,id_eq,mem_union]
        tauto
      have rich : (X \ (insert L D).biUnion id).card =
          (7-(insert L D).card+2)*(7-(insert L D).card+1)/2 := by rw [e,sz,num]
      have uses := maximal_users_general h cov (show (insert L D).card ≤ 7 by omega)
        lines rich x (by rw [e]; exact hx)
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).1,uses (mem_insert_self ..)⟩
  exact ⟨narrow,eq,eq ▸ num⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
private theorem partner_degree {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  have d := form_degree u
  by_contra no
  have e := (totalDegree_eq_zero_iff_eq_C (p := form u)).mp (by omega)
  have eq (p : Point) : valAt p (form u) = valAt (0,0) (form u) := by
    rw [e]
    simp [valAt]
  have a := eq (1,0)
  have b := eq (0,1)
  simp [form,valAt] at a b
  exact hu.elim (fun ha => ha a) (fun hb => hb b)
theorem partner_product {D : Finset (Finset Point)} {u : Finset Point → Equation}
    (good : ∀ L ∈ D, proper (u L)) :
    (∏ L ∈ D, form (u L)).totalDegree = D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have g := good a (mem_insert_self ..)
    have gs : ∀ L ∈ s, proper (u L) := fun L hl => good L (mem_insert_of_mem hl)
    have nz : (∏ L ∈ s, form (u L)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun L hl => form_ne_zero (gs L hl)
    rw [prod_insert ha,totalDegree_mul_of_isDomain (form_ne_zero g) nz,partner_degree g,
      ih gs,card_insert_of_notMem ha,add_comm]
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def mulBy (G : Curve) (d : ℕ) : DSpace d →ₗ[ℝ] Curve :=
  (LinearMap.mulLeft ℝ G).comp (DSpace d).subtype
theorem mulBy_inj {G : Curve} (nz : G ≠ 0) (d : ℕ) : Function.Injective (mulBy G d) := by
  intro a b e
  exact Subtype.ext (mul_left_cancel₀ nz e)
theorem deg_mem {d : ℕ} (w : DSpace d) : w.val.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp w.2
theorem form_deg {u : Equation} (hu : proper u) : (form u).totalDegree = 1 := by
  simpa using partner_product (D := {∅}) (u := fun _ => u) (fun _ _ => hu)
theorem deg_prime {f : Curve} (deg : f.totalDegree = 1) : Prime f := by
  refine (irreducible_of_totalDegree_eq_one deg fun a ha => isUnit_iff_ne_zero.mpr fun z => ?_).prime
  have hf : f = 0 := by ext i; simpa [z] using ha i
  simp [hf] at deg
theorem form_prime {u : Equation} (hu : proper u) : Prime (form u) := deg_prime (form_deg hu)
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def Eqs (A : Finset Point) (u : Finset Point → Equation) : Prop :=
  ∀ t, IsLine A t → proper (u t) ∧ t = lineSet A (u t)
theorem eqs_exist (A : Finset Point) : ∃ u, Eqs A u := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  exact ⟨u,hu⟩
abbrev lp (u : Finset Point → Equation) (T : Finset (Finset Point)) : Curve := ∏ t ∈ T, form (u t)
variable {A : Finset Point} {S : Point → Finset (Finset Point)} {u : Finset Point → Equation}
  {T : Finset (Finset Point)} {L M : Finset Point}
theorem Eqs.mem (hu : Eqs A u) {t : Finset Point} (ht : IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (form (u t)) = 0 ↔ p ∈ t := by
  rw [form_through]
  conv_rhs => rw [(hu t ht).2]
  simp [lineSet,hp]
theorem Eqs.zero (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) {p : Point} (hp : p ∈ A) :
    valAt p (lp u T) = 0 ↔ p ∈ T.biUnion id := by
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  exact exists_congr fun t => and_congr_right fun ht => hu.mem (lines t ht) hp
theorem Eqs.same (hu : Eqs A u) (hl : IsLine A L) (hm : IsLine A M)
    (d : form (u L) ∣ form (u M)) : L = M := by
  have e := (form_prime (hu L hl).1).irreducible.dvd_symm (form_prime (hu M hm).1).irreducible d
  ext p
  constructor
  · intro hp
    have pa := hl.sub hp
    exact (hu.mem hm pa).mp (by
      obtain ⟨w,hw⟩ := d
      rw [hw,map_mul,(hu.mem hl pa).mpr hp,zero_mul])
  · intro hp
    have pa := hm.sub hp
    exact (hu.mem hl pa).mp (by
      obtain ⟨w,hw⟩ := e
      rw [hw,map_mul,(hu.mem hm pa).mpr hp,zero_mul])
theorem Eqs.dvd (hu : Eqs A u) (lines : ∀ t ∈ T, IsLine A t) (hl : IsLine A L)
    (d : form (u L) ∣ lp u T) : L ∈ T := by
  obtain ⟨t,ht,e⟩ := (form_prime (hu L hl).1).exists_mem_finset_dvd d
  exact hu.same hl (lines t ht) e ▸ ht
theorem cover_product (cov : ∀ y ∈ A, IsCover A y (S y)) (hu : Eqs A u) {y : Point} (hy : y ∈ A) :
    (lp u (S y)).totalDegree ≤ 7 ∧ ∀ p ∈ A, valAt p (lp u (S y)) = 0 ↔ p ≠ y := by
  obtain ⟨n,lines,eq⟩ := cov y hy
  refine ⟨(partner_product fun t ht => (hu t (lines t ht)).1).le.trans n.le,fun p hp => ?_⟩
  rw [hu.zero lines hp,eq,mem_erase]
  exact ⟨And.left,fun e => ⟨e,hp⟩⟩
end
end OMA.S_g_gasca_maeztu_7
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1.H1.lean#L1773-L2361 (via LTS Wiki)
-- Credit: @drdedge
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
theorem line_dvd_zeros {u : Equation} (hu : proper u) {d : ℕ} {F : Curve}
    (dF : F.totalDegree ≤ d) {R : Finset Point} (size : d < R.card) (on : ∀ p ∈ R, through u p)
    (zero : ∀ p ∈ R, valAt p F = 0) : form u ∣ F := by
  obtain ⟨R',sub,size'⟩ := exists_subset_card_eq (show d+1 ≤ R.card from size)
  replace on : ∀ p ∈ R', through u p := fun p hp => on p (sub hp)
  replace zero : ∀ p ∈ R', valAt p F = 0 := fun p hp => zero p (sub hp)
  clear sub size
  cases d with
  | zero =>
    have e := (totalDegree_eq_zero_iff_eq_C (p := F)).mp (by omega)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < R'.card by omega)
    have z := zero p hp
    rw [e] at z ⊢
    have : coeff 0 F = 0 := by simpa [valAt] using z
    rw [this,map_zero]
    exact dvd_zero _
  | succ d =>
  have sep (x) (hx : x ∈ R') : CanSep (d+1) R' x := by
    choose! l dl zl nl using fun q (hq : q ≠ x) => line_separates_two hq
    refine ⟨∏ q ∈ R'.erase x, l q,(totalDegree_finsetProd _ _).trans ?_,?_,?_⟩
    · have a := sum_le_sum (s := R'.erase x) (fun q hq => dl q (mem_erase.mp hq).1)
      rw [sum_const,card_erase_of_mem hx,size'] at a
      simpa using a
    · rw [map_prod]
      exact prod_ne_zero_iff.mpr fun q hq => nl q (mem_erase.mp hq).1
    intro y hy ne
    rw [map_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨ne,hy⟩) (zl y ne)
  have sur : Function.Surjective (samples R' (d+1)) := fun g => interpolate_users g fun x _ => sep x x.2
  have rk := LinearMap.finrank_range_add_finrank_ker (samples R' (d+1))
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe,size',
    dim_space] at rk
  let g : DSpace d →ₗ[ℝ] ↥(LinearMap.ker (samples R' (d+1))) :=
    LinearMap.codRestrict _ ((mulBy (form u) d).codRestrict (DSpace (d+1)) fun v =>
      (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (form_degree u) (deg_mem v)).trans (by omega)))) (fun v => mem_I.mpr fun p hp => by
        change valAt p (form u * v.val) = 0
        rw [map_mul,(form_through _ _).mpr (on p hp),zero_mul])
  have inj : Function.Injective g := fun a b e => mulBy_inj (form_ne_zero hu) d
    (congrArg (fun w : ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) e)
  have dim : finrank ℝ (DSpace d) = finrank ℝ ↥(LinearMap.ker (samples R' (d+1))) := by
    rw [dim_space]
    have e : (d+1+2)*(d+1+1) = (d+2)*(d+1) + 2*(d+2) := by ring
    rw [e,Nat.add_mul_div_left _ _ (by decide)] at rk
    omega
  let z : ↥(LinearMap.ker (samples R' (d+1))) :=
    ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr dF⟩,mem_I.mpr zero⟩
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj z
  exact ⟨v.val,(congrArg (fun w : ↥(LinearMap.ker (samples R' (d+1))) => w.val.val) hv).symm⟩
theorem line_points {u : Equation} (hu : proper u) (n : ℕ) :
    ∃ R : Finset Point, R.card = n ∧ ∀ p ∈ R, through u p := by
  let q : ℝ → Point := fun t =>
    (-u.1*u.2.2/(u.1^2+u.2.1^2) + t*u.2.1, -u.2.1*u.2.2/(u.1^2+u.2.1^2) - t*u.1)
  have pos : u.1^2+u.2.1^2 ≠ 0 := by
    rcases hu with h | h <;> positivity
  have inj : Function.Injective q := by
    intro s t e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp only [q] at a b
    rcases hu with h | h
    · exact mul_right_cancel₀ h (by linarith)
    · exact mul_right_cancel₀ h (by linarith)
  refine ⟨(range n).image fun i : ℕ => q i,?_,?_⟩
  · rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => q i) from
      inj.comp Nat.cast_injective),card_range]
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  simp only [through,q]
  field_simp
  ring
theorem line_nonzero {u : Equation} (hu : proper u) {F : Curve} (nd : ¬ form u ∣ F) :
    ∃ p, through u p ∧ valAt p F ≠ 0 := by
  by_contra! no
  obtain ⟨R,size,on⟩ := line_points hu (F.totalDegree+1)
  exact nd (line_dvd_zeros hu le_rfl (by omega) on fun p hp => no p (on p hp))
theorem line_dvd_double {u : Equation} (hu : proper u) {F : Curve} {R : Finset Point}
    (dF : F.totalDegree ≤ R.card) (on : ∀ p ∈ R, through u p) (zero : ∀ p ∈ R, valAt p F = 0)
    {z : Point} (hz : z ∈ R) (jz : jet u z F = 0) : form u ∣ F := by
  let v : Point → Equation := fun p => (u.2.1,-u.1,-(u.2.1*p.1-u.1*p.2))
  have pos : u.2.1*u.2.1-u.1*(-u.1) ≠ 0 := by
    have : 0 < u.1*u.1+u.2.1*u.2.1 := by
      rcases hu with h | h
      · nlinarith [mul_self_pos.mpr h,mul_self_nonneg u.2.1]
      · nlinarith [mul_self_pos.mpr h,mul_self_nonneg u.1]
    intro e; linarith
  have own (p : Point) : valAt p (form (v p)) = 0 := (form_through _ _).mpr (by simp [through,v]; ring)
  have sep (p q : Point) (hp : through u p) (hq : through u q) (ne : q ≠ p) :
      valAt q (form (v p)) ≠ 0 := by
    intro e
    replace e := (form_through _ _).mp e
    simp only [through,v] at e hp hq
    apply ne
    have a : (u.2.1*u.2.1-u.1*(-u.1))*(q.1-p.1) = 0 := by linear_combination u.2.1*e+u.1*(hq-hp)
    have b : (u.2.1*u.2.1-u.1*(-u.1))*(q.2-p.2) = 0 := by linear_combination u.2.1*(hq-hp)-u.1*e
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left pos))
      (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left pos))
  let W : Curve := ∏ p ∈ R, form (v p)
  have dW : W.totalDegree ≤ R.card := (totalDegree_finsetProd _ _).trans (by
    simpa using sum_le_sum (s := R) fun p _ => form_degree (v p))
  obtain ⟨R',size,on'⟩ := line_points hu (R.card+1)
  obtain ⟨q,hq,nq⟩ := exists_mem_notMem_of_card_lt_card (show R.card < R'.card by omega)
  have nW : valAt q W ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun p hp => sep p q (on p hp) (on' q hq) fun e => nq (e ▸ hp)
  let c := valAt q F / valAt q W
  have dv : form u ∣ F - C c * W := by
    refine line_dvd_zeros hu (d := R.card) (R := insert q R) ?_ (by rw [card_insert_of_notMem nq]; omega) ?_ ?_
    · refine (totalDegree_sub _ _).trans (max_le dF ?_)
      exact (totalDegree_mul _ _).trans (by simpa using dW)
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      exacts [on' _ hq,on p hp]
    intro p hp
    rw [map_sub,map_mul,show valAt p (C c) = c by simp [valAt]]
    rcases mem_insert.mp hp with rfl | hp
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ nW).symm
    rw [zero p hp,map_prod,prod_eq_zero hp (own p),mul_zero,sub_zero]
  obtain ⟨T,hT⟩ := dv
  have uz := (form_through u z).mpr (on z hz)
  have j := congrArg (jet u z) hT
  rw [jet_sub,jet_scalar,jet_mul,jz,uz,zero_mul,jet_form,mul_comm u.2.1 u.1,sub_self,zero_mul,
    add_zero,zero_sub,neg_eq_zero,show W = form (v z) * ∏ p ∈ R.erase z, form (v p) from
      (mul_prod_erase R (fun p => form (v p)) hz).symm,jet_mul,own z,zero_mul,add_zero,jet_form] at j
  have r : valAt z (∏ p ∈ R.erase z, form (v p)) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun p hp => sep p z (on p (mem_erase.mp hp).2) (on z hz)
      (mem_erase.mp hp).1.symm
  have cz : c = 0 := (mul_eq_zero.mp j).resolve_right (mul_ne_zero pos r)
  rw [cz,map_zero,zero_mul,sub_zero] at hT
  exact ⟨T,hT⟩
theorem factor_degree {f g P : Curve} {n : ℕ} (nz : P ≠ 0) (e : P = f*g) (df : f.totalDegree = 1)
    (dP : P.totalDegree ≤ n+1) : g.totalDegree ≤ n := by
  have nf : f ≠ 0 := fun z => nz (by rw [e,z,zero_mul])
  have ng : g ≠ 0 := fun z => nz (by rw [e,z,mul_zero])
  have := totalDegree_mul_of_isDomain nf ng
  rw [← e] at this
  omega
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K M F G : Finset Point} {x y z : Point} {u : Finset Point → Equation}
theorem cover_avoids {W : Finset (Finset Point)} (cov : IsCover X x W) (hm : M ∈ W) : x ∉ M := by
  intro hx
  have m : x ∈ W.biUnion id := mem_biUnion.mpr ⟨M,hm,hx⟩
  rw [cov.2.2] at m
  exact notMem_erase _ _ m
theorem SevenTriple.off_others (d : SevenTriple X D) (hk : K ∈ D) (hx : x ∈ K) :
    x ∉ (D.erase K).biUnion id := fun h => by
  obtain ⟨L,hl,xl⟩ := mem_biUnion.mp h
  obtain ⟨ne,ld⟩ := mem_erase.mp hl
  exact disjoint_left.mp (d.apart L ld K hk ne) xl hx
theorem SevenTriple.pencil (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hu : Eqs X u) (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) :
    ∃ (c : ℝ) (Q : Curve), Q.totalDegree ≤ 5 ∧
      lp u (S x) - C c * lp u (S y) = lp u (D.erase K) * Q ∧
      ∀ p ∈ X, p ∉ (D.erase K).biUnion id → (valAt p Q = 0 ↔ p ≠ x ∧ p ≠ y) := by
  have xX := (d.seven K hk).1.sub hx
  have yX := (d.seven K hk).1.sub hy
  obtain ⟨dx,zx⟩ := cover_product cov hu xX
  obtain ⟨dy,zy⟩ := cover_product cov hu yX
  obtain ⟨A,B,ab,eq⟩ := card_eq_two.mp (show (D.erase K).card = 2 by
    rw [card_erase_of_mem hk,d.size])
  have hA : A ∈ D.erase K := by rw [eq]; simp
  have hB : B ∈ D.erase K := by rw [eq]; simp
  obtain ⟨ak,ad⟩ := mem_erase.mp hA
  obtain ⟨bk,bd⟩ := mem_erase.mp hB
  have la := (d.seven A ad).1
  have lb := (d.seven B bd).1
  have away {L : Finset Point} (hl : L ∈ D.erase K) {p : Point} (hp : p ∈ L) : p ≠ x ∧ p ≠ y := by
    obtain ⟨lk,ld⟩ := mem_erase.mp hl
    have dis := disjoint_left.mp (d.apart L ld K hk lk) hp
    exact ⟨fun e => dis (e ▸ hx),fun e => dis (e ▸ hy)⟩
  have non : ¬ form (u A) ∣ lp u (S y) := fun dv =>
    disjoint_left.mp (d.inside_hits (cov y yX) hk hy).1 (hu.dvd (cov y yX).2.1 la dv) ad
  obtain ⟨p,on,nz⟩ := line_nonzero (hu A la).1 non
  let c := valAt p (lp u (S x)) / valAt p (lp u (S y))
  let H := lp u (S x) - C c * lp u (S y)
  have val (q : Point) : valAt q H = valAt q (lp u (S x)) - c * valAt q (lp u (S y)) := by
    simp only [H]
    rw [map_sub,map_mul,show valAt q (C c) = c by simp [valAt]]
  have dH : H.totalDegree ≤ 7 := (totalDegree_sub _ _).trans (max_le dx
    ((totalDegree_mul _ _).trans (by simpa using dy)))
  have hz {q : Point} (qX : q ∈ X) (a : q ≠ x) (b : q ≠ y) : valAt q H = 0 := by
    rw [val,(zx q qX).mpr a,(zy q qX).mpr b,mul_zero,sub_zero]
  have hxx : valAt x H ≠ 0 := by
    rw [val,(zy x xX).mpr ne,mul_zero,sub_zero]
    exact fun e => (zx x xX).mp e rfl
  have nH : H ≠ 0 := fun e => hxx (by rw [e,map_zero])
  have pA : p ∉ A := fun h => nz ((zy p (la.sub h)).mpr (away hA h).2)
  have dvA : form (u A) ∣ H := by
    refine line_dvd_zeros (hu A la).1 dH (R := insert p A)
      (by rw [card_insert_of_notMem pA,(d.seven A ad).2]; decide) ?_ ?_
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact on
      exact (form_through _ _).mp ((hu.mem la (la.sub hq)).mpr hq)
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · rw [val]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm
    exact hz (la.sub hq) (away hA hq).1 (away hA hq).2
  obtain ⟨H₁,e₁⟩ := dvA
  have n₁ : H₁ ≠ 0 := fun e => nH (by rw [e₁,e,mul_zero])
  have d₁ : H₁.totalDegree ≤ 6 := factor_degree nH e₁ (form_deg (hu A la).1) dH
  have dvB : form (u B) ∣ H₁ := by
    refine line_dvd_zeros (hu B lb).1 d₁ (R := B) (by rw [(d.seven B bd).2]; decide) ?_ ?_
    · exact fun q hq => (form_through _ _).mp ((hu.mem lb (lb.sub hq)).mpr hq)
    intro q hq
    have e := hz (lb.sub hq) (away hB hq).1 (away hB hq).2
    rw [e₁,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left fun e =>
      disjoint_left.mp (d.apart B bd A ad ab.symm) hq ((hu.mem la (lb.sub hq)).mp e)
  obtain ⟨Q,e₂⟩ := dvB
  have tot : H = lp u (D.erase K) * Q := by
    rw [e₁,e₂,eq,lp,prod_pair ab,mul_assoc]
  refine ⟨c,Q,factor_degree n₁ e₂ (form_deg (hu B lb).1) d₁,tot,?_⟩
  intro q qX off
  have nk : valAt q (lp u (D.erase K)) ≠ 0 := fun e => off ((hu.zero (fun t ht =>
    (d.seven t (mem_erase.mp ht).2).1) qX).mp e)
  have key : valAt q Q = 0 ↔ valAt q H = 0 := by rw [tot,map_mul,mul_eq_zero,or_iff_right nk]
  rw [key]
  constructor
  · intro e
    refine ⟨fun h => hxx (h ▸ e),?_⟩
    rintro rfl
    rw [val,(zx q yX).mpr ne.symm,zero_sub,neg_eq_zero,mul_eq_zero] at e
    have ny : valAt q (lp u (S q)) ≠ 0 := fun e => (zy q yX).mp e rfl
    have cz := e.resolve_right ny
    apply disjoint_left.mp (d.inside_hits (cov x xX) hk hx).1 (hu.dvd (cov x xX).2.1 la ?_) ad
    have : lp u (S x) = H := by simp only [H]; rw [cz,map_zero,zero_mul,sub_zero]
    rw [this]
    exact ⟨H₁,e₁⟩
  exact fun h => hz qX h.1 h.2
theorem SevenTriple.shared (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hu : Eqs X u) (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y)
    (mx : M ∈ S x) (my : M ∈ S y) :
    ∃ R : Curve, R.totalDegree ≤ 4 ∧ ∀ p ∈ X, p ∉ (D.erase K).biUnion id → p ∉ M →
      (valAt p R = 0 ↔ p ≠ x ∧ p ≠ y) := by
  obtain ⟨c,Q,dQ,e,zQ⟩ := d.pencil cov hu hk hx hy ne
  have xX := (d.seven K hk).1.sub hx
  have yX := (d.seven K hk).1.sub hy
  have lm := (cov x xX).2.1 M mx
  have pm := form_prime (hu M lm).1
  have dv : form (u M) ∣ lp u (D.erase K) * Q := by
    rw [← e]
    exact dvd_sub (dvd_prod_of_mem _ mx) (dvd_mul_of_dvd_right (dvd_prod_of_mem _ my) _)
  have dQ' : form (u M) ∣ Q := by
    refine (pm.dvd_mul.mp dv).resolve_left fun a => ?_
    have m := hu.dvd (fun t ht => (d.seven t (mem_erase.mp ht).2).1) lm a
    exact disjoint_left.mp (d.inside_hits (cov x xX) hk hx).1 mx (mem_erase.mp m).2
  obtain ⟨R,eR⟩ := dQ'
  have nQ : Q ≠ 0 := fun z => by
    have := (zQ x xX (d.off_others hk hx)).mp (by rw [z,map_zero])
    exact this.1 rfl
  refine ⟨R,factor_degree nQ eR (form_deg (hu M lm).1) dQ,fun p pX off pm => ?_⟩
  rw [← zQ p pX off,eR,map_mul,mul_eq_zero,or_iff_right (fun e => pm ((hu.mem lm pX).mp e))]
theorem IsLine.meet_once {L : Finset Point} (hl : IsLine X L) (hm : IsLine X M) (ne : L ≠ M)
    {p q : Point} (pl : p ∈ L) (pm : p ∈ M) (ql : q ∈ L) (qm : q ∈ M) : p = q :=
  card_le_one.mp (hl.overlap hm ne) p (mem_inter.mpr ⟨pl,pm⟩) q (mem_inter.mpr ⟨ql,qm⟩)
theorem SevenTriple.double_once (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (mx : M ∈ S x) (my : M ∈ S y)
    (miss : Disjoint M K) : x = y := by
  by_contra ne
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨R,dR,zR⟩ := d.shared cov hu hk hx hy ne mx my
  have lk := (d.seven K hk).1
  have off {p : Point} (hp : p ∈ K) : valAt p R = 0 ↔ p ≠ x ∧ p ≠ y :=
    zR p (lk.sub hp) (d.off_others hk hp) fun h => disjoint_left.mp miss h hp
  have dv : form (u K) ∣ R := by
    refine line_dvd_zeros (hu K lk).1 dR (R := (K.erase x).erase y) ?_ ?_ ?_
    · rw [card_erase_of_mem (mem_erase.mpr ⟨fun e => ne e.symm,hy⟩),card_erase_of_mem hx,(d.seven K hk).2]
      decide
    · intro p hp
      have h := (mem_erase.mp (mem_erase.mp hp).2).2
      exact (form_through _ _).mp ((hu.mem lk (lk.sub h)).mpr h)
    intro p hp
    obtain ⟨a,b⟩ := mem_erase.mp hp
    obtain ⟨b,c⟩ := mem_erase.mp b
    exact (off c).mpr ⟨b,a⟩
  obtain ⟨T,e⟩ := dv
  exact ((off hx).mp (by rw [e,map_mul,(hu.mem lk (lk.sub hx)).mpr hx,zero_mul])).1 rfl
def Rich (X : Finset Point) (D : Finset (Finset Point)) (F : Finset Point) : Prop :=
  IsLine X F ∧ (F \ D.biUnion id).card = 5
theorem SevenTriple.miss_meets (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) (mx : M ∈ S x) (my : M ∈ S y)
    (rich : Rich X D F) (miss : Disjoint M (F \ D.biUnion id)) :
    ∃ z ∈ F ∩ K, z ∉ M ∧ z ≠ x ∧ z ≠ y := by
  by_contra! no
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨R,dR,zR⟩ := d.shared cov hu hk hx hy ne mx my
  have lk := (d.seven K hk).1
  have dvF : form (u F) ∣ R := by
    refine line_dvd_zeros (hu F rich.1).1 dR (R := F \ D.biUnion id) (by rw [rich.2]; decide) ?_ ?_
    · intro p hp
      have h := (mem_sdiff.mp hp).1
      exact (form_through _ _).mp ((hu.mem rich.1 (rich.1.sub h)).mpr h)
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    refine (zR p (rich.1.sub a) (fun h => b (biUnion_subset_biUnion_of_subset_left _
      (erase_subset _ _) h)) (disjoint_right.mp miss hp)).mpr ⟨?_,?_⟩
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hx⟩)
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hy⟩)
  obtain ⟨T,eT⟩ := dvF
  have xM := cover_avoids (cov x (lk.sub hx)) mx
  have nR : R ≠ 0 := fun z => ((zR x (lk.sub hx) (d.off_others hk hx) xM).mp
    (by rw [z,map_zero])).1 rfl
  have dT := factor_degree nR eT (form_deg (hu F rich.1).1) dR
  have km : K ≠ M := fun e => disjoint_left.mp (d.inside_hits (cov x (lk.sub hx)) hk hx).1 mx (e ▸ hk)
  have dvK : form (u K) ∣ T := by
    refine line_dvd_zeros (hu K lk).1 dT (R := ((K.erase x).erase y) \ M) ?_ ?_ ?_
    · have a : ((K.erase x).erase y).card = 5 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨fun e => ne e.symm,hy⟩),card_erase_of_mem hx,
          (d.seven K hk).2]
      have b := card_sdiff_add_card_inter ((K.erase x).erase y) M
      have c := (card_le_card (inter_subset_inter_right (u := M) ((erase_subset y _).trans
        (erase_subset x K)))).trans (lk.overlap ((cov x (lk.sub hx)).2.1 M mx) km)
      omega
    · intro p hp
      have h := (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hp).1).2).2
      exact (form_through _ _).mp ((hu.mem lk (lk.sub h)).mpr h)
    intro p hp
    obtain ⟨a,m⟩ := mem_sdiff.mp hp
    obtain ⟨a,b⟩ := mem_erase.mp a
    obtain ⟨b,c⟩ := mem_erase.mp b
    have e := (zR p (lk.sub c) (d.off_others hk c) m).mpr ⟨b,a⟩
    rw [eT,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left fun e =>
      a (no p (mem_inter.mpr ⟨(hu.mem rich.1 (lk.sub c)).mp e,c⟩) m b)
  obtain ⟨T',e'⟩ := dvK
  exact ((zR x (lk.sub hx) (d.off_others hk hx) xM).mp (by
    rw [eT,e',map_mul,map_mul,(hu.mem lk (lk.sub hx)).mpr hx,zero_mul,mul_zero])).1 rfl
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K M F G : Finset Point} {x y z : Point} {u : Finset Point → Equation}
theorem SevenTriple.narrow (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rich : Rich X D F) : (F ∩ D.biUnion id).card ≤ 1 := by
  obtain ⟨S,cov⟩ : ∃ S : Point → Finset (Finset Point), ∀ x ∈ X, IsCover X x (S x) := by
    choose! S hS using fun x (hx : x ∈ X) => obtain_cover h hx
    exact ⟨S,hS⟩
  exact (d.ten_users h cap cov rich.1 rich.2).1
theorem SevenTriple.rich_unused (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) (hx : x ∈ K) (rich : Rich X D F) :
    F ∉ S x := fun m => by
  have a := (d.inside_hits (cov x ((d.seven K hk).1.sub hx)) hk hx).2 F m
  have b := d.narrow h cap rich
  omega
theorem SevenTriple.marked_once (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (rich : Rich X D F) (zF : z ∈ F) (zD : z ∈ D.biUnion id)
    (zM : z ∈ M) (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (mx : M ∈ S x) (my : M ∈ S y) : x = y := by
  by_contra ne
  have xX := (d.seven K hk).1.sub hx
  have fm : F ≠ M := fun e => d.rich_unused h cap cov hk hx rich (e ▸ mx)
  obtain ⟨w,hw,wM,_⟩ := d.miss_meets cov hk hx hy ne mx my rich (disjoint_left.mpr fun p pM pF => by
    obtain ⟨a,b⟩ := mem_sdiff.mp pF
    exact b (rich.1.meet_once ((cov x xX).2.1 M mx) fm a pM zF zM ▸ zD))
  obtain ⟨wF,wK⟩ := mem_inter.mp hw
  have e := card_le_one.mp (d.narrow h cap rich) w
    (mem_inter.mpr ⟨wF,mem_biUnion.mpr ⟨K,hk,wK⟩⟩) z (mem_inter.mpr ⟨zF,zD⟩)
  exact wM (e ▸ zM)
theorem SevenTriple.vertex_two (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (rF : Rich X D F) (rG : Rich X D G) (fg : F ≠ G)
    {v : Point} (vF : v ∈ F) (vG : v ∈ G) (vM : v ∈ M) (vD : v ∉ D.biUnion id)
    (hk : K ∈ D) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (mx : M ∈ S x) (my : M ∈ S y) (mz : M ∈ S z) :
    ∃ w ∈ (F ∪ G) ∩ K, w ∉ M ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  by_contra! no
  obtain ⟨u,hu⟩ := eqs_exist X
  obtain ⟨R₁,d₁,z₁⟩ := d.shared cov hu hk hx hy xy mx my
  obtain ⟨R₂,d₂,z₂⟩ := d.shared cov hu hk hx hz xz mx mz
  have lk := (d.seven K hk).1
  have lm := (cov x (lk.sub hx)).2.1 M mx
  have fm : F ≠ M := fun e => d.rich_unused h cap cov hk hx rF (e ▸ mx)
  have gm : G ≠ M := fun e => d.rich_unused h cap cov hk hx rG (e ▸ mx)
  have xM := cover_avoids (cov x (lk.sub hx)) mx
  have yM := cover_avoids (cov y (lk.sub hy)) my
  have zM := cover_avoids (cov z (lk.sub hz)) mz
  have o {p : Point} (hp : p ∈ K) := d.off_others hk hp
  obtain ⟨W,dW,zW,vW,w,wK,nw⟩ : ∃ W : Curve, W.totalDegree ≤ 4 ∧
      (∀ p ∈ X, p ∉ (D.erase K).biUnion id → p ∉ M → p ≠ x → p ≠ y → p ≠ z → valAt p W = 0) ∧
      valAt v W = 0 ∧ ∃ w ∈ K, valAt w W ≠ 0 := by
    by_cases v₁ : valAt v R₁ = 0
    · exact ⟨R₁,d₁,fun p pX a b c e _ => (z₁ p pX a b).mpr ⟨c,e⟩,v₁,x,hx,
        fun e => ((z₁ x (lk.sub hx) (o hx) xM).mp e).1 rfl⟩
    refine ⟨C (valAt v R₂) * R₁ - C (valAt v R₁) * R₂,?_,?_,?_,z,hz,?_⟩
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simpa using d₁))
        ((totalDegree_mul _ _).trans (by simpa using d₂)))
    · intro p pX a b c e f
      rw [map_sub,map_mul,map_mul,(z₁ p pX a b).mpr ⟨c,e⟩,(z₂ p pX a b).mpr ⟨c,f⟩]
      ring
    · simp only [map_sub,map_mul,show ∀ c, valAt v (C c) = c from fun c => by simp [valAt]]
      ring
    · simp only [map_sub,map_mul,show ∀ c, valAt z (C c) = c from fun c => by simp [valAt]]
      rw [(z₁ z (lk.sub hz) (o hz) zM).mpr ⟨xz.symm,yz.symm⟩,mul_zero,zero_sub,neg_ne_zero]
      exact mul_ne_zero v₁ fun e => ((z₂ z (lk.sub hz) (o hz) zM).mp e).2 rfl
  have five {L : Finset Point} (r : Rich X D L) (vL : v ∈ L) (lM : L ≠ M) :
      ∀ p ∈ L \ D.biUnion id, valAt p W = 0 := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    by_cases e : p = v
    · exact e ▸ vW
    refine zW p (r.1.sub a) (fun q => b (biUnion_subset_biUnion_of_subset_left _
      (erase_subset _ _) q)) (fun q => e (r.1.meet_once lm lM a q vL vM)) ?_ ?_ ?_
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hx⟩)
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hy⟩)
    · rintro rfl; exact b (mem_biUnion.mpr ⟨K,hk,hz⟩)
  have on {L : Finset Point} (l : IsLine X L) {p : Point} (hp : p ∈ L) : through (u L) p :=
    (form_through _ _).mp ((hu.mem l (l.sub hp)).mpr hp)
  have nW : W ≠ 0 := fun e => nw (by rw [e,map_zero])
  obtain ⟨T,eT⟩ := line_dvd_zeros (hu F rF.1).1 dW (R := F \ D.biUnion id) (by rw [rF.2]; decide)
    (fun p hp => on rF.1 (mem_sdiff.mp hp).1) (five rF vF fm)
  have nT : T ≠ 0 := fun e => nW (by rw [eT,e,mul_zero])
  have dT := factor_degree nW eT (form_deg (hu F rF.1).1) dW
  obtain ⟨V,eV⟩ := line_dvd_zeros (hu G rG.1).1 dT (R := (G \ D.biUnion id).erase v)
    (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨vG,vD⟩),rG.2]; decide)
    (fun p hp => on rG.1 (mem_sdiff.mp (mem_erase.mp hp).2).1) (fun p hp => by
      obtain ⟨a,b⟩ := mem_erase.mp hp
      have e := five rG vG gm p b
      rw [eT,map_mul] at e
      have pG := (mem_sdiff.mp b).1
      exact (mul_eq_zero.mp e).resolve_left fun e =>
        a (rF.1.meet_once rG.1 fg ((hu.mem rF.1 (rG.1.sub pG)).mp e) pG vF vG))
  have dV := factor_degree nT eV (form_deg (hu G rG.1).1) dT
  have km : K ≠ M := fun e => disjoint_left.mp (d.inside_hits (cov x (lk.sub hx)) hk hx).1 mx (e ▸ hk)
  obtain ⟨V',e'⟩ := line_dvd_zeros (hu K lk).1 dV (R := (((K.erase x).erase y).erase z) \ M) (by
      have a : (((K.erase x).erase y).erase z).card = 4 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,mem_erase.mpr ⟨xz.symm,hz⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨xy.symm,hy⟩),card_erase_of_mem hx,(d.seven K hk).2]
      have b := card_sdiff_add_card_inter (((K.erase x).erase y).erase z) M
      have c := (card_le_card (inter_subset_inter_right (u := M) (((erase_subset z _).trans
        (erase_subset y _)).trans (erase_subset x K)))).trans (lk.overlap lm km)
      omega) (fun p hp => on lk (mem_erase.mp (mem_erase.mp (mem_erase.mp
        (mem_sdiff.mp hp).1).2).2).2) (fun p hp => by
      obtain ⟨a,m⟩ := mem_sdiff.mp hp
      obtain ⟨c,a⟩ := mem_erase.mp a
      obtain ⟨b,a⟩ := mem_erase.mp a
      obtain ⟨a,pK⟩ := mem_erase.mp a
      have pX := lk.sub pK
      have e := zW p pX (o pK) m a b c
      rw [eT,eV,map_mul,map_mul] at e
      rcases mul_eq_zero.mp e with e | e
      · exact (c (no p (mem_inter.mpr ⟨mem_union_left _ ((hu.mem rF.1 pX).mp e),pK⟩) m a b)).elim
      rcases mul_eq_zero.mp e with e | e
      · exact (c (no p (mem_inter.mpr ⟨mem_union_right _ ((hu.mem rG.1 pX).mp e),pK⟩) m a b)).elim
      exact e)
  apply nw
  rw [eT,eV,e',map_mul,map_mul,map_mul,(hu.mem lk (lk.sub wK)).mpr wK]
  ring
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K L M A B : Finset Point} {x y z : Point}
def node (L M : Finset Point) : Point := if h : (M ∩ L).Nonempty then h.choose else (0,0)
theorem node_mem (h : (M ∩ L).Nonempty) : node L M ∈ M ∧ node L M ∈ L := by
  rw [node,dif_pos h]
  exact mem_inter.mp h.choose_spec
theorem node_eq (hl : IsLine X L) (hm : IsLine X M) (ne : L ≠ M) {p : Point} (pm : p ∈ M)
    (pl : p ∈ L) : node L M = p :=
  have h := node_mem (L := L) (M := M) ⟨p,mem_inter.mpr ⟨pm,pl⟩⟩
  hl.meet_once hm ne h.2 h.1 pl pm
theorem SevenTriple.cover_nodes (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) (hx : x ∈ K) (hl : L ∈ D) :
    ∀ p ∈ L.erase x, ∃ M ∈ S x, p ∈ M ∧ node L M = p := by
  intro p hp
  obtain ⟨ne,pl⟩ := mem_erase.mp hp
  have c := cov x ((d.seven K hk).1.sub hx)
  have : p ∈ (S x).biUnion id := by
    rw [c.2.2]; exact mem_erase.mpr ⟨ne,(d.seven L hl).1.sub pl⟩
  obtain ⟨M,hM,pM⟩ := mem_biUnion.mp this
  exact ⟨M,hM,pM,node_eq (d.seven L hl).1 (c.2.1 M hM) (fun e =>
    disjoint_left.mp (d.inside_hits c hk hx).1 hM (e ▸ hl)) pM pl⟩
theorem SevenTriple.cross_nodes (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) (hx : x ∈ K) (hl : L ∈ D) (ne : L ≠ K) :
    (∀ M ∈ S x, (M ∩ L).Nonempty) ∧
      ∀ {G : Type} [CommGroup G] (g : Point → G), ∏ M ∈ S x, g (node L M) = ∏ p ∈ L, g p := by
  have xl : x ∉ L := disjoint_right.mp (d.apart L hl K hk ne) hx
  have ex := d.cover_nodes cov hk hx hl
  rw [erase_eq_of_notMem xl] at ex
  choose! f hf using ex
  have inj : Set.InjOn f L := fun p hp q hq e => by rw [← (hf p hp).2.2,e,(hf q hq).2.2]
  have im : L.image f = S x := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun p hp => (hf p hp).1)
    rw [card_image_of_injOn inj,(d.seven L hl).2,(cov x ((d.seven K hk).1.sub hx)).1]
  constructor
  · intro M hM
    rw [← im] at hM
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hM
    exact ⟨p,mem_inter.mpr ⟨(hf p hp).2.1,hp⟩⟩
  intro G _ g
  rw [← im,prod_image inj]
  exact prod_congr rfl fun p hp => by rw [(hf p hp).2.2]
def ev (u : Equation) (p : Point) : ℝ := u.1*p.1+u.2.1*p.2+u.2.2
theorem slide {w : Equation} (hw : proper w) {a b : Point} (ha : ev w a = 0) (hb : ev w b = 0) :
    ∃ s : ℝ, ∀ u, ev u b = ev u a + s*(u.1*w.2.1-u.2.1*w.1) := by
  unfold ev at *
  have pos : w.1^2+w.2.1^2 ≠ 0 := by rcases hw with h | h <;> positivity
  refine ⟨((b.1-a.1)*w.2.1-(b.2-a.2)*w.1)/(w.1^2+w.2.1^2),fun u => ?_⟩
  field_simp
  linear_combination (u.1*w.1+u.2.1*w.2.1)*(hb-ha)
theorem same_of_two {α η : Equation} (hα : proper α) {p q : Point} (ne : p ≠ q)
    (ap : ev α p = 0) (aq : ev α q = 0) (hp : ev η p = 0) (hq : ev η q = 0) :
    ∃ c : ℝ, η = (c*α.1,c*α.2.1,c*α.2.2) := by
  unfold ev at *
  have det : η.1*α.2.1-η.2.1*α.1 = 0 := by
    by_contra det
    apply ne
    have a : (η.1*α.2.1-η.2.1*α.1)*(p.1-q.1) = 0 := by linear_combination α.2.1*(hp-hq)-η.2.1*(ap-aq)
    have b : (η.1*α.2.1-η.2.1*α.1)*(p.2-q.2) = 0 := by linear_combination η.1*(ap-aq)-α.1*(hp-hq)
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left det))
      (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left det))
  obtain ⟨c,a,b⟩ : ∃ c : ℝ, η.1 = c*α.1 ∧ η.2.1 = c*α.2.1 := by
    rcases hα with h | h
    · exact ⟨η.1/α.1,(div_mul_cancel₀ _ h).symm,by field_simp; linarith⟩
    · exact ⟨η.2.1/α.2.1,by field_simp; linarith,(div_mul_cancel₀ _ h).symm⟩
  refine ⟨c,Prod.ext a (Prod.ext b ?_)⟩
  rw [a,b] at hp
  change η.2.2 = c*α.2.2
  linear_combination hp-c*ap
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {K L M A B : Finset Point} {x y z : Point}
def det3 (a b c : Equation) : ℝ := a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - a.2.1*(b.1*c.2.2-b.2.2*c.1)
  + a.2.2*(b.1*c.2.1-b.2.1*c.1)
theorem det_dep {a b c : Equation} (h : det3 a b c = 0) : ∃ r s t : ℝ, (r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) ∧
    ∀ p, r * ev a p + s * ev b p + t * ev c p = 0 := by
  have e : Matrix.det !![a.1,a.2.1,a.2.2;b.1,b.2.1,b.2.2;c.1,c.2.1,c.2.2] = 0 := by
    rw [Matrix.det_fin_three]
    simp [det3] at h ⊢
    linarith
  obtain ⟨v,nv,hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr e
  refine ⟨v 0,v 1,v 2,?_,fun p => ?_⟩
  · by_contra! no
    exact nv (by ext i; fin_cases i; exacts [no.1,no.2.1,no.2.2])
  have h₀ := congrFun hv 0
  have h₁ := congrFun hv 1
  have h₂ := congrFun hv 2
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three] at h₀ h₁ h₂
  unfold ev
  linear_combination p.1*h₀+p.2*h₁+h₂
theorem SevenTriple.miss_once (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x))
    (hk : K ∈ D) {F : Finset Point} (rich : Rich X D F) (dis : Disjoint F K)
    (miss : Disjoint M (F \ D.biUnion id)) : (K.filter (M ∈ S ·)).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx,mx⟩ := mem_filter.mp hx
  obtain ⟨hy,my⟩ := mem_filter.mp hy
  by_contra ne
  obtain ⟨z,hz,_⟩ := d.miss_meets cov hk hx hy ne mx my rich miss
  exact disjoint_left.mp dis (mem_inter.mp hz).1 (mem_inter.mp hz).2
theorem SevenTriple.vertex_twice (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) {F G : Finset Point} (rF : Rich X D F)
    (rG : Rich X D G) (fg : F ≠ G) (dF : Disjoint F K) (dG : Disjoint G K) {v : Point}
    (vF : v ∈ F) (vG : v ∈ G) (vM : v ∈ M) (vD : v ∉ D.biUnion id) :
    (K.filter (M ∈ S ·)).card ≤ 2 := by
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp big
  obtain ⟨hx,mx⟩ := mem_filter.mp hx
  obtain ⟨hy,my⟩ := mem_filter.mp hy
  obtain ⟨hz,mz⟩ := mem_filter.mp hz
  obtain ⟨w,hw,_⟩ := d.vertex_two h cap cov rF rG fg vF vG vM vD hk hx hy hz xy xz yz mx my mz
  obtain ⟨a,b⟩ := mem_inter.mp hw
  rcases mem_union.mp a with a | a
  · exact disjoint_left.mp dF a b
  · exact disjoint_left.mp dG a b
end
end OMA.S_g_gasca_maeztu_7
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1.H1.lean#L2362-L2860 (via LTS Wiki)
-- Credit: @drdedge
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
namespace Exchange
open Finset
open scoped Classical
def jump (i j m : ℕ) (neg : Bool) (k : ℕ) : ℕ :=
  if k = i ∨ 7 < k then 8 else
    let r := if i < k then k-1 else k
    let p := if i < m then m-1 else m
    let q := if neg then (r+7-p)%7 else (p+13-r)%7
    if j ≤ q then q+1 else q
def run (f g : ℕ → ℕ) : List Bool → ℕ → ℕ
  | [], k => k
  | c :: w, k => if k < 8 then run f g w (bif c then f k else g k) else 8
def clash (f g : ℕ → ℕ) (v w : List Bool) : Bool :=
  decide (3 ≤ ((List.range 8).filter fun k => decide (run f g v k < 8 ∧ run f g v k = run f g w k)).length)
    && (List.range 8).any fun k => decide (run f g v k < 8 ∧ run f g w k < 8 ∧ run f g v k ≠ run f g w k)
def spiral (f g : ℕ → ℕ) : Bool := (List.range 8).any fun a =>
  let b := f a; let c := f b; let d := f c; let e := f d; let h := f e
  decide (b < 8 ∧ c < 8 ∧ d < 8 ∧ e < 8 ∧ h < 8 ∧
    ((g a = b ∧ g b = d ∧ g d = h) ∨ (g a = c ∧ g c = e ∧ g e = h)))
def settled (f g : ℕ → ℕ) : Bool :=
  (List.range 8).any (fun k => decide (f k = k ∨ g k = k ∨ (f k < 8 ∧ f (f k) = k) ∨ (g k < 8 ∧ g (g k) = k)))
  || decide (3 ≤ ((List.range 8).filter fun k => decide (f k < 8 ∧ g (f k) = k)).length)
  || clash f g [true,false] [false,true] || clash f g [true] [false]
  || clash f g [true,false,true] [false,true,false] || clash f g [] [false,false,false]
  || clash f g [] [true,true,true] || clash f g [] [false,false,true] || clash f g [] [true,false,true]
  || spiral f g || spiral g f
theorem all_settled : ∀ i < 8, ∀ j < 8, ∀ m < 9, ∀ a b : Bool, i ≠ j →
    settled (jump i j m a) (jump j i m b) = true := by decide +kernel
def Moves (t : ℕ → ℝ) (α β : ℝ) (f : ℕ → ℕ) : Prop := ∀ k < 8, f k < 8 → t (f k) * t k = α * t k + β
def act (α β γ δ : ℝ) : List Bool → ℝ × ℝ → ℝ × ℝ
  | [], p => p
  | c :: w, p => act α β γ δ w (bif c then (α*p.1+β*p.2,p.1) else (γ*p.1+δ*p.2,p.1))
theorem act_linear (α β γ δ : ℝ) (w : List Bool) :
    ∃ a b c d : ℝ, ∀ p, act α β γ δ w p = (a*p.1+b*p.2,c*p.1+d*p.2) := by
  induction w with
  | nil => exact ⟨1,0,0,1,fun p => by simp [act]⟩
  | cons c w ih =>
    obtain ⟨a,b,c',d,h⟩ := ih
    cases c
    · exact ⟨a*γ+b,a*δ,c'*γ+d,c'*δ,fun p => by simp only [act,h,cond_false]; ext <;> simp <;> ring⟩
    · exact ⟨a*α+b,a*β,c'*α+d,c'*β,fun p => by simp only [act,h,cond_true]; ext <;> simp <;> ring⟩
variable {t : ℕ → ℝ} {f g : ℕ → ℕ} {α β γ δ : ℝ}
theorem run_big (w : List Bool) {k : ℕ} (h : 8 ≤ k) : 8 ≤ run f g w k := by
  cases w with
  | nil => exact h
  | cons c w => simp [run,not_lt.mpr h]
theorem act_run (nz : ∀ k < 8, t k ≠ 0) (hf : Moves t α β f) (hg : Moves t γ δ g) (w : List Bool) :
    ∀ {k : ℕ} {r : ℝ}, r ≠ 0 → run f g w k < 8 →
      ∃ s : ℝ, s ≠ 0 ∧ act α β γ δ w (r*t k,r) = (s*t (run f g w k),s) := by
  induction w with
  | nil => exact fun {k r} hr _ => ⟨r,hr,rfl⟩
  | cons c w ih =>
    intro k r hr h
    have hk : k < 8 := by by_contra q; simp [run,q] at h
    simp only [run,hk,if_true] at h ⊢
    have hc : (bif c then f k else g k) < 8 := by
      by_contra q; exact absurd h (not_lt.mpr (run_big w (not_lt.mp q)))
    obtain ⟨s,hs,e⟩ := ih (r := r*t k) (mul_ne_zero hr (nz k hk)) h
    refine ⟨s,hs,?_⟩
    rw [← e,act]
    congr 1
    cases c
    · have := hg k hk hc
      simp only [cond_false] at this ⊢
      ext <;> simp; linear_combination -r*this
    · have := hf k hk hc
      simp only [cond_true] at this ⊢
      ext <;> simp; linear_combination -r*this
theorem quad_zero {a b c x y z : ℝ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a*x^2+b*x+c = 0) (hy : a*y^2+b*y+c = 0) (hz : a*z^2+b*z+c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e1 : a*(x+y)+b = 0 := mul_left_cancel₀ (sub_ne_zero.mpr xy) (by linear_combination hx-hy)
  have e2 : a*(x+z)+b = 0 := mul_left_cancel₀ (sub_ne_zero.mpr xz) (by linear_combination hx-hz)
  have ha : a = 0 := mul_left_cancel₀ (sub_ne_zero.mpr yz) (by linear_combination e1-e2)
  subst ha
  have hb : b = 0 := by linear_combination e1
  subst hb
  exact ⟨rfl,rfl,by linear_combination hx⟩
theorem three_of_length {p : ℕ → Bool} (h : 3 ≤ ((List.range 8).filter p).length) :
    ∃ x < 8, ∃ y < 8, ∃ z < 8, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ p x = true ∧ p y = true ∧ p z = true := by
  have nd := (List.nodup_range (n := 8)).filter p
  rw [← List.toFinset_card_of_nodup nd] at h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp h
  simp only [List.mem_toFinset,List.mem_filter,List.mem_range] at hx hy hz
  exact ⟨x,hx.1,y,hy.1,z,hz.1,xy,xz,yz,hx.2,hy.2,hz.2⟩
theorem no_clash (inj : ∀ k < 8, ∀ l < 8, t k = t l → k = l) (nz : ∀ k < 8, t k ≠ 0)
    (hf : Moves t α β f) (hg : Moves t γ δ g) (v w : List Bool) : clash f g v w = false := by
  by_contra q
  rw [Bool.not_eq_false,clash,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at q
  obtain ⟨three,k,hk,no⟩ := q
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,px,py,pz⟩ := three_of_length three
  simp only [decide_eq_true_eq,List.mem_range] at px py pz no hk
  obtain ⟨a,b,c,d,ev⟩ := act_linear α β γ δ v
  obtain ⟨a',b',c',d',ew⟩ := act_linear α β γ δ w
  have key (n : ℕ) (h : run f g v n < 8) (h' : run f g w n < 8) :
      ∃ r s : ℝ, r ≠ 0 ∧ s ≠ 0 ∧ r*s*(t (run f g v n)-t (run f g w n)) =
        (a*c'-a'*c)*t n^2+(a*d'+b*c'-a'*d-b'*c)*t n+(b*d'-b'*d) := by
    obtain ⟨r,hr,er⟩ := act_run nz hf hg v one_ne_zero h
    obtain ⟨s,hs,es⟩ := act_run nz hf hg w one_ne_zero h'
    rw [ev] at er; rw [ew] at es
    simp only [Prod.mk.injEq,one_mul,mul_one] at er es
    refine ⟨r,s,hr,hs,?_⟩
    calc r*s*(t (run f g v n)-t (run f g w n)) = (r*t (run f g v n))*s-(s*t (run f g w n))*r := by ring
      _ = _ := by rw [← er.1,← es.1,← er.2,← es.2]; ring
  have zero (n : ℕ) (h : run f g v n < 8 ∧ run f g v n = run f g w n) :
      (a*c'-a'*c)*t n^2+(a*d'+b*c'-a'*d-b'*c)*t n+(b*d'-b'*d) = 0 := by
    obtain ⟨r,s,_,_,e⟩ := key n h.1 (h.2 ▸ h.1)
    rw [← e,h.2,sub_self,mul_zero]
  obtain ⟨z1,z2,z3⟩ := quad_zero (fun e => xy (inj _ hx _ hy e)) (fun e => xz (inj _ hx _ hz e))
    (fun e => yz (inj _ hy _ hz e)) (zero x px) (zero y py) (zero z pz)
  obtain ⟨r,s,hr,hs,e⟩ := key k no.1 no.2.1
  rw [z1,z2,z3] at e
  have : t (run f g v k)-t (run f g w k) = 0 := by
    simpa [hr,hs] using e
  exact no.2.2 (inj _ no.1 _ no.2.1 (sub_eq_zero.mp this))
theorem no_spiral (inj : ∀ k < 8, ∀ l < 8, t k = t l → k = l) (nz : ∀ k < 8, t k ≠ 0)
    (hf : Moves t α β f) (hg : Moves t γ δ g) (hα : α ≠ 0) (hβ : β ≠ 0) (fix : ∀ k < 8, f k ≠ k) :
    spiral f g = false := by
  by_contra q
  rw [Bool.not_eq_false,spiral,List.any_eq_true] at q
  obtain ⟨a,ha,q⟩ := q
  simp only [decide_eq_true_eq,List.mem_range] at ha q
  obtain ⟨hb,hc,hd,he,hh,q⟩ := q
  have e1 := hf _ ha hb
  have e2 := hf _ hb hc
  have e3 := hf _ hc hd
  have e4 := hf _ hd he
  have e5 := hf _ he hh
  have n1 := nz _ ha
  have n2 := nz _ hb
  have n3 := nz _ hc
  have n4 := nz _ hd
  have n5 := nz _ he
  have n6 := nz _ hh
  have ne : t a ^ 2 - α * t a - β ≠ 0 := fun z => fix a ha (inj _ hb _ ha
    (mul_right_cancel₀ n1 (by linear_combination e1-z)))
  have key (u1 u2 u3 w1 w2 w3 k1 k2 k3 : ℝ) (h1 : w1 = γ*u1+δ*k1) (h2 : w2 = γ*u2+δ*k2)
      (h3 : w3 = γ*u3+δ*k3) : (w2*k1-w1*k2)*(u3*k1-u1*k3) = (w3*k1-w1*k3)*(u2*k1-u1*k2) := by
    rw [h1,h2,h3]; ring
  generalize f (f (f (f (f a)))) = i6 at *
  generalize f (f (f (f a))) = i5 at *
  generalize f (f (f a)) = i4 at *
  generalize f (f a) = i3 at *
  generalize f a = i2 at *
  have p2 : t i2 * t a = α*t a+β := e1
  have p3 : t i3 * (t i2 * t a) = α*(α*t a+β)+β*t a := by linear_combination t a*e2+α*p2
  have p4 : t i4 * (t i3 * (t i2 * t a)) = α*(α*(α*t a+β)+β*t a)+β*(α*t a+β) := by
    linear_combination (t i2*t a)*e3+α*p3+β*p2
  have p5 : t i5 * (t i4 * (t i3 * (t i2 * t a))) =
      α*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))+β*(α*(α*t a+β)+β*t a) := by
    linear_combination (t i3*(t i2*t a))*e4+α*p4+β*p3
  have p6 : t i6 * (t i5 * (t i4 * (t i3 * (t i2 * t a)))) =
      α*(α*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))+β*(α*(α*t a+β)+β*t a))+
        β*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β)) := by
    linear_combination (t i4*(t i3*(t i2*t a)))*e5+α*p5+β*p4
  have q2 := mul_ne_zero n2 n1
  have q3 := mul_ne_zero n3 q2
  have q4 := mul_ne_zero n4 q3
  have q5 := mul_ne_zero n5 q4
  have q6 := mul_ne_zero n6 q5
  rcases q with ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩
  · have h1 := hg _ ha (r1 ▸ hb)
    have h2 := hg _ hb (r2 ▸ hd)
    have h3 := hg _ hd (r3 ▸ hh)
    rw [r1] at h1; rw [r2] at h2; rw [r3] at h3
    have := key (t a) (t i2*t a*(t i3*(t i2*t a))) (t i4*(t i3*(t i2*t a))*(t i5*(t i4*(t i3*(t i2*t a)))))
      (t i2*t a) (t i2*t a*(t i4*(t i3*(t i2*t a)))) (t i4*(t i3*(t i2*t a))*(t i6*(t i5*(t i4*(t i3*(t i2*t a))))))
      1 (t a*(t i3*(t i2*t a))) (t i3*(t i2*t a)*(t i5*(t i4*(t i3*(t i2*t a)))))
      (by linear_combination h1) (by linear_combination (t a*(t i3*(t i2*t a)))*h2)
      (by linear_combination (t i3*(t i2*t a)*(t i5*(t i4*(t i3*(t i2*t a)))))*h3)
    rw [p6,p5,p4,p3,p2] at this
    rw [p6] at q6
    have z : α*β^2*(t a^2-α*t a-β)^2*
        (α*(α*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))+β*(α*(α*t a+β)+β*t a))+
        β*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))) = 0 := by linear_combination this
    simp only [mul_eq_zero,pow_eq_zero_iff,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at z
    tauto
  · have h1 := hg _ ha (r1 ▸ hc)
    have h2 := hg _ hc (r2 ▸ he)
    have h3 := hg _ he (r3 ▸ hh)
    rw [r1] at h1; rw [r2] at h2; rw [r3] at h3
    have := key (t a*(t i2*t a)) (t i3*(t i2*t a)*(t i4*(t i3*(t i2*t a))))
      (t i5*(t i4*(t i3*(t i2*t a)))*(t i5*(t i4*(t i3*(t i2*t a)))))
      (t a*(t i3*(t i2*t a))) (t i3*(t i2*t a)*(t i5*(t i4*(t i3*(t i2*t a)))))
      (t i5*(t i4*(t i3*(t i2*t a)))*(t i6*(t i5*(t i4*(t i3*(t i2*t a))))))
      (t i2*t a) (t i2*t a*(t i4*(t i3*(t i2*t a)))) (t i4*(t i3*(t i2*t a))*(t i5*(t i4*(t i3*(t i2*t a)))))
      (by linear_combination (t i2*t a)*h1) (by linear_combination (t i2*t a*(t i4*(t i3*(t i2*t a))))*h2)
      (by linear_combination (t i4*(t i3*(t i2*t a))*(t i5*(t i4*(t i3*(t i2*t a)))))*h3)
    rw [p6,p5,p4,p3,p2] at this
    rw [p5] at q5
    rw [p2] at q2
    have z : α*β^5*(α*t a+β)*(t a^2-α*t a-β)^2*
        (α*(α*(α*(α*t a+β)+β*t a)+β*(α*t a+β))+β*(α*(α*t a+β)+β*t a)) = 0 := by
      linear_combination -this
    simp only [mul_eq_zero,pow_eq_zero_iff,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at z
    tauto
theorem not_settled (inj : ∀ k < 8, ∀ l < 8, t k = t l → k = l) (nz : ∀ k < 8, t k ≠ 0)
    (hf : Moves t α β f) (hg : Moves t γ δ g) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (ff : ∀ k < 8, f k ≠ k) (fg : ∀ k < 8, g k ≠ k) : settled f g = false := by
  have two {h : ℕ → ℕ} {a b : ℝ} (hh : Moves t a b h) (ha : a ≠ 0) (fh : ∀ k < 8, h k ≠ k) :
      ∀ k < 8, h k < 8 → h (h k) ≠ k := fun k hk l e => by
    have e1 := hh k hk l
    have e2 := hh _ l (e.symm ▸ hk)
    rw [e] at e2
    exact fh k hk (inj _ l _ hk (mul_left_cancel₀ ha (by linear_combination e1-e2)))
  simp only [settled,no_clash inj nz hf hg,no_spiral inj nz hf hg hα hβ ff,
    no_spiral inj nz hg hf hγ hδ fg,Bool.or_false,Bool.or_eq_false_iff]
  constructor
  · rw [List.any_eq_false]
    intro k hk
    simp only [decide_eq_true_eq,List.mem_range] at hk ⊢
    rintro (e | e | ⟨l,e⟩ | ⟨l,e⟩)
    · exact ff k hk e
    · exact fg k hk e
    · exact two hf hα ff k hk l e
    · exact two hg hγ fg k hk l e
  · by_contra q
    rw [decide_eq_false_iff_not,not_not] at q
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,px,py,pz⟩ := three_of_length q
    simp only [decide_eq_true_eq] at px py pz
    have quad (k : ℕ) (hk : k < 8) (h : f k < 8 ∧ g (f k) = k) :
        α*t k^2+(β-δ-γ*α)*t k+(-γ*β) = 0 := by
      have e1 := hf k hk h.1
      have e2 := hg _ h.1 (h.2.symm ▸ hk)
      rw [h.2] at e2
      linear_combination (γ-t k)*e1+t k*e2
    exact hα (quad_zero (fun e => xy (inj _ hx _ hy e)) (fun e => xz (inj _ hx _ hz e))
      (fun e => yz (inj _ hy _ hz e)) (quad x hx px) (quad y hy py) (quad z hz pz)).1
end Exchange
end
end OMA.S_g_gasca_maeztu_7
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
namespace Exchange
open Finset
open scoped Classical
def below (m : ℕ) (neg : Bool) (k' k : ℕ) : Bool :=
  if k' < m ↔ k < m then (if neg then decide (k' < k) else decide (k < k'))
  else if neg then decide (k < m) else decide (k' < m)
theorem rank_target : ∀ j < 8, ∀ l < 8, l ≠ j →
    ((range 8).filter fun x => x ≠ j ∧ x < l).card = if j < l then l-1 else l := by decide +kernel
theorem rank_source : ∀ i < 8, ∀ m < 9, ∀ a : Bool, ∀ k < 8, k ≠ i →
    ((range 8).filter fun x => x ≠ i ∧ below m a x k = true).card =
      (let r := if i < k then k-1 else k
       let p := if i < m then m-1 else m
       if a then (r+7-p)%7 else (p+13-r)%7) := by decide +kernel
theorem mirror_fixed : ∀ i < 8, ∀ m < 9, ∃ k < 8, jump i i m false k = k := by decide +kernel
variable {t : ℕ → ℝ} {α β γ δ : ℝ} {i j m : ℕ}
theorem image_order (nz : ∀ k < 8, t k ≠ 0) (mono : ∀ k < 8, ∀ l < 8, (t k < t l ↔ k < l))
    (cut : ∀ k < 8, (t k < 0 ↔ k < m)) (hβ : β ≠ 0) {k l : ℕ} (hk : k < 8) (hl : l < 8) :
    α+β/t k < α+β/t l ↔ below m (decide (β < 0)) k l = true := by
  have nk := nz k hk
  have nl := nz l hl
  have e : β/t l-β/t k = β*(t k-t l)/(t k*t l) := by field_simp
  have base : α+β/t k < α+β/t l ↔ 0 < β*(t k-t l)/(t k*t l) := by
    rw [← e]; constructor <;> intro h <;> linarith
  rw [base]
  have ck := cut k hk
  have cl := cut l hl
  rcases lt_or_gt_of_ne hβ with b | b
  · rw [show decide (β < 0) = true from decide_eq_true b]
    unfold below
    by_cases s : (k < m ↔ l < m)
    · have pos : 0 < t k*t l := by
        by_cases c : k < m
        · exact mul_pos_of_neg_of_neg (ck.mpr c) (cl.mpr (s.mp c))
        · exact mul_pos (lt_of_le_of_ne (not_lt.mp (fun q => c (ck.mp q))) nk.symm)
            (lt_of_le_of_ne (not_lt.mp (fun q => c (s.mpr (cl.mp q)))) nl.symm)
      simp only [s,if_true,decide_eq_true_eq]
      rw [div_pos_iff_of_pos_right pos,← mono k hk l hl]
      constructor
      · intro h; by_contra q; nlinarith [not_lt.mp q]
      · intro h; nlinarith
    · simp only [s,if_false,if_true,decide_eq_true_eq]
      by_cases c : k < m
      · have c' : ¬ l < m := fun q => s ⟨fun _ => q,fun _ => c⟩
        have hk0 := ck.mpr c
        have hl0 := lt_of_le_of_ne (not_lt.mp (fun q => c' (cl.mp q))) nl.symm
        simp only [c',iff_false,not_lt]
        exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) (by nlinarith)
      · have c' : l < m := by by_contra q; exact s ⟨fun h => absurd h c,fun h => absurd h q⟩
        have hl0 := cl.mpr c'
        have hk0 := lt_of_le_of_ne (not_lt.mp (fun q => c (ck.mp q))) nk.symm
        simp only [c',iff_true]
        exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  · rw [show decide (β < 0) = false from decide_eq_false (not_lt.mpr b.le)]
    unfold below
    by_cases s : (k < m ↔ l < m)
    · have pos : 0 < t k*t l := by
        by_cases c : k < m
        · exact mul_pos_of_neg_of_neg (ck.mpr c) (cl.mpr (s.mp c))
        · exact mul_pos (lt_of_le_of_ne (not_lt.mp (fun q => c (ck.mp q))) nk.symm)
            (lt_of_le_of_ne (not_lt.mp (fun q => c (s.mpr (cl.mp q)))) nl.symm)
      simp only [s,if_true,Bool.false_eq_true,if_false,decide_eq_true_eq]
      rw [div_pos_iff_of_pos_right pos,← mono l hl k hk]
      constructor
      · intro h; by_contra q; nlinarith [not_lt.mp q]
      · intro h; nlinarith
    · simp only [s,Bool.false_eq_true,if_false,decide_eq_true_eq]
      by_cases c : k < m
      · have c' : ¬ l < m := fun q => s ⟨fun _ => q,fun _ => c⟩
        have hk0 := ck.mpr c
        have hl0 := lt_of_le_of_ne (not_lt.mp (fun q => c' (cl.mp q))) nl.symm
        simp only [c,iff_true]
        exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
      · have c' : l < m := by by_contra q; exact s ⟨fun h => absurd h c,fun h => absurd h q⟩
        have hl0 := cl.mpr c'
        have hk0 := lt_of_le_of_ne (not_lt.mp (fun q => c (ck.mp q))) nk.symm
        simp only [c,iff_false,not_lt]
        exact div_nonpos_of_nonneg_of_nonpos (by nlinarith) (by nlinarith)
theorem order_pat (nz : ∀ k < 8, t k ≠ 0) (mono : ∀ k < 8, ∀ l < 8, (t k < t l ↔ k < l)) (hm : m < 9)
    (cut : ∀ k < 8, (t k < 0 ↔ k < m)) (hβ : β ≠ 0) (hi : i < 8) (hj : j < 8)
    (maps : ∀ k < 8, k ≠ i → ∃ l < 8, l ≠ j ∧ α+β/t k = t l) :
    ∀ k < 8, k ≠ i → jump i j m (decide (β < 0)) k < 8 ∧ α+β/t k = t (jump i j m (decide (β < 0)) k) := by
  choose! p p8 pj hp using maps
  intro k hk ki
  have inj : ∀ x < 8, ∀ y < 8, t x = t y → x = y := fun x hx y hy e => by
    have a := mono x hx y hy
    have b := mono y hy x hx
    rw [e] at a b
    simp only [lt_self_iff_false,false_iff] at a b
    omega
  have pinj : Set.InjOn p ((range 8).erase i : Finset ℕ) := by
    intro x hx y hy e
    simp only [coe_erase,coe_range,Set.mem_sdiff,Set.mem_Iio,Set.mem_singleton_iff] at hx hy
    have q : α+β/t x = α+β/t y := by rw [hp x hx.1 hx.2,hp y hy.1 hy.2,e]
    have := nz x hx.1
    have := nz y hy.1
    have q' : β/t x = β/t y := add_left_cancel q
    rw [div_eq_div_iff (nz x hx.1) (nz y hy.1)] at q'
    exact inj x hx.1 y hy.1 (mul_left_cancel₀ hβ q'.symm)
  have im : ((range 8).erase i).image p = (range 8).erase j := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      simp only [mem_erase,mem_range] at hx ⊢
      exact ⟨pj x hx.2 hx.1,p8 x hx.2 hx.1⟩
    · rw [card_image_of_injOn pinj,card_erase_of_mem (mem_range.mpr hi),card_erase_of_mem (mem_range.mpr hj)]
  have count : ((range 8).filter fun x => x ≠ i ∧ below m (decide (β < 0)) x k = true).card =
      ((range 8).filter fun x => x ≠ j ∧ x < p k).card := by
    have : ((range 8).filter fun x => x ≠ j ∧ x < p k) =
        ((range 8).filter fun x => x ≠ i ∧ below m (decide (β < 0)) x k = true).image p := by
      ext y
      simp only [mem_filter,mem_range,mem_image]
      constructor
      · rintro ⟨y8,yj,yk⟩
        have : y ∈ ((range 8).erase i).image p := im ▸ mem_erase.mpr ⟨yj,mem_range.mpr y8⟩
        obtain ⟨x,hx,rfl⟩ := mem_image.mp this
        simp only [mem_erase,mem_range] at hx
        refine ⟨x,⟨hx.2,hx.1,?_⟩,rfl⟩
        rw [← image_order (α := α) nz mono cut hβ hx.2 hk,hp x hx.2 hx.1,hp k hk ki]
        exact (mono _ (p8 x hx.2 hx.1) _ (p8 k hk ki)).mpr yk
      · rintro ⟨x,⟨x8,xi,b⟩,rfl⟩
        refine ⟨p8 x x8 xi,pj x x8 xi,?_⟩
        rw [← image_order (α := α) nz mono cut hβ x8 hk,hp x x8 xi,hp k hk ki] at b
        exact (mono _ (p8 x x8 xi) _ (p8 k hk ki)).mp b
    rw [this,card_image_of_injOn]
    exact pinj.mono fun x hx => by
      simp only [coe_filter,Set.mem_ofPred_eq,mem_range] at hx
      simp only [coe_erase,coe_range,Set.mem_sdiff,Set.mem_Iio,Set.mem_singleton_iff]
      exact ⟨hx.1,hx.2.1⟩
  rw [rank_source i hi m hm _ k hk ki,rank_target j hj _ (p8 k hk ki) (pj k hk ki)] at count
  have pk := p8 k hk ki
  have pjk := pj k hk ki
  have e : jump i j m (decide (β < 0)) k = p k := by
    unfold jump
    rw [if_neg (by omega)]
    simp only at count ⊢
    rw [count]
    split_ifs <;> omega
  rw [e]
  exact ⟨pk,hp k hk ki⟩
theorem no_exchange {S T : Finset ℝ} (cS : S.card = 7) (cT : T.card = 7) (zS : (0:ℝ) ∉ S)
    (zT : (0:ℝ) ∉ T) (com : 6 ≤ (S ∩ T).card) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (F : ∀ s ∈ S, α+β/s ∈ T) (G : ∀ s ∈ T, γ+δ/s ∈ S) (fF : ∀ s ∈ S, α+β/s ≠ s)
    (fG : ∀ s ∈ T, γ+δ/s ≠ s) : S = T ∧ α = γ ∧ β = δ := by
  obtain ⟨U,cU,zU,a,ha,b,hb,eS,eT⟩ : ∃ U : Finset ℝ, U.card = 8 ∧ (0:ℝ) ∉ U ∧ ∃ a ∈ U, ∃ b ∈ U,
      S = U.erase a ∧ T = U.erase b := by
    by_cases e : S = T
    · subst e
      obtain ⟨M,hM⟩ := Infinite.exists_notMem_finset (insert 0 S)
      rw [mem_insert,not_or] at hM
      refine ⟨insert M S,by rw [card_insert_of_notMem hM.2,cS],?_,M,mem_insert_self _ _,M,
        mem_insert_self _ _,(erase_insert hM.2).symm,(erase_insert hM.2).symm⟩
      rw [mem_insert,not_or]
      exact ⟨Ne.symm hM.1,zS⟩
    · have six : (S ∩ T).card = 6 := by
        by_contra q
        have : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
        have : S ⊆ T := inter_eq_left.mp this
        exact e (eq_of_subset_of_card_le this (by omega))
      have cU : (S ∪ T).card = 8 := by have := card_union_add_card_inter S T; omega
      have miss {V : Finset ℝ} (sub : V ⊆ S ∪ T) (c : V.card = 7) : ∃ a ∈ S ∪ T, V = (S ∪ T).erase a := by
        have : ((S ∪ T) \ V).card = 1 := by rw [card_sdiff_of_subset sub]; omega
        obtain ⟨a,ha⟩ := card_eq_one.mp this
        have ha' : a ∈ (S ∪ T) \ V := ha ▸ mem_singleton_self a
        refine ⟨a,(mem_sdiff.mp ha').1,eq_of_subset_of_card_le (fun x hx => mem_erase.mpr
          ⟨fun q => (mem_sdiff.mp ha').2 (q ▸ hx),sub hx⟩) ?_⟩
        rw [card_erase_of_mem (mem_sdiff.mp ha').1]; omega
      obtain ⟨a,ha,eS⟩ := miss subset_union_left cS
      obtain ⟨b,hb,eT⟩ := miss subset_union_right cT
      exact ⟨S ∪ T,cU,by rw [mem_union,not_or]; exact ⟨zS,zT⟩,a,ha,b,hb,eS,eT⟩
  let o := U.orderEmbOfFin cU
  let t : ℕ → ℝ := fun k => if h : k < 8 then o ⟨k,h⟩ else 0
  have tv {k : ℕ} (h : k < 8) : t k = o ⟨k,h⟩ := dif_pos h
  have tU {k : ℕ} (h : k < 8) : t k ∈ U := by rw [tv h]; exact orderEmbOfFin_mem U cU _
  have sur {x : ℝ} (hx : x ∈ U) : ∃ k < 8, t k = x := by
    have : x ∈ Set.range o := by rw [range_orderEmbOfFin]; exact hx
    obtain ⟨k,hk⟩ := this
    exact ⟨k,k.2,by rw [tv k.2]; exact hk⟩
  have mono : ∀ k < 8, ∀ l < 8, (t k < t l ↔ k < l) := fun k hk l hl => by
    rw [tv hk,tv hl,o.lt_iff_lt]; exact Iff.rfl
  have inj : ∀ x < 8, ∀ y < 8, t x = t y → x = y := fun x hx y hy e => by
    rw [tv hx,tv hy] at e
    exact congrArg Fin.val (o.injective e)
  have nz : ∀ k < 8, t k ≠ 0 := fun k hk e => zU (e ▸ tU hk)
  obtain ⟨m,hm,cut⟩ : ∃ m < 9, ∀ k < 8, (t k < 0 ↔ k < m) := by
    by_cases q : ∃ k, k < 8 ∧ ¬ t k < 0
    · refine ⟨Nat.find q,by have := (Nat.find_spec q).1; omega,fun k hk => ⟨fun h => ?_,fun h => ?_⟩⟩
      · by_contra c
        rcases (not_lt.mp c).lt_or_eq with c | c
        · exact (Nat.find_spec q).2 (((mono _ (Nat.find_spec q).1 k hk).mpr c).trans h)
        · exact (Nat.find_spec q).2 (c ▸ h)
      · by_contra c
        exact Nat.find_min q h ⟨hk,c⟩
    · refine ⟨8,by omega,fun k hk => ⟨fun _ => hk,fun _ => ?_⟩⟩
      by_contra c
      exact q ⟨k,hk,c⟩
  obtain ⟨i,hi,rfl⟩ := sur ha
  obtain ⟨j,hj,rfl⟩ := sur hb
  have mS {k : ℕ} (hk : k < 8) (ki : k ≠ i) : t k ∈ S := by
    rw [eS]; exact mem_erase.mpr ⟨fun e => ki (inj k hk i hi e),tU hk⟩
  have mT {k : ℕ} (hk : k < 8) (kj : k ≠ j) : t k ∈ T := by
    rw [eT]; exact mem_erase.mpr ⟨fun e => kj (inj k hk j hj e),tU hk⟩
  have pf := order_pat (α := α) nz mono hm cut hβ hi hj fun k hk ki => by
    have := F _ (mS hk ki)
    rw [eT] at this
    obtain ⟨l,hl,e⟩ := sur (mem_of_mem_erase this)
    exact ⟨l,hl,fun q => (mem_erase.mp this).1 (by rw [← e,q]),e.symm⟩
  have pg := order_pat (α := γ) nz mono hm cut hδ hj hi fun k hk kj => by
    have := G _ (mT hk kj)
    rw [eS] at this
    obtain ⟨l,hl,e⟩ := sur (mem_of_mem_erase this)
    exact ⟨l,hl,fun q => (mem_erase.mp this).1 (by rw [← e,q]),e.symm⟩
  have none (i j m : ℕ) (a : Bool) : jump i j m a i = 8 := by simp [jump]
  have ff : ∀ k < 8, jump i j m (decide (β < 0)) k ≠ k := fun k hk e => by
    by_cases ki : k = i
    · rw [ki,none] at e; omega
    · have := (pf k hk ki).2; rw [e] at this; exact fF _ (mS hk ki) this
  have fg : ∀ k < 8, jump j i m (decide (δ < 0)) k ≠ k := fun k hk e => by
    by_cases kj : k = j
    · rw [kj,none] at e; omega
    · have := (pg k hk kj).2; rw [e] at this; exact fG _ (mT hk kj) this
  have mf : Moves t α β (jump i j m (decide (β < 0))) := fun k hk h => by
    have ki : k ≠ i := fun e => by rw [e,none] at h; omega
    rw [← (pf k hk ki).2]; field_simp [nz k hk]
  have mg : Moves t γ δ (jump j i m (decide (δ < 0))) := fun k hk h => by
    have kj : k ≠ j := fun e => by rw [e,none] at h; omega
    rw [← (pg k hk kj).2]; field_simp [nz k hk]
  by_cases ij : i = j
  · subst ij
    refine ⟨eS.trans eT.symm,?_⟩
    have sb : decide (β < 0) = true := by
      by_contra q
      rw [Bool.not_eq_true] at q
      obtain ⟨k,hk,e⟩ := mirror_fixed i hi m hm
      exact ff k hk (q ▸ e)
    have sd : decide (δ < 0) = true := by
      by_contra q
      rw [Bool.not_eq_true] at q
      obtain ⟨k,hk,e⟩ := mirror_fixed i hi m hm
      exact fg k hk (q ▸ e)
    obtain ⟨x,hx,y,hy,xi,yi,xy⟩ : ∃ x < 8, ∃ y < 8, x ≠ i ∧ y ≠ i ∧ x ≠ y := by
      by_cases a : i = 0
      · exact ⟨1,by omega,2,by omega,by omega,by omega,by omega⟩
      · by_cases b : i = 1
        · exact ⟨0,by omega,2,by omega,by omega,by omega,by omega⟩
        · exact ⟨0,by omega,1,by omega,by omega,by omega,by omega⟩
    rw [sb] at pf; rw [sd] at pg
    have ex := (pf x hx xi).2.trans (pg x hx xi).2.symm
    have ey := (pf y hy yi).2.trans (pg y hy yi).2.symm
    have nx := nz x hx
    have ny := nz y hy
    have ex' : α*t x+β = γ*t x+δ := by field_simp at ex; linarith
    have ey' : α*t y+β = γ*t y+δ := by field_simp at ey; linarith
    have ag : α = γ := by
      have : (t x-t y)*(α-γ) = 0 := by linear_combination ex'-ey'
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (inj x hx y hy (sub_eq_zero.mp h)) xy
      · exact sub_eq_zero.mp h
    exact ⟨ag,by rw [ag] at ex'; linarith⟩
  · have := all_settled i hi j hj m hm (decide (β < 0)) (decide (δ < 0)) ij
    rw [not_settled inj nz mf mg hα hβ hγ hδ ff fg] at this
    exact absurd this Bool.false_ne_true
end Exchange
end
end OMA.S_g_gasca_maeztu_7
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1.H1.lean#L2861-L3490 (via LTS Wiki)
-- Credit: @drdedge
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
variable {X : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {A B E K L M F G : Finset Point} {x y z : Point} {u : Finset Point → Equation}
theorem val_C (p : Point) (c : ℝ) : valAt p (C c) = c := by simp [valAt]
theorem peel_line {w : Equation} (hw : proper w) {J : Curve} {n : ℕ} (dv : form w ∣ J)
    (dJ : J.totalDegree ≤ n+1) : ∃ Q : Curve, J = form w*Q ∧ Q.totalDegree ≤ n := by
  obtain ⟨Q,e⟩ := dv
  by_cases nz : J = 0
  · refine ⟨0,by rw [nz,mul_zero],by simp⟩
  · exact ⟨Q,e,factor_degree nz e (form_deg hw) dJ⟩
theorem seven_combo {w : Equation} (hw : proper w) {P Q : Curve} (dP : P.totalDegree ≤ 7)
    (dQ : Q.totalDegree ≤ 7) {R : Finset Point} (cR : R.card = 7) (on : ∀ p ∈ R, through w p)
    (zP : ∀ p ∈ R, valAt p P = 0) (zQ : ∀ p ∈ R, valAt p Q = 0) (nd : ¬ form w ∣ Q) :
    ∃ r : ℝ, form w ∣ P - C r*Q := by
  obtain ⟨q,oq,nq⟩ := line_nonzero hw nd
  refine ⟨valAt q P/valAt q Q,line_dvd_zeros hw (d := 7) (R := insert q R) ?_ ?_ ?_ ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le dP ((totalDegree_mul _ _).trans (by simpa using dQ)))
  · rw [card_insert_of_notMem (fun h => nq (zQ q h)),cR]; decide
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    exacts [oq,on p hp]
  · intro p hp
    rw [map_sub,map_mul,val_C]
    rcases mem_insert.mp hp with rfl | hp
    · rw [div_mul_cancel₀ _ nq,sub_self]
    · rw [zP p hp,zQ p hp,mul_zero,sub_zero]
structure Mark (X : Finset Point) (D : Finset (Finset Point)) (S : Point → Finset (Finset Point))
    (u : Finset Point → Equation) (F A : Finset Point) (z : Point) : Prop where
  gc : IsGC 7 X
  cap : Capped X 7
  d : SevenTriple X D
  cov : ∀ x ∈ X, IsCover X x (S x)
  hu : Eqs X u
  rich : Rich X D F
  hA : A ∈ D
  zA : z ∈ A
  zF : z ∈ F
namespace Mark
variable (k : Mark X D S u F A z)
include k
theorem line (hB : B ∈ D) : IsLine X B := (k.d.seven B hB).1
theorem sub (hB : B ∈ D) (hy : y ∈ B) : y ∈ X := (k.line hB).sub hy
theorem zX : z ∈ X := k.sub k.hA k.zA
theorem apart (hB : B ∈ D) (hE : E ∈ D) (ne : B ≠ E) (hy : y ∈ B) : y ∉ E :=
  disjoint_left.mp (k.d.apart B hB E hE ne) hy
theorem ne_of (hB : B ∈ D) (ne : B ≠ A) (hy : y ∈ B) : y ≠ z :=
  fun e => k.apart hB k.hA ne hy (e ▸ k.zA)
theorem zero (hB : B ∈ D) (hy : y ∈ X) : valAt y (form (u B)) = 0 ↔ y ∈ B := k.hu.mem (k.line hB) hy
theorem zeroF (hy : y ∈ X) : valAt y (form (u F)) = 0 ↔ y ∈ F := k.hu.mem k.rich.1 hy
theorem only (hB : B ∈ D) (hy : y ∈ B) (yF : y ∈ F) : y = z :=
  card_le_one.mp (k.d.narrow k.gc k.cap k.rich) y (mem_inter.mpr ⟨yF,mem_biUnion.mpr ⟨B,hB,hy⟩⟩) z
    (mem_inter.mpr ⟨k.zF,mem_biUnion.mpr ⟨A,k.hA,k.zA⟩⟩)
theorem deg (hy : y ∈ X) : (lp u (S y)).totalDegree ≤ 7 := (cover_product k.cov k.hu hy).1
theorem val (hy : y ∈ X) {p : Point} (hp : p ∈ X) : valAt p (lp u (S y)) = 0 ↔ p ≠ y :=
  (cover_product k.cov k.hu hy).2 p hp
theorem nodvd (hB : B ∈ D) (hE : E ∈ D) (hy : y ∈ B) : ¬ form (u E) ∣ lp u (S y) := fun dv =>
  disjoint_left.mp (k.d.inside_hits (k.cov y (k.sub hB hy)) hB hy).1
    (k.hu.dvd (k.cov y (k.sub hB hy)).2.1 (k.line hE) dv) hE
theorem on (hB : B ∈ D) : ∀ p ∈ B, through (u B) p := fun _ hp =>
  (form_through _ _).mp ((k.zero hB (k.sub hB hp)).mpr hp)
theorem jetA (hB : B ∈ D) (hy : y ∈ B) (nA : B ≠ A) :
    jet (u A) z (lp u (S y)) ≠ 0 := fun j => by
  apply k.nodvd hB k.hA hy
  refine line_dvd_double (k.hu A (k.line k.hA)).1 (R := A)
    ((k.deg (k.sub hB hy)).trans (k.d.seven A k.hA).2.ge) (k.on k.hA) (fun p hp => ?_) k.zA j
  exact (k.val (k.sub hB hy) (k.sub k.hA hp)).mpr fun e => k.apart hB k.hA nA hy (e ▸ hp)
theorem FA : F ≠ A := fun e => by
  have := k.d.narrow k.gc k.cap k.rich
  have s : A ⊆ F ∩ D.biUnion id := fun p hp => mem_inter.mpr ⟨e ▸ hp,mem_biUnion.mpr ⟨A,k.hA,hp⟩⟩
  have := card_le_card s
  have := (k.d.seven A k.hA).2
  omega
theorem cross : (u A).2.1*(u F).1-(u A).1*(u F).2.1 ≠ 0 := fun e => by
  have pa := (k.hu A (k.line k.hA)).1
  have ta := (form_through _ _).mp ((k.zero k.hA k.zX).mpr k.zA)
  have tf := (form_through _ _).mp ((k.zeroF k.zX).mpr k.zF)
  unfold through at ta tf
  obtain ⟨c,a,b⟩ : ∃ c : ℝ, (u F).1 = c*(u A).1 ∧ (u F).2.1 = c*(u A).2.1 := by
    rcases pa with h | h
    · exact ⟨(u F).1/(u A).1,(div_mul_cancel₀ _ h).symm,by field_simp; linarith⟩
    · exact ⟨(u F).2.1/(u A).2.1,by field_simp; linarith,(div_mul_cancel₀ _ h).symm⟩
  have t : (u F).2.2 = c*(u A).2.2 := by rw [a,b] at tf; linear_combination tf-c*ta
  apply k.FA
  symm
  apply k.hu.same (k.line k.hA) k.rich.1
  refine ⟨C c,?_⟩
  unfold form
  rw [a,b,t]
  simp only [map_mul]
  ring
theorem slope (hB : B ∈ D) (hy : y ∈ B) (hM : M ∈ S y) (zM : z ∈ M) :
    ∃ s : ℝ, s ≠ 0 ∧ (∀ p ∈ X, p ∈ M ↔ valAt p (form (u F)) = s*valAt p (form (u A))) ∧
      jet (u F) z (lp u (S y)) = s*jet (u A) z (lp u (S y)) ∧
      ((∀ N ∈ S y, z ∈ N → N = M) → jet (u F) z (lp u (S y)) ≠ 0) := by
  have yX := k.sub hB hy
  have lM := (k.cov y yX).2.1 M hM
  have ta := (form_through _ _).mp ((k.zero k.hA k.zX).mpr k.zA)
  have tf := (form_through _ _).mp ((k.zeroF k.zX).mpr k.zF)
  have tm := (form_through _ _).mp ((k.hu.mem lM k.zX).mpr zM)
  have κ := k.cross
  set a := u A with ha
  set f := u F with hf
  set w := u M with hw
  let κ₀ := a.2.1*f.1-a.1*f.2.1
  let r := (a.2.1*w.1-a.1*w.2.1)/κ₀
  let q := (w.2.1*f.1-w.1*f.2.1)/κ₀
  have e1 : w.1 = r*f.1+q*a.1 := by simp only [r,q,κ₀]; field_simp; ring
  have e2 : w.2.1 = r*f.2.1+q*a.2.1 := by simp only [r,q,κ₀]; field_simp; ring
  have e3 : w.2.2 = r*f.2.2+q*a.2.2 := by
    unfold through at ta tf tm
    rw [e1,e2] at tm
    linear_combination tm-r*tf-q*ta
  have eq : form w = C r*form f+C q*form a := by
    unfold form
    rw [e1,e2,e3]
    simp only [map_add,map_mul]
    ring
  have r0 : r ≠ 0 := fun h => by
    rw [h,map_zero,zero_mul,zero_add] at eq
    have : A = M := k.hu.same (k.line k.hA) lM ⟨C q,by rw [← ha,← hw,eq,mul_comm]⟩
    exact disjoint_left.mp (k.d.inside_hits (k.cov y yX) hB hy).1 hM (this ▸ k.hA)
  have q0 : q ≠ 0 := fun h => by
    rw [h,map_zero,zero_mul,add_zero] at eq
    have : F = M := k.hu.same k.rich.1 lM ⟨C r,by rw [← hf,← hw,eq,mul_comm]⟩
    exact k.d.rich_unused k.gc k.cap k.cov hB hy k.rich (this ▸ hM)
  have split : lp u (S y) = form w*lp u ((S y).erase M) := (mul_prod_erase _ _ hM).symm
  have vw : valAt z (form w) = 0 := (form_through _ _).mpr tm
  have ja : jet a z (lp u (S y)) = r*κ₀*valAt z (lp u ((S y).erase M)) := by
    rw [split,jet_mul,vw,zero_mul,add_zero,jet_form,e1,e2]
    simp only [κ₀]; ring
  have jf : jet f z (lp u (S y)) = -(q*κ₀)*valAt z (lp u ((S y).erase M)) := by
    rw [split,jet_mul,vw,zero_mul,add_zero,jet_form,e1,e2]
    simp only [κ₀]; ring
  refine ⟨-q/r,div_ne_zero (neg_ne_zero.mpr q0) r0,fun p hp => ?_,?_,fun uniq => ?_⟩
  · rw [← k.hu.mem lM hp,← hw,eq,map_add,map_mul,map_mul,val_C,val_C]
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; field_simp at h; linear_combination h
  · rw [ja,jf]; field_simp
  · rw [jf]
    refine mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero q0 κ)) fun h => ?_
    obtain ⟨N,hN,zN⟩ := mem_biUnion.mp ((k.hu.zero (fun t ht => (k.cov y yX).2.1 t
      (mem_of_mem_erase ht)) k.zX).mp h)
    exact (mem_erase.mp hN).1 (uniq N (mem_erase.mp hN).2 zN)
def pos (_ : Mark X D S u F A z) (p : Point) : ℝ := valAt p (form (u F))/valAt p (form (u A))
theorem away (hB : B ∈ D) (ne : B ≠ A) (hy : y ∈ B) : valAt y (form (u A)) ≠ 0 := fun e =>
  k.apart hB k.hA ne hy ((k.zero k.hA (k.sub hB hy)).mp e)
theorem pos_eq (hB : B ∈ D) (ne : B ≠ A) (hy : y ∈ B) :
    valAt y (form (u F)) = k.pos y*valAt y (form (u A)) := (div_mul_cancel₀ _ (k.away hB ne hy)).symm
theorem core {p : Point} (hp : p ∈ F \ D.biUnion id) : p ∈ X ∧ p ∈ F ∧ ∀ L ∈ D, p ∉ L := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hp
  exact ⟨k.rich.1.sub a,a,fun L hL h => b (mem_biUnion.mpr ⟨L,hL,h⟩)⟩
theorem six {J : Curve} (dJ : J.totalDegree ≤ 5) (jz : valAt z J = 0)
    (jt : ∀ p ∈ F \ D.biUnion id, valAt p J = 0) : form (u F) ∣ J := by
  have nz : z ∉ F \ D.biUnion id := fun h => (k.core h).2.2 A k.hA k.zA
  refine line_dvd_zeros (k.hu F k.rich.1).1 dJ (R := insert z (F \ D.biUnion id)) ?_ ?_ ?_
  · rw [card_insert_of_notMem nz,k.rich.2]; decide
  · intro p hp
    apply (form_through _ _).mp
    rcases mem_insert.mp hp with rfl | hp
    exacts [(k.zeroF k.zX).mpr k.zF,(k.zeroF (k.core hp).1).mpr (k.core hp).2.1]
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    exacts [jz,jt p hp]
theorem jet_dvd {J : Curve} (h : form (u F) ∣ J) : jet (u F) z J = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [jet_mul,(k.zeroF k.zX).mpr k.zF,jet_form]
  ring
theorem seven (hB : B ∈ D) {J : Curve} {n : ℕ} (dJ : J.totalDegree ≤ n) (hn : n < 7)
    (z0 : ∀ p ∈ B, valAt p J = 0) : form (u B) ∣ J :=
  line_dvd_zeros (k.hu B (k.line hB)).1 dJ (R := B) (by rw [(k.d.seven B hB).2]; exact hn) (k.on hB) z0
end Mark
namespace Mark
variable (k : Mark X D S u F A z)
include k
theorem quotient (hB : B ∈ D) (hE : E ∈ D) (EA : E ≠ A) (BE : B ≠ E) (hx : x ∈ A)
    (hy : y ∈ B) : ∃ (c : ℝ) (G : Curve), lp u (S x) - C c*lp u (S y) = form (u E)*G ∧
      G.totalDegree ≤ 6 ∧ ∀ p ∈ X, p ≠ x → p ≠ y → p ∉ E → valAt p G = 0 := by
  have xX := k.sub k.hA hx
  have yX := k.sub hB hy
  obtain ⟨c,dv⟩ := seven_combo (k.hu E (k.line hE)).1 (k.deg xX) (k.deg yX) (k.d.seven E hE).2 (k.on hE)
    (fun p hp => (k.val xX (k.sub hE hp)).mpr fun e => k.apart hE k.hA EA hp (e ▸ hx))
    (fun p hp => (k.val yX (k.sub hE hp)).mpr fun e => k.apart hE hB BE.symm hp (e ▸ hy))
    (k.nodvd hB hE hy)
  obtain ⟨G,e,dG⟩ := peel_line (k.hu E (k.line hE)).1 (n := 6) dv ((totalDegree_sub _ _).trans
    (max_le (k.deg xX) ((totalDegree_mul _ _).trans (by simpa using k.deg yX))))
  refine ⟨c,G,e,dG,fun p hp px py pE => ?_⟩
  have := congrArg (valAt p) e
  rw [map_sub,map_mul,map_mul,(k.val xX hp).mpr px,(k.val yX hp).mpr py,mul_zero,sub_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left fun h => pE ((k.zero hE hp).mp h)
theorem moebius (hB : B ∈ D) (hE : E ∈ D) (BA : B ≠ A) (EA : E ≠ A) (BE : B ≠ E) (hx : x ∈ A)
    (xz : x ≠ z) (jx : jet (u F) z (lp u (S x)) ≠ 0) :
    ∃ α β : ℝ, α ≠ 0 ∧ ∀ y ∈ B, ∀ s : ℝ,
      jet (u F) z (lp u (S y)) = s*jet (u A) z (lp u (S y)) → s = α+β/k.pos y := by
  choose! c G eG dG zG using fun y (hy : y ∈ B) => k.quotient hB hE EA BE hx hy
  obtain ⟨o,ho⟩ : B.Nonempty := card_pos.mp (by rw [(k.d.seven B hB).2]; decide)
  have lE := (k.hu E (k.line hE)).1
  have nE : form (u E) ≠ 0 := (form_prime lE).ne_zero
  have zE : valAt z (form (u E)) ≠ 0 := fun h => k.apart k.hA hE EA.symm k.zA ((k.zero hE k.zX).mp h)
  have zB : valAt z (form (u B)) ≠ 0 := fun h => k.apart k.hA hB BA.symm k.zA ((k.zero hB k.zX).mp h)
  have az : valAt z (form (u A)) = 0 := (k.zero k.hA k.zX).mpr k.zA
  have fz : valAt z (form (u F)) = 0 := (k.zeroF k.zX).mpr k.zF
  have Gz {y} (hy : y ∈ B) : valAt z (G y) = 0 :=
    zG y hy z k.zX xz.symm (k.ne_of hB BA hy).symm (k.apart k.hA hE EA.symm k.zA)
  have main : ∀ y ∈ B, c y*jet (u A) z (lp u (S y)) = c o*jet (u A) z (lp u (S o)) ∧
      k.pos y*jet (u F) z (G y) = k.pos o*jet (u F) z (G o) := by
    intro y hy
    by_cases yo : y = o
    · rw [yo]; exact ⟨rfl,rfl⟩
    obtain ⟨c',Q,dQ,eQ,_⟩ := k.d.pencil k.cov k.hu hB ho hy (Ne.symm yo)
    have two : D.erase B = {A,E} := by
      symm
      apply eq_of_subset_of_card_le
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact mem_erase.mpr ⟨BA.symm,k.hA⟩
        · rw [mem_singleton.mp ht]; exact mem_erase.mpr ⟨BE.symm,hE⟩
      · rw [card_erase_of_mem hB,k.d.size,card_pair EA.symm]
    rw [two,show lp u {A,E} = form (u A)*form (u E) from prod_pair EA.symm] at eQ
    have same : c y = c o*c' := by
      by_contra ne
      apply k.nodvd hB hE hy
      have : form (u E) ∣ C (c y-c o*c')*lp u (S y) := by
        refine ⟨G o - G y + C (c o)*(form (u A)*Q),?_⟩
        rw [map_sub,map_mul]
        linear_combination eG o ho - eG y hy + C (c o)*eQ
      refine ((form_prime lE).dvd_or_dvd this).resolve_left fun h => ?_
      obtain ⟨R,h⟩ := h
      obtain ⟨p,hp⟩ : E.Nonempty := card_pos.mp (by rw [(k.d.seven E hE).2]; decide)
      have := congrArg (valAt p) h
      rw [map_mul,val_C,(k.zero hE (k.sub hE hp)).mpr hp,zero_mul] at this
      exact ne (sub_eq_zero.mp this)
    have diff : G y - G o = C (c o)*(form (u A)*Q) := by
      apply mul_left_cancel₀ nE
      have h := eG y hy
      rw [same,map_mul] at h
      linear_combination eG o ho - h + C (c o)*eQ
    constructor
    · have := congrArg (jet (u A) z) eQ
      rw [jet_sub,jet_scalar,jet_mul,jet_mul,map_mul,az,jet_form] at this
      rw [same]
      linear_combination -(c o)*this
    · let J : Curve := form (u F)*(C (c o)*Q)+C (k.pos o)*G o-C (k.pos y)*G y
      have dJ : J.totalDegree ≤ 6 := by
        have one := (form_deg (k.hu F k.rich.1).1).le
        have a : (form (u F)*(C (c o)*Q)).totalDegree ≤ 6 := by
          refine (totalDegree_mul _ _).trans ?_
          have : (C (c o)*Q).totalDegree ≤ 5 := (totalDegree_mul _ _).trans (by simpa using dQ)
          omega
        have b (r : ℝ) {p : Point} (hp : p ∈ B) : (C r*G p).totalDegree ≤ 6 :=
          (totalDegree_mul _ _).trans (by simpa using dG p hp)
        exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le a (b _ ho))) (b _ hy))
      have vJ (p : Point) : valAt p J = valAt p (form (u F))*(c o*valAt p Q)+k.pos o*valAt p (G o)-
          k.pos y*valAt p (G y) := by
        simp only [J,map_sub,map_add,map_mul,val_C]
      have dv : form (u B) ∣ J := by
        refine k.seven hB dJ (by decide) fun p hp => ?_
        have pA := k.away hB BA hp
        have pX := k.sub hB hp
        have px : p ≠ x := fun e => k.apart hB k.hA BA hp (e ▸ hx)
        have pE := k.apart hB hE BE hp
        have van {q : Point} (hq : q ∈ B) :
            (valAt p (form (u F))-k.pos q*valAt p (form (u A)))*valAt p (G q) = 0 := by
          by_cases e : p = q
          · subst e; rw [k.pos_eq hB BA hp,sub_self,zero_mul]
          · rw [zG q hq p pX px e pE,mul_zero]
        have df := congrArg (valAt p) diff
        rw [map_sub,map_mul,map_mul,val_C] at df
        apply mul_left_cancel₀ pA
        rw [vJ,mul_zero]
        linear_combination van hy-van ho-valAt p (form (u F))*df
      obtain ⟨J',eJ,dJ'⟩ := peel_line (k.hu B (k.line hB)).1 (n := 5) dv dJ
      have dvF : form (u F) ∣ J' := by
        refine k.six dJ' ?_ fun p hp => ?_
        · refine (mul_eq_zero.mp ?_).resolve_left zB
          rw [← map_mul,← eJ,vJ,fz,Gz ho,Gz hy]; ring
        · obtain ⟨pX,pF,off⟩ := k.core hp
          refine (mul_eq_zero.mp ?_).resolve_left fun h => off B hB ((k.zero hB pX).mp h)
          have px : p ≠ x := fun e => off A k.hA (e ▸ hx)
          rw [← map_mul,← eJ,vJ,(k.zeroF pX).mpr pF,zG o ho p pX px (fun e => off B hB (e ▸ ho)) (off E hE),
            zG y hy p pX px (fun e => off B hB (e ▸ hy)) (off E hE)]
          ring
      have dvJ : form (u F) ∣ C (k.pos o)*G o-C (k.pos y)*G y := by
        have h : form (u F) ∣ J := eJ ▸ dvF.mul_left _
        have : C (k.pos o)*G o-C (k.pos y)*G y = J-form (u F)*(C (c o)*Q) := by simp only [J]; ring
        rw [this]
        exact dvd_sub h (dvd_mul_right _ _)
      have := k.jet_dvd dvJ
      rw [jet_sub,jet_scalar,jet_scalar] at this
      linarith
  let N := c o*jet (u A) z (lp u (S o))
  have rel : ∀ y ∈ B, jet (u F) z (lp u (S x)) =
      c y*jet (u F) z (lp u (S y))+valAt z (form (u E))*jet (u F) z (G y) := fun y hy => by
    have := congrArg (jet (u F) z) (eG y hy)
    rw [jet_sub,jet_scalar,jet_mul,Gz hy] at this
    linear_combination this
  have py : ∀ y ∈ B, k.pos y ≠ 0 := fun y hy h => by
    have := k.pos_eq hB BA hy
    rw [h,zero_mul] at this
    exact k.ne_of hB BA hy (k.only hB hy ((k.zeroF (k.sub hB hy)).mp this))
  have nN : N ≠ 0 := fun h => by
    have := (mul_eq_zero.mp h).resolve_right (k.jetA hB ho BA)
    have e := eG o ho
    rw [this,map_zero,zero_mul,sub_zero] at e
    exact k.nodvd k.hA hE hx ⟨_,e⟩
  refine ⟨jet (u F) z (lp u (S x))/N,-(valAt z (form (u E))*(k.pos o*jet (u F) z (G o)))/N,
    div_ne_zero jx nN,fun y hy s hs => ?_⟩
  obtain ⟨m1,m2⟩ := main y hy
  have r := rel y hy
  have p0 := py y hy
  rw [hs] at r
  have q : N*s = jet (u F) z (lp u (S x))-valAt z (form (u E))*jet (u F) z (G y) := by
    simp only [N]; linear_combination -r-s*m1
  field_simp
  linear_combination k.pos y*q-valAt z (form (u E))*m2
theorem differ (hB : B ∈ D) (hE : E ∈ D) (BA : B ≠ A) (EA : E ≠ A) (BE : B ≠ E) (hx : x ∈ A)
    (xz : x ≠ z) (jx : jet (u F) z (lp u (S x)) ≠ 0) (hy : y ∈ B) {w : Point} (hw : w ∈ E)
    (yw : k.pos y = k.pos w) {s : ℝ} (sy : jet (u F) z (lp u (S y)) = s*jet (u A) z (lp u (S y)))
    (sw : jet (u F) z (lp u (S w)) = s*jet (u A) z (lp u (S w))) : False := by
  have xX := k.sub k.hA hx
  have yX := k.sub hB hy
  have wX := k.sub hE hw
  have ny := k.jetA hB hy BA
  have nw := k.jetA hE hw EA
  have lA := (k.hu A (k.line k.hA)).1
  have az : valAt z (form (u A)) = 0 := (k.zero k.hA k.zX).mpr k.zA
  have fz : valAt z (form (u F)) = 0 := (k.zeroF k.zX).mpr k.zF
  have wy : w ≠ y := fun e => k.apart hE hB BE.symm hw (e ▸ hy)
  let U : Curve := C (jet (u A) z (lp u (S w)))*lp u (S y)-C (jet (u A) z (lp u (S y)))*lp u (S w)
  have dU : U.totalDegree ≤ 7 := (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (by simpa using k.deg yX)) ((totalDegree_mul _ _).trans (by simpa using k.deg wX)))
  have vU (p : Point) : valAt p U = jet (u A) z (lp u (S w))*valAt p (lp u (S y))-
      jet (u A) z (lp u (S y))*valAt p (lp u (S w)) := by simp only [U,map_sub,map_mul,val_C]
  have zU {p : Point} (hp : p ∈ X) (a : p ≠ y) (b : p ≠ w) : valAt p U = 0 := by
    rw [vU,(k.val yX hp).mpr a,(k.val wX hp).mpr b]; ring
  have dvA : form (u A) ∣ U := by
    refine line_dvd_double lA (R := A) (dU.trans (k.d.seven A k.hA).2.ge) (k.on k.hA) (fun p hp => ?_) k.zA ?_
    · exact zU (k.sub k.hA hp) (fun e => k.apart k.hA hB BA.symm hp (e ▸ hy))
        (fun e => k.apart k.hA hE EA.symm hp (e ▸ hw))
    · simp only [U]; rw [jet_sub,jet_scalar,jet_scalar]; ring
  obtain ⟨V,eV,dV⟩ := peel_line lA (n := 6) dvA dU
  have Vz : valAt z V = 0 := by
    have : jet (u F) z U = 0 := by simp only [U]; rw [jet_sub,jet_scalar,jet_scalar,sy,sw]; ring
    rw [eV,jet_mul,az,zero_mul,add_zero,jet_form] at this
    exact (mul_eq_zero.mp this).resolve_left fun h => k.cross (by linear_combination -h)
  have zV {p : Point} (hp : p ∈ X) (a : p ≠ y) (b : p ≠ w) (c : p ∉ A) : valAt p V = 0 := by
    have := zU hp a b
    rw [eV,map_mul] at this
    exact (mul_eq_zero.mp this).resolve_left fun h => c ((k.zero k.hA hp).mp h)
  let T : Curve := V*(form (u F)-C (k.pos y)*form (u A))
  have vT (p : Point) : valAt p T = valAt p V*(valAt p (form (u F))-k.pos y*valAt p (form (u A))) := by
    simp only [T,map_sub,map_mul,val_C]
  have dT : T.totalDegree ≤ 7 := by
    have : (form (u F)-C (k.pos y)*form (u A)).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le
      (form_deg (k.hu F k.rich.1).1).le ((totalDegree_mul _ _).trans (by simpa using (form_deg lA).le)))
    exact (totalDegree_mul _ _).trans (by omega)
  have zT {L : Finset Point} (hL : L ∈ D) (LA : L ≠ A) (h : L = B ∨ L = E) : ∀ p ∈ L, valAt p T = 0 := by
    intro p hp
    rw [vT]
    by_cases a : p = y
    · rw [a,k.pos_eq hB BA hy,sub_self,mul_zero]
    by_cases b : p = w
    · rw [b,k.pos_eq hE EA hw,yw,sub_self,mul_zero]
    rw [zV (k.sub hL hp) a b (k.apart hL k.hA LA hp),zero_mul]
  have zP {L : Finset Point} (hL : L ∈ D) (LA : L ≠ A) : ∀ p ∈ L, valAt p (lp u (S x)) = 0 :=
    fun p hp => (k.val xX (k.sub hL hp)).mpr fun e => k.apart hL k.hA LA hp (e ▸ hx)
  obtain ⟨r,dvB⟩ := seven_combo (k.hu B (k.line hB)).1 dT (k.deg xX) (k.d.seven B hB).2 (k.on hB)
    (zT hB BA (.inl rfl)) (zP hB BA) (k.nodvd k.hA hB hx)
  obtain ⟨Q,eQ,dQ⟩ := peel_line (k.hu B (k.line hB)).1 (n := 6) dvB ((totalDegree_sub _ _).trans
    (max_le dT ((totalDegree_mul _ _).trans (by simpa using k.deg xX))))
  have vQ (p : Point) : valAt p T-r*valAt p (lp u (S x)) = valAt p (form (u B))*valAt p Q := by
    have := congrArg (valAt p) eQ
    rw [map_sub,map_mul (valAt p) (C r),map_mul (valAt p) (form (u B)),val_C] at this
    exact this
  have dvE : form (u E) ∣ Q := by
    refine k.seven hE dQ (by decide) fun p hp => ?_
    have := vQ p
    rw [zT hE EA (.inr rfl) p hp,zP hE EA p hp,mul_zero,sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left fun h =>
      k.apart hE hB BE.symm hp ((k.zero hB (k.sub hE hp)).mp h)
  obtain ⟨R,eR,dR⟩ := peel_line (k.hu E (k.line hE)).1 (n := 5) dvE dQ
  have zR {p : Point} (hp : p ∈ X) (a : p ∉ B) (b : p ∉ E) (h1 : valAt p V = 0)
      (h2 : valAt p (lp u (S x)) = 0) : valAt p R = 0 := by
    have := vQ p
    rw [vT,h1,h2,eR,map_mul,zero_mul,mul_zero,sub_zero] at this
    have h1 := (mul_eq_zero.mp this.symm).resolve_left fun h => a ((k.zero hB hp).mp h)
    exact (mul_eq_zero.mp h1).resolve_left fun h => b ((k.zero hE hp).mp h)
  have dvF : form (u F) ∣ R := by
    refine k.six dR (zR k.zX (k.apart k.hA hB BA.symm k.zA) (k.apart k.hA hE EA.symm k.zA) Vz
      ((k.val xX k.zX).mpr xz.symm)) fun p hp => ?_
    obtain ⟨pX,_,off⟩ := k.core hp
    exact zR pX (off B hB) (off E hE) (zV pX (fun e => off B hB (e ▸ hy)) (fun e => off E hE (e ▸ hw))
      (off A k.hA)) ((k.val xX pX).mpr fun e => off A k.hA (e ▸ hx))
  have r0 : r = 0 := by
    have h : form (u F) ∣ T-C r*lp u (S x) := by rw [eQ,eR]; exact (dvF.mul_left _).mul_left _
    have := k.jet_dvd h
    rw [jet_sub,jet_scalar] at this
    have t : jet (u F) z T = 0 := by
      simp only [T]
      rw [jet_mul,Vz,jet_sub,jet_scalar,map_sub,map_mul,fz,az]; ring
    rw [t,zero_sub,neg_eq_zero] at this
    exact (mul_eq_zero.mp this).resolve_right jx
  have pB : form (u B) ∣ V := by
    have h : form (u B) ∣ T := by
      have := dvB
      rwa [r0,map_zero,zero_mul,sub_zero] at this
    refine ((form_prime (k.hu B (k.line hB)).1).dvd_or_dvd h).resolve_right fun h => ?_
    obtain ⟨p,hp,py⟩ := exists_mem_ne (by rw [(k.d.seven B hB).2]; decide) y
    obtain ⟨Z,h⟩ := h
    apply k.apart k.hA hB BA.symm k.zA
    apply (k.zero hB k.zX).mp
    have dZ : Z.totalDegree ≤ 0 := by
      by_cases n : form (u F)-C (k.pos y)*form (u A) = 0
      · have : Z = 0 := by
          rw [n] at h
          exact (mul_eq_zero.mp h.symm).resolve_left (form_prime (k.hu B (k.line hB)).1).ne_zero
        rw [this]; simp
      · exact factor_degree n h (form_deg (k.hu B (k.line hB)).1) ((totalDegree_sub _ _).trans (max_le
          (form_deg (k.hu F k.rich.1).1).le ((totalDegree_mul _ _).trans (by simpa using (form_deg lA).le))))
    have cZ := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp dZ)
    have at_z := congrArg (valAt z) h
    rw [map_sub,map_mul,map_mul,fz,az,mul_zero,sub_zero] at at_z
    refine (mul_eq_zero.mp at_z.symm).resolve_right fun q => ?_
    rw [cZ,val_C] at q
    rw [cZ,q,map_zero,mul_zero] at h
    apply k.FA
    refine (k.hu.same (k.line k.hA) k.rich.1 ⟨C (k.pos y),?_⟩).symm
    rw [mul_comm]; exact sub_eq_zero.mp h
  have bad : valAt y U = 0 := by
    obtain ⟨Z,h⟩ := pB
    rw [eV,h,map_mul,map_mul,(k.zero hB yX).mpr hy]; ring
  rw [vU,(k.val wX yX).mpr wy.symm,mul_zero,sub_zero] at bad
  exact (mul_eq_zero.mp bad).elim nw fun h => (k.val yX yX).mp h rfl
end Mark
theorem val_form (w : Equation) (p : Point) : valAt p (form w) = ev w p := by
  simp [valAt,form,ev]
namespace Mark
variable (k : Mark X D S u F A z)
include k
theorem hits (hK : K ∈ D) (hy : y ∈ K) (yz : y ≠ z) : ∃ M ∈ S y, z ∈ M := by
  have : z ∈ (S y).biUnion id := by
    rw [(k.cov y (k.sub hK hy)).2.2]; exact mem_erase.mpr ⟨yz.symm,k.zX⟩
  exact mem_biUnion.mp this
theorem pos_inj (hB : B ∈ D) (BA : B ≠ A) {p q : Point} (hp : p ∈ B) (hq : q ∈ B)
    (e : k.pos p = k.pos q) : p = q := by
  by_contra ne
  have ep := k.pos_eq hB BA hp
  have eq := k.pos_eq hB BA hq
  rw [← e] at eq
  simp only [val_form] at ep eq
  have zz : ∀ {r}, r ∈ B → ev (u B) r = 0 := fun hr => by
    rw [← val_form]; exact (k.zero hB (k.sub hB hr)).mpr hr
  let s := k.pos p
  obtain ⟨c,hc⟩ := same_of_two (α := u B)
    (η := ((u F).1-s*(u A).1,(u F).2.1-s*(u A).2.1,(u F).2.2-s*(u A).2.2)) (k.hu B (k.line hB)).1 ne
    (zz hp) (zz hq) (by simp only [ev] at ep ⊢; linear_combination ep) (by simp only [ev] at eq ⊢; linear_combination eq)
  have az : ev (u A) z = 0 := by rw [← val_form]; exact (k.zero k.hA k.zX).mpr k.zA
  have fz : ev (u F) z = 0 := by rw [← val_form]; exact (k.zeroF k.zX).mpr k.zF
  have bz : ev (u B) z ≠ 0 := fun h => k.apart k.hA hB BA.symm k.zA
    ((k.zero hB k.zX).mp (by rw [val_form]; exact h))
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h1,h2,h3⟩ := hc
  have c0 : c = 0 := by
    refine (mul_eq_zero.mp (?_ : c*ev (u B) z = 0)).resolve_right bz
    simp only [ev] at az fz ⊢
    linear_combination fz-s*az-z.1*h1-z.2*h2-h3
  rw [c0,zero_mul] at h1 h2
  exact k.cross (by linear_combination (u A).2.1*h1-(u A).1*h2)
theorem lands (hK : K ∈ D) (hy : y ∈ K) (hL : L ∈ D) (LA : L ≠ A) (LK : L ≠ K) (hM : M ∈ S y)
    {s : ℝ} (sl : ∀ p ∈ X, p ∈ M ↔ valAt p (form (u F)) = s*valAt p (form (u A))) :
    ∃ p ∈ L, p ∈ M ∧ k.pos p = s := by
  obtain ⟨p,hp⟩ := (k.d.cross_nodes k.cov hK hy hL LK).1 M hM
  obtain ⟨pM,pL⟩ := mem_inter.mp hp
  refine ⟨p,pL,pM,?_⟩
  have := (sl p (k.sub hL pL)).mp pM
  unfold Mark.pos
  rw [this,mul_div_cancel_right₀ _ (k.away hL LA pL)]
theorem same_slope (hK : K ∈ D) (hL : L ∈ D) (LA : L ≠ A) (LK : L ≠ K) {y' : Point} (hy : y ∈ K)
    (hy' : y' ∈ K) {M' : Finset Point} (hM : M ∈ S y) (hM' : M' ∈ S y') (zM : z ∈ M) (zM' : z ∈ M') {s : ℝ}
    (sl : ∀ p ∈ X, p ∈ M ↔ valAt p (form (u F)) = s*valAt p (form (u A)))
    (sl' : ∀ p ∈ X, p ∈ M' ↔ valAt p (form (u F)) = s*valAt p (form (u A))) : y = y' := by
  obtain ⟨p,pL,pM,_⟩ := k.lands hK hy hL LA LK hM sl
  have pX := k.sub hL pL
  have pM' := (sl' p pX).mpr ((sl p pX).mp pM)
  have e : M = M' := by
    by_contra ne
    exact k.ne_of hL LA pL (((k.cov y (k.sub hK hy)).2.1 M hM).meet_once
      ((k.cov y' (k.sub hK hy')).2.1 M' hM') ne pM pM' zM zM')
  exact k.d.marked_once k.gc k.cap k.cov k.rich k.zF (mem_biUnion.mpr ⟨A,k.hA,k.zA⟩) zM hK hy hy' hM (e ▸ hM')
theorem reference (hB : B ∈ D) (BA : B ≠ A) : ∃ x ∈ A, x ≠ z ∧ jet (u F) z (lp u (S x)) ≠ 0 := by
  by_contra no
  push Not at no
  let W := fun x : Point => (S x).filter (z ∈ ·)
  have two : ∀ x ∈ A.erase z, 2 ≤ (W x).card := fun x hx => by
    obtain ⟨xz,xA⟩ := mem_erase.mp hx
    obtain ⟨M,hM,zM⟩ := k.hits k.hA xA xz
    obtain ⟨s,_,_,_,uniq⟩ := k.slope k.hA xA hM zM
    have : ∃ N ∈ S x, z ∈ N ∧ N ≠ M := by
      by_contra q
      push Not at q
      exact uniq q (no x xA xz)
    obtain ⟨N,hN,zN,ne⟩ := this
    exact one_lt_card.mpr ⟨N,mem_filter.mpr ⟨hN,zN⟩,M,mem_filter.mpr ⟨hM,zM⟩,ne⟩
  have dis : ∀ x ∈ A.erase z, ∀ y ∈ A.erase z, x ≠ y → Disjoint (W x) (W y) := fun x hx y hy ne =>
    disjoint_left.mpr fun M a b => ne (k.d.marked_once k.gc k.cap k.cov k.rich k.zF
      (mem_biUnion.mpr ⟨A,k.hA,k.zA⟩) (mem_filter.mp a).2 k.hA (mem_erase.mp hx).2 (mem_erase.mp hy).2
      (mem_filter.mp a).1 (mem_filter.mp b).1)
  have total : 12 ≤ ((A.erase z).biUnion W).card := by
    rw [card_biUnion dis]
    have := sum_le_sum two
    rw [sum_const,card_erase_of_mem k.zA,(k.d.seven A k.hA).2] at this
    simpa using this
  have small : ((A.erase z).biUnion W).card ≤ B.card := by
    have get {M : Finset Point} (hM : M ∈ (A.erase z).biUnion W) :
        IsLine X M ∧ z ∈ M ∧ node B M ∈ M ∧ node B M ∈ B := by
      obtain ⟨x,hx,hM⟩ := mem_biUnion.mp hM
      obtain ⟨hM,zM⟩ := mem_filter.mp hM
      have xA := (mem_erase.mp hx).2
      exact ⟨(k.cov x (k.sub k.hA xA)).2.1 M hM,zM,node_mem ((k.d.cross_nodes k.cov k.hA xA hB BA).1 M hM)⟩
    refine card_le_card_of_injOn (node B) (fun M hM => (get hM).2.2.2) fun M hM N hN e => ?_
    obtain ⟨lM,zM,a,b⟩ := get hM
    obtain ⟨lN,zN,a',_⟩ := get hN
    by_contra ne
    exact k.ne_of hB BA b (lM.meet_once lN ne a ((show node B M = node B N from e) ▸ a') zM zN)
  rw [(k.d.seven B hB).2] at small
  omega
theorem absurd_mark : False := by
  obtain ⟨B,E,BE,eq⟩ := card_eq_two.mp (show (D.erase A).card = 2 by
    rw [card_erase_of_mem k.hA,k.d.size])
  obtain ⟨BA,hB⟩ := mem_erase.mp (show B ∈ D.erase A by rw [eq]; simp)
  obtain ⟨EA,hE⟩ := mem_erase.mp (show E ∈ D.erase A by rw [eq]; simp)
  obtain ⟨x,hx,xz,jx⟩ := k.reference hB BA
  obtain ⟨α,β,hα,mB⟩ := k.moebius hB hE BA EA BE hx xz jx
  obtain ⟨γ,δ,hγ,mE⟩ := k.moebius hE hB EA BA BE.symm hx xz jx
  have step {K L : Finset Point} (hK : K ∈ D) (KA : K ≠ A) (hL : L ∈ D) (LA : L ≠ A) (LK : L ≠ K)
      {a b : ℝ} (m : ∀ y ∈ K, ∀ s : ℝ, jet (u F) z (lp u (S y)) = s*jet (u A) z (lp u (S y)) → s = a+b/k.pos y) :
      b ≠ 0 ∧ ∀ y ∈ K, (∃ p ∈ L, k.pos p = a+b/k.pos y) ∧ a+b/k.pos y ≠ k.pos y ∧
        jet (u F) z (lp u (S y)) = (a+b/k.pos y)*jet (u A) z (lp u (S y)) := by
    constructor
    · rintro rfl
      obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < K.card by rw [(k.d.seven K hK).2]; decide)
      obtain ⟨M,hM,zM⟩ := k.hits hK hp (k.ne_of hK KA hp)
      obtain ⟨N,hN,zN⟩ := k.hits hK hq (k.ne_of hK KA hq)
      obtain ⟨s,_,sl,js,_⟩ := k.slope hK hp hM zM
      obtain ⟨s',_,sl',js',_⟩ := k.slope hK hq hN zN
      have e := m p hp s js
      have e' := m q hq s' js'
      rw [zero_div,add_zero] at e e'
      subst e; subst e'
      exact ne (k.same_slope hK hL LA LK hp hq hM hN zM zN sl sl')
    · intro y hy
      obtain ⟨M,hM,zM⟩ := k.hits hK hy (k.ne_of hK KA hy)
      obtain ⟨s,_,sl,js,_⟩ := k.slope hK hy hM zM
      have e := m y hy s js
      rw [← e]
      obtain ⟨p,pL,_,ps⟩ := k.lands hK hy hL LA LK hM sl
      refine ⟨⟨p,pL,ps⟩,fun h => ?_,js⟩
      apply cover_avoids (k.cov y (k.sub hK hy)) hM
      rw [sl y (k.sub hK hy),h]
      exact k.pos_eq hK KA hy
  obtain ⟨hβ,fB⟩ := step hB BA hE EA BE.symm mB
  obtain ⟨hδ,fE⟩ := step hE EA hB BA BE mE
  have card {K : Finset Point} (hK : K ∈ D) (KA : K ≠ A) : (K.image k.pos).card = 7 := by
    rw [card_image_of_injOn (fun p hp q hq e => k.pos_inj hK KA hp hq e),(k.d.seven K hK).2]
  have zero {K : Finset Point} (hK : K ∈ D) (KA : K ≠ A) : (0:ℝ) ∉ K.image k.pos := fun h => by
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    have := k.pos_eq hK KA hp
    rw [e,zero_mul] at this
    exact k.ne_of hK KA hp (k.only hK hp ((k.zeroF (k.sub hK hp)).mp this))
  have com : 6 ≤ (B.image k.pos ∩ E.image k.pos).card := by
    have ex : ∀ x ∈ A.erase z, ∃ s : ℝ, ∃ M ∈ S x, z ∈ M ∧
        ∀ p ∈ X, p ∈ M ↔ valAt p (form (u F)) = s*valAt p (form (u A)) := fun x hx => by
      obtain ⟨xz,xA⟩ := mem_erase.mp hx
      obtain ⟨M,hM,zM⟩ := k.hits k.hA xA xz
      obtain ⟨s,_,sl,_⟩ := k.slope k.hA xA hM zM
      exact ⟨s,M,hM,zM,sl⟩
    choose! s M hM zM sl using ex
    have : (A.erase z).card ≤ (B.image k.pos ∩ E.image k.pos).card := by
      refine card_le_card_of_injOn s (fun x hx => ?_) fun x hx y hy e => ?_
      · have xA := (mem_erase.mp hx).2
        obtain ⟨p,pB,_,ep⟩ := k.lands k.hA xA hB BA BA (hM x hx) (sl x hx)
        obtain ⟨q,qE,_,eq⟩ := k.lands k.hA xA hE EA EA (hM x hx) (sl x hx)
        exact mem_inter.mpr ⟨mem_image.mpr ⟨p,pB,ep⟩,mem_image.mpr ⟨q,qE,eq⟩⟩
      · exact k.same_slope k.hA hB BA BA (mem_erase.mp hx).2 (mem_erase.mp hy).2 (hM x hx) (hM y hy)
          (zM x hx) (zM y hy) (sl x hx) (e ▸ sl y hy)
    rwa [card_erase_of_mem k.zA,(k.d.seven A k.hA).2] at this
  obtain ⟨same,rfl,rfl⟩ := Exchange.no_exchange (card hB BA) (card hE EA) (zero hB BA) (zero hE EA) com hα hβ hγ hδ
    (fun s hs => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      obtain ⟨p,hp,e⟩ := (fB y hy).1
      exact mem_image.mpr ⟨p,hp,e⟩)
    (fun s hs => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      obtain ⟨p,hp,e⟩ := (fE y hy).1
      exact mem_image.mpr ⟨p,hp,e⟩)
    (fun s hs => by obtain ⟨y,hy,rfl⟩ := mem_image.mp hs; exact (fB y hy).2.1)
    (fun s hs => by obtain ⟨y,hy,rfl⟩ := mem_image.mp hs; exact (fE y hy).2.1)
  obtain ⟨y,hy⟩ : B.Nonempty := card_pos.mp (by rw [(k.d.seven B hB).2]; decide)
  have : k.pos y ∈ E.image k.pos := same ▸ mem_image_of_mem _ hy
  obtain ⟨w,hw,e⟩ := mem_image.mp this
  exact k.differ hB hE BA EA BE hx xz jx hy hw e.symm (fB y hy).2.2 (e ▸ (fE w hw).2.2)
end Mark
theorem SevenTriple.unmarked (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rich : Rich X D F) : Disjoint F (D.biUnion id) := by
  rw [disjoint_left]
  intro z zF hz
  obtain ⟨A,hA,zA⟩ := mem_biUnion.mp hz
  choose! S hS using fun x (hx : x ∈ X) => obtain_cover h hx
  obtain ⟨u,hu⟩ := eqs_exist X
  exact (Mark.mk h cap d hS hu rich hA zA zF).absurd_mark
theorem SevenTriple.rich_five (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (rich : Rich X D F) : F.card = 5 := by
  rw [← rich.2,sdiff_eq_self_of_disjoint (d.unmarked h cap rich)]
theorem SevenTriple.unfull_once (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) (rich : Rich X D F)
    (miss : Disjoint M (F \ D.biUnion id)) : (K.filter (M ∈ S ·)).card ≤ 1 :=
  d.miss_once cov hk rich ((d.unmarked h cap rich).mono_right (subset_biUnion_of_mem id hk)) miss
theorem SevenTriple.vertex_most_two (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hk : K ∈ D) (rF : Rich X D F) (rG : Rich X D G) (fg : F ≠ G)
    {v : Point} (vF : v ∈ F) (vG : v ∈ G) (vM : v ∈ M) : (K.filter (M ∈ S ·)).card ≤ 2 :=
  d.vertex_twice h cap cov hk rF rG fg
    ((d.unmarked h cap rF).mono_right (subset_biUnion_of_mem id hk))
    ((d.unmarked h cap rG).mono_right (subset_biUnion_of_mem id hk)) vF vG vM
    (disjoint_left.mp (d.unmarked h cap rF) vF)
end
end OMA.S_g_gasca_maeztu_7
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1.H1.lean#L4222-L4277 (via LTS Wiki)
-- Credit: @drdedge
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
variable {X K L M : Finset Point} {D : Finset (Finset Point)} {S : Point → Finset (Finset Point)}
  {a p x : Point}
def usage (S : Point → Finset (Finset Point)) (K M : Finset Point) : ℕ := (K.filter (M ∈ S ·)).card
def through3 (X : Finset Point) (D : Finset (Finset Point)) (p : Point) : Finset (Finset Point) :=
  X.powerset.filter fun M => IsLine X M ∧ p ∈ M ∧ ∀ K ∈ D, ¬ Disjoint M K
theorem mem_through3 : M ∈ through3 X D p ↔ IsLine X M ∧ p ∈ M ∧ ∀ K ∈ D, ¬ Disjoint M K :=
  mem_filter.trans (and_iff_right_of_imp fun e => mem_powerset.mpr e.1.sub)
def Full (X : Finset Point) (D : Finset (Finset Point)) (M : Finset Point) : Prop :=
  ¬ Rich X D M ∧ ∀ G, Rich X D G → ¬ Disjoint M (G \ D.biUnion id)
theorem swap_users (T : Finset Point) (W : Finset (Finset Point)) :
    ∑ x ∈ T, ((S x).filter (· ∈ W)).card = ∑ M ∈ W, usage S T M := by
  simp only [usage,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter,← card_filter]
  exact congrArg _ (ext fun M => by simp [and_comm])
namespace SevenTriple
theorem miss_total (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hL : L ∈ D)
    (miss : Disjoint M L) : ∑ K ∈ D, usage S K M ≤ 1 := by
  rw [← add_sum_erase _ _ hL,sum_eq_zero fun K hK => ?_]
  · exact card_le_one.mpr fun x hx y hy => d.double_once cov hL (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 miss
  · obtain ⟨ne,hK⟩ := mem_erase.mp hK
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx mx => ?_)
    obtain ⟨p,hp⟩ := (d.cross_nodes cov hK hx hL ne.symm).1 M mx
    exact disjoint_left.mp miss (mem_inter.mp hp).1 (mem_inter.mp hp).2
theorem carrier_sum (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (ha : a ∈ K) :
    ∑ x ∈ K.erase a, ((S x).filter (a ∈ ·)).card ≤ ∑ M ∈ through3 X D a, usage S K M := by
  rw [← swap_users]
  refine (sum_le_sum fun x hx => card_le_card fun M hM => ?_).trans
    (sum_le_sum_of_subset (erase_subset a K))
  obtain ⟨_,hx⟩ := mem_erase.mp hx
  obtain ⟨mx,aM⟩ := mem_filter.mp hM
  refine mem_filter.mpr ⟨mx,mem_through3.mpr ⟨(cov x ((d.seven K hK).1.sub hx)).2.1 M mx,aM,fun L hL => ?_⟩⟩
  by_cases e : L = K
  · exact not_disjoint_iff.mpr ⟨a,aM,e ▸ ha⟩
  · exact not_disjoint_iff_nonempty_inter.mpr ((d.cross_nodes cov hK hx hL e).1 M mx)
theorem hit_one (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (hx : x ∈ K)
    (hp : p ∈ X) (ne : p ≠ x) : ∃ M ∈ S x, p ∈ M := by
  have : p ∈ (S x).biUnion id := by
    rw [(cov x ((d.seven K hK).1.sub hx)).2.2]
    exact mem_erase.mpr ⟨ne,hp⟩
  exact mem_biUnion.mp this
theorem carrier_six (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (ha : a ∈ K) :
    6 ≤ ∑ M ∈ through3 X D a, usage S K M := by
  refine le_trans ?_ (d.carrier_sum cov hK ha)
  have := card_nsmul_le_sum (K.erase a) (fun x => ((S x).filter (a ∈ ·)).card) 1 fun x hx => by
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    obtain ⟨M,mx,aM⟩ := d.hit_one cov hK hx ((d.seven K hK).1.sub ha) ne.symm
    exact card_pos.mpr ⟨M,mem_filter.mpr ⟨mx,aM⟩⟩
  rwa [card_erase_of_mem ha,(d.seven K hK).2] at this
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1.H1.lean#L4290-L4345 (via LTS Wiki)
-- Credit: @drdedge
theorem node_sum (d : SevenTriple X D) (cov : ∀ x ∈ X, IsCover X x (S x)) (hp : p ∈ X \ D.biUnion id) :
    21+3*(through3 X D p).card ≤ 2*∑ M ∈ through3 X D p, ∑ K ∈ D, usage S K M := by
  obtain ⟨pX,off⟩ := mem_sdiff.mp hp
  let W := X.powerset.filter fun M => IsLine X M ∧ p ∈ M
  have hW {M} : M ∈ W ↔ IsLine X M ∧ p ∈ M :=
    mem_filter.trans (and_iff_right_of_imp fun e => mem_powerset.mpr e.1.sub)
  have sub : through3 X D p ⊆ W := fun M hM => hW.mpr ⟨(mem_through3.mp hM).1,(mem_through3.mp hM).2.1⟩
  have dis : Set.PairwiseDisjoint (D : Set (Finset Point)) id := fun K hK L hL ne => d.apart K hK L hL ne
  have all : (D.biUnion id).card = 21 := by
    rw [card_biUnion dis,show ∑ K ∈ D, (id K).card = ∑ K ∈ D, 7 from sum_congr rfl fun K hK => (d.seven K hK).2,
      sum_const,d.size]
    rfl
  have low : 21 ≤ ∑ M ∈ W, ∑ K ∈ D, usage S K M := by
    rw [sum_comm]
    have : ∑ K ∈ D, 7 = 21 := by rw [sum_const,d.size]; rfl
    rw [← this]
    refine sum_le_sum fun K hK => ?_
    rw [← swap_users]
    have := card_nsmul_le_sum K (fun x => ((S x).filter (· ∈ W)).card) 1 fun x hx => by
      obtain ⟨M,mx,pM⟩ := d.hit_one cov hK hx pX fun e => off (mem_biUnion.mpr ⟨K,hK,e ▸ hx⟩)
      exact card_pos.mpr ⟨M,mem_filter.mpr ⟨mx,hW.mpr ⟨(cov x ((d.seven K hK).1.sub hx)).2.1 M mx,pM⟩⟩⟩
    rwa [(d.seven K hK).2] at this
  have up : ∑ M ∈ W, (M ∩ D.biUnion id).card ≤ 21 := by
    rw [← all,← card_biUnion fun M hM N hN ne => disjoint_left.mpr fun z a b => by
      obtain ⟨zM,zD⟩ := mem_inter.mp a
      exact off ((hW.mp hM).1.meet_once (hW.mp hN).1 ne zM (mem_inter.mp b).1 (hW.mp hM).2 (hW.mp hN).2 ▸ zD)]
    exact card_le_card fun z hz => by
      obtain ⟨M,_,hz⟩ := mem_biUnion.mp hz
      exact (mem_inter.mp hz).2
  have three : ∀ M ∈ through3 X D p, 3 ≤ (M ∩ D.biUnion id).card := fun M hM => by
    have e : M ∩ D.biUnion id = D.biUnion fun K => M ∩ K := by ext z; simp; tauto
    rw [e,card_biUnion fun K hK L hL ne => (d.apart K hK L hL ne).mono inter_subset_right inter_subset_right]
    have := card_nsmul_le_sum D (fun K => (M ∩ K).card) 1 fun K hK =>
      card_pos.mpr (not_disjoint_iff_nonempty_inter.mp ((mem_through3.mp hM).2.2 K hK))
    rwa [d.size] at this
  have rest : ∀ M ∈ W \ through3 X D p, 2*∑ K ∈ D, usage S K M ≤ (M ∩ D.biUnion id).card := fun M hM => by
    obtain ⟨hM,no⟩ := mem_sdiff.mp hM
    obtain ⟨lM,pM⟩ := hW.mp hM
    obtain ⟨L,hL,miss⟩ : ∃ L ∈ D, Disjoint M L := by
      by_contra! n
      exact no (mem_through3.mpr ⟨lM,pM,n⟩)
    have one := d.miss_total cov hL miss
    by_cases z : ∑ K ∈ D, usage S K M = 0
    · omega
    obtain ⟨K,hK,ne⟩ := exists_ne_zero_of_sum_ne_zero z
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨hx,mx⟩ := mem_filter.mp hx
    have := (d.inside_hits (cov x ((d.seven K hK).1.sub hx)) hK hx).2 M mx
    omega
  have a := sum_sdiff (f := fun M => ∑ K ∈ D, usage S K M) sub
  have b := sum_sdiff (f := fun M => (M ∩ D.biUnion id).card) sub
  have c := sum_le_sum rest
  have e := card_nsmul_le_sum _ _ _ three
  rw [← mul_sum] at c
  rw [smul_eq_mul] at e
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1187612559b8bcc10004b6dd93feae2925abca2b/proofs/g-gasca-maeztu-7.R1.H3.R1.H2.R1.H2.R1.H1.lean#L4385-L4423 (via LTS Wiki)
-- Credit: @drdedge
theorem plain_once (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (no : ¬ Full X D M) : usage S K M ≤ 1 := by
  by_cases rich : Rich X D M
  · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx mx => ?_)).le.trans zero_le_one
    exact d.rich_unused h cap cov hK hx rich mx
  · obtain ⟨G,hG,miss⟩ : ∃ G, Rich X D G ∧ Disjoint M (G \ D.biUnion id) := by
      by_contra! n
      exact no ⟨rich,n⟩
    exact d.unfull_once h cap cov hK hG miss
theorem split_sum {W : Finset (Finset Point)} {f : Finset Point → ℕ} {m n : ℕ}
    (h1 : ∀ M ∈ W, ¬ Full X D M → f M ≤ m) (h2 : ∀ M ∈ W, Full X D M → f M ≤ m+n) :
    ∑ M ∈ W, f M ≤ m*W.card+n*(W.filter (Full X D)).card := by
  have : ∑ M ∈ W, (m+if Full X D M then n else 0) = m*W.card+n*(W.filter (Full X D)).card := by
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const]; simp [mul_comm]
  rw [← this]
  exact sum_le_sum fun M hM => by split_ifs with e <;> [exact h2 M hM e; exact h1 M hM e]
theorem carrier_full (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D)
    (two : ∀ M ∈ through3 X D a, Full X D M → usage S K M ≤ 2) : ∑ M ∈ through3 X D a, usage S K M ≤
      (through3 X D a).card+((through3 X D a).filter (Full X D)).card := by
  simpa using split_sum (m := 1) (n := 1) (fun M _ no => d.plain_once h cap cov hK no) two
theorem carrier_bound (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hK : K ∈ D) (ha : a ∈ K)
    (two : ∀ M ∈ through3 X D a, Full X D M → usage S K M ≤ 2) :
    6 ≤ (through3 X D a).card+((through3 X D a).filter (Full X D)).card :=
  (d.carrier_six cov hK ha).trans (d.carrier_full h cap cov hK two)
theorem node_seven (d : SevenTriple X D) (h : IsGC 7 X) (cap : Capped X 7)
    (cov : ∀ x ∈ X, IsCover X x (S x)) (hp : p ∈ X \ D.biUnion id)
    (two : ∀ M ∈ through3 X D p, Full X D M → ∀ K ∈ D, usage S K M ≤ 2) :
    7 ≤ (through3 X D p).card+2*((through3 X D p).filter (Full X D)).card := by
  have a := d.node_sum cov hp
  have b := split_sum (X := X) (D := D) (W := through3 X D p) (f := fun M => ∑ K ∈ D, usage S K M) (m := 3) (n := 3)
    (fun M _ no => by
      have := sum_le_card_nsmul D _ 1 fun K hK => d.plain_once h cap cov hK no
      rwa [d.size] at this)
    (fun M hM e => by
      have := sum_le_card_nsmul D _ 2 (two M hM e)
      rwa [d.size] at this)
  omega
end SevenTriple
end
end OMA.S_g_gasca_maeztu_7
end

/-! A finite chart change. The three specified carriers become the two
coordinate axes and the line x+y=0. -/
namespace GC7
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Eqn := ℝ × ℝ × ℝ

def proper (l : Eqn) := l.1 ≠ 0 ∨ l.2.1 ≠ 0
def trace (Y : Finset Pt) (l : Eqn) := Y.filter fun p => l.1*p.1 + l.2.1*p.2 + l.2.2 = 0
def realLine (Y G : Finset Pt) := ∃ l, proper l ∧ G = trace Y l
def axis (k : Fin 3) (p : Pt) := if k=0 then p.1 else if k=1 then p.2 else p.1+p.2

def NoPlane : Prop :=
  ∀ (Y : Finset Pt) (K : Fin 3 → Finset Pt), IsGC 7 Y →
    (∀ k, K k = Y.filter (fun x => axis k x = 0)) →
    (∀ k, (K k).card=7) → (∀ k l, k ≠ l → Disjoint (K k) (K l)) →
    (∀ G, realLine Y G → G.card ≤ 7) →
    ∀ F : Finset (Finset Pt), (∀ G, G ∈ F ↔ realLine Y G ∧
      (G.filter fun x => ∀ k, x ∉ K k).card=5) → F.card ≠ 3

variable {ι : Type} [DecidableEq ι]

def label (D : Fin 3 → Finset ι) (s t : ι → ℝ) (a b c : ℝ) (i : ι) : ℝ :=
  if i ∈ D 0 then b+c*s i else if i ∈ D 1 then a-c*s i
  else if i ∈ D 2 then a-b+c*s i else a+b*s i+c*t i

def labelledLine (X : Finset ι) (D : Fin 3 → Finset ι) (s t : ι → ℝ) (G : Finset ι) :=
  G ≠ X ∧ ∃ a b c, G = X.filter fun i => label D s t a b c i = 0

omit [DecidableEq ι] in
private theorem avoid_zero (X : Finset ι) (ne : X.Nonempty) (L H : ι → ℝ) :
    ∃ r : ℝ, ∀ i ∈ X, H i ≠ 0 → L i + r*H i ≠ 0 := by
  obtain ⟨p,_,hp⟩ := X.exists_max_image (fun i => -L i/H i) ne
  refine ⟨-L p/H p+1,fun i hi hn eq => ?_⟩
  have step : -L i/H i = -L p/H p+1 := (div_eq_iff hn).mpr (by linarith)
  exact absurd (step ▸ hp i hi : -L p/H p+1 ≤ -L p/H p) (by linarith)

/-- Affine projection preserving incidence even when the old chart had points at infinity. -/
private theorem project (X : Finset ι) (D : Fin 3 → Finset ι) (s t : ι → ℝ)
    (ne : X.Nonempty) (split : ∀ k l, k ≠ l → Disjoint (D k) (D l))
    (out : ∀ i ∈ X, (∀ k, i ∉ D k) → s i ≠ 0 ∧ s i ≠ -1) :
    ∃ (p : ι → Pt) (r h : ℝ),
      (∀ i ∈ X, ∀ k, i ∈ D k ↔ axis k (p i) = 0) ∧
      (∀ i ∈ X, ∀ a b c, a*(p i).1+b*(p i).2+c=0 ↔
        label D s t (a+c*r) (b+c*h) c i = 0) := by
  let U (i : ι) : ℝ := if i ∈ D 0 then 0 else 1
  let V (i : ι) : ℝ := if i ∈ D 0 then 1 else if i ∈ D 1 then 0
    else if i ∈ D 2 then -1 else s i
  let W (i : ι) : ℝ := if i ∈ D 0 then s i else if i ∈ D 1 then -s i
    else if i ∈ D 2 then s i else t i
  obtain ⟨h,hh⟩ := avoid_zero X ne W V
  obtain ⟨r,hr⟩ := avoid_zero X ne (fun i => W i + h*V i) U
  let H (i) := W i + h*V i + r*U i
  have nz (i) (hi : i ∈ X) : H i ≠ 0 := by
    by_cases k : i ∈ D 0
    · simpa only [H,show U i=0 by simp [U,k],mul_zero,add_zero] using
        hh i hi (by simp [V,k])
    exact hr i hi (by simp [U,k])
  let p (i) : Pt := (U i/H i,V i/H i)
  refine ⟨p,r,h,?_,?_⟩
  · intro i hi k
    have hu : (p i).1 = 0 ↔ U i = 0 := by simp [p,div_eq_zero_iff,nz i hi]
    have hv : (p i).2 = 0 ↔ V i = 0 := by simp [p,div_eq_zero_iff,nz i hi]
    have hw : (p i).1 + (p i).2 = 0 ↔ U i + V i = 0 := by
      simp only [p,← add_div]
      simp [div_eq_zero_iff,nz i hi]
    have h0 := split 0 1 (by decide)
    have h1 := split 0 2 (by decide)
    have h2 := split 1 2 (by decide)
    by_cases i0 : i ∈ D 0
    · have i1 := disjoint_left.mp h0 i0
      have i2 := disjoint_left.mp h1 i0
      fin_cases k <;> simp [axis,hu,hv,hw,U,V,i0,i1,i2]
    by_cases i1 : i ∈ D 1
    · have i2 := disjoint_left.mp h2 i1
      fin_cases k <;> simp [axis,hu,hv,hw,U,V,i0,i1,i2]
    by_cases i2 : i ∈ D 2
    · fin_cases k <;> simp [axis,hu,hv,hw,U,V,i0,i1,i2]
    obtain ⟨sn,sm⟩ := out i hi (by intro j; fin_cases j <;> assumption)
    have one : 1+s i ≠ 0 := fun eq => sm (by linarith)
    fin_cases k <;> simp [axis,hu,hv,hw,U,V,i0,i1,i2,sn,one]
  · intro i hi a b c
    have form : a*(p i).1+b*(p i).2+c =
        label D s t (a+c*r) (b+c*h) c i / H i := by
      have n := nz i hi
      dsimp only [p]
      field_simp
      dsimp only [H,U,V,W,label]
      split_ifs <;> ring
    rw [form,div_eq_zero_iff,or_iff_left (nz i hi)]

private theorem proper_on_image (Y : Finset Pt) (K : Fin 3 → Finset Pt)
    (ha : ∀ k, K k = Y.filter (fun x => axis k x = 0))
    (size : ∀ k, (K k).card=7) (dis : ∀ k l, k ≠ l → Disjoint (K k) (K l))
    (l : Eqn) (pl : proper l) : trace Y l ≠ Y := by
  intro eq
  have on (i) (p) (hp : p ∈ K i) := mem_filter.mp ((ha i) ▸ hp : p ∈ Y.filter _)
  have hits (i) (p) (hp : p ∈ K i) :
      l.1*p.1+l.2.1*p.2+l.2.2 = 0 := by
    have h : p ∈ trace Y l := eq.symm ▸ (on i p hp).1
    exact (mem_filter.mp h).2
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (K 0).card by rw [size]; decide)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (K 1).card by rw [size]; decide)
  have a : u.1=0 := (on 0 u hu).2
  have b : v.1=0 := (on 0 v hv).2
  have nz : z.1 ≠ 0 := fun h => disjoint_right.mp (dis 0 1 (by decide)) hz (by
    rw [ha]
    exact mem_filter.mpr ⟨(on 1 _ hz).1,h⟩)
  have hx := hits 0 u hu
  have hy := hits 0 v hv
  have h := hits 1 z hz
  rw [a,mul_zero,zero_add] at hx
  rw [b,mul_zero,zero_add] at hy
  have vy : u.2 ≠ v.2 := fun eq => ne (Prod.ext (a.trans b.symm) eq)
  have l2 := (mul_eq_zero.mp (show l.2.1*(u.2-v.2)=0 by linarith)).resolve_right
    (sub_ne_zero.mpr vy)
  rw [l2,zero_mul,zero_add] at hx
  rw [l2,zero_mul,add_zero,hx,add_zero] at h
  exact pl.elim (fun nn => nn ((mul_eq_zero.mp h).resolve_right nz)) (fun nn => nn l2)

omit [DecidableEq ι] in
private theorem included (X : Finset ι) (p : ι → Pt) (pred : Pt → Prop)
    [DecidablePred pred] :
    (X.filter fun x => pred (p x)).image p = (X.image p).filter pred := by
  ext z
  simp only [mem_image,mem_filter]
  constructor
  · rintro ⟨i,⟨hi,h⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,h⟩
  rintro ⟨⟨i,hi,rfl⟩,h⟩
  exact ⟨i,⟨hi,h⟩,rfl⟩

theorem by_chart (blocked : NoPlane)
    (X : Finset ι) (D : Fin 3 → Finset ι) (s t : ι → ℝ)
    (size : X.card = 36) (inside : ∀ k, D k ⊆ X ∧ (D k).card = 7)
    (apart : ∀ k l, k ≠ l → Disjoint (D k) (D l))
    (out : ∀ i ∈ X, (∀ k, i ∉ D k) → s i ≠ 0 ∧ s i ≠ -1)
    (cap : ∀ G, labelledLine X D s t G → G.card ≤ 7)
    (cov : ∀ i ∈ X, ∃ T : Fin 7 → Finset ι, (∀ j, labelledLine X D s t (T j)) ∧
      ∀ k ∈ X, (∃ j, k ∈ T j) ↔ k ≠ i)
    (F : Finset (Finset ι))
    (ff : ∀ G, G ∈ F ↔ labelledLine X D s t G ∧
      (G.filter fun i => ∀ k, i ∉ D k).card = 5) : F.card ≠ 3 := by
  have ne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨p,r,h,ak,eq⟩ := project X D s t ne apart out
  let Y := X.image p
  let K (k) := (D k).image p
  have sub {G} (g : labelledLine X D s t G) : G ⊆ X := by
    obtain ⟨_,a,b,c,rfl⟩ := g
    exact filter_subset _ _
  have inc (i : ι) (hi : i ∈ X) (a b c : ℝ) :
      label D s t a b c i = 0 ↔ (a-c*r)*(p i).1+(b-c*h)*(p i).2+c=0 := by
    simpa only [sub_add_cancel] using (eq i hi (a-c*r) (b-c*h) c).symm
  have inj : Set.InjOn p X := by
    intro i hi j hj same
    by_contra n
    obtain ⟨T,line,c⟩ := cov j hj
    obtain ⟨u,hu⟩ := (c i hi).mpr n
    obtain ⟨_,a,b,d,e⟩ := line u
    rw [e] at hu
    have v := (inc i hi a b d).mp (mem_filter.mp hu).2
    rw [same] at v
    have mem : j ∈ T u := by rw [e]; exact mem_filter.mpr ⟨hj,(inc j hj a b d).mpr v⟩
    exact (c j hj).mp ⟨u,mem⟩ rfl
  have ae (i : ι) (hi : i ∈ X) (G : Finset ι) (hg : G ⊆ X) :
      p i ∈ G.image p ↔ i ∈ G := by
    constructor
    · rintro h
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      exact inj (hg hj) hi e ▸ hj
    exact fun v => mem_image_of_mem p v
  have ai (G : Finset ι) (hg : G ⊆ X) : (G.image p).card = G.card :=
    card_image_of_injOn (inj.mono (by intro i hi; exact hg hi))
  have axis_spec (k) : K k = Y.filter (fun x => axis k x = 0) := by
    rw [show Y=X.image p from rfl,← included]
    have e : D k = X.filter fun i => axis k (p i) = 0 := by
      ext i
      exact ⟨fun hi => mem_filter.mpr ⟨(inside _).1 hi,(ak _ ((inside _).1 hi) k).mp hi⟩,
        fun hi => (ak _ (mem_filter.mp hi).1 k).mpr (mem_filter.mp hi).2⟩
    exact congrArg (fun t => Finset.image p t) e
  have ks (k) : (K k).card=7 := (ai _ (inside k).1).trans (inside k).2
  have ds (i j) (ij : i≠j) : Disjoint (K i) (K j) := by
    rw [disjoint_left]
    intro z zi zj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp zi
    exact disjoint_left.mp (apart i j ij) hv
      ((ae v ((inside i).1 hv) (D j) (inside j).1).mp zj)
  have eqL (a b c : ℝ) :
      (X.filter (fun i => label D s t a b c i = 0)).image p =
        trace Y (a-c*r,b-c*h,c) := by
    rw [filter_congr (fun i hi => inc i hi a b c)]
    exact included X p (fun z => (a-c*r)*z.1+(b-c*h)*z.2+c=0)
  have lift {G} (g : labelledLine X D s t G) : realLine Y (G.image p) := by
    obtain ⟨nx,a,b,c,rfl⟩ := g
    rw [eqL]
    by_cases l : proper (a-c*r,b-c*h,c)
    · exact ⟨_,l,rfl⟩
    have z : a-c*r=0 ∧ b-c*h=0 := by simpa [proper] using l
    have cn : c ≠ 0 := fun zero => nx (filter_true_of_mem fun i hi =>
      (inc i hi a b c).mpr (by rw [z.1,z.2,zero]; ring))
    obtain ⟨v,_,mv⟩ := X.exists_max_image (fun i => (p i).1) ne
    refine ⟨(1,0,-((p v).1+1)),Or.inl one_ne_zero,?_⟩
    apply filter_congr
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have := mv i hi
    simp only [z.1,z.2,zero_mul,one_mul,zero_add,add_zero]
    exact iff_of_false cn (by linarith)
  have drop {G} (g : realLine Y G) :
      ∃ S, labelledLine X D s t S ∧ G = S.image p := by
    obtain ⟨⟨a,b,c⟩,l,rfl⟩ := g
    have zz := proper_on_image Y K axis_spec ks ds (a,b,c) l
    let S := X.filter (fun i => label D s t (a+c*r) (b+c*h) c i=0)
    have se : S.image p = trace Y (a,b,c) := by
      dsimp only [S]
      rw [eqL,add_sub_cancel_right,add_sub_cancel_right]
    exact ⟨S,⟨fun w => zz (by rw [←se,w]),_,_,_,rfl⟩,se.symm⟩
  have gc : IsGC 7 Y := by
    refine ⟨by dsimp only [Y];rw [card_image_of_injOn inj,size],?_⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨T,line,c⟩ := cov i hi
    choose L pr el using fun j => lift (line j)
    refine ⟨L,pr,?_⟩
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have aux (k) : j ∈ T k ↔ (L k).1*(p j).1+(L k).2.1*(p j).2+(L k).2.2=0 := by
      rw [←ae _ hj _ (sub (line k)), el k]
      exact mem_filter.trans (and_iff_right (show p j ∈ Y from mem_image_of_mem p hj))
    exact ((exists_congr aux).symm.trans (c j hj)).trans (not_congr (inj.eq_iff hj hi)).symm
  have residual {G : Finset ι} (sg : G ⊆ X) :
      ((G.image p).filter fun x => ∀ k, x ∉ K k).card =
        (G.filter fun i => ∀ k, i ∉ D k).card := by
    rw [← included,ai _ ((filter_subset _ _).trans sg)]
    exact congrArg card (filter_congr fun i hi =>
      forall_congr' fun k => not_congr (ae _ (sg hi) _ (inside k).1))
  let family := F.image (fun G => G.image p)
  have fi : family.card = F.card := by
    apply card_image_of_injOn
    intro u hu v hv eqi
    have su := sub ((ff _).mp hu).1
    have sv := sub ((ff _).mp hv).1
    ext i
    by_cases h : i ∈ X
    · exact (ae _ h _ su).symm.trans (by rw [show u.image p = v.image p from eqi,ae _ h _ sv])
    exact iff_of_false (fun hi => h (su hi)) (fun hi => h (sv hi))
  rw [←fi]
  apply blocked Y K gc axis_spec ks ds _ family
  · intro G
    constructor
    · intro hg
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hg
      obtain ⟨line,ct⟩ := (ff S).mp hs
      exact ⟨lift line,(residual (sub line)).trans ct⟩
    rintro ⟨line,ct⟩
    obtain ⟨S,sl,rfl⟩ := drop line
    exact mem_image_of_mem _ ((ff S).mpr ⟨sl,(residual (sub sl)).symm.trans ct⟩)
  · intro G hG
    obtain ⟨S,g,rfl⟩ := drop hG
    rw [ai _ (sub g)]
    exact cap S g

end
end GC7

/-! The five-solution obstruction for an additive three-carrier chart. -/
namespace GC7
open Finset
open scoped Classical
noncomputable section

def firsts (A B : Finset ℝ) (w : ℝ) := A.filter fun x => -w-x ∈ B

def below (A : Finset ℝ) (x : ℝ) := A.filter (· < x)
def above (A : Finset ℝ) (x : ℝ) := A.filter (x < ·)

private theorem at_left {A B : Finset ℝ} {x y z : ℝ} (sum : x+y+z=0)
    (many : 3 ≤ (firsts A B z).card) :
    2 ≤ (below A x).card + (below B y).card ∧
      ((below A x).card + (below B y).card ≤ 2 →
        ∀ w : ℝ, 3 ≤ (firsts A B w).card → w ≤ z) := by
  let U (w : ℝ) := below A x ∪ (below B y).image fun t => -w-t
  have ct (w) : (U w).card ≤ (below A x).card + (below B y).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have small {w s} (h : s ∈ firsts A B w) (hw : z ≤ w) (ne : s ≠ x ∨ z < w) :
      s ∈ U w := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    by_cases lt : s < x
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨a,lt⟩))
    have k : -w-s < y := by
      rcases ne with n|n
      · linarith [lt_of_le_of_ne (not_lt.mp lt) (Ne.symm n)]
      · linarith
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨-w-s,mem_filter.mpr ⟨b,k⟩,by linarith⟩))
  constructor
  · have ss : firsts A B z ⊆ insert x (U z) := by
      intro s hs
      by_cases n : s=x
      · exact mem_insert.mpr (Or.inl n)
      exact mem_insert_of_mem (small hs le_rfl (Or.inl n))
    have := (card_le_card ss).trans (card_insert_le _ _)
    have := ct z
    omega
  · intro size w rep
    by_contra! p
    have ss : firsts A B w ⊆ U w := fun _ h => small h p.le (Or.inr p)
    have := (card_le_card ss).trans (ct w)
    omega

private theorem at_right {A B : Finset ℝ} {x y z : ℝ} (sum : x+y+z=0)
    (many : 3 ≤ (firsts A B z).card) :
    2 ≤ (above A x).card + (above B y).card ∧
      ((above A x).card + (above B y).card ≤ 2 →
        ∀ w : ℝ, 3 ≤ (firsts A B w).card → z ≤ w) := by
  let U (w : ℝ) := above A x ∪ (above B y).image fun t => -w-t
  have ct (w) : (U w).card ≤ (above A x).card + (above B y).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have large {w s} (h : s ∈ firsts A B w) (hw : w ≤ z) (ne : s ≠ x ∨ w < z) :
      s ∈ U w := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    by_cases gt : x < s
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨a,gt⟩))
    have k : y < -w-s := by
      rcases ne with n|n
      · linarith [lt_of_le_of_ne (not_lt.mp gt) n]
      · linarith
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨-w-s,mem_filter.mpr ⟨b,k⟩,by linarith⟩))
  constructor
  · have ss : firsts A B z ⊆ insert x (U z) := by
      intro s hs
      by_cases n : s=x
      · exact mem_insert.mpr (Or.inl n)
      exact mem_insert_of_mem (large hs le_rfl (Or.inl n))
    have := (card_le_card ss).trans (card_insert_le _ _)
    have := ct z
    omega
  · intro size w rep
    by_contra! p
    have ss : firsts A B w ⊆ U w := fun _ h => large h p.le (Or.inr p)
    have := (card_le_card ss).trans (ct w)
    omega

private theorem count_sides {ι : Type*} {T : Finset ι} {f : ι → ℝ}
    {A : Finset ℝ} (size : A.card=7) (sub : T.image f ⊆ A)
    (inj : Set.InjOn f T) {i j : ι} (lo : ∀ x ∈ T, f i ≤ f x)
    (hi : ∀ x ∈ T, f x ≤ f j) (le : f i ≤ f j) :
    (below A (f i)).card + (above A (f j)).card + T.card ≤ 7 ∧
    (7 ≤ (below A (f i)).card + (above A (f j)).card + T.card →
      ∀ z ∈ A, z ∉ T.image f → z < f i ∨ f j < z) := by
  let U := below A (f i) ∪ above A (f j)
  have ds : Disjoint (below A (f i)) (above A (f j)) := by
    rw [disjoint_left]
    intro z hz hk
    exact not_lt_of_ge (le.trans (mem_filter.mp hk).2.le) (mem_filter.mp hz).2
  have du : Disjoint U (T.image f) := by
    rw [disjoint_left]
    intro z hz hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    rcases mem_union.mp hz with r|r
    · exact (not_lt_of_ge (lo x hx)) (mem_filter.mp r).2
    exact (not_lt_of_ge (hi x hx)) (mem_filter.mp r).2
  have subs : U ∪ T.image f ⊆ A :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) sub
  have eq : (U ∪ T.image f).card =
      (below A (f i)).card + (above A (f j)).card + T.card := by
    rw [card_union_of_disjoint du,card_image_of_injOn inj,show U.card = _ from card_union_of_disjoint ds]
  refine ⟨by rw [← eq,←size]; exact card_le_card subs,?_⟩
  intro h z hz out
  have all := eq_of_subset_of_card_le subs (by omega)
  have uz : z ∈ U := (mem_union.mp (all.symm ▸ hz : z ∈ U ∪ T.image f)).resolve_right out
  rcases mem_union.mp uz with r|r
  · exact Or.inl (mem_filter.mp r).2
  exact Or.inr (mem_filter.mp r).2

/-- On a line with two increasing and one decreasing coordinate, at most five
solutions are possible. At equality an unused first label cannot pair with any
third label along the same line. -/
theorem five {ι : Type*} (T : Finset ι) (a b c : ι → ℝ) (A B C : Finset ℝ)
    (sizeA : A.card=7) (sizeB : B.card=7)
    (subA : T.image a ⊆ A) (subB : T.image b ⊆ B) (subC : T.image c ⊆ C)
    (injA : Set.InjOn a T) (injB : Set.InjOn b T)
    (same : ∀ x ∈ T, ∀ y ∈ T, a x ≤ a y → b x ≤ b y)
    (sum : ∀ x ∈ T, a x+b x+c x=0)
    (many : ∀ z ∈ C, 3 ≤ (firsts A B z).card)
    (bound : 5 ≤ T.card) :
    T.card = 5 ∧
      ∀ u ∈ A, u ∉ T.image a → ∀ v ∈ C,
        ¬ (∀ x ∈ T, (u < a x → c x < v) ∧ (a x < u → v < c x)) := by
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,lo⟩ := T.exists_min_image a ne
  obtain ⟨j,hj,top⟩ := T.exists_max_image a ne
  obtain ⟨x,hx⟩ := count_sides sizeA subA injA lo top (lo j hj)
  have y := (count_sides sizeB subB injB (i:=i) (j:=j)
    (fun k hk => same i hi k hk (lo k hk)) (fun k hk => same k hk j hj (top k hk))
    (same i hi j hj (lo j hj))).1
  obtain ⟨l,hl⟩ := at_left (sum i hi) (many _ (subC (mem_image_of_mem c hi)))
  obtain ⟨r,hr⟩ := at_right (sum j hj) (many _ (subC (mem_image_of_mem c hj)))
  refine ⟨by omega,?_⟩
  intro u hu out v hv cross
  rcases hx (by omega) u hu out with lt | gt
  · exact (not_lt_of_ge (hl (by omega) v (many v hv))) ((cross i hi).1 lt)
  exact (not_lt_of_ge (hr (by omega) v (many v hv))) ((cross j hj).2 gt)

end
end GC7

/-!
# The final incidence identities for three concurrent carriers

The coefficients were obtained by integer elimination.
Each branch is certified independently by a polynomial identity in Lean.
-/

namespace GC7
def Two (x y z : ℝ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 0 ∧ z = 0) ∨ (y = 0 ∧ z = 0)

theorem Two.map {x y z a b c : ℝ} (h : Two x y z)
    (hx : x = 0 → a = 0) (hy : y = 0 → b = 0) (hz : z = 0 → c = 0) :
    Two a b c := by
  rcases h with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
  · exact .inl ⟨hx u,hy v⟩
  · exact .inr (.inl ⟨hx u,hz v⟩)
  · exact .inr (.inr ⟨hy u,hz v⟩)

def Projections (a b c d e f g : ℝ) : Prop :=
  Two (-a*b*c*e + a*b*c + b - e) (-a*b*c + b*c - b - c) (a*b*c - b*c*d + c*d + 1) ∧
  Two (-b*c*d + b*d + c*d + 1) (-c*d*f + c*d + c - f) (-a*c*d - a*c + c*d - d) ∧
  Two (-a*b*d - a*b + b*d - d) (a*b*c - b*c*d + b*d + 1) (a*b*d - b*d*g + d - g)

def Pattern (a b c d e f g : ℝ) : Prop :=
  (a = -1 ∧ c*d*e = -1 ∧ b*d*f = -1 ∧ b*c*g = -1) ∨
  (a*e = -1 ∧ a*f = -1 ∧ c*d*e = -1 ∧ b*c*g = -1) ∨
  (a*e = -1 ∧ g = -1 ∧ c*d*e = -1 ∧ b*d*f = -1) ∨
  (b*c*d = -1 ∧ a*e = -1 ∧ a*f = -1 ∧ g = -1)

set_option maxHeartbeats 1800000 in
private theorem closeA (b c d : ℝ) (hb : b ≠ 1)
    (p : Two (-b*c^2*d + b*c*d - b*c + 1) (2*b*c - b - c) (-b*c*d - b*c + c*d + 1))
    (q : Two (-b*c*d + b*d + c*d + 1) (b*c*d^2 + b*c*d + c*d + 1) (2*c*d + c - d)) : False := by
  apply hb
  rcases p with ⟨p0,p1⟩ | ⟨p0,p2⟩ | ⟨p1,p2⟩ <;>
    rcases q with ⟨q0,q1⟩ | ⟨q0,q2⟩ | ⟨q1,q2⟩
  · linear_combination (-d/2 - 2) * p0 +
      (-c*d + d^2/2 + d - 1) * p1 +
      (-c/2 + d/2 + 1) * q0 +
      (-c/2) * q1
  · linear_combination (-d - 1) * p0 +
      (-c*d^2/2 - 3*c*d/4 + 3*d^2/4 - d - 1) * p1 +
      (-c/2 + d/2) * q0 +
      (-b*d/4 + b - c*d/4 - 1/2) * q2
  · linear_combination (-d/2 - 3/2) * p0 +
      (-c*d/2 - d/2 - 1) * p1 +
      (1/2 - c/2) * q1 +
      (b/2 - 1/2) * q2
  · linear_combination (-1) * p0 +
      (b*d + c*d + 1) * p2 +
      (-c*d - 1) * q0 +
      (b) * q1
  · linear_combination (-1) * p0 +
      (b/2 - c/2 + 1/2) * p2 +
      (b/2 + c/2 - 1/2) * q0 +
      (b^2/2 - b*c/2 - b/2) * q2
  · linear_combination (-1) * p0 +
      (b*d + 2*c*d - c - d + 2) * p2 +
      (b + 2*c - 2) * q1 +
      (-b*c + b - c*d - 1) * q2
  · linear_combination (-3*c*d^2 - c*d - 4*d - 1) * p1 +
      (5*c*d - 2) * p2 +
      (-8*c*d - 4*c - 4) * q0 +
      (3*c + 5) * q1
  · linear_combination (-c*d/2 + c/4 - 5*d/4 - 1) * p1 +
      (c/2 - 1) * p2 +
      (-3*c/2) * q0 +
      (5*b/4 + c/4) * q2
  · linear_combination (-3*c*d^2/2 - 11*c*d/4 - 5*c/4 - 3*d^2/4 - 11*d/4 - 1) * p1 +
      (-5*c/2 - 3*d/2 + 2) * p2 +
      (3*c - 3) * q1 +
      (3*b*d/4 + 11*b/4 - 3*c*d/4 - 5*c/4 - 3/2) * q2

set_option maxHeartbeats 1800000 in
private theorem closeB (b c d : ℝ) (hb : b ≠ 1)
    (p : Two (-b*c*d + b*d + c*d + 1) (c^2*d^2 + c^2*d + c*d + 1) (-c^2*d - c^2 + c - 1))
    (q : Two (-b*c*d - b*c + b - 1) (b*c^2*d - b*c*d + b*d + 1) (b^2*c^2*d^2 + b*c*d + b*d + 1)) : False := by
  apply hb
  rcases p with ⟨p0,p1⟩ | ⟨p0,p2⟩ | ⟨p1,p2⟩ <;>
    rcases q with ⟨q0,q1⟩ | ⟨q0,q2⟩ | ⟨q1,q2⟩
  · linear_combination (2*c/5 + d/5 + 4/5) * p0 +
      (4*b*c/5 + b*d/5 + b/5) * p1 +
      (2*c^2*d/5 + c*d^2/5 + 2*c*d/5 + 4/5) * q0 +
      (-2*c*d/5 - 2*c/5 - d/5 - 1) * q1
  · linear_combination (3*b^2*c*d/5 - 3*b^2/5 - b*c*d^2 + 3*b*c*d/5 + 3*b*c/5 + b*d + 3*b - c*d - 9*d/5 - 8/5) * p0 +
      (-9*b^2*d/5 + 3*b^2/5 + b*c - 4*b*d/5 - 21*b/5 + 1) * p1 +
      (3*b^2*d/5 - b*d^2 - 6*b*d/5 + c^2*d - 9*c*d^2/5 - 8*c*d/5 - d + 8/5) * q0 +
      (3*b/5 + 4*d/5 + 6/5) * q2
  · linear_combination (-b*c^2*d^2/5 - 3*b*c^2*d/5 - 2*b*c*d/5 - 2*b*c/5 - 2*b*d/5 - c^2*d^2/5 - c^2*d/5 + 4*c*d/5 + c) * p0 +
      (2*b^2*d/5 + 2*b*c/5 + b*d/5 + 7*b/5 + c*d/5 - 4/5) * p1 +
      (2*b*d/5 - 2*b/5 - 2*c/5 + d/5 + 2/5) * q1 +
      (-c*d/5 - 3*c/5 - d/5 - 3/5) * q2
  · linear_combination (-3*b*c*d/5 + 3*b/5 - c/5 - 1/5) * p0 +
      (3*b^2*d/5 - b*c/5 - 2*b*d/5 + 2*b/5 - 1/5) * p2 +
      (-3*b*d/5 + c^2/5 - c*d/5 - 2*c/5 + 1/5) * q0 +
      (3*b/5 - 4/5) * q1
  · linear_combination (-b*c^2*d/5 - 3*b*c*d/5 + 3*b/5 - c^2*d/5 + 3*c/5 - 3/5) * p0 +
      (b*c^2/5 - 2*b*d/5 - 3*b/5 - c*d/5 + c/5 + 1/5) * p2 +
      (-3*b*d/5 - c^3/5 - 2*c*d/5 + 2*c/5 - 1/5) * q0 +
      (-c/5 - 2/5) * q2
  · linear_combination (-b^2*d/5 - 2*b*c^2/5 + b*c*d/5 + 4*b*c/5 - 6*b*d/5 - 3*b/5 - 2*c^2*d/5 - 2*c^2/5 + 2*c/5) * p0 +
      (4*b^2*d^2/5 + 3*b^2*d/5 - 3*b*d/5 - 2*b/5 - 2*c*d/5 - 2/5) * p2 +
      (b^2*d/5 - 2*b*c/5 + 2*b*d + 7*b/5 - 2*c*d/5 - 4*d/5 - 1) * q1 +
      (-b/5 + 4*d/5 - 2/5) * q2
  · linear_combination (3*b*c/5 + 4*b*d/5 + 2*b/5) * p1 +
      (3*b*c*d/5 + 4*b*d^2/5 + 6*b*d/5) * p2 +
      (4*d/5 + 3/5) * q0 +
      (4*d/5 - 2/5) * q1
  · linear_combination (-2*b^2*c/5 - 6*b^2*d/5 - 3*b^2/5 + 6*b*d/5 + 8*b/5 - 12/5) * p1 +
      (-2*b^2*c*d/5 - 12*b^2*d/5 - b^2 + 6*b*d^2/5 + 32*b*d/5 - 12*d/5) * p2 +
      (b*c*d + b*c - 6*b*d/5 - 2*b/5 - 24*c*d/5 + 18*d/5 - 1) * q0 +
      (6*d/5 + 2/5) * q2
  · linear_combination (-6*b*c*d/5 + b/5) * p1 +
      (-3*b^2*d^2/5 + 4*b^2*d/5 - 6*b*c*d^2/5 - 8*b*d/5) * p2 +
      (-3*b*d/5 + 4*b/5 + 3*d/5 - 9/5) * q1 +
      (4/5 - 3*d/5) * q2

set_option maxHeartbeats 1800000 in
private theorem closeC (b c d : ℝ) (hb : b ≠ 1)
    (p : Two (b*c^3*d^2 + b*c^2*d + b*c*d + 1) (-b*c^2*d + b*c - b - c) (b*c^2*d - b*c*d + c*d + 1))
    (q : Two (-b*c*d + b*d + c*d + 1) (b*c*d^2 + b*c*d + c*d + 1) (-c^2*d - c^2 + c - 1)) : False := by
  apply hb
  rcases p with ⟨p0,p1⟩ | ⟨p0,p2⟩ | ⟨p1,p2⟩ <;>
    rcases q with ⟨q0,q1⟩ | ⟨q0,q2⟩ | ⟨q1,q2⟩
  · linear_combination (-2*b/5 - 2/5) * p0 +
      (-2*b*c*d/5 + 4*b*d/5 - 2*c*d/5 - 3*d/5 - 2/5) * p1 +
      (-b*c*d/5 - b*c/5 + 4*b/5 - 3/5) * q0 +
      (3*b*c/5 + b/5 - 2*c/5) * q1
  · linear_combination (b/5 - c/5 - 2/5) * p0 +
      (b*c*d/5 - 2*b*d/5 - c^2*d/5 - c*d - 4*c/5) * p1 +
      (3*c^2*d/5 + 2*c^2/5 - c + 3/5) * q0 +
      (2*b^2*d/5 + 3*b*d/5 - 4*b/5 + 3*c*d/5 + 6/5) * q2
  · linear_combination (-b/5 - 4*c/5 - d/5 - 3/5) * p0 +
      (-b*c*d/5 + 2*b*d/5 - 4*c^2*d/5 + c*d^2/5 + c*d/5 - 6*c/5 - d/5) * p1 +
      (2*c^2*d/5 - 2*c^2/5 + 2/5) * q1 +
      (-2*b^2*d/5 - 4*b*c*d/5 + b*d/5 - 6*b/5 + 2*c*d/5 - d/5 + 4/5) * q2
  · linear_combination (4*c*d/15 - 11/15) * p0 +
      (b*d/3 + 2*b/3 - 4*c^2*d^2/15 + 7*c*d/15 + 1/5) * p2 +
      (b*c/3 + 4*c^2*d^2/15 - c*d/5 - 4*c/15 - 1/3) * q0 +
      (-b*c/3 + b/3 - 4*c*d/15 + 4*c/15 - 2/15) * q1
  · linear_combination (4*c*d/15 + 4*c/15 - 4*d/15 - 19/15) * p0 +
      (-b*c/3 + 2*b/3 - 4*c^2*d^2/15 - 4*c^2*d/15 - 2*c/3 - 4*d/15 + 8/15) * p2 +
      (-b*c^2/3 + 2*b*c/3 - 11*c^2*d/15 - 11*c^2/15 + 17*c/15 - 1) * q0 +
      (-b*d - b/3 - 4*c*d^2/15 - 11*c*d/15 - 8*d/15 - 11/15) * q2
  · linear_combination (4*c*d/15 + 2*c/15 - 2*d/15 - 1) * p0 +
      (b*c*d/3 + b*c/3 + b*d/3 + b/3 - 4*c^2*d^2/15 - 2*c^2*d/15 + 2*c*d/15 - 2*c/5 - 4*d/15 + 7/15) * p2 +
      (-b*c^2/3 + b/3 - 2*c^2*d/15 + 4*c/15 - 7/15) * q1 +
      (-3*b*c*d/5 + b*d/3 - b/3 - 4*c*d^2/15 - 2*d/5) * q2
  · linear_combination (-4*c*d/5 - d - 4/5) * p1 +
      (-b*d/5 + 2*b/5 - 4*c*d/5 + 2/5) * p2 +
      (3*b*c/5 + 4*c*d/5 + c/5 - 4/5) * q0 +
      (b*c/5 - b/5 - c - 3/5) * q1
  · linear_combination (-4*c^2/5 + 11*c/5 - 8*d/5 - 2) * p1 +
      (6*b/5 - 4*c^2/5 + 11*c/5 - 8/5) * p2 +
      (6*b*c/5 + 8*c^2/5 - 14*c/5) * q0 +
      (-4*b*c/5 + 8*b*d/5 + 11*b/5 + 4*c/5 - 3/5) * q2
  · linear_combination (-4*c^2/15 - c/15 - 8*d^2/15 - 22*d/15 + 2/5) * p1 +
      (2*b*d/3 + 2*b/3 - 4*c^2/15 - 8*c*d/15 - 17*c/15 - 8*d/15 + 4/5) * p2 +
      (-2*b*c/3 + 2*b/3 + 8*c^2/15 + 6*c/5 - 6/5) * q1 +
      (-4*b*c/15 + 8*b*d^2/15 + 32*b*d/15 - b/15 + 4*c/15 - 8*d/15 + 3/5) * q2

set_option maxHeartbeats 1800000 in
private theorem closeD (a b c : ℝ) (hb : b ≠ 1)
    (p : Two (a^2*b*c + a*b*c + a*b + 1) (-a*b*c + b*c - b - c) (a*b^2*c + 2*b - 1))
    (q : Two (2*b*c - b - c) (a*b*c - a + b - 1) (-a*b*c^2 + a*c - c + 1)) : False := by
  apply hb
  rcases p with ⟨p0,p1⟩ | ⟨p0,p2⟩ | ⟨p1,p2⟩ <;>
    rcases q with ⟨q0,q1⟩ | ⟨q0,q2⟩ | ⟨q1,q2⟩
  · linear_combination (-b/2 - c/2 - 1) * p0 +
      (-a*b/2 - a*c/2 - a - 2*b) * p1 +
      (a*c/2 + a + b - 1/2) * q0 +
      (-b) * q1
  · linear_combination (b/4 - c/4 - 1/2) * p0 +
      (a*b/4 - a*c/4 - a/2 - b*c + b/2 + c/2 - 1/2) * p1 +
      (a*c/4 + b*c/2 - b/2 - c/2 + 3/4) * q0 +
      (b - 1/2) * q2
  · linear_combination (2*a + 2*c + 2) * p0 +
      (2*a^2 + 6*a - 4*b + 8) * p1 +
      (-3*a*c + 4*b*c - 4*b - 4*c + 1) * q1 +
      (-a + 4*b - 2) * q2
  · linear_combination (-b*c/2 + b/4 + c/4 - 1/2) * p0 +
      (a*c/2 + 1/2) * p2 +
      (a^2/4 + a*b*c/4 - a/4 + 1/4) * q0 +
      (-a*b/4 - a*c/4) * q1
  · linear_combination (-3*b^2/2 + b*c/2) * p0 +
      (3*a*b/2 - a*c/2 - 5*b*c + 9*b/2 + 5*c/2 - 1) * p2 +
      (-3*a*b^2/2 + 2*a*b*c + 3*a*b - 3*a/2 + 5*b/2 - 1/2) * q0 +
      (-5*b^2 + 7*b - 2) * q2
  · linear_combination (-2*b*c) * p0 +
      (2*a*c + 2) * p2 +
      (-a*c - 1) * q1 +
      (-a - 2*b) * q2
  · linear_combination (-b*c + 3*b/2 + c/2 - 1) * p1 +
      (1 - c) * p2 +
      (-a/2 + b*c/2 - b - c/2 + 3/2) * q0 +
      (b/2 + c/2) * q1
  · linear_combination (b*c^2/2 - 9*b*c/4 + b - c^2/4 + c/2 + 1/2) * p1 +
      (c^2/2 - 3*c/2 + 1) * p2 +
      (a*c/4 - b*c^2/4 + 5*b*c/4 - b + c^2/4 - 5*c/4 + 5/4) * q0 +
      (3*b/4 + c/4) * q2
  · linear_combination (a*b*c + 1) * p1 +
      (a*c + 1) * p2 +
      (-a*c - 1) * q1 +
      (-a + b - 1) * q2

set_option maxHeartbeats 3000000 in
/-- In the normalized triangle no pattern with the required projections exists. -/
theorem obstruction (a b c d e f g : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (ne : b ≠ 1)
    (branch : Pattern a b c d e f g) (proj : Projections a b c d e f g) : False := by
  have solve {x y : ℝ} (h : x*y = -1) (hx : x ≠ 0) : y = -1/x :=
    (eq_div_iff hx).mpr (by rwa [mul_comm])
  obtain ⟨h0,h1,h2⟩ := proj
  rcases branch with ⟨t1,t2,t3,t4⟩ | ⟨t1,t2,t3,t4⟩ | ⟨t1,t2,t3,t4⟩ | ⟨t1,t2,t3,t4⟩
  · have ve := solve t2 (mul_ne_zero hc hd)
    have vf := solve t3 (mul_ne_zero hb hd)
    have vg := solve t4 (mul_ne_zero hb hc)
    subst a e f g
    apply closeA b c d ne
    · apply Two.map h0
      · intro h
        have z := congrArg (fun z : ℝ => (c*d) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
      · intro h
        linear_combination h
      · intro h
        linear_combination h
    · apply Two.map h1
      · intro h
        linear_combination h
      · intro h
        have z := congrArg (fun z : ℝ => (b*d) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
      · intro h
        linear_combination h
  · have ve := solve t3 (mul_ne_zero hc hd)
    have vf := solve t2 ha
    have vg := solve t4 (mul_ne_zero hb hc)
    have va : a = c*d := mul_right_cancel₀ (right_ne_zero_of_mul (by rw [t1]; norm_num : a*e ≠ 0)) (t1.trans t3.symm)
    subst e f g a
    apply closeB b c d ne
    · apply Two.map h1
      · intro h
        linear_combination h
      · intro h
        have z := congrArg (fun z : ℝ => (c*d) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
      · intro h
        have z := congrArg (fun z : ℝ => (1/d) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
    · apply Two.map h2
      · intro h
        have z := congrArg (fun z : ℝ => (1/d) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
      · intro h
        linear_combination h
      · intro h
        have z := congrArg (fun z : ℝ => (b*c) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
  · have ve := solve t3 (mul_ne_zero hc hd)
    have vf := solve t4 (mul_ne_zero hb hd)
    have va : a = c*d := mul_right_cancel₀ (right_ne_zero_of_mul (by rw [t1]; norm_num : a*e ≠ 0)) (t1.trans t3.symm)
    subst e f g a
    apply closeC b c d ne
    · apply Two.map h0
      · intro h
        have z := congrArg (fun z : ℝ => (c*d) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
      · intro h
        linear_combination h
      · intro h
        linear_combination h
    · apply Two.map h1
      · intro h
        linear_combination h
      · intro h
        have z := congrArg (fun z : ℝ => (b*d) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
      · intro h
        have z := congrArg (fun z : ℝ => (1/d) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
  · have vd := solve t1 (mul_ne_zero hb hc)
    have ve := solve t2 ha
    have vf := solve t3 ha
    subst d e f g
    apply closeD a b c ne
    · apply Two.map h0
      · intro h
        have z := congrArg (fun z : ℝ => (a) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
      · intro h
        linear_combination h
      · intro h
        have z := congrArg (fun z : ℝ => (b) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
    · apply Two.map h1
      · intro h
        have z := congrArg (fun z : ℝ => (b*c) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
      · intro h
        have z := congrArg (fun z : ℝ => (a*b) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring
      · intro h
        have z := congrArg (fun z : ℝ => (b*c) * z) h
        rw [mul_zero] at z
        apply Eq.trans _ z
        field_simp
        ring

end GC7

namespace GC7

/-- Each of the nine private side nodes is in a transversal of type PPP. -/
def Contacts (a b c d e f g : ℝ) : Prop :=
  (a = -1 ∨ a*f = -1 ∨ g = -1) ∧
  (a = -1 ∨ a*e = -1 ∨ g = -1) ∧
  (a = -1 ∨ a*e = -1 ∨ a*f = -1) ∧
  (a*e = -1 ∨ c*d*e = -1) ∧ (a*f = -1 ∨ b*d*f = -1) ∧ (g = -1 ∨ b*c*g = -1) ∧
  (b*c*d = -1 ∨ b*d*f = -1 ∨ b*c*g = -1) ∧
  (b*c*d = -1 ∨ c*d*e = -1 ∨ b*c*g = -1) ∧
  (b*c*d = -1 ∨ c*d*e = -1 ∨ b*d*f = -1)

private theorem Two.rotate {x y z : ℝ} (h : Two x y z) : Two y z x := by
  unfold Two at *
  tauto

variable {a b c d e f g : ℝ}

private theorem spin (ha : a ≠ 0) (h : Projections a b c d e f g) :
    Projections a c (d/a) (a*b) f (g/a) (a*e) := by
  obtain ⟨h0,h1,h2⟩ := h
  refine ⟨h1.rotate.map ?_ ?_ ?_, h2.rotate.map ?_ ?_ ?_, h0.rotate.map ?_ ?_ ?_⟩
  · intro z; field_simp; linear_combination z
  · intro z; field_simp; linear_combination z
  · intro z; field_simp; linear_combination z
  · intro z; field_simp; linear_combination z
  · intro z; field_simp; linear_combination z
  · intro z; field_simp; linear_combination z
  · intro z; field_simp; linear_combination a*z
  · intro z; field_simp; linear_combination z
  · intro z; field_simp; linear_combination a*z

private theorem choose_variant {A B C D E F : Prop}
    (low : (B ∨ C) ∧ (A ∨ C) ∧ (A ∨ B))
    (high : (E ∨ F) ∧ (D ∨ F) ∧ (D ∨ E))
    (middle : (A ∨ D) ∧ (B ∨ E) ∧ (C ∨ F)) :
    (A ∧ D ∧ ((B ∧ F) ∨ (C ∧ E))) ∨
    (B ∧ E ∧ ((C ∧ D) ∨ (A ∧ F))) ∨
    (C ∧ F ∧ ((A ∧ E) ∨ (B ∧ D))) := by
  grind

private theorem common (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (ne : b ≠ 1) (proj : Projections a b c d e f g)
    (h : a*e = -1 ∧ c*d*e = -1 ∧
      ((a*f = -1 ∧ b*c*g = -1) ∨ (g = -1 ∧ b*d*f = -1))) : False := by
  apply obstruction _ _ _ _ _ _ _ ha hb hc hd ne _ proj
  rcases h with ⟨x,y,⟨p,q⟩|⟨p,q⟩⟩
  · exact .inr (.inl ⟨x,p,y,q⟩)
  exact .inr (.inr (.inl ⟨x,p,y,q⟩))

theorem incompatible (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (b1 : b ≠ 1) (c1 : c ≠ 1) (da : d ≠ a)
    (e1 : e ≠ 1) (f1 : f ≠ 1) (ga : g ≠ a)
    (eb : e ≠ b) (fc : f ≠ c) (gd : g ≠ d)
    (contact : Contacts a b c d e f g) (proj : Projections a b c d e f g) :
    False := by
  obtain ⟨l₀,l₁,l₂,m₀,m₁,m₂,r₀,r₁,r₂⟩ := contact
  by_cases low : a = -1
  · have pe := m₀.resolve_left fun h => e1 (mul_left_cancel₀ ha (by rw [h, mul_one,low]))
    have pf := m₁.resolve_left fun h => f1 (mul_left_cancel₀ ha (by rw [h, mul_one,low]))
    have pg := m₂.resolve_left fun h => ga (h.trans low.symm)
    exact obstruction _ _ _ _ _ _ _ ha hb hc hd b1 (.inl ⟨low,pe,pf,pg⟩) proj
  by_cases high : b*c*d = -1
  · have pe := m₀.resolve_right fun h =>
      eb (mul_left_cancel₀ (mul_ne_zero hc hd) (by rw [h,←high]; ring))
    have pf := m₁.resolve_right fun h =>
      fc (mul_left_cancel₀ (mul_ne_zero hb hd) (by rw [h,←high]; ring))
    have pg := m₂.resolve_right fun h =>
      gd (mul_left_cancel₀ (mul_ne_zero hb hc) (h.trans high.symm))
    exact obstruction _ _ _ _ _ _ _ ha hb hc hd b1 (.inr (.inr (.inr ⟨high,pe,pf,pg⟩))) proj
  rcases choose_variant
      ⟨l₀.resolve_left low,l₁.resolve_left low,l₂.resolve_left low⟩
      ⟨r₀.resolve_left high,r₁.resolve_left high,r₂.resolve_left high⟩
      ⟨m₀,m₁,m₂⟩ with h | ⟨x,y,p⟩ | ⟨x,y,p⟩
  · exact common ha hb hc hd b1 proj h
  · apply common ha hc (div_ne_zero hd ha) (mul_ne_zero ha hb) c1 (spin ha proj)
    refine ⟨x,?_,?_⟩
    · field_simp; linear_combination y
    rcases p with ⟨z,w⟩|⟨z,w⟩
    · left
      constructor
      · rwa [mul_div_cancel₀ _ ha]
      field_simp; linear_combination w
    · right
      exact ⟨z,by field_simp; linear_combination w⟩
  · have second := spin ha (spin ha proj)
    rw [mul_div_cancel_left₀ _ ha] at second
    apply common ha (div_ne_zero hd ha) hb (mul_ne_zero ha hc)
      (fun eq => da ((div_eq_one_iff_eq ha).mp eq)) second
    refine ⟨by rwa [mul_div_cancel₀ _ ha],?_,?_⟩
    · field_simp; linear_combination y
    rcases p with ⟨z,w⟩|⟨z,w⟩
    · left
      exact ⟨by field_simp; linear_combination z,by field_simp; linear_combination w⟩
    · right
      exact ⟨z,by field_simp; linear_combination w⟩

end GC7

/-! Elementary incidence facts in the residual set. -/
namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section

abbrev PlaneSet := Finset Point
abbrev Family := Finset PlaneSet
abbrev J := Fin 3

theorem all_three : ∀ i j k : J, i ≠ j → j ≠ k → k ≠ i → ∀ l : J, l=i ∨ l=j ∨ l=k := by decide
theorem cyclic : ∀ i : J, i ≠ i+1 ∧ i+1 ≠ i+2 ∧ i+2 ≠ i := by decide
theorem enumerate_three : ∀ i l : J, l=i ∨ l=i+1 ∨ l=i+2 := by decide

variable {Y : PlaneSet} {F : J → PlaneSet} {x y z : Point} {A B : PlaneSet}
  {i j k : J} {S : Family}

/-- A combinatorial cover of all nodes except the target. -/
structure Cover (Y : PlaneSet) (x : Point) (S : Family) : Prop where
  size : S.card ≤ 4
  line : ∀ l ∈ S, IsLine Y l
  out : ∀ l ∈ S, x ∉ l
  hit : ∀ p ∈ Y, p ≠ x → ∃ l ∈ S, p ∈ l

/-- Three distinct maximal lines, with none else. -/
structure Tri (Y : PlaneSet) (F : J → PlaneSet) : Prop where
  gc : IsGC 4 Y
  line : ∀ i, IsLine Y (F i)
  size : ∀ i, (F i).card = 5
  inj : Function.Injective F
  all : ∀ l, IsLine Y l → l.card = 5 → ∃ i, l = F i

theorem Tri.cover (h : Tri Y F) (hx : x ∈ Y) : ∃ S, Cover Y x S := by
  obtain ⟨L,g,hh⟩ := h.gc.2 x hx
  refine ⟨univ.image (fun i => lineSet Y (L i)),
    card_image_le.trans (by simp),?_,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,g i,rfl⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact fun hit => (hh x hx).mp ⟨i,(mem_filter.mp hit).2⟩ rfl
  · intro w hw ne
    obtain ⟨i,hi⟩ := (hh w hw).mpr ne
    exact ⟨_,mem_image_of_mem _ (mem_univ i),mem_filter.mpr ⟨hw,hi⟩⟩

theorem pencil_line (hx : x ∈ Y) (hy : y ∈ Y) (ne : x ≠ y) :
    ∃ A, IsLine Y A ∧ x ∈ A ∧ y ∈ A := by
  let l : Equation := (x.2-y.2,y.1-x.1,x.1*y.2-y.1*x.2)
  have pl : OMA.S_g_gasca_maeztu_7.proper l := by
    by_contra! bad
    unfold OMA.S_g_gasca_maeztu_7.proper at bad
    push Not at bad
    exact ne (Prod.ext (sub_eq_zero.mp bad.2).symm (sub_eq_zero.mp bad.1))
  refine ⟨lineSet Y l,⟨l,pl,rfl⟩,mem_filter.mpr ⟨hx,?_⟩,mem_filter.mpr ⟨hy,?_⟩⟩
  all_goals dsimp [through,l]; ring

/-- Distinct points on a line require distinct covering lines away from it. -/
theorem count_hit (la : IsLine Y A) (P : PlaneSet) (ss : P ⊆ A)
    (line : ∀ l ∈ S, IsLine Y l) (out : A ∉ S)
    (hit : ∀ p ∈ P, ∃ l ∈ S, p ∈ l) : P.card ≤ S.card := by
  choose! l mem on using hit
  exact card_le_card_of_injOn l mem (fun p hp q hq e =>
    la.meet_once (line _ (mem p hp)) (fun z => out (z ▸ mem p hp))
      (ss hp) (on p hp) (ss hq) (e.symm ▸ on q hq))

theorem Tri.cap (h : Tri Y F) (la : IsLine Y A) : A.card ≤ 5 := by
  by_contra! big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨S,c⟩ := h.cover (la.sub hx)
  have k := count_hit la (A.erase x) (erase_subset _ _) c.line
    (fun a => c.out _ a hx) (fun p hp =>
      c.hit p (la.sub (mem_erase.mp hp).2) (mem_erase.mp hp).1)
  rw [card_erase_of_mem hx] at k
  have := c.size
  omega

theorem Tri.used (h : Tri Y F) (c : Cover Y x S) (hx : x ∉ F i) : F i ∈ S := by
  by_contra bad
  have k := count_hit (h.line i) _ Subset.rfl c.line bad
    (fun p hp => c.hit p ((h.line i).sub hp) (fun eq => hx (eq ▸ hp)))
  rw [h.size] at k
  have := c.size
  omega

theorem Tri.meet (h : Tri Y F) (_ij : i ≠ j) : ∃ p ∈ F i, p ∈ F j := by
  by_contra! apart
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (F i).card by rw [h.size];decide)
  obtain ⟨S,c⟩ := h.cover ((h.line i).sub hx)
  have use := h.used c (apart x hx)
  have sub := erase_subset (F j) S
  have k := count_hit (h.line i) ((F i).erase x) (erase_subset _ _)
    (fun l hl => c.line _ (sub hl)) (fun hi => c.out _ (sub hi) hx) (by
      intro p hp
      obtain ⟨ne,pi⟩ := mem_erase.mp hp
      obtain ⟨l,hl,pl⟩ := c.hit p ((h.line i).sub pi) ne
      exact ⟨l,mem_erase.mpr ⟨fun e => apart p pi (e ▸ pl),hl⟩,pl⟩)
  rw [card_erase_of_mem hx,card_erase_of_mem use,h.size] at k
  have := c.size
  omega

theorem Tri.once (h : Tri Y F) (ij : i ≠ j) (xi : x ∈ F i) (xj : x ∈ F j)
    (yi : y ∈ F i) (yj : y ∈ F j) : x=y :=
  (h.line i).meet_once (h.line j) (h.inj.ne ij) xi xj yi yj

theorem Tri.no_triple (h : Tri Y F) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (vi : x ∈ F i) (vj : x ∈ F j) (vk : x ∈ F k) : False := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((F i).erase x).card by
    rw [card_erase_of_mem vi,h.size];decide)
  obtain ⟨yn,yi⟩ := mem_erase.mp hy
  have yj : y ∉ F j := fun hj => yn (h.once ij yi hj vi vj)
  have yk : y ∉ F k := fun hk => yn (h.once ki hk yi vk vi)
  obtain ⟨S,c⟩ := h.cover ((h.line i).sub yi)
  have uj := h.used c yj
  have uk := h.used c yk
  let T := (S.erase (F j)).erase (F k)
  have st : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have kk := count_hit (h.line i) (((F i).erase x).erase y) ((erase_subset _ _).trans (erase_subset _ _))
    (fun l hl => c.line l (st hl)) (fun l => c.out _ (st l) yi) (by
      intro p hp
      obtain ⟨py,p'⟩ := mem_erase.mp hp
      obtain ⟨px,pi⟩ := mem_erase.mp p'
      obtain ⟨l,hl,pl⟩ := c.hit p ((h.line i).sub pi) py
      have nj : l ≠ F j := fun e => px (h.once ij pi (e ▸ pl) vi vj)
      have nk : l ≠ F k := fun e => px (h.once ki (e ▸ pl) pi vk vi)
      exact ⟨l,mem_erase.mpr ⟨nk, mem_erase.mpr ⟨nj,hl⟩⟩,pl⟩)
  have ku := mem_erase.mpr ⟨h.inj.ne (Ne.symm jk),uk⟩
  unfold T at kk
  rw [card_erase_of_mem hy,card_erase_of_mem vi,h.size,card_erase_of_mem ku,card_erase_of_mem uj] at kk
  have := c.size
  omega

def inner (Y : PlaneSet) (F : J → PlaneSet) := Y.filter fun p => ∀ j, p ∉ F j

def single (F : J → PlaneSet) (i : J) :=
  (F i).filter fun p => ∀ j, p ∈ F j → j=i

theorem single_mem : x ∈ single F i ↔ x ∈ F i ∧ ∀ j, x ∈ F j → j=i := mem_filter

theorem single_excl (p : x ∈ single F i) (ij : i ≠ j) : x ∉ F j :=
  fun q => ij (single_mem.mp p |>.2 j q).symm

theorem Tri.vertex (h : Tri Y F) (i : J) :
    ∃ p, ∀ j, p ∈ F j ↔ i ≠ j := by
  obtain ⟨ij,jk,ki⟩ := cyclic i
  obtain ⟨p,pj,pk⟩ := h.meet jk
  refine ⟨p, fun j => ?_⟩
  rcases enumerate_three i j with rfl|rfl|rfl
  · exact iff_of_false (h.no_triple ij jk ki · pj pk) (fun h => h rfl)
  · exact iff_of_true pj ij
  exact iff_of_true pk ki.symm

theorem Tri.card_single (h : Tri Y F) (i : J) : (single F i).card=3 := by
  obtain ⟨ij,jk,ki⟩ := cyclic i
  obtain ⟨p,pi,pj⟩ := h.meet ij
  obtain ⟨q,qi,qk⟩ := h.meet ki.symm
  have pn : p ∉ F (i+2) := h.no_triple ij jk ki pi pj
  have ne : q ≠ p := fun e => pn (e ▸ qk)
  have eq : single F i = ((F i).erase p).erase q := by
    ext t
    simp only [single_mem,mem_erase]
    constructor
    · rintro ⟨ti,only⟩
      exact ⟨fun e => ki (only _ (e.symm ▸ qk)),fun e => ij (only _ (e.symm ▸ pj)).symm,ti⟩
    rintro ⟨nq,np,ti⟩
    refine ⟨ti,fun l tl => ?_⟩
    rcases enumerate_three i l with rfl|rfl|rfl
    · rfl
    · exact (np (h.once ij ti tl pi pj)).elim
    exact (nq (h.once ki.symm ti tl qi qk)).elim
  rw [eq,card_erase_of_mem (mem_erase.mpr ⟨ne,qi⟩),card_erase_of_mem pi,h.size]

theorem Tri.card_inner (h : Tri Y F) : (inner Y F).card=3 := by
  have hit (i j : J) (ij : i≠j) : ((F i) ∩ (F j)).card=1 := by
    obtain ⟨p,pi,pj⟩ := h.meet ij
    refine card_eq_one.mpr ⟨p,?_⟩
    ext q
    rw [mem_inter,mem_singleton]
    exact ⟨fun r => h.once ij r.1 r.2 pi pj,fun e => e.symm ▸ ⟨pi,pj⟩⟩
  have dd : Disjoint (F 0 ∩ F 2) (F 1 ∩ F 2) := by
    rw [disjoint_left]
    intro p u v
    exact h.no_triple (by decide : (0:J)≠1) (by decide : (1:J)≠2) (by decide)
      (mem_inter.mp u).1 (mem_inter.mp v).1 (mem_inter.mp u).2
  have r : ((F 0 ∪ F 1) ∩ F 2).card=2 := by
    rw [union_inter_distrib_right,card_union_of_disjoint dd,hit 0 2 (by decide),hit 1 2 (by decide)]
  have e : inner Y F = Y \ (F 0 ∪ F 1 ∪ F 2) := by
    ext p
    simp only [inner,mem_filter,mem_sdiff,mem_union]
    exact and_congr_right fun _ =>
      ⟨fun a => by rintro ((m|m)|m); exact a _ m; exact a _ m; exact a _ m,
       fun a i => by fin_cases i <;> tauto⟩
  have incl := union_subset (union_subset (h.line 0).sub (h.line 1).sub) (h.line 2).sub
  have t := card_union_add_card_inter (F 0) (F 1)
  have q := card_union_add_card_inter (F 0 ∪ F 1) (F 2)
  have z := hit 0 1 (by decide)
  have cap : Y.card=15 := h.gc.1
  rw [e,card_sdiff_of_subset incl]
  rw [h.size,h.size] at t
  rw [h.size] at q
  omega

end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section

structure InnerTri (Y : PlaneSet) (F : J → PlaneSet) (O : J → Point) (L : J → PlaneSet)
    : Prop extends Tri Y F where
  innerEq : ∀ x, x ∈ inner Y F ↔ ∃ i, O i = x
  oi : Function.Injective O
  edge : ∀ i, IsLine Y (L i)
  ends : ∀ i j, O j ∈ L i ↔ i ≠ j

variable {Y : PlaneSet} {F L : J → PlaneSet} {O : J → Point}
  {x y z : Point} {A : PlaneSet} {i j k : J}

theorem inner_mem : x ∈ inner Y F ↔ x ∈ Y ∧ ∀ j, x ∉ F j := mem_filter

theorem Tri.inner_line (h : Tri Y F) (hx : x ∈ inner Y F) :
    ∃ A, IsLine Y A ∧ x ∉ A ∧ ∀ y ∈ inner Y F, y ≠ x → y ∈ A := by
  obtain ⟨xY,off⟩ := inner_mem.mp hx
  obtain ⟨S,c⟩ := h.cover xY
  let R := univ.image F
  have ss : R ⊆ S := image_subset_iff.mpr fun i _ => h.used c (off i)
  have card : R.card=3 := by rw [show R=univ.image F from rfl,card_image_of_injective _ h.inj];simp [J]
  have small : (S \ R).card ≤ 1 := by
    rw [card_sdiff_of_subset ss,card]
    have := c.size
    omega
  have line (p) (hp : p ∈ inner Y F) (px : p ≠ x) :
      ∃ l ∈ S \ R, p ∈ l := by
    obtain ⟨pY,pF⟩ := inner_mem.mp hp
    obtain ⟨l,hl,pl⟩ := c.hit p pY px
    refine ⟨l,mem_sdiff.mpr ⟨hl,?_⟩,pl⟩
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact pF i pl
  have big : 0 < ((inner Y F).erase x).card := by
    rw [card_erase_of_mem hx,h.card_inner];decide
  obtain ⟨p,hp⟩ := card_pos.mp big
  obtain ⟨l,hl,pl⟩ := line _ (mem_erase.mp hp).2 (mem_erase.mp hp).1
  have hit := (mem_sdiff.mp hl).1
  refine ⟨l,c.line l hit,c.out l hit,?_⟩
  intro w hw ne
  obtain ⟨m,hm,wm⟩ := line w hw ne
  exact card_le_one.mp small _ hm _ hl ▸ wm

theorem Tri.inner_triangle (h : Tri Y F) :
    ∃ O L, InnerTri Y F O L := by
  let e := (equivFinOfCardEq h.card_inner).symm
  let O (i : J) := (e i).val
  have oi : Function.Injective O := fun i j hij => e.injective (Subtype.ext hij)
  have on (i : J) : O i ∈ inner Y F := (e i).property
  choose L line out hit using fun i => h.inner_line (on i)
  refine ⟨O,L,h,?_,oi,line,?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    rintro ⟨i,rfl⟩
    exact on i
  exact fun i j => ⟨fun m ee => out i (ee.symm ▸ m),
     fun hne => hit i _ (on j) (oi.ne hne.symm)⟩

namespace InnerTri
variable (g : InnerTri Y F O L)
include g

theorem inside (i : J) : O i ∈ inner Y F := (g.innerEq _).mpr ⟨_,rfl⟩
theorem oY (i : J) : O i ∈ Y := (inner_mem.mp (g.inside i)).1
theorem dis (i j : J) : O i ∉ F j := (inner_mem.mp (g.inside i)).2 j

theorem notSide (i j : J) : L i ≠ F j :=
  fun eq => g.dis (i+1) j (eq ▸ (g.ends i _).mpr (cyclic i).1)

theorem atMost (i : J) : (L i).card ≤ 4 := by
  have a := g.toTri.cap (g.edge i)
  by_contra! big
  obtain ⟨j,e⟩ := g.all (L i) (g.edge i) (by omega)
  exact g.notSide i j e

theorem diff (h : i ≠ j) : L i ≠ L j := fun eq =>
  (g.ends j j).mp (eq ▸ (g.ends i j).mpr h) rfl

theorem lineOfPair (la : IsLine Y A) (many : 2 ≤ (A ∩ inner Y F).card) :
    ∃ i, A = L i := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  obtain ⟨pa,pin⟩ := mem_inter.mp hp
  obtain ⟨qa,qin⟩ := mem_inter.mp hq
  obtain ⟨j,rfl⟩ := (g.innerEq p).mp pin
  obtain ⟨k,rfl⟩ := (g.innerEq q).mp qin
  obtain ⟨i,ij,ik⟩ : ∃ i, i ≠ j ∧ i ≠ k := by
    rcases enumerate_three j k with rfl | rfl | rfl
    · exact ⟨_,(cyclic k).1.symm,(cyclic k).1.symm⟩
    · exact ⟨_,(cyclic j).2.2,(cyclic j).2.1.symm⟩
    exact ⟨_,(cyclic j).1.symm,(cyclic j).2.1⟩
  refine ⟨i,by_contra fun neq => ne (la.meet_once (g.edge i) neq pa
    ((g.ends i j).mpr ij) qa ((g.ends i k).mpr ik))⟩

theorem oneHit (i : J) {p : Point} (hp : p ∈ single F i) :
    ∃ a q, q ∈ single F i ∧ q ≠ p ∧ q ∈ L a := by
  obtain ⟨j,k,ij,jk,ki,_⟩ : ∃ j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      ∀ t, t=i ∨ t=j ∨ t=k := ⟨i+1,i+2,(cyclic i).1,(cyclic i).2.1,
        (cyclic i).2.2,enumerate_three i⟩
  have pi := (single_mem.mp hp).1
  obtain ⟨S,c⟩ := g.toTri.cover ((g.line i).sub pi)
  have uj := g.toTri.used c (single_excl hp ij)
  have uk := g.toTri.used c (single_excl hp ki.symm)
  let R := (S.erase (F j)).erase (F k)
  have st : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have small : R.card ≤ 2 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨g.inj.ne jk.symm,uk⟩),card_erase_of_mem uj]
    have := c.size
    omega
  have pick (x : Point) (hx : x ∈ Y) (ne : x ≠ p) (xj : x ∉ F j) (xk : x ∉ F k) :
      ∃ A ∈ R, x ∈ A := by
    obtain ⟨A,hA,xA⟩ := c.hit x hx ne
    exact ⟨A,mem_erase.mpr ⟨fun e => xk (e ▸ xA),
      mem_erase.mpr ⟨fun e => xj (e ▸ xA), hA⟩⟩,xA⟩
  have hits (x) (hx : x ∈ (single F i).erase p) : ∃ A ∈ R, x ∈ A := by
    obtain ⟨ne,xt⟩ := mem_erase.mp hx
    exact pick x ((g.line i).sub (single_mem.mp xt).1) ne (single_excl xt ij) (single_excl xt ki.symm)
  have many : ((single F i).erase p).card = 2 := by
    rw [card_erase_of_mem hp,g.toTri.card_single]
  have find : ∃ A ∈ R, 2 ≤ (A ∩ inner Y F).card := by
    by_contra! no
    have every (x) (hx : x ∈ inner Y F) : ∃ A ∈ R, x ∈ A := by
      obtain ⟨xy,miss⟩ := inner_mem.mp hx
      exact pick x xy (fun e => miss i (e.symm ▸ pi)) (miss j) (miss k)
    choose! f m a using every
    have low : (inner Y F).card ≤ R.card := card_le_card_of_injOn f m fun x hx y hy eq =>
      card_le_one.mp (Nat.le_of_lt_succ (no (f x) (m x hx))) _
        (mem_inter.mpr ⟨a x hx,hx⟩) _ (mem_inter.mpr ⟨eq.symm ▸ a y hy,hy⟩)
    rw [g.toTri.card_inner] at low
    omega
  obtain ⟨A,hA,large⟩ := find
  obtain ⟨a,rfl⟩ := g.lineOfPair (c.line _ (st hA)) large
  by_contra! bad
  have N := count_hit (g.line i) ((single F i).erase p)
    ((erase_subset _ _).trans (filter_subset _ _))
    (S:=R.erase (L a)) (fun l hl => c.line _ (st (mem_erase.mp hl).2))
    (fun h => c.out _ (st (mem_erase.mp h).2) pi) (by
      intro q hq
      obtain ⟨l,hl,ql⟩ := hits q hq
      refine ⟨l, mem_erase.mpr ⟨?_,hl⟩,ql⟩
      intro e
      exact bad a q (mem_erase.mp hq).2 (mem_erase.mp hq).1 (e ▸ ql))
  rw [many,card_erase_of_mem hA] at N
  omega


theorem four (i : J) {p q : Point} (hj : p ∈ single F j) (hk : q ∈ single F k)
    (jk : j ≠ k) (hp : p ∈ L i) (hq : q ∈ L i) :
    L i = {p,q,O (i+1),O (i+2)} := by
  have ne : p ≠ q := fun e => single_excl hj jk (e.symm ▸ (single_mem.mp hk).1)
  have np (t : J) : p ≠ O t := fun e => g.dis t j (e ▸ (single_mem.mp hj).1)
  have nq (t : J) : q ≠ O t := fun e => g.dis t k (e ▸ (single_mem.mp hk).1)
  have o := g.oi.ne (cyclic i).2.1
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hp,hq,(g.ends _ _).mpr (cyclic i).1,(g.ends _ _).mpr (cyclic i).2.2.symm⟩
  exact (g.atMost i).trans (by simp [ne,np,nq,o])

theorem missing (i : J) : ∃ j, ∀ p ∈ single F j, p ∉ L i := by
  by_contra! touches
  obtain ⟨p,hp,tp⟩ := touches 0
  obtain ⟨q,hq,tq⟩ := touches 1
  obtain ⟨r,hr,tr⟩ := touches 2
  rw [g.four i hp hq (by decide) tp tq] at tr
  simp only [mem_insert,mem_singleton] at tr
  have s := (single_mem.mp hr).1
  rcases tr with rfl|rfl|rfl|rfl
  · exact single_excl hp (by decide : (0:J)≠2) s
  · exact single_excl hq (by decide : (1:J)≠2) s
  · exact g.dis _ _ s
  exact g.dis _ _ s

theorem uniqueMissing {a b : J} (ha : ∀ p ∈ single F j, p ∉ L a)
    (hb : ∀ p ∈ single F j, p ∉ L b) : a=b := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (single F j).card by rw [g.toTri.card_single];decide)
  obtain ⟨s,p,hp,_,ps⟩ := g.oneHit j hx
  obtain ⟨t,q,hq,ne,qt⟩ := g.oneHit j hp
  have st : s ≠ t := fun eq => ne ((g.edge t).meet_once (g.line j) (g.notSide t j)
    qt (single_mem.mp hq).1 (eq ▸ ps) (single_mem.mp hp).1)
  have sa : s ≠ a := fun e => ha p hp (e ▸ ps)
  have ta : t ≠ a := fun e => ha q hq (e ▸ qt)
  rcases all_three s t a st ta sa.symm b with rfl|rfl|e
  · exact (hb p hp ps).elim
  · exact (hb q hq qt).elim
  exact e.symm

end InnerTri

structure Grid (Y : PlaneSet) (F : J → PlaneSet) (O : J → Point) (L : J → PlaneSet) :
    Prop extends InnerTri Y F O L where
  touch : ∀ i j, i ≠ j → ∃ p ∈ single F j, p ∈ L i
  miss : ∀ i, ∀ p ∈ single F i, p ∉ L i

theorem Tri.grid (h : Tri Y F) : ∃ O L, Grid Y F O L := by
  obtain ⟨O,L,g⟩ := h.inner_triangle
  choose f miss using g.missing
  have inj : Function.Injective f := fun i j eq =>
    g.uniqueMissing (miss i) (eq.symm ▸ miss j)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have rep (i : J) : f (e.symm i)=i := e.apply_symm_apply i
  have dis (i : J) : ∀ p ∈ single F i, p ∉ L (e.symm i) := by
    simpa only [rep] using miss (e.symm i)
  refine ⟨O ∘ e.symm,L ∘ e.symm,⟨h,?_,g.oi.comp e.symm.injective,
    fun i => g.edge (e.symm i),?_⟩,?_,dis⟩
  · intro x
    rw [g.innerEq]
    exact ⟨by rintro ⟨i,rfl⟩; exact ⟨e i,by simp⟩,by rintro ⟨i,rfl⟩;exact ⟨e.symm i,rfl⟩⟩
  · intro i j
    simp only [Function.comp_apply,g.ends,ne_eq,e.symm.injective.eq_iff]
  intro i j ij
  by_contra! bad
  exact ij (e.symm.injective (g.uniqueMissing bad (dis j)))

namespace Grid
variable (g : Grid Y F O L)
include g

theorem away (i : J) : Disjoint (L i) (F i) := by
  obtain ⟨ij,jk,ki⟩ := cyclic i
  obtain ⟨p,hp,tp⟩ := g.touch _ _ ij
  obtain ⟨q,hq,tq⟩ := g.touch _ _ ki.symm
  rw [g.toInnerTri.four i hp hq jk tp tq,disjoint_left]
  intro x h xF
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact single_excl hp ij.symm xF
  · exact single_excl hq ki xF
  · exact g.toInnerTri.dis _ _ xF
  exact g.toInnerTri.dis _ _ xF

theorem own (i : J) : O i ∉ L i := fun a => (g.ends _ _).mp a rfl

theorem pair {A : PlaneSet} (la : IsLine Y A) (a : x ∈ A) (b : y ∈ A)
    (c : x ∈ L i) (d : y ∈ L i) (ne : x ≠ y) : A=L i :=
  by_contra fun neq => ne (la.meet_once (g.edge i) neq a c b d)

theorem pair_false {A : PlaneSet} (la : IsLine Y A) (ax : x ∈ A)
    (ay : y ∈ A) (li : x ∈ L i) (lj : y ∈ L i) (ne : x ≠ y)
    (az : z ∈ A) (fz : z ∈ F i) : False :=
  disjoint_left.mp (g.away i) ((g.pair la ax ay li lj ne) ▸ az) fz

theorem both {p : Point} (pi : p ∈ single F i) (ij : i ≠ j) (jk : j ≠ k)
    (ki : k ≠ i) (pj : p ∈ L j) (pk : p ∈ L k) : False :=
  g.toInnerTri.dis i i (((g.edge j).meet_once (g.edge k) (g.toInnerTri.diff jk)
    pj pk ((g.ends _ _).mpr ij.symm) ((g.ends _ _).mpr ki)) ▸ (single_mem.mp pi).1)

theorem row (i : J) : ∃ p : J → Point, Function.Injective p ∧
    (∀ x, x ∈ single F i ↔ ∃ h, p h = x) ∧ p 0 ∈ L (i+2) ∧ p 2 ∈ L (i+1) := by
  obtain ⟨ij,jk,ki⟩ := cyclic i
  obtain ⟨a,ha,ta⟩ := g.touch _ _ ki
  obtain ⟨b,hb,tb⟩ := g.touch _ _ ij.symm
  have ba : b ≠ a := fun e => g.both hb ij jk ki tb (e.symm ▸ ta)
  have card : (((single F i).erase a).erase b).card=1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ba,hb⟩),card_erase_of_mem ha,g.toTri.card_single]
  obtain ⟨m,mem⟩ := card_pos.mp (show 0 < (((single F i).erase a).erase b).card by omega)
  obtain ⟨mb,mem'⟩ := mem_erase.mp mem
  obtain ⟨ma,hm⟩ := mem_erase.mp mem'
  let p : J → Point := ![a,m,b]
  have inj : Function.Injective p := by
    intro s t
    fin_cases s <;> fin_cases t <;> simp [p,ba,ma,mb,Ne.symm ba,Ne.symm ma,Ne.symm mb]
  have sub : univ.image p ⊆ single F i := by
    apply image_subset_iff.mpr
    intro h _
    fin_cases h
    · exact ha
    · exact hm
    exact hb
  have eq : univ.image p = single F i := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,g.toTri.card_single];simp [J])
  refine ⟨p,inj,fun x => ?_,ta,tb⟩
  simp [← eq]
end Grid

end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section

structure Rows (Y : PlaneSet) (F : J → PlaneSet) (O : J → Point) (L : J → PlaneSet)
    (P : J → J → Point) : Prop extends Grid Y F O L where
  pinj : ∀ i, Function.Injective (P i)
  priv : ∀ i x, x ∈ single F i ↔ ∃ h, P i h = x
  lo : ∀ i, P i 0 ∈ L (i+2)
  hi : ∀ i, P i 2 ∈ L (i+1)

variable {Y : PlaneSet} {F L : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {x y z : Point} {A B : PlaneSet} {i j k t : J} {R : Family}

theorem Tri.rows (h : Tri Y F) : ∃ O L P, Rows Y F O L P := by
  obtain ⟨O,L,g⟩ := h.grid
  choose P inj mem edges using g.row
  exact ⟨O,L,P,g,inj,mem,fun i => (edges i).1,fun i => (edges i).2⟩

/-- Delete the opposite side from a cover of a vertex. -/
structure Slice (Y : PlaneSet) (F : J → PlaneSet) (O : J → Point) (i : J) (R : Family) : Prop where
  line : ∀ l ∈ R, IsLine Y l
  sides : ∀ l ∈ R, ∀ j, i ≠ j → ∃ x ∈ single F j, x ∈ l ∧ ∀ m ∈ R, x ∈ m → l=m
  hit : ∀ j, ∃ l ∈ R, O j ∈ l

namespace Rows
variable (g : Rows Y F O L P)
include g

theorem pSingle (i t : J) : P i t ∈ single F i := (g.priv _ _).mpr ⟨t,rfl⟩
theorem pF (i t : J) : P i t ∈ F i := (single_mem.mp (g.pSingle i t)).1
theorem pY (i t : J) : P i t ∈ Y := (g.line i).sub (g.pF i t)
theorem pNe (h : i ≠ j) (s t : J) : P i s ≠ P j t :=
  fun e => single_excl (g.pSingle i s) h (e.symm ▸ (g.pF j t))
theorem oNe (i j t : J) : O i ≠ P j t :=
  fun e => g.toInnerTri.dis i j (e.symm ▸ (g.pF j t))

theorem slice (i : J) : ∃ R, Slice Y F O i R := by
  obtain ⟨v,vm⟩ := g.toTri.vertex i
  obtain ⟨S,c⟩ := g.toTri.cover ((g.line (i+1)).sub ((vm _).mpr (cyclic i).1))
  have use := g.toTri.used c (fun h => (vm i).mp h rfl)
  let R := S.erase (F i)
  have size : R.card ≤ 3 := by
    unfold R
    rw [card_erase_of_mem use]
    have := c.size
    omega
  have rs : R ⊆ S := erase_subset _ _
  have pick (x) (hx : x ∈ Y) (ne : x ≠ v) (out : x ∉ F i) : ∃ A ∈ R, x ∈ A := by
    obtain ⟨A,hA,xa⟩ := c.hit x hx ne
    exact ⟨A,mem_erase.mpr ⟨fun e => out (e ▸ xa),hA⟩,xa⟩
  refine ⟨R,fun _ hl => c.line _ (rs hl),?_,fun j =>
    pick _ (g.toInnerTri.oY j) (fun e => g.toInnerTri.dis j _
      (e.symm ▸ (vm _).mpr (cyclic i).1)) (g.toInnerTri.dis j i)⟩
  intro A hA j ij
  have jv := (vm _).mpr ij
  have hits (p) (hp : p ∈ single F j) : ∃ l ∈ R, p ∈ l := by
    obtain ⟨k,ki,kj⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
      (by decide : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) i j
    exact pick p ((g.line j).sub (single_mem.mp hp).1)
      (fun e => single_excl hp kj.symm (e.symm ▸ (vm _).mpr ki.symm)) (single_excl hp ij.symm)
  by_contra! bad
  have n := count_hit (g.line j) (single F j) (filter_subset _ _)
    (S:=R.erase A) (fun _ h => c.line _ (rs (mem_erase.mp h).2))
    (fun h => c.out _ (rs (mem_erase.mp h).2) jv) (by
      intro p hp
      obtain ⟨l,hl,pl⟩ := hits p hp
      by_cases e : l=A
      · obtain ⟨m,hm,pm,ne⟩ := bad p hp (e ▸ pl)
        exact ⟨m,mem_erase.mpr ⟨ne.symm,hm⟩,pm⟩
      exact ⟨l,mem_erase.mpr ⟨e,hl⟩,pl⟩)
  rw [g.toTri.card_single,card_erase_of_mem hA] at n
  omega

theorem pEdge (i t k : J) : P i t ∈ L k ↔ t ≠ 1 ∧ k = i+2+t := by
  have pk (a b : J) (e : P i a ∈ L k) (f : P i b ∈ L k) : a=b :=
    g.pinj i ((g.edge k).meet_once (g.line i) (g.toInnerTri.notSide k i) e
      (g.pF i _) f (g.pF i _))
  rcases enumerate_three i k with e|e|e
  · subst k
    refine iff_of_false (g.miss i _ (g.pSingle i t)) ?_
    exact (by decide : ∀ i t : J, ¬(t ≠ 1 ∧ i=i+2+t)) i t
  · subst k
    rw [show (t ≠ 1 ∧ i+1 = i+2+t) ↔ t=2 from
      (by decide : ∀ i t : J, (t ≠ 1 ∧ i+1 = i+2+t) ↔ t=2) i t]
    exact ⟨fun x => pk t _ x (g.hi i), fun et => et.symm ▸ g.hi i⟩
  subst k
  rw [show (t ≠ 1 ∧ i+2 = i+2+t) ↔ t=0 from
    (by decide : ∀ i t : J, (t ≠ 1 ∧ i+2 = i+2+t) ↔ t=0) i t]
  exact ⟨fun x => pk t _ x (g.lo i), fun et => et.symm ▸ g.lo i⟩

theorem noSliceEdge (s : Slice Y F O i R) (ha : A ∈ R) (ij : i ≠ j) : A ≠ L j := by
  obtain ⟨p,hp,pa,_⟩ := s.sides A ha j ij
  exact fun e => g.miss j p hp (e ▸ pa)

theorem throughOwn (s : Slice Y F O i R) (ha : A ∈ R) (ij : i ≠ j)
    (oa : O j ∈ A) (nl : A ≠ L i) :
    P j 1 ∈ A ∧ ∀ B ∈ R, P j 1 ∈ B → A=B := by
  obtain ⟨p,hp,pa,u⟩ := s.sides A ha j ij
  obtain ⟨t,rfl⟩ := (g.priv _ _).mp hp
  suffices e : t=1 by subst t;exact ⟨pa,u⟩
  by_contra ne
  have jt : j+2+t ≠ j := (by decide : ∀ j t : J, t ≠ 1 → j+2+t ≠ j) j t ne
  have eq := g.toGrid.pair (s.line _ ha) oa pa ((g.ends _ _).mpr jt)
    ((g.pEdge _ _ _).mpr ⟨ne,rfl⟩) (g.oNe _ _ _)
  by_cases h : i = j+2+t
  · exact nl (h.symm ▸ eq)
  exact g.noSliceEdge s ha h eq

theorem options (s : Slice Y F O i R) (ha : A ∈ R) (ij : i ≠ j)
    (oa : O i ∈ A) : P j 1 ∈ A ∨ ∃ p ∈ single F j, p ∈ A ∧ p ∈ L i := by
  obtain ⟨p,hp,pa,_⟩ := s.sides A ha j ij
  obtain ⟨t,rfl⟩ := (g.priv _ _).mp hp
  by_cases ne : t=1
  · exact .inl (ne ▸ pa)
  by_cases e : i = j+2+t
  · exact .inr ⟨_,hp,pa,(g.pEdge _ _ _).mpr ⟨ne,e⟩⟩
  exact (g.noSliceEdge s ha e (g.toGrid.pair (s.line _ ha) oa pa ((g.ends _ _).mpr (Ne.symm e))
    ((g.pEdge _ _ _).mpr ⟨ne,rfl⟩) (g.oNe _ _ _))).elim

theorem required (s : Slice Y F O i R) (ha : A ∈ R) (ij : i ≠ j)
    (oa : O i ∈ A) (pa : P j 1 ∈ A) : L i ∈ R := by
  obtain ⟨B,hB,ob⟩ := s.hit j
  by_contra out
  obtain ⟨_,u⟩ := g.throughOwn s hB ij ob (fun e => out (e ▸ hB))
  obtain rfl := u A ha pa
  obtain ⟨k,ki,kj⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) i j
  exact g.noSliceEdge s hB ki.symm (g.toGrid.pair (s.line _ hB) oa ob
    ((g.ends _ _).mpr ki) ((g.ends _ _).mpr kj) (g.oi.ne ij))

theorem second (i : J) : ∃ M, IsLine Y M ∧ O i ∈ M ∧ ∀ j, i ≠ j → P j 1 ∈ M := by
  obtain ⟨R,s⟩ := g.slice i
  obtain ⟨A,hA,oa⟩ := s.hit i
  have ne : A ≠ L i := fun e => g.toGrid.own i (e ▸ oa)
  have use : L i ∈ R := by
    obtain ⟨ij,jk,ki⟩ := cyclic i
    rcases g.options s hA ij oa with p|⟨p,hp,pa,pl⟩
    · exact g.required s hA ij oa p
    rcases g.options s hA ki.symm oa with q|⟨q,hq,qa,ql⟩
    · exact g.required s hA ki.symm oa q
    exact (ne (g.toGrid.pair (s.line _ hA) pa qa pl ql
      (fun e => single_excl hp jk (e.symm ▸ (single_mem.mp hq).1)))).elim
  refine ⟨A,s.line _ hA,oa,fun j ij => ?_⟩
  obtain ⟨p,hp,pa,u⟩ := s.sides A hA j ij
  obtain ⟨t,rfl⟩ := (g.priv _ _).mp hp
  by_cases e : t=1
  · exact e ▸ pa
  have nh : i ≠ j+2+t := fun eq => ne (u _ use ((g.pEdge _ _ _).mpr ⟨e,eq⟩))
  exact (g.noSliceEdge s hA nh (g.toGrid.pair (s.line _ hA) oa pa ((g.ends _ _).mpr nh.symm)
    ((g.pEdge _ _ _).mpr ⟨e,rfl⟩) (g.oNe _ _ _))).elim

end Rows
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section

structure Net (Y : PlaneSet) (F : J → PlaneSet) (O : J → Point) (L M : J → PlaneSet)
    (P : J → J → Point) : Prop extends Rows Y F O L P where
  mid : ∀ i, IsLine Y (M i)
  mOwn : ∀ i, O i ∈ M i
  mHit : ∀ i j, i ≠ j → P j 1 ∈ M i

variable {Y : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {x y z : Point} {A B : PlaneSet} {i j k s t : J}

theorem Tri.net (h : Tri Y F) : ∃ O L M P, Net Y F O L M P := by
  obtain ⟨O,L,P,r⟩ := h.rows
  choose M line on hit using r.second
  exact ⟨O,L,M,P,r,line,on,hit⟩

structure Cut (Y : PlaneSet) (F : J → PlaneSet) (A : PlaneSet) : Prop where
  line : IsLine Y A
  diff : ∀ i, A ≠ F i
  meet : ∀ i, ∃ p ∈ F i, p ∈ A

namespace Net
variable (g : Net Y F O L M P)
include g

theorem mNotF (i j : J) : M i ≠ F j :=
  fun e => g.toInnerTri.dis i j (e ▸ g.mOwn i)

theorem middle_off (i j : J) : P i 1 ∉ L j :=
  fun h => (g.toRows.pEdge _ _ _ |>.mp h).1 rfl

theorem mNotL (i j : J) : M i ≠ L j :=
  fun e => g.middle_off (i+1) j (e ▸ g.mHit _ _ (cyclic i).1)

theorem mOther (ij : i ≠ j) : O j ∉ M i := by
  obtain ⟨k,ki,kj⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) i j
  exact fun h => g.mNotL i k (g.toGrid.pair (g.mid i) (g.mOwn i) h
    ((g.ends _ _).mpr ki) ((g.ends _ _).mpr kj) (g.oi.ne ij))

theorem ownOff (i : J) : P i 1 ∉ M i := by
  obtain ⟨ij,jk,ki⟩ := cyclic i
  have ne : M i ≠ M (i+1) := fun e => g.mOther ij.symm (e ▸ g.mOwn i)
  exact fun mi => g.toRows.pNe ki.symm 1 1 ((g.mid i).meet_once (g.mid (i+1))
    ne mi (g.mHit _ _ ij.symm) (g.mHit _ _ ki.symm) (g.mHit _ _ jk))

theorem mSingle (ij : i ≠ j) (hm : x ∈ M i) (hf : x ∈ F j) : x=P j 1 :=
  (g.mid i).meet_once (g.line j) (g.mNotF i j) hm hf (g.mHit i j ij) (g.toRows.pF j 1)

theorem mAway (i : J) : Disjoint (M i) (F i) := by
  rw [disjoint_left]
  intro p pm pf
  have hp : p ∈ single F i := single_mem.mpr ⟨pf,fun j pj => by
    by_contra ne
    have e := g.mSingle (Ne.symm ne) pm pj
    exact single_excl (g.toRows.pSingle j 1) ne (e ▸ pf)⟩
  obtain ⟨t,rfl⟩ := (g.priv _ _).mp hp
  by_cases e : t=1
  · exact g.ownOff i (e ▸ pm)
  have ni : i+2+t ≠ i := (by decide : ∀ i t : J, t ≠ 1 → i+2+t ≠ i) i t e
  exact g.mNotL i _ (g.toGrid.pair (g.mid i) (g.mOwn i) pm ((g.ends _ _).mpr ni)
    ((g.toRows.pEdge _ _ _).mpr ⟨e,rfl⟩) (g.toRows.oNe _ _ _))

theorem pMid (i t j : J) : P i t ∈ M j ↔ t=1 ∧ j≠i := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,ne⟩; exact g.mHit _ _ ne⟩
  have ne : j ≠ i := fun e =>
    disjoint_left.mp (g.mAway i) (e ▸ h) (g.toRows.pF i t)
  exact ⟨g.pinj i (g.mSingle ne h (g.toRows.pF i _)),ne⟩

theorem cutOff (c : Cut Y F A) (i : J) : A ≠ L i ∧ A ≠ M i := by
  obtain ⟨p,pf,pa⟩ := c.meet i
  exact ⟨fun e => disjoint_left.mp (g.toGrid.away i) (e ▸ pa) pf,
    fun e => disjoint_left.mp (g.mAway i) (e ▸ pa) pf⟩

theorem candidate (c : Cut Y F A) (oa : O j ∈ A) (pa : P i t ∈ A) : t=1+j-i := by
  by_cases e : t=1
  · subst t
    have eq : j=i := by
      by_contra ne
      exact g.toRows.oNe j i 1 (c.line.meet_once (g.mid j) (g.cutOff c j).2 oa
        (g.mOwn j) pa (g.mHit _ _ ne))
    rw [eq,add_sub_cancel_right]
  have eq : i+2+t=j := by
    by_contra ne
    exact (g.cutOff c _).1 (g.toGrid.pair c.line oa pa ((g.ends _ _).mpr ne)
      ((g.toRows.pEdge _ _ _).mpr ⟨e,rfl⟩) (g.toRows.oNe _ _ _))
  exact (by decide : ∀ i j t : J, i+2+t=j → t=1+j-i) _ _ _ eq

theorem mid_forbid (c : Cut Y F A) (ij : i ≠ j) (pi : P i 1 ∈ A) (pj : P j 1 ∈ A) :
    False := by
  obtain ⟨k,ki,kj⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) i j
  exact g.toRows.pNe ij 1 1 (c.line.meet_once (g.mid k) (g.cutOff c _).2
    pi (g.mHit _ _ ki) pj (g.mHit _ _ kj))

theorem edge_forbid (c : Cut Y F A) (ij : i ≠ j) (pi : P i s ∈ A) (pj : P j t ∈ A)
    (hi : P i s ∈ L k) (hj : P j t ∈ L k) : False :=
  (g.cutOff c _).1 (g.toGrid.pair c.line pi pj hi hj (g.toRows.pNe ij _ _))

end Net
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section

variable {Y A : PlaneSet} {x y z : Point} {U V W : Equation}

theorem ev_eq (u : Equation) (p : Point) : valAt p (form u)=ev u p := by
  simp [ev,valAt,form]

theorem at_zero {u : PlaneSet → Equation} (h : Eqs Y u) (a : IsLine Y A) (p : x ∈ A) :
    ev (u A) x = 0 := by
  rw [← ev_eq]
  exact (h.mem a (a.sub p)).mpr p

theorem at_nz {u : PlaneSet → Equation} (h : Eqs Y u) (a : IsLine Y A)
    (p : x ∈ Y) (q : x ∉ A) : ev (u A) x ≠ 0 := by
  rw [← ev_eq]
  exact fun e => q ((h.mem a p).mp e)

theorem fr_independent (p q r : Point)
    (px : ev U p ≠ 0) (py : ev V p = 0) (pz : ev W p = 0)
    (qx : ev U q = 0) (qy : ev V q ≠ 0) (qz : ev W q = 0)
    (rx : ev U r = 0) (ry : ev V r = 0) (rz : ev W r ≠ 0) :
    det3 U V W ≠ 0 := by
  intro eq
  obtain ⟨a,b,c,ne,zero⟩ := det_dep eq
  rcases ne with m|m|m
  · simpa only [py,pz,mul_zero,add_zero,mul_eq_zero,not_or.mpr ⟨m,px⟩] using zero p
  · simpa only [qx,qz,mul_zero,add_zero,zero_add,mul_eq_zero,not_or.mpr ⟨m,qy⟩] using zero q
  simpa only [rx,ry,mul_zero,zero_add,mul_eq_zero,not_or.mpr ⟨m,rz⟩] using zero r

theorem fr_comb (U V W T : Equation) (p : Point) :
    det3 U V W * ev T p = det3 T V W * ev U p + det3 U T W * ev V p + det3 U V T * ev W p := by
  unfold det3 ev
  ring

theorem fr_expand (ind : det3 U V W ≠ 0) (T : Equation) :
    ∃ a b c : ℝ, ∀ p : Point, ev T p = a*ev U p+b*ev V p+c*ev W p := by
  refine ⟨det3 T V W / det3 U V W,det3 U T W / det3 U V W,
    det3 U V T / det3 U V W,fun p => ?_⟩
  field_simp
  linear_combination fr_comb U V W T p

theorem collinear_ev (line : IsLine Y A) (px : x ∈ A) (py : y ∈ A) (pz : z ∈ A)
    (U V W : Equation) :
    ev U x * (ev V y * ev W z - ev V z * ev W y) -
    ev V x * (ev U y * ev W z - ev U z * ev W y) +
    ev W x * (ev U y * ev V z - ev U z * ev V y) = 0 := by
  obtain ⟨a,ha,rfl⟩ := line
  obtain ⟨s,S⟩ := slide ha (a:=x) (b:=y) (mem_filter.mp px).2 (mem_filter.mp py).2
  obtain ⟨t,T⟩ := slide ha (a:=x) (b:=z) (mem_filter.mp px).2 (mem_filter.mp pz).2
  rw [S,S,S,T,T,T]
  ring

def ratio (U W : Equation) (p : Point) := ev U p / ev W p

theorem collinear_ratios (line : IsLine Y A) (px : x ∈ A) (py : y ∈ A) (pz : z ∈ A)
    (U V : Equation) (hx : ev W x ≠ 0) (hy : ev W y ≠ 0) (hz : ev W z ≠ 0) :
    ratio U W x * (ratio V W y - ratio V W z) -
    ratio V W x * (ratio U W y - ratio U W z) +
    ratio U W y * ratio V W z - ratio U W z * ratio V W y = 0 := by
  unfold ratio
  field_simp
  linear_combination collinear_ev line px py pz U V W

theorem ratio_transfer (ind : det3 U V W ≠ 0) (T : Equation)
    (xp : ev W x ≠ 0) (yp : ev W y ≠ 0)
    (u : ratio U W x = ratio U W y) (v : ratio V W x = ratio V W y)
    (tx : ev T x = 0) : ev T y = 0 := by
  obtain ⟨a,b,c,f⟩ := fr_expand ind T
  rw [f] at tx ⊢
  have d (p) (n : ev W p ≠ 0) : a*ev U p+b*ev V p+c*ev W p =
      (a*ratio U W p + b*ratio V W p + c)*ev W p := by
    unfold ratio
    field_simp
  rw [d _ xp,u,v] at tx
  rw [d _ yp,(mul_eq_zero.mp tx).resolve_right xp,zero_mul]

/-- The Pappus configuration in the chart with the third inner edge at infinity. -/
theorem pp_chart {a b c d u v x y : ℝ}
    (C : c ≠ 0) (V : v ≠ 0)
    (h : a*b-c*d=0) (q : u*b+v*a-u*v=0)
    (r : (a-u)*y-c*(x-u)=0) (s : d*(y-v)-(b-v)*x=0) : d=a := by
  have e : c*v*(d-a)=0 := by
    linear_combination (b-v)*r - c*s - y*h + (y-c)*q
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero C V))


theorem aligned_ratio {p : Point} (line : IsLine Y A) (pp : p ∈ A)
    (px : x ∈ A) (py : y ∈ A) (up : ev U p=0) (vp : ev V p ≠ 0) (wp : ev W p=0)
    (hx : ev W x ≠ 0) (hy : ev W y ≠ 0) : ratio U W x = ratio U W y := by
  have h := collinear_ev line pp px py U V W
  rw [up,wp,zero_mul,zero_mul,zero_sub,add_zero,neg_eq_zero] at h
  unfold ratio
  rw [div_eq_div_iff hx hy]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left vp)

variable {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J}

namespace Net
variable (g : Net Y F O L M P)
include g

/-- Pappus excludes the level-three join of two endpoints from the full lines.
The two rows are O_k, P_i,s, O_i and S_k, O_j, S_i, with S_h=P_h,1. -/
theorem pappus (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (line : IsLine Y A) (pi : P i s ∈ A) (pj : P j t ∈ A)
    (li : P i s ∈ L j) (lj : P j t ∈ L i) (pk : P k 1 ∈ A) : False := by
  obtain ⟨v,vi,vj⟩ := g.toTri.meet ij
  have vk : v ∉ L k := by
    obtain ⟨p,hp,pl⟩ := g.touch _ _ ki
    intro h
    have eq := (g.line i).meet_once (g.edge k) (g.toInnerTri.notSide k i).symm
      vi h (single_mem.mp hp).1 pl
    exact single_excl hp ij (eq ▸ vj)
  obtain ⟨u,h⟩ := eqs_exist Y
  let U := u (L i)
  let V := u (L j)
  let W := u (L k)
  have z {a b : J} (n : a ≠ b) : ev (u (L a)) (O b)=0 :=
    at_zero h (g.edge a) ((g.ends _ _).mpr n)
  have n (a : J) : ev (u (L a)) (O a) ≠ 0 :=
    at_nz h (g.edge a) (g.toInnerTri.oY a) (g.toGrid.own a)
  have ind : det3 U V W ≠ 0 := fr_independent _ _ _ (n i) (z ij.symm) (z ki)
    (z ij) (n j) (z jk.symm) (z ki.symm) (z jk) (n k)
  have m (a b : J) : ev (u (L a)) (P b 1) ≠ 0 :=
    at_nz h (g.edge a) (g.toRows.pY b 1) (g.middle_off b a)
  have ni : ev W (P i s) ≠ 0 := at_nz h (g.edge k) (g.toRows.pY i s)
    (g.toGrid.both (g.toRows.pSingle i s) ij jk ki li)
  have nj : ev W (P j t) ≠ 0 := at_nz h (g.edge k) (g.toRows.pY j t)
    (g.toGrid.both (g.toRows.pSingle j t) ij.symm ki.symm jk.symm lj)
  have nv : ev W v ≠ 0 := at_nz h (g.edge k) ((g.line i).sub vi) vk
  let X := ratio U W
  let Y' := ratio V W
  have ax : X (P k 1) = X (P i 1) :=
    aligned_ratio (g.mid j) (g.mOwn j) (g.mHit _ _ jk) (g.mHit _ _ ij.symm)
      (z ij) (n j) (z jk.symm) (m k k) (m k i)
  have by' : Y' (P k 1) = Y' (P j 1) :=
    aligned_ratio (g.mid i) (g.mOwn i) (g.mHit _ _ ki.symm) (g.mHit _ _ ij)
      (z ij.symm) (n i) (z ki) (m k k) (m k j)
  have zpi : Y' (P i s)=0 := by unfold Y' ratio V; rw [at_zero h (g.edge j) li,zero_div]
  have zpj : X (P j t)=0 := by unfold X ratio U; rw [at_zero h (g.edge i) lj,zero_div]
  have x0 : X (O k)=0 := by unfold X ratio U; rw [z ki.symm,zero_div]
  have y0 : Y' (O k)=0 := by unfold Y' ratio V; rw [z jk,zero_div]
  have e : X (P j 1) = X (P i 1) := by
    apply pp_chart (a:=X (P i 1)) (b:=Y' (P j 1)) (c:=Y' (P i 1)) (u:=X (P i s))
      (v:=Y' (P j t)) (x:=X v) (y:=Y' v)
    · exact div_ne_zero (m j i) (m k i)
    · exact div_ne_zero (at_nz h (g.edge j) (g.toRows.pY j t)
        (g.miss j _ (g.toRows.pSingle j t))) nj
    · have r := collinear_ratios (g.mid k) (g.mOwn k) (g.mHit _ _ ki) (g.mHit _ _ jk.symm)
        U V (n k) (m k i) (m k j)
      change X (O k) * _ - Y' (O k) * _ + X (P i 1) * Y' (P j 1) - X (P j 1) * Y' (P i 1) = 0 at r
      rw [x0,y0] at r
      linear_combination r
    · have r := collinear_ratios line pi pj pk U V ni nj (m k k)
      change X (P i s) * (Y' (P j t) - Y' (P k 1)) - Y' (P i s) * _ +
        X (P j t) * Y' (P k 1) - X (P k 1) * Y' (P j t) = 0 at r
      rw [zpi,zpj,ax,by'] at r
      linear_combination -r
    · have r := collinear_ratios (g.line i) (g.toRows.pF i s) (g.toRows.pF i 1) vi
        U V ni (m k i) nv
      change X (P i s) * (Y' (P i 1)-Y' v) - Y' (P i s) * _ +
        X (P i 1) * Y' v - X v * Y' (P i 1) = 0 at r
      rw [zpi] at r
      linear_combination r
    have r := collinear_ratios (g.line j) (g.toRows.pF j t) (g.toRows.pF j 1) vj
      U V nj (m k j) nv
    change X (P j t) * _ - Y' (P j t) * (X (P j 1)-X v) +
      X (P j 1) * Y' v - X v * Y' (P j 1) = 0 at r
    rw [zpj] at r
    linear_combination r
  exact at_nz h (g.line j) (g.toRows.pY k 1) (single_excl (g.toRows.pSingle k 1) jk.symm)
    (ratio_transfer ind (u (F j)) (m k j) (m k k) (e.trans ax.symm) by'.symm
      (at_zero h (g.line j) (g.toRows.pF j 1)))

end Net

end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


def Consistent (p : J → J) := ∀ i j, i ≠ j → (p i).val+(p j).val ≠ 2

def Abundant (Y : PlaneSet) (F : J → PlaneSet) :=
  ∀ x ∈ Y, ∃ A B, Cut Y F A ∧ Cut Y F B ∧ x ∈ A ∧ x ∈ B ∧ A ≠ B

def Vertices (F : J → PlaneSet) (V : J → Point) := ∀ i j, V i ∈ F j ↔ i ≠ j


namespace Net
variable (g : Net Y F O L M P)
include g


theorem reverse_forbid (c : Cut Y F A) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (pi : P i s ∈ A) (pj : P j t ∈ A) (li : P i s ∈ L j) (lj : P j t ∈ L i)
    {r : J} (pk : P k r ∈ A) : False := by
  by_cases e : r=1
  · exact g.pappus ij jk ki c.line pi pj li lj (e ▸ pk)
  have lk := (g.toRows.pEdge k r (k+2+r)).mpr ⟨e,rfl⟩
  rcases all_three i j k ij jk ki (k+2+r) with d|d|d
  · exact g.edge_forbid c jk pj pk lj (d ▸ lk)
  · exact g.edge_forbid c ki pk pi (d ▸ lk) li
  rw [d] at lk
  exact g.miss k _ (g.toRows.pSingle k r) lk

theorem valid (c : Cut Y F A) {p : J → J} (pp : ∀ i, P i (p i) ∈ A) : Consistent p := by
  intro i j ij sum
  obtain ⟨k,ki,kj⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) i j
  have classify : ∀ i j s t : J, i ≠ j → s.val+t.val = 2 →
      (s=1 ∧ t=1) ∨ (s ≠ 1 ∧ t ≠ 1 ∧
        (i+2+s = j+2+t ∨ (j = i+2+s ∧ i = j+2+t))) := by decide
  rcases classify i j _ _ ij sum with ⟨ei,ej⟩|⟨ns,nt,eq|⟨a,b⟩⟩
  · exact g.mid_forbid c ij (ei ▸ pp i) (ej ▸ pp j)
  · exact g.edge_forbid c ij (pp i) (pp j) ((g.toRows.pEdge _ _ _).mpr ⟨ns,rfl⟩)
      ((g.toRows.pEdge _ _ _).mpr ⟨nt,eq⟩)
  exact g.reverse_forbid c ij kj.symm ki (pp i) (pp j) ((g.toRows.pEdge _ _ _).mpr ⟨ns,a⟩)
    ((g.toRows.pEdge _ _ _).mpr ⟨nt,b⟩) (pp k)

theorem no_inner (c : Cut Y F A) {p : J → J} (pp : ∀ i, P i (p i) ∈ A) (j : J) : O j ∉ A := by
  intro a
  have bad := g.valid c pp _ _ (cyclic j).2.1
  rw [g.candidate c a (pp (j+1)),g.candidate c a (pp (j+2))] at bad
  exact bad ((by decide : ∀ j : J, (1+j-(j+1)).val+(1+j-(j+2)).val=2) j)

theorem only_private (c : Cut Y F A) {p : J → J} (pp : ∀ i, P i (p i) ∈ A)
    {x : Point} (xa : x ∈ A) : ∃ i, x = P i (p i) := by
  by_cases h : ∃ i, x ∈ F i
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,c.line.meet_once (g.line i) (c.diff i) xa hi (pp i) (g.toRows.pF i _)⟩
  obtain ⟨j,rfl⟩ := (g.innerEq x).mp (inner_mem.mpr ⟨c.line.sub xa,not_exists.mp h⟩)
  exact (g.no_inner c pp j xa).elim

variable {V : J → Point}

theorem dichotomy (v : Vertices F V) (c : Cut Y F A) :
    (∃ p : J → J, ∀ i, P i (p i) ∈ A) ∨ ∃ i, V i ∈ A := by
  by_cases h : ∃ i, V i ∈ A
  · exact .inr h
  left
  have hit (i : J) : ∃ t, P i t ∈ A := by
    obtain ⟨x,xf,xa⟩ := c.meet i
    have one : x ∈ single F i := single_mem.mpr ⟨xf,fun j xj => by
      by_contra ne
      obtain ⟨k,ki,kj⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
        (by decide : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) i j
      have eq := g.toTri.once (Ne.symm ne) xf xj ((v k i).mpr ki) ((v k j).mpr kj)
      exact h ⟨k,eq ▸ xa⟩⟩
    obtain ⟨t,rfl⟩ := (g.priv _ _).mp one
    exact ⟨t,xa⟩
  exact Classical.axiomOfChoice hit

theorem opposite (v : Vertices F V) (c : Cut Y F A) (va : V i ∈ A) :
    ∃ t, P i t ∈ A := by
  obtain ⟨x,xi,xa⟩ := c.meet i
  have one : x ∈ single F i := single_mem.mpr ⟨xi,fun j xj => by
    by_contra ne
    have e := c.line.meet_once (g.line j) (c.diff j) xa xj va ((v i j).mpr (Ne.symm ne))
    exact (v i i).mp (e ▸ xi) rfl⟩
  obtain ⟨t,rfl⟩ := (g.priv _ _).mp one
  exact ⟨t,xa⟩

theorem specific (v : Vertices F V) (c : Cut Y F A) (pa : P i t ∈ A)
    (va : V j ∈ A) : i=j := by
  by_contra ne
  have e := c.line.meet_once (g.line i) (c.diff i) pa (g.toRows.pF i t) va ((v j i).mpr (Ne.symm ne))
  obtain ⟨k,ki,kj⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) i j
  exact single_excl (g.toRows.pSingle i t) ki.symm (e.symm ▸ (v j k).mpr kj.symm)

theorem contact (v : Vertices F V) (h : Abundant Y F) (i t : J) :
    ∃ A, Cut Y F A ∧ ∃ p : J → J, (∀ j, P j (p j) ∈ A) ∧ p i=t := by
  obtain ⟨A,B,ca,cb,pa,pb,ne⟩ := h _ (g.toRows.pY i t)
  rcases g.dichotomy v ca with ⟨p,pp⟩|⟨j,vj⟩
  · exact ⟨A,ca,p,pp,g.pinj i (ca.line.meet_once (g.line i) (ca.diff i)
      (pp i) (g.toRows.pF i _) pa (g.toRows.pF i t))⟩
  rcases g.dichotomy v cb with ⟨p,pp⟩|⟨k,vk⟩
  · exact ⟨B,cb,p,pp,g.pinj i (cb.line.meet_once (g.line i) (cb.diff i)
      (pp i) (g.toRows.pF i _) pb (g.toRows.pF i t))⟩
  obtain rfl := g.specific v ca pa vj
  obtain rfl := g.specific v cb pb vk
  have e := ca.line.meet_once cb.line ne pa pb vj vk
  exact ((v _ _).mp (e ▸ g.toRows.pF _ t) rfl).elim

theorem projections (v : Vertices F V) (h : Abundant Y F) (j : J) :
    ∃ i k : J, i ≠ k ∧
      (∃ A, Cut Y F A ∧ O j ∈ A ∧ V i ∈ A ∧ P i (1+j-i) ∈ A) ∧
      (∃ B, Cut Y F B ∧ O j ∈ B ∧ V k ∈ B ∧ P k (1+j-k) ∈ B) := by
  obtain ⟨A,B,ca,cb,oa,ob,ne⟩ := h _ (g.toInnerTri.oY j)
  rcases g.dichotomy v ca with ⟨p,pp⟩|⟨i,vi⟩
  · exact (g.no_inner ca pp j oa).elim
  rcases g.dichotomy v cb with ⟨p,pp⟩|⟨k,vk⟩
  · exact (g.no_inner cb pp j ob).elim
  obtain ⟨s,pa⟩ := g.opposite v ca vi
  obtain ⟨t,pb⟩ := g.opposite v cb vk
  refine ⟨i,k,?_,⟨A,ca,oa,vi,g.candidate ca oa pa ▸ pa⟩,⟨B,cb,ob,vk,g.candidate cb ob pb ▸ pb⟩⟩
  intro e
  have eq := ca.line.meet_once cb.line ne oa ob vi (e.symm ▸ vk)
  exact g.toInnerTri.dis j _ (eq.symm ▸ (v _ _).mpr (cyclic i).1)

end Net
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


def Coords (Y : PlaneSet) (F : J → PlaneSet) (u : J → Equation) :=
  ∀ i, ∀ x ∈ Y, ev (u i) x = 0 ↔ x ∈ F i

def param (u : J → Equation) (P : J → J → Point) (i t : J) :=
  ratio (u (i+2)) (u (i+1)) (P i t)

def scaleForm (a : ℝ) (u : Equation) : Equation := (a*u.1,a*u.2.1,a*u.2.2)

theorem scale_ev (a : ℝ) (u : Equation) (x : Point) : ev (scaleForm a u) x = a*ev u x := by
  simp only [ev,scaleForm]
  ring

theorem same_ratios {U V W : Equation} (det : det3 U V W ≠ 0) (hx : ev W x ≠ 0)
    (hy : ev W y ≠ 0) (a : ratio U W x = ratio U W y) (b : ratio V W x = ratio V W y) :
    x=y := by
  have ex := ratio_transfer det (1,0,-x.1) hx hy a b (by simp [ev])
  have ey := ratio_transfer det (0,1,-x.2) hx hy a b (by simp [ev])
  simp [ev] at ex ey
  exact Prod.ext (by linarith) (by linarith)


namespace Net
variable (g : Net Y F O L M P)
include g


variable {u : J → Equation} {V : J → Point}

theorem cP (h : Coords Y F u) (i t : J) : ev (u i) (P i t) = 0 :=
  (h _ _ (g.toRows.pY i t)).mpr (g.toRows.pF i t)

theorem cN (h : Coords Y F u) (ij : i ≠ j) (t : J) : ev (u j) (P i t) ≠ 0 :=
  fun e => single_excl (g.toRows.pSingle i t) ij ((h _ _ (g.toRows.pY i t)).mp e)

theorem cO (h : Coords Y F u) (i j : J) : ev (u i) (O j) ≠ 0 :=
  fun e => g.toInnerTri.dis _ _ ((h _ _ (g.toInnerTri.oY j)).mp e)

theorem cV (h : Coords Y F u) (v : Vertices F V) (i j : J) :
    ev (u i) (V j) = 0 ↔ j ≠ i :=
  (h _ _ ((g.line (j+1)).sub ((v _ _).mpr (cyclic j).1))).trans (v _ _)

theorem normalized : ∃ u, Coords Y F u ∧ param u P 0 0=1 ∧ param u P 1 0=1 := by
  obtain ⟨T,hT⟩ := eqs_exist Y
  let U := T ∘ F
  have h : Coords Y F U := fun i p hp => by
    rw [← ev_eq]
    exact hT.mem (g.line i) hp
  let q := ratio (U 2) (U 0) (P 1 0)
  let p := ratio (U 2) (U 1) (P 0 0)
  let d : J → ℝ := ![q,p,1]
  have q0 := g.cN h (by decide : (1:J)≠0) 0
  have q2 := g.cN h (by decide : (1:J)≠2) 0
  have p1 := g.cN h (by decide : (0:J)≠1) 0
  have p2 := g.cN h (by decide : (0:J)≠2) 0
  have nd (i : J) : d i ≠ 0 := by
    fin_cases i
    · exact div_ne_zero q2 q0
    · exact div_ne_zero p2 p1
    exact one_ne_zero
  refine ⟨fun i => scaleForm (d i) (U i),?_,?_,?_⟩
  · intro i x hx
    rw [scale_ev,mul_eq_zero,or_iff_right (nd i),h _ _ hx]
  · change ratio (scaleForm 1 (U 2)) (scaleForm p (U 1)) (P 0 0) = 1
    unfold p ratio
    rw [scale_ev,scale_ev,one_mul,div_mul_cancel₀ _ p1,div_self p2]
  change ratio (scaleForm q (U 0)) (scaleForm 1 (U 2)) (P 1 0) = 1
  unfold q ratio
  rw [scale_ev,scale_ev,one_mul,div_mul_cancel₀ _ q0,div_self q2]

theorem param_ne (h : Coords Y F u) (i t : J) : param u P i t ≠ 0 :=
  div_ne_zero (g.cN h (cyclic i).2.2.symm t) (g.cN h (cyclic i).1 t)

theorem param_inj (h : Coords Y F u) (v : Vertices F V) (i : J) :
    Function.Injective (param u P i) := by
  have vn (j : J) : ev (u j) (V j) ≠ 0 := fun e => (g.cV h v _ _).mp e rfl
  obtain ⟨ij,jk,ki⟩ := cyclic i
  have ind := fr_independent _ _ _ (vn (i+2)) ((g.cV h v _ _).mpr ki)
    ((g.cV h v _ _).mpr jk.symm) ((g.cV h v _ _).mpr ki.symm) (vn i)
    ((g.cV h v _ _).mpr ij) ((g.cV h v _ _).mpr jk) ((g.cV h v _ _).mpr ij.symm) (vn (i+1))
  intro s t eq
  exact g.pinj i (same_ratios ind (g.cN h ij s) (g.cN h ij t) eq (by simp [ratio,g.cP h]))

theorem value (h : Coords Y F u) (i t : J) :
    ev (u (i+2)) (P i t) = param u P i t * ev (u (i+1)) (P i t) :=
  (div_mul_cancel₀ _ (g.cN h (cyclic i).1 t)).symm

theorem factor (h : Coords Y F u) (c : Cut Y F A)
    {p : J → J} (pp : ∀ i, P i (p i) ∈ A) :
    param u P 0 (p 0) * param u P 1 (p 1) * param u P 2 (p 2) = -1 := by
  have e := collinear_ev c.line (pp 0) (pp 1) (pp 2) (u 0) (u 1) (u 2)
  have a : ev (u 2) (P 0 (p 0)) = _ := g.value h 0 (p 0)
  have b : ev (u 0) (P 1 (p 1)) = _ := g.value h 1 (p 1)
  have d : ev (u 1) (P 2 (p 2)) = _ := g.value h 2 (p 2)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (g.cN h (cyclic 0).1 (p 0))
    (g.cN h (cyclic 1).1 (p 1))) (g.cN h (cyclic 2).1 (p 2)))
  change ev (u 1) (P 0 (p 0)) * ev (u 2) (P 1 (p 1)) * ev (u 0) (P 2 (p 2)) * _ =
    ev (u 1) (P 0 (p 0)) * ev (u 2) (P 1 (p 1)) * ev (u 0) (P 2 (p 2)) * _
  change ev (u 2) (P 0 (p 0)) = param u P 0 _ * ev (u 1) (P 0 _) at a
  change ev (u 0) (P 1 (p 1)) = param u P 1 _ * ev (u 2) (P 1 _) at b
  change ev (u 1) (P 2 (p 2)) = param u P 2 _ * ev (u 0) (P 2 _) at d
  rw [g.cP h 0,g.cP h 1,g.cP h 2,a,b,d] at e
  linear_combination e


set_option synthInstance.maxSize 512 in
theorem contacts (h : Coords Y F u) (v : Vertices F V) (en : Abundant Y F)
    (p0 : param u P 0 0=1) (q0 : param u P 1 0=1) :
    Contacts (param u P 2 0) (param u P 0 2) (param u P 1 2) (param u P 2 2)
      (param u P 0 1) (param u P 1 1) (param u P 2 1) := by
  have take (i t : J) : ∃ p : J → J, Consistent p ∧ p i=t ∧
      param u P 0 (p 0) * param u P 1 (p 1) * param u P 2 (p 2) = -1 := by
    obtain ⟨A,c,p,pp,e⟩ := g.contact v en i t
    exact ⟨p,g.valid c pp,e,g.factor h c pp⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,ok,e,a⟩ := take 0 0
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        x=0 → (x=0 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=1 ∧ z=0) ∨ (x=0 ∧ y=0 ∧ z=1) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    all_goals try rw [p0] at a
    all_goals try rw [q0] at a
    · left;linear_combination a
    · right;left;linear_combination a
    · right;right;linear_combination a
  · obtain ⟨p,ok,e,a⟩ := take 1 0
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        y=0 → (x=0 ∧ y=0 ∧ z=0) ∨ (x=1 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=0 ∧ z=1) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    all_goals try rw [p0] at a
    all_goals try rw [q0] at a
    · left;linear_combination a
    · right;left;linear_combination a
    · right;right;linear_combination a
  · obtain ⟨p,ok,e,a⟩ := take 2 0
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        z=0 → (x=0 ∧ y=0 ∧ z=0) ∨ (x=1 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=1 ∧ z=0) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    all_goals try rw [p0] at a
    all_goals try rw [q0] at a
    · left;linear_combination a
    · right;left;linear_combination a
    · right;right;linear_combination a
  · obtain ⟨p,ok,e,a⟩ := take 0 1
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        x=1 → (x=1 ∧ y=0 ∧ z=0) ∨ (x=1 ∧ y=2 ∧ z=2) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    all_goals try rw [q0] at a
    · left;linear_combination a
    · right;linear_combination a
  · obtain ⟨p,ok,e,a⟩ := take 1 1
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        y=1 → (x=0 ∧ y=1 ∧ z=0) ∨ (x=2 ∧ y=1 ∧ z=2) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    all_goals try rw [p0] at a
    · left;linear_combination a
    · right;linear_combination a
  · obtain ⟨p,ok,e,a⟩ := take 2 1
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        z=1 → (x=0 ∧ y=0 ∧ z=1) ∨ (x=2 ∧ y=2 ∧ z=1) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    all_goals try rw [p0] at a
    all_goals try rw [q0] at a
    · left;linear_combination a
    · right;linear_combination a
  · obtain ⟨p,ok,e,a⟩ := take 0 2
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        x=2 → (x=2 ∧ y=2 ∧ z=2) ∨ (x=2 ∧ y=1 ∧ z=2) ∨ (x=2 ∧ y=2 ∧ z=1) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    · left;linear_combination a
    · right;left;linear_combination a
    · right;right;linear_combination a
  · obtain ⟨p,ok,e,a⟩ := take 1 2
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        y=2 → (x=2 ∧ y=2 ∧ z=2) ∨ (x=1 ∧ y=2 ∧ z=2) ∨ (x=2 ∧ y=2 ∧ z=1) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    · left;linear_combination a
    · right;left;linear_combination a
    · right;right;linear_combination a
  · obtain ⟨p,ok,e,a⟩ := take 2 2
    have cases : ∀ x y z : J, x.val+y.val ≠ 2 → y.val+z.val ≠ 2 → z.val+x.val ≠ 2 →
        z=2 → (x=2 ∧ y=2 ∧ z=2) ∨ (x=1 ∧ y=2 ∧ z=2) ∨ (x=2 ∧ y=1 ∧ z=2) := by decide
    rcases cases _ _ _ (ok 0 1 (by decide)) (ok 1 2 (by decide)) (ok 2 0 (by decide)) e with
      ⟨a0,a1,a2⟩|⟨a0,a1,a2⟩|⟨a0,a1,a2⟩
    all_goals rw [a0,a1,a2] at a
    · left;linear_combination a
    · right;left;linear_combination a
    · right;right;linear_combination a

end Net
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


def onRow (a : Equation) (x y z : ℝ) := a.1*x+a.2.1*y+a.2.2*z = 0

theorem rows_det {a b c : Equation} {x y z : ℝ} (hx : x ≠ 0)
    (sa : onRow a x y z) (sb : onRow b x y z) (sc : onRow c x y z) : det3 a b c = 0 := by
  apply mul_left_cancel₀ hx
  unfold det3
  unfold onRow at *
  linear_combination (b.2.1*c.2.2-b.2.2*c.2.1)*sa
    -(a.2.1*c.2.2-a.2.2*c.2.1)*sb+(a.2.1*b.2.2-a.2.2*b.2.1)*sc

theorem pair_of_zeros (f : J → ℝ) (h : ∃ i j, i ≠ j ∧ f i = 0 ∧ f j = 0) :
    Two (f 0) (f 1) (f 2) := by
  obtain ⟨i,j,ne,a,b⟩ := h
  unfold Two
  fin_cases i <;> fin_cases j
  all_goals first | exact (ne rfl).elim | exact .inl ⟨a,b⟩ | exact .inl ⟨b,a⟩ |
    exact .inr (.inl ⟨a,b⟩) | exact .inr (.inl ⟨b,a⟩) |
    exact .inr (.inr ⟨a,b⟩) | exact .inr (.inr ⟨b,a⟩)

def edgeForms (a b c d : ℝ) : J → Equation := ![(-d,1,d),(a*b,-b,1),(1,c,-c)]

def rays (r : J → J → ℝ) (j : J) : J → Equation :=
  ![(0,-r 0 (1+j-0),1), (1,0,-r 1 (1+j-1)),(-r 2 (1+j-2),1,0)]

def projected (r : J → J → ℝ) (j i : J) :=
  let E := edgeForms (r 2 0) (r 0 2) (r 1 2) (r 2 2)
  det3 (rays r j i) (E (j+1)) (E (j+2))

theorem project_explicit {r : J → J → ℝ} (ha : r 0 0=1) (hb : r 1 0=1)
    (h : ∀ j, Two (projected r j 0) (projected r j 1) (projected r j 2)) :
    Projections (r 2 0) (r 0 2) (r 1 2) (r 2 2) (r 0 1) (r 1 1) (r 2 1) := by
  refine ⟨(h 0).map ?_ ?_ ?_,(h 1).map ?_ ?_ ?_,(h 2).map ?_ ?_ ?_⟩
  · intro z
    change det3 (0,-r 0 1,1) (r 2 0*r 0 2,-r 0 2,1) (1,r 1 2,-r 1 2) = 0 at z
    unfold det3 at z
    linear_combination z
  · intro z
    change det3 (1,0,-r 1 0) (r 2 0*r 0 2,-r 0 2,1) (1,r 1 2,-r 1 2) = 0 at z
    rw [hb] at z
    unfold det3 at z
    linear_combination z
  · intro z
    change det3 (-r 2 2,1,0) (r 2 0*r 0 2,-r 0 2,1) (1,r 1 2,-r 1 2) = 0 at z
    unfold det3 at z
    linear_combination z
  · intro z
    change det3 (0,-r 0 2,1) (1,r 1 2,-r 1 2) (-r 2 2,1,r 2 2) = 0 at z
    unfold det3 at z
    linear_combination z
  · intro z
    change det3 (1,0,-r 1 1) (1,r 1 2,-r 1 2) (-r 2 2,1,r 2 2) = 0 at z
    unfold det3 at z
    linear_combination z
  · intro z
    change det3 (-r 2 0,1,0) (1,r 1 2,-r 1 2) (-r 2 2,1,r 2 2) = 0 at z
    unfold det3 at z
    linear_combination z
  · intro z
    change det3 (0,-r 0 0,1) (-r 2 2,1,r 2 2) (r 2 0*r 0 2,-r 0 2,1) = 0 at z
    rw [ha] at z
    unfold det3 at z
    linear_combination z
  · intro z
    change det3 (1,0,-r 1 2) (-r 2 2,1,r 2 2) (r 2 0*r 0 2,-r 0 2,1) = 0 at z
    unfold det3 at z
    linear_combination z
  · intro z
    change det3 (-r 2 1,1,0) (-r 2 2,1,r 2 2) (r 2 0*r 0 2,-r 0 2,1) = 0 at z
    unfold det3 at z
    linear_combination z

namespace Net
variable (g : Net Y F O L M P)
include g


variable {u : J → Equation} {V : J → Point}

theorem edge_row (h : Coords Y F u) (p0 : param u P 0 0=1) (q0 : param u P 1 0=1)
    (hx : x ∈ L i) :
    onRow (edgeForms (param u P 2 0) (param u P 0 2) (param u P 1 2) (param u P 2 2) i)
      (ev (u 0) x) (ev (u 1) x) (ev (u 2) x) := by
  fin_cases i
  · have r := collinear_ev (g.edge 0) (g.lo 1) (g.hi 2) hx (u 0) (u 1) (u 2)
    have a : ev (u 0) (P 1 0) = param u P 1 0 * ev (u 2) (P 1 0) :=
      g.value h 1 0
    have b : ev (u 1) (P 2 2) = param u P 2 2 * ev (u 0) (P 2 2) :=
      g.value h 2 2
    rw [g.cP h 1,g.cP h 2,a,b,q0] at r
    change onRow (-param u P 2 2,1,param u P 2 2) _ _ _
    unfold onRow
    apply mul_left_cancel₀ (mul_ne_zero (g.cN h (by decide : (1:J)≠2) 0) (g.cN h (by decide : (2:J)≠0) 2))
    linear_combination r
  · have r := collinear_ev (g.edge 1) (g.lo 2) (g.hi 0) hx (u 0) (u 1) (u 2)
    have a : ev (u 1) (P 2 0) = param u P 2 0 * ev (u 0) (P 2 0) :=
      g.value h 2 0
    have b : ev (u 2) (P 0 2) = param u P 0 2 * ev (u 1) (P 0 2) :=
      g.value h 0 2
    rw [g.cP h 2,g.cP h 0,a,b] at r
    change onRow (param u P 2 0*param u P 0 2,-param u P 0 2,1) _ _ _
    unfold onRow
    apply mul_left_cancel₀ (mul_ne_zero (g.cN h (by decide : (2:J)≠0) 0) (g.cN h (by decide : (0:J)≠1) 2))
    linear_combination r
  · have r := collinear_ev (g.edge 2) (g.lo 0) (g.hi 1) hx (u 0) (u 1) (u 2)
    have a : ev (u 2) (P 0 0) = param u P 0 0 * ev (u 1) (P 0 0) :=
      g.value h 0 0
    have b : ev (u 0) (P 1 2) = param u P 1 2 * ev (u 2) (P 1 2) :=
      g.value h 1 2
    rw [g.cP h 0,g.cP h 1,a,b,p0] at r
    change onRow (1,param u P 1 2,-param u P 1 2) _ _ _
    unfold onRow
    apply mul_left_cancel₀ (mul_ne_zero (g.cN h (by decide : (0:J)≠1) 0) (g.cN h (by decide : (1:J)≠2) 2))
    linear_combination r

theorem ray_row (h : Coords Y F u) (v : Vertices F V) (c : Cut Y F A)
    (oa : O j ∈ A) (va : V i ∈ A) (pa : P i (1+j-i) ∈ A) :
    onRow (rays (param u P) j i) (ev (u 0) (O j)) (ev (u 1) (O j)) (ev (u 2) (O j)) := by
  have nz (k : J) : ev (u k) (V k) ≠ 0 := fun e => (g.cV h v _ _).mp e rfl
  have r := collinear_ev c.line va pa oa (u 0) (u 1) (u 2)
  rcases (by decide : ∀ i : J, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · have a : ev (u 2) (P 0 (1+j-0)) = param u P 0 (1+j-0) * ev (u 1) (P 0 (1+j-0)) :=
      g.value h 0 (1+j-0)
    rw [(g.cV h v 1 0).mpr (by decide),(g.cV h v 2 0).mpr (by decide),g.cP h 0,a] at r
    change onRow (0,-param u P 0 (1+j-0),1) _ _ _
    unfold onRow
    apply mul_left_cancel₀ (mul_ne_zero (nz 0) (g.cN h (by decide : (0:J)≠1) (1+j-0)))
    linear_combination r
  · have a : ev (u 0) (P 1 (1+j-1)) = param u P 1 (1+j-1) * ev (u 2) (P 1 (1+j-1)) :=
      g.value h 1 (1+j-1)
    rw [(g.cV h v 2 1).mpr (by decide),(g.cV h v 0 1).mpr (by decide),g.cP h 1,a] at r
    change onRow (1,0,-param u P 1 (1+j-1)) _ _ _
    unfold onRow
    apply mul_left_cancel₀ (mul_ne_zero (nz 1) (g.cN h (by decide : (1:J)≠2) (1+j-1)))
    linear_combination r
  · have a : ev (u 1) (P 2 (1+j-2)) = param u P 2 (1+j-2) * ev (u 0) (P 2 (1+j-2)) :=
      g.value h 2 (1+j-2)
    rw [(g.cV h v 0 2).mpr (by decide),(g.cV h v 1 2).mpr (by decide),g.cP h 2,a] at r
    change onRow (-param u P 2 (1+j-2),1,0) _ _ _
    unfold onRow
    apply mul_left_cancel₀ (mul_ne_zero (nz 2) (g.cN h (by decide : (2:J)≠0) (1+j-2)))
    linear_combination r

theorem project_row (h : Coords Y F u) (v : Vertices F V)
    (p0 : param u P 0 0=1) (q0 : param u P 1 0=1) (j : J) {i : J}
    (a : ∃ A, Cut Y F A ∧ O j ∈ A ∧ V i ∈ A ∧ P i (1+j-i) ∈ A) :
    projected (param u P) j i=0 := by
  obtain ⟨A,c,oa,va,pa⟩ := a
  exact rows_det (g.cO h 0 j) (g.ray_row h v c oa va pa)
    (g.edge_row h p0 q0 ((g.ends _ _).mpr (cyclic j).1.symm))
    (g.edge_row h p0 q0 ((g.ends _ _).mpr (cyclic j).2.2))

theorem not_abundant (en : Abundant Y F) : False := by
  choose V vert using g.toTri.vertex
  obtain ⟨u,h,p0,q0⟩ := g.normalized
  have full := g.contacts h vert en p0 q0
  have hproj := project_explicit p0 q0 (by
    intro j
    obtain ⟨i,k,ne,a,b⟩ := g.projections vert en j
    exact pair_of_zeros _ ⟨i,k,ne,g.project_row h vert p0 q0 j a,g.project_row h vert p0 q0 j b⟩)
  have n (i : J) {s t : J} (ne : s ≠ t) := (g.param_inj h vert i).ne ne
  exact incompatible (g.param_ne h 2 0) (g.param_ne h 0 2) (g.param_ne h 1 2) (g.param_ne h 2 2)
    (by rw [← p0];exact n 0 (by decide)) (by rw [← q0];exact n 1 (by decide))
    (n 2 (by decide)) (by rw [← p0];exact n 0 (by decide))
    (by rw [← q0];exact n 1 (by decide)) (n 2 (by decide)) (n 0 (by decide))
    (n 1 (by decide)) (n 2 (by decide)) full hproj

end Net
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


open MvPolynomial

variable {u : PlaneSet → Equation} {p : J → J}

def auxProd (u : PlaneSet → Equation) (L M : J → PlaneSet) (i t : J) : Curve :=
  if t=1 then form (u (L (i+1))) * form (u (L (i+2)))
  else form (u (L (i+1-t))) * form (u (M (i+1-t)))

def fundProd (u : PlaneSet → Equation) (F L M : J → PlaneSet) (p : J → J) (i : J) : Curve :=
  form (u (F (i+1))) * form (u (F (i+2))) * auxProd u L M i (p i)

theorem pair_deg (a b : Equation) : (form a * form b).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (form_degree a) (form_degree b))

theorem aux_deg (u : PlaneSet → Equation) (L M : J → PlaneSet) (i t : J) :
    (auxProd u L M i t).totalDegree ≤ 2 := by
  unfold auxProd
  split <;> exact pair_deg _ _

theorem quartic_deg (u : PlaneSet → Equation) (F L M : J → PlaneSet) (p : J → J) (i : J) :
    (fundProd u F L M p i).totalDegree ≤ 4 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (pair_deg _ _) (aux_deg _ _ _ _ _))


namespace Net
variable (g : Net Y F O L M P)
include g


theorem inner_gc : IsGC 1 (inner Y F) := by
  refine ⟨g.toTri.card_inner,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := (g.innerEq x).mp hx
  obtain ⟨a,ha,e⟩ := g.edge i
  refine ⟨fun _ => a,fun _ => ha,?_⟩
  intro y hy
  obtain ⟨j,rfl⟩ := (g.innerEq y).mp hy
  have m := g.ends i j
  rw [e] at m
  change (∃ _ : Fin 1, through a (O j)) ↔ O j ≠ O i
  exact ⟨fun ⟨_,t⟩ => g.oi.ne (m.mp (mem_filter.mpr ⟨g.toInnerTri.oY j,t⟩)).symm,
    fun ne => ⟨0,(mem_filter.mp (m.mpr (fun ee => ne (congrArg O ee.symm)))).2⟩⟩

theorem aux_inner (h : Eqs Y u) (i t j : J) : valAt (O j) (auxProd u L M i t) = 0 := by
  unfold auxProd
  split
  · rw [map_mul,mul_eq_zero,h.mem (g.edge _) (g.toInnerTri.oY _),
      h.mem (g.edge _) (g.toInnerTri.oY _),g.ends,g.ends]
    exact or_iff_not_imp_left.mpr (fun e => by
      have a := not_not.mp e
      exact fun d => (cyclic i).2.1 (a.trans d.symm))
  rw [map_mul,mul_eq_zero,h.mem (g.edge _) (g.toInnerTri.oY _),
    h.mem (g.mid _) (g.toInnerTri.oY _),g.ends]
  by_cases e : i+1-t=j
  · rw [e]
    exact .inr (g.mOwn j)
  exact .inl e

theorem aux_private (h : Eqs Y u) (i t s : J) : valAt (P i s) (auxProd u L M i t) = 0 ↔ s≠t := by
  unfold auxProd
  split
  · rename_i e
    rw [map_mul,mul_eq_zero,h.mem (g.edge _) (g.toRows.pY _ _),
      h.mem (g.edge _) (g.toRows.pY _ _),g.toRows.pEdge,g.toRows.pEdge,e]
    exact (by decide : ∀ i s : J,
      (s≠1 ∧ i+1=i+2+s) ∨ (s≠1 ∧ i+2=i+2+s) ↔ s≠1) i s
  rename_i ne
  rw [map_mul,mul_eq_zero,h.mem (g.edge _) (g.toRows.pY _ _),
    h.mem (g.mid _) (g.toRows.pY _ _),g.toRows.pEdge,g.pMid]
  exact (by decide : ∀ i s t : J, t≠1 →
    ((s≠1 ∧ i+1-t=i+2+s) ∨ (s=1 ∧ i+1-t≠i) ↔ s≠t)) i s t ne

theorem aux_at_middle (h : Eqs Y u) (i t j : J) :
    valAt (P j 1) (auxProd u L M i t) ≠ 0 ↔ t=1 ∨ j=i+1-t := by
  unfold auxProd
  split
  · rename_i e
    simp only [ne_eq,map_mul,mul_eq_zero,h.mem (g.edge _) (g.toRows.pY _ _),
      g.middle_off,not_false_eq_true,e,false_or,true_or]
  rename_i ne
  simp only [ne_eq,map_mul,mul_eq_zero,h.mem (g.edge _) (g.toRows.pY _ _),
    h.mem (g.mid _) (g.toRows.pY _ _),g.middle_off,g.pMid]
  tauto

theorem fund_eval (h : Eqs Y u) (p : J → J) (i : J) (hx : x ∈ Y) :
    valAt x (fundProd u F L M p i) = 0 ↔ x ≠ P i (p i) := by
  unfold fundProd
  rw [map_mul,map_mul,mul_eq_zero,mul_eq_zero,h.mem (g.line _) hx,h.mem (g.line _) hx]
  constructor
  · rintro e rfl
    rcases e with (m|m)|m
    · exact single_excl (g.toRows.pSingle i _) (cyclic i).1 m
    · exact single_excl (g.toRows.pSingle i _) (cyclic i).2.2.symm m
    exact (g.aux_private h i _ _).mp m rfl
  intro ne
  by_cases cut : x ∈ F (i+1) ∨ x ∈ F (i+2)
  · exact .inl cut
  right
  have off (j : J) (m : x ∈ F j) : j=i := by
    rcases enumerate_three i j with e|e|e
    · exact e
    · exact (cut (.inl (e ▸ m))).elim
    exact (cut (.inr (e ▸ m))).elim
  by_cases xi : x ∈ F i
  · obtain ⟨s,rfl⟩ := (g.priv i x).mp (single_mem.mpr ⟨xi,off⟩)
    exact (g.aux_private h i _ _).mpr (fun e => ne (congrArg _ e))
  have hi := inner_mem.mpr (show x ∈ Y ∧ ∀ j, x ∉ F j from ⟨hx,fun j m => xi (off j m ▸ m)⟩)
  obtain ⟨j,rfl⟩ := (g.innerEq x).mp hi
  exact g.aux_inner h i _ j

/-- At most one row has a middle label. For each other row there is a middle sample
where the remaining endpoint products both vanish whenever they occur. -/
theorem aux_independent (h : Eqs Y u) (ok : Consistent p)
    {a : J → ℝ} (rel : ∀ j, ∑ i, a i * valAt (P j 1) (auxProd u L M i (p i)) = 0) :
    ∀ i, a i=0 := by
  have isolate (i j : J) (here : p i=1 ∨ j=i+1-p i)
      (away : ∀ k : J, k ≠ i → a k=0 ∨ ¬(p k=1 ∨ j=k+1-p k)) : a i=0 := by
    have z := rel j
    rw [sum_eq_single i] at z
    · exact (mul_eq_zero.mp z).resolve_right ((g.aux_at_middle h _ _ _).mpr here)
    · intro k _ ki
      rcases away k ki with e|e
      · rw [e,zero_mul]
      rw [not_not.mp (mt (g.aux_at_middle h k (p k) j).mp e),mul_zero]
    exact fun a => (a (mem_univ i)).elim
  have mid (i : J) (mi : p i=1) : a i=0 := by
    obtain ⟨ij,jk,ki⟩ := cyclic i
    obtain ⟨j,hj,hk⟩ : ∃ j, j ≠ i+1+1-p (i+1) ∧ j ≠ i+2+1-p (i+2) :=
      (by decide : ∀ a b : J, ∃ j, j ≠ a ∧ j ≠ b) _ _
    apply isolate i j (.inl mi)
    intro k kn
    right
    rintro (e|e)
    · exact ok k i kn (by rw [e,mi];decide)
    rcases enumerate_three i k with u|u|u
    · exact kn u
    · subst k;exact hj e
    subst k;exact hk e
  intro i
  by_cases im : p i=1
  · exact mid i im
  apply isolate i (i+1-p i) (.inr rfl)
  intro k ki
  by_cases km : p k=1
  · exact .inl (mid k km)
  right
  exact not_or.mpr ⟨km,(by decide : ∀ i k s t : J, k ≠ i → s ≠ 1 → t ≠ 1 →
    s.val+t.val ≠ 2 → i+1-s ≠ k+1-t) i k _ _ ki im km (ok i k ki.symm)⟩

end Net
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


open MvPolynomial

variable {u : PlaneSet → Equation} {p : J → J}

def combine (a : J → ℝ) (H : J → Curve) : Curve := ∑ i, C (a i) * H i

theorem combine_deg {n : ℕ} (a : J → ℝ) {H : J → Curve} (d : ∀ i, (H i).totalDegree ≤ n) :
    (combine a H).totalDegree ≤ n := by
  have e (i : J) : (C (a i) * H i).totalDegree ≤ n :=
    (totalDegree_mul _ _).trans (by simpa using d i)
  unfold combine
  rw [Fin.sum_univ_three]
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le (e 0) (e 1))) (e 2))

theorem eval_combine (a : J → ℝ) (H : J → Curve) (x : Point) :
    valAt x (combine a H) = ∑ i, a i * valAt x (H i) := by
  simp [combine,valAt]

theorem separate_cross {a b f g : J → ℝ}
    (af : ∑ i, a i*f i ≠ 0) (bf : ∑ i, b i*f i =0)
    (ag : ∑ i, a i*g i =0) (bg : ∑ i, b i*g i ≠ 0) :
    ∃ c : J → ℝ, (∃ i, c i ≠ 0) ∧
      ∀ w : J → ℝ, (∑ i, a i*w i) =0 → (∑ i, b i*w i) =0 →
        ∀ i j, c i*w j=c j*w i := by
  let c : J → ℝ := ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
  refine ⟨c,?_,?_⟩
  · by_contra! zero
    have e : (∑ i, a i*f i)*(∑ i, b i*g i) = (∑ i,b i*f i)*(∑ i,a i*g i) := by
      simp only [Fin.sum_univ_three]
      have h₀ : a 1*b 2-a 2*b 1=0 := zero 0
      have h₁ : a 2*b 0-a 0*b 2=0 := zero 1
      have h₂ : a 0*b 1-a 1*b 0=0 := zero 2
      linear_combination (f 1*g 2-f 2*g 1)*h₀+(f 2*g 0-f 0*g 2)*h₁+(f 0*g 1-f 1*g 0)*h₂
    exact mul_ne_zero af bg (by rw [e,bf,ag,zero_mul])
  intro w aw bw i j
  rw [Fin.sum_univ_three] at aw bw
  have a01 : c 0*w 1=c 1*w 0 := by
    change (a 1*b 2-a 2*b 1)*w 1=(a 2*b 0-a 0*b 2)*w 0
    linear_combination b 2*aw-a 2*bw
  have a12 : c 1*w 2=c 2*w 1 := by
    change (a 2*b 0-a 0*b 2)*w 2=(a 0*b 1-a 1*b 0)*w 1
    linear_combination b 0*aw-a 0*bw
  have a20 : c 2*w 0=c 0*w 2 := by
    change (a 0*b 1-a 1*b 0)*w 0=(a 1*b 2-a 2*b 1)*w 2
    linear_combination b 1*aw-a 1*bw
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact a01 | exact a12 | exact a20 |
    exact a01.symm | exact a12.symm | exact a20.symm

theorem rank_one {A B : Curve} {G : J → Curve} {R : PlaneSet}
    (a : J → ℝ) (aa : A = combine a G) (b : J → ℝ) (bb : B = combine b G)
    (ax : valAt x A ≠ 0) (bx : valAt x B = 0) (ay : valAt y A = 0) (by' : valAt y B ≠ 0)
    (zero : ∀ w ∈ R, valAt w A = 0 ∧ valAt w B = 0)
    (rows : ∀ i, ∃ w ∈ R, valAt w (G i) ≠ 0) :
    ∃ c : J → ℝ, (∀ i, c i ≠ 0) ∧ ∀ w ∈ R, ∃ d : ℝ, ∀ i, valAt w (G i) = c i*d := by
  subst A B
  simp only [eval_combine] at ax bx ay by' zero
  obtain ⟨c,⟨j,cj⟩,prop⟩ := separate_cross (a:=a) (b:=b)
    (f:=fun i => valAt x (G i)) (g:=fun i => valAt y (G i)) ax bx ay by'
  refine ⟨c,?_,?_⟩
  · intro i
    obtain ⟨w,hw,nz⟩ := rows i
    have e := prop (fun i => valAt w (G i)) (zero w hw).1 (zero w hw).2 j i
    exact fun ci => mul_ne_zero cj nz (by rw [e,ci,zero_mul])
  intro w hw
  refine ⟨valAt w (G j) / c j,fun i => ?_⟩
  rw [← mul_div_assoc,eq_div_iff cj,mul_comm]
  exact prop (fun i => valAt w (G i)) (zero w hw).1 (zero w hw).2 j i


namespace Net
variable (g : Net Y F O L M P)
include g


theorem quad_vanish {W : Equation} (hw : OMA.S_g_gasca_maeztu_7.proper W)
    (off : ∀ i, ev W (O i) ≠ 0) {R : PlaneSet} (size : 2 < R.card)
    (r : ∀ w ∈ R, ev W w=0)
    (Q : Curve) (dq : Q.totalDegree ≤ 2) (zero : ∀ w ∈ R, valAt w Q=0)
    (oz : ∀ i, valAt (O i) Q=0) : Q=0 := by
  obtain ⟨J,eq,dJ⟩ := peel_line (n:=1) hw (line_dvd_zeros hw dq size r zero) dq
  have e : J=0 := vanishing_zero g.inner_gc J dJ (by
    intro x hx
    obtain ⟨i,rfl⟩ := (g.innerEq x).mp hx
    have s := oz i
    rw [eq,map_mul,ev_eq] at s
    exact (mul_eq_zero.mp s).resolve_left (off i))
  rw [eq,e,mul_zero]

theorem quartic_interpolation (h : Eqs Y u) (p : J → J) (Q : Curve) (d : Q.totalDegree ≤ 4)
    (van : ∀ x ∈ Y, (∀ i, x ≠ P i (p i)) → valAt x Q = 0) :
    ∃ a, Q = combine a (fundProd u F L M p) := by
  let G := fundProd u F L M p
  let a (i : J) := valAt (P i (p i)) Q / valAt (P i (p i)) (G i)
  refine ⟨a,sub_eq_zero.mp (vanishing_zero g.gc _ ?_ ?_)⟩
  · exact (totalDegree_sub _ _).trans (max_le d (combine_deg a (quartic_deg _ _ _ _ _)))
  intro x hx
  rw [map_sub,eval_combine,sub_eq_zero]
  by_cases hit : ∃ i, x = P i (p i)
  · obtain ⟨i,rfl⟩ := hit
    rw [sum_eq_single i]
    · exact (div_mul_cancel₀ _ (show valAt (P i (p i)) (G i) ≠ 0 from
        fun z => (g.fund_eval h p i hx).mp z rfl)).symm
    · intro j _ ji
      rw [(g.fund_eval h p j hx).mpr (g.toRows.pNe ji.symm _ _),mul_zero]
    exact fun a => (a (mem_univ i)).elim
  rw [van x hx (not_exists.mp hit)]
  exact (sum_eq_zero fun i _ => by
    rw [(g.fund_eval h p i hx).mpr (not_exists.mp hit i),mul_zero]).symm

end Net
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


open MvPolynomial

variable {u : PlaneSet → Equation} {p : J → J}

theorem rotate_product (f : J → ℝ) (i : J) :
    f 0 * f 1 * f 2 = f (i+1) * f (i+2) * f i := by
  rcases (by decide : ∀ i : J, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · change _ = f 1 * f 2 * f 0
    ring
  · change _ = f 2 * f 0 * f 1
    ring
  rfl


namespace Net
variable (g : Net Y F O L M P)
include g


theorem side_comb (h : Eqs Y u) (W : Equation) :
    ∃ d : J → ℝ, ∀ w, ev W w = ∑ i, d i * ev (u (F i)) w := by
  choose V v using g.toTri.vertex
  have z {i j : J} (ne : i≠j) : ev (u (F j)) (V i)=0 :=
    at_zero h (g.line _) ((v _ _).mpr ne)
  have n (i : J) : ev (u (F i)) (V i) ≠ 0 := at_nz h (g.line i)
    ((g.line (i+1)).sub ((v _ _).mpr (cyclic i).1)) (fun m => (v _ _).mp m rfl)
  have ind := fr_independent _ _ _ (n 0) (z (by decide : (0:J)≠1)) (z (by decide : (0:J)≠2))
    (z (by decide : (1:J)≠0)) (n 1) (z (by decide : (1:J)≠2))
    (z (by decide : (2:J)≠0)) (z (by decide : (2:J)≠1)) (n 2)
  obtain ⟨a,b,c,e⟩ := fr_expand ind W
  exact ⟨![a,b,c],fun w => by rw [Fin.sum_univ_three];exact e w⟩

theorem quartic_rows (h : Eqs Y u) (p : J → J)
    {W : Equation} (hw : OMA.S_g_gasca_maeztu_7.proper W) (off : ∀ i, ev W (O i) ≠ 0)
    {R : PlaneSet} (size : 2 < R.card) (r : ∀ w ∈ R, ev W w=0)
    (un : ∀ w ∈ R, ∀ i, ev (u (F i)) w ≠ 0) (i : J) :
    ∃ w ∈ R, valAt w (fundProd u F L M p i) ≠ 0 := by
  by_contra! z
  have e := g.quad_vanish hw off size r _ (aux_deg u L M i (p i)) (by
    intro w hw
    have a := z w hw
    unfold fundProd at a
    rw [map_mul,map_mul,ev_eq,ev_eq] at a
    exact (mul_eq_zero.mp a).resolve_left (mul_ne_zero (un w hw _) (un w hw _)))
    (g.aux_inner h _ _)
  have nz := (g.aux_at_middle h i (p i) (i+1-p i)).mpr (.inr rfl)
  exact nz (by rw [e,map_zero])

theorem rank_impossible (h : Eqs Y u) (ok : Consistent p)
    {W : Equation} (hw : OMA.S_g_gasca_maeztu_7.proper W) (off : ∀ i, ev W (O i) ≠ 0)
    {R : PlaneSet} (size : 2 < R.card) (r : ∀ w ∈ R, ev W w=0)
    (un : ∀ w ∈ R, ∀ i, ev (u (F i)) w ≠ 0)
    {c : J → ℝ} (nc : ∀ i, c i ≠ 0)
    (rank : ∀ w ∈ R, ∃ t, ∀ i, valAt w (fundProd u F L M p i) = c i*t) : False := by
  obtain ⟨d,dform⟩ := g.side_comb h W
  let a (i : J) := d i / c i
  let H (i : J) := auxProd u L M i (p i)
  have zero (w) (wr : w ∈ R) : valAt w (combine a H)=0 := by
    obtain ⟨t,ht⟩ := rank w wr
    let f (i : J) := ev (u (F i)) w
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (un w wr 0) (un w wr 1)) (un w wr 2))
    rw [eval_combine,sum_mul,zero_mul]
    calc
      _ = ∑ i, d i * ev (u (F i)) w * t := by
        apply sum_congr rfl
        intro i _
        rw [rotate_product f i]
        have e := ht i
        unfold fundProd at e
        rw [map_mul,map_mul,ev_eq,ev_eq] at e
        change d i / c i * valAt w (auxProd u L M i (p i)) *
          (ev (u (F (i+1))) w * ev (u (F (i+2))) w * ev (u (F i)) w) = _
        have nz := nc i
        field_simp
        linear_combination d i * ev (u (F i)) w * e
      _ = 0 := by rw [← sum_mul,← dform,r w wr,zero_mul]
  have van := g.quad_vanish hw off size r (combine a H)
    (combine_deg a (fun i => aux_deg u L M i (p i))) zero (by
      intro j
      rw [eval_combine]
      exact sum_eq_zero (fun i _ => by unfold H;rw [g.aux_inner h,mul_zero]))
  have az := g.aux_independent h ok (a:=a) (fun j => by
    change (∑ i, a i * valAt (P j 1) (H i)) = 0
    rw [← eval_combine,van,map_zero])
  apply off 0
  rw [dform]
  exact sum_eq_zero fun i _ => by
    have e : d i = 0 := (div_eq_zero_iff.mp (az i)).resolve_right (nc i)
    rw [e,zero_mul]

theorem quartic_obstruction (h : Eqs Y u) (ok : Consistent p)
    {W : Equation} (hw : OMA.S_g_gasca_maeztu_7.proper W) (off : ∀ i, ev W (O i) ≠ 0)
    {R : PlaneSet} (size : 2 < R.card) (r : ∀ w ∈ R, ev W w=0)
    (un : ∀ w ∈ R, ∀ i, ev (u (F i)) w ≠ 0)
    {A B : Curve} (da : A.totalDegree ≤ 4) (db : B.totalDegree ≤ 4)
    (ax : valAt x A ≠ 0) (bx : valAt x B = 0) (ay : valAt y A = 0) (by' : valAt y B ≠ 0)
    (zero : ∀ w ∈ R, valAt w A = 0 ∧ valAt w B = 0)
    (van : ∀ w ∈ Y, (∀ i, w ≠ P i (p i)) → valAt w A = 0 ∧ valAt w B = 0) : False := by
  obtain ⟨a,aa⟩ := g.quartic_interpolation h p A da (fun w hw e => (van w hw e).1)
  obtain ⟨b,bb⟩ := g.quartic_interpolation h p B db (fun w hw e => (van w hw e).2)
  obtain ⟨c,nc,rank⟩ := rank_one a aa b bb ax bx ay by' zero (g.quartic_rows h p hw off size r un)
  exact g.rank_impossible h ok hw off size r un nc rank

end Net
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


variable {X K : PlaneSet} {D : Family} {S : Point → Family}


structure Board (X : PlaneSet) (D : Family) (S : Point → Family)
    (Y : PlaneSet) (F : J → PlaneSet) : Prop where
  gc : IsGC 7 X
  d : SevenTriple X D
  cap : Capped X 7
  cov : ∀ x ∈ X, IsCover X x (S x)
  rest : Y = X \ D.biUnion id
  inj : Function.Injective F
  rich : ∀ G, Rich X D G ↔ ∃ i, F i = G


namespace Board
variable (b : Board X D S Y F)
include b


theorem sub : Y ⊆ X := b.rest.symm ▸ sdiff_subset

theorem side (i : J) : Rich X D (F i) := (b.rich _).mpr ⟨i,rfl⟩

theorem notmark (xy : x ∈ Y) : x ∉ D.biUnion id := (mem_sdiff.mp (b.rest ▸ xy)).2

theorem noK (hk : K ∈ D) (xy : x ∈ Y) : x ∉ K :=
  fun m => b.notmark xy (mem_biUnion.mpr ⟨K,hk,m⟩)

theorem side_sub (i : J) : F i ⊆ Y := by
  intro x h
  rw [b.rest]
  exact mem_sdiff.mpr ⟨(b.side i).1.sub h, disjoint_left.mp (b.d.unmarked b.gc b.cap (b.side i)) h⟩

theorem restrict_line (la : IsLine X A) : IsLine Y (A ∩ Y) := by
  obtain ⟨u,h,rfl⟩ := la
  refine ⟨u,h,?_⟩
  ext x
  simp only [mem_inter,lineSet,mem_filter]
  exact ⟨fun m => ⟨m.2,m.1.2⟩,fun m => ⟨⟨b.sub m.1,m.2⟩,m.1⟩⟩

theorem extend_five {U : Equation} (h : OMA.S_g_gasca_maeztu_7.proper U)
    (e : A = lineSet Y U) (size : A.card=5) : A = lineSet X U := by
  have diff : lineSet X U \ D.biUnion id = A := by
    rw [e,b.rest]
    ext x
    simp only [lineSet,mem_filter,mem_sdiff]
    tauto
  have rich : Rich X D (lineSet X U) := ⟨⟨U,h,rfl⟩,by rw [diff,size]⟩
  exact diff.symm.trans (sdiff_eq_self_of_disjoint (b.d.unmarked b.gc b.cap rich))

theorem size (i : J) : (F i).card=5 := b.d.rich_five b.gc b.cap (b.side i)

theorem tri : Tri Y F := by
  refine ⟨by rw [b.rest];exact b.d.gc4 b.gc,fun i => ?_,b.size,b.inj,?_⟩
  · have a := b.restrict_line (b.side i).1
    rwa [inter_eq_left.mpr (b.side_sub i)] at a
  intro A la size
  obtain ⟨u,h,e⟩ := la
  have rA : Rich X D A := by
    refine ⟨⟨u,h,b.extend_five h e size⟩,?_⟩
    have ds : Disjoint A (D.biUnion id) := disjoint_left.mpr (fun _ m =>
      b.notmark (show _ ∈ Y by rw [e] at m;exact (mem_filter.mp m).1))
    rw [sdiff_eq_self_of_disjoint ds,size]
  obtain ⟨i,eq⟩ := (b.rich A).mp rA
  exact ⟨i,eq.symm⟩

theorem cut (la : IsLine X A) (full : Full X D A) : Cut Y F (A ∩ Y) := by
  refine ⟨b.restrict_line la,?_,?_⟩
  · intro i e
    obtain ⟨u,h,f⟩ := la
    have side : F i = lineSet Y u := by
      rw [← e,f]
      ext x
      simp only [mem_inter,lineSet,mem_filter]
      exact ⟨fun m => ⟨m.2,m.1.2⟩,fun m => ⟨⟨b.sub m.1,m.2⟩,m.1⟩⟩
    have eq := (b.extend_five h side (b.size i)).trans f.symm
    exact full.1 ((b.rich _).mpr ⟨i,eq⟩)
  intro i
  obtain ⟨p,pa,pf⟩ := not_disjoint_iff.mp (full.2 _ (b.side i))
  have h := (mem_sdiff.mp pf).1
  exact ⟨p,h,mem_inter.mpr ⟨pa,b.side_sub i h⟩⟩

theorem unmarked {u : PlaneSet → Equation} (h : Eqs Y u) (hk : K ∈ D)
    (xk : x ∈ K) (i : J) : ev (u (F i)) x ≠ 0 := by
  have sf := h _ (b.tri.line i)
  have eq := b.extend_five sf.1 sf.2 (b.size i)
  intro e
  exact b.noK hk (b.side_sub i (show x ∈ F i by
    rw [eq]
    exact mem_filter.mpr ⟨(b.d.seven K hk).1.sub xk,e⟩)) xk

theorem samples3 (hk : K ∈ D) (la : IsLine X A)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (nx : x ∉ A) (ny : y ∉ A) (nz : z ∉ A) :
    ∃ R : PlaneSet, 2 < R.card ∧ ∀ w ∈ R, w ∈ K ∧ w ∉ A ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  have n := (b.d.seven K hk).1.overlap la (fun e => nx (e ▸ hx))
  have s := (b.d.seven K hk).2
  let R := K \ A
  have r : R.card ≥ 6 := by
    unfold R
    have := card_sdiff_add_card_inter K A
    omega
  have rx : x ∈ R := mem_sdiff.mpr ⟨hx,nx⟩
  have ry : y ∈ R.erase x := mem_erase.mpr ⟨xy.symm,mem_sdiff.mpr ⟨hy,ny⟩⟩
  have rz : z ∈ (R.erase x).erase y :=
    mem_erase.mpr ⟨yz.symm,mem_erase.mpr ⟨xz.symm,mem_sdiff.mpr ⟨hz,nz⟩⟩⟩
  refine ⟨((R.erase x).erase y).erase z,?_,?_⟩
  · rw [card_erase_of_mem rz,card_erase_of_mem ry,card_erase_of_mem rx]
    omega
  intro w hw
  simp only [R,mem_erase,mem_sdiff] at hw
  tauto

theorem cut_ne (la : IsLine X A) (lb : IsLine X B) (full : Full X D A)
    (ne : A ≠ B) : A ∩ Y ≠ B ∩ Y := by
  intro e
  have c := b.cut la full
  choose p pf pa using c.meet
  have one (i j : J) : p i = p j := la.meet_once lb ne
    (mem_inter.mp (pa i)).1 (mem_inter.mp (show p i ∈ B ∩ Y from e ▸ pa i)).1
    (mem_inter.mp (pa j)).1 (mem_inter.mp (show p j ∈ B ∩ Y from e ▸ pa j)).1
  exact b.tri.no_triple (by decide : (0:J)≠1) (by decide : (1:J)≠2) (by decide)
    (pf 0) ((one 1 0) ▸ pf 1) ((one 2 0) ▸ pf 2)

end Board
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


variable {X K : PlaneSet} {D : Family} {S : Point → Family}


namespace Board
variable (b : Board X D S Y F)
include b


theorem ppp_bound (g : Net Y F O L M P) (hk : K ∈ D)
    (c : Cut Y F (A ∩ Y)) {p : J → J} (pp : ∀ i, P i (p i) ∈ A ∩ Y) :
    usage S K A ≤ 2 := by
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp big
  obtain ⟨xk,ax⟩ := mem_filter.mp hx
  obtain ⟨yk,ay⟩ := mem_filter.mp hy
  obtain ⟨zk,az⟩ := mem_filter.mp hz
  have k := (b.d.seven K hk).1
  have cx := b.cov _ (k.sub xk)
  have cy := b.cov _ (k.sub yk)
  have cz := b.cov _ (k.sub zk)
  have nx := cover_avoids cx ax
  have ny := cover_avoids cy ay
  have nz := cover_avoids cz az
  obtain ⟨R,size,rest⟩ := b.samples3 hk (cx.2.1 _ ax) xk yk zk xy xz yz nx ny nz
  obtain ⟨u,h⟩ := eqs_exist X
  obtain ⟨v,hv⟩ := eqs_exist Y
  obtain ⟨Q,dq,eq⟩ := b.d.shared b.cov h hk xk yk xy ax ay
  obtain ⟨T,dt,et⟩ := b.d.shared b.cov h hk xk zk xz ax az
  have qy := eq _ (k.sub yk) (b.d.off_others hk yk) ny
  have ty := et _ (k.sub yk) (b.d.off_others hk yk) ny
  have qz := eq _ (k.sub zk) (b.d.off_others hk zk) nz
  have tz := et _ (k.sub zk) (b.d.off_others hk zk) nz
  refine g.quartic_obstruction hv (g.valid c pp) (h K k).1
    (fun i => at_nz h k (b.sub (g.toInnerTri.oY i)) (b.noK hk (g.toInnerTri.oY i)))
    size (fun w hw => at_zero h k (rest w hw).1)
    (fun w hw => b.unmarked hv hk (rest w hw).1) dq dt
    (x:=y) (y:=z) (fun e => (qy.mp e).2 rfl) (ty.mpr ⟨xy.symm,yz⟩)
    (qz.mpr ⟨xz.symm,yz.symm⟩) (fun e => (tz.mp e).2 rfl) ?_ ?_
  · intro w hw
    obtain ⟨wk,wa,wx,wy,wz⟩ := rest w hw
    exact ⟨(eq w (k.sub wk) (b.d.off_others hk wk) wa).mpr ⟨wx,wy⟩,
      (et w (k.sub wk) (b.d.off_others hk wk) wa).mpr ⟨wx,wz⟩⟩
  intro w hw different
  have wa : w ∉ A := by
    intro a
    obtain ⟨i,e⟩ := g.only_private c pp (mem_inter.mpr ⟨a,hw⟩)
    exact different i e
  have away : w ∉ (D.erase K).biUnion id := by
    intro bad
    obtain ⟨U,hu,wu⟩ := mem_biUnion.mp bad
    exact b.notmark hw (mem_biUnion.mpr ⟨U,(mem_erase.mp hu).2,wu⟩)
  have ne {q : Point} (qk : q ∈ K) : w ≠ q := fun a => b.noK hk hw (a.symm ▸ qk)
  exact ⟨(eq w (b.sub hw) away wa).mpr ⟨ne xk,ne yk⟩,
    (et w (b.sub hw) away wa).mpr ⟨ne xk,ne zk⟩⟩

theorem users_two (hk : K ∈ D) (la : IsLine X A) (full : Full X D A) :
    usage S K A ≤ 2 := by
  obtain ⟨O,L,M,P,g⟩ := b.tri.net
  choose V v using b.tri.vertex
  have c := b.cut la full
  rcases g.dichotomy v c with ⟨p,pp⟩|⟨i,vi⟩
  · exact b.ppp_bound g hk c pp
  obtain ⟨ij,jk,ki⟩ := cyclic i
  exact b.d.vertex_most_two b.gc b.cap b.cov hk (b.side _) (b.side _) (b.inj.ne jk)
    ((v _ _).mpr ij) ((v _ _).mpr ki.symm) (mem_inter.mp vi).1

theorem many (hk : K ∈ D) (xk : x ∈ K) : 3 ≤ (through3 X D x).card := by
  have a := b.d.carrier_bound b.gc b.cap b.cov hk xk (fun _ m =>
    b.users_two hk (mem_through3.mp m).1)
  have u : ((through3 X D x).filter (Full X D)).card ≤ (through3 X D x).card :=
    card_filter_le _ _
  omega

theorem points_bound (xy : x ∈ Y) :
    7 ≤ (through3 X D x).card+2*((through3 X D x).filter (Full X D)).card :=
  b.d.node_seven b.gc b.cap b.cov (b.rest ▸ xy)
    (fun _ m f _ hk => b.users_two hk (mem_through3.mp m).1 f)

theorem plenty (two : ∀ x ∈ Y, 2 ≤ ((through3 X D x).filter (Full X D)).card) :
    Abundant Y F := by
  intro x hx
  obtain ⟨A,a,B,m,ne⟩ := one_lt_card.mp (two x hx)
  obtain ⟨ha,fa⟩ := mem_filter.mp a
  obtain ⟨hb,fb⟩ := mem_filter.mp m
  obtain ⟨la,xa,_⟩ := mem_through3.mp ha
  obtain ⟨lb,xb,_⟩ := mem_through3.mp hb
  exact ⟨_,_,b.cut la fa,b.cut lb fb,mem_inter.mpr ⟨xa,hx⟩,
    mem_inter.mpr ⟨xb,hx⟩,b.cut_ne la lb fa ne⟩

end Board
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


variable {X K : PlaneSet} {D : Family} {S : Point → Family}


namespace Board
variable (b : Board X D S Y F)
include b


/-- If no used line at a residual point can miss K, at most seven lines cover
the twenty-one carrier users there. This excludes the extremal case d=5, f=1. -/
theorem reached (xy : x ∈ Y) (hk : K ∈ D)
    (hit : ∀ T ∈ D, ∀ y ∈ T, ∀ A ∈ S y, x ∈ A → ¬Disjoint A K) :
    21 ≤ 7+2*(through3 X D x).card+3*((through3 X D x).filter (Full X D)).card := by
  let W := X.powerset.filter fun A => IsLine X A ∧ x ∈ A ∧ ¬Disjoint A K
  have mem {A} : A ∈ W ↔ IsLine X A ∧ x ∈ A ∧ ¬Disjoint A K :=
    mem_filter.trans (and_iff_right_of_imp fun e => mem_powerset.mpr e.1.sub)
  have sub : through3 X D x ⊆ W := by
    intro A a
    obtain ⟨la,xa,ma⟩ := mem_through3.mp a
    exact mem.mpr ⟨la,xa,ma _ hk⟩
  have small : W.card ≤ 7 := by
    have nm (A) (a : A ∈ W) : node K A ∈ A ∧ node K A ∈ K :=
      node_mem (not_disjoint_iff_nonempty_inter.mp (mem.mp a).2.2)
    rw [← (b.d.seven K hk).2]
    apply card_le_card_of_injOn (node K) (fun A a => (nm A a).2)
    intro A a B h e
    by_contra ne
    have eq := (mem.mp a).1.meet_once (mem.mp h).1 ne (nm A a).1 (e.symm ▸ (nm B h).1)
      (mem.mp a).2.1 (mem.mp h).2.1
    exact b.noK hk xy (eq ▸ (nm A a).2)
  let f := fun A => ∑ T ∈ D, usage S T A
  have low : 21 ≤ ∑ A ∈ W, f A := by
    unfold f
    rw [sum_comm]
    have : ∑ _ ∈ D, 7 = 21 := by rw [sum_const,b.d.size];rfl
    rw [← this]
    refine sum_le_sum fun T ht => ?_
    rw [← swap_users]
    have := card_nsmul_le_sum T (fun y => ((S y).filter (· ∈ W)).card) 1 fun y hy => by
      obtain ⟨A,ay,xa⟩ := b.d.hit_one b.cov ht hy (b.sub xy)
        (fun e => b.noK ht xy (e.symm ▸ hy))
      exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ay,mem.mpr
        ⟨(b.cov y ((b.d.seven T ht).1.sub hy)).2.1 A ay,xa,hit _ ht y hy _ ay xa⟩⟩⟩
    rwa [(b.d.seven T ht).2] at this
  have rest : ∑ A ∈ W \ through3 X D x, f A ≤ W.card-(through3 X D x).card := by
    rw [← card_sdiff_of_subset sub]
    have one (A) (a : A ∈ W \ through3 X D x) : f A ≤ 1 := by
      obtain ⟨a,n⟩ := mem_sdiff.mp a
      obtain ⟨la,xa,_⟩ := mem.mp a
      obtain ⟨T,ht,d⟩ : ∃ T ∈ D, Disjoint A T := by
        by_contra! no
        exact n (mem_through3.mpr ⟨la,xa,no⟩)
      exact b.d.miss_total b.cov ht d
    simpa using sum_le_card_nsmul _ _ 1 one
  have high := SevenTriple.split_sum (X:=X) (D:=D) (W:=through3 X D x)
    (f:=f) (m:=3) (n:=3)
    (fun A _ no => by
      have := sum_le_card_nsmul D _ 1 fun T ht => b.d.plain_once b.gc b.cap b.cov ht no
      rwa [b.d.size] at this)
    (fun A a full => by
      have := sum_le_card_nsmul D _ 2 fun T ht => b.users_two ht (mem_through3.mp a).1 full
      rwa [b.d.size] at this)
  have eq := sum_sdiff (f:=f) sub
  have le := card_le_card sub
  omega

theorem no_pair_gap (xy : x ∈ Y) {U V : PlaneSet}
    (hu : U ∈ D) (hk : K ∈ D) (hv : V ∈ D) (uk : U ≠ K) (vk : V ≠ K)
    (d5 : (through3 X D x).card = 5)
    (gap : ∀ A, IsLine X A → x ∈ A → ¬Disjoint A U → ¬Disjoint A V → ¬Disjoint A K) :
    2 ≤ ((through3 X D x).filter (Full X D)).card := by
  have r := b.reached xy hk (by
    intro T ht y hy A ay xa
    have cross {N} (hn : N ∈ D) (ne : N ≠ T) : ¬Disjoint A N :=
      not_disjoint_iff_nonempty_inter.mpr ((b.d.cross_nodes b.cov ht hy hn ne).1 A ay)
    by_cases e : T=K
    · exact gap A ((b.cov y ((b.d.seven T ht).1.sub hy)).2.1 _ ay) xa
        (cross hu (e.symm ▸ uk)) (cross hv (e.symm ▸ vk))
    exact cross hk (Ne.symm e))
  omega
end Board
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


variable {X : PlaneSet} {D : Family} {S : Point → Family} {K : J → PlaneSet}
  {u : PlaneSet → Equation}


/-- Parameters on the coordinate carriers. -/
def mark (i : J) (x : Point) : ℝ := ![x.2⁻¹,-x.1⁻¹,x.1⁻¹] i

def alphabet (K : J → PlaneSet) (i : J) := (K i).image (mark i)

def numerator (a : Equation) : J → ℝ := ![-a.2.1,a.1,a.2.1-a.1]

def coord (u : PlaneSet → Equation) (i : J) (A : PlaneSet) : ℝ := numerator (u A) i / (u A).2.2

def slope (x : Point) : J → ℝ := ![x.1,x.2,-x.1-x.2]

structure Chart (X : PlaneSet) (D : Family) (K : J → PlaneSet) (u : PlaneSet → Equation) : Prop where
  d : SevenTriple X D
  eqs : Eqs X u
  shape : ∀ i, K i = X.filter (fun x => axis i x=0)
  mem : ∀ T, T ∈ D ↔ ∃ i, K i=T
  inj : Function.Injective K

theorem num_sum (a : Equation) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    numerator a i + numerator a j + numerator a k=0 := by
  have eu : ({i,j,k} : Finset J) = univ := by
    ext m
    simp only [mem_univ,iff_true,mem_insert,mem_singleton]
    exact all_three i j k ij jk ki m
  have e := congrArg (fun F : Finset J => ∑ h ∈ F, numerator a h) eu
  simp only [sum_insert (by simp [ij,ki.symm] : i ∉ ({j,k} : Finset J)),
    sum_insert (by simp [jk] : j ∉ ({k} : Finset J)),sum_singleton,Fin.sum_univ_three] at e
  change _ = -a.2.1 + a.1 + (a.2.1-a.1) at e
  linear_combination e

theorem param_sum (u : PlaneSet → Equation) (A : PlaneSet)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) : coord u i A + coord u j A + coord u k A = 0 := by
  unfold coord
  rw [← add_div,← add_div,num_sum (u A) ij jk ki,zero_div]

theorem mark_injective (h : ∀ i, K i = X.filter (fun x => axis i x=0)) (i : J) :
    Set.InjOn (mark i) (K i) := by
  intro x hx y hy e
  have a := (mem_filter.mp (show x ∈ X.filter (fun x => axis i x=0) from h i ▸ hx)).2
  have b := (mem_filter.mp (show y ∈ X.filter (fun x => axis i x=0) from h i ▸ hy)).2
  rcases (by decide : ∀ i : J, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · change x.2⁻¹=y.2⁻¹ at e
    exact Prod.ext ((show x.1=0 from a).trans (show y.1=0 from b).symm) (inv_injective e)
  · change -x.1⁻¹= -y.1⁻¹ at e
    simpa [axis] using Prod.ext (inv_injective (neg_injective e))
      (show x.2=y.2 by simp [axis] at a b;exact a.trans b.symm)
  change x.1⁻¹=y.1⁻¹ at e
  have d := inv_injective e
  simp [axis] at a b
  exact Prod.ext d (by linarith)


namespace Chart
variable (c : Chart X D K u)
include c


theorem belongs (i : J) : K i ∈ D := (c.mem _).mpr ⟨i,rfl⟩
theorem seven (i : J) : SevenTrace X (K i) := c.d.seven _ (c.belongs i)
theorem apart (ij : i ≠ j) : Disjoint (K i) (K j) :=
  c.d.apart _ (c.belongs i) _ (c.belongs j) (c.inj.ne ij)
theorem marked (i : J) : x ∈ K i ↔ x ∈ X ∧ axis i x=0 := by
  rw [c.shape,mem_filter]
theorem alphabet_size (i : J) : (alphabet K i).card=7 := by
  rw [alphabet,card_image_of_injOn (mark_injective c.shape i),(c.seven i).2]

theorem marked_prod (la : IsLine X A) (xa : x ∈ A) (xi : x ∈ K i) :
    numerator (u A) i = mark i x * (u A).2.2 := by
  have h := at_zero c.eqs la xa
  unfold ev at h
  have ax := ((c.marked _).mp xi).2
  have other (j : J) (ij : i ≠ j) : axis j x ≠ 0 := fun a =>
    disjoint_left.mp (c.apart ij) xi ((c.marked _).mpr ⟨la.sub xa,a⟩)
  rcases (by decide : ∀ i : J, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · have nz : x.2 ≠ 0 := by simpa [axis] using other 1 (by decide)
    change x.1=0 at ax
    change -(u A).2.1=x.2⁻¹*(u A).2.2
    field_simp
    rw [ax] at h
    linear_combination -h
  · have nz : x.1 ≠ 0 := other 0 (by decide)
    have y0 : x.2=0 := by simpa [axis] using ax
    change (u A).1= -x.1⁻¹*(u A).2.2
    field_simp
    rw [y0] at h
    linear_combination h
  have nz : x.1 ≠ 0 := other 0 (by decide)
  have eq : x.1+x.2=0 := by simpa [axis] using ax
  change (u A).2.1-(u A).1=x.1⁻¹*(u A).2.2
  field_simp
  linear_combination (u A).2.1*eq-h

theorem const_ne (la : IsLine X A) (ij : i ≠ j)
    (hi : ¬Disjoint A (K i)) (hj : ¬Disjoint A (K j)) : (u A).2.2 ≠ 0 := by
  intro eq
  obtain ⟨x,xa,xi⟩ := not_disjoint_iff.mp hi
  obtain ⟨y,ya,yj⟩ := not_disjoint_iff.mp hj
  have a := c.marked_prod la xa xi
  have b := c.marked_prod la ya yj
  rw [eq,mul_zero] at a b
  obtain ⟨k,ki,kj⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) i j
  have d := num_sum (u A) ij kj.symm ki
  rw [a,b,zero_add,zero_add] at d
  have all (m : J) : numerator (u A) m = 0 := by
    rcases all_three i j k ij kj.symm ki m with e|e|e
    · exact e.symm ▸ a
    · exact e.symm ▸ b
    exact e.symm ▸ d
  rcases (c.eqs A la).1 with l|l
  · exact l (all 1)
  exact l (neg_eq_zero.mp (show -(u A).2.1=0 from all 0))

theorem coord_eq (la : IsLine X A) (ne : (u A).2.2≠0) (xa : x ∈ A) (xi : x ∈ K i) :
    coord u i A = mark i x := by
  unfold coord
  rw [c.marked_prod la xa xi,mul_div_cancel_right₀ _ ne]

theorem coord_mem (la : IsLine X A) (ne : (u A).2.2≠0) (hit : ¬Disjoint A (K i)) :
    coord u i A ∈ alphabet K i := by
  obtain ⟨x,xa,xi⟩ := not_disjoint_iff.mp hit
  exact mem_image.mpr ⟨x,xi,(c.coord_eq la ne xa xi).symm⟩

theorem trans_ne (a : A ∈ through3 X D x) : (u A).2.2 ≠ 0 := by
  obtain ⟨la,_,ha⟩ := mem_through3.mp a
  exact c.const_ne la (by decide : (0:J)≠1) (ha _ (c.belongs 0)) (ha _ (c.belongs 1))

theorem trans_sub (x : Point) (i : J) : (through3 X D x).image (coord u i) ⊆ alphabet K i := by
  apply image_subset_iff.mpr
  intro A a
  obtain ⟨la,_,ha⟩ := mem_through3.mp a
  exact c.coord_mem la (c.trans_ne a) (ha _ (c.belongs i))

theorem same_coord (xi : x ∉ K i) (la : IsLine X A) (lb : IsLine X B)
    (xa : x ∈ A) (xb : x ∈ B) (na : (u A).2.2≠0) (nb : (u B).2.2≠0)
    (ha : ¬Disjoint A (K i)) (hb : ¬Disjoint B (K i)) (eq : coord u i A=coord u i B) :
    A=B := by
  obtain ⟨p,pa,pi⟩ := not_disjoint_iff.mp ha
  obtain ⟨q,qb,qi⟩ := not_disjoint_iff.mp hb
  rw [c.coord_eq la na pa pi,c.coord_eq lb nb qb qi] at eq
  obtain rfl := mark_injective c.shape i pi qi eq
  by_contra ne
  exact xi ((la.meet_once lb ne pa qb xa xb) ▸ pi)

theorem trans_inj (xi : x ∉ K i) : Set.InjOn (coord u i) (through3 X D x) := by
  intro A a B b eq
  obtain ⟨la,xa,ha⟩ := mem_through3.mp a
  obtain ⟨lb,xb,hb⟩ := mem_through3.mp b
  exact c.same_coord xi la lb xa xb (c.trans_ne a) (c.trans_ne b)
    (ha _ (c.belongs i)) (hb _ (c.belongs i)) eq

end Chart
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section
variable {Y A B : PlaneSet} {F L M : J → PlaneSet} {O : J → Point} {P : J → J → Point}
  {i j k s t : J} {x y z : Point}


variable {X : PlaneSet} {D : Family} {S : Point → Family} {K : J → PlaneSet}
  {u : PlaneSet → Equation}


def alike (a b : ℝ) := (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)

theorem orient (f : J → ℝ) (nz : ∀ i, f i ≠ 0) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ alike (f i) (f j) := by
  have pick : alike (f 0) (f 1) ∨ alike (f 1) (f 2) ∨ alike (f 2) (f 0) := by
    have a := lt_or_gt_of_ne (nz 0)
    have b := lt_or_gt_of_ne (nz 1)
    have d := lt_or_gt_of_ne (nz 2)
    unfold alike
    tauto
  rcases pick with a|a|a
  · exact ⟨0,1,2,by decide,by decide,by decide,a⟩
  · exact ⟨1,2,0,by decide,by decide,by decide,a⟩
  exact ⟨2,0,1,by decide,by decide,by decide,a⟩

theorem alike_nonneg {a b t : ℝ} (h : alike a b) (m : 0 ≤ t*a) : 0 ≤ t*b := by
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · have tn : 0 ≤ t := le_of_not_gt (fun l => (not_lt_of_ge m) (mul_neg_of_neg_of_pos l p))
    exact mul_nonneg tn q.le
  have tn : t ≤ 0 := le_of_not_gt (fun l => (not_lt_of_ge m) (mul_neg_of_pos_of_neg l p))
  exact mul_nonneg_of_nonpos_of_nonpos tn q.le


namespace Chart
variable (c : Chart X D K u)
include c


theorem axis_free (b : Board X D S Y F) (xy : x ∈ Y) (i : J) : axis i x ≠ 0 :=
  fun a => b.noK (c.belongs i) xy ((c.marked i).mpr ⟨b.sub xy,a⟩)

theorem nonzero (b : Board X D S Y F) (xy : x ∈ Y) (i : J) : slope x i ≠ 0 := by
  have a := c.axis_free b xy i
  rcases (by decide : ∀ i : J, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact a
  · simpa [axis,slope] using a
  have h : x.1+x.2 ≠ 0 := by simpa [axis] using a
  change -x.1-x.2 ≠ 0
  exact fun e => h (by linarith)

theorem relation (la : IsLine X A) (xa : x ∈ A) (na : (u A).2.2 ≠ 0) :
    x.1*coord u 1 A-x.2*coord u 0 A + 1 = 0 := by
  have eq := at_zero c.eqs la xa
  unfold ev at eq
  change x.1*((u A).1/(u A).2.2)-x.2*(-(u A).2.1/(u A).2.2)+1=0
  field_simp
  linear_combination eq

theorem vary (b : Board X D S Y F) (xy : x ∈ Y)
    (la : IsLine X A) (xa : x ∈ A) (na : (u A).2.2≠0)
    (lb : IsLine X B) (xb : x ∈ B) (nb : (u B).2.2≠0) :
    ∃ t : ℝ, ∀ i, coord u i B - coord u i A=t * slope x i := by
  have nz : x.1 ≠ 0 := c.axis_free b xy 0
  let t := (coord u 0 B - coord u 0 A)/x.1
  have a : coord u 0 B - coord u 0 A=t*x.1 := (div_mul_cancel₀ _ nz).symm
  have d : coord u 1 B - coord u 1 A=t*x.2 := by
    apply mul_left_cancel₀ nz
    linear_combination c.relation lb xb nb - c.relation la xa na + x.2*a
  refine ⟨t,fun i => ?_⟩
  rcases (by decide : ∀ i : J, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact a
  · exact d
  change _ = t*(-x.1-x.2)
  linear_combination param_sum u B (by decide : (0:J)≠1) (by decide : (1:J)≠2) (by decide)
    - param_sum u A (by decide : (0:J)≠1) (by decide : (1:J)≠2) (by decide) - a - d

theorem monotone (b : Board X D S Y F) (xy : x ∈ Y) (same : alike (slope x i) (slope x j))
    (la : IsLine X A) (xa : x ∈ A) (na : (u A).2.2≠0)
    (lb : IsLine X B) (xb : x ∈ B) (nb : (u B).2.2≠0)
    (le : coord u i A ≤ coord u i B) : coord u j A ≤ coord u j B := by
  obtain ⟨t,m⟩ := c.vary b xy la xa na lb xb nb
  rw [← sub_nonneg,m]
  exact alike_nonneg same (by rw [← m];exact sub_nonneg.mpr le)

theorem frequent (b : Board X D S Y F) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (w : ℝ) (hw : w ∈ alphabet K k) : 3 ≤ (firsts (alphabet K i) (alphabet K j) w).card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  have many := b.many (c.belongs k) hx
  have inj := c.trans_inj (disjoint_left.mp (c.apart ki) hx)
  rw [← card_image_of_injOn inj] at many
  apply many.trans
  apply card_le_card
  apply image_subset_iff.mpr
  intro A a
  have sub (m : J) : coord u m A ∈ alphabet K m :=
    c.trans_sub x m (mem_image_of_mem _ a)
  obtain ⟨la,xa,_⟩ := mem_through3.mp a
  refine mem_filter.mpr ⟨sub i,?_⟩
  rw [← c.coord_eq la (c.trans_ne a) xa hx]
  have eq : -coord u k A-coord u i A=coord u j A := by
    linear_combination -param_sum u A ij jk ki
  rw [eq]
  exact sub j

theorem exclude_gap (b : Board X D S Y F) (xy : x ∈ Y) (fiveT : 5 ≤ (through3 X D x).card) :
    2 ≤ ((through3 X D x).filter (Full X D)).card := by
  obtain ⟨i,j,k,ij,jk,ki,same⟩ := orient _ (c.nonzero b xy)
  have applyMono (A) (a : A ∈ through3 X D x) (B) (m : B ∈ through3 X D x) :=
    c.monotone b xy same (mem_through3.mp a).1 (mem_through3.mp a).2.1 (c.trans_ne a)
      (mem_through3.mp m).1 (mem_through3.mp m).2.1 (c.trans_ne m)
  obtain ⟨d5,no⟩ := five (through3 X D x) (coord u i) (coord u j) (coord u k)
    (alphabet K i) (alphabet K j) (alphabet K k) (c.alphabet_size i) (c.alphabet_size j)
    (c.trans_sub _ _) (c.trans_sub _ _) (c.trans_sub _ _)
    (c.trans_inj (b.noK (c.belongs i) xy)) (c.trans_inj (b.noK (c.belongs j) xy))
    applyMono (fun A _ => param_sum u A ij jk ki) (c.frequent b ij jk ki) fiveT
  apply b.no_pair_gap xy (c.belongs i) (c.belongs j) (c.belongs k)
    (c.inj.ne ij) (c.inj.ne jk.symm) d5
  intro A la xa hi hk miss
  have na := c.const_ne la ki.symm hi hk
  have outside : coord u i A ∉ (through3 X D x).image (coord u i) := by
    intro inT
    obtain ⟨B,m,e⟩ := mem_image.mp inT
    obtain ⟨lb,xb,hb⟩ := mem_through3.mp m
    have eq := c.same_coord (b.noK (c.belongs i) xy) lb la xb xa (c.trans_ne m) na
      (hb _ (c.belongs i)) hi e
    exact hb _ (c.belongs j) (eq.symm ▸ miss)
  apply no _ (c.coord_mem la na hi) outside _ (c.coord_mem la na hk)
  intro B m
  obtain ⟨lb,xb,_⟩ := mem_through3.mp m
  have na' := c.trans_ne m
  have ea := param_sum u A ij jk ki
  have eb := param_sum u B ij jk ki
  constructor
  · intro lt
    have le := c.monotone b xy same la xa na lb xb na' lt.le
    linarith
  intro lt
  have le := c.monotone b xy same lb xb na' la xa na lt.le
  linarith

theorem abundant (b : Board X D S Y F) : Abundant Y F := by
  apply b.plenty
  intro x hx
  by_cases e : 5 ≤ (through3 X D x).card
  · exact c.exclude_gap b hx e
  have low := b.points_bound hx
  omega

end Chart
end
end GC7

namespace GC7
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
noncomputable section

theorem no_plane : NoPlane := by
  intro X K gc shape size apart cap H maxes card
  let D := univ.image K
  have inj : Function.Injective K := by
    intro i j e
    by_contra ne
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (K i).card by rw [size];decide)
    exact disjoint_left.mp (apart i j ne) hx (e ▸ hx)
  have mem (T) : T ∈ D ↔ ∃ i, K i=T := by simp [D]
  have d : SevenTriple X D := by
    refine ⟨by unfold D;rw [card_image_of_injective _ inj];simp,?_,?_⟩
    · intro T ht
      obtain ⟨i,rfl⟩ := (mem T).mp ht
      refine ⟨?_,size i⟩
      rw [shape]
      rcases (by decide : ∀ i : J, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
      · exact ⟨(1,0,0),Or.inl one_ne_zero,by ext x; simp [lineSet,through,axis]⟩
      · exact ⟨(0,1,0),Or.inr one_ne_zero,by ext x; simp [lineSet,through,axis]⟩
      exact ⟨(1,1,0),Or.inl one_ne_zero,by ext x; simp [lineSet,through,axis]⟩
    intro A a B b ne
    obtain ⟨i,rfl⟩ := (mem A).mp a
    obtain ⟨j,rfl⟩ := (mem B).mp b
    exact apart i j (fun eq => ne (congrArg K eq))
  have bound : Capped X 7 := fun u h => cap _ ⟨u,h,rfl⟩
  choose! S cov using fun x (hx : x ∈ X) => obtain_cover gc hx
  let Y := X \ D.biUnion id
  let e := (equivFinOfCardEq card).symm
  let F (i : J) := (e i).val
  have fi : Function.Injective F := fun _ _ h => e.injective (Subtype.ext h)
  have full (G : PlaneSet) : Rich X D G ↔ ∃ i, F i=G := by
    have eq : G \ D.biUnion id = G.filter fun x => ∀ i, x ∉ K i := by
      ext x
      simp [D]
    unfold Rich
    rw [eq]
    change (realLine X G ∧ _) ↔ _
    rw [← maxes]
    exact ⟨fun h => ⟨e.symm ⟨G,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩,
      by rintro ⟨i,rfl⟩;exact (e i).property⟩
  have b : Board X D S Y F := ⟨gc,d,bound,cov,rfl,fi,full⟩
  obtain ⟨u,h⟩ := eqs_exist X
  have c : Chart X D K u := ⟨d,h,shape,mem,inj⟩
  obtain ⟨O,L,M,P,g⟩ := b.tri.net
  exact g.not_abundant (c.abundant b)

end
end GC7

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro ι inst X D s t size inside apart out
  exact GC7.by_chart GC7.no_plane X D s t size inside apart out
