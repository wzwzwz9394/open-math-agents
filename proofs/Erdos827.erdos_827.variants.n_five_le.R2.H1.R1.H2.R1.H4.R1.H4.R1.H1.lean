import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1_H4_R1

/-!
# Clean completions for a fixed pair

The direction of the complex product (x-u)(x-v) controls one of the six
possible radius collisions. Its fibres lie on rectangular conics containing
u and v. Count the remaining five exceptional chords separately.

The bounds follow the outline in cubeysoft's reduction.
-/
-- Credit: DavidZag for the following hyperbola lemmas, with the chord argument of OMA.FanCycleH2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.lean#L27-L210
namespace OMA.CircumradiusHyperbola
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma sq_sum_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases h with h | h
  · exact h (sq_eq_zero_iff.mp ha)
  · exact h (sq_eq_zero_iff.mp hb)

lemma ne_sq_sum_ne_zero {u v : ℝ²} (h : u ≠ v) :
    (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 ≠ 0 := by
  apply sq_sum_ne_zero
  by_contra h0
  push Not at h0
  apply h
  exact ext2 (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      have H := congrArg (fun z : ℝ² => z 0) h
      have K := congrArg (fun z : ℝ² => z 0) k
      have H1 := congrArg (fun z : ℝ² => z 1) h
      have K1 := congrArg (fun z : ℝ² => z 1) k
      change p 0 + q 0 - a 0 = a 0 at H
      change p 0 + q 0 - b 0 = b 0 at K
      change p 1 + q 1 - a 1 = a 1 at H1
      change p 1 + q 1 - b 1 = b 1 at K1
      exact ext2 (by linarith) (by linarith)
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

lemma four_mem_ne_centers {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {p q x y o₁ o₂ : ℝ²} (c : ℝ)
    (hp : p ∈ X) (hq : q ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hc4 : ({p, q, x, y} : Finset ℝ²).card = 4)
    (h1 : ∀ z ∈ ({p, x, y} : Finset ℝ²), dist z o₁ = c)
    (h2 : ∀ z ∈ ({q, x, y} : Finset ℝ²), dist z o₂ = c) : o₁ ≠ o₂ := by
  intro e
  subst e
  apply hNF (↑({p, q, x, y} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc4]
  · refine ⟨o₁, c, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)

lemma quadCollinear_self (p q x : ℝ²) :
    ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) -
    ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
      ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) = 0 := by
  ring

lemma quad_nz {p q x : ℝ²} (hxp : x ≠ p) (hxq : x ≠ q) :
    ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) ^ 2 +
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) ^ 2 ≠ 0 := by
  have id_eq : ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) ^ 2 +
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) ^ 2 =
      ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) * ((x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2) := by
    ring
  rw [id_eq]
  exact mul_ne_zero (ne_sq_sum_ne_zero hxp) (ne_sq_sum_ne_zero hxq)

lemma quad_expand (A B p0 p1 q0 q1 y0 y1 : ℝ) :
    A * ((y0 - p0) * (y1 - q1) + (y1 - p1) * (y0 - q0)) -
      B * ((y0 - p0) * (y0 - q0) - (y1 - p1) * (y1 - q1)) =
    B * (y1 ^ 2 - y0 ^ 2) + 2 * A * y0 * y1 +
    (B * (p0 + q0) - A * (p1 + q1)) * y0 + (-B * (p1 + q1) - A * (p0 + q0)) * y1 +
    (A * (p0 * q1 + p1 * q0) - B * (p0 * q0 - p1 * q1)) := by
  ring

theorem type2_hyperbola {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p q x y : ℝ²} {c : ℝ}
    (hp : p ∈ X) (hq : q ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hc4 : ({p, q, x, y} : Finset ℝ²).card = 4)
    (h1 : OnCircleOfRadius {p, x, y} c) (h2 : OnCircleOfRadius {q, x, y} c) :
    ((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
      ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
    ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
      ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1)) = 0 := by
  obtain ⟨o₁, ho₁⟩ := h1
  obtain ⟨o₂, ho₂⟩ := h2
  have xny : x ≠ y := by
    intro e; subst e
    have le3 : ({p, q, x} : Finset ℝ²).card ≤ 3 := card_le_three
    have eq3 : ({p, q, x, x} : Finset ℝ²) = {p, q, x} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    rw [eq3] at hc4; omega
  have ne12 : o₁ ≠ o₂ := four_mem_ne_centers gp.2 c hp hq hx hy hc4 ho₁ ho₂
  have hsum : o₁ + o₂ = x + y :=
    chord_sum ne12 xny
      ((dist_comm o₁ x).trans (ho₁ x (by simp))) ((dist_comm o₁ y).trans (ho₁ y (by simp)))
      ((dist_comm o₂ x).trans (ho₂ x (by simp))) ((dist_comm o₂ y).trans (ho₂ y (by simp)))
  have ho2_eq : o₂ = x + y - o₁ := by
    rw [eq_sub_iff_add_eq, add_comm o₂ o₁, hsum]
  have e_px : dist p o₁ ^ 2 = dist x o₁ ^ 2 := by rw [ho₁ p (by simp), ho₁ x (by simp)]
  have e_py : dist p o₁ ^ 2 = dist y o₁ ^ 2 := by rw [ho₁ p (by simp), ho₁ y (by simp)]
  have e_qx : dist q o₂ ^ 2 = dist p o₁ ^ 2 := by rw [ho₂ q (by simp), ho₁ p (by simp)]
  rw [dist_sq, dist_sq] at e_px e_py e_qx
  have o20 : o₂ 0 = x 0 + y 0 - o₁ 0 := congrArg (fun z : ℝ² => z 0) ho2_eq
  have o21 : o₂ 1 = x 1 + y 1 - o₁ 1 := congrArg (fun z : ℝ² => z 1) ho2_eq
  rw [o20, o21] at e_qx
  set dx := x 0 - p 0
  set ax := x 1 - p 1
  set dy := y 0 - p 0
  set ay := y 1 - p 1
  set dq := q 0 - p 0
  set aq := q 1 - p 1
  set u0 := o₁ 0 - p 0
  set u1 := o₁ 1 - p 1
  have E1 : 2 * (dx * u0 + ax * u1) - (dx ^ 2 + ax ^ 2) = 0 := by
    have hdiff : (p 0 - o₁ 0) ^ 2 + (p 1 - o₁ 1) ^ 2 - ((x 0 - o₁ 0) ^ 2 + (x 1 - o₁ 1) ^ 2) =
        2 * (dx * u0 + ax * u1) - (dx ^ 2 + ax ^ 2) := by
      dsimp [dx, ax, u0, u1]; ring
    linarith
  have E2 : 2 * (dy * u0 + ay * u1) - (dy ^ 2 + ay ^ 2) = 0 := by
    have hdiff : (p 0 - o₁ 0) ^ 2 + (p 1 - o₁ 1) ^ 2 - ((y 0 - o₁ 0) ^ 2 + (y 1 - o₁ 1) ^ 2) =
        2 * (dy * u0 + ay * u1) - (dy ^ 2 + ay ^ 2) := by
      dsimp [dy, ay, u0, u1]; ring
    linarith
  have E3 : (dq - dx - dy) ^ 2 + (aq - ax - ay) ^ 2 +
      2 * (u0 * (dq - dx - dy) + u1 * (aq - ax - ay)) = 0 := by
    have hdiff : (q 0 - (x 0 + y 0 - o₁ 0)) ^ 2 + (q 1 - (x 1 + y 1 - o₁ 1)) ^ 2 -
        ((p 0 - o₁ 0) ^ 2 + (p 1 - o₁ 1) ^ 2) =
        (dq - dx - dy) ^ 2 + (aq - ax - ay) ^ 2 +
        2 * (u0 * (dq - dx - dy) + u1 * (aq - ax - ay)) := by
      dsimp [dx, ax, dy, ay, dq, aq, u0, u1]; ring
    linarith
  have id2 : 2 * (((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
        ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
        ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1))) =
      2 * (dx * ay - ax * dy) *
        ((dq - dx - dy) ^ 2 + (aq - ax - ay) ^ 2 +
          2 * (u0 * (dq - dx - dy) + u1 * (aq - ax - ay))) -
      2 * (dq - dx - dy) * (ay * (2 * (dx * u0 + ax * u1) - (dx ^ 2 + ax ^ 2)) -
        ax * (2 * (dy * u0 + ay * u1) - (dy ^ 2 + ay ^ 2))) -
      2 * (aq - ax - ay) * (dx * (2 * (dy * u0 + ay * u1) - (dy ^ 2 + ay ^ 2)) -
        dy * (2 * (dx * u0 + ax * u1) - (dx ^ 2 + ax ^ 2))) := by
    dsimp [dx, ax, dy, ay, dq, aq, u0, u1]
    ring
  have hcr2 : 2 * (((x 0 - p 0) * (x 0 - q 0) - (x 1 - p 1) * (x 1 - q 1)) *
        ((y 0 - p 0) * (y 1 - q 1) + (y 1 - p 1) * (y 0 - q 0)) -
      ((x 0 - p 0) * (x 1 - q 1) + (x 1 - p 1) * (x 0 - q 0)) *
        ((y 0 - p 0) * (y 0 - q 0) - (y 1 - p 1) * (y 1 - q 1))) = 0 := by
    rw [id2, E1, E2, E3]
    ring
  linarith
end OMA.CircumradiusHyperbola

namespace RadiusPack
open Finset EuclideanGeometry Erdos827 OMA.CircumradiusHyperbola
open scoped Classical

private noncomputable def direction (a b : ℝ) : Option ℝ :=
  if a = 0 then none else some (b / a)

private theorem eq_direction {a b c d : ℝ} (h : a^2+b^2 ≠ 0) (k : c^2+d^2 ≠ 0) :
    direction a b = direction c d ↔ a*d-b*c=0 := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by intro e; simp [e] at h
    by_cases hc : c = 0 <;> simp [direction,hc,hb]
  by_cases hc : c = 0
  · subst c
    have hd : d ≠ 0 := by intro e; simp [e] at k
    simp [direction,ha,hd]
  simp only [direction, if_neg ha, if_neg hc, Option.some.injEq, div_eq_div_iff ha hc]
  constructor <;> intro he <;> linarith

private def Capped (X : Finset ℝ²) (n : ℕ) : Prop :=
  ∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
    ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) →
    S.card ≤ n

set_option maxHeartbeats 1000000 in
private theorem classify (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (u v : ℝ²) (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v)
    (N : ℕ) (cap : Capped X (N+2)) :
    ∃ f : ℝ² → Option ℝ, ∀ W ⊆ (X.erase u).erase v,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ t : ℝ, OnCircleOfRadius {u,x,y} t →
        OnCircleOfRadius {v,x,y} t → f x = f y) ∧
      (∀ x ∈ W, (W.filter fun y => f x = f y).card ≤ N) := by
  let a (x : ℝ²) := (x 0-u 0)*(x 0-v 0)-(x 1-u 1)*(x 1-v 1)
  let b (x : ℝ²) := (x 0-u 0)*(x 1-v 1)+(x 1-u 1)*(x 0-v 0)
  let f := fun x => direction (a x) (b x)
  refine ⟨f, ?_⟩
  intro W sub
  have mem {x : ℝ²} (hx : x ∈ W) : x ≠ v ∧ x ≠ u ∧ x ∈ X := by
    simpa only [mem_erase] using sub hx
  have nz {x : ℝ²} (hx : x ∈ W) : a x ^ 2 + b x ^ 2 ≠ 0 :=
    quad_nz (mem hx).2.1 (mem hx).1
  constructor
  · intro x hx y hy ne t h1 h2
    apply (eq_direction (nz hx) (nz hy)).mpr
    have h4 : ({u,v,x,y} : Finset ℝ²).card = 4 := by
      simp [card_insert_of_notMem, hne, (mem hx).2.1.symm, (mem hx).1.symm,
        (mem hy).2.1.symm, (mem hy).1.symm, ne]
    exact type2_hyperbola gp hu hv (mem hx).2.2 (mem hy).2.2 h4 h1 h2
  intro x hx
  let S := W.filter fun y => f x = f y
  let T := insert u (insert v S)
  have nt (y : ℝ²) (hy : y ∈ S) := mem (mem_filter.mp hy).1
  have hu' : u ∉ S := fun h => (nt u h).2.1 rfl
  have hv' : v ∉ S := fun h => (nt v h).1 rfl
  have ht : T.card = S.card + 2 := by
    simp [T, card_insert_of_notMem, hne, hu', hv']
  have subT : T ⊆ X := by
    intro y hy
    simp only [T, mem_insert] at hy
    rcases hy with rfl|rfl|h
    · exact hu
    · exact hv
    · exact (nt y h).2.2
  have rel (y : ℝ²) (hy : y ∈ T) : a x*b y-b x*a y=0 := by
    simp only [T, mem_insert] at hy
    rcases hy with rfl|rfl|h
    · simp [a,b]
    · simp [a,b]
    · exact (eq_direction (nz hx) (nz (mem_filter.mp h).1)).mp (mem_filter.mp h).2
  have q : T.card ≤ N+2 := by
    apply cap T subT
    let M : ℝ² := 2 • (u + v)
    let A := -b x
    let B := a x
    refine ⟨M,A,B,A*((4*u 0-M 0)^2-(4*u 1-M 1)^2)+B*(2*(4*u 0-M 0)*(4*u 1-M 1)), ?_, ?_⟩
    · simpa only [A,B,neg_sq, add_comm] using nz hx
    intro y hy
    have hr := rel y hy
    simp only [M, A, B, two_smul, PiLp.add_apply]
    dsimp only [a,b] at hr ⊢
    linear_combination 16 * hr
  change S.card ≤ N
  omega
end RadiusPack


/-
# Five exceptional pairs per point

Each collision in a quartet occurs on one of its six chords. The chord
opposite the specified pair is treated by the class function f. Each of
the other five contributes at most |W| occurrences by radius_coloring.
-/

namespace RadiusPack

open Finset EuclideanGeometry Erdos827
open scoped Classical

variable {u a b c : ℝ²}

-- Face enumeration from @SeokhunEom's proof of
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1.H1
-- Git blob d712fcd494d7e7561db1dacd9507cee2f4aaaeb5.
private lemma subface (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b)
    {T : Finset ℝ²} (h : T ⊆ ({u,a,b,c} : Finset ℝ²)) (h3 : T.card = 3) :
    T = {a,b,c} ∨ T = {u,a,b} ∨ T = {u,a,c} ∨ T = {u,b,c} := by
  have eq (x y z w : ℝ²) (hw : w ∉ T) (sub : T ⊆ ({w,x,y,z} : Finset ℝ²)) : T = {x,y,z} := by
    apply eq_of_subset_of_card_le _ (card_le_three.trans h3.ge)
    intro v hv
    exact (mem_insert.mp (sub hv)).resolve_left (by rintro rfl; exact hw hv)
  by_cases hu : u ∈ T
  · by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · exact Or.inr (Or.inl (eq_of_subset_of_card_le
          (insert_subset hu (insert_subset ha (singleton_subset_iff.mpr hb)))
          (by simp [h3,hua,hub,hab]) |>.symm))
      · exact Or.inr (Or.inr (Or.inl (eq u a c b hb
          (by rw [insert_comm b u,insert_comm b a]; exact h))))
    · exact Or.inr (Or.inr (Or.inr (eq u b c a ha (by rw [insert_comm a u]; exact h))))
  · exact Or.inl (eq a b c u hu h)

private def atChord (g : Finset ℝ² → ℝ) (p q z w : ℝ²) : Prop :=
  w ≠ z ∧ w ≠ p ∧ w ≠ q ∧ g {p,q,z} = g {p,q,w}

private lemma rotate (p q w : ℝ²) : ({w,p,q} : Finset ℝ²) = {p,q,w} := by
  rw [insert_comm w p,pair_comm w q]

private lemma chord_cap {X W : Finset ℝ²} {g : Finset ℝ² → ℝ}
    (bound : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun t => g (insert t B) = r).card ≤ 2)
    (sub : W ⊆ X) {p q z : ℝ²} (hp : p ∈ X) (hq : q ∈ X) (hz : z ∈ X)
    (pq : p ≠ q) (zp : z ≠ p) (zq : z ≠ q) :
    (W.filter (atChord g p q z)).card ≤ 1 := by
  let A := (X \ {p,q}).filter fun w => g (insert w {p,q}) = g {p,q,z}
  have ha : A.card ≤ 2 := bound {p,q} (insert_subset hp (singleton_subset_iff.mpr hq))
    (card_pair pq) _
  have mem : z ∈ A := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz,by simp [zp,zq]⟩,by rw [rotate]⟩
  have inc : W.filter (atChord g p q z) ⊆ A.erase z := by
    intro w hw
    obtain ⟨hw,wz,wp,wq,eq⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨wz,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨sub hw,by simp [wp,wq]⟩,by rw [rotate];exact eq.symm⟩⟩
  exact (card_le_card inc).trans (by rw [card_erase_of_mem mem];omega)

private lemma outside_chords {X : Finset ℝ²} {g : Finset ℝ² → ℝ}
    (hc : ∀ T ⊆ X, T.card = 3 → ∀ r, g T = r ↔ OnCircleOfRadius T r)
    {u v x y : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v) (xy : x ≠ y)
    (no : ∀ t, OnCircleOfRadius {u,x,y} t → ¬ OnCircleOfRadius {v,x,y} t)
    (h0 : ¬ atChord g u v x y) (h1 : ¬ atChord g u x v y) (h2 : ¬ atChord g v x u y)
    (h3 : ¬ atChord g u y v x) (h4 : ¬ atChord g v y u x) :
    HasDistinctCircumradii {u,v,x,y} := by
  have s : ({u,v,x,y} : Finset ℝ²) ⊆ X := by simp [insert_subset_iff,hu,hv,hx,hy]
  have ab : g {u,v,x} ≠ g {u,v,y} := fun e => h0 ⟨xy.symm,yu,yv,e⟩
  have ac : g {u,v,x} ≠ g {u,x,y} := fun e => h1 ⟨yv,yu,xy.symm,by rwa [pair_comm x v]⟩
  have ad : g {u,v,x} ≠ g {v,x,y} := fun e =>
    h2 ⟨yu,yv,xy.symm,by rwa [←rotate v x u]⟩
  have bc : g {u,v,y} ≠ g {u,x,y} := fun e =>
    h3 ⟨xv,xu,xy,by rwa [pair_comm y v,pair_comm y x]⟩
  have bd : g {u,v,y} ≠ g {v,x,y} := fun e =>
    h4 ⟨xu,xv,xy,by rwa [←rotate v y u,pair_comm y x]⟩
  have cd : g {u,x,y} ≠ g {v,x,y} := fun e =>
    no _ ((hc _ (by simp [insert_subset_iff,hu,hx,hy]) (by simp [xu.symm,yu.symm,xy]) _).mp e)
      ((hc _ (by simp [insert_subset_iff,hv,hx,hy]) (by simp [xv.symm,yv.symm,xy]) _).mp rfl)
  intro S hS T hT sc tc st r a b
  have e := ((hc _ (hS.trans s) sc r).mpr a).trans ((hc _ (hT.trans s) tc r).mpr b).symm
  rcases subface uv xu.symm xv.symm hS sc with rfl|rfl|rfl|rfl <;>
    rcases subface uv xu.symm xv.symm hT tc with rfl|rfl|rfl|rfl <;>
      grind only

private theorem add_rows {α : Type} (W : Finset α) (A B C D E : α → α → Prop)
    [DecidableRel A] [DecidableRel B] [DecidableRel C] [DecidableRel D] [DecidableRel E]
    (cover : ∀ x ∈ W, ∀ y ∈ W, A x y ∨ B x y ∨ C x y ∨ D x y ∨ E x y ∨ D y x ∨ E y x)
    (c : ∀ x ∈ W, (W.filter (C x)).card ≤ 1)
    (d : ∀ x ∈ W, (W.filter (D x)).card ≤ 1)
    (e : ∀ x ∈ W, (W.filter (E x)).card ≤ 1) :
    W.card^2 ≤ (∑ x ∈ W, (W.filter (A x)).card) +
      (∑ x ∈ W, (W.filter (B x)).card) + 5*W.card := by
  have bound (P : α → α → Prop) [DecidableRel P] (h : ∀ x ∈ W, (W.filter (P x)).card ≤ 1) :
      (∑ x ∈ W, (W.filter (P x)).card) ≤ W.card := by
    simpa using sum_le_sum h
  have all : W.card^2 ≤ (∑ x ∈ W, (W.filter (A x)).card) +
      (∑ x ∈ W, (W.filter (B x)).card) + (∑ x ∈ W, (W.filter (C x)).card) +
      (∑ x ∈ W, (W.filter (D x)).card) + (∑ x ∈ W, (W.filter (E x)).card) +
      (∑ x ∈ W, (W.filter fun y => D y x).card) +
      (∑ x ∈ W, (W.filter fun y => E y x).card) := by
    simp only [card_filter,←sum_add_distrib]
    rw [show W.card^2 = ∑ _x ∈ W, ∑ _y ∈ W, (1:ℕ) by simp [sq]]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    rcases cover x hx y hy with h|h|h|h|h|h|h <;> rw [if_pos h] <;> omega
  rw [← OMA.CircumradiusOverlap.exchange W W D,← OMA.CircumradiusOverlap.exchange W W E] at all
  have co := bound C c
  have do' := bound D d
  have eo := bound E e
  omega

theorem completions {β : Type} [DecidableEq β] (X W : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²)) (u v : ℝ²)
    (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) (sub : W ⊆ (X.erase u).erase v)
    (f : ℝ² → β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ t : ℝ, OnCircleOfRadius {u,x,y} t →
      OnCircleOfRadius {v,x,y} t → f x = f y) :
    W.card ^ 2 ≤ (∑ x ∈ W, (W.filter fun y =>
        y ≠ x ∧ HasDistinctCircumradii (insert u (insert v ({x,y} : Finset ℝ²)))).card) +
      (∑ x ∈ W, (W.filter fun y => f x = f y).card) + 5 * W.card := by
  obtain ⟨g,hg,hd⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  have mem (x) (hx : x ∈ W) : x ≠ v ∧ x ≠ u ∧ x ∈ X := by
    simpa only [mem_erase] using sub hx
  have wx : W ⊆ X := fun x hx => (mem x hx).2.2
  refine add_rows W (fun x y => y ≠ x ∧ HasDistinctCircumradii {u,v,x,y})
    (fun x y => f x = f y) (atChord g u v)
    (fun x => atChord g u x v) (fun x => atChord g v x u) ?_ ?_ ?_ ?_
  · intro x hx y hy
    by_contra! h
    obtain ⟨bad,ne,c0,c1,c2,c3,c4⟩ := h
    obtain ⟨xv,xu,mx⟩ := mem x hx
    obtain ⟨yv,yu,my⟩ := mem y hy
    have xy : x ≠ y := fun e => ne (congrArg f e)
    exact bad xy.symm (outside_chords hg hu hv mx my hne xu xv yu yv xy
      (fun t a b => ne (hf x hx y hy xy t a b)) c0 c1 c2 c3 c4)
  · intro x hx
    obtain ⟨xv,xu,mx⟩ := mem x hx
    exact chord_cap hd wx hu hv mx hne xu xv
  · intro x hx
    obtain ⟨xv,xu,mx⟩ := mem x hx
    exact chord_cap hd wx hu mx hv xu.symm hne.symm xv.symm
  · intro x hx
    obtain ⟨xv,xu,mx⟩ := mem x hx
    exact chord_cap hd wx hv mx hu xv.symm hne xu.symm

end RadiusPack


/-
# Packing the direction classes

If every class has size at most N, the sum of their squared sizes is
bounded by filling classes to size N before starting another class.
The constants here are for the two conic caps in the reductions by
@cubeysoft.
-/

namespace RadiusPack
open Finset
open scoped Classical

private theorem pack {α β : Type} [DecidableEq α] [DecidableEq β]
    (W : Finset α) (f : α → β) (N : ℕ)
    (cap : ∀ x ∈ W, (W.filter fun y => f x = f y).card ≤ N) :
    ∃ q r : ℕ, W.card = q * N + r ∧ r ≤ N ∧
      (∑ x ∈ W, (W.filter fun y => f x = f y).card) ≤ q * N ^ 2 + r ^ 2 := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases h : W.Nonempty
    · obtain ⟨x, hx⟩ := h
      let A := W.filter fun y => f x = f y
      have hA : A ⊆ W := filter_subset _ _
      have hN : A.card ≤ N := cap x hx
      have hne : A.Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      have hrest (y : α) (hy : y ∈ W \ A) :
          ((W \ A).filter fun z => f y = f z) = (W.filter fun z => f y = f z) := by
        ext z
        simp only [mem_filter, mem_sdiff]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · rintro ⟨hz, he⟩
          refine ⟨⟨hz, ?_⟩, he⟩
          intro hzA
          have hxy := (mem_filter.mp hzA).2.trans he.symm
          exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hxy⟩)
      have hsum : (∑ y ∈ A, (W.filter fun z => f y = f z).card) = A.card * A.card := by
        apply sum_const_nat
        intro y hy
        rw [← (mem_filter.mp hy).2]
      obtain ⟨q, r, hq, hr, hs⟩ := ih (W \ A) (sdiff_ssubset hA hne) (by
        intro y hy
        rw [hrest y hy]
        exact cap y (mem_sdiff.mp hy).1)
      have he : W.card = q * N + r + A.card := by
        rw [← hq, card_sdiff_add_card_eq_card hA]
      have hb : (∑ y ∈ W, (W.filter fun z => f y = f z).card) ≤
          q * N ^ 2 + r ^ 2 + A.card ^ 2 := by
        rw [← sum_sdiff hA, hsum, sq A.card]
        apply Nat.add_le_add_right
        rw [← sum_congr (rfl : W \ A = W \ A) (fun y hy => congrArg Finset.card (hrest y hy))]
        exact hs
      by_cases hfill : r + A.card ≤ N
      · refine ⟨q, r + A.card, by omega, hfill, hb.trans ?_⟩
        nlinarith
      · refine ⟨q + 1, r + A.card - N, ?_, by omega, hb.trans ?_⟩
        · rw [Nat.add_mul, one_mul]
          omega
        · have hle : N ≤ r + A.card := by omega
          zify [hle] at hr hN ⊢
          nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hN)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨0, 0, by simp⟩

theorem mass {α β : Type} [DecidableEq α] [DecidableEq β]
    (W : Finset α) (f : α → β) (N : ℕ)
    (cap : ∀ x ∈ W, (W.filter fun y => f x = f y).card ≤ N) :
    let s := ∑ x ∈ W, (W.filter fun y => f x = f y).card
    (W.card = 35 → N = 14 → s ≤ 441) ∧
    (W.card = 31 → N = 22 → s ≤ 565) ∧
    (26 ≤ W.card → W.card ≤ 31 → N = 22 → 30 + s + 5 * W.card < W.card ^ 2) := by
  dsimp only
  obtain ⟨q, r, hq, hr, hs⟩ := pack W f N cap
  refine ⟨?_, ?_, ?_⟩
  · rintro hw rfl
    have hq' : q = 2 := by omega
    have hr' : r = 7 := by omega
    rw [hq', hr'] at hs
    exact hs
  · rintro hw rfl
    have hq' : q = 1 := by omega
    have hr' : r = 9 := by omega
    rw [hq', hr'] at hs
    exact hs
  · rintro lo hi rfl
    have hq' : q = 1 := by omega
    rw [hq'] at hs hq
    have hr' : 4 ≤ r := by omega
    rw [hq]
    nlinarith only [hs, hr']

end RadiusPack

namespace RadiusPack
open Finset EuclideanGeometry Erdos827
open scoped Classical

theorem fan : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro X n gp cap u hu v hv ne
  let W := (X.erase u).erase v
  have hw : W.card = 35 := by
    have hv' : v ∈ X.erase u := mem_erase.mpr ⟨ne.symm,hv⟩
    unfold W
    rw [card_erase_of_mem hv', card_erase_of_mem hu, n]
  obtain ⟨f, good⟩ := classify X gp u v hu hv ne 14 cap
  obtain ⟨hf, hcap⟩ := good W (by rfl)
  have hi := completions X W gp u v hu hv ne (by rfl) f hf
  have hm := (mass W f 14 hcap).1 hw rfl
  rw [hw] at hi
  have lo : 609 ≤ ∑ x ∈ W, (W.filter fun y => y ≠ x ∧
      HasDistinctCircumradii (insert u (insert v ({x,y} : Finset ℝ²)))).card := by omega
  refine lo.trans (sum_le_sum fun x _ => card_le_card ?_)
  intro y hy
  obtain ⟨hyw,hne,hgood⟩ := mem_filter.mp hy
  simp only [W, mem_erase] at hyw
  refine mem_filter.mpr ⟨?_, ?_⟩
  · simp [hyw.2.2, hyw.1, hyw.2.1, hne]
  · have e : insert y ({u,v,x} : Finset ℝ²) = insert u (insert v ({x,y} : Finset ℝ²)) := by
      ext z
      simp only [mem_insert, mem_singleton]
      tauto
    rwa [e]
end RadiusPack

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1_H4_R1.H1 :=
  RadiusPack.fan
